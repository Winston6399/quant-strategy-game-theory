import unittest

from v2.portfolio import Account, decisions, etf_month, stock_month
from v2.test_engine import security


def quote(symbol, rank, **changes):
    return security(symbol, rank300=rank, rank500=rank, earnings_yield=.15, **changes)


def marks(rows, day="2024-02-29"):
    return {s:dict(month_end_date=day, month_end_close=r["d1_close"],
                   d2_to_monthend_factor=1, d2_to_monthend_cash=0) for s,r in rows.items()}


class PortfolioTests(unittest.TestCase):
    def setUp(self):
        self.book=Account(20000)
        self.book.cash=0
        self.book.positions={s:200 for s in "ABCDEFGHIJ"}
        self.book.last_marks={s:10 for s in self.book.positions}
        self.rows={s:quote(s,k) for k,s in enumerate("BCDEFGHIJ",1)}
        self.rows["A"]=quote("A",11)
        self.rows["X"]=quote("X",10,signal_close=5,d1_close=5,d2_open=2,next_d1_open=5)

    def test_d1_cash_and_d2_frozen_quantity(self):
        # An enormous ex-date receivable on the sale must not increase the D2 order.
        self.rows["A"]["pre_d1_cash"]=10
        row,orders=stock_month(self.book,self.rows,marks(self.rows),"300","K10",None)
        self.assertEqual([(r["side"],r["symbol"]) for r in orders],[("sell","A"),("buy","X")])
        self.assertEqual(orders[1]["shares"],300)
        self.assertAlmostEqual(orders[1]["limit"],5.10)
        self.assertEqual(row["accrued_cash"],2000)
        self.assertEqual(self.book.last_date,"2024-02-29")
        self.assertAlmostEqual(self.book.nav, self.book.cash+sum(self.book.positions[s]*self.book.last_marks[s] for s in self.book.positions))

    def test_failed_sale_blocks_assigned_replacement(self):
        self.rows["A"]["d1_can_sell"]=0
        row,orders=stock_month(self.book,self.rows,marks(self.rows),"300","K10",None)
        self.assertFalse(orders)
        self.assertEqual(row["blocked_sells"],1)
        self.assertIn("A",self.book.positions)

    def test_failed_buy_leaves_unreassigned_cash(self):
        self.rows["X"]["d2_open"]=9
        row,orders=stock_month(self.book,self.rows,marks(self.rows),"300","K10",None)
        self.assertEqual(row["over_limit"],1)
        self.assertEqual(len(orders),1)
        self.assertGreater(self.book.cash,1900)
        self.assertEqual(len(self.book.positions),9)

    def test_forecast_respects_discretionary_pairs(self):
        calls=[]
        def hold(old,new,field,nav):
            calls.append((old["symbol"],new["symbol"],field,nav))
            return 1
        row,orders=stock_month(self.book,self.rows,marks(self.rows),"300","model",hold)
        self.assertEqual(calls,[("A","X","rank300",20000)])
        self.assertEqual((row["forecast_holds"],row["forecast_pairs"],len(orders)),(1,1,0))
        self.rows["A"]["rank300"]=21
        forced,buys,choices=decisions(self.book.positions,self.rows,"rank300","model",20000,hold)
        self.assertEqual((forced,buys,choices),(["A"],[("A","X")],[]))

    def test_actions_counted_once_across_month_boundary(self):
        book=Account(1000)
        book.cash=0
        book.positions={"A":100}
        rows={"A":quote("A",1)}
        end=marks(rows)
        end["A"].update(d2_to_monthend_factor=2,d2_to_monthend_cash=.2,month_end_close=5)
        first,_=stock_month(book,rows,end,"300","K20",None)
        self.assertEqual((book.positions["A"],first["cash"],first["nav"]),(200,20,1020))
        rows={"A":quote("A",1,signal_close=5,signal_date="2024-02-29",d1_date="2024-03-01",
                        d2_date="2024-03-04",next_d1_date="2024-04-01",pre_d1_factor=1.5,
                        pre_d1_cash=.1,d1_close=3.3)}
        second,_=stock_month(book,rows,marks(rows,"2024-03-29"),"300","K20",None)
        self.assertEqual((book.positions["A"],second["cash"],second["nav"]),(300,40,1030))

    def test_etf_initial_limit_and_later_distribution_reinvestment(self):
        a,b=Account(20000),Account(20000)
        for account,reinvest in ((a,False),(b,True)):
            r=etf_month(account,("2024-01-02","2024-01-03","2024-01-31",5,5.2,5,0),reinvest)
            self.assertEqual((r["over_limit"],account.cash),(1,20000))
            r=etf_month(account,("2024-02-01","2024-02-02","2024-02-29",5,5,5,.3),reinvest)
            self.assertEqual(r["filled_buys"],1)
            r=etf_month(account,("2024-03-01","2024-03-04","2024-03-29",5,5,5,0),reinvest)
            self.assertEqual(r["filled_buys"],int(reinvest))
        self.assertLess(a.positions["510300"],b.positions["510300"])


if __name__=="__main__":
    unittest.main()
