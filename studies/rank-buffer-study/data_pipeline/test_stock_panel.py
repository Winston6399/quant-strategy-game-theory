import hashlib
import io
import unittest
from zipfile import ZipFile

import numpy as np

from data_pipeline.build_stock_panel import HEADER, RECORD, financials, summarize_events


class PointInTimeTests(unittest.TestCase):
    def test_revisions_appear_only_after_announcement(self):
        values = [
            (20200325, 201904, 100., 5.),
            (20190425, 201901, 20., 2.),
            (20200425, 202001, 32., 3.),
            (20200510, 202001, 40., 3.),
        ]
        entries = [(i, date, period, value, 0) for date,period,a,b in values
                   for i,value in ((1,a),(2,b))]
        data = np.array(entries, dtype=RECORD).tobytes()
        header = HEADER.pack(b'QLPITD2\0',2,RECORD.itemsize,bytes(16),len(entries),hashlib.sha256(data).digest())
        with ZipFile(io.BytesIO(),'w') as z:
            z.writestr('cn_data/financial/X/pit.data',header+data)
            values = financials(z,'X',['2020-03-31','2020-04-30','2020-05-29','2021-01-29'],[1,2])
        self.assertEqual(values[:3],[(105.,201904,20200325),(118.,202001,20200425),(126.,202001,20200510)])
        self.assertTrue(np.isnan(values[-1][0]))

    def test_bonus_changes_later_cash_entitlement(self):
        result = summarize_events([('2024-05-02',.5,.5),('2024-05-20',.3,0)])
        self.assertEqual(result,(1.5,.95))


if __name__=='__main__':
    unittest.main()
