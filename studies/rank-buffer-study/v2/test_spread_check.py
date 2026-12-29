import math
import unittest

try:
    import numpy as np
except ImportError:
    np=None


@unittest.skipIf(np is None,"numpy is required for the CHL estimator")
class SpreadTests(unittest.TestCase):
    def test_two_day_closed_form_positive_and_negative_terms(self):
        from v2.spread_check import daily_chl
        with np.errstate(invalid="raise"):
            high=np.exp([2.2,2.15,2.4])
            low=np.exp([1.8,1.85,2.0])
            c=np.exp([2.1,2.1,2.2])
            s,v=daily_chl(high,low,c,np.ones(3),np.ones(3))
        self.assertTrue(v.all())
        self.assertTrue(math.isnan(s[0]))
        self.assertAlmostEqual(s[1],2000)
        self.assertEqual(s[2],0)

    def test_halted_session_carries_adjusted_prices_forward(self):
        from v2.spread_check import daily_chl
        h=np.array([12.,6.,0.]); l=np.array([8.,4.,0.]); c=np.array([11.,5.5,0.])
        s,v=daily_chl(h,l,c,np.array([10,10,0]),np.array([1,2,2]))
        self.assertFalse(v[-1])
        self.assertAlmostEqual(s[1],s[2])
