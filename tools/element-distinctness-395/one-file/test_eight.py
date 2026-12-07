import json
from pathlib import Path
import random
import unittest

import eight

HERE=Path(__file__).resolve().parent


class TestConstruction(unittest.TestCase):
    def test_fixtures(self):
        expected={"Crown":27,"Fano":29,"FiveDistinct":24,"InnerProduct":30,"FullProfiles":32}
        for name,rows in json.loads((HERE/"examples/rows.json").read_text()).items():
            with self.subTest(name=name):
                g=eight.solve(rows)
                self.assertEqual(len(g.gates),expected[name])
                self.assertEqual(eight.lean(rows,g,name),(HERE/"examples"/(name+".lean")).read_text())
                if name=="FullProfiles":
                    self.assertEqual(len(set(rows)),8)
                    self.assertEqual(len(set(eight.transposed(rows))),8)

    def test_profile_guarantee_both_orientations(self):
        rng=random.Random(171470)
        for k in range(1,6):
            for _ in range(40):
                patterns=rng.sample(range(256),k)
                rows=patterns+[rng.choice(patterns) for _ in range(8-k)]
                rng.shuffle(rows)
                for t in (rows,eight.transposed(rows)):
                    self.assertLessEqual(len(eight.solve(t).gates),31)

    def test_endpoints(self):
        for rows in ([0]*8,[255]*8,[1<<i for i in range(8)]):
            self.assertLessEqual(len(eight.solve(rows).gates),32)


if __name__=="__main__": unittest.main()
