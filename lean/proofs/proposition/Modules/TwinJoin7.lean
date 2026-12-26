import TwinWindow3500006
import TwinWindow3600006
import TwinWindow3700006
import TwinWindow3800006
import TwinWindow3900006

namespace TwinTable
def keptJoin7 : List ℕ := TwinWindow3500006.kept ++ TwinWindow3600006.kept ++ TwinWindow3700006.kept ++ TwinWindow3800006.kept ++ TwinWindow3900006.kept

theorem join7_reduce (t : ℕ) (hl : 3500006 ≤ t) (hu : t < 4000006)
    (ht : mkTwins (90*t-1)) : t ∈ keptJoin7 := by
  simp only [keptJoin7, List.mem_append]
  by_cases h0 : t < 3600006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (TwinWindow3500006.reduce t (by omega) h0 ht))))
  by_cases h1 : t < 3700006
  · exact Or.inl (Or.inl (Or.inl (Or.inr (TwinWindow3600006.reduce t (by omega) h1 ht))))
  by_cases h2 : t < 3800006
  · exact Or.inl (Or.inl (Or.inr (TwinWindow3700006.reduce t (by omega) h2 ht)))
  by_cases h3 : t < 3900006
  · exact Or.inl (Or.inr (TwinWindow3800006.reduce t (by omega) h3 ht))
  exact Or.inr (TwinWindow3900006.reduce t (by omega) (by omega) ht)

end TwinTable
