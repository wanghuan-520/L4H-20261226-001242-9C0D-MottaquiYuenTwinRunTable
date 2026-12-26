import TwinWindow4500006
import TwinWindow4600006
import TwinWindow4700006
import TwinWindow4800006
import TwinWindow4900006

namespace TwinTable
def keptJoin9 : List ℕ := TwinWindow4500006.kept ++ TwinWindow4600006.kept ++ TwinWindow4700006.kept ++ TwinWindow4800006.kept ++ TwinWindow4900006.kept

theorem join9_reduce (t : ℕ) (hl : 4500006 ≤ t) (hu : t < 5000006)
    (ht : mkTwins (90*t-1)) : t ∈ keptJoin9 := by
  simp only [keptJoin9, List.mem_append]
  by_cases h0 : t < 4600006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (TwinWindow4500006.reduce t (by omega) h0 ht))))
  by_cases h1 : t < 4700006
  · exact Or.inl (Or.inl (Or.inl (Or.inr (TwinWindow4600006.reduce t (by omega) h1 ht))))
  by_cases h2 : t < 4800006
  · exact Or.inl (Or.inl (Or.inr (TwinWindow4700006.reduce t (by omega) h2 ht)))
  by_cases h3 : t < 4900006
  · exact Or.inl (Or.inr (TwinWindow4800006.reduce t (by omega) h3 ht))
  exact Or.inr (TwinWindow4900006.reduce t (by omega) (by omega) ht)

end TwinTable
