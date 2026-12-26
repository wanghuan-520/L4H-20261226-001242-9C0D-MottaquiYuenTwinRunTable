import TwinWindow2500006
import TwinWindow2600006
import TwinWindow2700006
import TwinWindow2800006
import TwinWindow2900006

namespace TwinTable
def keptJoin5 : List ℕ := TwinWindow2500006.kept ++ TwinWindow2600006.kept ++ TwinWindow2700006.kept ++ TwinWindow2800006.kept ++ TwinWindow2900006.kept

theorem join5_reduce (t : ℕ) (hl : 2500006 ≤ t) (hu : t < 3000006)
    (ht : mkTwins (90*t-1)) : t ∈ keptJoin5 := by
  simp only [keptJoin5, List.mem_append]
  by_cases h0 : t < 2600006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (TwinWindow2500006.reduce t (by omega) h0 ht))))
  by_cases h1 : t < 2700006
  · exact Or.inl (Or.inl (Or.inl (Or.inr (TwinWindow2600006.reduce t (by omega) h1 ht))))
  by_cases h2 : t < 2800006
  · exact Or.inl (Or.inl (Or.inr (TwinWindow2700006.reduce t (by omega) h2 ht)))
  by_cases h3 : t < 2900006
  · exact Or.inl (Or.inr (TwinWindow2800006.reduce t (by omega) h3 ht))
  exact Or.inr (TwinWindow2900006.reduce t (by omega) (by omega) ht)

end TwinTable
