import TwinWindow4000006
import TwinWindow4100006
import TwinWindow4200006
import TwinWindow4300006
import TwinWindow4400006

namespace TwinTable
def keptJoin8 : List ℕ := TwinWindow4000006.kept ++ TwinWindow4100006.kept ++ TwinWindow4200006.kept ++ TwinWindow4300006.kept ++ TwinWindow4400006.kept

theorem join8_reduce (t : ℕ) (hl : 4000006 ≤ t) (hu : t < 4500006)
    (ht : mkTwins (90*t-1)) : t ∈ keptJoin8 := by
  simp only [keptJoin8, List.mem_append]
  by_cases h0 : t < 4100006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (TwinWindow4000006.reduce t (by omega) h0 ht))))
  by_cases h1 : t < 4200006
  · exact Or.inl (Or.inl (Or.inl (Or.inr (TwinWindow4100006.reduce t (by omega) h1 ht))))
  by_cases h2 : t < 4300006
  · exact Or.inl (Or.inl (Or.inr (TwinWindow4200006.reduce t (by omega) h2 ht)))
  by_cases h3 : t < 4400006
  · exact Or.inl (Or.inr (TwinWindow4300006.reduce t (by omega) h3 ht))
  exact Or.inr (TwinWindow4400006.reduce t (by omega) (by omega) ht)

end TwinTable
