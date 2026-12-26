import TwinWindow2000006
import TwinWindow2100006
import TwinWindow2200006
import TwinWindow2300006
import TwinWindow2400006

namespace TwinTable
def keptJoin4 : List ℕ := TwinWindow2000006.kept ++ TwinWindow2100006.kept ++ TwinWindow2200006.kept ++ TwinWindow2300006.kept ++ TwinWindow2400006.kept

theorem join4_reduce (t : ℕ) (hl : 2000006 ≤ t) (hu : t < 2500006)
    (ht : mkTwins (90*t-1)) : t ∈ keptJoin4 := by
  simp only [keptJoin4, List.mem_append]
  by_cases h0 : t < 2100006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (TwinWindow2000006.reduce t (by omega) h0 ht))))
  by_cases h1 : t < 2200006
  · exact Or.inl (Or.inl (Or.inl (Or.inr (TwinWindow2100006.reduce t (by omega) h1 ht))))
  by_cases h2 : t < 2300006
  · exact Or.inl (Or.inl (Or.inr (TwinWindow2200006.reduce t (by omega) h2 ht)))
  by_cases h3 : t < 2400006
  · exact Or.inl (Or.inr (TwinWindow2300006.reduce t (by omega) h3 ht))
  exact Or.inr (TwinWindow2400006.reduce t (by omega) (by omega) ht)

end TwinTable
