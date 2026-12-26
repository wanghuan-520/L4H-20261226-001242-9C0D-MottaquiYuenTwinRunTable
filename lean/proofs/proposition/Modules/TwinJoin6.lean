import TwinWindow3000006
import TwinWindow3100006
import TwinWindow3200006
import TwinWindow3300006
import TwinWindow3400006

namespace TwinTable
def keptJoin6 : List ℕ := TwinWindow3000006.kept ++ TwinWindow3100006.kept ++ TwinWindow3200006.kept ++ TwinWindow3300006.kept ++ TwinWindow3400006.kept

theorem join6_reduce (t : ℕ) (hl : 3000006 ≤ t) (hu : t < 3500006)
    (ht : mkTwins (90*t-1)) : t ∈ keptJoin6 := by
  simp only [keptJoin6, List.mem_append]
  by_cases h0 : t < 3100006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (TwinWindow3000006.reduce t (by omega) h0 ht))))
  by_cases h1 : t < 3200006
  · exact Or.inl (Or.inl (Or.inl (Or.inr (TwinWindow3100006.reduce t (by omega) h1 ht))))
  by_cases h2 : t < 3300006
  · exact Or.inl (Or.inl (Or.inr (TwinWindow3200006.reduce t (by omega) h2 ht)))
  by_cases h3 : t < 3400006
  · exact Or.inl (Or.inr (TwinWindow3300006.reduce t (by omega) h3 ht))
  exact Or.inr (TwinWindow3400006.reduce t (by omega) (by omega) ht)

end TwinTable
