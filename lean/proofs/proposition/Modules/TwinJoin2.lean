import TwinWindow1000006
import TwinWindow1100006
import TwinWindow1200006
import TwinWindow1300006
import TwinWindow1400006

namespace TwinTable
def keptJoin2 : List ℕ := TwinWindow1000006.kept ++ TwinWindow1100006.kept ++ TwinWindow1200006.kept ++ TwinWindow1300006.kept ++ TwinWindow1400006.kept

theorem join2_reduce (t : ℕ) (hl : 1000006 ≤ t) (hu : t < 1500006)
    (ht : mkTwins (90*t-1)) : t ∈ keptJoin2 := by
  simp only [keptJoin2, List.mem_append]
  by_cases h0 : t < 1100006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (TwinWindow1000006.reduce t (by omega) h0 ht))))
  by_cases h1 : t < 1200006
  · exact Or.inl (Or.inl (Or.inl (Or.inr (TwinWindow1100006.reduce t (by omega) h1 ht))))
  by_cases h2 : t < 1300006
  · exact Or.inl (Or.inl (Or.inr (TwinWindow1200006.reduce t (by omega) h2 ht)))
  by_cases h3 : t < 1400006
  · exact Or.inl (Or.inr (TwinWindow1300006.reduce t (by omega) h3 ht))
  exact Or.inr (TwinWindow1400006.reduce t (by omega) (by omega) ht)

end TwinTable
