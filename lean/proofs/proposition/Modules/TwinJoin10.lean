import TwinWindow5000006
import TwinWindow5100006
import TwinWindow5200006
import TwinWindow5300006
import TwinWindow5400006

namespace TwinTable
def keptJoin10 : List ℕ := TwinWindow5000006.kept ++ TwinWindow5100006.kept ++ TwinWindow5200006.kept ++ TwinWindow5300006.kept ++ TwinWindow5400006.kept

theorem join10_reduce (t : ℕ) (hl : 5000006 ≤ t) (hu : t < 5500006)
    (ht : mkTwins (90*t-1)) : t ∈ keptJoin10 := by
  simp only [keptJoin10, List.mem_append]
  by_cases h0 : t < 5100006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (TwinWindow5000006.reduce t (by omega) h0 ht))))
  by_cases h1 : t < 5200006
  · exact Or.inl (Or.inl (Or.inl (Or.inr (TwinWindow5100006.reduce t (by omega) h1 ht))))
  by_cases h2 : t < 5300006
  · exact Or.inl (Or.inl (Or.inr (TwinWindow5200006.reduce t (by omega) h2 ht)))
  by_cases h3 : t < 5400006
  · exact Or.inl (Or.inr (TwinWindow5300006.reduce t (by omega) h3 ht))
  exact Or.inr (TwinWindow5400006.reduce t (by omega) (by omega) ht)

end TwinTable
