import TwinWindow6
import TwinWindow100006
import TwinWindow200006
import TwinWindow300006
import TwinWindow400006

namespace TwinTable
def keptJoin0 : List ℕ := TwinWindow6.kept ++ TwinWindow100006.kept ++ TwinWindow200006.kept ++ TwinWindow300006.kept ++ TwinWindow400006.kept

theorem join0_reduce (t : ℕ) (hl : 6 ≤ t) (hu : t < 500006)
    (ht : mkTwins (90*t-1)) : t ∈ keptJoin0 := by
  simp only [keptJoin0, List.mem_append]
  by_cases h0 : t < 100006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (TwinWindow6.reduce t (by omega) h0 ht))))
  by_cases h1 : t < 200006
  · exact Or.inl (Or.inl (Or.inl (Or.inr (TwinWindow100006.reduce t (by omega) h1 ht))))
  by_cases h2 : t < 300006
  · exact Or.inl (Or.inl (Or.inr (TwinWindow200006.reduce t (by omega) h2 ht)))
  by_cases h3 : t < 400006
  · exact Or.inl (Or.inr (TwinWindow300006.reduce t (by omega) h3 ht))
  exact Or.inr (TwinWindow400006.reduce t (by omega) (by omega) ht)

end TwinTable
