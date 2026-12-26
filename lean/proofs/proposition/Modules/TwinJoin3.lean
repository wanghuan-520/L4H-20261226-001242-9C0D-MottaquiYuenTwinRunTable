import TwinWindow1500006
import TwinWindow1600006
import TwinWindow1700006
import TwinWindow1800006
import TwinWindow1900006

namespace TwinTable
def keptJoin3 : List ℕ := TwinWindow1500006.kept ++ TwinWindow1600006.kept ++ TwinWindow1700006.kept ++ TwinWindow1800006.kept ++ TwinWindow1900006.kept

theorem join3_reduce (t : ℕ) (hl : 1500006 ≤ t) (hu : t < 2000006)
    (ht : mkTwins (90*t-1)) : t ∈ keptJoin3 := by
  simp only [keptJoin3, List.mem_append]
  by_cases h0 : t < 1600006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (TwinWindow1500006.reduce t (by omega) h0 ht))))
  by_cases h1 : t < 1700006
  · exact Or.inl (Or.inl (Or.inl (Or.inr (TwinWindow1600006.reduce t (by omega) h1 ht))))
  by_cases h2 : t < 1800006
  · exact Or.inl (Or.inl (Or.inr (TwinWindow1700006.reduce t (by omega) h2 ht)))
  by_cases h3 : t < 1900006
  · exact Or.inl (Or.inr (TwinWindow1800006.reduce t (by omega) h3 ht))
  exact Or.inr (TwinWindow1900006.reduce t (by omega) (by omega) ht)

end TwinTable
