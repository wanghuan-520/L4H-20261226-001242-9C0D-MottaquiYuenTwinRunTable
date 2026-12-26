import TwinWindow500006
import TwinWindow600006
import TwinWindow700006
import TwinWindow800006
import TwinWindow900006

namespace TwinTable
def keptJoin1 : List ℕ := TwinWindow500006.kept ++ TwinWindow600006.kept ++ TwinWindow700006.kept ++ TwinWindow800006.kept ++ TwinWindow900006.kept

theorem join1_reduce (t : ℕ) (hl : 500006 ≤ t) (hu : t < 1000006)
    (ht : mkTwins (90*t-1)) : t ∈ keptJoin1 := by
  simp only [keptJoin1, List.mem_append]
  by_cases h0 : t < 600006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (TwinWindow500006.reduce t (by omega) h0 ht))))
  by_cases h1 : t < 700006
  · exact Or.inl (Or.inl (Or.inl (Or.inr (TwinWindow600006.reduce t (by omega) h1 ht))))
  by_cases h2 : t < 800006
  · exact Or.inl (Or.inl (Or.inr (TwinWindow700006.reduce t (by omega) h2 ht)))
  by_cases h3 : t < 900006
  · exact Or.inl (Or.inr (TwinWindow800006.reduce t (by omega) h3 ht))
  exact Or.inr (TwinWindow900006.reduce t (by omega) (by omega) ht)

end TwinTable
