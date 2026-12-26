import TwinWindow5500006
import TwinWindow5600006
import TwinWindow5700006
import TwinWindow5800006
import TwinWindow5900006

namespace TwinTable
def keptJoin11 : List ℕ := TwinWindow5500006.kept ++ TwinWindow5600006.kept ++ TwinWindow5700006.kept ++ TwinWindow5800006.kept ++ TwinWindow5900006.kept

theorem join11_reduce (t : ℕ) (hl : 5500006 ≤ t) (hu : t < 5960314)
    (ht : mkTwins (90*t-1)) : t ∈ keptJoin11 := by
  simp only [keptJoin11, List.mem_append]
  by_cases h0 : t < 5600006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (TwinWindow5500006.reduce t (by omega) h0 ht))))
  by_cases h1 : t < 5700006
  · exact Or.inl (Or.inl (Or.inl (Or.inr (TwinWindow5600006.reduce t (by omega) h1 ht))))
  by_cases h2 : t < 5800006
  · exact Or.inl (Or.inl (Or.inr (TwinWindow5700006.reduce t (by omega) h2 ht)))
  by_cases h3 : t < 5900006
  · exact Or.inl (Or.inr (TwinWindow5800006.reduce t (by omega) h3 ht))
  exact Or.inr (TwinWindow5900006.reduce t (by omega) (by omega) ht)

end TwinTable
