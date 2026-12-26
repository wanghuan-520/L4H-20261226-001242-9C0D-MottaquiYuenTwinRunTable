import TwinJoin0
import TwinJoin1
import TwinJoin2
import TwinJoin3
import TwinJoin4
import TwinJoin5
import TwinJoin6
import TwinJoin7
import TwinJoin8
import TwinJoin9
import TwinJoin10
import TwinJoin11
import Residual

namespace TwinTable

def coverageList : List ℕ := [1, 2, 3, 4, 5] ++ keptJoin0 ++ keptJoin1 ++ keptJoin2 ++ keptJoin3 ++ keptJoin4 ++ keptJoin5 ++ keptJoin6 ++ keptJoin7 ++ keptJoin8 ++ keptJoin9 ++ keptJoin10 ++ keptJoin11
theorem registered_survivors : coverageList = Survivor9C0D.residualList := by decide +kernel

theorem all_candidates (t : ℕ) (hl : 1 ≤ t) (hu : t ≤ 5960313)
    (ht : mkTwins (90*t-1)) : t ∈ Survivor9C0D.residualList := by
  rw [← registered_survivors]
  simp only [coverageList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  by_cases hs : t < 6
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ((by omega)))))))))))))
  by_cases h0 : t < 500006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (join0_reduce t (by omega) h0 ht))))))))))))
  by_cases h1 : t < 1000006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (join1_reduce t (by omega) h1 ht)))))))))))
  by_cases h2 : t < 1500006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (join2_reduce t (by omega) h2 ht))))))))))
  by_cases h3 : t < 2000006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (join3_reduce t (by omega) h3 ht)))))))))
  by_cases h4 : t < 2500006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (join4_reduce t (by omega) h4 ht))))))))
  by_cases h5 : t < 3000006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (join5_reduce t (by omega) h5 ht)))))))
  by_cases h6 : t < 3500006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (join6_reduce t (by omega) h6 ht))))))
  by_cases h7 : t < 4000006
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (join7_reduce t (by omega) h7 ht)))))
  by_cases h8 : t < 4500006
  · exact Or.inl (Or.inl (Or.inl (Or.inr (join8_reduce t (by omega) h8 ht))))
  by_cases h9 : t < 5000006
  · exact Or.inl (Or.inl (Or.inr (join9_reduce t (by omega) h9 ht)))
  by_cases h10 : t < 5500006
  · exact Or.inl (Or.inr (join10_reduce t (by omega) h10 ht))
  exact Or.inr (join11_reduce t (by omega) (by omega) ht)

end TwinTable
