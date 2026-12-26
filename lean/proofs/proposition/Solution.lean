import Target
import Positive9C0D
import WindowUnion

theorem wishpool_solution : wishpool_target_prop := by
  intro r hr
  refine ⟨fun h => ?_, Positive9C0D.positive r⟩
  have hw := TwinForms.all_wheel90 h
  let s := (r+1)/90
  have he : 90*s-1 = r := by dsimp [s]; omega
  have hs : 1 ≤ s := by dsimp [s]; omega
  have hu : s ≤ 5960313 := by dsimp [s]; omega
  have ht : mkTwins (90*s-1) := by rwa [he]
  have hr' := TwinTable.all_candidates s hs hu ht
  have hall := Survivor9C0D.residualCase s hr' ht
  rwa [he] at hall
