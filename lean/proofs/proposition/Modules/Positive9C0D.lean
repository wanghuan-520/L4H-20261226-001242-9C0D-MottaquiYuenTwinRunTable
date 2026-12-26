import Target
import PrimeData9C0D

namespace Positive9C0D

theorem certifyRun (t : ℕ) (h : Nat.Prime t)
    (h2 : 2 ∣ t^2+1) (h3 : 3 ∣ t^2+2)
    (hp : Nat.Prime ((t^2+1)/2)) (hq : Nat.Prime ((t^2+2)/3)) : mkRun t :=
  ⟨⟨t,t,h,h,pow_two t⟩,
    ⟨2,(t^2+1)/2,Nat.prime_two,hp,(Nat.mul_div_cancel' h2).symm⟩,
    ⟨3,(t^2+2)/3,Nat.prime_three,hq,(Nat.mul_div_cancel' h3).symm⟩⟩

theorem row661949 : mkTwins 661949 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 661949 p661949 (by decide) (by decide) p219088239301 p146058826201
  · exact certifyRun 661951 p661951 (by decide) (by decide) p219089563201 p146059708801
theorem row6142949 : mkTwins 6142949 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 6142949 p6142949 (by decide) (by decide) p18867911208301 p12578607472201
  · exact certifyRun 6142951 p6142951 (by decide) (by decide) p18867923494201 p12578615662801
theorem row8359919 : mkTwins 8359919 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 8359919 p8359919 (by decide) (by decide) p34944122843281 p23296081895521
  · exact certifyRun 8359921 p8359921 (by decide) (by decide) p34944139563121 p23296093042081
theorem row23304959 : mkTwins 23304959 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 23304959 p23304959 (by decide) (by decide) p271560556995841 p181040371330561
  · exact certifyRun 23304961 p23304961 (by decide) (by decide) p271560603605761 p181040402403841
theorem row68412959 : mkTwins 68412959 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 68412959 p68412959 (by decide) (by decide) p2340166479567841 p1560110986378561
  · exact certifyRun 68412961 p68412961 (by decide) (by decide) p2340166616393761 p1560111077595841
theorem row100319039 : mkTwins 100319039 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 100319039 p100319039 (by decide) (by decide) p5031954792941761 p3354636528627841
  · exact certifyRun 100319041 p100319041 (by decide) (by decide) p5031954993579841 p3354636662386561
theorem row118243259 : mkTwins 118243259 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 118243259 p118243259 (by decide) (by decide) p6990734149470541 p4660489432980361
  · exact certifyRun 118243261 p118243261 (by decide) (by decide) p6990734385957061 p4660489590638041
theorem row123338879 : mkTwins 123338879 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 123338879 p123338879 (by decide) (by decide) p7606239536488321 p5070826357658881
  · exact certifyRun 123338881 p123338881 (by decide) (by decide) p7606239783166081 p5070826522110721
theorem row149016059 : mkTwins 149016059 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 149016059 p149016059 (by decide) (by decide) p11102892919945741 p7401928613297161
  · exact certifyRun 149016061 p149016061 (by decide) (by decide) p11102893217977861 p7401928811985241
theorem row204394049 : mkTwins 204394049 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 204394049 p204394049 (by decide) (by decide) p20888463633307201 p13925642422204801
  · exact certifyRun 204394051 p204394051 (by decide) (by decide) p20888464042095301 p13925642694730201
theorem row256223249 : mkTwins 256223249 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 256223249 p256223249 (by decide) (by decide) p32825176664058001 p21883451109372001
  · exact certifyRun 256223251 p256223251 (by decide) (by decide) p32825177176504501 p21883451451003001
theorem row267444179 : mkTwins 267444179 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 267444179 p267444179 (by decide) (by decide) p35763194440492021 p23842129626994681
  · exact certifyRun 267444181 p267444181 (by decide) (by decide) p35763194975380381 p23842129983586921
theorem row272942279 : mkTwins 272942279 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 272942279 p272942279 (by decide) (by decide) p37248743832856921 p24832495888571281
  · exact certifyRun 272942281 p272942281 (by decide) (by decide) p37248744378741481 p24832496252494321
theorem row275106779 : mkTwins 275106779 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 275106779 p275106779 (by decide) (by decide) p37841869925877421 p25227913283918281
  · exact certifyRun 275106781 p275106781 (by decide) (by decide) p37841870476090981 p25227913650727321
theorem row300327749 : mkTwins 300327749 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 300327749 p300327749 (by decide) (by decide) p45098378409703501 p30065585606469001
  · exact certifyRun 300327751 p300327751 (by decide) (by decide) p45098379010359001 p30065586006906001
theorem row309117959 : mkTwins 309117959 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 309117959 p309117959 (by decide) (by decide) p47776956288162841 p31851304192108561
  · exact certifyRun 309117961 p309117961 (by decide) (by decide) p47776956906398761 p31851304604265841
theorem row315279719 : mkTwins 315279719 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 315279719 p315279719 (by decide) (by decide) p49700650606359481 p33133767070906321
  · exact certifyRun 315279721 p315279721 (by decide) (by decide) p49700651236918921 p33133767491279281
theorem row324789929 : mkTwins 324789929 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 324789929 p324789929 (by decide) (by decide) p52744248989912521 p35162832659941681
  · exact certifyRun 324789931 p324789931 (by decide) (by decide) p52744249639492381 p35162833092994921
theorem row332415269 : mkTwins 332415269 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 332415269 p332415269 (by decide) (by decide) p55249955532171181 p36833303688114121
  · exact certifyRun 332415271 p332415271 (by decide) (by decide) p55249956197001721 p36833304131334481
theorem row383760899 : mkTwins 383760899 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 383760899 p383760899 (by decide) (by decide) p73636213800644101 p49090809200429401
  · exact certifyRun 383760901 p383760901 (by decide) (by decide) p73636214568165901 p49090809712110601
theorem row433317419 : mkTwins 433317419 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 433317419 p433317419 (by decide) (by decide) p93881992804410781 p62587995202940521
  · exact certifyRun 433317421 p433317421 (by decide) (by decide) p93881993671045621 p62587995780697081
theorem row461601989 : mkTwins 461601989 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 461601989 p461601989 (by decide) (by decide) p106538198124378061 p71025465416252041
  · exact certifyRun 461601991 p461601991 (by decide) (by decide) p106538199047582041 p71025466031721361
theorem row484760429 : mkTwins 484760429 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 484760429 p484760429 (by decide) (by decide) p117496336762132021 p78330891174754681
  · exact certifyRun 484760431 p484760431 (by decide) (by decide) p117496337731652881 p78330891821101921
theorem row521416169 : mkTwins 521416169 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 521416169 p521416169 (by decide) (by decide) p135937410647318281 p90624940431545521
  · exact certifyRun 521416171 p521416171 (by decide) (by decide) p135937411690150621 p90624941126767081
theorem row536428169 : mkTwins 536428169 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact certifyRun 536428169 p536428169 (by decide) (by decide) p143877590248346281 p95918393498897521
  · exact certifyRun 536428171 p536428171 (by decide) (by decide) p143877591321202621 p95918394214135081

theorem positive : ∀ r, r ∈ mkValues → mkTwins r := by
  intro r h
  simp only [mkValues, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row661949
  · exact row6142949
  · exact row8359919
  · exact row23304959
  · exact row68412959
  · exact row100319039
  · exact row118243259
  · exact row123338879
  · exact row149016059
  · exact row204394049
  · exact row256223249
  · exact row267444179
  · exact row272942279
  · exact row275106779
  · exact row300327749
  · exact row309117959
  · exact row315279719
  · exact row324789929
  · exact row332415269
  · exact row383760899
  · exact row433317419
  · exact row461601989
  · exact row484760429
  · exact row521416169
  · exact row536428169

end Positive9C0D
