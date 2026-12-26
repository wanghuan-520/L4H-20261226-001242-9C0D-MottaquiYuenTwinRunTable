import TwinCover
import Mathlib.Tactic.NormNum.Prime

namespace TwinTable
def P7 : PeriodClass := ⟨7, 14, [1, 6]⟩
theorem P7_ok : P7.sound := ⟨by decide, by decide, by change Nat.Prime 7; norm_num, by decide +kernel⟩
def P11 : PeriodClass := ⟨11, 14, [1, 2, 5, 6, 9, 10]⟩
theorem P11_ok : P11.sound := ⟨by decide, by decide, by change Nat.Prime 11; norm_num, by decide +kernel⟩
def P13 : PeriodClass := ⟨13, 13, [1, 4, 6, 7, 9, 12]⟩
theorem P13_ok : P13.sound := ⟨by decide, by decide, by change Nat.Prime 13; norm_num, by decide +kernel⟩
def P17 : PeriodClass := ⟨17, 13, [1, 4, 5, 7, 8, 9, 10, 12, 13, 16]⟩
theorem P17_ok : P17.sound := ⟨by decide, by decide, by change Nat.Prime 17; norm_num, by decide +kernel⟩
def P19 : PeriodClass := ⟨19, 13, [1, 4, 9, 10, 15, 18]⟩
theorem P19_ok : P19.sound := ⟨by decide, by decide, by change Nat.Prime 19; norm_num, by decide +kernel⟩
def P23 : PeriodClass := ⟨23, 13, [11, 12]⟩
theorem P23_ok : P23.sound := ⟨by decide, by decide, by change Nat.Prime 23; norm_num, by decide +kernel⟩
def P29 : PeriodClass := ⟨29, 12, [6, 10, 14, 15, 19, 23]⟩
theorem P29_ok : P29.sound := ⟨by decide, by decide, by change Nat.Prime 29; norm_num, by decide +kernel⟩
def P31 : PeriodClass := ⟨31, 12, [10, 21]⟩
theorem P31_ok : P31.sound := ⟨by decide, by decide, by change Nat.Prime 31; norm_num, by decide +kernel⟩
def P37 : PeriodClass := ⟨37, 12, [2, 7, 12, 25, 30, 35]⟩
theorem P37_ok : P37.sound := ⟨by decide, by decide, by change Nat.Prime 37; norm_num, by decide +kernel⟩
def P41 : PeriodClass := ⟨41, 12, [1, 5, 9, 19, 22, 32, 36, 40]⟩
theorem P41_ok : P41.sound := ⟨by decide, by decide, by change Nat.Prime 41; norm_num, by decide +kernel⟩
def P43 : PeriodClass := ⟨43, 12, [7, 11, 15, 28, 32, 36]⟩
theorem P43_ok : P43.sound := ⟨by decide, by decide, by change Nat.Prime 43; norm_num, by decide +kernel⟩
def P47 : PeriodClass := ⟨47, 12, [12, 35]⟩
theorem P47_ok : P47.sound := ⟨by decide, by decide, by change Nat.Prime 47; norm_num, by decide +kernel⟩
def P53 : PeriodClass := ⟨53, 11, [8, 10, 25, 28, 43, 45]⟩
theorem P53_ok : P53.sound := ⟨by decide, by decide, by change Nat.Prime 53; norm_num, by decide +kernel⟩
def P59 : PeriodClass := ⟨59, 11, [5, 16, 19, 40, 43, 54]⟩
theorem P59_ok : P59.sound := ⟨by decide, by decide, by change Nat.Prime 59; norm_num, by decide +kernel⟩
def P61 : PeriodClass := ⟨61, 11, [8, 21, 27, 34, 40, 53]⟩
theorem P61_ok : P61.sound := ⟨by decide, by decide, by change Nat.Prime 61; norm_num, by decide +kernel⟩
def P67 : PeriodClass := ⟨67, 11, [2, 5, 32, 35, 62, 65]⟩
theorem P67_ok : P67.sound := ⟨by decide, by decide, by change Nat.Prime 67; norm_num, by decide +kernel⟩
def P71 : PeriodClass := ⟨71, 11, [15, 56]⟩
theorem P71_ok : P71.sound := ⟨by decide, by decide, by change Nat.Prime 71; norm_num, by decide +kernel⟩
def P73 : PeriodClass := ⟨73, 11, [23, 25, 30, 35, 36, 37, 38, 43, 48, 50]⟩
theorem P73_ok : P73.sound := ⟨by decide, by decide, by change Nat.Prime 73; norm_num, by decide +kernel⟩
def P79 : PeriodClass := ⟨79, 11, [36, 43]⟩
theorem P79_ok : P79.sound := ⟨by decide, by decide, by change Nat.Prime 79; norm_num, by decide +kernel⟩
def P83 : PeriodClass := ⟨83, 11, [12, 13, 37, 46, 70, 71]⟩
theorem P83_ok : P83.sound := ⟨by decide, by decide, by change Nat.Prime 83; norm_num, by decide +kernel⟩
def P89 : PeriodClass := ⟨89, 11, [1, 33, 35, 39, 41, 48, 50, 54, 56, 88]⟩
theorem P89_ok : P89.sound := ⟨by decide, by decide, by change Nat.Prime 89; norm_num, by decide +kernel⟩
def P97 : PeriodClass := ⟨97, 11, [3, 14, 30, 31, 39, 58, 66, 67, 83, 94]⟩
theorem P97_ok : P97.sound := ⟨by decide, by decide, by change Nat.Prime 97; norm_num, by decide +kernel⟩
def P101 : PeriodClass := ⟨101, 10, [1, 10, 46, 55, 91, 100]⟩
theorem P101_ok : P101.sound := ⟨by decide, by decide, by change Nat.Prime 101; norm_num, by decide +kernel⟩
def P103 : PeriodClass := ⟨103, 10, [8, 95]⟩
theorem P103_ok : P103.sound := ⟨by decide, by decide, by change Nat.Prime 103; norm_num, by decide +kernel⟩
def P107 : PeriodClass := ⟨107, 10, [17, 36, 44, 63, 71, 90]⟩
theorem P107_ok : P107.sound := ⟨by decide, by decide, by change Nat.Prime 107; norm_num, by decide +kernel⟩
def P109 : PeriodClass := ⟨109, 10, [19, 23, 27, 82, 86, 90]⟩
theorem P109_ok : P109.sound := ⟨by decide, by decide, by change Nat.Prime 109; norm_num, by decide +kernel⟩
def P113 : PeriodClass := ⟨113, 10, [6, 11, 35, 40, 54, 59, 73, 78, 102, 107]⟩
theorem P113_ok : P113.sound := ⟨by decide, by decide, by change Nat.Prime 113; norm_num, by decide +kernel⟩
def P127 : PeriodClass := ⟨127, 10, [24, 103]⟩
theorem P127_ok : P127.sound := ⟨by decide, by decide, by change Nat.Prime 127; norm_num, by decide +kernel⟩
def P131 : PeriodClass := ⟨131, 10, [16, 39, 60, 71, 92, 115]⟩
theorem P131_ok : P131.sound := ⟨by decide, by decide, by change Nat.Prime 131; norm_num, by decide +kernel⟩
def P137 : PeriodClass := ⟨137, 10, [27, 31, 35, 39, 40, 97, 98, 102, 106, 110]⟩
theorem P137_ok : P137.sound := ⟨by decide, by decide, by change Nat.Prime 137; norm_num, by decide +kernel⟩
def P139 : PeriodClass := ⟨139, 10, [1, 17, 33, 106, 122, 138]⟩
theorem P139_ok : P139.sound := ⟨by decide, by decide, by change Nat.Prime 139; norm_num, by decide +kernel⟩
def P149 : PeriodClass := ⟨149, 10, [22, 48, 74, 75, 101, 127]⟩
theorem P149_ok : P149.sound := ⟨by decide, by decide, by change Nat.Prime 149; norm_num, by decide +kernel⟩
def P151 : PeriodClass := ⟨151, 10, [52, 99]⟩
theorem P151_ok : P151.sound := ⟨by decide, by decide, by change Nat.Prime 151; norm_num, by decide +kernel⟩
def P157 : PeriodClass := ⟨157, 10, [16, 23, 75, 82, 134, 141]⟩
theorem P157_ok : P157.sound := ⟨by decide, by decide, by change Nat.Prime 157; norm_num, by decide +kernel⟩
def P163 : PeriodClass := ⟨163, 10, [2, 31, 67, 96, 132, 161]⟩
theorem P163_ok : P163.sound := ⟨by decide, by decide, by change Nat.Prime 163; norm_num, by decide +kernel⟩
def P167 : PeriodClass := ⟨167, 10, [13, 154]⟩
theorem P167_ok : P167.sound := ⟨by decide, by decide, by change Nat.Prime 167; norm_num, by decide +kernel⟩
def P173 : PeriodClass := ⟨173, 10, [25, 51, 72, 101, 122, 148]⟩
theorem P173_ok : P173.sound := ⟨by decide, by decide, by change Nat.Prime 173; norm_num, by decide +kernel⟩
def P179 : PeriodClass := ⟨179, 10, [2, 21, 25, 154, 158, 177]⟩
theorem P179_ok : P179.sound := ⟨by decide, by decide, by change Nat.Prime 179; norm_num, by decide +kernel⟩
def P181 : PeriodClass := ⟨181, 10, [2, 36, 40, 141, 145, 179]⟩
theorem P181_ok : P181.sound := ⟨by decide, by decide, by change Nat.Prime 181; norm_num, by decide +kernel⟩
def P191 : PeriodClass := ⟨191, 10, [87, 104]⟩
theorem P191_ok : P191.sound := ⟨by decide, by decide, by change Nat.Prime 191; norm_num, by decide +kernel⟩
def P193 : PeriodClass := ⟨193, 10, [15, 42, 54, 72, 84, 109, 121, 139, 151, 178]⟩
theorem P193_ok : P193.sound := ⟨by decide, by decide, by change Nat.Prime 193; norm_num, by decide +kernel⟩
def P197 : PeriodClass := ⟨197, 9, [33, 68, 81, 116, 129, 164]⟩
theorem P197_ok : P197.sound := ⟨by decide, by decide, by change Nat.Prime 197; norm_num, by decide +kernel⟩
def P199 : PeriodClass := ⟨199, 9, [42, 157]⟩
theorem P199_ok : P199.sound := ⟨by decide, by decide, by change Nat.Prime 199; norm_num, by decide +kernel⟩
def P211 : PeriodClass := ⟨211, 9, [62, 68, 74, 137, 143, 149]⟩
theorem P211_ok : P211.sound := ⟨by decide, by decide, by change Nat.Prime 211; norm_num, by decide +kernel⟩
def P223 : PeriodClass := ⟨223, 9, [57, 166]⟩
theorem P223_ok : P223.sound := ⟨by decide, by decide, by change Nat.Prime 223; norm_num, by decide +kernel⟩
def P227 : PeriodClass := ⟨227, 9, [20, 58, 96, 131, 169, 207]⟩
theorem P227_ok : P227.sound := ⟨by decide, by decide, by change Nat.Prime 227; norm_num, by decide +kernel⟩
def P229 : PeriodClass := ⟨229, 9, [9, 28, 47, 182, 201, 220]⟩
theorem P229_ok : P229.sound := ⟨by decide, by decide, by change Nat.Prime 229; norm_num, by decide +kernel⟩
def P233 : PeriodClass := ⟨233, 9, [1, 44, 53, 89, 92, 141, 144, 180, 189, 232]⟩
theorem P233_ok : P233.sound := ⟨by decide, by decide, by change Nat.Prime 233; norm_num, by decide +kernel⟩
def P239 : PeriodClass := ⟨239, 9, [77, 162]⟩
theorem P239_ok : P239.sound := ⟨by decide, by decide, by change Nat.Prime 239; norm_num, by decide +kernel⟩
def P241 : PeriodClass := ⟨241, 9, [62, 73, 83, 93, 104, 137, 148, 158, 168, 179]⟩
theorem P241_ok : P241.sound := ⟨by decide, by decide, by change Nat.Prime 241; norm_num, by decide +kernel⟩
def P251 : PeriodClass := ⟨251, 9, [1, 53, 107, 144, 198, 250]⟩
theorem P251_ok : P251.sound := ⟨by decide, by decide, by change Nat.Prime 251; norm_num, by decide +kernel⟩
def P257 : PeriodClass := ⟨257, 9, [20, 43, 55, 83, 95, 162, 174, 202, 214, 237]⟩
theorem P257_ok : P257.sound := ⟨by decide, by decide, by change Nat.Prime 257; norm_num, by decide +kernel⟩
def P263 : PeriodClass := ⟨263, 9, [38, 225]⟩
theorem P263_ok : P263.sound := ⟨by decide, by decide, by change Nat.Prime 263; norm_num, by decide +kernel⟩
def P269 : PeriodClass := ⟨269, 9, [3, 20, 26, 243, 249, 266]⟩
theorem P269_ok : P269.sound := ⟨by decide, by decide, by change Nat.Prime 269; norm_num, by decide +kernel⟩
def P271 : PeriodClass := ⟨271, 9, [3, 268]⟩
theorem P271_ok : P271.sound := ⟨by decide, by decide, by change Nat.Prime 271; norm_num, by decide +kernel⟩
def P277 : PeriodClass := ⟨277, 9, [40, 53, 133, 144, 224, 237]⟩
theorem P277_ok : P277.sound := ⟨by decide, by decide, by change Nat.Prime 277; norm_num, by decide +kernel⟩
def P281 : PeriodClass := ⟨281, 9, [69, 88, 94, 113, 128, 153, 168, 187, 193, 212]⟩
theorem P281_ok : P281.sound := ⟨by decide, by decide, by change Nat.Prime 281; norm_num, by decide +kernel⟩
def P283 : PeriodClass := ⟨283, 9, [14, 22, 58, 225, 261, 269]⟩
theorem P283_ok : P283.sound := ⟨by decide, by decide, by change Nat.Prime 283; norm_num, by decide +kernel⟩
def P293 : PeriodClass := ⟨293, 9, [122, 135, 140, 153, 158, 171]⟩
theorem P293_ok : P293.sound := ⟨by decide, by decide, by change Nat.Prime 293; norm_num, by decide +kernel⟩
def P307 : PeriodClass := ⟨307, 9, [58, 66, 125, 182, 241, 249]⟩
theorem P307_ok : P307.sound := ⟨by decide, by decide, by change Nat.Prime 307; norm_num, by decide +kernel⟩
def P311 : PeriodClass := ⟨311, 9, [38, 273]⟩
theorem P311_ok : P311.sound := ⟨by decide, by decide, by change Nat.Prime 311; norm_num, by decide +kernel⟩
def P313 : PeriodClass := ⟨313, 9, [9, 42, 80, 111, 151, 162, 202, 233, 271, 304]⟩
theorem P313_ok : P313.sound := ⟨by decide, by decide, by change Nat.Prime 313; norm_num, by decide +kernel⟩
def P317 : PeriodClass := ⟨317, 9, [40, 81, 122, 195, 236, 277]⟩
theorem P317_ok : P317.sound := ⟨by decide, by decide, by change Nat.Prime 317; norm_num, by decide +kernel⟩
def P331 : PeriodClass := ⟨331, 9, [58, 114, 161, 170, 217, 273]⟩
theorem P331_ok : P331.sound := ⟨by decide, by decide, by change Nat.Prime 331; norm_num, by decide +kernel⟩
def P337 : PeriodClass := ⟨337, 9, [39, 54, 62, 77, 161, 176, 260, 275, 283, 298]⟩
theorem P337_ok : P337.sound := ⟨by decide, by decide, by change Nat.Prime 337; norm_num, by decide +kernel⟩
def P347 : PeriodClass := ⟨347, 9, [27, 86, 140, 207, 261, 320]⟩
theorem P347_ok : P347.sound := ⟨by decide, by decide, by change Nat.Prime 347; norm_num, by decide +kernel⟩
def P349 : PeriodClass := ⟨349, 9, [145, 159, 173, 176, 190, 204]⟩
theorem P349_ok : P349.sound := ⟨by decide, by decide, by change Nat.Prime 349; norm_num, by decide +kernel⟩
def P353 : PeriodClass := ⟨353, 9, [27, 51, 74, 75, 176, 177, 278, 279, 302, 326]⟩
theorem P353_ok : P353.sound := ⟨by decide, by decide, by change Nat.Prime 353; norm_num, by decide +kernel⟩
def P359 : PeriodClass := ⟨359, 9, [4, 355]⟩
theorem P359_ok : P359.sound := ⟨by decide, by decide, by change Nat.Prime 359; norm_num, by decide +kernel⟩
def P367 : PeriodClass := ⟨367, 9, [53, 314]⟩
theorem P367_ok : P367.sound := ⟨by decide, by decide, by change Nat.Prime 367; norm_num, by decide +kernel⟩
def P373 : PeriodClass := ⟨373, 9, [3, 29, 61, 312, 344, 370]⟩
theorem P373_ok : P373.sound := ⟨by decide, by decide, by change Nat.Prime 373; norm_num, by decide +kernel⟩
def P379 : PeriodClass := ⟨379, 9, [45, 80, 174, 205, 299, 334]⟩
theorem P379_ok : P379.sound := ⟨by decide, by decide, by change Nat.Prime 379; norm_num, by decide +kernel⟩
def P383 : PeriodClass := ⟨383, 9, [183, 200]⟩
theorem P383_ok : P383.sound := ⟨by decide, by decide, by change Nat.Prime 383; norm_num, by decide +kernel⟩
def P389 : PeriodClass := ⟨389, 9, [16, 105, 134, 255, 284, 373]⟩
theorem P389_ok : P389.sound := ⟨by decide, by decide, by change Nat.Prime 389; norm_num, by decide +kernel⟩
def P397 : PeriodClass := ⟨397, 8, [36, 75, 114, 283, 322, 361]⟩
theorem P397_ok : P397.sound := ⟨by decide, by decide, by change Nat.Prime 397; norm_num, by decide +kernel⟩
def P401 : PeriodClass := ⟨401, 8, [49, 129, 141, 162, 174, 227, 239, 260, 272, 352]⟩
theorem P401_ok : P401.sound := ⟨by decide, by decide, by change Nat.Prime 401; norm_num, by decide +kernel⟩
def P409 : PeriodClass := ⟨409, 8, [50, 64, 147, 162, 164, 245, 247, 262, 345, 359]⟩
theorem P409_ok : P409.sound := ⟨by decide, by decide, by change Nat.Prime 409; norm_num, by decide +kernel⟩
def P419 : PeriodClass := ⟨419, 8, [106, 135, 164, 255, 284, 313]⟩
theorem P419_ok : P419.sound := ⟨by decide, by decide, by change Nat.Prime 419; norm_num, by decide +kernel⟩
def P421 : PeriodClass := ⟨421, 8, [140, 145, 150, 271, 276, 281]⟩
theorem P421_ok : P421.sound := ⟨by decide, by decide, by change Nat.Prime 421; norm_num, by decide +kernel⟩
def P431 : PeriodClass := ⟨431, 8, [91, 340]⟩
theorem P431_ok : P431.sound := ⟨by decide, by decide, by change Nat.Prime 431; norm_num, by decide +kernel⟩
def P433 : PeriodClass := ⟨433, 8, [2, 20, 75, 97, 178, 255, 336, 358, 413, 431]⟩
theorem P433_ok : P433.sound := ⟨by decide, by decide, by change Nat.Prime 433; norm_num, by decide +kernel⟩
def P439 : PeriodClass := ⟨439, 8, [200, 239]⟩
theorem P439_ok : P439.sound := ⟨by decide, by decide, by change Nat.Prime 439; norm_num, by decide +kernel⟩
def P443 : PeriodClass := ⟨443, 8, [49, 64, 79, 364, 379, 394]⟩
theorem P443_ok : P443.sound := ⟨by decide, by decide, by change Nat.Prime 443; norm_num, by decide +kernel⟩
def P449 : PeriodClass := ⟨449, 8, [5, 109, 119, 167, 177, 272, 282, 330, 340, 444]⟩
theorem P449_ok : P449.sound := ⟨by decide, by decide, by change Nat.Prime 449; norm_num, by decide +kernel⟩
def P457 : PeriodClass := ⟨457, 8, [52, 66, 91, 184, 223, 234, 273, 366, 391, 405]⟩
theorem P457_ok : P457.sound := ⟨by decide, by decide, by change Nat.Prime 457; norm_num, by decide +kernel⟩
def P461 : PeriodClass := ⟨461, 8, [148, 189, 210, 251, 272, 313]⟩
theorem P461_ok : P461.sound := ⟨by decide, by decide, by change Nat.Prime 461; norm_num, by decide +kernel⟩
def P463 : PeriodClass := ⟨463, 8, [36, 427]⟩
theorem P463_ok : P463.sound := ⟨by decide, by decide, by change Nat.Prime 463; norm_num, by decide +kernel⟩
def P467 : PeriodClass := ⟨467, 8, [100, 183, 192, 275, 284, 367]⟩
theorem P467_ok : P467.sound := ⟨by decide, by decide, by change Nat.Prime 467; norm_num, by decide +kernel⟩
def P479 : PeriodClass := ⟨479, 8, [165, 314]⟩
theorem P479_ok : P479.sound := ⟨by decide, by decide, by change Nat.Prime 479; norm_num, by decide +kernel⟩
def P487 : PeriodClass := ⟨487, 8, [92, 395]⟩
theorem P487_ok : P487.sound := ⟨by decide, by decide, by change Nat.Prime 487; norm_num, by decide +kernel⟩
def P491 : PeriodClass := ⟨491, 8, [60, 179, 192, 299, 312, 431]⟩
theorem P491_ok : P491.sound := ⟨by decide, by decide, by change Nat.Prime 491; norm_num, by decide +kernel⟩
def P499 : PeriodClass := ⟨499, 8, [34, 61, 156, 343, 438, 465]⟩
theorem P499_ok : P499.sound := ⟨by decide, by decide, by change Nat.Prime 499; norm_num, by decide +kernel⟩
def block0 : List PeriodClass := [P7, P11, P13, P17, P19, P23, P29, P31]
theorem block0_ok : ∀ b ∈ block0, b.sound := by
  simp only [block0, List.mem_cons, List.not_mem_nil, or_false]
  intro b hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P7_ok
  · exact P11_ok
  · exact P13_ok
  · exact P17_ok
  · exact P19_ok
  · exact P23_ok
  · exact P29_ok
  · exact P31_ok
def block1 : List PeriodClass := [P37, P41, P43, P47, P53, P59, P61, P67]
theorem block1_ok : ∀ b ∈ block1, b.sound := by
  simp only [block1, List.mem_cons, List.not_mem_nil, or_false]
  intro b hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P37_ok
  · exact P41_ok
  · exact P43_ok
  · exact P47_ok
  · exact P53_ok
  · exact P59_ok
  · exact P61_ok
  · exact P67_ok
def block2 : List PeriodClass := [P71, P73, P79, P83, P89, P97, P101, P103]
theorem block2_ok : ∀ b ∈ block2, b.sound := by
  simp only [block2, List.mem_cons, List.not_mem_nil, or_false]
  intro b hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P71_ok
  · exact P73_ok
  · exact P79_ok
  · exact P83_ok
  · exact P89_ok
  · exact P97_ok
  · exact P101_ok
  · exact P103_ok
def block3 : List PeriodClass := [P107, P109, P113, P127, P131, P137, P139, P149]
theorem block3_ok : ∀ b ∈ block3, b.sound := by
  simp only [block3, List.mem_cons, List.not_mem_nil, or_false]
  intro b hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P107_ok
  · exact P109_ok
  · exact P113_ok
  · exact P127_ok
  · exact P131_ok
  · exact P137_ok
  · exact P139_ok
  · exact P149_ok
def block4 : List PeriodClass := [P151, P157, P163, P167, P173, P179, P181, P191]
theorem block4_ok : ∀ b ∈ block4, b.sound := by
  simp only [block4, List.mem_cons, List.not_mem_nil, or_false]
  intro b hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P151_ok
  · exact P157_ok
  · exact P163_ok
  · exact P167_ok
  · exact P173_ok
  · exact P179_ok
  · exact P181_ok
  · exact P191_ok
def block5 : List PeriodClass := [P193, P197, P199, P211, P223, P227, P229, P233]
theorem block5_ok : ∀ b ∈ block5, b.sound := by
  simp only [block5, List.mem_cons, List.not_mem_nil, or_false]
  intro b hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P193_ok
  · exact P197_ok
  · exact P199_ok
  · exact P211_ok
  · exact P223_ok
  · exact P227_ok
  · exact P229_ok
  · exact P233_ok
def block6 : List PeriodClass := [P239, P241, P251, P257, P263, P269, P271, P277]
theorem block6_ok : ∀ b ∈ block6, b.sound := by
  simp only [block6, List.mem_cons, List.not_mem_nil, or_false]
  intro b hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P239_ok
  · exact P241_ok
  · exact P251_ok
  · exact P257_ok
  · exact P263_ok
  · exact P269_ok
  · exact P271_ok
  · exact P277_ok
def block7 : List PeriodClass := [P281, P283, P293, P307, P311, P313, P317, P331]
theorem block7_ok : ∀ b ∈ block7, b.sound := by
  simp only [block7, List.mem_cons, List.not_mem_nil, or_false]
  intro b hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P281_ok
  · exact P283_ok
  · exact P293_ok
  · exact P307_ok
  · exact P311_ok
  · exact P313_ok
  · exact P317_ok
  · exact P331_ok
def block8 : List PeriodClass := [P337, P347, P349, P353, P359, P367, P373, P379]
theorem block8_ok : ∀ b ∈ block8, b.sound := by
  simp only [block8, List.mem_cons, List.not_mem_nil, or_false]
  intro b hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P337_ok
  · exact P347_ok
  · exact P349_ok
  · exact P353_ok
  · exact P359_ok
  · exact P367_ok
  · exact P373_ok
  · exact P379_ok
def block9 : List PeriodClass := [P383, P389, P397, P401, P409, P419, P421, P431]
theorem block9_ok : ∀ b ∈ block9, b.sound := by
  simp only [block9, List.mem_cons, List.not_mem_nil, or_false]
  intro b hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P383_ok
  · exact P389_ok
  · exact P397_ok
  · exact P401_ok
  · exact P409_ok
  · exact P419_ok
  · exact P421_ok
  · exact P431_ok
def block10 : List PeriodClass := [P433, P439, P443, P449, P457, P461, P463, P467]
theorem block10_ok : ∀ b ∈ block10, b.sound := by
  simp only [block10, List.mem_cons, List.not_mem_nil, or_false]
  intro b hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P433_ok
  · exact P439_ok
  · exact P443_ok
  · exact P449_ok
  · exact P457_ok
  · exact P461_ok
  · exact P463_ok
  · exact P467_ok
def block11 : List PeriodClass := [P479, P487, P491, P499]
theorem block11_ok : ∀ b ∈ block11, b.sound := by
  simp only [block11, List.mem_cons, List.not_mem_nil, or_false]
  intro b hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact P479_ok
  · exact P487_ok
  · exact P491_ok
  · exact P499_ok
def classes : List PeriodClass := block0 ++ (block1 ++ (block2 ++ (block3 ++ (block4 ++ (block5 ++ (block6 ++ (block7 ++ (block8 ++ (block9 ++ (block10 ++ (block11)))))))))))
theorem classes_ok : ∀ b ∈ classes, b.sound := by
  intro b hb
  simp only [classes, List.mem_append] at hb
  rcases hb with h | h | h | h | h | h | h | h | h | h | h | h
  · exact block0_ok _ h
  · exact block1_ok _ h
  · exact block2_ok _ h
  · exact block3_ok _ h
  · exact block4_ok _ h
  · exact block5_ok _ h
  · exact block6_ok _ h
  · exact block7_ok _ h
  · exact block8_ok _ h
  · exact block9_ok _ h
  · exact block10_ok _ h
  · exact block11_ok _ h
end TwinTable
