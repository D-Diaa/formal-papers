module

public import PaperLib.NumberTheory.ArithmeticFunction.MoebiusFixedPoint

/-!
# Kernel-Verified Finite Certificates for Möbius and von Mangoldt Sums

This module provides kernel-verified finite computational certificates up to $N_0 = 100{,}000$
for the unweighted Möbius reciprocal sum $m(X)$, the first-order Möbius logarithmic sum
$\check{m}_1^{(1)}(X, 1)$, and the first- and second-order von Mangoldt remainders $E_1(y)$ and
$E_2(c, y)$. All evaluations run in pure natural-number fixed-point arithmetic at scale
$S = 10^{12}$ built on `PaperLib.NumberTheory.ArithmeticFunction.MoebiusFixedPoint`, and all
results hold unconditionally under standard Lean axioms.

## Main results

- `PaperLib.ArithmeticFunction.checkMoebiusSum_one_one_le_of_le_cutoff`:
  $\check{m}_1^{(1)}(X, 1) \le 100303 / 100000$ for $1 \le X \le 100{,}000$.
- `PaperLib.ArithmeticFunction.abs_moebiusReciprocalSum_le_on_cutoff`:
  $|m(X)| \le 16 / 1000$ for $500 \le X \le 100{,}000$.
- `PaperLib.ArithmeticFunction.abs_checkMoebiusSum_sub_one_le_on_cutoff`:
  $|\check{m}_1^{(1)}(X, 1) - 1| \le 8 / 10000$ on $[500, 100{,}000]$ and $\le 15 / 10000$ on
  $[200, 100{,}000]$.
- `PaperLib.ArithmeticFunction.vonMangoldt_cutoff200_cert`: explicit bounds at $Y = 200$ for
  $S_\Lambda(200) + |E_1(200)|$ and $|E_2(c, 200)| + \int_1^{200} |E_1(y)| / y\,dy$.
- `PaperLib.ArithmeticFunction.vonMangoldtError_bins_cert`: certified piecewise bounds for
  $|E_1(y)|$ and $|E_2(c, y)|$ across the eight bins partitioning $[200, 100{,}000]$.

## References

- O. Ramaré, *Explicit estimates on several summatory functions involving the Moebius function*,
  Math. Comp. **84** (2015), no. 293, 1359–1387.
-/

public section

open scoped ArithmeticFunction ArithmeticFunction.Moebius BigOperators

namespace PaperLib.ArithmeticFunction

/-! ### 1. Checkpoints and Kernel-Verified Certificate Chunks -/

private def cp1 : CertAccState := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private def cp1000 : CertAccState :=
  ⟨1000, 6907755277427, 5827, 2623402499216, 2618990629438, 6882066598859, 7851997406235,
    7528, 6328751439105, 2241, 23658947743504, 21545⟩

private def cp2000 : CertAccState :=
  ⟨2000, 7600902426238, 90827, 2833569654830, 2830250099383, 8408001552995, 9382579232391,
    26668, 7021871096969, 6455, 28685459957669, 81171⟩

private def cp3000 : CertAccState :=
  ⟨3000, 8006367528063, 102827, 2954597696219, 2956257351138, 9352639585351, 10365608402229,
    51393, 7430419072239, 11631, 31873276309314, 159566⟩

private def cp5000 : CertAccState :=
  ⟨5000, 8517193147862, 126827, 3111413092929, 3110634875454, 10647897280857, 11641239137256,
    88628, 7939925526765, 18955, 36083304940605, 275458⟩

private def cp10000 : CertAccState :=
  ⟨10000, 9210340324677, 136827, 3320665230571, 3322747930336, 12502524454102, 13521734490156,
    148485, 8634639296889, 30030, 42241606931496, 458105⟩

private def cp18000 : CertAccState :=
  ⟨18000, 9798126985291, 152827, 3499954393110, 3500548821807, 14206270599617, 15212001534265,
    207163, 9221890299555, 40141, 47823639214261, 628138⟩

private def cp25000 : CertAccState :=
  ⟨25000, 10126631048700, 166827, 3599630071163, 3600437312014, 15199125821380, 16207258758150,
    245334, 9549702922063, 46424, 51089639685359, 733540⟩

private def cp35000 : CertAccState :=
  ⟨35000, 10463103280324, 186827, 3702196715942, 3702493007046, 16254891163543, 17258038589714,
    290462, 9886815641066, 53642, 54560453802978, 853694⟩

private def cp45000 : CertAccState :=
  ⟨45000, 10714417703640, 206827, 3778721646172, 3778792864567, 17065244441924, 18065935307405,
    329344, 10138380058482, 59680, 57224383894506, 953829⟩

private def cp50000 : CertAccState :=
  ⟨50000, 10819778216823, 216827, 3811066728429, 3810534601376, 17413465981379, 18407736262081,
    347590, 10242293743911, 62430, 58343366763612, 998530⟩

private def cp60000 : CertAccState :=
  ⟨60000, 11002099768639, 236827, 3865483374485, 3866831609842, 18007172113791, 19022011948869,
    383060, 10426640351470, 67845, 60354862884356, 1083341⟩

private def cp70000 : CertAccState :=
  ⟨70000, 11156250443485, 256827, 3913574503092, 3912514947965, 18539986087765, 19528136918364,
    413475, 10576969493616, 72245, 62020355106392, 1158705⟩

private def cp75000 : CertAccState :=
  ⟨75000, 11225243312460, 266827, 3934211751736, 3933757005745, 18770937815821, 19765845295007,
    428650, 10647887572887, 74539, 62813938692161, 1196474⟩

private def cp85000 : CertAccState :=
  ⟨85000, 11350406450411, 286827, 3972197472702, 3971867636559, 19199740038926, 20196008184633,
    459050, 10773131145447, 78971, 64227642486046, 1266987⟩

private def cp95000 : CertAccState :=
  ⟨95000, 11461632080518, 306827, 4005355940740, 4006410941231, 19577921847896, 20590035456814,
    489485, 10884872448452, 83375, 65502204683584, 1334616⟩

private def cp100001 : CertAccState :=
  ⟨100001, 11512935372352, 316829, 4021212180900, 4021699408547, 19760070577546, 20765655257351,
    504665, 10936262126051, 85554, 66092522430570, 1367277⟩

private theorem chunk_00_low :
    lowLoop cp1000 999 cp1.n cp1.L cp1.Lerr cp1.mPos cp1.mNeg cp1.mlogPos cp1.mlogNeg
      cp1.errMlog cp1.SL cp1.errSL cp1.Llog cp1.errLlog 0 = true := by decide +kernel

private theorem chunk_01 :
    steadyLoop 85 20700000000 520000000 cp2000 1000 cp1000.n cp1000.L cp1000.Lerr cp1000.mPos
      cp1000.mNeg cp1000.mlogPos cp1000.mlogNeg cp1000.errMlog cp1000.SL cp1000.errSL
      cp1000.Llog cp1000.errLlog = true := by decide +kernel

private theorem chunk_02 :
    steadyLoop 12 20700000000 520000000 cp3000 1000 cp2000.n cp2000.L cp2000.Lerr cp2000.mPos
      cp2000.mNeg cp2000.mlogPos cp2000.mlogNeg cp2000.errMlog cp2000.SL cp2000.errSL
      cp2000.Llog cp2000.errLlog = true := by decide +kernel

private theorem chunk_03 :
    steadyLoop 12 11700000000 440000000 cp5000 2000 cp3000.n cp3000.L cp3000.Lerr cp3000.mPos
      cp3000.mNeg cp3000.mlogPos cp3000.mlogNeg cp3000.errMlog cp3000.SL cp3000.errSL
      cp3000.Llog cp3000.errLlog = true := by decide +kernel

private theorem chunk_04 :
    steadyLoop 2 11700000000 440000000 cp10000 5000 cp5000.n cp5000.L cp5000.Lerr cp5000.mPos
      cp5000.mNeg cp5000.mlogPos cp5000.mlogNeg cp5000.errMlog cp5000.SL cp5000.errSL
      cp5000.Llog cp5000.errLlog = true := by decide +kernel

private theorem chunk_05 :
    steadyLoop 2 6900000000 260000000 cp18000 8000 cp10000.n cp10000.L cp10000.Lerr cp10000.mPos
      cp10000.mNeg cp10000.mlogPos cp10000.mlogNeg cp10000.errMlog cp10000.SL cp10000.errSL
      cp10000.Llog cp10000.errLlog = true := by decide +kernel

private theorem chunk_06 :
    steadyLoop 2 6900000000 260000000 cp25000 7000 cp18000.n cp18000.L cp18000.Lerr cp18000.mPos
      cp18000.mNeg cp18000.mlogPos cp18000.mlogNeg cp18000.errMlog cp18000.SL cp18000.errSL
      cp18000.Llog cp18000.errLlog = true := by decide +kernel

private theorem chunk_07 :
    steadyLoop 2 4100000000 190000000 cp35000 10000 cp25000.n cp25000.L cp25000.Lerr cp25000.mPos
      cp25000.mNeg cp25000.mlogPos cp25000.mlogNeg cp25000.errMlog cp25000.SL cp25000.errSL
      cp25000.Llog cp25000.errLlog = true := by decide +kernel

private theorem chunk_08 :
    steadyLoop 2 4100000000 190000000 cp45000 10000 cp35000.n cp35000.L cp35000.Lerr cp35000.mPos
      cp35000.mNeg cp35000.mlogPos cp35000.mlogNeg cp35000.errMlog cp35000.SL cp35000.errSL
      cp35000.Llog cp35000.errLlog = true := by decide +kernel

private theorem chunk_09 :
    steadyLoop 2 4100000000 190000000 cp50000 5000 cp45000.n cp45000.L cp45000.Lerr cp45000.mPos
      cp45000.mNeg cp45000.mlogPos cp45000.mlogNeg cp45000.errMlog cp45000.SL cp45000.errSL
      cp45000.Llog cp45000.errLlog = true := by decide +kernel

private theorem chunk_10 :
    steadyLoop 2 3500000000 180000000 cp60000 10000 cp50000.n cp50000.L cp50000.Lerr cp50000.mPos
      cp50000.mNeg cp50000.mlogPos cp50000.mlogNeg cp50000.errMlog cp50000.SL cp50000.errSL
      cp50000.Llog cp50000.errLlog = true := by decide +kernel

private theorem chunk_11 :
    steadyLoop 2 3500000000 180000000 cp70000 10000 cp60000.n cp60000.L cp60000.Lerr cp60000.mPos
      cp60000.mNeg cp60000.mlogPos cp60000.mlogNeg cp60000.errMlog cp60000.SL cp60000.errSL
      cp60000.Llog cp60000.errLlog = true := by decide +kernel

private theorem chunk_12 :
    steadyLoop 2 3500000000 180000000 cp75000 5000 cp70000.n cp70000.L cp70000.Lerr cp70000.mPos
      cp70000.mNeg cp70000.mlogPos cp70000.mlogNeg cp70000.errMlog cp70000.SL cp70000.errSL
      cp70000.Llog cp70000.errLlog = true := by decide +kernel

private theorem chunk_13 :
    steadyLoop 2 2400000000 140000000 cp85000 10000 cp75000.n cp75000.L cp75000.Lerr cp75000.mPos
      cp75000.mNeg cp75000.mlogPos cp75000.mlogNeg cp75000.errMlog cp75000.SL cp75000.errSL
      cp75000.Llog cp75000.errLlog = true := by decide +kernel

private theorem chunk_14 :
    steadyLoop 2 2400000000 140000000 cp95000 10000 cp85000.n cp85000.L cp85000.Lerr cp85000.mPos
      cp85000.mNeg cp85000.mlogPos cp85000.mlogNeg cp85000.errMlog cp85000.SL cp85000.errSL
      cp85000.Llog cp85000.errLlog = true := by decide +kernel

private theorem chunk_15 :
    steadyLoop 2 2400000000 140000000 cp100001 5001 cp95000.n cp95000.L cp95000.Lerr cp95000.mPos
      cp95000.mNeg cp95000.mlogPos cp95000.mlogNeg cp95000.errMlog cp95000.SL cp95000.errSL
      cp95000.Llog cp95000.errLlog = true := by decide +kernel

private theorem full_cert_master {c : ℝ}
    (hγ_lo : (57721 / 100000 : ℝ) ≤ Real.eulerMascheroniConstant)
    (hγ_hi : Real.eulerMascheroniConstant ≤ (57722 / 100000 : ℝ))
    (hc_lo : (18752 / 100000 : ℝ) ≤ c) (hc_hi : c ≤ (18759 / 100000 : ℝ)) :
    (vonMangoldtReciprocalSum 200 + |vonMangoldtErrorOne 200| ≤ 481 / 100 ∧
      |vonMangoldtErrorTwo c 200| +
        ∫ y in (1 : ℝ)..200, |vonMangoldtErrorOne y| / y ≤ 81 / 100) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 100000 →
      ArithmeticFunction.checkMoebiusSum 1 1 (m : ℝ) 1 ≤ 100303 / 100000) ∧
    (∀ m : ℕ, 500 ≤ m → m ≤ 100000 → |moebiusReciprocalSum (m : ℝ)| ≤ 16 / 1000) ∧
    (∀ m : ℕ, 500 ≤ m → m ≤ 100000 →
      |ArithmeticFunction.checkMoebiusSum 1 1 (m : ℝ) 1 - 1| ≤ 8 / 10000) ∧
    (∀ m : ℕ, 200 ≤ m → m ≤ 100000 →
      |ArithmeticFunction.checkMoebiusSum 1 1 (m : ℝ) 1 - 1| ≤ 15 / 10000) ∧
    (∀ {y : ℝ}, 200 ≤ y → y ≤ 400 →
      |vonMangoldtErrorOne y| ≤ 436 / 10000 ∧ |vonMangoldtErrorTwo c y| ≤ 139 / 100000) ∧
    (∀ {y : ℝ}, 400 ≤ y → y ≤ 1000 →
      |vonMangoldtErrorOne y| ≤ 256 / 10000 ∧ |vonMangoldtErrorTwo c y| ≤ 82 / 100000) ∧
    (∀ {y : ℝ}, 1000 ≤ y → y ≤ 3000 →
      |vonMangoldtErrorOne y| ≤ 207 / 10000 ∧ |vonMangoldtErrorTwo c y| ≤ 52 / 100000) ∧
    (∀ {y : ℝ}, 3000 ≤ y → y ≤ 10000 →
      |vonMangoldtErrorOne y| ≤ 117 / 10000 ∧ |vonMangoldtErrorTwo c y| ≤ 44 / 100000) ∧
    (∀ {y : ℝ}, 10000 ≤ y → y ≤ 25000 →
      |vonMangoldtErrorOne y| ≤ 69 / 10000 ∧ |vonMangoldtErrorTwo c y| ≤ 26 / 100000) ∧
    (∀ {y : ℝ}, 25000 ≤ y → y ≤ 50000 →
      |vonMangoldtErrorOne y| ≤ 41 / 10000 ∧ |vonMangoldtErrorTwo c y| ≤ 19 / 100000) ∧
    (∀ {y : ℝ}, 50000 ≤ y → y ≤ 75000 →
      |vonMangoldtErrorOne y| ≤ 35 / 10000 ∧ |vonMangoldtErrorTwo c y| ≤ 18 / 100000) ∧
    (∀ {y : ℝ}, 75000 ≤ y → y ≤ 100000 →
      |vonMangoldtErrorOne y| ≤ 24 / 10000 ∧ |vonMangoldtErrorTwo c y| ≤ 14 / 100000) := by
  have h0 := lowLoop_sound hγ_lo hγ_hi hc_lo hc_hi 999 cp1 0 rfl certAccInv_init
    (fun _ ↦ by simp [cp1]) chunk_00_low
  have h1 := steadyLoop_sound hγ_lo hγ_hi hc_lo hc_hi 1000 cp1000 (by decide) (by decide)
    (fun m hm _ ↦ artanhLogErr_le_of_ge.1 (by change 1000 ≤ m at hm; exact hm)) h0.1 chunk_01
  have h2 := steadyLoop_sound hγ_lo hγ_hi hc_lo hc_hi 1000 cp2000 (by decide) (by decide)
    (fun m hm _ ↦ artanhLogErr_le_of_ge.2.1 (by change 2000 ≤ m at hm; exact hm)) h1.1 chunk_02
  have h3 := steadyLoop_sound hγ_lo hγ_hi hc_lo hc_hi 2000 cp3000 (by decide) (by decide)
    (fun m hm _ ↦ artanhLogErr_le_of_ge.2.1 (by change 3000 ≤ m at hm; omega)) h2.1 chunk_03
  have h4 := steadyLoop_sound hγ_lo hγ_hi hc_lo hc_hi 5000 cp5000 (by decide) (by decide)
    (fun m hm _ ↦ artanhLogErr_le_of_ge.2.2 (by change 5000 ≤ m at hm; exact hm)) h3.1 chunk_04
  have h5 := steadyLoop_sound hγ_lo hγ_hi hc_lo hc_hi 8000 cp10000 (by decide) (by decide)
    (fun m hm _ ↦ artanhLogErr_le_of_ge.2.2 (by change 10000 ≤ m at hm; omega)) h4.1 chunk_05
  have h6 := steadyLoop_sound hγ_lo hγ_hi hc_lo hc_hi 7000 cp18000 (by decide) (by decide)
    (fun m hm _ ↦ artanhLogErr_le_of_ge.2.2 (by change 18000 ≤ m at hm; omega)) h5.1 chunk_06
  have h7 := steadyLoop_sound hγ_lo hγ_hi hc_lo hc_hi 10000 cp25000 (by decide) (by decide)
    (fun m hm _ ↦ artanhLogErr_le_of_ge.2.2 (by change 25000 ≤ m at hm; omega)) h6.1 chunk_07
  have h8 := steadyLoop_sound hγ_lo hγ_hi hc_lo hc_hi 10000 cp35000 (by decide) (by decide)
    (fun m hm _ ↦ artanhLogErr_le_of_ge.2.2 (by change 35000 ≤ m at hm; omega)) h7.1 chunk_08
  have h9 := steadyLoop_sound hγ_lo hγ_hi hc_lo hc_hi 5000 cp45000 (by decide) (by decide)
    (fun m hm _ ↦ artanhLogErr_le_of_ge.2.2 (by change 45000 ≤ m at hm; omega)) h8.1 chunk_09
  have h10 := steadyLoop_sound hγ_lo hγ_hi hc_lo hc_hi 10000 cp50000 (by decide) (by decide)
    (fun m hm _ ↦ artanhLogErr_le_of_ge.2.2 (by change 50000 ≤ m at hm; omega)) h9.1 chunk_10
  have h11 := steadyLoop_sound hγ_lo hγ_hi hc_lo hc_hi 10000 cp60000 (by decide) (by decide)
    (fun m hm _ ↦ artanhLogErr_le_of_ge.2.2 (by change 60000 ≤ m at hm; omega)) h10.1 chunk_11
  have h12 := steadyLoop_sound hγ_lo hγ_hi hc_lo hc_hi 5000 cp70000 (by decide) (by decide)
    (fun m hm _ ↦ artanhLogErr_le_of_ge.2.2 (by change 70000 ≤ m at hm; omega)) h11.1 chunk_12
  have h13 := steadyLoop_sound hγ_lo hγ_hi hc_lo hc_hi 10000 cp75000 (by decide) (by decide)
    (fun m hm _ ↦ artanhLogErr_le_of_ge.2.2 (by change 75000 ≤ m at hm; omega)) h12.1 chunk_13
  have h14 := steadyLoop_sound hγ_lo hγ_hi hc_lo hc_hi 10000 cp85000 (by decide) (by decide)
    (fun m hm _ ↦ artanhLogErr_le_of_ge.2.2 (by change 85000 ≤ m at hm; omega)) h13.1 chunk_14
  have h15 := steadyLoop_sound hγ_lo hγ_hi hc_lo hc_hi 5001 cp95000 (by decide) (by decide)
    (fun m hm _ ↦ artanhLogErr_le_of_ge.2.2 (by change 95000 ≤ m at hm; omega)) h14.1 chunk_15
  dsimp only [cp1, cp1000, cp2000, cp3000, cp5000, cp10000, cp18000, cp25000] at h0 h1 h2 h3 h4 h5
  dsimp only [cp18000, cp25000, cp35000, cp45000, cp50000] at h6 h7 h8 h9 h10
  dsimp only [cp50000, cp60000, cp70000, cp75000, cp85000, cp95000] at h10 h11 h12 h13 h14 h15
  have hHigh : ∀ m : ℕ, 1000 ≤ m → m ≤ 100000 →
      |moebiusReciprocalSum (m : ℝ)| ≤ 16 / 1000 ∧
      |ArithmeticFunction.checkMoebiusSum 1 1 (m : ℝ) 1 - 1| ≤ 8 / 10000 := by
    intro m hm1 hm2
    by_cases hA : m < 2000
    · exact ⟨(h1.2 m hm1 hA).1, (h1.2 m hm1 hA).2.1⟩
    by_cases hB : m < 3000
    · exact ⟨(h2.2 m (by omega) hB).1, (h2.2 m (by omega) hB).2.1⟩
    by_cases hC : m < 5000
    · exact ⟨(h3.2 m (by omega) hC).1, (h3.2 m (by omega) hC).2.1⟩
    by_cases hD : m < 10000
    · exact ⟨(h4.2 m (by omega) hD).1, (h4.2 m (by omega) hD).2.1⟩
    by_cases hE : m < 18000
    · exact ⟨(h5.2 m (by omega) hE).1, (h5.2 m (by omega) hE).2.1⟩
    by_cases hF : m < 25000
    · exact ⟨(h6.2 m (by omega) hF).1, (h6.2 m (by omega) hF).2.1⟩
    by_cases hG : m < 35000
    · exact ⟨(h7.2 m (by omega) hG).1, (h7.2 m (by omega) hG).2.1⟩
    by_cases hH : m < 45000
    · exact ⟨(h8.2 m (by omega) hH).1, (h8.2 m (by omega) hH).2.1⟩
    by_cases hI : m < 50000
    · exact ⟨(h9.2 m (by omega) hI).1, (h9.2 m (by omega) hI).2.1⟩
    by_cases hJ : m < 60000
    · exact ⟨(h10.2 m (by omega) hJ).1, (h10.2 m (by omega) hJ).2.1⟩
    by_cases hK : m < 70000
    · exact ⟨(h11.2 m (by omega) hK).1, (h11.2 m (by omega) hK).2.1⟩
    by_cases hL : m < 75000
    · exact ⟨(h12.2 m (by omega) hL).1, (h12.2 m (by omega) hL).2.1⟩
    by_cases hM : m < 85000
    · exact ⟨(h13.2 m (by omega) hM).1, (h13.2 m (by omega) hM).2.1⟩
    by_cases hN : m < 95000
    · exact ⟨(h14.2 m (by omega) hN).1, (h14.2 m (by omega) hN).2.1⟩
    exact ⟨(h15.2 m (by omega) (by omega)).1, (h15.2 m (by omega) (by omega)).2.1⟩
  have hS : (primorialScale : ℝ) = 1000000000000 := primorialScale_cast
  have hBin : ∀ {a b : ℕ} {e1 e2 : ℝ} {y : ℝ}, (a : ℝ) ≤ y → y ≤ (b : ℝ) →
      (∀ m, a ≤ m → m < b → ∀ z : ℝ, (m : ℝ) ≤ z → z < ((m + 1 : ℕ) : ℝ) →
        |vonMangoldtErrorOne z| ≤ e1 ∧ |vonMangoldtErrorTwo c z| ≤ e2) →
      (|vonMangoldtErrorOne (b : ℝ)| ≤ e1 ∧ |vonMangoldtErrorTwo c (b : ℝ)| ≤ e2) →
      |vonMangoldtErrorOne y| ≤ e1 ∧ |vonMangoldtErrorTwo c y| ≤ e2 := by
    intro a b e1 e2 y hya hyb hint hend
    by_cases hEq : y = (b : ℝ)
    · exact hEq ▸ hend
    · have hyPos : 0 ≤ y := le_trans (Nat.cast_nonneg a) hya
      exact hint ⌊y⌋₊ ((Nat.le_floor_iff hyPos).mpr hya)
        ((Nat.floor_lt hyPos).mpr (lt_of_le_of_ne hyb hEq))
        y (Nat.floor_le hyPos) (by simpa using Nat.lt_floor_add_one y)
  have hB7 : ∀ {y : ℝ}, 75000 ≤ y → y ≤ 100000 →
      |vonMangoldtErrorOne y| ≤ 24 / 10000 ∧ |vonMangoldtErrorTwo c y| ≤ 14 / 100000 := by
    intro y h1' h2'
    refine hBin (a := 75000) (b := 100000) (by norm_num; exact h1') (by norm_num; exact h2')
      (fun m hm1 hm2 z hz1 hz2 ↦ ?_) ?_
    · by_cases hA : m < 85000
      · have := (h13.2 m hm1 hA).2.2 z hz1 hz2; rw [hS] at this
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      by_cases hB : m < 95000
      · have := (h14.2 m (by omega) hB).2.2 z hz1 hz2; rw [hS] at this
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      · have := (h15.2 m (by omega) (by omega)).2.2 z hz1 hz2; rw [hS] at this
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · have := (h15.2 100000 (by omega) (by omega)).2.2 100000 (by norm_num) (by norm_num)
      rw [hS] at this; exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hB6 : ∀ {y : ℝ}, 50000 ≤ y → y ≤ 75000 →
      |vonMangoldtErrorOne y| ≤ 35 / 10000 ∧ |vonMangoldtErrorTwo c y| ≤ 18 / 100000 := by
    intro y h1' h2'
    refine hBin (a := 50000) (b := 75000) (by norm_num; exact h1') (by norm_num; exact h2')
      (fun m hm1 hm2 z hz1 hz2 ↦ ?_) ?_
    · by_cases hA : m < 60000
      · have := (h10.2 m hm1 hA).2.2 z hz1 hz2; rw [hS] at this
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      by_cases hB : m < 70000
      · have := (h11.2 m (by omega) hB).2.2 z hz1 hz2; rw [hS] at this
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      · have := (h12.2 m (by omega) hm2).2.2 z hz1 hz2; rw [hS] at this
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · have := hB7 (by norm_num : (75000 : ℝ) ≤ 75000) (by norm_num)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hB5 : ∀ {y : ℝ}, 25000 ≤ y → y ≤ 50000 →
      |vonMangoldtErrorOne y| ≤ 41 / 10000 ∧ |vonMangoldtErrorTwo c y| ≤ 19 / 100000 := by
    intro y h1' h2'
    refine hBin (a := 25000) (b := 50000) (by norm_num; exact h1') (by norm_num; exact h2')
      (fun m hm1 hm2 z hz1 hz2 ↦ ?_) ?_
    · by_cases hA : m < 35000
      · have := (h7.2 m hm1 hA).2.2 z hz1 hz2; rw [hS] at this
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      by_cases hB : m < 45000
      · have := (h8.2 m (by omega) hB).2.2 z hz1 hz2; rw [hS] at this
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      · have := (h9.2 m (by omega) hm2).2.2 z hz1 hz2; rw [hS] at this
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · have := hB6 (by norm_num : (50000 : ℝ) ≤ 50000) (by norm_num)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hB4 : ∀ {y : ℝ}, 10000 ≤ y → y ≤ 25000 →
      |vonMangoldtErrorOne y| ≤ 69 / 10000 ∧ |vonMangoldtErrorTwo c y| ≤ 26 / 100000 := by
    intro y h1' h2'
    refine hBin (a := 10000) (b := 25000) (by norm_num; exact h1') (by norm_num; exact h2')
      (fun m hm1 hm2 z hz1 hz2 ↦ ?_) ?_
    · by_cases hA : m < 18000
      · have := (h5.2 m hm1 hA).2.2 z hz1 hz2; rw [hS] at this
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      · have := (h6.2 m (by omega) hm2).2.2 z hz1 hz2; rw [hS] at this
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · have := hB5 (by norm_num : (25000 : ℝ) ≤ 25000) (by norm_num)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hB3 : ∀ {y : ℝ}, 3000 ≤ y → y ≤ 10000 →
      |vonMangoldtErrorOne y| ≤ 117 / 10000 ∧ |vonMangoldtErrorTwo c y| ≤ 44 / 100000 := by
    intro y h1' h2'
    refine hBin (a := 3000) (b := 10000) (by norm_num; exact h1') (by norm_num; exact h2')
      (fun m hm1 hm2 z hz1 hz2 ↦ ?_) ?_
    · by_cases hA : m < 5000
      · have := (h3.2 m hm1 hA).2.2 z hz1 hz2; rw [hS] at this
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      · have := (h4.2 m (by omega) hm2).2.2 z hz1 hz2; rw [hS] at this
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · have := hB4 (by norm_num : (10000 : ℝ) ≤ 10000) (by norm_num)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hB2 : ∀ {y : ℝ}, 1000 ≤ y → y ≤ 3000 →
      |vonMangoldtErrorOne y| ≤ 207 / 10000 ∧ |vonMangoldtErrorTwo c y| ≤ 52 / 100000 := by
    intro y h1' h2'
    refine hBin (a := 1000) (b := 3000) (by norm_num; exact h1') (by norm_num; exact h2')
      (fun m hm1 hm2 z hz1 hz2 ↦ ?_) ?_
    · by_cases hA : m < 2000
      · have := (h1.2 m hm1 hA).2.2 z hz1 hz2; rw [hS] at this
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      · have := (h2.2 m (by omega) hm2).2.2 z hz1 hz2; rw [hS] at this
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · have := hB3 (by norm_num : (3000 : ℝ) ≤ 3000) (by norm_num)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hB1 : ∀ {y : ℝ}, 400 ≤ y → y ≤ 1000 →
      |vonMangoldtErrorOne y| ≤ 256 / 10000 ∧ |vonMangoldtErrorTwo c y| ≤ 82 / 100000 := by
    intro y h1' h2'
    refine hBin (a := 400) (b := 1000) (by norm_num; exact h1') (by norm_num; exact h2')
      (fun m hm1 hm2 z hz1 hz2 ↦ ?_) ?_
    · have := (h0.2.2 m (by omega) hm2).2.2.2 (by omega) z hz1 hz2
      simp only [show ¬ m < 400 by omega, ↓reduceIte] at this; exact this
    · have := hB2 (by norm_num : (1000 : ℝ) ≤ 1000) (by norm_num)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hB0 : ∀ {y : ℝ}, 200 ≤ y → y ≤ 400 →
      |vonMangoldtErrorOne y| ≤ 436 / 10000 ∧ |vonMangoldtErrorTwo c y| ≤ 139 / 100000 := by
    intro y h1' h2'
    refine hBin (a := 200) (b := 400) (by norm_num; exact h1') (by norm_num; exact h2')
      (fun m hm1 hm2 z hz1 hz2 ↦ ?_) ?_
    · have := (h0.2.2 m (by omega) (by omega)).2.2.2 hm1 z hz1 hz2
      simp only [hm2, ↓reduceIte] at this; exact this
    · have := hB1 (by norm_num : (400 : ℝ) ≤ 400) (by norm_num)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  refine ⟨h0.2.1 (by decide), ?_, ?_, ?_, ?_, hB0, hB1, hB2, hB3, hB4, hB5, hB6, hB7⟩
  · intro m hm1 hm2
    by_cases hlt : m < 1000
    · exact (h0.2.2 m hm1 hlt).1
    · have := (abs_le.mp (hHigh m (by omega) hm2).2).2; linarith
  · intro m hm1 hm2
    by_cases hlt : m < 1000
    · exact ((h0.2.2 m (by omega) hlt).2.2.1 hm1).1
    · exact (hHigh m (by omega) hm2).1
  · intro m hm1 hm2
    by_cases hlt : m < 1000
    · exact ((h0.2.2 m (by omega) hlt).2.2.1 hm1).2
    · exact (hHigh m (by omega) hm2).2
  · intro m hm1 hm2
    by_cases hlt : m < 1000
    · exact (h0.2.2 m (by omega) hlt).2.1 hm1
    · exact le_trans (hHigh m (by omega) hm2).2 (by norm_num)

/-! ### 2. Public Finite-Cutoff Certificates -/

private theorem default_cert_params :
    (57721 / 100000 : ℝ) ≤ Real.eulerMascheroniConstant ∧
    Real.eulerMascheroniConstant ≤ (57722 / 100000 : ℝ) := by
  have h := eulerMascheroniConstant_tight_bounds
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Finite certificate: $\check{m}_1^{(1)}(X, 1) \le 100303 / 100000$ for all
$1 \le X \le 100{,}000$. -/
theorem checkMoebiusSum_one_one_le_of_le_cutoff {X : ℝ} (hX1 : 1 ≤ X) (hX : X ≤ 100000) :
    ArithmeticFunction.checkMoebiusSum 1 1 X 1 ≤ 100303 / 100000 := by
  have hγ := default_cert_params
  have hm := (full_cert_master (c := 18755 / 100000) hγ.1 hγ.2 (by norm_num) (by norm_num)).2.1
  by_cases hEq : X = 100000
  · rw [hEq]; exact hm 100000 (by omega) (le_refl _)
  · have hpos : 0 ≤ X := by linarith
    have hfl1 : 1 ≤ ⌊X⌋₊ := (Nat.le_floor_iff hpos).mpr (by simpa using hX1)
    have hfl2 : ⌊X⌋₊ < 100000 := (Nat.floor_lt hpos).mpr (lt_of_le_of_ne hX hEq)
    have hu := (checkMoebiusSum_unit_interval hfl1 (Nat.floor_le hpos)
      (by simpa using (Nat.lt_floor_add_one X).le)).2
    exact le_trans hu (max_le (hm ⌊X⌋₊ hfl1 (by omega)) (hm (⌊X⌋₊ + 1) (by omega) (by omega)))

/-- Finite certificate: $|m(X)| \le 16 / 1000$ for all $500 \le X \le 100{,}000$. -/
theorem abs_moebiusReciprocalSum_le_on_cutoff {X : ℝ} (hX1 : 500 ≤ X) (hX : X ≤ 100000) :
    |moebiusReciprocalSum X| ≤ 16 / 1000 := by
  have hγ := default_cert_params
  have hm := (full_cert_master (c := 18755 / 100000) hγ.1 hγ.2 (by norm_num) (by norm_num)).2.2.1
  have hpos : 0 ≤ X := by linarith
  rw [moebiusReciprocalSum_eq_floor X]
  exact hm ⌊X⌋₊ ((Nat.le_floor_iff hpos).mpr (by simpa using hX1))
    (by simpa using Nat.floor_mono hX)

/-- Finite certificate: $|\check{m}_1^{(1)}(X, 1) - 1| \le 8 / 10000$ on $[500, 100{,}000]$ and
$|\check{m}_1^{(1)}(X, 1) - 1| \le 15 / 10000$ on $[200, 100{,}000]$. -/
theorem abs_checkMoebiusSum_sub_one_le_on_cutoff :
    (∀ {X : ℝ}, 500 ≤ X → X ≤ 100000 →
      |ArithmeticFunction.checkMoebiusSum 1 1 X 1 - 1| ≤ 8 / 10000) ∧
    (∀ {X : ℝ}, 200 ≤ X → X ≤ 100000 →
      |ArithmeticFunction.checkMoebiusSum 1 1 X 1 - 1| ≤ 15 / 10000) := by
  have hγ := default_cert_params
  have hM := full_cert_master (c := 18755 / 100000) hγ.1 hγ.2 (by norm_num) (by norm_num)
  have h500 := hM.2.2.2.1
  have h200 := hM.2.2.2.2.1
  have aux : ∀ {A : ℕ} {B : ℝ}, 1 ≤ A →
      (∀ m : ℕ, A ≤ m → m ≤ 100000 →
        |ArithmeticFunction.checkMoebiusSum 1 1 (m : ℝ) 1 - 1| ≤ B) →
      ∀ {X : ℝ}, (A : ℝ) ≤ X → X ≤ 100000 →
        |ArithmeticFunction.checkMoebiusSum 1 1 X 1 - 1| ≤ B := by
    intro A B hA1 hInt X hX1 hX2
    by_cases hEq : X = 100000
    · rw [hEq]; exact hInt 100000 (by
        have : (A : ℝ) ≤ 100000 := le_trans hX1 hX2
        exact_mod_cast this) (le_refl _)
    · have hpos : 0 ≤ X := le_trans (Nat.cast_nonneg A) hX1
      have hfl1 : A ≤ ⌊X⌋₊ := (Nat.le_floor_iff hpos).mpr hX1
      have hfl2 : ⌊X⌋₊ < 100000 := (Nat.floor_lt hpos).mpr (lt_of_le_of_ne hX2 hEq)
      have hu := checkMoebiusSum_unit_interval (le_trans hA1 hfl1) (Nat.floor_le hpos)
        (by simpa using (Nat.lt_floor_add_one X).le)
      have hL := abs_le.mp (hInt ⌊X⌋₊ hfl1 (by omega))
      have hR := abs_le.mp (hInt (⌊X⌋₊ + 1) (by omega) (by omega))
      rw [abs_le]
      constructor
      · have hmin : 1 - B ≤ min (ArithmeticFunction.checkMoebiusSum 1 1 (⌊X⌋₊ : ℝ) 1)
            (ArithmeticFunction.checkMoebiusSum 1 1 ((⌊X⌋₊ + 1 : ℕ) : ℝ) 1) :=
          le_min (by linarith [hL.1]) (by linarith [hR.1])
        linarith [hu.1, hmin]
      · have hmax : max (ArithmeticFunction.checkMoebiusSum 1 1 (⌊X⌋₊ : ℝ) 1)
            (ArithmeticFunction.checkMoebiusSum 1 1 ((⌊X⌋₊ + 1 : ℕ) : ℝ) 1) ≤ 1 + B :=
          max_le (by linarith [hL.2]) (by linarith [hR.2])
        linarith [hu.2, hmax]
  exact ⟨fun h1 h2 ↦ aux (A := 500) (by omega) h500 (by simpa using h1) h2,
    fun h1 h2 ↦ aux (A := 200) (by omega) h200 (by simpa using h1) h2⟩

/-- Finite cutoff certificate at $Y = 200$ for $S_\Lambda(200) + |E_1(200)|$ and
$|E_2(c, 200)| + \int_1^{200} |E_1(y)| / y\,dy$. -/
theorem vonMangoldt_cutoff200_cert {c : ℝ}
    (hγ_lo : (57721 / 100000 : ℝ) ≤ Real.eulerMascheroniConstant)
    (hγ_hi : Real.eulerMascheroniConstant ≤ (57722 / 100000 : ℝ))
    (hc_lo : (18752 / 100000 : ℝ) ≤ c) (hc_hi : c ≤ (18759 / 100000 : ℝ)) :
    vonMangoldtReciprocalSum 200 + |vonMangoldtErrorOne 200| ≤ 481 / 100 ∧
    |vonMangoldtErrorTwo c 200| +
      ∫ y in (1 : ℝ)..200, |vonMangoldtErrorOne y| / y ≤ 81 / 100 :=
  (full_cert_master hγ_lo hγ_hi hc_lo hc_hi).1

/-- Certified piecewise bounds on $|E_1(y)|$ and $|E_2(c, y)|$ across the eight bins partitioning
$[200, 100{,}000]$. -/
theorem vonMangoldtError_bins_cert {c : ℝ}
    (hγ_lo : (57721 / 100000 : ℝ) ≤ Real.eulerMascheroniConstant)
    (hγ_hi : Real.eulerMascheroniConstant ≤ (57722 / 100000 : ℝ))
    (hc_lo : (18752 / 100000 : ℝ) ≤ c) (hc_hi : c ≤ (18759 / 100000 : ℝ)) :
    (∀ {y : ℝ}, 200 ≤ y → y ≤ 400 →
      |vonMangoldtErrorOne y| ≤ 436 / 10000 ∧ |vonMangoldtErrorTwo c y| ≤ 139 / 100000) ∧
    (∀ {y : ℝ}, 400 ≤ y → y ≤ 1000 →
      |vonMangoldtErrorOne y| ≤ 256 / 10000 ∧ |vonMangoldtErrorTwo c y| ≤ 82 / 100000) ∧
    (∀ {y : ℝ}, 1000 ≤ y → y ≤ 3000 →
      |vonMangoldtErrorOne y| ≤ 207 / 10000 ∧ |vonMangoldtErrorTwo c y| ≤ 52 / 100000) ∧
    (∀ {y : ℝ}, 3000 ≤ y → y ≤ 10000 →
      |vonMangoldtErrorOne y| ≤ 117 / 10000 ∧ |vonMangoldtErrorTwo c y| ≤ 44 / 100000) ∧
    (∀ {y : ℝ}, 10000 ≤ y → y ≤ 25000 →
      |vonMangoldtErrorOne y| ≤ 69 / 10000 ∧ |vonMangoldtErrorTwo c y| ≤ 26 / 100000) ∧
    (∀ {y : ℝ}, 25000 ≤ y → y ≤ 50000 →
      |vonMangoldtErrorOne y| ≤ 41 / 10000 ∧ |vonMangoldtErrorTwo c y| ≤ 19 / 100000) ∧
    (∀ {y : ℝ}, 50000 ≤ y → y ≤ 75000 →
      |vonMangoldtErrorOne y| ≤ 35 / 10000 ∧ |vonMangoldtErrorTwo c y| ≤ 18 / 100000) ∧
    (∀ {y : ℝ}, 75000 ≤ y → y ≤ 100000 →
      |vonMangoldtErrorOne y| ≤ 24 / 10000 ∧ |vonMangoldtErrorTwo c y| ≤ 14 / 100000) :=
  (full_cert_master hγ_lo hγ_hi hc_lo hc_hi).2.2.2.2.2

end PaperLib.ArithmeticFunction
