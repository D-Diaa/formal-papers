module

public import PaperLib.Analysis.TranslationalTiling.Periodicity

import PaperLib.Analysis.Fourier.IdempotentMeasure.BohrCompactification
import PaperLib.Analysis.TranslationalTiling.CosetRingTiling
import PaperLib.Analysis.TranslationalTiling.ExponentialSumSpectrum
import PaperLib.Analysis.TranslationalTiling.FejerJensenSpectrum
import PaperLib.Analysis.TranslationalTiling.UniformDensity
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Structure of Compactly Supported 1D `L¹` Translational Tilings (`[KL96]`)

Pure-proof under standard Lean axioms of the Kolountzakis--Lagarias structure theorem for
one-dimensional compactly
supported nonnegative `L¹` translational tilings (`HasCompactSupportL1TilingDisjointAP`): if
`T ⊆ ℝ` is countable and `φ ∈ L¹(ℝ)` is compactly supported and nonnegative a.e. with
`∑' t : T, φ (x - t) = 1` for a.e. `x ∈ ℝ`, then `T` is a finite disjoint union of arithmetic
progressions `T = ⨆ j, (a_j ℤ + b_j)` (`a_j > 0`).

The proof follows `[KL96]`:
1. **Uniform density and local finiteness**: `UniformDensity` gives `D = (∫ φ)⁻¹ > 0` and a
   uniform bound `#(T ∩ [x, x + 1)) ≤ K_T`.
2. **Distributional spectral annihilation**: for any compactly supported Schwartz function `ψ`
   disjoint from `{ξ | 𝓕 φℂ (-ξ) = 0}`, the quotient `ψ / 𝓕 φℂ (-·)` is smooth and compactly
   supported; Fubini and `integral_tsum` yield `∑' t : T, (𝓕⁻ ψ) t = D * ψ 0`.
3. **Finite spectrum via Fejér--Schwartz and Jensen**: `g_R(x) := ∑' t : T, K_R (x - t)` for the
   band-limited Fejér kernel `K_R` has spectrum contained in the finite set
   `Z_R = {0} ∪ {-ξ | |ξ| ≤ R ∧ 𝓕 φℂ ξ = 0}`, which has cardinality `≤ C_J * R + 1` by
   `FejerJensenSpectrum.card_zeros_complexFourierIntegral_le`. Hence `g_R` is a finite
   exponential sum via
   `ExponentialSumSpectrum.exists_eq_sum_fourierChar_of_integral_schwartz_eq_zero`.
4. **Parseval + Cauchy--Schwarz + Eberlein `ℓ¹` bound**: the mean-square Parseval average of `g_R`
   is bounded by `M₁ * D * (∫ K₁) / R`; Cauchy--Schwarz against `#Z_R ≤ C_J * R + 1` gives an
   `R`-uniform `ℓ¹` bound `∑ |c_λ| ≤ M₀`.
5. **Bohr--Cohen coset-ring reduction**: letting `R → ∞` gives the Eberlein trigonometric polynomial
   bound for `1_T`, so `BohrReal.mem_addCosetRing_of_iSup_real_bound` places `T` in the coset
   ring, and `CosetRingTiling.isDisjointUnionArithProg_of_isBoolCombAddCosets_of_tilesAtLevelAE`
   concludes `IsDisjointUnionArithProg T`.

## Main declarations

* `MeasureTheory.hasCompactSupportL1TilingDisjointAP`: pure-proof under standard Lean axioms of
  `HasCompactSupportL1TilingDisjointAP`.
* `MeasureTheory.isDisjointUnionArithProg_of_hasCompactSupport_tilesAtLevelAE`: direct theorem form.
* `MeasureTheory.isPeriodicSet_of_hasCompactSupport_tilesAtLevelAE_of_uniformlyDiscrete`:
  periodicity corollary under uniform discreteness.
* `MeasureTheory.compactSupportL1TilingDisjointAP_witness_indicator_Ico`,
  `MeasureTheory.not_isDisjointUnionArithProg_singleton_zero`: positive and negative witnesses.
-/

@[expose] public section
noncomputable section

open Complex Filter Metric Set
open scoped ContDiff FourierTransform Pointwise RealInnerProductSpace SchwartzMap Topology

namespace MeasureTheory

/-! ### 1. Uniform Local Finiteness and `ℤ`-Block Estimates -/

section LocalFiniteness

private lemma exists_uniform_ncard_Ico_one_le {T : Set ℝ} {D : ℝ}
    (hD : HasUniformDensityReal T D) :
    ∃ K_T : ℝ, 0 ≤ K_T ∧ ∀ x : ℝ,
      (T ∩ Set.Ico x (x + 1)).Finite ∧ ((T ∩ Set.Ico x (x + 1)).ncard : ℝ) ≤ K_T := by
  obtain ⟨R₀, _, hR₀⟩ := hD 1 zero_lt_one
  set r₀ : ℝ := max R₀ 1
  have hr₀_ge1 : 1 ≤ r₀ := le_max_right R₀ 1
  have hr₀_geR : R₀ ≤ r₀ := le_max_left R₀ 1
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le zero_lt_one hr₀_ge1
  have hD_nn : 0 ≤ D := hD.nonneg
  refine ⟨(D + 1) * r₀, by positivity, fun x ↦ ?_⟩
  obtain ⟨hfin, hbd⟩ := hR₀ r₀ hr₀_geR x
  have hsub : T ∩ Set.Ico x (x + 1) ⊆ T ∩ Set.Icc x (x + r₀) :=
    Set.inter_subset_inter_right T (Set.Ico_subset_Icc_self.trans
      (Set.Icc_subset_Icc_right (by linarith)))
  refine ⟨hfin.subset hsub, ?_⟩
  have hnc1 : ((T ∩ Set.Ico x (x + 1)).ncard : ℝ) ≤ ((T ∩ Set.Icc x (x + r₀)).ncard : ℝ) :=
    Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin)
  have hnc2 : ((T ∩ Set.Icc x (x + r₀)).ncard : ℝ) / r₀ < D + 1 := by
    linarith [(abs_lt.mp hbd).2]
  have hnc3 : ((T ∩ Set.Icc x (x + r₀)).ncard : ℝ) ≤ (D + 1) * r₀ :=
    (div_lt_iff₀ hr₀_pos).mp hnc2 |>.le
  exact hnc1.trans hnc3

private lemma finite_inter_Icc_of_ncard_Ico_one {T : Set ℝ}
    (hlf : ∀ x : ℝ, (T ∩ Set.Ico x (x + 1)).Finite) (a b : ℝ) :
    (T ∩ Set.Icc a b).Finite := by
  let n : ℕ := ⌈max (b - a) 0⌉₊ + 1
  refine ((Finset.range n).finite_toSet.biUnion fun k _ ↦ hlf (a + (k : ℝ))).subset ?_
  rintro x ⟨hxT, hax, hxb⟩
  let k : ℕ := ⌊x - a⌋₊
  have hk_lt : k < n := by
    have h1 : (k : ℝ) ≤ x - a := Nat.floor_le (sub_nonneg.mpr hax)
    have h2 : x - a ≤ (⌈max (b - a) 0⌉₊ : ℝ) :=
      (by linarith : x - a ≤ b - a).trans ((le_max_left _ _).trans (Nat.le_ceil _))
    have h3 : k ≤ ⌈max (b - a) 0⌉₊ := by exact_mod_cast h1.trans h2
    omega
  exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk_lt, hxT,
    by linarith [Nat.floor_le (sub_nonneg.mpr hax)], by linarith [Nat.lt_floor_add_one (x - a)]⟩

private lemma ncard_inter_Icc_le_of_ncard_Ico_one {T : Set ℝ} {K_T : ℝ} (hK : 0 ≤ K_T)
    (hlf : ∀ x : ℝ, (T ∩ Set.Ico x (x + 1)).Finite ∧ ((T ∩ Set.Ico x (x + 1)).ncard : ℝ) ≤ K_T)
    (a b : ℝ) (hab : a ≤ b) :
    ((T ∩ Set.Icc a b).ncard : ℝ) ≤ (b - a + 1) * K_T := by
  let n : ℕ := ⌊b - a⌋₊ + 1
  have hcov :
      T ∩ Set.Icc a b ⊆
        ⋃ k ∈ Finset.range n, (T ∩ Set.Ico (a + (k : ℝ)) (a + (k : ℝ) + 1)) := by
    rintro x ⟨hxT, hax, hxb⟩
    let k : ℕ := ⌊x - a⌋₊
    have hk_lt : k < n := by
      have h1 : k ≤ ⌊b - a⌋₊ := Nat.floor_mono (by linarith)
      omega
    exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk_lt, hxT,
      by linarith [Nat.floor_le (sub_nonneg.mpr hax)], by linarith [Nat.lt_floor_add_one (x - a)]⟩
  have hfin_u :
      (⋃ k ∈ Finset.range n, (T ∩ Set.Ico (a + (k : ℝ)) (a + (k : ℝ) + 1))).Finite :=
    (Finset.range n).finite_toSet.biUnion fun k _ ↦ (hlf _).1
  have hle1 : (T ∩ Set.Icc a b).ncard ≤
      (⋃ k ∈ Finset.range n, (T ∩ Set.Ico (a + (k : ℝ)) (a + (k : ℝ) + 1))).ncard :=
    Set.ncard_le_ncard hcov hfin_u
  have hle2 : (⋃ k ∈ Finset.range n, (T ∩ Set.Ico (a + (k : ℝ)) (a + (k : ℝ) + 1))).ncard ≤
      ∑ k ∈ Finset.range n, (T ∩ Set.Ico (a + (k : ℝ)) (a + (k : ℝ) + 1)).ncard := by
    classical
    have h_aux : ∀ s : Finset ℕ,
        (⋃ k ∈ s, (T ∩ Set.Ico (a + (k : ℝ)) (a + (k : ℝ) + 1))).ncard ≤
          ∑ k ∈ s, (T ∩ Set.Ico (a + (k : ℝ)) (a + (k : ℝ) + 1)).ncard := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k s hks ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert hks]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
    exact h_aux (Finset.range n)
  have hsum : ((∑ k ∈ Finset.range n,
      (T ∩ Set.Ico (a + (k : ℝ)) (a + (k : ℝ) + 1)).ncard : ℕ) : ℝ) ≤ (n : ℝ) * K_T := by
    push_cast
    calc ∑ k ∈ Finset.range n, ((T ∩ Set.Ico (a + (k : ℝ)) (a + (k : ℝ) + 1)).ncard : ℝ)
        ≤ ∑ _ ∈ Finset.range n, K_T := Finset.sum_le_sum fun k _ ↦ (hlf _).2
      _ = (n : ℝ) * K_T := by simp
  have hn_le : (n : ℝ) ≤ b - a + 1 := by
    have hfl : (⌊b - a⌋₊ : ℝ) ≤ b - a := Nat.floor_le (sub_nonneg.mpr hab)
    push_cast [n]
    linarith
  calc ((T ∩ Set.Icc a b).ncard : ℝ)
      ≤ ((∑ k ∈ Finset.range n,
          (T ∩ Set.Ico (a + (k : ℝ)) (a + (k : ℝ) + 1)).ncard : ℕ) : ℝ) := by
          exact_mod_cast hle1.trans hle2
    _ ≤ (n : ℝ) * K_T := hsum
    _ ≤ (b - a + 1) * K_T := mul_le_mul_of_nonneg_right hn_le hK

private lemma summable_int_inv_one_add_max_abs_sub_sq (m : ℝ) :
    Summable fun k : ℤ ↦ (1 + (max (|(k : ℝ)| - m) 0) ^ 2)⁻¹ := by
  have h_nat : Summable fun n : ℕ ↦ (1 + (max ((n : ℝ) - m) 0) ^ 2)⁻¹ := by
    have h1 : Summable fun n : ℕ ↦ (4 : ℝ) * (1 / ((n : ℝ) ^ 2)) :=
      (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 4
    refine Summable.of_norm_bounded_eventually_nat h1 ?_
    let K₀ : ℕ := ⌈2 * max m 0⌉₊ + 1
    filter_upwards [eventually_ge_atTop K₀] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_ge : 2 * max m 0 ≤ n := by
      have hceil : (⌈2 * max m 0⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈2 * max m 0⌉₊ ≤ n)
      exact (Nat.le_ceil _).trans hceil
    have hsub_ge : (n : ℝ) / 2 ≤ (n : ℝ) - m := by linarith [le_max_left m 0]
    have hmax_ge : (n : ℝ) / 2 ≤ max ((n : ℝ) - m) 0 := hsub_ge.trans (le_max_left _ _)
    have hsq_ge : (n : ℝ) ^ 2 / 4 ≤ 1 + (max ((n : ℝ) - m) 0) ^ 2 := by
      have hsq : ((n : ℝ) / 2) ^ 2 ≤ (max ((n : ℝ) - m) 0) ^ 2 := by
        nlinarith [le_max_right ((n : ℝ) - m) 0]
      linarith
    rw [Real.norm_of_nonneg (by positivity)]
    calc (1 + (max ((n : ℝ) - m) 0) ^ 2)⁻¹
        ≤ ((n : ℝ) ^ 2 / 4)⁻¹ := inv_anti₀ (by positivity) hsq_ge
      _ = 4 * (1 / ((n : ℝ) ^ 2)) := by ring
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · simpa [Nat.abs_cast] using h_nat
  · simpa [abs_neg, Nat.abs_cast] using h_nat

private lemma summable_and_tsum_inv_one_add_max_abs_sub_sq {T : Set ℝ} {K_T : ℝ}
    (hlf : ∀ x : ℝ, (T ∩ Set.Ico x (x + 1)).Finite ∧ ((T ∩ Set.Ico x (x + 1)).ncard : ℝ) ≤ K_T)
    (x₀ m : ℝ) :
    Summable (fun t : T ↦ (1 + (max (|x₀ - t.1| - m) 0) ^ 2)⁻¹) ∧
      ∑' t : T, (1 + (max (|x₀ - t.1| - m) 0) ^ 2)⁻¹ ≤
        K_T * ∑' k : ℤ, (1 + (max (|(k : ℝ)| - (m + 1)) 0) ^ 2)⁻¹ := by
  classical
  let P (k : ℤ) := ↥(T ∩ Set.Ico (x₀ + (k : ℝ)) (x₀ + (k : ℝ) + 1))
  let e : T ≃ Σ k : ℤ, P k :=
    { toFun t := ⟨⌊t.1 - x₀⌋, ⟨t.1, t.2,
        by linarith [Int.floor_le (t.1 - x₀)], by linarith [Int.lt_floor_add_one (t.1 - x₀)]⟩⟩
      invFun p := ⟨p.2.1, p.2.2.1⟩
      left_inv t := by ext; rfl
      right_inv p := by
        rcases p with ⟨k, ⟨t, htT, hlo, hhi⟩⟩
        have hk : ⌊t - x₀⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        dsimp
        refine Sigma.ext hk ?_
        rw [Subtype.heq_iff_coe_eq (fun _ ↦ by simp [hk])] }
  let f : (Σ k : ℤ, P k) → ℝ := fun p ↦ (1 + (max (|x₀ - p.2.1| - m) 0) ^ 2)⁻¹
  let b : ℤ → ℝ := fun k ↦ (1 + (max (|(k : ℝ)| - (m + 1)) 0) ^ 2)⁻¹
  have hb_summ : Summable (fun k : ℤ ↦ K_T * b k) :=
    (summable_int_inv_one_add_max_abs_sub_sq (m + 1)).mul_left K_T
  have hle_term (k : ℤ) (p : P k) : f ⟨k, p⟩ ≤ b k := by
    have hp := p.2.2
    have hdiff : |(p.1 - x₀) - (k : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have hge : |(k : ℝ)| - (m + 1) ≤ |x₀ - p.1| - m := by
      rw [abs_sub_comm x₀ p.1]
      have htri2 : |(k : ℝ)| ≤ |p.1 - x₀| + 1 := by
        have hadd := abs_add_le (p.1 - x₀) ((k : ℝ) - (p.1 - x₀))
        have hdiff2 : |(k : ℝ) - (p.1 - x₀)| ≤ 1 := by
          rw [abs_sub_comm] at hdiff; exact hdiff
        have hsum_id : (p.1 - x₀) + ((k : ℝ) - (p.1 - x₀)) = (k : ℝ) := by ring
        rw [hsum_id] at hadd
        linarith
      linarith
    have hmax : max (|(k : ℝ)| - (m + 1)) 0 ≤ max (|x₀ - p.1| - m) 0 :=
      max_le_max hge le_rfl
    have hsq : (max (|(k : ℝ)| - (m + 1)) 0) ^ 2 ≤ (max (|x₀ - p.1| - m) 0) ^ 2 := by
      nlinarith [le_max_right (|(k : ℝ)| - (m + 1)) 0, le_max_right (|x₀ - p.1| - m) 0]
    exact inv_anti₀ (by positivity) (by linarith)
  have hinner_summ (k : ℤ) : Summable (fun p : P k ↦ f ⟨k, p⟩) := by
    have : Finite (P k) := (hlf (x₀ + (k : ℝ))).1.to_subtype
    exact Summable.of_finite
  have hinner_le (k : ℤ) : ∑' p : P k, f ⟨k, p⟩ ≤ K_T * b k := by
    have : Finite (P k) := (hlf (x₀ + (k : ℝ))).1.to_subtype
    let ft : Fintype (P k) := Fintype.ofFinite (P k)
    rw [tsum_fintype]
    calc ∑ p : P k, f ⟨k, p⟩
        ≤ ∑ _ : P k, b k := Finset.sum_le_sum fun p _ ↦ hle_term k p
      _ = (Fintype.card (P k) : ℝ) * b k := by simp
      _ = ((T ∩ Set.Ico (x₀ + (k : ℝ)) (x₀ + (k : ℝ) + 1)).ncard : ℝ) * b k := by
          rw [← Nat.card_eq_fintype_card, _root_.Nat.card_coe_set_eq]
      _ ≤ K_T * b k := mul_le_mul_of_nonneg_right (hlf (x₀ + (k : ℝ))).2 (by positivity)
  have houter_summ : Summable (fun k : ℤ ↦ ∑' p : P k, f ⟨k, p⟩) :=
    Summable.of_nonneg_of_le (fun k ↦ tsum_nonneg fun _ ↦ by positivity) hinner_le hb_summ
  have hsig_summ : Summable f :=
    (summable_sigma_of_nonneg (f := f) (fun p ↦ by positivity)).mpr ⟨hinner_summ, houter_summ⟩
  have hsig_eq : ∑' p : (Σ k : ℤ, P k), f p = ∑' k : ℤ, ∑' p : P k, f ⟨k, p⟩ :=
    hsig_summ.tsum_sigma' hinner_summ
  have hT_summ : Summable (fun t : T ↦ (1 + (max (|x₀ - t.1| - m) 0) ^ 2)⁻¹) :=
    (e.summable_iff (f := f)).mpr hsig_summ
  refine ⟨hT_summ, ?_⟩
  change ∑' t : T, f (e t) ≤ _
  rw [e.tsum_eq f, hsig_eq]
  calc ∑' k : ℤ, ∑' p : P k, f ⟨k, p⟩
      ≤ ∑' k : ℤ, K_T * b k := houter_summ.tsum_le_tsum hinner_le hb_summ
    _ = K_T * ∑' k : ℤ, b k := tsum_mul_left

end LocalFiniteness

/-! ### 2. Fejér--Schwartz Tiling Sum `g_R` -/

section FejerKernelSeries

private lemma norm_schwartz_le_div_one_add_sq (f : 𝓢(ℝ, ℂ)) (y : ℝ) :
    ‖f y‖ ≤ (SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ 2 0 f) / (1 + y ^ 2) := by
  have h0 : ‖f y‖ ≤ SchwartzMap.seminorm ℝ 0 0 f := by
    simpa using SchwartzMap.le_seminorm ℝ 0 0 f y
  have h2 : |y| ^ 2 * ‖f y‖ ≤ SchwartzMap.seminorm ℝ 2 0 f := by
    simpa [Real.norm_eq_abs] using SchwartzMap.le_seminorm ℝ 2 0 f y
  rw [sq_abs] at h2
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + y ^ 2)]
  linarith

private lemma norm_fejerSchwartzKernelScaled_le_div_one_add_sq {R : ℝ} (hR1 : 1 ≤ R) (y : ℝ) :
    ‖fejerSchwartzKernelScaled R (by positivity) y‖ ≤
      (SchwartzMap.seminorm ℝ 0 0 fejerSchwartzKernel +
        SchwartzMap.seminorm ℝ 2 0 fejerSchwartzKernel) / (1 + y ^ 2) := by
  rw [fejerSchwartzKernelScaled_apply]
  refine (norm_schwartz_le_div_one_add_sq fejerSchwartzKernel (R * y)).trans ?_
  have hnn : 0 ≤ SchwartzMap.seminorm ℝ 0 0 fejerSchwartzKernel +
      SchwartzMap.seminorm ℝ 2 0 fejerSchwartzKernel :=
    add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  have hden : 1 + y ^ 2 ≤ 1 + (R * y) ^ 2 := by
    have : y ^ 2 ≤ (R * y) ^ 2 := by
      rw [mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg y) (by nlinarith)
    linarith
  exact div_le_div_of_nonneg_left hnn (by positivity) hden

private lemma norm_fejerSchwartzKernelScaled_le_div_sq {R : ℝ} (hR : 0 < R) (y : ℝ) :
    (R * y) ^ 2 * ‖fejerSchwartzKernelScaled R hR y‖ ≤
      SchwartzMap.seminorm ℝ 2 0 fejerSchwartzKernel := by
  rw [fejerSchwartzKernelScaled_apply]
  have h2 : |R * y| ^ 2 * ‖fejerSchwartzKernel (R * y)‖ ≤
      SchwartzMap.seminorm ℝ 2 0 fejerSchwartzKernel := by
    simpa [Real.norm_eq_abs] using SchwartzMap.le_seminorm ℝ 2 0 fejerSchwartzKernel (R * y)
  rw [sq_abs] at h2
  exact h2

private lemma fejerSum_props {T : Set ℝ} {K_T : ℝ} (hK : 0 ≤ K_T)
    (hlf : ∀ x : ℝ, (T ∩ Set.Ico x (x + 1)).Finite ∧ ((T ∩ Set.Ico x (x + 1)).ncard : ℝ) ≤ K_T) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ {R : ℝ} (hR1 : 1 ≤ R),
      let K_R := fejerSchwartzKernelScaled R (by positivity)
      let g_R : ℝ → ℂ := fun x ↦ ∑' t : T, K_R (x - t.1)
      (∀ x : ℝ, Summable (fun t : T ↦ K_R (x - t.1))) ∧
      Continuous g_R ∧
      (∀ x : ℝ, ‖g_R x‖ ≤ M₁) ∧
      (∀ x : ℝ, (g_R x).im = 0 ∧ 0 ≤ (g_R x).re ∧ (g_R x).re ≤ M₁) := by
  set C_K : ℝ := SchwartzMap.seminorm ℝ 0 0 fejerSchwartzKernel +
    SchwartzMap.seminorm ℝ 2 0 fejerSchwartzKernel
  have hC_K : 0 ≤ C_K := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  set S_Z : ℝ := ∑' k : ℤ, (1 + (max (|(k : ℝ)| - 1) 0) ^ 2)⁻¹
  have hS_Z : 0 ≤ S_Z := tsum_nonneg fun _ ↦ by positivity
  refine ⟨C_K * (K_T * S_Z), by positivity, fun {R} hR1 ↦ ?_⟩
  intro K_R g_R
  have h_summ : ∀ x : ℝ, Summable (fun t : T ↦ K_R (x - t.1)) := fun x ↦ by
    obtain ⟨h_w, _⟩ := summable_and_tsum_inv_one_add_max_abs_sub_sq hlf x 0
    refine Summable.of_norm_bounded (h_w.mul_left C_K) fun t ↦ ?_
    refine (norm_fejerSchwartzKernelScaled_le_div_one_add_sq hR1 (x - t.1)).trans ?_
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) hC_K
    rw [sub_zero, max_eq_left (abs_nonneg _), sq_abs]
  have h_bd : ∀ x : ℝ, ‖g_R x‖ ≤ C_K * (K_T * S_Z) := fun x ↦ by
    obtain ⟨h_w, h_sum_le⟩ := summable_and_tsum_inv_one_add_max_abs_sub_sq hlf x 0
    calc ‖∑' t : T, K_R (x - t.1)‖
        ≤ ∑' t : T, ‖K_R (x - t.1)‖ := norm_tsum_le_tsum_norm (h_summ x).norm
      _ ≤ ∑' t : T, C_K * (1 + (max (|x - t.1| - 0) 0) ^ 2)⁻¹ := by
          refine (h_summ x).norm.tsum_le_tsum (fun t ↦ ?_) (h_w.mul_left C_K)
          refine (norm_fejerSchwartzKernelScaled_le_div_one_add_sq hR1 (x - t.1)).trans ?_
          rw [div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) hC_K
          rw [sub_zero, max_eq_left (abs_nonneg _), sq_abs]
      _ = C_K * ∑' t : T, (1 + (max (|x - t.1| - 0) 0) ^ 2)⁻¹ := tsum_mul_left
      _ ≤ C_K * (K_T * S_Z) := by
          refine mul_le_mul_of_nonneg_left ?_ hC_K
          simpa [S_Z] using h_sum_le
  have h_cont : Continuous g_R := by
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨h_w1, _⟩ := summable_and_tsum_inv_one_add_max_abs_sub_sq hlf x₀ 1
    have h_on : ContinuousOn g_R (Metric.closedBall x₀ 1) := by
      refine continuousOn_tsum (u := fun t : T ↦ C_K * (1 + (max (|x₀ - t.1| - 1) 0) ^ 2)⁻¹)
        (fun t ↦ (K_R.continuous.comp (continuous_id.sub continuous_const)).continuousOn)
        (h_w1.mul_left C_K) fun t x hx ↦ ?_
      have hx_dist : |x₀ - x| ≤ 1 := by
        simpa [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm] using hx
      have hge : max (|x₀ - t.1| - 1) 0 ≤ |x - t.1| := by
        refine max_le ?_ (abs_nonneg _)
        have htri : |x₀ - t.1| ≤ |x₀ - x| + |x - t.1| := by
          simpa [sub_add_sub_cancel] using abs_add_le (x₀ - x) (x - t.1)
        linarith
      have hsq : (max (|x₀ - t.1| - 1) 0) ^ 2 ≤ (x - t.1) ^ 2 := by
        have h1 : (max (|x₀ - t.1| - 1) 0) ^ 2 ≤ |x - t.1| ^ 2 := by
          nlinarith [le_max_right (|x₀ - t.1| - 1) 0, abs_nonneg (x - t.1)]
        simpa [sq_abs] using h1
      have hinv : (1 + (x - t.1) ^ 2)⁻¹ ≤ (1 + (max (|x₀ - t.1| - 1) 0) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith)
      exact (norm_fejerSchwartzKernelScaled_le_div_one_add_sq hR1 (x - t.1)).trans
        (by simpa [div_eq_mul_inv, C_K] using mul_le_mul_of_nonneg_left hinv hC_K)
    exact h_on.continuousAt (Metric.closedBall_mem_nhds x₀ zero_lt_one)
  refine ⟨h_summ, h_cont, h_bd, fun x ↦ ?_⟩
  have him : (g_R x).im = 0 := by
    have hmap := Complex.imCLM.map_tsum (h_summ x)
    change (g_R x).im = ∑' t : T, (K_R (x - t.1)).im at hmap
    have him_t (t : T) : (K_R (x - t.1)).im = 0 := fejerSchwartzKernelScaled_im R (by positivity) _
    rw [hmap]
    simp_rw [him_t]
    simp
  have hre : 0 ≤ (g_R x).re := by
    have hmap := Complex.reCLM.map_tsum (h_summ x)
    change (g_R x).re = ∑' t : T, (K_R (x - t.1)).re at hmap
    rw [hmap]
    exact tsum_nonneg fun t ↦ fejerSchwartzKernelScaled_re_nonneg R (by positivity) (x - t.1)
  have hre_le : (g_R x).re ≤ C_K * (K_T * S_Z) :=
    (Complex.abs_re_le_norm (g_R x)).trans (h_bd x) |>.trans' (le_abs_self _)
  exact ⟨him, hre, hre_le⟩

private lemma fejerSum_punctured_summable_and_eq {T : Set ℝ} {R : ℝ} (hR : 0 < R) (t₀ : ℝ)
    (hsumm_R : Summable (fun t : T ↦ fejerSchwartzKernelScaled R hR (t₀ - t.1))) :
    let a : T → ℂ := fun t ↦ if t.1 = t₀ then 0 else fejerSchwartzKernelScaled R hR (t₀ - t.1)
    Summable a ∧
      (∑' t : T, fejerSchwartzKernelScaled R hR (t₀ - t.1)) -
        (by classical exact if t₀ ∈ T then (1 : ℂ) else 0) = ∑' t : T, a t := by
  classical
  intro a
  by_cases ht₀ : t₀ ∈ T
  · let s₀ : T := ⟨t₀, ht₀⟩
    have ha_eq : a = fun t : T ↦
        fejerSchwartzKernelScaled R hR (t₀ - t.1) - (if t = s₀ then (1 : ℂ) else 0) := by
      ext t
      by_cases ht : t = s₀
      · subst ht; simp [a, s₀]
      · have hne : t.1 ≠ t₀ := fun h ↦ ht (Subtype.ext h)
        simp [a, hne, ht]
    have h1 : Summable (fun t : T ↦ if t = s₀ then (1 : ℂ) else 0) :=
      summable_of_ne_finset_zero (s := {s₀}) fun t ht ↦ by simp_all
    refine ⟨ha_eq ▸ hsumm_R.sub h1, ?_⟩
    simp only [ht₀, ↓reduceIte]
    rw [ha_eq, hsumm_R.tsum_sub h1, tsum_ite_eq]
  · have ha_eq : a = fun t : T ↦ fejerSchwartzKernelScaled R hR (t₀ - t.1) := by
      ext t; have hne : t.1 ≠ t₀ := fun h ↦ ht₀ (h ▸ t.2); simp [a, hne]
    refine ⟨ha_eq ▸ hsumm_R, ?_⟩
    simp only [ht₀, ↓reduceIte, sub_zero, ha_eq]

private lemma norm_fejerSum_sub_indicator_le {T : Set ℝ} {K_T : ℝ}
    (hlf : ∀ x : ℝ, (T ∩ Set.Ico x (x + 1)).Finite ∧ ((T ∩ Set.Ico x (x + 1)).ncard : ℝ) ≤ K_T)
    (t₀ : ℝ) {R : ℝ} (hR : 0 < R)
    (hsumm_R : Summable (fun t : T ↦ fejerSchwartzKernelScaled R hR (t₀ - t.1)))
    (h_w0 : Summable fun t : T ↦ (1 + (max (|t₀ - t.1| - 0) 0) ^ 2)⁻¹)
    (h_sum0 : (∑' t : T, (1 + (max (|t₀ - t.1| - 0) 0) ^ 2)⁻¹) ≤
      K_T * ∑' k : ℤ, (1 + (max (|(k : ℝ)| - 1) 0) ^ 2)⁻¹) :
    let C₂ : ℝ := SchwartzMap.seminorm ℝ 2 0 fejerSchwartzKernel
    let S_Z : ℝ := ∑' k : ℤ, (1 + (max (|(k : ℝ)| - 1) 0) ^ 2)⁻¹
    let hnear_fin : (T ∩ Set.Icc (t₀ - 1) (t₀ + 1)).Finite :=
      finite_inter_Icc_of_ncard_Ico_one (fun x ↦ (hlf x).1) (t₀ - 1) (t₀ + 1)
    let F_near : Finset ℝ := by classical exact hnear_fin.toFinset.erase t₀
    ‖(∑' t : T, fejerSchwartzKernelScaled R hR (t₀ - t.1)) -
        (by classical exact if t₀ ∈ T then (1 : ℂ) else 0)‖ ≤
      (∑ t ∈ F_near, (C₂ / (t₀ - t) ^ 2) * (R ^ 2)⁻¹) + (2 * C₂ * (K_T * S_Z)) * (R ^ 2)⁻¹ := by
  classical
  intro C₂ S_Z hnear_fin F_near
  have hC₂ : 0 ≤ C₂ := apply_nonneg _ _
  have hF_mem (t : ℝ) : t ∈ F_near ↔ t ∈ T ∧ t ≠ t₀ ∧ |t₀ - t| ≤ 1 := by
    simp only [F_near, Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_Icc,
      abs_sub_le_iff]
    exact ⟨fun ⟨hne, htT, hlo, hhi⟩ ↦ ⟨htT, hne, by linarith, by linarith⟩,
      fun ⟨htT, hne, h1, h2⟩ ↦ ⟨hne, htT, by linarith, by linarith⟩⟩
  let a : T → ℂ := fun t ↦ if t.1 = t₀ then 0 else fejerSchwartzKernelScaled R hR (t₀ - t.1)
  obtain ⟨hsumm_a, hdiff_eq⟩ := fejerSum_punctured_summable_and_eq hR t₀ hsumm_R
  rw [hdiff_eq]
  let FT_near : Finset T := F_near.preimage Subtype.val Subtype.val_injective.injOn
  let f₁ : T → ℝ := fun t ↦ if t ∈ FT_near then (C₂ / (t₀ - t.1) ^ 2) * (R ^ 2)⁻¹ else 0
  let f₂ : T → ℝ := fun t ↦ (2 * C₂ * (R ^ 2)⁻¹) * (1 + (max (|t₀ - t.1| - 0) 0) ^ 2)⁻¹
  have hf₁_summ : Summable f₁ :=
    summable_of_ne_finset_zero (s := FT_near) fun t ht ↦ by simp [f₁, ht]
  have hf₂_summ : Summable f₂ := h_w0.mul_left _
  have hpt_bd (t : T) : ‖a t‖ ≤ f₁ t + f₂ t := by
    by_cases ht0 : t.1 = t₀
    · simp only [a, ht0, ↓reduceIte, norm_zero]
      exact add_nonneg (by dsimp only [f₁]; split_ifs <;> positivity)
        (by dsimp only [f₂]; positivity)
    · have h2 := norm_fejerSchwartzKernelScaled_le_div_sq hR (t₀ - t.1)
      have hne_sq : 0 < (R * (t₀ - t.1)) ^ 2 :=
        sq_pos_of_ne_zero (mul_ne_zero hR.ne' (sub_ne_zero.mpr (Ne.symm ht0)))
      have hbd1 : ‖a t‖ ≤ (C₂ / (t₀ - t.1) ^ 2) * (R ^ 2)⁻¹ := by
        simp only [a, ht0, ↓reduceIte]
        calc ‖fejerSchwartzKernelScaled R hR (t₀ - t.1)‖
            ≤ C₂ / (R * (t₀ - t.1)) ^ 2 := (le_div_iff₀' hne_sq).mpr h2
          _ = (C₂ / (t₀ - t.1) ^ 2) * (R ^ 2)⁻¹ := by
              rw [mul_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc,
                mul_comm (R ^ 2)⁻¹ ((t₀ - t.1) ^ 2)⁻¹, ← mul_assoc]
      by_cases hmem : t.1 ∈ F_near
      · refine le_trans hbd1 (le_add_of_le_of_nonneg ?_ (by dsimp only [f₂]; positivity))
        simp [f₁, FT_near, hmem]
      · have hgt : 1 < |t₀ - t.1| :=
          by_contra fun hle ↦ hmem ((hF_mem t.1).mpr ⟨t.2, ht0, not_lt.mp hle⟩)
        have hsq1 : 1 ≤ (t₀ - t.1) ^ 2 := by nlinarith [sq_abs (t₀ - t.1), hgt]
        have hinv_le : ((t₀ - t.1) ^ 2)⁻¹ ≤ 2 * (1 + (max (|t₀ - t.1| - 0) 0) ^ 2)⁻¹ := by
          rw [sub_zero, max_eq_left (abs_nonneg _), sq_abs]
          have h12 : 1 + (t₀ - t.1) ^ 2 ≤ 2 * (t₀ - t.1) ^ 2 := by linarith
          calc ((t₀ - t.1) ^ 2)⁻¹ = 2 * (2 * (t₀ - t.1) ^ 2)⁻¹ := by
                rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
            _ ≤ 2 * (1 + (t₀ - t.1) ^ 2)⁻¹ :=
                mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h12) zero_le_two
        have hbd2 : ‖a t‖ ≤ f₂ t := by
          refine hbd1.trans ?_
          dsimp only [f₂]
          calc (C₂ / (t₀ - t.1) ^ 2) * (R ^ 2)⁻¹
              = (C₂ * (R ^ 2)⁻¹) * ((t₀ - t.1) ^ 2)⁻¹ := by ring
            _ ≤ (C₂ * (R ^ 2)⁻¹) * (2 * (1 + (max (|t₀ - t.1| - 0) 0) ^ 2)⁻¹) :=
                mul_le_mul_of_nonneg_left hinv_le (by positivity)
            _ = (2 * C₂ * (R ^ 2)⁻¹) * (1 + (max (|t₀ - t.1| - 0) 0) ^ 2)⁻¹ := by ring
        exact hbd2.trans
          (le_add_of_nonneg_of_le (by dsimp only [f₁]; split_ifs <;> positivity) le_rfl)
  calc ‖∑' t : T, a t‖
      ≤ ∑' t : T, ‖a t‖ := norm_tsum_le_tsum_norm hsumm_a.norm
    _ ≤ ∑' t : T, (f₁ t + f₂ t) := hsumm_a.norm.tsum_le_tsum hpt_bd (hf₁_summ.add hf₂_summ)
    _ = (∑' t : T, f₁ t) + ∑' t : T, f₂ t := hf₁_summ.tsum_add hf₂_summ
    _ ≤ (∑ t ∈ F_near, (C₂ / (t₀ - t) ^ 2) * (R ^ 2)⁻¹) + (2 * C₂ * (K_T * S_Z)) * (R ^ 2)⁻¹ := by
        refine add_le_add ?_ ?_
        · rw [tsum_eq_sum (s := FT_near) fun t ht ↦ by simp [f₁, ht]]
          have himg : ∑ t ∈ FT_near, f₁ t =
              ∑ x ∈ FT_near.image (fun t : T ↦ t.1), (C₂ / (t₀ - x) ^ 2) * (R ^ 2)⁻¹ := by
            rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
            exact Finset.sum_congr rfl fun t ht ↦ by simp [f₁, ht]
          rw [himg]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
          intro x hx
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_preimage.mp ht
        · calc ∑' t : T, f₂ t
              = (2 * C₂ * (R ^ 2)⁻¹) * ∑' t : T, (1 + (max (|t₀ - t.1| - 0) 0) ^ 2)⁻¹ :=
                tsum_mul_left
            _ ≤ (2 * C₂ * (R ^ 2)⁻¹) * (K_T * S_Z) :=
                mul_le_mul_of_nonneg_left (by simpa [S_Z] using h_sum0) (by positivity)
            _ = (2 * C₂ * (K_T * S_Z)) * (R ^ 2)⁻¹ := by ring

private lemma fejerSum_tendsto {T : Set ℝ} {K_T : ℝ} (hK : 0 ≤ K_T)
    (hlf : ∀ x : ℝ, (T ∩ Set.Ico x (x + 1)).Finite ∧ ((T ∩ Set.Ico x (x + 1)).ncard : ℝ) ≤ K_T)
    (t₀ : ℝ) :
    Tendsto (fun R : ℝ ↦ if hR : 0 < R then
        ∑' t : T, fejerSchwartzKernelScaled R hR (t₀ - t.1) else 0)
      atTop (𝓝 (by classical exact if t₀ ∈ T then (1 : ℂ) else 0)) := by
  classical
  set C₂ : ℝ := SchwartzMap.seminorm ℝ 2 0 fejerSchwartzKernel
  have hnear_fin : (T ∩ Set.Icc (t₀ - 1) (t₀ + 1)).Finite :=
    finite_inter_Icc_of_ncard_Ico_one (fun x ↦ (hlf x).1) (t₀ - 1) (t₀ + 1)
  let F_near : Finset ℝ := hnear_fin.toFinset.erase t₀
  obtain ⟨h_w0, h_sum0⟩ := summable_and_tsum_inv_one_add_max_abs_sub_sq hlf t₀ 0
  set S_Z : ℝ := ∑' k : ℤ, (1 + (max (|(k : ℝ)| - 1) 0) ^ 2)⁻¹
  obtain ⟨M₁, _, hprops⟩ := fejerSum_props hK hlf
  have h_diff_tendsto : Tendsto (fun R : ℝ ↦
      (if hR : 0 < R then ∑' t : T, fejerSchwartzKernelScaled R hR (t₀ - t.1) else 0) -
        (if t₀ ∈ T then (1 : ℂ) else 0)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let g_bnd (R : ℝ) : ℝ :=
      (∑ t ∈ F_near, (C₂ / (t₀ - t) ^ 2) * (R ^ 2)⁻¹) + (2 * C₂ * (K_T * S_Z)) * (R ^ 2)⁻¹
    have hinv_sq : Tendsto (fun R : ℝ ↦ (R ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
    have hg_tendsto : Tendsto g_bnd atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ ↦ ∑ t ∈ F_near, (C₂ / (t₀ - t) ^ 2) * (R ^ 2)⁻¹)
          atTop (𝓝 (∑ _ ∈ F_near, (0 : ℝ))) :=
        tendsto_finsetSum F_near fun t _ ↦ by
          simpa using hinv_sq.const_mul (C₂ / (t₀ - t) ^ 2)
      simp only [Finset.sum_const_zero] at h1
      simpa [g_bnd] using h1.add (by simpa using hinv_sq.const_mul (2 * C₂ * (K_T * S_Z)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg_tendsto
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    simp only [hR, ↓reduceDIte]
    exact norm_fejerSum_sub_indicator_le hlf t₀ hR ((hprops hR1).1 t₀) h_w0
      (by simpa using h_sum0)
  simpa using h_diff_tendsto.add_const (if t₀ ∈ T then (1 : ℂ) else 0)

end FejerKernelSeries

/-! ### 3. Distributional Spectral Annihilation -/

section DistributionalAnnihilation

private lemma contDiff_fourier_neg_of_hasCompactSupport {φ : ℝ → ℝ}
    (hφ : Integrable φ volume) (hsupp : HasCompactSupport φ) :
    ContDiff ℝ ∞ (fun ξ : ℝ ↦ 𝓕 (fun x : ℝ ↦ (φ x : ℂ)) (-ξ)) := by
  let φℂ : ℝ → ℂ := fun x ↦ (φ x : ℂ)
  have hana : AnalyticOnNhd ℂ (complexFourierIntegral φℂ) Set.univ :=
    analyticOnNhd_complexFourierIntegral hφ.ofReal (hsupp.comp_left Complex.ofReal_zero)
  have hdiff : Differentiable ℂ (complexFourierIntegral φℂ) := fun z ↦
    (hana z (Set.mem_univ z)).differentiableAt
  have hC_smooth : ContDiff ℝ ∞ (complexFourierIntegral φℂ) :=
    hdiff.contDiff.restrict_scalars ℝ
  have hcomp : (fun ξ : ℝ ↦ 𝓕 φℂ (-ξ)) =
      fun ξ : ℝ ↦ complexFourierIntegral φℂ ((-ξ : ℝ) : ℂ) := by
    ext ξ; exact (complexFourierIntegral_ofReal φℂ (-ξ)).symm
  rw [hcomp]
  exact hC_smooth.comp (Complex.ofRealCLM.contDiff.comp contDiff_neg)

private lemma integral_shift_mul_fourierInv_schwartz {φ : ℝ → ℂ} (hφ : Integrable φ volume)
    (η : 𝓢(ℝ, ℂ)) (t : ℝ) :
    ∫ x : ℝ, φ (x - t) * (𝓕⁻ η : 𝓢(ℝ, ℂ)) x =
      ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * (ξ * t)) * Complex.I) * (η ξ * 𝓕 φ (-ξ)) := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦
      φ (p.1 - t) * (Complex.exp (↑(2 * Real.pi * (p.2 * p.1)) * Complex.I) * η p.2))
      (volume.prod volume) := by
    have h_fst : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ φ (p.1 - t)) (volume.prod volume) :=
      (hφ.comp_sub_right t).aestronglyMeasurable.comp_fst
    have h_snd : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        Complex.exp (↑(2 * Real.pi * (p.2 * p.1)) * Complex.I) * η p.2) (volume.prod volume) :=
      ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (by fun_prop)).mul
        continuous_const)).mul (η.continuous.comp continuous_snd)).aestronglyMeasurable
    refine ((hφ.comp_sub_right t).norm.mul_prod η.integrable.norm).mono' (h_fst.mul h_snd)
      (ae_of_all _ fun ⟨x, ξ⟩ ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hlhs : (∫ x : ℝ, φ (x - t) * (𝓕⁻ η : 𝓢(ℝ, ℂ)) x) =
      ∫ x : ℝ, ∫ ξ : ℝ,
        φ (x - t) * (Complex.exp (↑(2 * Real.pi * (ξ * x)) * Complex.I) * η ξ) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [Real.inner_apply, smul_eq_mul]
  rw [hlhs, integral_integral_swap hprod]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [← integral_add_right_eq_self (fun y : ℝ ↦
    φ (y - t) * (Complex.exp (↑(2 * Real.pi * (ξ * y)) * Complex.I) * η ξ)) t]
  have hfn : (fun y : ℝ ↦
      φ ((y + t) - t) * (Complex.exp (↑(2 * Real.pi * (ξ * (y + t))) * Complex.I) * η ξ)) =
      fun y : ℝ ↦ (Complex.exp (↑(2 * Real.pi * (ξ * t)) * Complex.I) * η ξ) *
        (Complex.exp (↑(-2 * Real.pi * inner ℝ y (-ξ)) * Complex.I) • φ y) := by
    ext y
    rw [add_sub_cancel_right, Real.inner_apply, smul_eq_mul]
    have harg : Complex.exp (↑(2 * Real.pi * (ξ * (y + t))) * Complex.I) =
        Complex.exp (↑(2 * Real.pi * (ξ * t)) * Complex.I) *
          Complex.exp (↑(-2 * Real.pi * (y * (-ξ))) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [harg]; ring
  rw [hfn, integral_const_mul, ← Real.fourier_eq']
  ring

private lemma distributional_annihilation {φ : ℝ → ℝ} {T : Set ℝ}
    (hT_cnt : T.Countable) (hφ : Integrable φ volume) (hsupp : HasCompactSupport φ)
    (hnonneg : 0 ≤ᵐ[volume] φ)
    (htile : ∀ᵐ x ∂volume, Summable (fun t : T ↦ φ (x - t.1)) ∧ (∑' t : T, φ (x - t.1)) = 1) :
    let φℂ : ℝ → ℂ := fun x ↦ (φ x : ℂ)
    let D : ℝ := (∫ x : ℝ, φ x)⁻¹
    ∀ ψ : 𝓢(ℝ, ℂ),
      HasCompactSupport (ψ : ℝ → ℂ) →
      Disjoint (tsupport (ψ : ℝ → ℂ)) {ξ : ℝ | 𝓕 φℂ (-ξ) = 0} →
      Summable (fun t : T ↦ (𝓕⁻ ψ : 𝓢(ℝ, ℂ)) t.1) ∧
        (∑' t : T, (𝓕⁻ ψ : 𝓢(ℝ, ℂ)) t.1) = (D : ℂ) * ψ 0 := by
  intro φℂ D ψ hψ_supp hψ_disj
  let G : ℝ → ℂ := fun ξ ↦ 𝓕 φℂ (-ξ)
  have hG_smooth : ContDiff ℝ ∞ G := contDiff_fourier_neg_of_hasCompactSupport hφ hsupp
  let η_fn : ℝ → ℂ := fun ξ ↦ ψ ξ / G ξ
  have hη_smooth : ContDiff ℝ ∞ η_fn := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases hξ : ξ ∈ tsupport (ψ : ℝ → ℂ)
    · have hG_ne : G ξ ≠ 0 := Set.disjoint_left.mp hψ_disj hξ
      have hψ_at : ContDiffAt ℝ ∞ (ψ : ℝ → ℂ) ξ := (ψ.smooth ⊤).contDiffAt
      exact (hψ_at.mul (hG_smooth.contDiffAt.inv hG_ne)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ (div_eq_mul_inv (ψ y) (G y)).symm)
    · have hev : (ψ : ℝ → ℂ) =ᶠ[𝓝 ξ] 0 := notMem_tsupport_iff_eventuallyEq.mp hξ
      have hev_η : η_fn =ᶠ[𝓝 ξ] 0 := by
        filter_upwards [hev] with y hy
        simp [η_fn, hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev_η
  have hη_supp : HasCompactSupport η_fn := by
    refine hψ_supp.mono fun ξ hξ ↦ ?_
    intro h0
    apply hξ
    simp [η_fn, h0]
  let η : 𝓢(ℝ, ℂ) := hη_supp.toSchwartzMap hη_smooth
  let v : 𝓢(ℝ, ℂ) := 𝓕⁻ η
  have h_pair (t : ℝ) : ∫ x : ℝ, φℂ (x - t) * v x = (𝓕⁻ ψ : 𝓢(ℝ, ℂ)) t := by
    dsimp only [v, φℂ]
    rw [show (∫ x : ℝ, ((φ (x - t) : ℝ) : ℂ) * (𝓕⁻ η : 𝓢(ℝ, ℂ)) x) =
        ∫ x : ℝ, ((fun y : ℝ ↦ (φ y : ℂ)) (x - t)) * (𝓕⁻ η : 𝓢(ℝ, ℂ)) x from rfl]
    rw [integral_shift_mul_fourierInv_schwartz (φ := fun y : ℝ ↦ (φ y : ℂ)) hφ.ofReal η t,
      SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    have hmul : η ξ * G ξ = ψ ξ := by
      change (ψ ξ / G ξ) * G ξ = ψ ξ
      by_cases hG0 : G ξ = 0
      · have hnot : ξ ∉ tsupport (ψ : ℝ → ℂ) := Set.disjoint_right.mp hψ_disj hG0
        simp [image_eq_zero_of_notMem_tsupport hnot, hG0]
      · exact div_mul_cancel₀ _ hG0
    simp only [Real.inner_apply, smul_eq_mul]
    rw [show η ξ * 𝓕 (fun x : ℝ ↦ (φ x : ℂ)) (-ξ) = ψ ξ from hmul]
  have hG0 : G 0 = ((∫ x : ℝ, φ x : ℝ) : ℂ) := by
    change 𝓕 φℂ (-0) = _
    rw [neg_zero, Real.fourier_eq']
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_smul]
    exact integral_complex_ofReal
  have hv_int : ∫ x : ℝ, v x = (D : ℂ) * ψ 0 := by
    have h0 : ∫ x : ℝ, v x = 𝓕 (v : ℝ → ℂ) 0 := by rw [Real.fourier_eq']; simp
    rw [h0, ← SchwartzMap.fourier_coe]
    change (𝓕 (𝓕⁻ η) : 𝓢(ℝ, ℂ)) 0 = _
    rw [FourierTransform.fourier_fourierInv_eq]
    change ψ 0 / G 0 = (D : ℂ) * ψ 0
    rw [hG0, Complex.ofReal_inv, div_eq_inv_mul]
  have : Countable T := hT_cnt.to_subtype
  have hae_nonneg : ∀ᵐ x ∂volume, ∀ t : T, 0 ≤ φ (x - t.1) := by
    rw [ae_all_iff]
    intro t
    have hpre : volume ((fun x : ℝ ↦ x - t.1) ⁻¹' {y : ℝ | ¬ 0 ≤ φ y}) = 0 := by
      simpa [sub_eq_add_neg] using
        (measure_preimage_add_right volume (-t.1) {y : ℝ | ¬ 0 ≤ φ y}).trans (ae_iff.mp hnonneg)
    exact ae_iff.mpr hpre
  have hae_enorm_sum : (fun x : ℝ ↦ ∑' t : T, ‖φℂ (x - t.1)‖ₑ) =ᵐ[volume] 1 := by
    filter_upwards [htile, hae_nonneg] with x ⟨hsumm, hsum⟩ hnn
    have h_enorm (t : T) : ‖φℂ (x - t.1)‖ₑ = ENNReal.ofReal (φ (x - t.1)) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hnn t)]
    simp_rw [h_enorm]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsumm, hsum, ENNReal.ofReal_one]
    rfl
  have hmeas (t : T) : AEStronglyMeasurable (fun x : ℝ ↦ φℂ (x - t.1) * v x) volume :=
    (hφ.ofReal.comp_sub_right t.1).aestronglyMeasurable.mul v.continuous.aestronglyMeasurable
  have h_lintegral_ne_top : (∑' t : T, ∫⁻ x : ℝ, ‖φℂ (x - t.1) * v x‖ₑ ∂volume) ≠ ⊤ := by
    have h_eq : (∑' t : T, ∫⁻ x : ℝ, ‖φℂ (x - t.1) * v x‖ₑ ∂volume) =
        ∫⁻ x : ℝ, (∑' t : T, ‖φℂ (x - t.1)‖ₑ) * ‖v x‖ₑ ∂volume := by
      rw [← lintegral_tsum (fun t ↦ (hmeas t).eNorm)]
      refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp_rw [eNorm_mul, ENNReal.tsum_mul_right]
    rw [h_eq]
    have h_ae_eq : (fun x : ℝ ↦ (∑' t : T, ‖φℂ (x - t.1)‖ₑ) * ‖v x‖ₑ) =ᵐ[volume]
        fun x : ℝ ↦ ‖v x‖ₑ := by
      filter_upwards [hae_enorm_sum] with x hx
      rw [hx, Pi.one_apply, one_mul]
    rw [lintegral_congr_ae h_ae_eq]
    exact v.integrable.2.ne
  have h_int_tsum : ∫ x : ℝ, (∑' t : T, φℂ (x - t.1) * v x) =
      ∑' t : T, ∫ x : ℝ, φℂ (x - t.1) * v x :=
    integral_tsum hmeas h_lintegral_ne_top
  have h_summ : Summable (fun t : T ↦ (𝓕⁻ ψ : 𝓢(ℝ, ℂ)) t.1) := by
    have h_enorm_sum_lt : (∑' t : T, ‖(𝓕⁻ ψ : 𝓢(ℝ, ℂ)) t.1‖ₑ) < ⊤ := by
      have hle : (∑' t : T, ‖(𝓕⁻ ψ : 𝓢(ℝ, ℂ)) t.1‖ₑ) ≤
          ∑' t : T, ∫⁻ x : ℝ, ‖φℂ (x - t.1) * v x‖ₑ ∂volume := by
        refine tsum_le_tsum (fun t ↦ ?_)
        rw [← h_pair t.1]
        exact eNorm_integral_le_lintegral_eNorm _
      exact hle.trans_lt (lt_top_iff_ne_top.mpr h_lintegral_ne_top)
    have h_nnnorm : Summable (fun t : T ↦ ‖(𝓕⁻ ψ : 𝓢(ℝ, ℂ)) t.1‖₊) := by
      rw [← ENNReal.tsum_coe_ne_top_iff_summable]
      exact h_enorm_sum_lt.ne
    have h_norm : Summable (fun t : T ↦ ‖(𝓕⁻ ψ : 𝓢(ℝ, ℂ)) t.1‖) := by
      simpa only [coe_nnNorm] using NNReal.summable_coe.mpr h_nnnorm
    exact h_norm.of_norm
  refine ⟨h_summ, ?_⟩
  have h_lhs_eq : (∑' t : T, (𝓕⁻ ψ : 𝓢(ℝ, ℂ)) t.1) =
      ∫ x : ℝ, ∑' t : T, φℂ (x - t.1) * v x := by
    rw [h_int_tsum]
    exact tsum_congr fun t ↦ (h_pair t.1).symm
  have h_ae_prod : (fun x : ℝ ↦ ∑' t : T, φℂ (x - t.1) * v x) =ᵐ[volume] v := by
    filter_upwards [htile] with x ⟨hsumm, hsum⟩
    have hsummℂ : Summable (fun t : T ↦ φℂ (x - t.1)) := Complex.ofRealCLM.summable hsumm
    have hsumℂ : (∑' t : T, φℂ (x - t.1)) = 1 := by
      change (∑' t : T, (Complex.ofRealCLM (φ (x - t.1)) : ℂ)) = 1
      rw [← Complex.ofRealCLM.map_tsum hsumm, hsum]
      simp
    rw [hsummℂ.tsum_mul_right (v x), hsumℂ, one_mul]
  rw [h_lhs_eq, integral_congr_ae h_ae_prod, hv_int]

end DistributionalAnnihilation

/-! ### 4. Finite Spectrum, Mean-Square Parseval, and Uniform `ℓ¹` Bound -/

section FiniteSpectrumAndL1Bound

private lemma tsum_indicator_Ioc_fejerKernel_eq {T : Set ℝ}
    (hlf : ∀ x : ℝ, (T ∩ Set.Ico x (x + 1)).Finite) (k_R : ℝ → ℝ) (L y : ℝ) :
    (2 * L)⁻¹ * ∑' t : T, (Set.Ioc (-L - t.1) (L - t.1)).indicator k_R y =
      (((T ∩ Set.Ioc (-L - y) (L - y)).ncard : ℝ) / (2 * L)) * k_R y := by
  classical
  have hfin : (T ∩ Set.Ioc (-L - y) (L - y)).Finite :=
    (finite_inter_Icc_of_ncard_Ico_one hlf (-L - y) (L - y)).subset
      (Set.inter_subset_inter_right T Set.Ioc_subset_Icc_self)
  let F_y : Finset T := hfin.toFinset.preimage Subtype.val Subtype.val_injective.injOn
  have hfun : (fun t : T ↦ (Set.Ioc (-L - t.1) (L - t.1)).indicator k_R y) =
      fun t : T ↦ if t ∈ F_y then k_R y else 0 := by
    ext t
    simp only [Set.indicator_apply, Set.mem_Ioc, F_y, Finset.mem_preimage,
      Set.Finite.mem_toFinset, Set.mem_inter_iff]
    by_cases ht : -L - t.1 < y ∧ y ≤ L - t.1
    · have ht' : t.1 ∈ T ∧ -L - y < t.1 ∧ t.1 ≤ L - y := ⟨t.2, by linarith, by linarith⟩
      simp [ht, ht']
    · have ht' : ¬ (-L - y < t.1 ∧ t.1 ≤ L - y) := fun h ↦ ht ⟨by linarith, by linarith⟩
      simp [ht, ht']
  have hsum : (∑' t : T, (Set.Ioc (-L - t.1) (L - t.1)).indicator k_R y) =
      ((T ∩ Set.Ioc (-L - y) (L - y)).ncard : ℝ) * k_R y := by
    rw [hfun, tsum_eq_sum (s := F_y) fun t ht ↦ by simp [ht]]
    have hsum_Fy : ∑ t ∈ F_y, (if t ∈ F_y then k_R y else 0) = (F_y.card : ℝ) * k_R y := by
      rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_Fy]
    congr 2
    rw [← Finset.card_image_of_injective F_y Subtype.val_injective]
    have himg : F_y.image Subtype.val = hfin.toFinset := by
      ext x
      simp only [F_y, Finset.mem_image, Finset.mem_preimage, Set.Finite.mem_toFinset,
        Subtype.exists, exists_and_right, exists_eq_right, Set.mem_inter_iff]
      tauto
    rw [himg, Set.ncard_eq_toFinset_card _ hfin]
  rw [hsum]
  ring

private lemma tendsto_ncard_Ioc_div_two_mul {T : Set ℝ} {D : ℝ} (hD : HasUniformDensityReal T D)
    (y : ℝ) :
    Tendsto (fun L : ℝ ↦ ((T ∩ Set.Ioc (-L - y) (L - y)).ncard : ℝ) / (2 * L)) atTop (𝓝 D) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R₀, _, hR₀⟩ := hD (ε / 2) (by positivity)
  refine ⟨max (R₀ / 2) (2 / ε + 1), fun L hL ↦ ?_⟩
  have h2L_ge : R₀ ≤ 2 * L := by linarith [le_max_left (R₀ / 2) (2 / ε + 1)]
  have hL_ge2 : 2 / ε + 1 ≤ L := (le_max_right (R₀ / 2) (2 / ε + 1)).trans hL
  have hL_pos : 0 < L := by
    have hpos_rhs : 0 < 2 / ε + 1 := by positivity
    linarith
  have hfin_Icc : (T ∩ Set.Icc (-L - y) (-L - y + 2 * L)).Finite :=
    (hR₀ (2 * L) h2L_ge (-L - y)).1
  have hbd_Icc : |((T ∩ Set.Icc (-L - y) (-L - y + 2 * L)).ncard : ℝ) / (2 * L) - D| < ε / 2 :=
    (hR₀ (2 * L) h2L_ge (-L - y)).2
  have hIcc_eq : -L - y + 2 * L = L - y := by ring
  rw [hIcc_eq] at hfin_Icc hbd_Icc
  have hsub1 : T ∩ Set.Ioc (-L - y) (L - y) ⊆ T ∩ Set.Icc (-L - y) (L - y) :=
    Set.inter_subset_inter_right T Set.Ioc_subset_Icc_self
  have hsub2 : T ∩ Set.Icc (-L - y) (L - y) ⊆
      insert (-L - y) (T ∩ Set.Ioc (-L - y) (L - y)) := by
    rintro x ⟨hxT, hlo, hhi⟩
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨hxT, hlt, hhi⟩
  have hfin_Ioc : (T ∩ Set.Ioc (-L - y) (L - y)).Finite := hfin_Icc.subset hsub1
  have hnc_le : (T ∩ Set.Ioc (-L - y) (L - y)).ncard ≤ (T ∩ Set.Icc (-L - y) (L - y)).ncard :=
    Set.ncard_le_ncard hsub1 hfin_Icc
  have hnc_ge : (T ∩ Set.Icc (-L - y) (L - y)).ncard ≤
      (T ∩ Set.Ioc (-L - y) (L - y)).ncard + 1 :=
    (Set.ncard_le_ncard hsub2 (hfin_Ioc.insert _)).trans (Set.ncard_insert_le _ _)
  have hdiff_nc :
      |((T ∩ Set.Ioc (-L - y) (L - y)).ncard : ℝ) / (2 * L) -
        ((T ∩ Set.Icc (-L - y) (L - y)).ncard : ℝ) / (2 * L)| ≤ 1 / (2 * L) := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * L)]
    have hnc_le' : ((T ∩ Set.Ioc (-L - y) (L - y)).ncard : ℝ) ≤
        ((T ∩ Set.Icc (-L - y) (L - y)).ncard : ℝ) := Nat.cast_le.mpr hnc_le
    have hnc_ge' : ((T ∩ Set.Icc (-L - y) (L - y)).ncard : ℝ) ≤
        ((T ∩ Set.Ioc (-L - y) (L - y)).ncard : ℝ) + 1 := by exact_mod_cast hnc_ge
    rw [abs_of_nonpos (by linarith)]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h1_2L : 1 / (2 * L) < ε / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have h_mul : 2 < ε * (2 * L) := by
      have : 2 / ε < L := by linarith
      calc 2 = ε * (2 / ε) := by field_simp [hε.ne']
        _ < ε * L := mul_lt_mul_of_pos_left this hε
        _ ≤ ε * (2 * L) := by nlinarith
    linarith
  rw [Real.dist_eq]
  have htri : |((T ∩ Set.Ioc (-L - y) (L - y)).ncard : ℝ) / (2 * L) - D| ≤
      |((T ∩ Set.Ioc (-L - y) (L - y)).ncard : ℝ) / (2 * L) -
          ((T ∩ Set.Icc (-L - y) (L - y)).ncard : ℝ) / (2 * L)| +
        |((T ∩ Set.Icc (-L - y) (L - y)).ncard : ℝ) / (2 * L) - D| := abs_sub_le _ _ _
  linarith

private lemma intervalIntegral_fejerSum_re_eq {T : Set ℝ} {M₁ R : ℝ} (hR : 0 < R)
    (h_summ : ∀ x : ℝ, Summable (fun t : T ↦ fejerSchwartzKernelScaled R hR (x - t.1)))
    (h_bd : ∀ x : ℝ, (∑' t : T, fejerSchwartzKernelScaled R hR (x - t.1)).re ≤ M₁)
    (hT_cnt : T.Countable) {L : ℝ} (hL : 1 ≤ L) :
    let K_R := fejerSchwartzKernelScaled R hR
    let g_R : ℝ → ℂ := fun x ↦ ∑' t : T, K_R (x - t.1)
    let k_R : ℝ → ℝ := fun y ↦ (K_R y).re
    (2 * L)⁻¹ * ∫ x in (-L)..L, (g_R x).re =
      ∫ y : ℝ, (2 * L)⁻¹ * ∑' t : T, (Set.Ioc (-L - t.1) (L - t.1)).indicator k_R y := by
  intro K_R g_R k_R
  have : Countable T := hT_cnt.to_subtype
  have hk_cont : Continuous k_R := Complex.continuous_re.comp K_R.continuous
  have hk_nn (y : ℝ) : 0 ≤ k_R y := fejerSchwartzKernelScaled_re_nonneg R hR y
  have hg_re (x : ℝ) : (g_R x).re = ∑' t : T, k_R (x - t.1) := Complex.reCLM.map_tsum (h_summ x)
  have h_sum_le (x : ℝ) : (∑' t : T, ‖k_R (x - t.1)‖ₑ) ≤ ENNReal.ofReal M₁ := by
    have hsumm_re : Summable (fun t : T ↦ k_R (x - t.1)) := Complex.reCLM.summable (h_summ x)
    have h_en (t : T) : ‖k_R (x - t.1)‖ₑ = ENNReal.ofReal (k_R (x - t.1)) := by
      simp [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hk_nn _)]
    simp_rw [h_en]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun t ↦ hk_nn _) hsumm_re, ← hg_re x]
    exact ENNReal.ofReal_le_ofReal (h_bd x)
  rw [intervalIntegral.integral_of_le (by linarith)]
  simp_rw [hg_re]
  let μ := volume.restrict (Set.Ioc (-L) L)
  have hmeas_t (t : T) : AEStronglyMeasurable (fun x : ℝ ↦ k_R (x - t.1)) μ :=
    (hk_cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  have h_lint_ne_top : (∑' t : T, ∫⁻ x : ℝ, ‖k_R (x - t.1)‖ₑ ∂μ) ≠ ⊤ := by
    rw [← lintegral_tsum (fun t ↦ (hmeas_t t).eNorm)]
    have h_le : (∫⁻ x : ℝ, ∑' t : T, ‖k_R (x - t.1)‖ₑ ∂μ) ≤ ∫⁻ _ : ℝ, ENNReal.ofReal M₁ ∂μ :=
      lintegral_mono h_sum_le
    have h_fin : (∫⁻ _ : ℝ, ENNReal.ofReal M₁ ∂μ) < ⊤ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    exact (h_le.trans_lt h_fin).ne
  have h1 : (∫ x in Set.Ioc (-L) L, ∑' t : T, k_R (x - t.1)) =
      ∑' t : T, ∫ x in Set.Ioc (-L) L, k_R (x - t.1) := integral_tsum hmeas_t h_lint_ne_top
  have h_ind_eq (t : T) : (∫ x in Set.Ioc (-L) L, k_R (x - t.1)) =
      ∫ y : ℝ, (Set.Ioc (-L - t.1) (L - t.1)).indicator k_R y := by
    rw [← integral_indicator measurableSet_Ioc, ← integral_add_right_eq_self _ t.1]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [Set.indicator_apply, Set.mem_Ioc, add_sub_cancel_right]
    by_cases hy : -L < y + t.1 ∧ y + t.1 ≤ L
    · simp [hy, (by linarith : -L - t.1 < y), (by linarith : y ≤ L - t.1)]
    · have hy' : ¬ (-L - t.1 < y ∧ y ≤ L - t.1) := fun h ↦ hy ⟨by linarith, by linarith⟩
      simp [hy, hy']
  have hmeas_ind (t : T) :
      AEStronglyMeasurable (fun y : ℝ ↦ (Set.Ioc (-L - t.1) (L - t.1)).indicator k_R y) volume :=
    hk_cont.aestronglyMeasurable.indicator measurableSet_Ioc
  have h_lint_ind_ne_top :
      (∑' t : T, ∫⁻ y : ℝ, ‖(Set.Ioc (-L - t.1) (L - t.1)).indicator k_R y‖ₑ ∂volume) ≠ ⊤ := by
    have h_eq_t (t : T) :
        (∫⁻ y : ℝ, ‖(Set.Ioc (-L - t.1) (L - t.1)).indicator k_R y‖ₑ ∂volume) =
          ∫⁻ x : ℝ, ‖k_R (x - t.1)‖ₑ ∂μ := by
      symm
      rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_add_right_eq_self _ t.1]
      refine lintegral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp only [Set.indicator_apply, Set.mem_Ioc, add_sub_cancel_right]
      by_cases hy : -L < y + t.1 ∧ y + t.1 ≤ L
      · simp [hy, (by linarith : -L - t.1 < y), (by linarith : y ≤ L - t.1)]
      · have hy' : ¬ (-L - t.1 < y ∧ y ≤ L - t.1) := fun h ↦ hy ⟨by linarith, by linarith⟩
        simp [hy, hy']
    simp_rw [h_eq_t]
    exact h_lint_ne_top
  rw [h1]
  simp_rw [h_ind_eq]
  rw [(integral_tsum hmeas_ind h_lint_ind_ne_top).symm, ← integral_const_mul]

private lemma intervalAverage_fejerSum_tendsto {T : Set ℝ} {K_T M₁ : ℝ}
    (hK : 0 ≤ K_T)
    (hlf : ∀ x : ℝ, (T ∩ Set.Ico x (x + 1)).Finite ∧ ((T ∩ Set.Ico x (x + 1)).ncard : ℝ) ≤ K_T)
    {D : ℝ} (hD : HasUniformDensityReal T D)
    {R : ℝ} (hR : 0 < R)
    (h_summ : ∀ x : ℝ, Summable (fun t : T ↦ fejerSchwartzKernelScaled R hR (x - t.1)))
    (h_bd : ∀ x : ℝ, (∑' t : T, fejerSchwartzKernelScaled R hR (x - t.1)).re ≤ M₁)
    (hT_cnt : T.Countable) :
    let K_R := fejerSchwartzKernelScaled R hR
    let g_R : ℝ → ℂ := fun x ↦ ∑' t : T, K_R (x - t.1)
    Tendsto (fun L : ℝ ↦ (2 * L)⁻¹ * ∫ x in (-L)..L, (g_R x).re) atTop
      (𝓝 (D * ∫ y : ℝ, (K_R y).re)) := by
  intro K_R g_R
  have : Countable T := hT_cnt.to_subtype
  let k_R : ℝ → ℝ := fun y ↦ (K_R y).re
  have hk_cont : Continuous k_R := Complex.continuous_re.comp K_R.continuous
  have hk_nn (y : ℝ) : 0 ≤ k_R y := fejerSchwartzKernelScaled_re_nonneg R hR y
  have hk_int : Integrable k_R volume := Complex.reCLM.integrable_comp K_R.integrable
  let F (L y : ℝ) : ℝ :=
    (2 * L)⁻¹ * ∑' t : T, (Set.Ioc (-L - t.1) (L - t.1)).indicator k_R y
  have h_F_eq (L y : ℝ) :
      F L y = (((T ∩ Set.Ioc (-L - y) (L - y)).ncard : ℝ) / (2 * L)) * k_R y :=
    tsum_indicator_Ioc_fejerKernel_eq (fun x ↦ (hlf x).1) k_R L y
  have h_rewrite : ∀ᶠ L : ℝ in atTop, (2 * L)⁻¹ * ∫ x in (-L)..L, (g_R x).re = ∫ y : ℝ, F L y := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    exact intervalIntegral_fejerSum_re_eq hR h_summ h_bd hT_cnt hL
  have h_lim : Tendsto (fun L : ℝ ↦ ∫ y : ℝ, F L y) atTop (𝓝 (D * ∫ y : ℝ, k_R y)) := by
    rw [show D * ∫ y : ℝ, k_R y = ∫ y : ℝ, D * k_R y from (integral_const_mul D k_R).symm]
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ (2 * K_T) * k_R y)
      (Eventually.of_forall fun L ↦ (Measurable.const_mul (Measurable.tsum fun t : T ↦
        hk_cont.measurable.indicator measurableSet_Ioc) (2 * L)⁻¹).aestronglyMeasurable)
      ?_ (hk_int.const_mul (2 * K_T)) ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with L _
      refine ae_of_all _ fun y ↦ ?_
      rw [h_F_eq L y, Real.norm_of_nonneg (mul_nonneg (by positivity) (hk_nn y))]
      refine mul_le_mul_of_nonneg_right ?_ (hk_nn y)
      have hfin_Icc : (T ∩ Set.Icc (-L - y) (L - y)).Finite :=
        finite_inter_Icc_of_ncard_Ico_one (fun x ↦ (hlf x).1) (-L - y) (L - y)
      have hnc1 : ((T ∩ Set.Ioc (-L - y) (L - y)).ncard : ℝ) ≤
          ((T ∩ Set.Icc (-L - y) (L - y)).ncard : ℝ) :=
        Nat.cast_le.mpr (Set.ncard_le_ncard
          (Set.inter_subset_inter_right T Set.Ioc_subset_Icc_self) hfin_Icc)
      have hnc2 : ((T ∩ Set.Icc (-L - y) (L - y)).ncard : ℝ) ≤
          ((L - y) - (-L - y) + 1) * K_T :=
        ncard_inter_Icc_le_of_ncard_Ico_one hK hlf (-L - y) (L - y) (by linarith)
      have hnc3 : ((T ∩ Set.Ioc (-L - y) (L - y)).ncard : ℝ) ≤ (4 * L) * K_T :=
        hnc1.trans (hnc2.trans (mul_le_mul_of_nonneg_right (by linarith) hK))
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * L)]
      linarith [show (2 * K_T) * (2 * L) = (4 * L) * K_T by ring]
    · refine ae_of_all _ fun y ↦ ?_
      simp_rw [h_F_eq]
      simpa using (tendsto_ncard_Ioc_div_two_mul hD y).mul_const (k_R y)
  exact h_lim.congr' (h_rewrite.mono fun _ h ↦ h.symm)

private lemma integral_fejerSum_mul_schwartz_eq_zero {φ : ℝ → ℝ} {T : Set ℝ}
    (hT_cnt : T.Countable) (hφ : Integrable φ volume) (hsupp : HasCompactSupport φ)
    (hnonneg : 0 ≤ᵐ[volume] φ)
    (htile : ∀ᵐ x ∂volume, Summable (fun t : T ↦ φ (x - t.1)) ∧ (∑' t : T, φ (x - t.1)) = 1)
    {R M₁ : ℝ} (hR : 0 < R)
    (hg_summ : ∀ x : ℝ, Summable (fun t : T ↦ fejerSchwartzKernelScaled R hR (x - t.1)))
    (hg_re : ∀ x : ℝ,
      (∑' t : T, fejerSchwartzKernelScaled R hR (x - t.1)).im = 0 ∧
      0 ≤ (∑' t : T, fejerSchwartzKernelScaled R hR (x - t.1)).re ∧
      (∑' t : T, fejerSchwartzKernelScaled R hR (x - t.1)).re ≤ M₁)
    {Z_R : Finset ℝ} (h0_mem : (0 : ℝ) ∈ (Z_R : Set ℝ))
    (hZ_mem : ∀ ξ : ℝ, |ξ| ≤ R → 𝓕 (fun x : ℝ ↦ (φ x : ℂ)) (-ξ) = 0 → ξ ∈ (Z_R : Set ℝ))
    (u : 𝓢(ℝ, ℂ)) (hu_supp : HasCompactSupport (𝓕 (u : ℝ → ℂ)))
    (hu_disj : Disjoint (tsupport (𝓕 (u : ℝ → ℂ))) (Z_R : Set ℝ)) :
    ∫ y : ℝ, (∑' t : T, fejerSchwartzKernelScaled R hR (y - t.1)) * u y = 0 := by
  let φℂ : ℝ → ℂ := fun x ↦ (φ x : ℂ)
  let K_R : 𝓢(ℝ, ℂ) := fejerSchwartzKernelScaled R hR
  let g_R : ℝ → ℂ := fun x ↦ ∑' t : T, K_R (x - t.1)
  let KR_hat_neg : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E := ℝ)) (FourierTransform.fourierCLM ℂ 𝓢(ℝ, ℂ) K_R)
  let ψ_u : 𝓢(ℝ, ℂ) :=
    SchwartzMap.pairing (.mul ℂ ℂ) KR_hat_neg (FourierTransform.fourierCLM ℂ 𝓢(ℝ, ℂ) u)
  have hψ_u_apply (ξ : ℝ) : ψ_u ξ = 𝓕 (K_R : ℝ → ℂ) (-ξ) * 𝓕 (u : ℝ → ℂ) ξ := by
    simp [ψ_u, KR_hat_neg, SchwartzMap.fourier_coe]
  have hψ_u_supp : HasCompactSupport (ψ_u : ℝ → ℂ) := by
    rw [show (ψ_u : ℝ → ℂ) = fun ξ ↦ 𝓕 (K_R : ℝ → ℂ) (-ξ) * 𝓕 (u : ℝ → ℂ) ξ from
      funext hψ_u_apply]
    exact hu_supp.mul_left
  have hψ_u_disj : Disjoint (tsupport (ψ_u : ℝ → ℂ)) {ξ : ℝ | 𝓕 φℂ (-ξ) = 0} := by
    rw [Set.disjoint_left]
    intro ξ hξ hφ0
    have hfun_eq : (ψ_u : ℝ → ℂ) = (KR_hat_neg : ℝ → ℂ) * 𝓕 (u : ℝ → ℂ) :=
      funext fun y ↦ by simpa [KR_hat_neg, SchwartzMap.fourier_coe] using hψ_u_apply y
    rw [hfun_eq] at hξ
    have hξ_KR : ξ ∈ tsupport (KR_hat_neg : ℝ → ℂ) := tsupport_mul_subset_left hξ
    have hξ_u : ξ ∈ tsupport (𝓕 (u : ℝ → ℂ)) := tsupport_mul_subset_right hξ
    have hKR_sub : tsupport (KR_hat_neg : ℝ → ℂ) ⊆ Set.Icc (-R) R := by
      intro y hy
      by_contra hy_not
      have hy_neg_not : -y ∉ Set.Ioo (-R) R := by
        intro hmem
        exact hy_not ⟨by linarith [hmem.1, hmem.2], by linarith [hmem.1, hmem.2]⟩
      have hy_not_ts : -y ∉ tsupport (𝓕 (K_R : ℝ → ℂ)) :=
        fun hmem ↦ hy_neg_not (tsupport_fourier_fejerSchwartzKernelScaled_subset R hR hmem)
      have hev : 𝓕 (K_R : ℝ → ℂ) =ᶠ[𝓝 (-y)] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp hy_not_ts
      have hev_neg : (KR_hat_neg : ℝ → ℂ) =ᶠ[𝓝 y] 0 := by
        have hcont_neg : ContinuousAt Neg.neg y := continuous_neg.continuousAt
        filter_upwards [hcont_neg.preimage_mem_nhds hev] with z hz
        simpa [KR_hat_neg, SchwartzMap.fourier_coe] using hz
      exact absurd hy (notMem_tsupport_iff_eventuallyEq.mpr hev_neg)
    have hξ_abs : |-ξ| ≤ R := by
      have := hKR_sub hξ_KR
      rw [abs_neg]
      exact abs_le.mpr this
    have hξ_in_Z : ξ ∈ (Z_R : Set ℝ) := hZ_mem ξ (by simpa using hξ_abs) hφ0
    exact Set.disjoint_left.mp hu_disj hξ_u hξ_in_Z
  have hψ_u_zero : ψ_u 0 = 0 := by
    have h0_not : (0 : ℝ) ∉ tsupport (𝓕 (u : ℝ → ℂ)) := Set.disjoint_right.mp hu_disj h0_mem
    rw [hψ_u_apply, image_eq_zero_of_notMem_tsupport h0_not, mul_zero]
  have hpair (t : ℝ) : ∫ x : ℝ, K_R (x - t) * u x = (𝓕⁻ ψ_u : 𝓢(ℝ, ℂ)) t := by
    have hu_inv : u = 𝓕⁻ (FourierTransform.fourierCLM ℂ 𝓢(ℝ, ℂ) u) :=
      (FourierPair.fourierInv_fourier_eq u).symm
    calc ∫ x : ℝ, K_R (x - t) * u x
        = ∫ x : ℝ, K_R (x - t) *
            (𝓕⁻ (FourierTransform.fourierCLM ℂ 𝓢(ℝ, ℂ) u) : 𝓢(ℝ, ℂ)) x := by
              congr 1; ext x; rw [← hu_inv]
      _ = ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * (ξ * t)) * Complex.I) *
            ((FourierTransform.fourierCLM ℂ 𝓢(ℝ, ℂ) u : 𝓢(ℝ, ℂ)) ξ * 𝓕 (K_R : ℝ → ℂ) (-ξ)) :=
          integral_shift_mul_fourierInv_schwartz K_R.integrable _ t
      _ = (𝓕⁻ ψ_u : 𝓢(ℝ, ℂ)) t := by
          rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
          refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
          simp only [Real.inner_apply, smul_eq_mul, hψ_u_apply, FourierTransform.fourierCLM_apply,
            SchwartzMap.fourier_coe]
          ring
  have : Countable T := hT_cnt.to_subtype
  have hmeas (t : T) : AEStronglyMeasurable (fun x : ℝ ↦ K_R (x - t.1) * u x) volume :=
    (K_R.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
      u.continuous.aestronglyMeasurable
  have h_lint_ne_top : (∑' t : T, ∫⁻ x : ℝ, ‖K_R (x - t.1) * u x‖ₑ ∂volume) ≠ ⊤ := by
    have h_eq : (∑' t : T, ∫⁻ x : ℝ, ‖K_R (x - t.1) * u x‖ₑ ∂volume) =
        ∫⁻ x : ℝ, (∑' t : T, ‖K_R (x - t.1)‖ₑ) * ‖u x‖ₑ ∂volume := by
      rw [← lintegral_tsum (fun t ↦ (hmeas t).eNorm)]
      refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp_rw [eNorm_mul, ENNReal.tsum_mul_right]
    have h_bd_enorm (x : ℝ) : (∑' t : T, ‖K_R (x - t.1)‖ₑ) ≤ ENNReal.ofReal M₁ := by
      have hnorm_re (y : ℝ) : ‖K_R y‖ = (K_R y).re := by
        have hy : K_R y = ((K_R y).re : ℂ) :=
          Complex.ext rfl (fejerSchwartzKernelScaled_im R hR y)
        conv_lhs => rw [hy]
        rw [Complex.norm_real, Real.norm_of_nonneg (fejerSchwartzKernelScaled_re_nonneg R hR y)]
      let k_R_re : T → ℝ := fun t ↦ (K_R (x - t.1)).re
      have hk_nn (t : T) : 0 ≤ k_R_re t := fejerSchwartzKernelScaled_re_nonneg R hR (x - t.1)
      have h_en (t : T) : ‖K_R (x - t.1)‖ₑ = ENNReal.ofReal (k_R_re t) := by
        rw [← ofReal_norm, hnorm_re]
      simp_rw [h_en]
      have hsumm_re : Summable k_R_re := Complex.reCLM.summable (hg_summ x)
      rw [← ENNReal.ofReal_tsum_of_nonneg hk_nn hsumm_re]
      have hmap : (g_R x).re = ∑' t : T, k_R_re t := Complex.reCLM.map_tsum (hg_summ x)
      rw [← hmap]
      exact ENNReal.ofReal_le_ofReal (hg_re x).2.2
    rw [h_eq]
    have h_le : (∫⁻ x : ℝ, (∑' t : T, ‖K_R (x - t.1)‖ₑ) * ‖u x‖ₑ ∂volume) ≤
        ∫⁻ x : ℝ, ENNReal.ofReal M₁ * ‖u x‖ₑ ∂volume :=
      lintegral_mono fun x ↦ mul_le_mul_of_nonneg_right (h_bd_enorm x) (by positivity)
    have h_fin : (∫⁻ x : ℝ, ENNReal.ofReal M₁ * ‖u x‖ₑ ∂volume) < ⊤ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.integrable.2
    exact (h_le.trans_lt h_fin).ne
  have h_int_tsum : ∫ x : ℝ, (∑' t : T, K_R (x - t.1) * u x) =
      ∑' t : T, ∫ x : ℝ, K_R (x - t.1) * u x :=
    integral_tsum hmeas h_lint_ne_top
  have h_prod_eq (y : ℝ) : g_R y * u y = ∑' t : T, K_R (y - t.1) * u y :=
    ((hg_summ y).tsum_mul_right (u y)).symm
  change ∫ y : ℝ, g_R y * u y = 0
  simp_rw [h_prod_eq]
  rw [h_int_tsum]
  simp_rw [hpair]
  have h_ann := (distributional_annihilation hT_cnt hφ hsupp hnonneg htile ψ_u hψ_u_supp
    hψ_u_disj).2
  rw [h_ann, hψ_u_zero, mul_zero]

private lemma fejerSum_l1_norm_le_of_finite_spectrum
    {φ : ℝ → ℝ} {T : Set ℝ} (hT_cnt : T.Countable) (hφ : Integrable φ volume)
    (hsupp : HasCompactSupport φ) (hnonneg : 0 ≤ᵐ[volume] φ)
    (htile : ∀ᵐ x ∂volume, Summable (fun t : T ↦ φ (x - t.1)) ∧ (∑' t : T, φ (x - t.1)) = 1)
    {D K_T M₁ C_J R : ℝ} (hK : 0 ≤ K_T)
    (hlf : ∀ x : ℝ, (T ∩ Set.Ico x (x + 1)).Finite ∧ ((T ∩ Set.Ico x (x + 1)).ncard : ℝ) ≤ K_T)
    (hD : HasUniformDensityReal T D) (hR1 : 1 ≤ R)
    (hg_cont : Continuous (fun x ↦ ∑' t : T, fejerSchwartzKernelScaled R (by positivity) (x - t.1)))
    (hg_summ :
      ∀ x : ℝ, Summable (fun t : T ↦ fejerSchwartzKernelScaled R (by positivity) (x - t.1)))
    (hg_bd : ∀ x : ℝ, ‖∑' t : T, fejerSchwartzKernelScaled R (by positivity) (x - t.1)‖ ≤ M₁)
    (hg_re : ∀ x : ℝ,
      (∑' t : T, fejerSchwartzKernelScaled R (by positivity) (x - t.1)).im = 0 ∧
      0 ≤ (∑' t : T, fejerSchwartzKernelScaled R (by positivity) (x - t.1)).re ∧
      (∑' t : T, fejerSchwartzKernelScaled R (by positivity) (x - t.1)).re ≤ M₁)
    (hzeros_fin : {ξ : ℝ | |ξ| ≤ R ∧ 𝓕 (fun x : ℝ ↦ (φ x : ℂ)) ξ = 0}.Finite)
    (hzeros_card : ({ξ : ℝ | |ξ| ≤ R ∧ 𝓕 (fun x : ℝ ↦ (φ x : ℂ)) ξ = 0}.ncard : ℝ) ≤ C_J * R) :
    ∃ (Z_R' : Finset ℝ) (c' : ℝ → ℂ),
      (∑ μ ∈ Z_R', ‖c' μ‖) ≤
        Real.sqrt ((C_J + 1) * (M₁ * D * ∫ y : ℝ, (fejerSchwartzKernel y).re)) ∧
      ∀ x : ℝ, ∑' t : T, fejerSchwartzKernelScaled R (by positivity) (x - t.1) =
        ∑ μ ∈ Z_R', c' μ * (Real.fourierChar (μ * x) : ℂ) := by
  classical
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  let K_R : 𝓢(ℝ, ℂ) := fejerSchwartzKernelScaled R hR
  let g_R : ℝ → ℂ := fun x ↦ ∑' t : T, K_R (x - t.1)
  let Z_R_set : Set ℝ :=
    insert (0 : ℝ) (Neg.neg '' {ξ : ℝ | |ξ| ≤ R ∧ 𝓕 (fun x : ℝ ↦ (φ x : ℂ)) ξ = 0})
  have hZ_fin : Z_R_set.Finite := (hzeros_fin.image Neg.neg).insert 0
  let Z_R : Finset ℝ := hZ_fin.toFinset
  have hZ_card : (Z_R.card : ℝ) ≤ C_J * R + 1 := by
    rw [← Set.ncard_eq_toFinset_card _ hZ_fin]
    have h1 : (Z_R_set.ncard : ℝ) ≤
        ((Neg.neg '' {ξ : ℝ | |ξ| ≤ R ∧ 𝓕 (fun x : ℝ ↦ (φ x : ℂ)) ξ = 0}).ncard : ℝ) + 1 := by
      exact_mod_cast Set.ncard_insert_le _ _
    have h2 : ((Neg.neg '' {ξ : ℝ | |ξ| ≤ R ∧ 𝓕 (fun x : ℝ ↦ (φ x : ℂ)) ξ = 0}).ncard : ℝ) ≤
        ({ξ : ℝ | |ξ| ≤ R ∧ 𝓕 (fun x : ℝ ↦ (φ x : ℂ)) ξ = 0}.ncard : ℝ) := by
      exact_mod_cast Set.ncard_image_le hzeros_fin
    linarith
  have hspec : ∀ u : 𝓢(ℝ, ℂ),
      HasCompactSupport (𝓕 (u : ℝ → ℂ)) →
      Disjoint (tsupport (𝓕 (u : ℝ → ℂ))) (Z_R : Set ℝ) →
      ∫ y : ℝ, g_R y * u y = 0 := by
    intro u hu_supp hu_disj
    refine integral_fejerSum_mul_schwartz_eq_zero hT_cnt hφ hsupp hnonneg htile hR hg_summ hg_re
      ?_ ?_ u hu_supp hu_disj
    · dsimp only [Z_R]; rw [Finset.mem_coe, Set.Finite.mem_toFinset]; exact Or.inl rfl
    · intro ξ hξ hφ0
      dsimp only [Z_R]; rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact Or.inr ⟨-ξ, ⟨by simpa [abs_neg] using hξ, hφ0⟩, neg_neg ξ⟩
  obtain ⟨c, hc⟩ := exists_eq_sum_fourierChar_of_integral_schwartz_eq_zero hg_cont ⟨M₁, hg_bd⟩ Z_R
    hspec
  let Z_R' : Finset ℝ := Z_R.image Neg.neg
  let c' : ℝ → ℂ := fun μ ↦ c (-μ)
  have hg_rep : ∀ x : ℝ, g_R x = ∑ μ ∈ Z_R', c' μ * (Real.fourierChar (μ * x) : ℂ) := by
    intro x
    dsimp only [g_R, K_R]
    rw [hc x, Finset.sum_image (fun _ _ _ _ h ↦ neg_inj.mp h)]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    simp [c', neg_mul]
  have hZ'_card : (Z_R'.card : ℝ) ≤ C_J * R + 1 :=
    (Nat.cast_le.mpr Finset.card_image_le).trans hZ_card
  have h_parseval : Tendsto
      (fun L : ℝ ↦ (2 * L)⁻¹ * ∫ x in (-L)..L, ‖g_R x‖ ^ 2)
      atTop (𝓝 (∑ μ ∈ Z_R', ‖c' μ‖ ^ 2)) := by
    have heq : (fun L : ℝ ↦ (2 * L)⁻¹ * ∫ x in (-L)..L, ‖g_R x‖ ^ 2) =
        fun L : ℝ ↦ (2 * L)⁻¹ * ∫ x in (-L)..L,
          ‖∑ μ ∈ Z_R', c' μ * (Real.fourierChar (μ * x) : ℂ)‖ ^ 2 := by
      ext L; congr 1
      exact intervalIntegral.integral_congr_ae (ae_of_all _ fun x _ ↦ by rw [hg_rep x])
    rw [heq]; exact tendsto_intervalAverage_norm_sq_sum_fourierChar Z_R' c'
  have h_avg : Tendsto
      (fun L : ℝ ↦ M₁ * ((2 * L)⁻¹ * ∫ x in (-L)..L, (g_R x).re))
      atTop (𝓝 (M₁ * (D * ∫ y : ℝ, (K_R y).re))) :=
    (intervalAverage_fejerSum_tendsto hK hlf hD hR hg_summ (fun x ↦ (hg_re x).2.2)
      hT_cnt).const_mul M₁
  have h_le_avg : ∑ μ ∈ Z_R', ‖c' μ‖ ^ 2 ≤ M₁ * (D * ∫ y : ℝ, (K_R y).re) := by
    refine le_of_tendsto_of_tendsto h_parseval h_avg ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ ‖g_R x‖ ^ 2) volume (-L) L :=
      ((hg_cont.norm).pow 2).intervalIntegrable (-L) L
    have hint2 : IntervalIntegrable (fun x : ℝ ↦ M₁ * (g_R x).re) volume (-L) L :=
      (continuous_const.mul (Complex.continuous_re.comp hg_cont)).intervalIntegrable (-L) L
    have hmono : (∫ x in (-L)..L, ‖g_R x‖ ^ 2) ≤ ∫ x in (-L)..L, M₁ * (g_R x).re := by
      refine intervalIntegral.integral_mono_on (by linarith) hint1 hint2 fun x _ ↦ ?_
      obtain ⟨him, hre_nn, hre_le⟩ := hg_re x
      have hnorm_eq : ‖g_R x‖ = (g_R x).re := by
        have hx : g_R x = ((g_R x).re : ℂ) := Complex.ext rfl him
        conv_lhs => rw [hx]; rw [Complex.norm_real, Real.norm_of_nonneg hre_nn]
      rw [hnorm_eq, sq]; exact mul_le_mul_of_nonneg_right hre_le hre_nn
    rw [intervalIntegral.integral_const_mul] at hmono
    calc (2 * L)⁻¹ * ∫ x in (-L)..L, ‖g_R x‖ ^ 2
        ≤ (2 * L)⁻¹ * (M₁ * ∫ x in (-L)..L, (g_R x).re) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = M₁ * ((2 * L)⁻¹ * ∫ x in (-L)..L, (g_R x).re) := by ring
  have h_KR_int : ∫ y : ℝ, (K_R y).re = R⁻¹ * ∫ y : ℝ, (fejerSchwartzKernel y).re := by
    have hfun : (fun y : ℝ ↦ (K_R y).re) = fun y : ℝ ↦ (fejerSchwartzKernel (R * y)).re := by
      ext y; simp [K_R, fejerSchwartzKernelScaled_apply]
    rw [hfun, Measure.integral_comp_mul_left (fun y : ℝ ↦ (fejerSchwartzKernel y).re) R,
      abs_inv, abs_of_pos hR, smul_eq_mul]
  have hI_K : 0 ≤ ∫ y : ℝ, (fejerSchwartzKernel y).re :=
    integral_nonneg fun y ↦ fejerSchwartzKernel_re_nonneg y
  have hM₁ : 0 ≤ M₁ := le_trans (hg_re 0).2.1 (hg_re 0).2.2
  have hD_nn : 0 ≤ D := hD.nonneg
  have hC_J : 0 ≤ C_J := by
    have : 0 ≤ C_J * R := le_trans (Nat.cast_nonneg _) hzeros_card
    exact nonneg_of_mul_nonneg_left this hR
  have h_l2 : ∑ μ ∈ Z_R', ‖c' μ‖ ^ 2 ≤ R⁻¹ * (M₁ * D * ∫ y : ℝ, (fejerSchwartzKernel y).re) := by
    refine h_le_avg.trans_eq ?_; rw [h_KR_int]; ring
  have h_l1_sq : (∑ μ ∈ Z_R', ‖c' μ‖) ^ 2 ≤
      (C_J + 1) * (M₁ * D * ∫ y : ℝ, (fejerSchwartzKernel y).re) := by
    calc (∑ μ ∈ Z_R', ‖c' μ‖) ^ 2
        ≤ (Z_R'.card : ℝ) * ∑ μ ∈ Z_R', ‖c' μ‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq (s := Z_R') (f := fun μ ↦ ‖c' μ‖)
      _ ≤ (C_J * R + 1) * (R⁻¹ * (M₁ * D * ∫ y : ℝ, (fejerSchwartzKernel y).re)) :=
          mul_le_mul hZ'_card h_l2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = (C_J + R⁻¹) * (M₁ * D * ∫ y : ℝ, (fejerSchwartzKernel y).re) := by
          have hR_inv : (C_J * R + 1) * R⁻¹ = C_J + R⁻¹ := by field_simp [hR.ne']
          rw [← hR_inv]; ring
      _ ≤ (C_J + 1) * (M₁ * D * ∫ y : ℝ, (fejerSchwartzKernel y).re) :=
          mul_le_mul_of_nonneg_right (by linarith [inv_le_one_of_one_le₀ hR1]) (by positivity)
  exact ⟨Z_R', c', Real.le_sqrt_of_sq_le h_l1_sq, hg_rep⟩

private lemma exists_uniform_l1_bound_fejerSum {φ : ℝ → ℝ} {T : Set ℝ}
    (hT_cnt : T.Countable) (hφ : Integrable φ volume) (hsupp : HasCompactSupport φ)
    (hnonneg : 0 ≤ᵐ[volume] φ)
    (htile : ∀ᵐ x ∂volume, Summable (fun t : T ↦ φ (x - t.1)) ∧ (∑' t : T, φ (x - t.1)) = 1) :
    ∃ (K_T M₀ : ℝ), 0 ≤ K_T ∧ 0 ≤ M₀ ∧
      (∀ x : ℝ, (T ∩ Set.Ico x (x + 1)).Finite ∧ ((T ∩ Set.Ico x (x + 1)).ncard : ℝ) ≤ K_T) ∧
      ∀ {R : ℝ} (hR1 : 1 ≤ R),
        ∃ (Z_R' : Finset ℝ) (c' : ℝ → ℂ),
          (∑ μ ∈ Z_R', ‖c' μ‖) ≤ M₀ ∧
          ∀ x : ℝ, ∑' t : T, fejerSchwartzKernelScaled R (by positivity) (x - t.1) =
            ∑ μ ∈ Z_R', c' μ * (Real.fourierChar (μ * x) : ℂ) := by
  classical
  let φℂ : ℝ → ℂ := fun x ↦ (φ x : ℂ)
  have hφℂ_int : Integrable φℂ volume := hφ.ofReal
  have hφℂ_supp : HasCompactSupport φℂ := hsupp.comp_left Complex.ofReal_zero
  have hpos : 0 < ∫ x : ℝ, φ x := integral_pos_of_ae_tsum_eq_one hT_cnt hφ hnonneg htile
  have hφℂ_nz : (∫ x : ℝ, φℂ x) ≠ 0 := by
    rw [show ∫ x : ℝ, φℂ x = ((∫ x : ℝ, φ x : ℝ) : ℂ) from integral_complex_ofReal]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hD_raw := hasUniformDensityReal_of_tilesAtLevelAEReal
    hφ.aestronglyMeasurable hnonneg hT_cnt htile
  have hD_eq := eq_inv_integral_of_tilesAtLevelAEReal_of_hasUniformDensityReal
    hφ.aestronglyMeasurable hnonneg hT_cnt htile hD_raw
  let D : ℝ := (∫ x : ℝ, φ x)⁻¹
  have hD : HasUniformDensityReal T D := by dsimp only [D]; rw [← hD_eq]; exact hD_raw
  obtain ⟨K_T, hK, hlf⟩ := exists_uniform_ncard_Ico_one_le hD
  obtain ⟨M₁, hM₁, hprops⟩ := fejerSum_props hK hlf
  obtain ⟨C_J, hC_J, hJensen⟩ := card_zeros_complexFourierIntegral_le hφℂ_int hφℂ_supp hφℂ_nz
  let I_K : ℝ := ∫ y : ℝ, (fejerSchwartzKernel y).re
  let M₀ : ℝ := Real.sqrt ((C_J + 1) * (M₁ * D * I_K))
  refine ⟨K_T, M₀, hK, Real.sqrt_nonneg _, hlf, fun {R} hR1 ↦ ?_⟩
  obtain ⟨hg_summ, hg_cont, hg_bd, hg_re⟩ := hprops hR1
  obtain ⟨hzeros_fin, hzeros_card⟩ := hJensen R hR1
  exact fejerSum_l1_norm_le_of_finite_spectrum hT_cnt hφ hsupp hnonneg htile hK hlf hD hR1
    hg_cont hg_summ hg_bd hg_re hzeros_fin hzeros_card

end FiniteSpectrumAndL1Bound

/-! ### 5. Coset-Ring Reduction, Main Theorem, and Witnesses -/

section MainTheoremAndWitnesses

/-- **Kolountzakis--Lagarias structure theorem (`[KL96]`):** every countable subset `T ⊆ ℝ`
tiled a.e. at level `1` by a compactly supported a.e.-nonnegative `L¹(ℝ)` function is a finite
disjoint union of arithmetic progressions. -/
theorem hasCompactSupportL1TilingDisjointAP : HasCompactSupportL1TilingDisjointAP := by
  classical
  intro φ T hT_cnt hφ hsupp hnonneg htile
  obtain ⟨K_T, M₀, hK, hM₀, hlf, hl1⟩ :=
    exists_uniform_l1_bound_fejerSum hT_cnt hφ hsupp hnonneg htile
  have hbound : ∀ a : ℝ →₀ ℂ,
      ‖((∑ t ∈ a.support, if t ∈ T then a t else 0) : ℂ)‖ ≤
        M₀ * ⨆ x : ℝ, ‖∑ t ∈ a.support, a t * (Real.fourierChar (x * t) : ℂ)‖ := by
    intro a
    set S_a : ℝ := ⨆ x : ℝ, ‖∑ t ∈ a.support, a t * (Real.fourierChar (x * t) : ℂ)‖
    have hbdd_a : BddAbove
        (Set.range fun x : ℝ ↦ ‖∑ t ∈ a.support, a t * (Real.fourierChar (x * t) : ℂ)‖) := by
      refine ⟨∑ t ∈ a.support, ‖a t‖, ?_⟩
      rintro _ ⟨x, rfl⟩
      calc ‖∑ t ∈ a.support, a t * (Real.fourierChar (x * t) : ℂ)‖
          ≤ ∑ t ∈ a.support, ‖a t * (Real.fourierChar (x * t) : ℂ)‖ := norm_sum_le _ _
        _ = ∑ t ∈ a.support, ‖a t‖ := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [norm_mul, Circle.norm_coe, mul_one]
    let Φ : ℝ → ℂ := fun R ↦
      ∑ t ∈ a.support, a t *
        if hR : 0 < R then ∑' s : T, fejerSchwartzKernelScaled R hR (t - s.1) else 0
    have hΦ_tend : Tendsto Φ atTop (𝓝 (∑ t ∈ a.support, if t ∈ T then a t else 0)) := by
      have hterm : ∀ t ∈ a.support, Tendsto
          (fun R : ℝ ↦ a t *
            if hR : 0 < R then ∑' s : T, fejerSchwartzKernelScaled R hR (t - s.1) else 0)
          atTop (𝓝 (if t ∈ T then a t else 0)) := fun t _ ↦ by
        have ht := (fejerSum_tendsto hK hlf t).const_mul (a t)
        simpa [mul_ite] using ht
      exact tendsto_finsetSum a.support hterm
    refine le_of_tendsto hΦ_tend.norm ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    obtain ⟨Z_R', c', hc'_l1, hg_rep⟩ := hl1 hR1
    have hΦ_eq : Φ R = ∑ μ ∈ Z_R', c' μ *
        ∑ t ∈ a.support, a t * (Real.fourierChar (μ * t) : ℂ) := by
      dsimp only [Φ]
      simp only [hR, ↓reduceDIte]
      calc ∑ t ∈ a.support, a t * ∑' s : T, fejerSchwartzKernelScaled R hR (t - s.1)
          = ∑ t ∈ a.support, a t * ∑ μ ∈ Z_R', c' μ * (Real.fourierChar (μ * t) : ℂ) :=
              Finset.sum_congr rfl fun t _ ↦ by rw [hg_rep t]
        _ = ∑ t ∈ a.support, ∑ μ ∈ Z_R', c' μ * (a t * (Real.fourierChar (μ * t) : ℂ)) :=
              Finset.sum_congr rfl fun t _ ↦ by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun μ _ ↦ by ring
        _ = ∑ μ ∈ Z_R', ∑ t ∈ a.support, c' μ * (a t * (Real.fourierChar (μ * t) : ℂ)) :=
              Finset.sum_comm
        _ = ∑ μ ∈ Z_R', c' μ * ∑ t ∈ a.support, a t * (Real.fourierChar (μ * t) : ℂ) :=
              Finset.sum_congr rfl fun μ _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hΦ_eq]
    calc ‖∑ μ ∈ Z_R', c' μ * ∑ t ∈ a.support, a t * (Real.fourierChar (μ * t) : ℂ)‖
        ≤ ∑ μ ∈ Z_R', ‖c' μ * ∑ t ∈ a.support, a t * (Real.fourierChar (μ * t) : ℂ)‖ :=
          norm_sum_le _ _
      _ = ∑ μ ∈ Z_R', ‖c' μ‖ * ‖∑ t ∈ a.support, a t * (Real.fourierChar (μ * t) : ℂ)‖ := by
          refine Finset.sum_congr rfl fun μ _ ↦ norm_mul _ _
      _ ≤ ∑ μ ∈ Z_R', ‖c' μ‖ * S_a :=
          Finset.sum_le_sum fun μ _ ↦
            mul_le_mul_of_nonneg_left (le_ciSup hbdd_a μ) (norm_nonneg _)
      _ = (∑ μ ∈ Z_R', ‖c' μ‖) * S_a := (Finset.sum_mul _ _ _).symm
      _ ≤ M₀ * S_a := by
          refine mul_le_mul_of_nonneg_right hc'_l1 ?_
          exact le_ciSup_of_le hbdd_a 0 (norm_nonneg _)
  have hT_coset : T ∈ AddSubgroup.cosetRing ℝ :=
    BohrReal.mem_addCosetRing_of_iSup_real_bound hM₀ (by simpa using hbound)
  exact isDisjointUnionArithProg_of_isBoolCombAddCosets_of_tilesAtLevelAE
    (isBoolCombAddCosets_iff_mem_cosetRing.mpr hT_coset) hT_cnt hφ hsupp hnonneg htile

/-- Direct theorem form of `MeasureTheory.hasCompactSupportL1TilingDisjointAP`. -/
theorem isDisjointUnionArithProg_of_hasCompactSupport_tilesAtLevelAE
    {φ : ℝ → ℝ} {T : Set ℝ} (hT : T.Countable)
    (hφ : Integrable φ volume) (hsupp : HasCompactSupport φ) (hnonneg : 0 ≤ᵐ[volume] φ)
    (htile : ∀ᵐ x ∂volume, Summable (fun t : T ↦ φ (x - t.1)) ∧ (∑' t : T, φ (x - t.1)) = 1) :
    IsDisjointUnionArithProg T :=
  hasCompactSupportL1TilingDisjointAP.isDisjointUnionArithProg hT hφ hsupp hnonneg htile

/-- Unconditional periodicity of any uniformly discrete countable set `T ⊆ ℝ` tiled a.e. at
level `1` by a compactly supported a.e.-nonnegative `L¹(ℝ)` function. -/
theorem isPeriodicSet_of_hasCompactSupport_tilesAtLevelAE_of_uniformlyDiscrete
    {φ : ℝ → ℝ} {T : Set ℝ} (hT : T.Countable)
    (hφ : Integrable φ volume) (hsupp : HasCompactSupport φ) (hnonneg : 0 ≤ᵐ[volume] φ)
    (htile : ∀ᵐ x ∂volume, Summable (fun t : T ↦ φ (x - t.1)) ∧ (∑' t : T, φ (x - t.1)) = 1)
    (hud : ∃ δ > 0, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → δ ≤ |x - y|) :
    IsPeriodicSet T :=
  hasCompactSupportL1TilingDisjointAP.isPeriodicSet_of_uniformlyDiscrete
    hT hφ hsupp hnonneg htile hud

/-- **Positive witness**: applying `isDisjointUnionArithProg_of_hasCompactSupport_tilesAtLevelAE`
to `φ₀ = 1_{[0, 1)}` along `ℤ`. -/
theorem compactSupportL1TilingDisjointAP_witness_indicator_Ico :
    IsDisjointUnionArithProg (Set.range (Int.cast : ℤ → ℝ)) := by
  have hw := tiling_baseCase_indicator_Ico_zero_one_range_intCast
  exact isDisjointUnionArithProg_of_hasCompactSupport_tilesAtLevelAE
    hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.2.2.1

/-- **Negative witness**: `{0} ⊆ ℝ` is nonempty and finite, hence is not a finite disjoint union
of arithmetic progressions `a_j ℤ + b_j` (`a_j > 0`) and cannot tile `ℝ` at level `1` a.e. by
any compactly supported a.e.-nonnegative `L¹` function. -/
theorem not_isDisjointUnionArithProg_singleton_zero :
    ¬ IsDisjointUnionArithProg ({0} : Set ℝ) := by
  rintro ⟨N, a, b, ha, _, heq⟩
  have h0_mem : (0 : ℝ) ∈ ⋃ j : Fin N, {x : ℝ | ∃ k : ℤ, x = a j * (k : ℝ) + b j} := by
    rw [← heq]; exact Set.mem_singleton 0
  obtain ⟨j, k, hk⟩ := Set.mem_iUnion.mp h0_mem
  have hmem1 : a j * ((k + 1 : ℤ) : ℝ) + b j ∈ ({0} : Set ℝ) := by
    rw [heq]
    exact Set.mem_iUnion.mpr ⟨j, k + 1, rfl⟩
  rw [Set.mem_singleton_iff] at hmem1
  have hpos : 0 < a j := ha j
  push_cast at hmem1
  linarith

end MainTheoremAndWitnesses

end MeasureTheory
