module

public import PaperLib.Analysis.Complex.DeBranges.Space
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import PaperLib.Analysis.Fourier.ZeroExponentialType
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp

/-!
# Orthogonality, Non-Membership, Completeness, and Parseval's Identity in De Branges Spaces

This module establishes the spectral and Hilbert-space structure of de Branges spaces
`\mathcal{H}^2(E)` associated to Hermite--Biehler functions `E : ℂ → ℂ` without real zeros:

1. **Kernel Orthogonality & Phase-Derivative Non-Membership**:
   distinct real zeros `s ≠ t` of `deBrangesA E` yield orthogonal reproducing kernels
   `deBrangesKernel E s` and `deBrangesKernel E t`; bounded phase derivatives
   `0 < c ≤ φ'(x) ≤ C` force `deBrangesA E ∉ \mathcal{H}^2(E)` by divergence of
   `∫ cos²(φ(x)) dx`.
2. **De Branges Division & Completeness**:
   closure of `\mathcal{H}^2(E)` under `dslope F z₀` at zeros `F z₀ = 0`, and completeness of
   `{deBrangesKernel E t | deBrangesA E t = 0}` whenever `deBrangesA E ∉ \mathcal{H}^2(E)`
   (proved via the Schwarz--Pick ratio bound, square-boundary maximum modulus elimination of
   `|Im z|⁻²`, Liouville polynomial growth from `ZeroExponentialType`, and root-peeling
   induction).
3. **Orthogonal Expansion & Parseval Identity (`PaperLib.Complex.deBrangesKernel_self_eq_tsum`)**:
   `(deBrangesKernel E w w).re = ∑' t : {t : ℝ // deBrangesA E t = 0}, ‖deBrangesKernel E w t‖² /
   (deBrangesKernel E t t).re` whenever `deBrangesA E ∉ \mathcal{H}^2(E)`.
4. **Concrete Witnesses**:
   explicit Hermite--Biehler functions `z + i`, `exp (-i z)`, and `1 - i z` demonstrating phase
   positivity, reproducing kernel formulas, non-membership of `deBrangesA`, and failure of
   Parseval when `deBrangesA E ∈ \mathcal{H}^2(E)`.

## Main declarations

* `PaperLib.Complex.deBrangesKernel_eq_zero_of_deBrangesA_eq_zero`,
  `PaperLib.Complex.deBrangesKernel_orthogonal_of_deBrangesA_eq_zero`: kernel orthogonality at
  zeros of `A`.
* `PaperLib.Complex.not_mem_deBrangesSpace_deBrangesA_of_phase_deriv_bounds`: non-membership under
  bounded phase derivatives.
* `PaperLib.Complex.IsInDeBrangesSpace.dslope_mem`,
  `PaperLib.Complex.IsInDeBrangesSpace.eq_zero_of_forall_deBrangesA_eq_zero`: division invariance
  and completeness.
* `PaperLib.Complex.deBrangesKernel_self_eq_tsum`: de Branges orthogonal-basis Parseval identity.
* `PaperLib.Complex.isHermiteBiehler_add_I`, `PaperLib.Complex.deBrangesKernel_add_I`,
  `PaperLib.Complex.isHermiteBiehler_cexp_neg_I_mul`,
  `PaperLib.Complex.hasEntireExponentialType_cexp_neg_I_mul`,
  `PaperLib.Complex.isDeBrangesPhase_cexp_neg_I_mul_id`,
  `PaperLib.Complex.isHermiteBiehler_one_sub_I_mul`: concrete witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Real

open Complex

namespace PaperLib.Complex

/-! ### Orthogonality and non-membership of `deBrangesA E` -/

section OrthogonalityAndNonMembership

/-- Distinct real zeros of `deBrangesA E` vanish under the reproducing kernel:
`deBrangesKernel E s t = 0`. -/
theorem deBrangesKernel_eq_zero_of_deBrangesA_eq_zero (E : ℂ → ℂ)
    {s t : ℝ} (hst : s ≠ t) (hs : deBrangesA E (s : ℂ) = 0) (ht : deBrangesA E (t : ℂ) = 0) :
    deBrangesKernel E (s : ℂ) (t : ℂ) = 0 := by
  have hne : (t : ℂ) ≠ starRingEnd ℂ (s : ℂ) := by
    rw [Complex.conj_ofReal]; exact mt (Complex.ofReal_inj.mp) hst.symm
  rw [deBrangesKernel_eq_deBrangesAB_of_ne E hne, Complex.conj_ofReal, hs, ht]
  simp

/-- Orthogonality of reproducing kernels at distinct real zeros of `deBrangesA E`. -/
theorem deBrangesKernel_orthogonal_of_deBrangesA_eq_zero {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E x ≠ 0) {s t : ℝ} (hst : s ≠ t)
    (hs : deBrangesA E (s : ℂ) = 0) (ht : deBrangesA E (t : ℂ) = 0) :
    ∫ x : ℝ, deBrangesKernel E (s : ℂ) (x : ℂ) *
        starRingEnd ℂ (deBrangesKernel E (t : ℂ) (x : ℂ)) / ((‖E (x : ℂ)‖ ^ 2 : ℝ) : ℂ) = 0 :=
  (deBrangesKernel_reproducing hE hE0 (s : ℂ) (t : ℂ)).trans
    (deBrangesKernel_eq_zero_of_deBrangesA_eq_zero E hst hs ht)

/-- **Phase-derivative non-membership**: if `E` is Hermite--Biehler without real zeros and has a
phase function `φ` with `0 < c ≤ deriv φ x ≤ C` on `ℝ`, then `deBrangesA E ∉ \mathcal{H}^2(E)`.
-/
theorem not_mem_deBrangesSpace_deBrangesA_of_phase_deriv_bounds {E : ℂ → ℂ}
    (hE : IsHermiteBiehler E) (hE0 : ∀ x : ℝ, E x ≠ 0) {φ : ℝ → ℝ} (hφ : IsDeBrangesPhase E φ)
    {c C : ℝ} (hc : 0 < c) (hbd : ∀ x : ℝ, c ≤ _root_.deriv φ x ∧ _root_.deriv φ x ≤ C) :
    ¬ IsInDeBrangesSpace E 2 (deBrangesA E) := by
  intro hA
  have hsq_int : Integrable (fun x : ℝ ↦ (Real.cos (φ x)) ^ 2) volume := by
    have hnorm_eq : ∀ x : ℝ, ‖deBrangesA E (x : ℂ) / E (x : ℂ)‖ ^ 2 = (Real.cos (φ x)) ^ 2 := by
      intro x
      let U : ℂ := E (x : ℂ) * Complex.exp (I * (φ x : ℂ))
      have hU_im : U.im = 0 := ((isDeBrangesPhase_def E φ).mp hφ).2 x
      have hU_re : U = (U.re : ℂ) := Complex.ext rfl hU_im
      have hU_ne : U.re ≠ 0 := fun h0 ↦
        mul_ne_zero (hE0 x) (Complex.exp_ne_zero _) (Complex.ext h0 hU_im)
      have hE_eq : E (x : ℂ) = (U.re : ℂ) * Complex.exp (-I * (φ x : ℂ)) := by
        rw [← hU_re]; dsimp [U]; rw [mul_assoc, ← Complex.exp_add,
          show I * (φ x : ℂ) + -I * (φ x : ℂ) = 0 by ring, Complex.exp_zero, mul_one]
      have hEs_eq : conjMirror E (x : ℂ) = (U.re : ℂ) * Complex.exp (I * (φ x : ℂ)) := by
        rw [conjMirror_apply, Complex.conj_ofReal, hE_eq, map_mul, Complex.conj_ofReal,
          ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
      have hA_eq : deBrangesA E (x : ℂ) = (U.re : ℂ) * (Real.cos (φ x) : ℂ) := by
        rw [deBrangesA_apply, hE_eq, hEs_eq]
        have hcos : Complex.exp (-I * (φ x : ℂ)) + Complex.exp (I * (φ x : ℂ)) =
            2 * (Real.cos (φ x) : ℂ) := by
          rw [show -I * (φ x : ℂ) = (-(φ x : ℂ)) * I by ring, show I * (φ x : ℂ) = (φ x : ℂ) * I
            by ring, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
            ← Complex.ofReal_cos]
          ring
        rw [← mul_add, hcos]; ring
      have hdiv_eq : deBrangesA E (x : ℂ) / E (x : ℂ) =
          (Real.cos (φ x) : ℂ) * Complex.exp (I * (φ x : ℂ)) := by
        rw [hA_eq, hE_eq, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hU_ne),
          div_eq_mul_inv, ← Complex.exp_neg, neg_mul, neg_neg]
      rw [hdiv_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show I * (φ x : ℂ) = (φ x : ℂ) * I by ring, Complex.norm_exp_ofReal_mul_I, mul_one,
        sq_abs]
    simpa only [hnorm_eq] using hA.integrable_sq_div hE hE0
  have hC_pos : 0 < C := by linarith [(hbd 0).1, (hbd 0).2]
  have hφ_cd : ContDiff ℝ 1 φ := ((isDeBrangesPhase_def E φ).mp hφ).1
  have hφ_diff : Differentiable ℝ φ := hφ_cd.differentiable (by simp)
  have hφ_lb : ∀ x : ℝ, 0 ≤ x → φ 0 + c * x ≤ φ x := fun x hx ↦ by
    have hmv := mul_sub_le_image_sub_of_le_deriv hφ_diff (fun t ↦ (hbd t).1) hx
    linarith [show c * (x - 0) ≤ φ x - φ 0 from hmv]
  have hφ_top : Tendsto φ atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono fun x hx ↦ hφ_lb x hx)
      (tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop hc))
  let k₀ : ℕ := Nat.ceil ((φ 0 + Real.pi / 3) / (2 * Real.pi)) + 1
  have hab_ex : ∀ n : ℕ, ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧
      φ a = 2 * Real.pi * ((k₀ + n : ℕ) : ℝ) - Real.pi / 3 ∧
      φ b = 2 * Real.pi * ((k₀ + n : ℕ) : ℝ) + Real.pi / 3 ∧
      2 * Real.pi / (3 * C) ≤ b - a := fun n ↦ by
    have h1 : (φ 0 + Real.pi / 3) / (2 * Real.pi) ≤ ((k₀ + n : ℕ) : ℝ) := by
      have hceil := Nat.le_ceil ((φ 0 + Real.pi / 3) / (2 * Real.pi))
      have hk' : (Nat.ceil ((φ 0 + Real.pi / 3) / (2 * Real.pi)) : ℝ) ≤
          ((k₀ + n : ℕ) : ℝ) := by exact_mod_cast (by dsimp [k₀]; omega)
      exact hceil.trans hk'
    have hfa : φ 0 ≤ 2 * Real.pi * ((k₀ + n : ℕ) : ℝ) - Real.pi / 3 := by
      rw [div_le_iff₀ (by positivity)] at h1; linarith
    have hfb : φ 0 ≤ 2 * Real.pi * ((k₀ + n : ℕ) : ℝ) + Real.pi / 3 := by
      linarith [Real.pi_pos]
    obtain ⟨a, ha0, ha_eq⟩ := intermediate_value_Ici hφ_diff.continuous.continuousOn hφ_top hfa
    obtain ⟨b, _, hb_eq⟩ := intermediate_value_Ici hφ_diff.continuous.continuousOn hφ_top hfb
    have hlt : a < b := (hφ.strictMono hE hE0).lt_iff_lt.mp (by
      rw [ha_eq, hb_eq]; linarith [Real.pi_pos])
    have hmv := image_sub_le_mul_sub_of_deriv_le hφ_diff (fun t ↦ (hbd t).2) hlt.le
    rw [hb_eq, ha_eq] at hmv
    have hlen : 2 * Real.pi / (3 * C) ≤ b - a := by
      rw [div_le_iff₀ (by positivity)]; linarith [Real.pi_pos]
    exact ⟨a, b, ha0, hlt, ha_eq, hb_eq, hlen⟩
  choose a b _ hab_lt ha_eq hb_eq hlen_ge using hab_ex
  have hmono_b : ∀ n : ℕ, b n < a (n + 1) := fun n ↦
    (hφ.strictMono hE hE0).lt_iff_lt.mp (by
      rw [hb_eq n, ha_eq (n + 1)]; push_cast; linarith [Real.pi_pos])
  have hle_ab : ∀ {m n : ℕ}, m < n → b m ≤ a n := by
    intro m n hmn
    induction n with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hmn) with hmk | rfl
      · exact (ih hmk).trans ((hab_lt k).le.trans (hmono_b k).le)
      · exact (hmono_b m).le
  have hdisj : Set.PairwiseDisjoint (univ : Set ℕ) (fun n ↦ Ico (a n) (b n)) := by
    intro m _ n _ hne
    rcases lt_or_gt_of_ne hne with hmn | hnm
    · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 ((hle_ab hmn).trans h2.1)
    · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.2 ((hle_ab hnm).trans h1.1)
  have hlb_n : ∀ n : ℕ, (1 / 4 : ℝ) * (2 * Real.pi / (3 * C)) ≤
      ∫ x in Ico (a n) (b n), (Real.cos (φ x)) ^ 2 := fun n ↦ by
    have hcos_ge : ∀ x ∈ Ico (a n) (b n), (1 / 4 : ℝ) ≤ (Real.cos (φ x)) ^ 2 := fun x hx ↦ by
      have hlo : 2 * Real.pi * ((k₀ + n : ℕ) : ℝ) - Real.pi / 3 ≤ φ x := by
        rw [← ha_eq n]; exact (hφ.strictMono hE hE0).monotone hx.1
      have hhi : φ x ≤ 2 * Real.pi * ((k₀ + n : ℕ) : ℝ) + Real.pi / 3 := by
        rw [← hb_eq n]; exact (hφ.strictMono hE hE0).monotone hx.2.le
      let θ : ℝ := φ x - ((k₀ + n : ℕ) : ℝ) * (2 * Real.pi)
      have hθ_abs : |θ| ≤ Real.pi / 3 := by
        rw [abs_le]; constructor <;> dsimp [θ] <;> linarith
      have hcos_eq : Real.cos (φ x) = Real.cos θ := by
        have h1 : φ x = θ + ((k₀ + n : ℕ) : ℝ) * (2 * Real.pi) := by dsimp [θ]; ring
        rw [h1, Real.cos_add_nat_mul_two_pi]
      have hcos_lb : 1 / 2 ≤ Real.cos θ := by
        rw [← Real.cos_abs θ, ← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
          (by linarith [Real.pi_pos]) hθ_abs
      rw [hcos_eq]; nlinarith
    have hvol : ∫ _ in Ico (a n) (b n), (1 / 4 : ℝ) = (1 / 4 : ℝ) * (b n - a n) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def, Real.volume_Ico,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (hab_lt n).le)]
    have hm := setIntegral_mono_on (integrableOn_const (C := (1 / 4 : ℝ))
        (hs := by simp [Real.volume_Ico])) hsq_int.integrableOn measurableSet_Ico hcos_ge
    rw [hvol] at hm
    exact (mul_le_mul_of_nonneg_left (hlen_ge n) (by norm_num)).trans hm
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ x : ℝ, (Real.cos (φ x)) ^ 2) /
    ((1 / 4 : ℝ) * (2 * Real.pi / (3 * C))))
  have hsum_le : ∑ n ∈ Finset.range N, ∫ x in Ico (a n) (b n), (Real.cos (φ x)) ^ 2 ≤
      ∫ x : ℝ, (Real.cos (φ x)) ^ 2 := by
    rw [← MeasureTheory.integral_biUnion_finset (Finset.range N) (fun n _ ↦ measurableSet_Ico)
      (fun m _ n _ hne ↦ hdisj (mem_univ m) (mem_univ n) hne)
      (fun n _ ↦ hsq_int.integrableOn)]
    exact setIntegral_le_integral hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hsum_ge : (N : ℝ) * ((1 / 4 : ℝ) * (2 * Real.pi / (3 * C))) ≤
      ∑ n ∈ Finset.range N, ∫ x in Ico (a n) (b n), (Real.cos (φ x)) ^ 2 := by
    have h1 : ∑ _ ∈ Finset.range N, (1 / 4 : ℝ) * (2 * Real.pi / (3 * C)) ≤
        ∑ n ∈ Finset.range N, ∫ x in Ico (a n) (b n), (Real.cos (φ x)) ^ 2 :=
      Finset.sum_le_sum fun n _ ↦ hlb_n n
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h1
  have hpos_step : 0 < (1 / 4 : ℝ) * (2 * Real.pi / (3 * C)) := by positivity
  have hlt_int : ∫ x : ℝ, (Real.cos (φ x)) ^ 2 <
      (N : ℝ) * ((1 / 4 : ℝ) * (2 * Real.pi / (3 * C))) :=
    (div_lt_iff₀ hpos_step).mp hN
  linarith

end OrthogonalityAndNonMembership

/-! ### Division invariance and completeness -/

section DivisionAndCompleteness

private lemma conjMirror_dslope (F : ℂ → ℂ) (z₀ : ℂ) :
    conjMirror (dslope F z₀) = dslope (conjMirror F) (starRingEnd ℂ z₀) := by
  ext z
  by_cases hz : z = starRingEnd ℂ z₀
  · subst hz
    rw [conjMirror_apply, starRingEnd_self_apply, dslope_same, dslope_same]
    have h := iteratedDeriv_conjMirror F 1 (starRingEnd ℂ z₀)
    simpa only [iteratedDeriv_one, starRingEnd_self_apply] using h.symm
  · have hzs : starRingEnd ℂ z ≠ z₀ := fun h0 ↦ hz (by rw [← h0, starRingEnd_self_apply])
    rw [conjMirror_apply, dslope_of_ne _ hzs, dslope_of_ne _ hz, slope_def_field, slope_def_field]
    simp only [map_div₀, map_sub, conjMirror_apply, starRingEnd_self_apply]

private lemma isInUpperHalfPlaneHardy_dslope_div {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E x ≠ 0) {G : ℂ → ℂ} (hG : IsInDeBrangesSpace E 2 G)
    {z₀ : ℂ} (hz₀ : G z₀ = 0) :
    IsInUpperHalfPlaneHardy 2 (fun z ↦ dslope G z₀ z / E z) := by
  let H : ℂ → ℂ := dslope G z₀
  have hH_diff : Differentiable ℂ H := fun z ↦
    ((hG.differentiable.analyticAt z).dslope z₀).differentiableAt
  have hH_cont : ContinuousOn (fun z ↦ H z / E z) {z : ℂ | 0 ≤ z.im} :=
    hE.continuousOn_div_im_nonneg hE0 hH_diff
  obtain ⟨M, hM, hb⟩ := hG.div_mem.exists_bound
  have hH_eq : ∀ z : ℂ, z ≠ z₀ → ‖H z / E z‖ = ‖G z / E z‖ / ‖z - z₀‖ := fun z hz ↦ by
    have hslope : H z = G z / (z - z₀) := by
      dsimp [H]; rw [dslope_of_ne _ hz, slope_def_field, hz₀, sub_zero]
    rw [hslope, div_div, norm_div, norm_div, norm_mul, div_div, mul_comm ‖E z‖, ← div_div]
  let s : Set ℝ := Icc (z₀.re - 1) (z₀.re + 1)
  have hs_meas : MeasurableSet s := measurableSet_Icc
  have hvol_s : volume s = ENNReal.ofReal 2 := by
    rw [Real.volume_Icc]; norm_num
  have hstrip_bd : ∀ (K : Set ℂ), IsCompact K → K ⊆ {z : ℂ | 0 ≤ z.im} →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ K, ‖H z / E z‖ ≤ B := fun K hK hK_sub ↦ by
    by_cases hKe : K = ∅
    · subst hKe; exact ⟨0, le_rfl, fun _ h ↦ False.elim h⟩
    obtain ⟨B, hB⟩ := hK.bddAbove_image (hH_cont.norm.mono hK_sub)
    refine ⟨max B 0, le_max_right _ _, fun z hz ↦ (hB ⟨z, hz, rfl⟩).trans (le_max_left _ _)⟩
  have hsplit_bd : ∀ {y B : ℝ}, 0 < y →
      (∀ x ∈ s, ‖H ((x : ℂ) + I * (y : ℂ)) / E ((x : ℂ) + I * (y : ℂ))‖ ≤ B) →
      0 ≤ B → (∀ x ∉ s, 1 ≤ ‖(x : ℂ) + I * (y : ℂ) - z₀‖) →
      MemLp (fun x : ℝ ↦ H ((x : ℂ) + I * (y : ℂ)) / E ((x : ℂ) + I * (y : ℂ))) 2 volume ∧
        eLpNorm (fun x : ℝ ↦ H ((x : ℂ) + I * (y : ℂ)) / E ((x : ℂ) + I * (y : ℂ))) 2 volume ≤
          ENNReal.ofReal (Real.sqrt (M ^ 2 + 2 * B ^ 2)) :=
    fun {y B} hy hs_bd hB hsc_bd ↦ by
      have hcont_y : Continuous (fun x : ℝ ↦ H ((x : ℂ) + I * (y : ℂ)) /
          E ((x : ℂ) + I * (y : ℂ))) :=
        hH_cont.comp_continuous (continuous_ofReal.add continuous_const) fun x ↦ by simp [hy.le]
      have hmem_G := (hb y hy).1
      let g_dom : ℝ → ℝ := s.indicator (fun _ ↦ B) + fun x : ℝ ↦ ‖G ((x : ℂ) + I * (y : ℂ)) /
        E ((x : ℂ) + I * (y : ℂ))‖
      have hm_ind : MemLp (s.indicator (fun _ : ℝ ↦ B)) 2 volume := by
        have haes : AEStronglyMeasurable (s.indicator (fun _ : ℝ ↦ B)) volume :=
          aestronglyMeasurable_const.indicator hs_meas
        have hsq : Integrable (fun x : ℝ ↦ ‖s.indicator (fun _ : ℝ ↦ B) x‖ ^ 2) volume := by
          have heq : (fun x : ℝ ↦ ‖s.indicator (fun _ : ℝ ↦ B) x‖ ^ 2) =
              s.indicator (fun _ : ℝ ↦ B ^ 2) := by
            ext x; by_cases hx : x ∈ s <;> simp [hx, Real.norm_of_nonneg hB]
          rw [heq, integrable_indicator_iff hs_meas]
          exact integrableOn_const (hs := by rw [hvol_s]; exact ENNReal.ofReal_ne_top)
        exact (memLp_two_iff_integrable_sq_norm haes).mpr hsq
      have hm_dom : MemLp g_dom 2 volume := hm_ind.add hmem_G.norm
      have hle_dom : ∀ x : ℝ, ‖H ((x : ℂ) + I * (y : ℂ)) / E ((x : ℂ) + I * (y : ℂ))‖ ≤
          ‖g_dom x‖ := fun x ↦ by
        have hnn : 0 ≤ g_dom x := add_nonneg
          (Set.indicator_nonneg (fun _ _ ↦ hB) x) (norm_nonneg _)
        rw [Real.norm_of_nonneg hnn]
        by_cases hx : x ∈ s
        · refine (hs_bd x hx).trans ?_
          dsimp [g_dom]; rw [Set.indicator_of_mem hx]
          linarith [norm_nonneg (G ((x : ℂ) + I * (y : ℂ)) / E ((x : ℂ) + I * (y : ℂ)))]
        · have hne : (x : ℂ) + I * (y : ℂ) ≠ z₀ := fun h0 ↦ by
            have := hsc_bd x hx; rw [h0, sub_self, norm_zero] at this; linarith
          have hle1 : ‖H ((x : ℂ) + I * (y : ℂ)) / E ((x : ℂ) + I * (y : ℂ))‖ ≤
              ‖G ((x : ℂ) + I * (y : ℂ)) / E ((x : ℂ) + I * (y : ℂ))‖ := by
            rw [hH_eq _ hne]; exact div_le_self (norm_nonneg _) (hsc_bd x hx)
          refine hle1.trans ?_
          dsimp [g_dom]; rw [Set.indicator_of_notMem hx, zero_add]
      have hm_H : MemLp (fun x : ℝ ↦ H ((x : ℂ) + I * (y : ℂ)) /
          E ((x : ℂ) + I * (y : ℂ))) 2 volume :=
        hm_dom.mono hcont_y.aestronglyMeasurable (ae_of_all _ hle_dom)
      have hsq_H : Integrable (fun x : ℝ ↦ ‖H ((x : ℂ) + I * (y : ℂ)) /
          E ((x : ℂ) + I * (y : ℂ))‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm hm_H.aestronglyMeasurable).mp hm_H
      have hsq_G := (memLp_two_iff_integrable_sq_norm hmem_G.aestronglyMeasurable).mp hmem_G
      have h_s_int : ∫ x in s, ‖H ((x : ℂ) + I * (y : ℂ)) /
          E ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤ 2 * B ^ 2 := by
        have hvol : ∫ _ in s, B ^ 2 = 2 * B ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol_s,
            ENNReal.toReal_ofReal (by norm_num)]
        rw [← hvol]
        exact setIntegral_mono_on hsq_H.integrableOn (integrableOn_const (hs := by simp [s]))
          hs_meas fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _) (hs_bd x hx) 2
      have h_sc_int : ∫ x in sᶜ, ‖H ((x : ℂ) + I * (y : ℂ)) /
          E ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤ M ^ 2 := by
        have h1 : ∫ x in sᶜ, ‖H ((x : ℂ) + I * (y : ℂ)) /
            E ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤
            ∫ x in sᶜ, ‖G ((x : ℂ) + I * (y : ℂ)) / E ((x : ℂ) + I * (y : ℂ))‖ ^ 2 := by
          refine setIntegral_mono_on hsq_H.integrableOn hsq_G.integrableOn hs_meas.compl
            fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          have hne : (x : ℂ) + I * (y : ℂ) ≠ z₀ := fun h0 ↦ by
            have := hsc_bd x hx; rw [h0, sub_self, norm_zero] at this; linarith
          rw [hH_eq _ hne]; exact div_le_self (norm_nonneg _) (hsc_bd x hx)
        have h2 := setIntegral_le_integral (s := sᶜ) hsq_G (ae_of_all _ fun _ ↦ sq_nonneg _)
        have h3 := IsInUpperHalfPlaneHardy.integral_sq_horizontal_le hM
          (G := fun z ↦ G z / E z) hb hy
        exact h1.trans (h2.trans h3)
      have htot_sq : ∫ x : ℝ, ‖H ((x : ℂ) + I * (y : ℂ)) /
          E ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤ (Real.sqrt (M ^ 2 + 2 * B ^ 2)) ^ 2 := by
        rw [← integral_add_compl hs_meas hsq_H, Real.sq_sqrt (by positivity)]
        linarith
      refine ⟨hm_H, (eLpNorm_two_le_iff_integral_sq_le (Real.sqrt_nonneg _) hm_H).mpr htot_sq⟩
  rw [isInUpperHalfPlaneHardy_def]
  refine ⟨fun z hz ↦ (hH_diff.analyticAt z).div (hE.differentiable.analyticAt z)
    (hE.ne_zero_of_mem_openUpperHalfPlane hz), ?_⟩
  rcases le_or_gt z₀.im 0 with hz0_le | hz0_pos
  · obtain ⟨B₀, hB₀, hK₀⟩ := hstrip_bd (s ×ℂ Icc 0 1)
      (isCompact_Icc.reProdIm isCompact_Icc) fun z hz ↦ hz.2.1
    refine ⟨Real.sqrt (M ^ 2 + 2 * B₀ ^ 2), Real.sqrt_nonneg _, fun y hy ↦ ?_⟩
    by_cases hy1 : 1 ≤ y
    · have hge1 : ∀ x : ℝ, 1 ≤ ‖(x : ℂ) + I * (y : ℂ) - z₀‖ := fun x ↦ by
        have him : 1 ≤ |((x : ℂ) + I * (y : ℂ) - z₀).im| := by
          simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
            Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, one_mul, zero_add]
          exact le_trans (by linarith) (le_abs_self _)
        exact him.trans (Complex.abs_im_le_norm _)
      have hcont_y : Continuous (fun x : ℝ ↦ H ((x : ℂ) + I * (y : ℂ)) /
          E ((x : ℂ) + I * (y : ℂ))) :=
        hH_cont.comp_continuous (continuous_ofReal.add continuous_const) fun x ↦ by simp [hy.le]
      have hle_G : ∀ x : ℝ, ‖H ((x : ℂ) + I * (y : ℂ)) / E ((x : ℂ) + I * (y : ℂ))‖ ≤
          ‖G ((x : ℂ) + I * (y : ℂ)) / E ((x : ℂ) + I * (y : ℂ))‖ := fun x ↦ by
        have hne : (x : ℂ) + I * (y : ℂ) ≠ z₀ := fun h0 ↦ by
          have := hge1 x; rw [h0, sub_self, norm_zero] at this; linarith
        rw [hH_eq _ hne]; exact div_le_self (norm_nonneg _) (hge1 x)
      have hm_H := (hb y hy).1.mono hcont_y.aestronglyMeasurable (ae_of_all _ hle_G)
      refine ⟨hm_H, (eLpNorm_mono hcont_y.aestronglyMeasurable hle_G).trans ((hb y hy).2.trans ?_)⟩
      exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le (by nlinarith))
    · push Not at hy1
      refine hsplit_bd hy (fun x hx ↦ hK₀ _ ⟨by simpa [s] using hx, by simp [hy.le, hy1.le]⟩)
        hB₀ (fun x hx ↦ ?_)
      have hx_ge : 1 ≤ |x - z₀.re| := by
        simp only [s, mem_Icc, not_and, not_le] at hx
        rcases le_or_gt (z₀.re - 1) x with h1 | h1
        · have := hx h1; rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
      exact hx_ge.trans (by
        have hre : ((x : ℂ) + I * (y : ℂ) - z₀).re = x - z₀.re := by simp
        simpa only [← hre] using Complex.abs_re_le_norm ((x : ℂ) + I * (y : ℂ) - z₀))
  · obtain ⟨B₁, hB₁, hK₁⟩ := hstrip_bd (s ×ℂ Icc (z₀.im / 2) (3 * z₀.im / 2))
      (isCompact_Icc.reProdIm isCompact_Icc) fun z hz ↦ by
        change 0 ≤ z.im
        have hz2 : z.im ∈ Icc (z₀.im / 2) (3 * z₀.im / 2) := (Complex.mem_reProdIm.mp hz).2
        linarith [hz0_pos, hz2.1]
    refine ⟨Real.sqrt (((2 / z₀.im) * M) ^ 2 + M ^ 2 + 2 * B₁ ^ 2), Real.sqrt_nonneg _,
      fun y hy ↦ ?_⟩
    by_cases hmid : z₀.im / 2 ≤ y ∧ y ≤ 3 * z₀.im / 2
    · have hbd_res := hsplit_bd hy
        (fun x hx ↦ hK₁ _ ⟨by simpa [s] using hx, by simp [hmid.1, hmid.2]⟩)
        hB₁ (fun x hx ↦ ?_)
      · refine ⟨hbd_res.1, hbd_res.2.trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_))⟩
        nlinarith [sq_nonneg ((2 / z₀.im) * M)]
      · have hx_ge : 1 ≤ |x - z₀.re| := by
          simp only [s, mem_Icc, not_and, not_le] at hx
          rcases le_or_gt (z₀.re - 1) x with h1 | h1
          · have := hx h1; rw [abs_of_pos (by linarith)]; linarith
          · rw [abs_of_neg (by linarith)]; linarith
        exact hx_ge.trans (by
          have hre : ((x : ℂ) + I * (y : ℂ) - z₀).re = x - z₀.re := by simp
          simpa only [← hre] using Complex.abs_re_le_norm ((x : ℂ) + I * (y : ℂ) - z₀))
    · have hge_im : ∀ x : ℝ, z₀.im / 2 ≤ ‖(x : ℂ) + I * (y : ℂ) - z₀‖ := fun x ↦ by
        have him : z₀.im / 2 ≤ |((x : ℂ) + I * (y : ℂ) - z₀).im| := by
          simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
            Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, one_mul, zero_add]
          rcases not_and_or.mp hmid with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact him.trans (Complex.abs_im_le_norm _)
      have hcont_y : Continuous (fun x : ℝ ↦ H ((x : ℂ) + I * (y : ℂ)) /
          E ((x : ℂ) + I * (y : ℂ))) :=
        hH_cont.comp_continuous (continuous_ofReal.add continuous_const) fun x ↦ by simp [hy.le]
      have hle_G : ∀ x : ℝ, ‖H ((x : ℂ) + I * (y : ℂ)) / E ((x : ℂ) + I * (y : ℂ))‖ ≤
          ‖((2 / z₀.im : ℝ) : ℂ) * (G ((x : ℂ) + I * (y : ℂ)) /
            E ((x : ℂ) + I * (y : ℂ)))‖ := fun x ↦ by
        have hne : (x : ℂ) + I * (y : ℂ) ≠ z₀ := fun h0 ↦ by
          have := hge_im x; rw [h0, sub_self, norm_zero] at this; linarith
        rw [hH_eq _ hne, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ (by positivity)
          (by simpa [one_div, inv_div] using hge_im x)) (norm_nonneg _)
      have hm_H := ((hb y hy).1.const_mul ((2 / z₀.im : ℝ) : ℂ)).mono hcont_y.aestronglyMeasurable
        (ae_of_all _ hle_G)
      refine ⟨hm_H, (eLpNorm_mono hcont_y.aestronglyMeasurable hle_G).trans ?_⟩
      have hrew : (fun x : ℝ ↦ ((2 / z₀.im : ℝ) : ℂ) *
          (G ((x : ℂ) + I * (y : ℂ)) / E ((x : ℂ) + I * (y : ℂ)))) =
          ((2 / z₀.im : ℝ) : ℂ) • (fun x : ℝ ↦ G ((x : ℂ) + I * (y : ℂ)) /
            E ((x : ℂ) + I * (y : ℂ))) := rfl
      rw [hrew, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      calc ENNReal.ofReal (2 / z₀.im) *
            eLpNorm (fun x : ℝ ↦ G ((x : ℂ) + I * (y : ℂ)) / E ((x : ℂ) + I * (y : ℂ))) 2 volume
          ≤ ENNReal.ofReal (2 / z₀.im) * ENNReal.ofReal M :=
            mul_le_mul_of_nonneg_left (hb y hy).2 (by positivity)
        _ = ENNReal.ofReal ((2 / z₀.im) * M) := (ENNReal.ofReal_mul (by positivity)).symm
        _ ≤ ENNReal.ofReal (Real.sqrt (((2 / z₀.im) * M) ^ 2 + M ^ 2 + 2 * B₁ ^ 2)) :=
            ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg B₁]))

/-- **De Branges division invariance**: if `F ∈ \mathcal{H}^2(E)` vanishes at `z₀ : ℂ`, then
`dslope F z₀ ∈ \mathcal{H}^2(E)`. -/
theorem IsInDeBrangesSpace.dslope_mem {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E x ≠ 0) {F : ℂ → ℂ} (hF : IsInDeBrangesSpace E 2 F)
    {z₀ : ℂ} (hz₀ : F z₀ = 0) :
    IsInDeBrangesSpace E 2 (dslope F z₀) := by
  rw [isInDeBrangesSpace_def]
  refine ⟨fun z ↦ ((hF.differentiable.analyticAt z).dslope z₀).differentiableAt,
    isInUpperHalfPlaneHardy_dslope_div hE hE0 hF hz₀, ?_⟩
  rw [conjMirror_dslope F z₀]
  have hcm0 : Complex.conjMirror F (starRingEnd ℂ z₀) = 0 := by simp [conjMirror_apply, hz₀]
  exact isInUpperHalfPlaneHardy_dslope_div hE hE0 hF.conjMirror hcm0

/-- **Completeness of `{deBrangesKernel E t | deBrangesA E t = 0}`**: if `E` is Hermite--Biehler
without real zeros and `deBrangesA E ∉ \mathcal{H}^2(E)`, then any `F ∈ \mathcal{H}^2(E)`
vanishing at every real zero of `deBrangesA E` is identically zero. -/
theorem IsInDeBrangesSpace.eq_zero_of_forall_deBrangesA_eq_zero {E : ℂ → ℂ}
    (hE : IsHermiteBiehler E) (hE0 : ∀ x : ℝ, E x ≠ 0)
    (hA_not : ¬ IsInDeBrangesSpace E 2 (deBrangesA E)) {F : ℂ → ℂ}
    (hF : IsInDeBrangesSpace E 2 F) (hzero : ∀ t : ℝ, deBrangesA E (t : ℂ) = 0 → F (t : ℂ) = 0) :
    F = 0 := by
  let G : ℂ → ℂ := fun z ↦
    if deBrangesA E z = 0 then deriv F z / deriv (deBrangesA E) z else F z / deBrangesA E z
  have hA_diff := differentiable_deBrangesA hE.differentiable
  have hA_deriv_ne : ∀ z : ℂ, deBrangesA E z = 0 → deriv (deBrangesA E) z ≠ 0 := fun z hz ↦ by
    have hz_im := hE.im_eq_zero_of_deBrangesA_eq_zero hz
    have hzr : z = (z.re : ℂ) := Complex.ext rfl hz_im
    rw [hzr] at hz ⊢
    have hpos := deBrangesKernel_self_pos hE hE0 (z.re : ℂ)
    have hker_ne : (Real.pi : ℂ) * deBrangesKernel E (z.re : ℂ) (z.re : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        (fun h0 ↦ by rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos)
    have hdA := hA_diff.differentiableAt (x := (z.re : ℂ))
    have hdB := (differentiable_deBrangesB hE.differentiable).differentiableAt (x := (z.re : ℂ))
    have hder : HasDerivAt (fun u : ℂ ↦ (deBrangesA E (z.re : ℂ) * deBrangesB E u -
          deBrangesA E u * deBrangesB E (z.re : ℂ)) / (Real.pi : ℂ))
        ((deBrangesA E (z.re : ℂ) * deriv (deBrangesB E) (z.re : ℂ) -
          deriv (deBrangesA E) (z.re : ℂ) * deBrangesB E (z.re : ℂ)) / (Real.pi : ℂ))
        (z.re : ℂ) := ((hdB.hasDerivAt.const_mul _).sub (hdA.hasDerivAt.mul_const _)).div_const _
    have hker_eq : (Real.pi : ℂ) * deBrangesKernel E (z.re : ℂ) (z.re : ℂ) =
        -deriv (deBrangesA E) (z.re : ℂ) * deBrangesB E (z.re : ℂ) := by
      rw [deBrangesKernel_eq_deBrangesAB, Complex.conj_ofReal, dslope_same, hder.deriv,
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), hz, zero_mul, zero_sub,
        neg_mul]
    rw [hker_eq] at hker_ne
    exact neg_ne_zero.mp (left_ne_zero_of_mul hker_ne)
  have hG_diff : Differentiable ℂ G := fun z ↦ by
    by_cases hAz : deBrangesA E z = 0
    · have hFz : F z = 0 := by
        have hz_im := hE.im_eq_zero_of_deBrangesA_eq_zero hAz
        have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz_im])
        have hz' : deBrangesA E (z.re : ℂ) = 0 := by rwa [← hzr]
        rw [hzr]; exact hzero z.re hz'
      have hAn_d : AnalyticAt ℂ (dslope (deBrangesA E) z) z := (hA_diff.analyticAt z).dslope z
      have hAn_F : AnalyticAt ℂ (dslope F z) z := (hF.differentiable.analyticAt z).dslope z
      have hd_ne : dslope (deBrangesA E) z z ≠ 0 := by
        rw [dslope_same]; exact hA_deriv_ne z hAz
      have hev_ne : ∀ᶠ u in 𝓝 z, dslope (deBrangesA E) z u ≠ 0 :=
        hAn_d.continuousAt.eventually_ne hd_ne
      have hev_eq : G =ᶠ[𝓝 z] fun u ↦ dslope F z u / dslope (deBrangesA E) z u := by
        filter_upwards [hev_ne] with u hu
        by_cases huz : u = z
        · subst huz; dsimp only [G]; simp only [hAz, ↓reduceIte, dslope_same]
        · have hAu : deBrangesA E u ≠ 0 := fun h0 ↦ by
            apply hu
            rw [dslope_of_ne _ huz, slope_def_field, h0, hAz, sub_self, zero_div]
          rw [dslope_of_ne _ huz, dslope_of_ne _ huz, slope_def_field, slope_def_field,
            hFz, hAz, sub_zero, sub_zero, div_div_div_cancel_right₀ (sub_ne_zero.mpr huz)]
          dsimp only [G]; simp only [hAu, ↓reduceIte]
      exact ((hAn_F.div hAn_d hd_ne).differentiableAt).congr_of_eventuallyEq hev_eq
    · have hev_ne : ∀ᶠ u in 𝓝 z, deBrangesA E u ≠ 0 :=
        hA_diff.continuous.continuousAt.eventually_ne hAz
      have hev_eq : G =ᶠ[𝓝 z] fun u ↦ F u / deBrangesA E u :=
        hev_ne.mono fun u hu ↦ by dsimp only [G]; simp only [hu, ↓reduceIte]
      exact ((hF.differentiable.differentiableAt.div hA_diff.differentiableAt
        hAz).congr_of_eventuallyEq hev_eq)
  have hGF : ∀ z : ℂ, G z * deBrangesA E z = F z := fun z ↦ by
    by_cases hAz : deBrangesA E z = 0
    · have hFz : F z = 0 := by
        have hz_im := hE.im_eq_zero_of_deBrangesA_eq_zero hAz
        have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz_im])
        have hz' : deBrangesA E (z.re : ℂ) = 0 := by rwa [← hzr]
        rw [hzr]; exact hzero z.re hz'
      dsimp only [G]; simp only [hAz, ↓reduceIte, mul_zero, hFz]
    · dsimp only [G]; simp only [hAz, ↓reduceIte, div_mul_cancel₀ _ hAz]
  obtain ⟨M₁, hM₁, hb₁⟩ := hF.div_mem.exists_bound
  obtain ⟨M₂, hM₂, hb₂⟩ := hF.conjMirror_div_mem.exists_bound
  obtain ⟨C_r, hCr_pos, hB_A⟩ := hE.norm_deBrangesB_div_deBrangesA_le
  let K₀ : ℝ := ((max M₁ M₂) / Real.sqrt (4 * Real.pi)) * (1 + C_r) + 1
  have hK0_nn : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hG_off : ∀ z : ℂ, z.im ≠ 0 →
      ‖G z‖ ≤ K₀ * (1 + ‖z‖ ^ 2) * (1 / Real.sqrt |z.im| + 1 / (|z.im| * Real.sqrt |z.im|)) := by
    intro z hz
    have hAz : deBrangesA E z ≠ 0 := hE.deBrangesA_ne_zero_of_im_ne_zero hz
    have hGz : G z = F z / deBrangesA E z := by
      dsimp only [G]; simp only [hAz, ↓reduceIte]
    have hE_div : E z / deBrangesA E z = 1 - I * (deBrangesB E z / deBrangesA E z) := by
      field_simp [hAz]; rw [deBrangesA_sub_I_mul_deBrangesB]
    rcases lt_or_gt_of_ne hz with hz_neg | hz_pos
    · have hzs : starRingEnd ℂ z ∈ openUpperHalfPlane :=
        mem_openUpperHalfPlane_iff.mpr (by simpa using hz_neg)
      have h_fe := hF.conjMirror_div_mem.norm_le_of_mem_openUpperHalfPlane hM₂ hb₂ hzs
      have h_ba := hB_A (starRingEnd ℂ z) hzs
      have hAs : deBrangesA E (starRingEnd ℂ z) = starRingEnd ℂ (deBrangesA E z) := by
        simpa only [conjMirror_apply, starRingEnd_self_apply] using
          (congrFun (conjMirror_deBrangesA E) (starRingEnd ℂ z)).symm
      have hFs : Complex.conjMirror F (starRingEnd ℂ z) = starRingEnd ℂ (F z) := by
        simp [conjMirror_apply]
      have hG_eq : ‖G z‖ = ‖Complex.conjMirror F (starRingEnd ℂ z) / E (starRingEnd ℂ z)‖ *
          ‖1 - I * (deBrangesB E (starRingEnd ℂ z) / deBrangesA E (starRingEnd ℂ z))‖ := by
        have hAzs : deBrangesA E (starRingEnd ℂ z) ≠ 0 := by rw [hAs]; exact star_ne_zero.mpr hAz
        have hEzs : E (starRingEnd ℂ z) ≠ 0 := hE.ne_zero_of_mem_openUpperHalfPlane hzs
        have h1 : E (starRingEnd ℂ z) / deBrangesA E (starRingEnd ℂ z) =
            1 - I * (deBrangesB E (starRingEnd ℂ z) / deBrangesA E (starRingEnd ℂ z)) := by
          field_simp [hAzs]; rw [deBrangesA_sub_I_mul_deBrangesB]
        rw [← h1, ← norm_mul, div_mul_div_cancel₀ hEzs, hFs, hAs, ← map_div₀,
          RingHomIsometric.norm_map, hGz]
      rw [hG_eq]
      have h2 : ‖1 - I * (deBrangesB E (starRingEnd ℂ z) / deBrangesA E (starRingEnd ℂ z))‖ ≤
          1 + C_r * (1 + ‖z‖ ^ 2) / |z.im| := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_mul, Complex.norm_I, one_mul]
        have him_s : (starRingEnd ℂ z).im = |z.im| := by simp [abs_of_neg hz_neg]
        rw [him_s, RingHomIsometric.norm_map] at h_ba; linarith
      have him_s' : (starRingEnd ℂ z).im = |z.im| := by simp [abs_of_neg hz_neg]
      rw [him_s'] at h_fe
      have h_fe' : ‖Complex.conjMirror F (starRingEnd ℂ z) / E (starRingEnd ℂ z)‖ ≤
          (max M₁ M₂ / Real.sqrt (4 * Real.pi)) / Real.sqrt |z.im| := by
        refine h_fe.trans ?_
        rw [Real.sqrt_mul (by positivity), ← div_div]
        exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _)
          (by positivity)) (Real.sqrt_nonneg _)
      calc ‖Complex.conjMirror F (starRingEnd ℂ z) / E (starRingEnd ℂ z)‖ *
            ‖1 - I * (deBrangesB E (starRingEnd ℂ z) / deBrangesA E (starRingEnd ℂ z))‖
          ≤ ((max M₁ M₂ / Real.sqrt (4 * Real.pi)) / Real.sqrt |z.im|) *
              (1 + C_r * (1 + ‖z‖ ^ 2) / |z.im|) :=
            mul_le_mul h_fe' h2 (norm_nonneg _) (by positivity)
        _ ≤ K₀ * (1 + ‖z‖ ^ 2) * (1 / Real.sqrt |z.im| + 1 / (|z.im| * Real.sqrt |z.im|)) := by
            have h1z : 1 ≤ 1 + ‖z‖ ^ 2 := by linarith [sq_nonneg ‖z‖]
            have hA_nn : 0 ≤ max M₁ M₂ / Real.sqrt (4 * Real.pi) := by positivity
            have hK1 : max M₁ M₂ / Real.sqrt (4 * Real.pi) ≤ K₀ := by
              dsimp [K₀]; nlinarith
            have hK2 : (max M₁ M₂ / Real.sqrt (4 * Real.pi)) * C_r ≤ K₀ := by
              dsimp [K₀]; nlinarith
            calc ((max M₁ M₂ / Real.sqrt (4 * Real.pi)) / Real.sqrt |z.im|) *
                  (1 + C_r * (1 + ‖z‖ ^ 2) / |z.im|)
                = (max M₁ M₂ / Real.sqrt (4 * Real.pi)) * (1 / Real.sqrt |z.im|) +
                    ((max M₁ M₂ / Real.sqrt (4 * Real.pi)) * C_r) * (1 + ‖z‖ ^ 2) *
                      (1 / (|z.im| * Real.sqrt |z.im|)) := by ring
              _ ≤ (K₀ * (1 + ‖z‖ ^ 2)) * (1 / Real.sqrt |z.im|) +
                    (K₀ * (1 + ‖z‖ ^ 2)) * (1 / (|z.im| * Real.sqrt |z.im|)) := by
                  gcongr
                  exact hK1.trans (le_mul_of_one_le_right hK0_nn h1z)
              _ = K₀ * (1 + ‖z‖ ^ 2) *
                    (1 / Real.sqrt |z.im| + 1 / (|z.im| * Real.sqrt |z.im|)) := by ring
    · have hzu : z ∈ openUpperHalfPlane := mem_openUpperHalfPlane_iff.mpr hz_pos
      have h_fe := hF.div_mem.norm_le_of_mem_openUpperHalfPlane hM₁ hb₁ hzu
      have h_ba := hB_A z hzu
      have hEz : E z ≠ 0 := hE.ne_zero_of_mem_openUpperHalfPlane hzu
      have hG_eq : ‖G z‖ = ‖F z / E z‖ * ‖1 - I * (deBrangesB E z / deBrangesA E z)‖ := by
        rw [← hE_div, ← norm_mul, div_mul_div_cancel₀ hEz, hGz]
      rw [hG_eq]
      have h2 : ‖1 - I * (deBrangesB E z / deBrangesA E z)‖ ≤
          1 + C_r * (1 + ‖z‖ ^ 2) / |z.im| := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_mul, Complex.norm_I, one_mul, abs_of_pos hz_pos]
        linarith
      rw [← abs_of_pos hz_pos] at h_fe
      have h_fe' : ‖F z / E z‖ ≤ (max M₁ M₂ / Real.sqrt (4 * Real.pi)) / Real.sqrt |z.im| := by
        refine h_fe.trans ?_
        rw [Real.sqrt_mul (by positivity), ← div_div]
        exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _)
          (by positivity)) (Real.sqrt_nonneg _)
      calc ‖F z / E z‖ * ‖1 - I * (deBrangesB E z / deBrangesA E z)‖
          ≤ ((max M₁ M₂ / Real.sqrt (4 * Real.pi)) / Real.sqrt |z.im|) *
              (1 + C_r * (1 + ‖z‖ ^ 2) / |z.im|) :=
            mul_le_mul h_fe' h2 (norm_nonneg _) (by positivity)
        _ ≤ K₀ * (1 + ‖z‖ ^ 2) * (1 / Real.sqrt |z.im| + 1 / (|z.im| * Real.sqrt |z.im|)) := by
            have h1z : 1 ≤ 1 + ‖z‖ ^ 2 := by linarith [sq_nonneg ‖z‖]
            have hA_nn : 0 ≤ max M₁ M₂ / Real.sqrt (4 * Real.pi) := by positivity
            have hK1 : max M₁ M₂ / Real.sqrt (4 * Real.pi) ≤ K₀ := by
              dsimp [K₀]; nlinarith
            have hK2 : (max M₁ M₂ / Real.sqrt (4 * Real.pi)) * C_r ≤ K₀ := by
              dsimp [K₀]; nlinarith
            calc ((max M₁ M₂ / Real.sqrt (4 * Real.pi)) / Real.sqrt |z.im|) *
                  (1 + C_r * (1 + ‖z‖ ^ 2) / |z.im|)
                = (max M₁ M₂ / Real.sqrt (4 * Real.pi)) * (1 / Real.sqrt |z.im|) +
                    ((max M₁ M₂ / Real.sqrt (4 * Real.pi)) * C_r) * (1 + ‖z‖ ^ 2) *
                      (1 / (|z.im| * Real.sqrt |z.im|)) := by ring
              _ ≤ (K₀ * (1 + ‖z‖ ^ 2)) * (1 / Real.sqrt |z.im|) +
                    (K₀ * (1 + ‖z‖ ^ 2)) * (1 / (|z.im| * Real.sqrt |z.im|)) := by
                  gcongr
                  exact hK1.trans (le_mul_of_one_le_right hK0_nn h1z)
              _ = K₀ * (1 + ‖z‖ ^ 2) *
                    (1 / Real.sqrt |z.im| + 1 / (|z.im| * Real.sqrt |z.im|)) := by ring
  have hG_poly : ∀ z : ℂ, ‖G z‖ ≤ (450 * K₀) * (1 + ‖z‖) ^ 2 := fun z ↦ by
    have h_far : ∀ w : ℂ, 1 ≤ |w.im| → ‖G w‖ ≤ 2 * K₀ * (1 + ‖w‖) ^ 2 := fun w hw ↦ by
      have hw0 : w.im ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hw; linarith
      have hsq : 1 ≤ Real.sqrt |w.im| := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hw
      have h1 : 1 / Real.sqrt |w.im| ≤ 1 := div_le_one_of_le₀ hsq (by positivity)
      have h2 : 1 / (|w.im| * Real.sqrt |w.im|) ≤ 1 :=
        div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le hw hsq) (by positivity)
      have hnw : 1 + ‖w‖ ^ 2 ≤ (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]
      calc ‖G w‖ ≤ K₀ * (1 + ‖w‖ ^ 2) * (1 / Real.sqrt |w.im| + 1 / (|w.im| * Real.sqrt |w.im|)) :=
            hG_off w hw0
        _ ≤ K₀ * (1 + ‖w‖) ^ 2 * (1 + 1) := by gcongr
        _ = 2 * K₀ * (1 + ‖w‖) ^ 2 := by ring
    by_cases him : 1 ≤ |z.im|
    · exact (h_far z him).trans (by
        nlinarith [sq_nonneg (1 + ‖z‖), show 0 ≤ K₀ by dsimp [K₀]; positivity])
    · push Not at him
      let x : ℝ := z.re
      let U : Set ℂ := Ioo (x - 1) (x + 1) ×ℂ Ioo (-1) 1
      let P : ℂ → ℂ := fun u ↦ (u - ((x - 1 : ℝ) : ℂ)) ^ 2 * (u - ((x + 1 : ℝ) : ℂ)) ^ 2
      let H_sq : ℂ → ℂ := fun u ↦ P u * G u
      have hU_bd : Bornology.IsBounded U := (isBounded_Ioo _ _).reProdIm (isBounded_Ioo _ _)
      have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
      have hH_diff : DiffContOnCl ℂ H_sq U :=
        ((((differentiable_id.sub_const _).pow 2).mul
          ((differentiable_id.sub_const _).pow 2)).mul hG_diff).diffContOnCl
      have hU_cl : closure U = Icc (x - 1) (x + 1) ×ℂ Icc (-1) 1 := by
        simp only [U, closure_reProdIm, closure_Ioo (by linarith : x - 1 ≠ x + 1),
          closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
      have hbd_front : ∀ u ∈ frontier U, ‖H_sq u‖ ≤ 50 * K₀ * (1 + (|x| + 2)) ^ 2 := fun u hu ↦ by
        rw [hU_open.frontier_eq, hU_cl] at hu
        have hu_cl := hu.1
        have hu_not : ¬ (u.re ∈ Ioo (x - 1) (x + 1) ∧ u.im ∈ Ioo (-1) 1) := hu.2
        have h_norm_u : ‖u‖ ≤ |x| + 2 := by
          have hre_u : |u.re| ≤ |x| + 1 := by
            rw [abs_le]; constructor <;>
              linarith [hu_cl.1.1, hu_cl.1.2, le_abs_self x, neg_abs_le x]
          have him_u : |u.im| ≤ 1 := abs_le.mpr hu_cl.2
          exact (Complex.norm_le_abs_re_add_abs_im u).trans (by linarith)
        by_cases hy0 : u.im = 0
        · have hre_edge : u.re = x - 1 ∨ u.re = x + 1 := by
            by_contra hne; push Not at hne
            exact hu_not ⟨⟨lt_of_le_of_ne hu_cl.1.1 (Ne.symm hne.1),
              lt_of_le_of_ne hu_cl.1.2 hne.2⟩, by rw [hy0]; norm_num⟩
          have hu_eq : u = ((x - 1 : ℝ) : ℂ) ∨ u = ((x + 1 : ℝ) : ℂ) := by
            rcases hre_edge with h | h <;> [left; right] <;> exact Complex.ext h hy0
          rcases hu_eq with rfl | rfl
          · simp only [H_sq, P, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, zero_mul, norm_zero]
            dsimp [K₀]; positivity
          · simp only [H_sq, P, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, mul_zero, zero_mul, norm_zero]
            dsimp [K₀]; positivity
        · have h_im_sq : 1 / Real.sqrt |u.im| + 1 / (|u.im| * Real.sqrt |u.im|) ≤
              2 / u.im ^ 2 := by
            have him_le1 : |u.im| ≤ 1 := abs_le.mpr hu_cl.2
            have him_pos : 0 < |u.im| := abs_pos.mpr hy0
            have him2_le : |u.im| ^ 2 ≤ |u.im| := by nlinarith [abs_nonneg u.im]
            have h2 : |u.im| ^ 2 ≤ Real.sqrt |u.im| := by
              rw [Real.le_sqrt (sq_nonneg _) (by positivity)]
              calc (|u.im| ^ 2) ^ 2 = |u.im| ^ 2 * |u.im| ^ 2 := by ring
                _ ≤ |u.im| * 1 := mul_le_mul him2_le (by nlinarith [abs_nonneg u.im])
                    (sq_nonneg _) (by positivity)
                _ = |u.im| := mul_one _
            have h3 : |u.im| ^ 2 ≤ |u.im| * Real.sqrt |u.im| := by
              have hsq : |u.im| ≤ Real.sqrt |u.im| := by
                rw [Real.le_sqrt (abs_nonneg _) (by positivity)]; exact him2_le
              calc |u.im| ^ 2 = |u.im| * |u.im| := sq _
                _ ≤ |u.im| * Real.sqrt |u.im| := mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
            have ha : 1 / Real.sqrt |u.im| ≤ 1 / u.im ^ 2 := by
              rw [← sq_abs u.im]; exact one_div_le_one_div_of_le (sq_pos_of_pos him_pos) h2
            have hb' : 1 / (|u.im| * Real.sqrt |u.im|) ≤ 1 / u.im ^ 2 := by
              rw [← sq_abs u.im]; exact one_div_le_one_div_of_le (sq_pos_of_pos him_pos) h3
            exact (add_le_add ha hb').trans_eq (by ring)
          have h_edge : (u.re = x - 1 ∨ u.re = x + 1) ∨ (u.im = -1 ∨ u.im = 1) := by
            by_contra hne; push Not at hne
            exact hu_not ⟨⟨lt_of_le_of_ne hu_cl.1.1 (Ne.symm hne.1.1),
                lt_of_le_of_ne hu_cl.1.2 hne.1.2⟩,
              ⟨lt_of_le_of_ne hu_cl.2.1 (Ne.symm hne.2.1),
                lt_of_le_of_ne hu_cl.2.2 hne.2.2⟩⟩
          rcases h_edge with hre | him_e
          · have hP_bd : ‖P u‖ ≤ 5 * u.im ^ 2 := by
              have hsq1 : ‖u - ((x - 1 : ℝ) : ℂ)‖ ^ 2 = (u.re - (x - 1)) ^ 2 + u.im ^ 2 := by
                rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
              have hsq2 : ‖u - ((x + 1 : ℝ) : ℂ)‖ ^ 2 = (u.re - (x + 1)) ^ 2 + u.im ^ 2 := by
                rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
              have him2 : u.im ^ 2 ≤ 1 := by
                rw [← sq_abs]; nlinarith [abs_le.mpr hu_cl.2, abs_nonneg u.im]
              dsimp [P]; rw [norm_mul, norm_pow, norm_pow, hsq1, hsq2]
              rcases hre with hre | hre <;> rw [hre] <;> nlinarith [sq_nonneg u.im]
            have hG_bd := (hG_off u hy0).trans (mul_le_mul_of_nonneg_left h_im_sq (by positivity))
            have h_1u : 1 + ‖u‖ ^ 2 ≤ (1 + (|x| + 2)) ^ 2 := by
              nlinarith [norm_nonneg u, abs_nonneg x]
            calc ‖H_sq u‖ = ‖P u‖ * ‖G u‖ := norm_mul _ _
              _ ≤ (5 * u.im ^ 2) * (K₀ * (1 + ‖u‖ ^ 2) * (2 / u.im ^ 2)) :=
                  mul_le_mul hP_bd hG_bd (norm_nonneg _) (by positivity)
              _ = 10 * K₀ * (1 + ‖u‖ ^ 2) := by
                  have hy2 : u.im ^ 2 ≠ 0 := pow_ne_zero 2 hy0; field_simp [hy2]; ring
              _ ≤ 50 * K₀ * (1 + (|x| + 2)) ^ 2 := by nlinarith
          · have h_1abs : 1 ≤ |u.im| := by rcases him_e with h | h <;> rw [h] <;> norm_num
            have hP_bd : ‖P u‖ ≤ 25 := by
              have hsq1 : ‖u - ((x - 1 : ℝ) : ℂ)‖ ^ 2 ≤ 5 := by
                rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
                rcases him_e with h | h <;> simp [h] <;> nlinarith [hu_cl.1.1, hu_cl.1.2]
              have hsq2 : ‖u - ((x + 1 : ℝ) : ℂ)‖ ^ 2 ≤ 5 := by
                rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
                rcases him_e with h | h <;> simp [h] <;> nlinarith [hu_cl.1.1, hu_cl.1.2]
              dsimp [P]; rw [norm_mul, norm_pow, norm_pow]; nlinarith
            have hG_bd := (h_far u h_1abs).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity)
                (show 1 + ‖u‖ ≤ 1 + (|x| + 2) by linarith) 2) (by positivity))
            calc ‖H_sq u‖ = ‖P u‖ * ‖G u‖ := norm_mul _ _
              _ ≤ 25 * (2 * K₀ * (1 + (|x| + 2)) ^ 2) :=
                  mul_le_mul hP_bd hG_bd (norm_nonneg _) (by positivity)
              _ = 50 * K₀ * (1 + (|x| + 2)) ^ 2 := by ring
      have hz_cl : z ∈ closure U := by
        rw [hU_cl]
        exact ⟨⟨by linarith, by linarith⟩, abs_le.mp him.le⟩
      have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hU_bd hH_diff hbd_front hz_cl
      have hPz : 1 ≤ ‖P z‖ := by
        have hsq1 : 1 ≤ ‖z - ((x - 1 : ℝ) : ℂ)‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [x]
          nlinarith [sq_nonneg z.im]
        have hsq2 : 1 ≤ ‖z - ((x + 1 : ℝ) : ℂ)‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [x]
          nlinarith [sq_nonneg z.im]
        dsimp [P]; rw [norm_mul, norm_pow, norm_pow]; nlinarith
      have hGz_le : ‖G z‖ ≤ ‖H_sq z‖ := by
        simpa [H_sq, norm_mul] using le_mul_of_one_le_left (norm_nonneg (G z)) hPz
      have hx_le_z : |x| ≤ ‖z‖ := Complex.abs_re_le_norm z
      have h13 : (1 + (|x| + 2)) ≤ 3 * (1 + ‖z‖) := by linarith [norm_nonneg z]
      calc ‖G z‖ ≤ 50 * K₀ * (1 + (|x| + 2)) ^ 2 := hGz_le.trans hmax
        _ ≤ 50 * K₀ * (3 * (1 + ‖z‖)) ^ 2 := by gcongr
        _ = (450 * K₀) * (1 + ‖z‖) ^ 2 := by ring
  obtain ⟨P, _, hGP⟩ := Complex.exists_polynomial_of_differentiable_poly_growth hG_diff
    (by dsimp [K₀]; positivity) hG_poly
  have hFP : ∀ z : ℂ, F z = P.eval z * deBrangesA E z := fun z ↦ by rw [← hGP z, hGF z]
  have hP_zero : P = 0 := by
    suffices h : ∀ (d : ℕ) (Q : Polynomial ℂ) (H : ℂ → ℂ),
        Q.natDegree = d → IsInDeBrangesSpace E 2 H → (∀ z : ℂ, H z = Q.eval z * deBrangesA E z) →
        Q = 0 from h P.natDegree P F rfl hF hFP
    intro d
    induction d with
    | zero =>
      intro Q H hdeg hH hHQ
      by_contra hQ0
      have hQ_const : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
      have hc0 : Q.coeff 0 ≠ 0 := fun h0 ↦ hQ0 (by rw [hQ_const, h0, map_zero])
      have hQ_eval : ∀ z : ℂ, Q.eval z = Q.coeff 0 := fun z ↦ by
        conv_lhs => rw [hQ_const]
        simp
      have hA_eq : deBrangesA E = fun z ↦ (Q.coeff 0)⁻¹ * H z := by
        ext z; rw [hHQ z, hQ_eval z, inv_mul_cancel_left₀ hc0]
      exact hA_not (hA_eq ▸ hH.smul _)
    | succ d ih =>
      intro Q H hdeg hH hHQ
      have hQ_ne : Q ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
      have hdeg_pos : 0 < Q.natDegree := by omega
      have h_deg : 0 < Q.degree := by
        rw [Polynomial.degree_eq_natDegree hQ_ne]; exact_mod_cast hdeg_pos
      obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root Q h_deg.ne'
      obtain ⟨Q₁, hQQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hz₀
      have hQ₁_ne : Q₁ ≠ 0 := fun h0 ↦ hQ_ne (by rw [hQQ₁, h0, mul_zero])
      have hdeg_sum := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z₀) hQ₁_ne
      rw [← hQQ₁, hdeg, Polynomial.natDegree_X_sub_C] at hdeg_sum
      have hdeg1 : Q₁.natDegree = d := by omega
      have hHz₀ : H z₀ = 0 := by
        rw [hHQ z₀, hQQ₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, sub_self, zero_mul, zero_mul]
      have hH_sl := hH.dslope_mem hE hE0 hHz₀
      have h_sl_eq : ∀ z : ℂ, dslope H z₀ z = Q₁.eval z * deBrangesA E z := by
        have hc1 : Continuous (dslope H z₀) := hH_sl.differentiable.continuous
        have hc2 : Continuous (fun z : ℂ ↦ Q₁.eval z * deBrangesA E z) :=
          Q₁.continuous.mul hA_diff.continuous
        refine funext_iff.mp (hc1.ext_on (dense_compl_singleton z₀) hc2 fun z hz ↦ ?_)
        have hne : z ≠ z₀ := hz
        rw [dslope_of_ne _ hne, slope_def_field, hHz₀, sub_zero, hHQ z, hQQ₁,
          Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        field_simp [sub_ne_zero.mpr hne]
      exact False.elim (hQ₁_ne (ih Q₁ (dslope H z₀) hdeg1 hH_sl h_sl_eq))
  ext z; rw [hFP z, hP_zero, Polynomial.eval_zero, zero_mul, Pi.zero_apply]

end DivisionAndCompleteness

/-! ### Orthogonal-basis expansion and Parseval identity -/

section ParsevalIdentity

private lemma deBrangesKernel_self_norm_le_on_closedBall {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ closedBall (0 : ℂ) R, ‖deBrangesKernel E z z‖ ≤ M := by
  by_cases hR : R < 0
  · refine ⟨0, le_rfl, fun z hz ↦ ?_⟩
    exfalso; have := (norm_nonneg z).trans (mem_closedBall_zero_iff.mp hz); linarith
  · push Not at hR
    let cBall : Set ℂ := closedBall (0 : ℂ) R
    have hcBall : IsCompact cBall := isCompact_closedBall 0 R
    obtain ⟨B₀, hB₀⟩ := hcBall.bddAbove_image
      (hE.continuous.norm.add (differentiable_conjMirror hE).continuous.norm).continuousOn
    obtain ⟨M₁, hM₁⟩ := hcBall.bddAbove_image
      (hE.deriv.continuous.norm.add
        (differentiable_conjMirror hE).deriv.continuous.norm).continuousOn
    have hB₀_nn : 0 ≤ B₀ := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans
      (hB₀ ⟨0, mem_closedBall_self hR, rfl⟩)
    have hM₁_nn : 0 ≤ M₁ := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans
      (hM₁ ⟨0, mem_closedBall_self hR, rfl⟩)
    refine ⟨B₀ * M₁ / (2 * Real.pi), by positivity, fun z hz ↦ ?_⟩
    have hzs : starRingEnd ℂ z ∈ cBall := by simpa [cBall, mem_closedBall_zero_iff] using hz
    have hB_z : ‖E (starRingEnd ℂ z)‖ + ‖Complex.conjMirror E (starRingEnd ℂ z)‖ ≤ B₀ :=
      hB₀ ⟨starRingEnd ℂ z, hzs, rfl⟩
    let g : ℂ → ℂ := fun u ↦ (E (starRingEnd ℂ z) * Complex.conjMirror E u -
      E u * Complex.conjMirror E (starRingEnd ℂ z)) / (2 * (Real.pi : ℂ) * I)
    have hg_diff : Differentiable ℂ g :=
      (((differentiable_conjMirror hE).const_mul _).sub (hE.mul_const _)).div_const _
    have hg_deriv : ∀ u ∈ cBall, ‖deriv g u‖ ≤ B₀ * M₁ / (2 * Real.pi) := fun u hu ↦ by
      have hM_u : ‖deriv E u‖ + ‖deriv (Complex.conjMirror E) u‖ ≤ M₁ := hM₁ ⟨u, hu, rfl⟩
      have hd_eq : deriv g u = (E (starRingEnd ℂ z) * deriv (Complex.conjMirror E) u -
          deriv E u * Complex.conjMirror E (starRingEnd ℂ z)) / (2 * (Real.pi : ℂ) * I) := by
        have h1 : HasDerivAt (fun t ↦ E (starRingEnd ℂ z) * Complex.conjMirror E t -
            E t * Complex.conjMirror E (starRingEnd ℂ z))
            (E (starRingEnd ℂ z) * deriv (Complex.conjMirror E) u -
              deriv E u * Complex.conjMirror E (starRingEnd ℂ z)) u :=
          ((differentiable_conjMirror hE).differentiableAt.hasDerivAt.const_mul _).sub
            (hE.differentiableAt.hasDerivAt.mul_const _)
        exact (h1.div_const _).deriv
      rw [hd_eq, norm_div]
      have hden_n : ‖2 * (Real.pi : ℂ) * I‖ = 2 * Real.pi := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      rw [hden_n]
      have hnum_le : ‖E (starRingEnd ℂ z) * deriv (Complex.conjMirror E) u -
          deriv E u * Complex.conjMirror E (starRingEnd ℂ z)‖ ≤ B₀ * M₁ :=
        (norm_sub_le _ _).trans (by
          rw [norm_mul, norm_mul]
          nlinarith [norm_nonneg (E (starRingEnd ℂ z)),
            norm_nonneg (deriv (Complex.conjMirror E) u),
            norm_nonneg (deriv E u), norm_nonneg (Complex.conjMirror E (starRingEnd ℂ z))])
      exact div_le_div_of_nonneg_right hnum_le (by positivity)
    rw [deBrangesKernel_def]
    by_cases hzeq : z = starRingEnd ℂ z
    · have hbd0 := hg_deriv z hz
      dsimp only [g] at hbd0
      rw [← hzeq] at hbd0 ⊢; rw [dslope_same]; exact hbd0
    · have hslope_eq : dslope g (starRingEnd ℂ z) z = g z / (z - starRingEnd ℂ z) := by
        rw [dslope_of_ne _ hzeq, slope_def_field]; simp [g]
      change ‖dslope g (starRingEnd ℂ z) z‖ ≤ B₀ * M₁ / (2 * Real.pi)
      rw [hslope_eq, norm_div]
      have hconv := (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_deriv_le
        (fun u _ ↦ hg_diff.differentiableAt) hg_deriv hzs hz
      have hgz0 : g (starRingEnd ℂ z) = 0 := by simp [g]
      rw [hgz0, sub_zero] at hconv
      exact div_le_of_le_mul₀ (norm_nonneg _) (by positivity) (by simpa [mul_comm] using hconv)

/-- **De Branges orthogonal-basis Parseval identity**: if `E` is Hermite--Biehler without real zeros
and `deBrangesA E ∉ \mathcal{H}^2(E)`, then for every `w : ℂ`,
`(deBrangesKernel E w w).re = ∑' t : {t : ℝ // deBrangesA E (t : ℂ) = 0},
‖deBrangesKernel E w (t : ℂ)‖ ^ 2 / (deBrangesKernel E (t : ℂ) (t : ℂ)).re`. -/
theorem deBrangesKernel_self_eq_tsum {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E x ≠ 0) (hA_not : ¬ IsInDeBrangesSpace E 2 (deBrangesA E)) (w : ℂ) :
    (deBrangesKernel E w w).re =
      ∑' t : {t : ℝ // deBrangesA E (t : ℂ) = 0},
        ‖deBrangesKernel E w (t.1 : ℂ)‖ ^ 2 /
          (deBrangesKernel E (t.1 : ℂ) (t.1 : ℂ)).re := by
  let Z := {t : ℝ // deBrangesA E (t : ℂ) = 0}
  let c : Z → ℝ := fun t ↦ Real.sqrt (deBrangesKernel E (t.1 : ℂ) (t.1 : ℂ)).re
  have hc_pos : ∀ t : Z, 0 < c t := fun t ↦
    Real.sqrt_pos.mpr (deBrangesKernel_self_pos hE hE0 (t.1 : ℂ))
  have hc_sq : ∀ t : Z, c t ^ 2 = (deBrangesKernel E (t.1 : ℂ) (t.1 : ℂ)).re := fun t ↦
    Real.sq_sqrt (deBrangesKernel_self_pos hE hE0 (t.1 : ℂ)).le
  let toL2 : ∀ {G : ℂ → ℂ}, IsInDeBrangesSpace E 2 G → Lp ℂ 2 volume := fun {G} hG ↦
    (hG.memLp_boundary hE hE0).toLp (fun x : ℝ ↦ G (x : ℂ) / E (x : ℂ))
  have h_toL2_add : ∀ {F G : ℂ → ℂ} (hF : IsInDeBrangesSpace E 2 F)
      (hG : IsInDeBrangesSpace E 2 G), toL2 (hF.add (by norm_num) hG) = toL2 hF + toL2 hG := by
    intro F G hF hG; apply Lp.ext
    filter_upwards [((hF.add (by norm_num) hG).memLp_boundary hE hE0).coeFn_toLp,
      (hF.memLp_boundary hE hE0).coeFn_toLp, (hG.memLp_boundary hE hE0).coeFn_toLp,
      Lp.coeFn_add (toL2 hF) (toL2 hG)] with x hfg hf hg hadd
    rw [hfg, hadd]; dsimp only [Pi.add_apply]; erw [hf, hg]; simp [add_div]
  have h_toL2_smul : ∀ (a : ℂ) {F : ℂ → ℂ} (hF : IsInDeBrangesSpace E 2 F),
      toL2 (hF.smul a) = a • toL2 hF := by
    intro a F hF; apply Lp.ext
    filter_upwards [((hF.smul a).memLp_boundary hE hE0).coeFn_toLp,
      (hF.memLp_boundary hE hE0).coeFn_toLp, Lp.coeFn_smul a (toL2 hF)] with x haf hf hsm
    rw [haf, hsm]; dsimp only [Pi.smul_apply]; erw [hf]; simp [mul_div_assoc]
  have h_toL2_sub : ∀ {F G : ℂ → ℂ} (hF : IsInDeBrangesSpace E 2 F)
      (hG : IsInDeBrangesSpace E 2 G), toL2 (hF.sub (by norm_num) hG) = toL2 hF - toL2 hG := by
    intro F G hF hG; apply Lp.ext
    filter_upwards [((hF.sub (by norm_num) hG).memLp_boundary hE hE0).coeFn_toLp,
      (hF.memLp_boundary hE hE0).coeFn_toLp, (hG.memLp_boundary hE hE0).coeFn_toLp,
      Lp.coeFn_sub (toL2 hF) (toL2 hG)] with x hfg hf hg hsub
    rw [hfg, hsub]; dsimp only [Pi.sub_apply]; erw [hf, hg]; simp [sub_div]
  have h_toL2_congr : ∀ {F G : ℂ → ℂ} (hF : IsInDeBrangesSpace E 2 F)
      (hG : IsInDeBrangesSpace E 2 G),
      (∀ x : ℝ, F (x : ℂ) = G (x : ℂ)) → toL2 hF = toL2 hG := by
    intro F G hF hG hfg; apply Lp.ext
    filter_upwards [(hF.memLp_boundary hE hE0).coeFn_toLp,
      (hG.memLp_boundary hE hE0).coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, hfg x]
  have hinner_eq : ∀ {F G : ℂ → ℂ} (hF : IsInDeBrangesSpace E 2 F) (hG : IsInDeBrangesSpace E 2 G),
      ⟪toL2 hG, toL2 hF⟫_ℂ =
        ∫ x : ℝ, F (x : ℂ) * starRingEnd ℂ (G (x : ℂ)) / ((‖E (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    intro F G hF hG
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hG.memLp_boundary hE hE0).coeFn_toLp,
      (hF.memLp_boundary hE hE0).coeFn_toLp] with x hx hy
    rw [hx, hy, RCLike.inner_apply]
    have hE_mul : ((‖E (x : ℂ)‖ ^ 2 : ℝ) : ℂ) = E (x : ℂ) * starRingEnd ℂ (E (x : ℂ)) := by
      rw [Complex.mul_conj', Complex.ofReal_pow]
    rw [hE_mul, map_div₀]; field_simp [hE0 x, star_ne_zero.mpr (hE0 x)]
  let v : Z → Lp ℂ 2 volume := fun t ↦
    ((c t)⁻¹ : ℂ) • toL2 (deBrangesKernel_mem_deBrangesSpace hE hE0 (by norm_num) (t.1 : ℂ))
  have hv_inner : ∀ (t : Z) {F : ℂ → ℂ} (hF : IsInDeBrangesSpace E 2 F),
      ⟪v t, toL2 hF⟫_ℂ = ((c t)⁻¹ : ℂ) * F (t.1 : ℂ) := by
    intro t F hF
    dsimp only [v]
    rw [inner_smul_left, map_inv₀, Complex.conj_ofReal,
      hinner_eq hF (deBrangesKernel_mem_deBrangesSpace hE hE0 (by norm_num) (t.1 : ℂ)),
      deBranges_reproducing_integral hE hE0 hF (t.1 : ℂ)]
  have hv_ortho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro s t
    have h1 : ⟪v s, v t⟫_ℂ = ((c s)⁻¹ : ℂ) * ((c t)⁻¹ : ℂ) *
        deBrangesKernel E (t.1 : ℂ) (s.1 : ℂ) := by
      dsimp only [v]
      rw [inner_smul_right, hv_inner s
        (deBrangesKernel_mem_deBrangesSpace hE hE0 (by norm_num) (t.1 : ℂ))]
      ring
    rw [h1]
    by_cases hst : s = t
    · subst hst
      have him : (deBrangesKernel E (s.1 : ℂ) (s.1 : ℂ)).im = 0 :=
        deBrangesKernel_self_im hE.differentiable (s.1 : ℂ)
      have hK_eq : deBrangesKernel E (s.1 : ℂ) (s.1 : ℂ) =
          ((deBrangesKernel E (s.1 : ℂ) (s.1 : ℂ)).re : ℂ) := Complex.ext rfl him
      rw [hK_eq, ← hc_sq s]; push_cast
      simp only [↓reduceIte]
      field_simp [Complex.ofReal_ne_zero.mpr (hc_pos s).ne']
    · have hne : s.1 ≠ t.1 := fun h0 ↦ hst (Subtype.ext h0)
      rw [deBrangesKernel_eq_zero_of_deBrangesA_eq_zero E hne.symm t.2 s.2, mul_zero]
      simp only [hst, ↓reduceIte]
  let U : Submodule ℂ (Lp ℂ 2 volume) := (Submodule.span ℂ (Set.range v)).topologicalClosure
  have : CompleteSpace U := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let vU : Z → U := fun t ↦
    ⟨v t, Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self t))⟩
  have hvU_ortho : Orthonormal ℂ vU := hv_ortho
  have hvU_span : ⊤ ≤ (Submodule.span ℂ (Set.range vU)).topologicalClosure := by
    intro y _
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    have hy_mem : y.1 ∈ (U : Set (Lp ℂ 2 volume)) := y.2
    have hy : y.1 ∈ closure (Submodule.span ℂ (Set.range v) : Set (Lp ℂ 2 volume)) := by
      dsimp only [U] at hy_mem; rwa [← Submodule.topologicalClosure_coe]
    rw [Metric.mem_closure_iff] at hy ⊢
    intro ε hε
    obtain ⟨z, hz_span, hdist⟩ := hy ε hε
    have hz_in_U : z ∈ U := Submodule.le_topologicalClosure _ hz_span
    have h_sub : (Submodule.span ℂ (Set.range vU)).map U.subtype =
        Submodule.span ℂ (Set.range v) := by
      rw [Submodule.map_span]
      congr 1; ext x; simp [vU]
    have hz_mem : (⟨z, hz_in_U⟩ : U) ∈ Submodule.span ℂ (Set.range vU) := by
      have : U.subtype ⟨z, hz_in_U⟩ ∈ (Submodule.span ℂ (Set.range vU)).map U.subtype := by
        rw [h_sub]; exact hz_span
      rcases this with ⟨w₀, hw₀, hw₀_eq⟩
      exact (U.subtype_injective hw₀_eq) ▸ hw₀
    exact ⟨⟨z, hz_in_U⟩, hz_mem, hdist⟩
  let b : HilbertBasis Z ℂ U := HilbertBasis.mk hvU_ortho hvU_span
  have hw_mem : IsInDeBrangesSpace E 2 (deBrangesKernel E w) :=
    deBrangesKernel_mem_deBrangesSpace hE hE0 (by norm_num) w
  let u_w : Lp ℂ 2 volume := toL2 hw_mem
  have hsum_U : HasSum (fun t : Z ↦ ⟪v t, u_w⟫_ℂ • v t) (U.orthogonalProjectionOnto u_w).1 := by
    have h0 := b.hasSum_orthogonalProjectionOnto u_w
    have h1 := h0.map U.subtypeL U.subtypeL.continuous
    have hcoe : ⇑b = vU := HilbertBasis.coe_mk hvU_ortho hvU_span
    simpa only [Function.comp_def, U.subtypeL_apply, hcoe, vU, Submodule.coe_smul] using h1
  let P : Lp ℂ 2 volume := (U.orthogonalProjectionOnto u_w).1
  have hu_eq_P : u_w = P := by
    choose s hs using fun n : ℕ ↦
      Metric.tendsto_atTop.mp hsum_U (1 / ((n : ℝ) + 1)) (by positivity)
    let g_fn : ℕ → Lp ℂ 2 volume := fun n ↦ ∑ t ∈ s n, ⟪v t, u_w⟫_ℂ • v t
    have hg_lim : Tendsto g_fn atTop (𝓝 P) :=
      Metric.tendsto_atTop.mpr fun δ hδ ↦ by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
        refine ⟨N, fun n hn ↦ lt_of_lt_of_le (hs n (s n) Finset.Subset.rfl) ?_⟩
        calc (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
          _ ≤ δ := hN.le
    let f : ℕ → ℂ → ℂ := fun n z ↦
      Finset.sum (s n) fun t ↦ (⟪v t, u_w⟫_ℂ * ((c t)⁻¹ : ℂ)) * deBrangesKernel E (t.1 : ℂ) z
    have hf_mem : ∀ n : ℕ, IsInDeBrangesSpace E 2 (f n) := fun n ↦ by
      change IsInDeBrangesSpace E 2 (fun z ↦ Finset.sum (s n) fun t ↦
        (⟪v t, u_w⟫_ℂ * ((c t)⁻¹ : ℂ)) * deBrangesKernel E (t.1 : ℂ) z)
      induction (s n) using Finset.induction with
      | empty => simpa [Pi.zero_def] using isInDeBrangesSpace_zero E 2
      | @insert a S ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((deBrangesKernel_mem_deBrangesSpace hE hE0 (by norm_num) (a.1 : ℂ)).smul _).add
          (by norm_num) ih
    have hf_toL2 : ∀ n : ℕ, toL2 (hf_mem n) = g_fn n := fun n ↦ by
      let S_fn : Finset Z → ℂ → ℂ := fun S z ↦
        ∑ t ∈ S, (⟪v t, u_w⟫_ℂ * ((c t)⁻¹ : ℂ)) * deBrangesKernel E (t.1 : ℂ) z
      have hS_mem : ∀ S : Finset Z, IsInDeBrangesSpace E 2 (S_fn S) := fun S ↦ by
        induction S using Finset.induction with
        | empty => simpa [S_fn, Pi.zero_def] using isInDeBrangesSpace_zero E 2
        | @insert a S ha ih =>
          have heq : S_fn (insert a S) =
              (fun z ↦ (⟪v a, u_w⟫_ℂ * ((c a)⁻¹ : ℂ)) *
                deBrangesKernel E (a.1 : ℂ) z) + S_fn S := by
            ext z; simp [S_fn, Finset.sum_insert ha]
          rw [heq]
          exact ((deBrangesKernel_mem_deBrangesSpace hE hE0 (by norm_num) (a.1 : ℂ)).smul _).add
            (by norm_num) ih
      have hS_eq : ∀ S : Finset Z, toL2 (hS_mem S) = ∑ t ∈ S, ⟪v t, u_w⟫_ℂ • v t := fun S ↦ by
        induction S using Finset.induction with
        | empty =>
          rw [Finset.sum_empty]
          exact Lp.ext (((hS_mem ∅).memLp_boundary hE hE0).coeFn_toLp.trans (by
            filter_upwards [Lp.coeFn_zero ℂ 2 volume] with x _; simp [S_fn]))
        | @insert a S ha ih =>
          rw [Finset.sum_insert ha, ← ih]
          have ha_mem : IsInDeBrangesSpace E 2 (deBrangesKernel E (a.1 : ℂ)) :=
            deBrangesKernel_mem_deBrangesSpace hE hE0 (by norm_num) (a.1 : ℂ)
          have heq_f : S_fn (insert a S) =
              (fun z ↦ (⟪v a, u_w⟫_ℂ * ((c a)⁻¹ : ℂ)) *
                deBrangesKernel E (a.1 : ℂ) z) + S_fn S := by
            ext z; simp [S_fn, Finset.sum_insert ha]
          have h1 : toL2 (hS_mem (insert a S)) =
              toL2 ((ha_mem.smul (⟪v a, u_w⟫_ℂ * ((c a)⁻¹ : ℂ))).add (by norm_num) (hS_mem S)) :=
            h_toL2_congr (hS_mem (insert a S))
              ((ha_mem.smul (⟪v a, u_w⟫_ℂ * ((c a)⁻¹ : ℂ))).add (by norm_num) (hS_mem S))
              fun x ↦ congrFun heq_f (x : ℂ)
          rw [h1, h_toL2_add (ha_mem.smul (⟪v a, u_w⟫_ℂ * ((c a)⁻¹ : ℂ))) (hS_mem S),
            h_toL2_smul (⟪v a, u_w⟫_ℂ * ((c a)⁻¹ : ℂ)) ha_mem]
          dsimp only [v]; rw [smul_smul]
      have h_eq_fn : toL2 (hf_mem n) = toL2 (hS_mem (s n)) :=
        h_toL2_congr (hf_mem n) (hS_mem (s n)) fun _ ↦ rfl
      exact h_eq_fn.trans (hS_eq (s n))
    have h_cauchy_pt : ∀ (R : ℝ), ∃ M_R : ℝ, 0 ≤ M_R ∧
        ∀ m n : ℕ, ∀ z ∈ closedBall (0 : ℂ) R,
          ‖f m z - f n z‖ ≤ ‖g_fn m - g_fn n‖ * M_R := fun R ↦ by
      obtain ⟨M_K, _, hK_bd⟩ := deBrangesKernel_self_norm_le_on_closedBall hE.differentiable R
      refine ⟨Real.sqrt M_K, Real.sqrt_nonneg _, fun m n z hz ↦ ?_⟩
      have hsub_mem : IsInDeBrangesSpace E 2 (f m - f n) := (hf_mem m).sub (by norm_num) (hf_mem n)
      have hz_mem : IsInDeBrangesSpace E 2 (deBrangesKernel E z) :=
        deBrangesKernel_mem_deBrangesSpace hE hE0 (by norm_num) z
      have heq_sub : toL2 hsub_mem = g_fn m - g_fn n := by
        rw [h_toL2_sub (hf_mem m) (hf_mem n), hf_toL2 m, hf_toL2 n]
      have hrep_in : (f m - f n) z = ⟪toL2 hz_mem, toL2 hsub_mem⟫_ℂ := by
        rw [hinner_eq hsub_mem hz_mem, deBranges_reproducing_integral hE hE0 hsub_mem z]
      have hK_norm : ‖toL2 hz_mem‖ = Real.sqrt (deBrangesKernel E z z).re := by
        have h1 : (‖toL2 hz_mem‖ ^ 2 : ℝ) = (deBrangesKernel E z z).re := by
          have hin : (⟪toL2 hz_mem, toL2 hz_mem⟫_ℂ).re = ‖toL2 hz_mem‖ ^ 2 :=
            inner_self_eq_norm_sq (𝕜 := ℂ) (toL2 hz_mem)
          rw [← hin, hinner_eq hz_mem hz_mem, deBrangesKernel_reproducing hE hE0 z z]
        rw [← h1, Real.sqrt_sq (norm_nonneg _)]
      have h_cs : ‖(f m - f n) z‖ ≤ ‖g_fn m - g_fn n‖ * Real.sqrt (deBrangesKernel E z z).re := by
        rw [hrep_in, ← heq_sub, ← hK_norm, mul_comm]
        exact norm_inner_le_norm (toL2 hz_mem) (toL2 hsub_mem)
      have hre_le : (deBrangesKernel E z z).re ≤ M_K :=
        (Complex.re_le_norm _).trans (hK_bd z hz)
      exact h_cs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hre_le) (norm_nonneg _))
    let F : ℂ → ℂ := fun z ↦ limUnder atTop (fun n ↦ f n z)
    have hF_unif : ∀ R : ℝ, TendstoUniformlyOn f F atTop (closedBall (0 : ℂ) R) := fun R ↦ by
      obtain ⟨M_R, hM_R, hbd_R⟩ := h_cauchy_pt R
      have hcauchy_g : CauchySeq g_fn := hg_lim.cauchySeq
      have huc : UniformCauchySeqOn f atTop (closedBall (0 : ℂ) R) := by
        rw [Metric.uniformCauchySeqOn_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy_g (ε / (M_R + 1)) (by positivity)
        refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
        rw [dist_eq_norm]
        rcases hM_R.eq_or_lt with h0 | hpos
        · calc ‖f m z - f n z‖ ≤ ‖g_fn m - g_fn n‖ * M_R := hbd_R m n z hz
            _ = 0 := by rw [← h0, mul_zero]
            _ < ε := hε
        · calc ‖f m z - f n z‖ ≤ ‖g_fn m - g_fn n‖ * M_R := hbd_R m n z hz
            _ < (ε / (M_R + 1)) * M_R :=
                mul_lt_mul_of_pos_right (by simpa [dist_eq_norm] using hN m hm n hn) hpos
            _ ≤ ε := by
                rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
                nlinarith
      refine huc.tendstoUniformlyOn_of_tendsto fun z hz ↦ ?_
      have hcz : CauchySeq (fun n ↦ f n z) := huc.cauchySeq hz
      exact (CompleteSpace.complete hcz).choose_spec
        |> fun hlim ↦ tendsto_nhds_limUnder ⟨_, hlim⟩
    have hF_loc : TendstoLocallyUniformlyOn f F atTop univ := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
      intro K _ hK
      obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      exact (hF_unif R).mono hKR
    have hF_diff : Differentiable ℂ F := by
      rw [← differentiableOn_univ]
      exact hF_loc.differentiableOn
        (Eventually.of_forall fun n ↦ (hf_mem n).differentiable.differentiableOn) isOpen_univ
    have hF_pt : ∀ z : ℂ, Tendsto (fun n ↦ f n z) atTop (𝓝 (F z)) := fun z ↦
      hF_loc.tendsto_at (mem_univ z)
    have hF_ae : (fun x : ℝ ↦ F (x : ℂ) / E (x : ℂ)) =ᵐ[volume] P := by
      obtain ⟨φ, _, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hg_lim).exists_seq_tendsto_ae
      have h_sub_ae : ∀ k : ℕ, (g_fn (φ k) : ℝ → ℂ) =ᵐ[volume]
          fun x : ℝ ↦ f (φ k) (x : ℂ) / E (x : ℂ) := fun k ↦ by
        rw [← hf_toL2 (φ k)]
        exact ((hf_mem (φ k)).memLp_boundary hE hE0).coeFn_toLp
      have hall_ae : ∀ᵐ x ∂volume, ∀ k : ℕ, (g_fn (φ k) : ℝ → ℂ) x = f (φ k) (x : ℂ) / E (x : ℂ) :=
        ae_all_iff.mpr h_sub_ae
      filter_upwards [hφ_ae, hall_ae] with x hlim heq_x
      have h_pt : Tendsto (fun k ↦ f (φ k) (x : ℂ) / E (x : ℂ)) atTop
          (𝓝 (F (x : ℂ) / E (x : ℂ))) :=
        ((hF_pt (x : ℂ)).comp (StrictMono.tendsto_atTop ‹StrictMono φ›)).div_const _
      have h_pt' : Tendsto (fun k ↦ (g_fn (φ k) : ℝ → ℂ) x) atTop
          (𝓝 (F (x : ℂ) / E (x : ℂ))) :=
        h_pt.congr (fun k ↦ (heq_x k).symm)
      exact tendsto_nhds_unique h_pt' hlim
    have hnorm_P : ‖P‖ ≤ ‖u_w‖ := by
      simpa [P] using U.norm_starProjection_apply_le u_w
    have hgn_bd : ∃ N₀ : ℕ, ∀ n ≥ N₀, ‖g_fn n‖ ≤ ‖u_w‖ + 1 := by
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hg_lim 1 zero_lt_one
      refine ⟨N₀, fun n hn ↦ ?_⟩
      have h1 : ‖g_fn n - P‖ < 1 := by simpa [dist_eq_norm] using hN₀ n hn
      linarith [norm_sub_norm_le (g_fn n) P]
    obtain ⟨N₀, hN₀⟩ := hgn_bd
    have h_l2_fn : ∀ n : ℕ, ∫ x : ℝ, ‖f n (x : ℂ) / E (x : ℂ)‖ ^ 2 = ‖g_fn n‖ ^ 2 := fun n ↦ by
      rw [← hf_toL2 n]
      have hin : (⟪toL2 (hf_mem n), toL2 (hf_mem n)⟫_ℂ).re = ‖toL2 (hf_mem n)‖ ^ 2 :=
        inner_self_eq_norm_sq (𝕜 := ℂ) (toL2 (hf_mem n))
      rw [← hin, hinner_eq (hf_mem n) (hf_mem n)]
      have h_int := (hf_mem n).integrable_sq_div hE hE0
      have hre_swap : (∫ x : ℝ, ((‖f n (x : ℂ) / E (x : ℂ)‖ ^ 2 : ℝ) : ℂ)).re =
          ∫ x : ℝ, ‖f n (x : ℂ) / E (x : ℂ)‖ ^ 2 := by
        have hcomp := (Complex.reCLM.integral_comp_comm h_int.ofReal).symm
        simp only [Complex.reCLM_apply] at hcomp
        exact hcomp
      have heq : (fun x : ℝ ↦ ((‖f n (x : ℂ) / E (x : ℂ)‖ ^ 2 : ℝ) : ℂ)) =
          fun x : ℝ ↦ f n (x : ℂ) * starRingEnd ℂ (f n (x : ℂ)) / ((‖E (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
        ext x; rw [norm_div, div_pow, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow,
          ← Complex.mul_conj', ← Complex.mul_conj']
      rw [← heq, hre_swap]
    have h_fatou_uhp : ∀ {H : ℂ → ℂ} {Hn : ℕ → ℂ → ℂ},
        Differentiable ℂ H → (∀ n, IsInDeBrangesSpace E 2 (Hn n)) →
        (∀ z : ℂ, Tendsto (fun n ↦ Hn n z) atTop (𝓝 (H z))) →
        (∀ n ≥ N₀, ∫ x : ℝ, ‖Hn n (x : ℂ) / E (x : ℂ)‖ ^ 2 ≤ (‖u_w‖ + 1) ^ 2) →
        IsInUpperHalfPlaneHardy 2 (fun z ↦ H z / E z) := by
      intro H Hn hH_d hHn hpt hbd
      rw [isInUpperHalfPlaneHardy_def]
      refine ⟨fun z hz ↦ (hH_d.analyticAt z).div (hE.differentiable.analyticAt z)
        (hE.ne_zero_of_mem_openUpperHalfPlane hz), ⟨‖u_w‖ + 1, by positivity, fun y hy ↦ ?_⟩⟩
      have hcont_H : Continuous (fun x : ℝ ↦ H ((x : ℂ) + I * (y : ℂ)) /
          E ((x : ℂ) + I * (y : ℂ))) :=
        (hE.continuousOn_div_im_nonneg hE0 hH_d).comp_continuous
          (continuous_ofReal.add continuous_const) fun _ ↦ by simp [hy.le]
      have hcont_n : ∀ n : ℕ, Continuous (fun x : ℝ ↦ Hn (N₀ + n) ((x : ℂ) + I * (y : ℂ)) /
          E ((x : ℂ) + I * (y : ℂ))) := fun n ↦
        (hE.continuousOn_div_im_nonneg hE0 (hHn (N₀ + n)).differentiable).comp_continuous
          (continuous_ofReal.add continuous_const) fun _ ↦ by simp [hy.le]
      have hlim_pt : ∀ x : ℝ, Tendsto (fun n : ℕ ↦ ‖Hn (N₀ + n) ((x : ℂ) + I * (y : ℂ)) /
          E ((x : ℂ) + I * (y : ℂ))‖ₑ ^ 2) atTop
          (𝓝 (‖H ((x : ℂ) + I * (y : ℂ)) / E ((x : ℂ) + I * (y : ℂ))‖ₑ ^ 2)) := fun x ↦ by
        have hr := (((hpt ((x : ℂ) + I * (y : ℂ))).comp (tendsto_add_atTop_nat N₀)).div_const
          (E ((x : ℂ) + I * (y : ℂ)))).norm.pow 2
        refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr).congr'
          (Eventually.of_forall fun n ↦ ?_) |>.trans_eq ?_
        · simp only [Function.comp_apply, add_comm n N₀, ← ofReal_norm,
            ← ENNReal.ofReal_pow (norm_nonneg _)]
        · simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      have hfatou := MeasureTheory.lintegral_liminf_le (u := atTop) (μ := (volume : Measure ℝ))
        (fun n : ℕ ↦ (hcont_n n).eNorm.measurable.pow_const 2)
      simp_rw [fun x : ℝ ↦ (hlim_pt x).liminf_eq] at hfatou
      have hle_n : ∀ n : ℕ, (∫⁻ x : ℝ, ‖Hn (N₀ + n) ((x : ℂ) + I * (y : ℂ)) /
          E ((x : ℂ) + I * (y : ℂ))‖ₑ ^ 2) ≤ ENNReal.ofReal ((‖u_w‖ + 1) ^ 2) := fun n ↦ by
        have hlin : (∫⁻ x : ℝ, ‖Hn (N₀ + n) ((x : ℂ) + I * (y : ℂ)) /
            E ((x : ℂ) + I * (y : ℂ))‖ₑ ^ 2) = ENNReal.ofReal (∫ x : ℝ,
            ‖Hn (N₀ + n) ((x : ℂ) + I * (y : ℂ)) / E ((x : ℂ) + I * (y : ℂ))‖ ^ 2) := by
          rw [ofReal_integral_eq_lintegral_ofReal
            ((hHn (N₀ + n)).div_mem.integrable_sq_horizontal hy) (ae_of_all _ fun _ ↦ sq_nonneg _)]
          refine lintegral_congr fun x ↦ ?_
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        rw [hlin]
        have hmono := (hHn (N₀ + n)).div_mem.integral_norm_sq_horizontal_le_boundary
          (hE.continuousOn_div_im_nonneg hE0 (hHn (N₀ + n)).differentiable) hy
        exact ENNReal.ofReal_le_ofReal (hmono.trans (hbd (N₀ + n) (Nat.le_add_right N₀ n)))
      have htot : (∫⁻ x : ℝ, ‖H ((x : ℂ) + I * (y : ℂ)) /
          E ((x : ℂ) + I * (y : ℂ))‖ₑ ^ (2 : ℝ)) ≤ ENNReal.ofReal ((‖u_w‖ + 1) ^ 2) := by
        have hliminf := liminf_le_of_frequently_le (f := (atTop : Filter ℕ))
          (Frequently.of_forall hle_n)
        simpa only [ENNReal.rpow_two] using hfatou.trans hliminf
      have heLp : eLpNorm (fun x : ℝ ↦ H ((x : ℂ) + I * (y : ℂ)) /
          E ((x : ℂ) + I * (y : ℂ))) 2 volume ≤ ENNReal.ofReal (‖u_w‖ + 1) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          hcont_H.aestronglyMeasurable, show (2 : ℝ≥0∞).toReal = 2 by norm_num, one_div]
        calc (∫⁻ x : ℝ, ‖H ((x : ℂ) + I * (y : ℂ)) / E ((x : ℂ) + I * (y : ℂ))‖ₑ ^ (2 : ℝ)) ^
              (2 : ℝ)⁻¹
            ≤ (ENNReal.ofReal ((‖u_w‖ + 1) ^ 2)) ^ (2 : ℝ)⁻¹ :=
              ENNReal.rpow_le_rpow htot (by norm_num)
          _ = ENNReal.ofReal (((‖u_w‖ + 1) ^ 2) ^ (2 : ℝ)⁻¹) :=
              ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
          _ = ENNReal.ofReal (‖u_w‖ + 1) := by
              rw [← one_div, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
      exact ⟨heLp.trans_lt ENNReal.ofReal_lt_top, heLp⟩
    have hF_uhp1 := h_fatou_uhp hF_diff hf_mem hF_pt fun n hn ↦ by
      rw [h_l2_fn n]; exact pow_le_pow_left₀ (norm_nonneg _) (hN₀ n hn) 2
    have hF_uhp2 := h_fatou_uhp (differentiable_conjMirror hF_diff)
      (fun n ↦ (hf_mem n).conjMirror)
      (fun z ↦ by
        simpa only [Function.comp_def, conjMirror_apply] using
          Complex.continuous_conj.continuousAt.tendsto.comp (hF_pt (starRingEnd ℂ z)))
      fun n hn ↦ by
        have hrew : ∀ x : ℝ, ‖Complex.conjMirror (f n) (x : ℂ) / E (x : ℂ)‖ ^ 2 =
            ‖f n (x : ℂ) / E (x : ℂ)‖ ^ 2 := fun x ↦ by
          rw [conjMirror_apply, Complex.conj_ofReal, norm_div, norm_div, RingHomIsometric.norm_map]
        simp_rw [hrew, h_l2_fn n]
        exact pow_le_pow_left₀ (norm_nonneg _) (hN₀ n hn) 2
    have hF_mem : IsInDeBrangesSpace E 2 F :=
      (isInDeBrangesSpace_def E 2 F).mpr ⟨hF_diff, hF_uhp1, hF_uhp2⟩
    have hF_toL2 : toL2 hF_mem = P := by
      apply Lp.ext
      exact ((hF_mem.memLp_boundary hE hE0).coeFn_toLp).trans hF_ae
    have hsub_mem : IsInDeBrangesSpace E 2 (deBrangesKernel E w - F) :=
      hw_mem.sub (by norm_num) hF_mem
    have hsub_eq_zero : deBrangesKernel E w - F = 0 := by
      refine hsub_mem.eq_zero_of_forall_deBrangesA_eq_zero hE hE0 hA_not fun t ht ↦ ?_
      have h_sub_L2 : toL2 hsub_mem = u_w - P := by
        rw [h_toL2_sub hw_mem hF_mem, hF_toL2]
      have h_ortho : ⟪v ⟨t, ht⟩, u_w - P⟫_ℂ = 0 := by
        have hv_mem : v (⟨t, ht⟩ : Z) ∈ U :=
          Submodule.le_topologicalClosure _
            (Submodule.subset_span (Set.mem_range_self (⟨t, ht⟩ : Z)))
        have h_orth : u_w - P ∈ Uᗮ := by
          dsimp only [P]; exact U.sub_starProjection_mem_orthogonal u_w
        exact h_orth (v ⟨t, ht⟩) hv_mem
      have h1 := hv_inner ⟨t, ht⟩ hsub_mem
      rw [h_sub_L2, h_ortho] at h1
      have hne_c : ((c ⟨t, ht⟩)⁻¹ : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_inv]
        exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (hc_pos ⟨t, ht⟩).ne')
      exact (mul_eq_zero.mp h1.symm).resolve_left hne_c
    have hwF : deBrangesKernel E w = F := sub_eq_zero.mp hsub_eq_zero
    have hu_eq : u_w = toL2 hF_mem := h_toL2_congr hw_mem hF_mem fun x ↦ by rw [hwF]
    rw [hu_eq, hF_toL2]
  have hsum_w : HasSum (fun t : Z ↦ ⟪v t, u_w⟫_ℂ • v t) u_w := by
    change HasSum (fun t : Z ↦ ⟪v t, u_w⟫_ℂ • v t) P at hsum_U
    simpa only [← hu_eq_P] using hsum_U
  have hsum_in := hsum_w.map (innerSL ℂ u_w) (innerSL ℂ u_w).continuous
  have hsum_re := hsum_in.map Complex.reCLM Complex.reCLM.continuous
  have hterm : ∀ t : Z, Complex.reCLM (innerSL ℂ u_w (⟪v t, u_w⟫_ℂ • v t)) =
      ‖deBrangesKernel E w (t.1 : ℂ)‖ ^ 2 / (deBrangesKernel E (t.1 : ℂ) (t.1 : ℂ)).re := fun t ↦ by
    simp only [innerSL_apply_apply, Complex.reCLM_apply]
    rw [inner_smul_right]
    have hmul : (⟪v t, u_w⟫_ℂ * ⟪u_w, v t⟫_ℂ).re = ‖⟪v t, u_w⟫_ℂ‖ ^ 2 := by
      rw [← inner_conj_symm (v t) u_w, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow,
        Complex.ofReal_re, RingHomIsometric.norm_map]
    rw [hmul, hv_inner t hw_mem, norm_mul, mul_pow, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, inv_pow, hc_sq t, div_eq_mul_inv, mul_comm]
  have h_lhs : Complex.reCLM (innerSL ℂ u_w u_w) = (deBrangesKernel E w w).re := by
    simp only [innerSL_apply_apply, Complex.reCLM_apply]
    rw [hinner_eq hw_mem hw_mem, deBrangesKernel_reproducing hE hE0 w w]
  simpa only [Function.comp_apply, hterm, h_lhs] using hsum_re.tsum_eq.symm

end ParsevalIdentity

end PaperLib.Complex

