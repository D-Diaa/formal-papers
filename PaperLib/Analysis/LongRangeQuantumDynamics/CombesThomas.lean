module

public import PaperLib.Analysis.LongRangeQuantumDynamics.Basic
public import PaperLib.Analysis.LongRangeQuantumDynamics.Moments

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Combes–Thomas Decay, Bad-Free Annulus Stepping, and Riesz Contour Representation

Under standard Lean axioms, resolvent and contour-integral toolkit for bounded self-adjoint
long-range lattice
Hamiltonians $H = A + V$ on $\ell^2(\mathbb{Z}^d; \mathbb{C})$:
1. **Combes–Thomas exponential resolvent decay**: resolvent functional-calculus representation,
   spectral-distance norm guards, and uniform exponential off-diagonal decay of $(H - z)^{-1}$ via
   bounded exponential conjugation and Neumann series.
2. **Bad-free radial annulus and weighted Poisson stepping**: 1D pigeonhole on radii of
   $\mathcal{B}_{N, N_1}$ combined with weighted geometric resolvent stepping and outer-region
   cutting to deduce stretched-exponential $\ell^2$-tail decay of
   $(H - (E \pm i \varepsilon))^{-1} \varphi$ from a sublinear bad-shift bound.
3. **Riesz rectangular contour representation**: representation of $e^{-i T H} \varphi$ via the
   resolvent contour integral over $[-K, K] \times [-\varepsilon, \varepsilon]$.

## Main declarations

- **Shared lattice, Schur, and asymptotic helpers**: `summable_lp_norm_sq`, `tsum_lp_norm_sq`,
  `tsum_subtype_mono`, `tsum_subtype_le_univ`, `card_latticeBox_real`,
  `card_latticeBox_le_three_pow`, `hasSchurBound_of_radial_le`, `tendsto_rpow_mul_exp_neg_zero`.
- **Resolvent guards & Combes–Thomas decay**: `sub_mul_saResolvent_of_notMem_spectrum`,
  `saResolvent_eq_cfc_of_notMem_spectrum`,
  `notMem_spectrum_and_norm_saResolvent_le_one_of_im_ge_one`,
  `notMem_spectrum_and_norm_saResolvent_le_one_of_re_ge`,
  `exists_combesThomas_bound_longRangeOp`, `combesThomas_tail_sum_sq_le`.
- **Bad-free annulus & resolvent tail bound**: `isStronglyGoodRegion_star_iff`,
  `badShiftFinset_star_eq`, `exists_badFree_radial_interval`,
  `exists_resolvent_tail_bound_of_sublinear_badShift_uniform`,
  `exists_resolvent_tail_bound_of_sublinear_badShift`.
- **Riesz rectangular contour & witnesses**: `continuous_saResolvent_comp`,
  `schrodingerGroup_eq_rieszContour_op`, `schrodingerGroup_eq_rieszContour`,
  `schrodingerGroup_rieszContour_witness_zero`, `badShiftFinset_zero_im_one_empty`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace ComplexConjugate Interval lp

namespace Dynamics

/-! ### 0. Shared Lattice, Schur, and Asymptotic Helpers -/

/-- Square-norm summability of coordinates of any element `u : lp (fun _ : ι ↦ ℂ) 2`. -/
theorem summable_lp_norm_sq {ι : Type*} (u : lp (fun _ : ι ↦ ℂ) 2) :
    Summable fun i : ι ↦ ‖u i‖ ^ 2 :=
  (u.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr fun _ ↦ by simp

/-- Parseval identity expressing `‖u‖ ^ 2` as `∑' i, ‖u i‖ ^ 2` for
`u : lp (fun _ : ι ↦ ℂ) 2`. -/
theorem tsum_lp_norm_sq {ι : Type*} (u : lp (fun _ : ι ↦ ℂ) 2) :
    ∑' i : ι, ‖u i‖ ^ 2 = ‖u‖ ^ 2 := by
  simpa using (lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) u).symm

/-- Monotonicity of nonnegative `tsum` over subtypes `s ⊆ t`. -/
theorem tsum_subtype_mono {ι : Type*} {f : ι → ℝ} (hf : Summable f)
    (hf0 : ∀ i, 0 ≤ f i) {s t : Set ι} (hst : s ⊆ t) :
    (∑' i : s, f i.1) ≤ ∑' i : t, f i.1 := by
  rw [tsum_subtype s f, tsum_subtype t f]
  exact Summable.tsum_le_tsum
    (fun i ↦ Set.indicator_le_indicator_of_subset hst (fun _ ↦ hf0 _) i)
    (hf.indicator s) (hf.indicator t)

/-- Upper bound of a nonnegative subtype `tsum` by the full `tsum` over `ι`. -/
theorem tsum_subtype_le_univ {ι : Type*} {f : ι → ℝ} (hf : Summable f)
    (hf0 : ∀ i, 0 ≤ f i) (s : Set ι) : (∑' i : s, f i.1) ≤ ∑' i : ι, f i :=
  (tsum_subtype_mono hf hf0 (Set.subset_univ s)).trans_eq ((Equiv.Set.univ ι).tsum_eq f)

/-- Real cardinality formula `((latticeBox d N).card : ℝ) = (2 * (N : ℝ) + 1) ^ d`. -/
theorem card_latticeBox_real (d N : ℕ) :
    ((latticeBox d N).card : ℝ) = (2 * (N : ℝ) + 1) ^ d := by
  rw [latticeBox_def, Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc, Nat.cast_pow]
  congr 1; rw [show (N : ℤ) + 1 - -(N : ℤ) = ((2 * N + 1 : ℕ) : ℤ) by omega, Int.toNat_natCast]
  push_cast; ring

/-- Polynomial upper bound `((latticeBox d N).card : ℝ) ≤ 3 ^ d * N ^ d` for `1 ≤ N`. -/
theorem card_latticeBox_le_three_pow {d N : ℕ} (hN : 1 ≤ N) :
    ((latticeBox d N).card : ℝ) ≤ (3 : ℝ) ^ d * (N : ℝ) ^ d := by
  rw [card_latticeBox_real, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    (by linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN]) d

/-- Radial majorant criterion for `HasSchurBound` on `Fin d → ℤ`. -/
theorem hasSchurBound_of_radial_le {d : ℕ} (K : (Fin d → ℤ) → (Fin d → ℤ) → ℂ)
    {g : (Fin d → ℤ) → ℝ} (hg_sum : Summable g) (hK : ∀ j k, ‖K j k‖ ≤ g (j - k)) :
    HasSchurBound K (∑' m : Fin d → ℤ, g m) := by
  rw [hasSchurBound_iff]
  refine ⟨tsum_nonneg fun m ↦ (norm_nonneg (K m 0)).trans (by simpa using hK m 0), fun j ↦ ?_,
    fun k ↦ ?_⟩
  · have hr := (Equiv.subLeft j).summable_iff.2 hg_sum
    have hK' := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hK j) hr
    exact ⟨hK', (Summable.tsum_le_tsum (hK j) hK' hr).trans_eq ((Equiv.subLeft j).tsum_eq g)⟩
  · have hc := (Equiv.subRight k).summable_iff.2 hg_sum
    have hK' := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ hK j k) hc
    exact ⟨hK', (Summable.tsum_le_tsum (fun j ↦ hK j k) hK' hc).trans_eq
      ((Equiv.subRight k).tsum_eq g)⟩

/-- Asymptotic decay `t ^ p * Real.exp (-a * t) → 0` as `t → ∞` for any `p : ℝ` and `a > 0`. -/
theorem tendsto_rpow_mul_exp_neg_zero (p : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ t ^ p * Real.exp (-a * t)) atTop (𝓝 0) := by
  have h1 := ((isLittleO_rpow_exp_atTop p).comp_tendsto
    (tendsto_id.const_mul_atTop ha)).tendsto_div_nhds_zero
  have h2 : (fun t : ℝ ↦ t ^ p * Real.exp (-a * t)) =ᶠ[atTop]
      fun t : ℝ ↦ a ^ (-p) * ((a * t) ^ p / Real.exp (a * t)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [show -a * t = -(a * t) by ring, Real.exp_neg, Real.mul_rpow ha.le ht.le,
      ← div_eq_mul_inv, Real.rpow_neg ha.le]; field_simp [(Real.rpow_pos_of_pos ha p).ne']
  simpa only [mul_zero] using (tendsto_const_nhds.mul h1).congr' h2.symm

private def restrictToFinset {d : ℕ} (u : lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (s : Finset (Fin d → ℤ)) : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 := by
  classical
  refine ⟨fun n ↦ if n ∈ s then u n else 0, memℓp_gen' (C := ‖u‖ ^ 2) fun t ↦ ?_⟩
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact (Finset.sum_le_sum fun n _ ↦ by split_ifs <;> simp).trans
    (((summable_lp_norm_sq u).sum_le_tsum t fun _ _ ↦ sq_nonneg _).trans_eq (tsum_lp_norm_sq u))

private lemma restrictToFinset_apply {d : ℕ} (u : lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (s : Finset (Fin d → ℤ)) (n : Fin d → ℤ) :
    restrictToFinset u s n = by classical exact if n ∈ s then u n else 0 := rfl

private lemma norm_restrictToFinset_le {d : ℕ} (u : lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (s : Finset (Fin d → ℤ)) : ‖restrictToFinset u s‖ ≤ ‖u‖ := by
  refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg u) fun t ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact (Finset.sum_le_sum fun n _ ↦ by rw [restrictToFinset_apply]; split_ifs <;> simp).trans
    (((summable_lp_norm_sq u).sum_le_tsum t fun _ _ ↦ sq_nonneg _).trans_eq (tsum_lp_norm_sq u))

private lemma norm_sq_restrictToFinset {d : ℕ} (u : lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (s : Finset (Fin d → ℤ)) : ‖restrictToFinset u s‖ ^ 2 = ∑ n ∈ s, ‖u n‖ ^ 2 := by
  classical
  rw [← tsum_lp_norm_sq (restrictToFinset u s),
    tsum_eq_sum (s := s) (fun n hn ↦ by simp [restrictToFinset_apply, hn])]
  exact Finset.sum_congr rfl fun n hn ↦ by simp [restrictToFinset_apply, hn]

/-! ### 1. Resolvent Norm Guards and Combes–Thomas Exponential Decay -/

section ResolventGuards

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Right resolvent identity `(T - z • id) * saResolvent T z = 1` outside `spectrum ℂ T`. -/
theorem sub_mul_saResolvent_of_notMem_spectrum (T : E →L[ℂ] E) {z : ℂ}
    (hz : z ∉ spectrum ℂ T) : (T - z • ContinuousLinearMap.id ℂ E) * saResolvent T z = 1 := by
  rw [saResolvent_def, resolvent, mul_neg, show T - z • ContinuousLinearMap.id ℂ E =
    -(algebraMap ℂ (E →L[ℂ] E) z - T) by
      rw [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def, neg_sub], neg_mul, neg_neg]
  exact Ring.mul_inverse_cancel _ (spectrum.notMem_iff.mp hz)

private lemma saResolvent_mul_sub_of_notMem_spectrum (T : E →L[ℂ] E) {z : ℂ}
    (hz : z ∉ spectrum ℂ T) : saResolvent T z * (T - z • ContinuousLinearMap.id ℂ E) = 1 := by
  rw [saResolvent_def, resolvent, neg_mul, show T - z • ContinuousLinearMap.id ℂ E =
    -(algebraMap ℂ (E →L[ℂ] E) z - T) by
      rw [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def, neg_sub], mul_neg, neg_neg]
  exact Ring.inverse_mul_cancel _ (spectrum.notMem_iff.mp hz)

variable [CompleteSpace E]

/-- Identification of `saResolvent T z` with the continuous functional calculus of
`w ↦ (w - z)⁻¹` for any `z ∉ spectrum ℂ T`. -/
theorem saResolvent_eq_cfc_of_notMem_spectrum {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) {z : ℂ}
    (hz : z ∉ spectrum ℂ T) :
    have := hT.isStarNormal; saResolvent T z = cfc (fun w : ℂ ↦ (w - z)⁻¹) T := by
  have := hT.isStarNormal
  have hne : ∀ w ∈ spectrum ℂ T, w - z ≠ 0 := fun w hw h0 ↦ hz (sub_eq_zero.mp h0 ▸ hw)
  have hc1 : ContinuousOn (fun w : ℂ ↦ w - z) (spectrum ℂ T) :=
    continuousOn_id.sub continuousOn_const
  have hprod : (T - z • ContinuousLinearMap.id ℂ E) * cfc (fun w : ℂ ↦ (w - z)⁻¹) T = 1 := by
    rw [show T - z • ContinuousLinearMap.id ℂ E = cfc (fun w : ℂ ↦ w - z) T by
        rw [cfc_sub (f := fun w : ℂ ↦ w) (g := fun _ : ℂ ↦ z) (a := T) continuousOn_id
          continuousOn_const, cfc_id' ℂ T, cfc_const z T, Algebra.algebraMap_eq_smul_one,
          ContinuousLinearMap.one_def],
      ← cfc_mul (fun w : ℂ ↦ w - z) (fun w : ℂ ↦ (w - z)⁻¹) T hc1 (hc1.inv₀ hne),
      cfc_congr (fun w hw ↦ mul_inv_cancel₀ (hne w hw)), cfc_const (1 : ℂ) T, map_one]
  rw [← mul_one (saResolvent T z), ← hprod, ← mul_assoc,
    saResolvent_mul_sub_of_notMem_spectrum T hz, one_mul]

private lemma norm_saResolvent_le_of_forall_dist_ge {T : E →L[ℂ] E} (hT : IsSelfAdjoint T)
    {z : ℂ} {c : ℝ} (hc : 0 < c) (hdist : ∀ w ∈ spectrum ℂ T, c ≤ ‖w - z‖) :
    z ∉ spectrum ℂ T ∧ ‖saResolvent T z‖ ≤ c⁻¹ := by
  have hz : z ∉ spectrum ℂ T := fun hm ↦ by have h1 := hdist z hm; simp at h1; linarith
  have := hT.isStarNormal; refine ⟨hz, ?_⟩; rw [saResolvent_eq_cfc_of_notMem_spectrum hT hz]
  exact norm_cfc_le (inv_nonneg.mpr hc.le) fun w hw ↦
    (norm_inv _).trans_le (inv_anti₀ hc (hdist w hw))

/-- If `1 ≤ |z.im|`, then `z ∉ spectrum ℂ T` and `‖saResolvent T z‖ ≤ 1`. -/
theorem notMem_spectrum_and_norm_saResolvent_le_one_of_im_ge_one {T : E →L[ℂ] E}
    (hT : IsSelfAdjoint T) {z : ℂ} (hz : 1 ≤ |z.im|) :
    z ∉ spectrum ℂ T ∧ ‖saResolvent T z‖ ≤ 1 := by
  have hne : z.im ≠ 0 := fun h ↦ by rw [h, abs_zero] at hz; norm_num at hz
  exact ⟨notMem_spectrum_of_im_ne_zero hT hne,
    (norm_saResolvent_le hT hne).trans (by simpa using inv_anti₀ zero_lt_one hz)⟩

/-- If `spectrum ℂ T ⊆ Complex.ofReal '' Set.Icc (-K + 1) (K - 1)` and `K ≤ |z.re|`, then
`z ∉ spectrum ℂ T` and `‖saResolvent T z‖ ≤ 1`. -/
theorem notMem_spectrum_and_norm_saResolvent_le_one_of_re_ge {T : E →L[ℂ] E}
    (hT : IsSelfAdjoint T) {K : ℝ}
    (hspec : spectrum ℂ T ⊆ Complex.ofReal '' Set.Icc (-K + 1) (K - 1))
    {z : ℂ} (hz : K ≤ |z.re|) : z ∉ spectrum ℂ T ∧ ‖saResolvent T z‖ ≤ 1 := by
  have hle := norm_saResolvent_le_of_forall_dist_ge hT (z := z) zero_lt_one fun w hw ↦ ?_
  · exact ⟨hle.1, hle.2.trans_eq inv_one⟩
  · obtain ⟨t, ht, rfl⟩ := hspec hw
    have h1 : 1 ≤ |t - z.re| := by
      rcases le_or_gt 0 z.re with hzr | hzr
      · rw [abs_of_nonneg hzr] at hz; rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]
      · rw [abs_of_neg hzr] at hz; rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]
    exact (show 1 ≤ |((t : ℂ) - z).re| by simpa [Complex.sub_re] using h1).trans
      (Complex.abs_re_le_norm _)

end ResolventGuards

private lemma abs_min_norm_sub_le {d : ℕ} (n j k : Fin d → ℤ) (R : ℝ) :
    |min ‖j - n‖ R - min ‖k - n‖ R| ≤ ‖j - k‖ := by
  have h1 : |min ‖j - n‖ R - min ‖k - n‖ R| ≤ |‖j - n‖ - ‖k - n‖| := by
    rw [abs_le]
    rcases le_total ‖j - n‖ R with hj | hj <;> rcases le_total ‖k - n‖ R with hk | hk
    · rw [min_eq_left hj, min_eq_left hk]; exact abs_le.1 le_rfl
    · rw [min_eq_left hj, min_eq_right hk]
      constructor <;> linarith [le_abs_self (‖j - n‖ - ‖k - n‖), neg_le_abs (‖j - n‖ - ‖k - n‖)]
    · rw [min_eq_right hj, min_eq_left hk]
      constructor <;> linarith [le_abs_self (‖j - n‖ - ‖k - n‖), neg_le_abs (‖j - n‖ - ‖k - n‖)]
    · rw [min_eq_right hj, min_eq_right hk, sub_self]; simp
  have h2 := abs_norm_sub_norm_le (j - n) (k - n)
  rw [sub_sub_sub_cancel_right] at h2; exact h1.trans h2

private lemma abs_exp_sub_one_le (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := Real.exp |x|)
    (fun s _ ↦ (Real.hasDerivAt_exp s).hasDerivWithinAt) (fun s hs ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      rcases Set.mem_uIcc.1 hs with ⟨_, hsx⟩ | ⟨_, hs0⟩
      · exact hsx.trans (le_abs_self x)
      · exact hs0.trans (abs_nonneg x))
    (convex_uIcc 0 x) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.exp_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmvt
  exact hmvt.trans_eq (mul_comm _ _)

private def expWeight {d : ℕ} (n : Fin d → ℤ) (R c : ℝ)
    (hc : ∀ k : Fin d → ℤ, c * min ‖k - n‖ R ≤ max 0 (c * R)) : ℓ^∞(Fin d → ℤ, ℂ) :=
  ⟨fun k ↦ ((Real.exp (c * min ‖k - n‖ R) : ℝ) : ℂ),
    memℓp_infty_iff.2 ⟨Real.exp (max 0 (c * R)), by
      rintro _ ⟨k, rfl⟩
      simp only [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      exact hc k⟩⟩

private lemma norm_exp_conjugation_diff_le {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    (V : (Fin d → ℤ) → ℝ) (n : Fin d → ℤ) {R η : ℝ} (hR : 0 ≤ R) (hη0 : 0 ≤ η)
    (hηc : η ≤ c₁ / 2) :
    let wPos := expWeight n R η fun _ ↦
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hη0).trans (le_max_right _ _)
    let wNeg := expWeight n R (-η) fun _ ↦
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hη0)
        (le_min (norm_nonneg _) hR)).trans (le_max_left _ _)
    let M := lp.diagonalCLM (p := 2) wPos
    let Minv := lp.diagonalCLM (p := 2) wNeg
    M * Minv = 1 ∧ Minv * M = 1 ∧ ‖M * longRangeOp A V * Minv - longRangeOp A V‖ ≤
      η * C₁ * ∑' k : Fin d → ℤ, ‖k‖ ^ 1 * Real.exp (-(c₁ / 2) * ‖k‖) := by
  intro wPos wNeg M Minv; obtain ⟨hC₁, hc₁, hdec, _⟩ := isLongRangeKernel_iff.1 hA
  have hprod1 : wPos * wNeg = 1 := by
    ext k
    have hre : Real.exp (η * min ‖k - n‖ R) * Real.exp (-η * min ‖k - n‖ R) = 1 := by
      rw [← Real.exp_add]; simp
    change ((Real.exp (η * min ‖k - n‖ R) : ℝ) : ℂ) *
      ((Real.exp (-η * min ‖k - n‖ R) : ℝ) : ℂ) = 1
    exact_mod_cast hre
  have hM1 : M * Minv = 1 := by
    rw [ContinuousLinearMap.mul_def, ← lp.diagonalCLM_mul, hprod1, lp.diagonalCLM_one]; rfl
  have hM2 : Minv * M = 1 := by
    rw [ContinuousLinearMap.mul_def, ← lp.diagonalCLM_mul, mul_comm, hprod1, lp.diagonalCLM_one]
    rfl
  have hcommV : M * potentialOp V * Minv = potentialOp V := by
    classical
    by_cases hV : BddAbove (Set.range fun k ↦ |V k|)
    · ext u k; change (M (potentialOp V (Minv u))) k = (potentialOp V u) k
      rw [lp.diagonalCLM_apply, potentialOp_apply hV, lp.diagonalCLM_apply, potentialOp_apply hV]
      have h1 : (wPos k : ℂ) * ((V k : ℂ) * (wNeg k * u k)) =
          ((wPos * wNeg) k : ℂ) * ((V k : ℂ) * u k) := by
        change (wPos k : ℂ) * ((V k : ℂ) * (wNeg k * u k)) = (wPos k * wNeg k) * ((V k : ℂ) * u k)
        ring
      rw [h1, hprod1]; simp
    · rw [potentialOp_eq_zero_of_not_bddAbove hV, mul_zero, zero_mul]
  let w (k : Fin d → ℤ) : ℝ := min ‖k - n‖ R
  let K (j k : Fin d → ℤ) : ℂ := (((Real.exp (η * (w j - w k)) - 1 : ℝ) : ℂ)) * A j k
  let g (m : Fin d → ℤ) : ℝ := η * C₁ * (‖m‖ ^ 1 * Real.exp (-(c₁ / 2) * ‖m‖))
  have hK_schur : HasSchurBound K (∑' m : Fin d → ℤ, g m) := by
    refine hasSchurBound_of_radial_le K ((summable_norm_pow_mul_exp_neg_mul_norm
      (half_pos hc₁) 1).mul_left (η * C₁)) fun j k ↦ ?_
    have hdiff : |η * (w j - w k)| ≤ η * ‖j - k‖ := by
      rw [abs_mul, abs_of_nonneg hη0]
      exact mul_le_mul_of_nonneg_left (abs_min_norm_sub_le n j k R) hη0
    have hexp_sub :
        |Real.exp (η * (w j - w k)) - 1| ≤ (η * ‖j - k‖) * Real.exp ((c₁ / 2) * ‖j - k‖) :=
      (abs_exp_sub_one_le _).trans (mul_le_mul hdiff (Real.exp_le_exp.2 (hdiff.trans
        (mul_le_mul_of_nonneg_right hηc (norm_nonneg _)))) (Real.exp_pos _).le (by positivity))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul hexp_sub (hdec j k) (norm_nonneg _) (by positivity)).trans_eq ?_
    dsimp only [g]; rw [pow_one, show Real.exp (-(c₁ / 2) * ‖j - k‖) =
      Real.exp ((c₁ / 2) * ‖j - k‖) * Real.exp (-c₁ * ‖j - k‖) by
        rw [← Real.exp_add]; congr 1; ring]; ring
  have hdiff_eq : M * longRangeOp A V * Minv - longRangeOp A V = longRangeHoppingOp K := by
    have hhop : M * longRangeHoppingOp A * Minv - longRangeHoppingOp A = longRangeHoppingOp K := by
      ext u j; change (M (longRangeHoppingOp A (Minv u))) j - (longRangeHoppingOp A u) j =
        (longRangeHoppingOp K u) j
      rw [lp.diagonalCLM_apply, longRangeHoppingOp_apply hA, longRangeHoppingOp_apply hA,
        longRangeHoppingOp_apply_of_hasSchurBound hK_schur, ← tsum_mul_left,
        ← ((summable_longRangeKernel_mul hA (Minv u) j).mul_left _).tsum_sub
          (summable_longRangeKernel_mul hA u j)]
      refine tsum_congr fun k ↦ ?_; rw [lp.diagonalCLM_apply]
      change ((Real.exp (η * w j) : ℝ) : ℂ) *
        (A j k * (((Real.exp (-η * w k) : ℝ) : ℂ) * u k)) - A j k * u k = K j k * u k
      have hexp : Real.exp (η * w j) * Real.exp (-η * w k) = Real.exp (η * (w j - w k)) := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp only [K]; rw [show ((Real.exp (η * w j) : ℝ) : ℂ) * (A j k *
        (((Real.exp (-η * w k) : ℝ) : ℂ) * u k)) - A j k * u k =
        (((Real.exp (η * w j) * Real.exp (-η * w k) : ℝ) : ℂ) - 1) * (A j k * u k) by
          push_cast; ring, hexp]; push_cast; ring
    rw [show M * longRangeOp A V * Minv - longRangeOp A V = (M * longRangeHoppingOp A * Minv -
      longRangeHoppingOp A) + (M * potentialOp V * Minv - potentialOp V) by
        rw [longRangeOp_def]; noncomm_ring, hhop, hcommV, sub_self, add_zero]
  refine ⟨hM1, hM2, ?_⟩; rw [hdiff_eq]
  exact (norm_longRangeHoppingOp_le_of_hasSchurBound hK_schur).trans_eq
    (by dsimp only [g]; rw [tsum_mul_left])

/-- **Combes–Thomas exponential resolvent decay** for `H = longRangeOp A V`: there exist `η > 0`
and `C_CT > 0` (depending only on `d, C₁, c₁`) such that whenever `z ∉ spectrum ℂ H` and
`‖saResolvent H z‖ ≤ 1`, every matrix element satisfies
`‖(saResolvent H z (lp.single 2 n 1)) m‖ ≤ C_CT * exp (-η * ‖m - n‖)`. -/
theorem exists_combesThomas_bound_longRangeOp {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A) :
    ∃ η > 0, ∃ C_CT > 0, ∀ (V : (Fin d → ℤ) → ℝ) (z : ℂ),
      z ∉ spectrum ℂ (longRangeOp A V) → ‖saResolvent (longRangeOp A V) z‖ ≤ 1 →
      ∀ m n : Fin d → ℤ, ‖(saResolvent (longRangeOp A V) z
        (lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 n 1)) m‖ ≤ C_CT * Real.exp (-η * ‖m - n‖) := by
  obtain ⟨hC₁, hc₁, _, _⟩ := isLongRangeKernel_iff.1 hA
  let S₀ : ℝ := ∑' k : Fin d → ℤ, ‖k‖ ^ 1 * Real.exp (-(c₁ / 2) * ‖k‖)
  have hS₀ : 0 ≤ S₀ := tsum_nonneg fun _ ↦ by positivity
  let η : ℝ := min (c₁ / 2) (1 / (2 * (C₁ * S₀ + 1)))
  have hη_pos : 0 < η := lt_min (half_pos hc₁) (by positivity)
  have hηS : η * C₁ * S₀ ≤ 1 / 2 := (mul_assoc _ _ _).trans_le <|
    (mul_le_mul (min_le_right _ _) (le_add_of_nonneg_right zero_le_one) (by positivity)
      (by positivity)).trans_eq (by field_simp [show C₁ * S₀ + 1 ≠ 0 by positivity])
  refine ⟨η, hη_pos, 2, by norm_num, fun V z hz_not hz_norm m n ↦ ?_⟩
  set H := longRangeOp A V; set R : ℝ := ‖m - n‖; have hR : 0 ≤ R := norm_nonneg _
  obtain ⟨hM1, hM2, hdiff_le⟩ := norm_exp_conjugation_diff_le hA V n hR hη_pos.le (min_le_left _ _)
  let M := lp.diagonalCLM (p := 2) (expWeight n R η fun k ↦
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hη_pos.le).trans (le_max_right _ _))
  let Minv := lp.diagonalCLM (p := 2) (expWeight n R (-η) fun k ↦
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hη_pos.le)
      (le_min (norm_nonneg _) hR)).trans (le_max_left _ _))
  let Iop := ContinuousLinearMap.id ℂ (lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
  let Tz := H - z • Iop; let Rz := saResolvent H z; let Δ := Rz * (M * H * Minv - H)
  have hΔ_le : ‖-Δ‖ ≤ 1 / 2 := (norm_neg Δ).trans_le <|
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hz_norm (hdiff_le.trans hηS) (norm_nonneg _) zero_le_one).trans_eq
        (by norm_num))
  let S := ∑' i : ℕ, (-Δ) ^ i
  have h1Δ_S : (1 + Δ) * S = 1 := by
    simpa [sub_neg_eq_add] using mul_neg_geom_series (-Δ) (hΔ_le.trans_lt (by norm_num))
  have hS_norm : ‖S‖ ≤ 2 := by
    have hpow (i : ℕ) : ‖(-Δ) ^ i‖ ≤ (1 / 2 : ℝ) ^ i := by
      rcases eq_or_ne i 0 with rfl | hi
      · rw [pow_zero, ContinuousLinearMap.one_def]; exact ContinuousLinearMap.norm_id_le
      · exact (norm_pow_le' _ (Nat.pos_of_ne_zero hi)).trans
          (pow_le_pow_left₀ (norm_nonneg _) hΔ_le i)
    have hgeo := summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
    have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpow hgeo
    exact (norm_tsum_le_tsum_norm hs).trans <| (Summable.tsum_le_tsum hpow hs hgeo).trans_eq
      (by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
  have hconj_Tz : M * Tz * Minv = Tz * (1 + Δ) := by
    have hsm : M * (z • Iop) * Minv = z • Iop := by
      rw [mul_smul_comm, smul_mul_assoc]; change z • (M * (1 : _ →L[ℂ] _) * Minv) = z • Iop
      rw [mul_one, hM1]; rfl
    calc M * Tz * Minv = M * H * Minv - M * (z • Iop) * Minv := by dsimp only [Tz]; noncomm_ring
      _ = (M * H * Minv - H) + Tz := by rw [hsm]; dsimp only [Tz]; abel
      _ = Tz * Rz * (M * H * Minv - H) + Tz := by
          rw [sub_mul_saResolvent_of_notMem_spectrum H hz_not, one_mul]
      _ = Tz * (1 + Δ) := by dsimp only [Δ]; noncomm_ring
  have hconj_Rz : M * Rz * Minv = S * Rz :=
    calc M * Rz * Minv = (M * Rz * Minv) * ((M * Tz * Minv) * (S * Rz)) := by
          rw [hconj_Tz, mul_assoc Tz (1 + Δ) (S * Rz), ← mul_assoc (1 + Δ) S Rz, h1Δ_S,
            one_mul, sub_mul_saResolvent_of_notMem_spectrum H hz_not, mul_one]
      _ = M * (Rz * (Minv * M) * Tz) * Minv * (S * Rz) := by noncomm_ring
      _ = S * Rz := by
          rw [hM2, mul_one, saResolvent_mul_sub_of_notMem_spectrum H hz_not, mul_one, hM1, one_mul]
  let δn := lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 n (1 : ℂ)
  have hMinv_δn : Minv δn = δn := by
    classical
    ext k; rw [lp.diagonalCLM_apply]; by_cases hk : k = n
    · subst hk; change ((Real.exp (-η * min ‖k - k‖ R) : ℝ) : ℂ) * δn k = δn k; simp [hR]
    · rw [lp.single_apply_ne _ _ _ hk, mul_zero]
  have hm_eval : Real.exp (η * ‖m - n‖) * ‖(Rz δn) m‖ = ‖((M * Rz * Minv) δn) m‖ := by
    change Real.exp (η * ‖m - n‖) * ‖(Rz δn) m‖ = ‖(M (Rz (Minv δn))) m‖
    rw [hMinv_δn, lp.diagonalCLM_apply]
    change _ = ‖((Real.exp (η * min ‖m - n‖ R) : ℝ) : ℂ) * (Rz δn) m‖
    rw [min_eq_left le_rfl, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hle_2 : Real.exp (η * ‖m - n‖) * ‖(Rz δn) m‖ ≤ 2 := hm_eval.trans_le <|
    (lp.norm_apply_le_norm (by norm_num) _ _).trans <| ((M * Rz * Minv).le_opNorm δn).trans <| by
      rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one, hconj_Rz]
      exact (ContinuousLinearMap.opNorm_comp_le S Rz).trans
        ((mul_le_mul hS_norm hz_norm (norm_nonneg Rz) (by norm_num)).trans_eq (mul_one 2))
  calc ‖(Rz δn) m‖ = Real.exp (-η * ‖m - n‖) * (Real.exp (η * ‖m - n‖) * ‖(Rz δn) m‖) := by
        rw [← mul_assoc, neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ 2 * Real.exp (-η * ‖m - n‖) := by rw [mul_comm]; gcongr

/-- Vertical-edge / spectral-gap `ℓ²`-tail bound deduced from Combes–Thomas exponential decay
for any initial state `φ` supported in `latticeBox d M_φ`. -/
theorem combesThomas_tail_sum_sq_le {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A) :
    ∃ η > 0, ∃ C_v > 0, ∀ (V : (Fin d → ℤ) → ℝ) (z : ℂ),
      z ∉ spectrum ℂ (longRangeOp A V) → ‖saResolvent (longRangeOp A V) z‖ ≤ 1 →
      ∀ (M_φ N : ℕ) (φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2),
        (∀ n, n ∉ latticeBox d M_φ → φ n = 0) → 2 * M_φ ≤ N →
        Summable (fun m : {m : Fin d → ℤ // (N : ℝ) < ‖m‖} ↦
          ‖(saResolvent (longRangeOp A V) z φ) m.1‖ ^ 2) ∧
        (∑' m : {m : Fin d → ℤ // (N : ℝ) < ‖m‖},
          ‖(saResolvent (longRangeOp A V) z φ) m.1‖ ^ 2) ≤
          C_v * ((2 * (M_φ : ℝ) + 1) ^ d) * Real.exp (-(η / 2) * (N : ℝ)) * ‖φ‖ ^ 2 := by
  obtain ⟨η, hη, C_CT, hC_CT, hCT⟩ := exists_combesThomas_bound_longRangeOp hA
  let S_v : ℝ := ∑' m : Fin d → ℤ, Real.exp (-(η / 2) * ‖m‖)
  have hS_v_sum := summable_exp_neg_mul_norm (d := d) (half_pos hη)
  have hS_v_nonneg : 0 ≤ S_v := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  refine ⟨η, hη, C_CT ^ 2 * (S_v + 1), by positivity, fun V z hz_not hz_norm M_φ N φ hφ hMN ↦ ?_⟩
  set Rz := saResolvent (longRangeOp A V) z; have hsum_all := summable_lp_norm_sq (Rz φ)
  refine ⟨hsum_all.subtype _, ?_⟩
  have hφ_expand :
      φ = ∑ n ∈ latticeBox d M_φ, φ n • lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 n 1 := by
    classical
    ext k; rw [lp.coeFn_sum, Finset.sum_apply]
    have hterm (n : Fin d → ℤ) : (φ n • lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 n (1 : ℂ)) k =
        if n = k then φ k else 0 := by
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; by_cases hnk : n = k <;> simp [hnk]
    simp_rw [hterm, Finset.sum_ite_eq']; by_cases hk : k ∈ latticeBox d M_φ <;> simp [hk, hφ]
  have hcs_φ : (∑ n ∈ latticeBox d M_φ, ‖φ n‖) ^ 2 ≤ (2 * (M_φ : ℝ) + 1) ^ d * ‖φ‖ ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (latticeBox d M_φ) (fun _ ↦ (1 : ℝ)) (fun n ↦ ‖φ n‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_latticeBox_real] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (((summable_lp_norm_sq φ).sum_le_tsum _
      fun _ _ ↦ sq_nonneg _).trans_eq (tsum_lp_norm_sq φ)) (by positivity))
  have hpt (m : {m : Fin d → ℤ // (N : ℝ) < ‖m‖}) : ‖(Rz φ) m.1‖ ^ 2 ≤
      (C_CT ^ 2 * ((2 * (M_φ : ℝ) + 1) ^ d) * Real.exp (-(η / 2) * (N : ℝ)) * ‖φ‖ ^ 2) *
        Real.exp (-(η / 2) * ‖m.1‖) := by
    have hmN : (N : ℝ) < ‖m.1‖ := m.2
    have hnorm_sum : ‖(Rz φ) m.1‖ ≤
        C_CT * Real.exp (-(η / 2) * ‖m.1‖) * ∑ n ∈ latticeBox d M_φ, ‖φ n‖ := by
      conv_lhs => rw [hφ_expand]
      rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
      calc ‖∑ n ∈ latticeBox d M_φ, (Rz (φ n • lp.single 2 n 1)) m.1‖
          ≤ ∑ n ∈ latticeBox d M_φ, ‖φ n‖ * ‖(Rz (lp.single 2 n 1)) m.1‖ :=
            (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ by
              rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul])
        _ ≤ ∑ n ∈ latticeBox d M_φ, ‖φ n‖ * (C_CT * Real.exp (-(η / 2) * ‖m.1‖)) := by
            refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have hn_box := mem_latticeBox_iff_norm_le.1 hn
            have hMN' : 2 * (M_φ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN
            have hdist : ‖m.1‖ / 2 ≤ ‖m.1 - n‖ := by linarith [norm_sub_norm_le m.1 n]
            refine (hCT V z hz_not hz_norm m.1 n).trans (mul_le_mul_of_nonneg_left ?_ hC_CT.le)
            rw [Real.exp_le_exp]; nlinarith
        _ = C_CT * Real.exp (-(η / 2) * ‖m.1‖) * ∑ n ∈ latticeBox d M_φ, ‖φ n‖ := by
            rw [← Finset.sum_mul, mul_comm]
    have hsq1 : ‖(Rz φ) m.1‖ ^ 2 ≤ C_CT ^ 2 * (Real.exp (-(η / 2) * ‖m.1‖)) ^ 2 *
        (∑ n ∈ latticeBox d M_φ, ‖φ n‖) ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
    have hexp2 : (Real.exp (-(η / 2) * ‖m.1‖)) ^ 2 ≤
        Real.exp (-(η / 2) * (N : ℝ)) * Real.exp (-(η / 2) * ‖m.1‖) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]; nlinarith
    exact hsq1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hexp2 (sq_nonneg C_CT)) hcs_φ
      (by positivity) (by positivity)).trans_eq (by ring))
  have htsum_sub :
      (∑' m : {m : Fin d → ℤ // (N : ℝ) < ‖m‖}, Real.exp (-(η / 2) * ‖m.1‖)) ≤ S_v + 1 :=
    (tsum_subtype_le_univ hS_v_sum (fun _ ↦ (Real.exp_pos _).le) {m | (N : ℝ) < ‖m‖}).trans
      (le_add_of_nonneg_right zero_le_one)
  refine (Summable.tsum_le_tsum hpt (hsum_all.subtype _) ((hS_v_sum.subtype _).mul_left _)).trans ?_
  rw [tsum_mul_left]; exact (mul_le_mul_of_nonneg_left htsum_sub (by positivity)).trans_eq (by ring)

/-! ### 2. Bad-Free Radial Annulus and Weighted Poisson Stepping -/

/-- Symmetry of `IsStronglyGoodRegion` under complex conjugation `z ↦ star z`. -/
theorem isStronglyGoodRegion_star_iff {d : ℕ} {c₂ σ₁ : ℝ}
    {H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2}
    (hH : IsSelfAdjoint H) {z : ℂ} (hz : z.im ≠ 0) (N : ℕ) (Λ : Finset (Fin d → ℤ)) :
    IsStronglyGoodRegion c₂ σ₁ H (star z) N Λ ↔ IsStronglyGoodRegion c₂ σ₁ H z N Λ := by
  have hadj : ContinuousLinearMap.adjoint (greenOp H (Λ : Set (Fin d → ℤ)) z) =
      greenOp H (Λ : Set (Fin d → ℤ)) (star z) := by
    rw [greenOp_def, greenOp_def]; exact adjoint_saResolvent (isSelfAdjoint_restrictedOp hH _) hz
  have hnorm :
      ‖greenOp H (Λ : Set (Fin d → ℤ)) (star z)‖ = ‖greenOp H (Λ : Set (Fin d → ℤ)) z‖ := by
    rw [← hadj, LinearIsometryEquiv.norm_map]
  have hentry (n n' : Fin d → ℤ) (hn : n ∈ Λ) (hn' : n' ∈ Λ) :
      ‖greenEntry H (Λ : Set (Fin d → ℤ)) (star z) n n'‖ =
        ‖greenEntry H (Λ : Set (Fin d → ℤ)) z n' n‖ := by
    have hm : n ∈ (Λ : Set (Fin d → ℤ)) := Finset.mem_coe.2 hn
    have hm' : n' ∈ (Λ : Set (Fin d → ℤ)) := Finset.mem_coe.2 hn'
    have hinner : greenEntry H (Λ : Set (Fin d → ℤ)) (star z) n n' =
        starRingEnd ℂ (greenEntry H (Λ : Set (Fin d → ℤ)) z n' n) := by
      rw [greenEntry_apply_of_mem _ _ hm hm', greenEntry_apply_of_mem _ _ hm' hm,
        show (greenOp H (Λ : Set (Fin d → ℤ)) (star z) (lp.single 2 ⟨n', hm'⟩ 1)) ⟨n, hm⟩ =
          ⟪lp.single (E := fun _ : (Λ : Set (Fin d → ℤ)) ↦ ℂ) 2 ⟨n, hm⟩ 1,
            greenOp H (Λ : Set (Fin d → ℤ)) (star z) (lp.single 2 ⟨n', hm'⟩ 1)⟫_ℂ by
          simp [lp.inner_single_left],
        show (greenOp H (Λ : Set (Fin d → ℤ)) z (lp.single 2 ⟨n, hm⟩ 1)) ⟨n', hm'⟩ =
          ⟪lp.single (E := fun _ : (Λ : Set (Fin d → ℤ)) ↦ ℂ) 2 ⟨n', hm'⟩ 1,
            greenOp H (Λ : Set (Fin d → ℤ)) z (lp.single 2 ⟨n, hm⟩ 1)⟫_ℂ by
          simp [lp.inner_single_left], ← hadj, ContinuousLinearMap.adjoint_inner_right,
        inner_conj_symm]
    rw [hinner, Complex.norm_conj]
  simp only [isStronglyGoodRegion_iff, hnorm]
  refine ⟨fun ⟨hn, hdec⟩ ↦ ⟨hn, fun n hn' n' hn'' hd ↦ ?_⟩,
    fun ⟨hn, hdec⟩ ↦ ⟨hn, fun n hn' n' hn'' hd ↦ ?_⟩⟩
  · rw [← hentry n' n hn'' hn']
    simpa only [norm_sub_rev] using hdec n' hn'' n hn' (by simpa only [norm_sub_rev] using hd)
  · rw [hentry n n' hn' hn'']
    simpa only [norm_sub_rev] using hdec n' hn'' n hn' (by simpa only [norm_sub_rev] using hd)

/-- Symmetry of `badShiftFinset` under complex conjugation `z ↦ star z`. -/
theorem badShiftFinset_star_eq {d : ℕ} (c₂ σ₁ : ℝ)
    {H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2}
    (hH : IsSelfAdjoint H) {z : ℂ} (hz : z.im ≠ 0) (N N₁ : ℕ) :
    badShiftFinset c₂ σ₁ H (star z) N N₁ = badShiftFinset c₂ σ₁ H z N N₁ := by
  ext n; simp only [mem_badShiftFinset_iff, isStronglyGoodRegion_star_iff hH hz]

/-- **1D pigeonhole bad-free radial annulus**: if `#(badShiftFinset ...) ≤ N^(1 - δ)` with
`δ ≤ 1` and `N ≥ 1`, there exists `[r₀, r₀ + 2 * W] ⊆ [N / 4, 3 * N / 4]` of width
`W ≥ N ^ δ / 16` containing no norm `‖x‖` of any bad shift `x ∈ badShiftFinset`. -/
theorem exists_badFree_radial_interval {d : ℕ} {c₂ σ₁ δ : ℝ} (hδ1 : δ ≤ 1)
    (H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (z : ℂ) {N N₁ : ℕ} (hN : 1 ≤ N)
    (hbad : ((badShiftFinset c₂ σ₁ H z N N₁).card : ℝ) ≤ (N : ℝ) ^ (1 - δ)) :
    ∃ r₀ W : ℝ, (N : ℝ) / 4 ≤ r₀ ∧ r₀ + 2 * W ≤ 3 * (N : ℝ) / 4 ∧ (N : ℝ) ^ δ / 16 ≤ W ∧
      ∀ x : Fin d → ℤ, r₀ ≤ ‖x‖ → ‖x‖ ≤ r₀ + 2 * W → x ∉ badShiftFinset c₂ σ₁ H z N N₁ := by
  classical
  set B := badShiftFinset c₂ σ₁ H z N N₁; set m : ℕ := B.card + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  set L : ℝ := ((N : ℝ) / 2) / (m : ℝ); have hL_pos : 0 < L := by positivity
  have hm_le : (m : ℝ) ≤ 2 * (N : ℝ) ^ (1 - δ) := by
    have h1 := Real.one_le_rpow (by exact_mod_cast hN : (1 : ℝ) ≤ N) (by linarith : 0 ≤ 1 - δ)
    have h2 : (m : ℝ) = (B.card : ℝ) + 1 := by simp [m]
    linarith
  have hL_ge : (N : ℝ) ^ δ / 4 ≤ L := by
    have hNpow : (N : ℝ) ^ δ * (N : ℝ) ^ (1 - δ) = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; simp
    rw [div_le_div_iff₀ (by positivity) hm_pos]
    exact (mul_le_mul_of_nonneg_left hm_le (Real.rpow_nonneg hN_pos.le _)).trans_eq
      (by rw [← mul_assoc, mul_comm ((N : ℝ) ^ δ) 2, mul_assoc, hNpow]; ring)
  let I (j : Fin m) : Set ℝ :=
    Set.Ioo ((N : ℝ) / 4 + (j : ℝ) * L) ((N : ℝ) / 4 + ((j : ℝ) + 1) * L)
  have hdisj : ∀ j k : Fin m, j ≠ k → Disjoint (I j) (I k) := fun j k hjk ↦
    Set.disjoint_left.2 fun r hrj hrk ↦ by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with h | h
      · linarith [hrj.2, hrk.1, mul_le_mul_of_nonneg_right
          (by exact_mod_cast h : ((j : ℝ) + 1) ≤ k) hL_pos.le]
      · linarith [hrk.2, hrj.1, mul_le_mul_of_nonneg_right
          (by exact_mod_cast h : ((k : ℝ) + 1) ≤ j) hL_pos.le]
  have hexists : ∃ j : Fin m, ∀ x ∈ B, ‖x‖ ∉ I j := by
    by_contra hnone; push Not at hnone; choose f hf using hnone
    have hinj : Function.Injective f := fun j k hjk ↦ by
      by_contra hne; exact (Set.disjoint_left.1 (hdisj j k hne) (hf j).2) (hjk ▸ (hf k).2)
    have hcard : m ≤ B.card := (Finset.card_fin m).symm.trans_le <|
      (Finset.card_image_of_injective Finset.univ hinj).symm.trans_le <|
        Finset.card_le_card fun x hx ↦ by
          rcases Finset.mem_image.1 hx with ⟨j, _, rfl⟩; exact (hf j).1
    omega
  obtain ⟨j, hj⟩ := hexists; let a : ℝ := (N : ℝ) / 4 + (j : ℝ) * L
  have hjm : ((j : ℝ) + 1) * L ≤ (N : ℝ) / 2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt j.isLt :
      ((j : ℕ) + 1 : ℝ) ≤ m) hL_pos.le).trans_eq (by dsimp only [L]; field_simp)
  refine ⟨a + L / 4, L / 4, ?_, by dsimp only [a]; linarith, by linarith, fun x hx1 hx2 hxB ↦
    hj x hxB ⟨by dsimp only [a] at hx1; linarith, by dsimp only [a] at hx2; linarith⟩⟩
  dsimp only [a]; linarith [mul_nonneg (Nat.cast_nonneg j) hL_pos.le]

private lemma poisson_site_bound {d : ℕ} {C₁ c₁ c₂ σ₁ η : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {V : (Fin d → ℤ) → ℝ} (hV : BddAbove (Set.range fun n ↦ |V n|))
    {z : ℂ} (hz : z.im ≠ 0) {N₁ : ℕ} (hN₁1 : 1 ≤ N₁) (hη_pos : 0 < η) (hηc1 : η ≤ c₁ / 4)
    (hηc2 : η ≤ c₂ / 2) (hσ_mul : (N₁ : ℝ) ^ σ₁ ≤ (c₁ / 10) * (N₁ : ℝ))
    {S₁ : ℝ} (hS₁_def : S₁ = ∑' k : Fin d → ℤ, Real.exp (-(c₁ / 2) * ‖k‖))
    (hdec1 : (3 : ℝ) ^ d * C₁ * (S₁ + 1) * (N₁ : ℝ) ^ d * Real.exp (-(c₁ / 10) * (N₁ : ℝ)) ≤ 1 / 4)
    (hdec2 : (3 : ℝ) ^ d * C₁ * (S₁ + 1) * (N₁ : ℝ) ^ d * Real.exp (-(c₂ / 20) * (N₁ : ℝ)) ≤ 1 / 4)
    {φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2} {M_φ : ℕ}
    (hφ : ∀ n, n ∉ latticeBox d M_φ → φ n = 0) {r₀ W M_sup : ℝ} (hM_nonneg : 0 ≤ M_sup)
    {k : Fin d → ℤ} (hr₀k : (M_φ : ℝ) + (N₁ : ℝ) < ‖k‖)
    (hSG : IsStronglyGoodRegion c₂ σ₁ (longRangeOp A V) z N₁
      ((latticeBox d N₁).image fun q ↦ k + q))
    (hΦu_le : ∀ w : Fin d → ℤ, Real.exp (η * max 0 (min (‖w‖ - r₀) (r₀ + 2 * W - ‖w‖))) *
      ‖(saResolvent (longRangeOp A V) z φ) w‖ ≤ M_sup) :
    Real.exp (η * max 0 (min (‖k‖ - r₀) (r₀ + 2 * W - ‖k‖))) *
      ‖(saResolvent (longRangeOp A V) z φ) k‖ ≤ (1 / 2) * M_sup := by
  obtain ⟨hC₁, hc₁, hdec, _⟩ := isLongRangeKernel_iff.1 hA
  have hS₁_sum := summable_exp_neg_mul_norm (d := d) (half_pos hc₁)
  have hS₁_nonneg : 0 ≤ S₁ := hS₁_def ▸ tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  set H := longRangeOp A V; set u := saResolvent H z φ
  set Q := (latticeBox d N₁).image fun q ↦ k + q
  obtain ⟨hSG_op, hSG_dec⟩ := isStronglyGoodRegion_iff.1 hSG
  have hkQ : k ∈ Q := Finset.mem_image.2 ⟨0, by simp, add_zero k⟩
  have hφQ : ∀ y ∈ Q, φ y = 0 := fun y hy ↦ by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    have htri := norm_sub_norm_le k (-q); rw [sub_neg_eq_add, norm_neg] at htri
    exact hφ (k + q) fun hm ↦ by
      linarith [mem_latticeBox_iff_norm_le.1 hq, mem_latticeBox_iff_norm_le.1 hm]
  have hpois := saResolvent_longRangeOp_apply_eq_sum_greenEntry hA hV hz hφQ hkQ
  let distE (x : Fin d → ℤ) : ℝ := max 0 (min (‖x‖ - r₀) (r₀ + 2 * W - ‖x‖))
  have hdist_lip (x y : Fin d → ℤ) : distE x - distE y ≤ ‖x - y‖ := by
    have h1 := norm_sub_norm_le x y
    have h2 : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le y x
    have hmin :
        min (‖x‖ - r₀) (r₀ + 2 * W - ‖x‖) - min (‖y‖ - r₀) (r₀ + 2 * W - ‖y‖) ≤ ‖x - y‖ := by
      rcases le_total (‖y‖ - r₀) (r₀ + 2 * W - ‖y‖) with h' | h'
      · rw [min_eq_left h']; linarith [min_le_left (‖x‖ - r₀) (r₀ + 2 * W - ‖x‖)]
      · rw [min_eq_right h']; linarith [min_le_right (‖x‖ - r₀) (r₀ + 2 * W - ‖x‖)]
    dsimp only [distE]
    rcases le_total 0 (min (‖x‖ - r₀) (r₀ + 2 * W - ‖x‖)) with hx | hx
    · rw [max_eq_right hx]; exact (sub_le_sub_left (le_max_right 0 _) _).trans hmin
    · rw [max_eq_left hx]
      linarith [le_max_left 0 (min (‖y‖ - r₀) (r₀ + 2 * W - ‖y‖)), norm_nonneg (x - y)]
  let Φ (x : Fin d → ℤ) : ℝ := Real.exp (η * distE x)
  have hΦ_ratio (w : Fin d → ℤ) : Φ k * ‖u w‖ ≤ Real.exp (η * ‖k - w‖) * M_sup := by
    have h1 : Φ k / Φ w ≤ Real.exp (η * ‖k - w‖) := by
      dsimp only [Φ]; rw [← Real.exp_sub, Real.exp_le_exp, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (hdist_lip k w) hη_pos.le
    calc Φ k * ‖u w‖ = Φ k / Φ w * (Φ w * ‖u w‖) := by
          rw [← mul_assoc, div_mul_cancel₀ _ (Real.exp_pos _).ne']
      _ ≤ Real.exp (η * ‖k - w‖) * M_sup := mul_le_mul h1 (hΦu_le w) (by positivity) (by positivity)
  let E_tail : ℝ := Real.exp (-(c₁ / 10) * (N₁ : ℝ)) + Real.exp (-(c₂ / 20) * (N₁ : ℝ))
  have hE_nonneg : 0 ≤ E_tail := add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  let Qout := {w : Fin d → ℤ // w ∉ Q}
  have hy_term (y : Fin d → ℤ) (hy : y ∈ Q) :
      ‖greenEntry H (Q : Set (Fin d → ℤ)) z k y‖ * (Φ k * ‖∑' w : Qout, A y w.1 * u w.1‖) ≤
        M_sup * C₁ * (S₁ + 1) * E_tail := by
    have hsum_w : Summable fun w : Qout ↦ ‖A y w.1 * u w.1‖ :=
      (summable_longRangeKernel_mul hA u y).norm.subtype _
    have hs_c1η : Summable fun w : Qout ↦ Real.exp (-(c₁ - η) * ‖y - w.1‖) :=
      ((Equiv.subLeft y).summable_iff.2 (summable_exp_neg_mul_norm (by linarith))).subtype _
    have hdom (w : Qout) : Φ k * ‖A y w.1 * u w.1‖ ≤
        (M_sup * C₁ * Real.exp (η * ‖k - y‖)) * Real.exp (-(c₁ - η) * ‖y - w.1‖) := by
      have htri : ‖k - w.1‖ ≤ ‖k - y‖ + ‖y - w.1‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (k - y) (y - w.1)
      have hexp : Real.exp (η * ‖k - w.1‖) ≤ Real.exp (η * ‖k - y‖) * Real.exp (η * ‖y - w.1‖) := by
        rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
      have hsplit : Real.exp (-(c₁ - η) * ‖y - w.1‖) =
          Real.exp (-c₁ * ‖y - w.1‖) * Real.exp (η * ‖y - w.1‖) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Φ k * ‖A y w.1 * u w.1‖ = ‖A y w.1‖ * (Φ k * ‖u w.1‖) := by rw [norm_mul]; ring
        _ ≤ (C₁ * Real.exp (-c₁ * ‖y - w.1‖)) * (Real.exp (η * ‖k - w.1‖) * M_sup) :=
            mul_le_mul (hdec y w.1) (hΦ_ratio w.1) (by positivity) (by positivity)
        _ ≤ (C₁ * Real.exp (-c₁ * ‖y - w.1‖)) *
              ((Real.exp (η * ‖k - y‖) * Real.exp (η * ‖y - w.1‖)) * M_sup) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp hM_nonneg) (by positivity)
        _ = (M_sup * C₁ * Real.exp (η * ‖k - y‖)) * Real.exp (-(c₁ - η) * ‖y - w.1‖) := by
            rw [hsplit]; ring
    have htail_y : Φ k * ‖∑' w : Qout, A y w.1 * u w.1‖ ≤
        M_sup * C₁ * Real.exp (η * ‖k - y‖) * ∑' w : Qout, Real.exp (-(c₁ - η) * ‖y - w.1‖) := by
      refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum_w)
        (Real.exp_pos _).le).trans ?_
      rw [← tsum_mul_left]
      exact (Summable.tsum_le_tsum hdom (hsum_w.mul_left _) (hs_c1η.mul_left _)).trans_eq
        tsum_mul_left
    have hs_y : Summable fun w : Fin d → ℤ ↦ Real.exp (-(c₁ / 2) * ‖y - w‖) :=
      (Equiv.subLeft y).summable_iff.2 hS₁_sum
    have hsum_le_S₁ : (∑' w : Qout, Real.exp (-(c₁ / 2) * ‖y - w.1‖)) ≤ S₁ + 1 := by
      have h2 := (tsum_subtype_le_univ hs_y (fun _ ↦ (Real.exp_pos _).le)
        {w : Fin d → ℤ | w ∉ Q}).trans_eq
        ((Equiv.subLeft y).tsum_eq fun m ↦ Real.exp (-(c₁ / 2) * ‖m‖))
      rw [← hS₁_def] at h2; exact h2.trans (le_add_of_nonneg_right zero_le_one)
    have hpart : ‖greenEntry H (Q : Set (Fin d → ℤ)) z k y‖ * Real.exp (η * ‖k - y‖) *
        ∑' w : Qout, Real.exp (-(c₁ - η) * ‖y - w.1‖) ≤ (S₁ + 1) * E_tail := by
      by_cases hdist : (N₁ : ℝ) / 10 ≤ ‖k - y‖
      · have hGe : ‖greenEntry H (Q : Set (Fin d → ℤ)) z k y‖ * Real.exp (η * ‖k - y‖) ≤
            Real.exp (-(c₂ / 20) * (N₁ : ℝ)) := by
          refine (mul_le_mul_of_nonneg_right (hSG_dec k hkQ y hy hdist)
            (Real.exp_pos _).le).trans ?_
          rw [← Real.exp_add, Real.exp_le_exp]
          nlinarith [mul_le_mul (by linarith : c₂ / 2 ≤ c₂ - η) hdist (by positivity) (by linarith)]
        have hsum_c1η : (∑' w : Qout, Real.exp (-(c₁ - η) * ‖y - w.1‖)) ≤ S₁ + 1 := by
          refine (Summable.tsum_le_tsum (fun w ↦ ?_) hs_c1η (hs_y.subtype _)).trans hsum_le_S₁
          dsimp only [Function.comp_def]; rw [Real.exp_le_exp]; nlinarith [norm_nonneg (y - w.1)]
        refine (mul_le_mul hGe hsum_c1η (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
          (Real.exp_pos _).le).trans ?_; rw [mul_comm]; dsimp only [E_tail]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_pos _).le) (by positivity)
      · have hdist_lt : ‖k - y‖ < (N₁ : ℝ) / 10 := lt_of_not_ge hdist
        have hG_op : ‖greenEntry H (Q : Set (Fin d → ℤ)) z k y‖ ≤ Real.exp ((N₁ : ℝ) ^ σ₁) :=
          (norm_greenEntry_le_norm_greenOp H _ z k y).trans hSG_op
        have hw_dist (w : Qout) : (9 / 10 : ℝ) * (N₁ : ℝ) < ‖y - w.1‖ := by
          have hwk : (N₁ : ℝ) < ‖w.1 - k‖ := lt_of_not_ge fun hle ↦ w.2
            (Finset.mem_image.2 ⟨w.1 - k, mem_latticeBox_iff_norm_le.2 hle, by abel⟩)
          have htri := norm_add_le (y - w.1) (k - y)
          rw [show (y - w.1) + (k - y) = -(w.1 - k) by abel, norm_neg] at htri; linarith
        have hterm_w (w : Qout) : Real.exp ((N₁ : ℝ) ^ σ₁) * Real.exp (η * ‖k - y‖) *
            Real.exp (-(c₁ - η) * ‖y - w.1‖) ≤
            Real.exp (-(c₁ / 10) * (N₁ : ℝ)) * Real.exp (-(c₁ / 2) * ‖y - w.1‖) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          have h9 : (9 / 40 : ℝ) * c₁ * (N₁ : ℝ) ≤ (c₁ / 4) * ‖y - w.1‖ := by nlinarith [hw_dist w]
          have h10 : η * ‖k - y‖ ≤ (c₁ / 40) * (N₁ : ℝ) :=
            (mul_le_mul hηc1 hdist_lt.le (norm_nonneg _) (by positivity)).trans_eq (by ring)
          nlinarith [norm_nonneg (y - w.1)]
        calc _ ≤ Real.exp ((N₁ : ℝ) ^ σ₁) * Real.exp (η * ‖k - y‖) *
              ∑' w : Qout, Real.exp (-(c₁ - η) * ‖y - w.1‖) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG_op (Real.exp_pos _).le)
                (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
          _ ≤ Real.exp (-(c₁ / 10) * (N₁ : ℝ)) * (S₁ + 1) := by
              rw [← tsum_mul_left]; refine (Summable.tsum_le_tsum hterm_w (hs_c1η.mul_left _)
                ((hs_y.subtype _).mul_left _)).trans ?_; rw [tsum_mul_left]
              exact mul_le_mul_of_nonneg_left hsum_le_S₁ (Real.exp_pos _).le
          _ ≤ (S₁ + 1) * E_tail := by
              rw [mul_comm]; dsimp only [E_tail]
              exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le)
                (by positivity)
    exact ((mul_le_mul_of_nonneg_left htail_y (norm_nonneg _)).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left hpart (mul_nonneg hM_nonneg hC₁.le)).trans_eq (by ring))
  have hQ_card : (Q.card : ℝ) ≤ (3 : ℝ) ^ d * (N₁ : ℝ) ^ d :=
    (by exact_mod_cast Finset.card_image_le : (Q.card : ℝ) ≤ ((latticeBox d N₁).card : ℝ)).trans
      (card_latticeBox_le_three_pow hN₁1)
  calc Φ k * ‖u k‖
      ≤ ∑ y ∈ Q, ‖greenEntry H (Q : Set (Fin d → ℤ)) z k y‖ *
          (Φ k * ‖∑' w : Qout, A y w.1 * u w.1‖) := by
        rw [hpois, norm_neg]
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le).trans_eq ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by rw [norm_mul]; ring
    _ ≤ (Q.card : ℝ) * (M_sup * C₁ * (S₁ + 1) * E_tail) := by
        simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hy_term
    _ ≤ ((3 : ℝ) ^ d * (N₁ : ℝ) ^ d) * (M_sup * C₁ * (S₁ + 1) * E_tail) :=
        mul_le_mul_of_nonneg_right hQ_card
          (mul_nonneg (mul_nonneg (mul_nonneg hM_nonneg hC₁.le) (by positivity)) hE_nonneg)
    _ = M_sup * ((3 : ℝ) ^ d * C₁ * (S₁ + 1) * (N₁ : ℝ) ^ d * Real.exp (-(c₁ / 10) * (N₁ : ℝ)) +
          (3 : ℝ) ^ d * C₁ * (S₁ + 1) * (N₁ : ℝ) ^ d * Real.exp (-(c₂ / 20) * (N₁ : ℝ))) := by
        dsimp only [E_tail]; ring
    _ ≤ (1 / 2) * M_sup := by
        linarith [mul_le_mul_of_nonneg_left (add_le_add hdec1 hdec2) hM_nonneg]

private lemma annulus_interior_sup_bound {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {c₂ σ₁ : ℝ} (hc₂ : 0 < c₂) (hσ₁0 : 0 < σ₁) (hσ₁1 : σ₁ < 1) :
    ∃ η > 0, ∃ N₁_min : ℕ, 1 ≤ N₁_min ∧
      ∀ (V : (Fin d → ℤ) → ℝ), BddAbove (Set.range fun n ↦ |V n|) →
        ∀ (N N₁ : ℕ) (z : ℂ) (φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (M_φ : ℕ) (r₀ W : ℝ),
          z.im ≠ 0 → N₁_min ≤ N₁ → (M_φ : ℝ) + (N₁ : ℝ) < r₀ → 0 ≤ W → r₀ + 2 * W ≤ (N : ℝ) →
          (∀ n, n ∉ latticeBox d M_φ → φ n = 0) →
          (∀ x : Fin d → ℤ, r₀ ≤ ‖x‖ → ‖x‖ ≤ r₀ + 2 * W →
            x ∉ badShiftFinset c₂ σ₁ (longRangeOp A V) z N N₁) →
          ∀ x : Fin d → ℤ, r₀ + W / 2 ≤ ‖x‖ → ‖x‖ ≤ r₀ + 3 * W / 2 →
            ‖(saResolvent (longRangeOp A V) z φ) x‖ ≤ |z.im|⁻¹ * ‖φ‖ * Real.exp (-η * W / 2) := by
  obtain ⟨hC₁, hc₁, _, _⟩ := isLongRangeKernel_iff.1 hA
  let η : ℝ := min (c₁ / 4) (c₂ / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  let S₁ : ℝ := ∑' k : Fin d → ℤ, Real.exp (-(c₁ / 2) * ‖k‖)
  let C_box : ℝ := (3 : ℝ) ^ d * C₁ * (S₁ + 1)
  have hev1 : ∀ᶠ t : ℝ in atTop, t ^ (σ₁ - 1) ≤ c₁ / 10 :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < -(σ₁ - 1))).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _; simp [neg_sub])).eventually_le_const
      (by positivity)
  have hev_box {a : ℝ} (ha : 0 < a) :
      ∀ᶠ t : ℝ in atTop, C_box * t ^ (d : ℝ) * Real.exp (-a * t) ≤ 1 / 4 := by
    have hlim := (tendsto_rpow_mul_exp_neg_zero (d : ℝ) ha).const_mul C_box
    rw [mul_zero] at hlim; exact (hlim.congr fun t ↦ by ring).eventually_le_const (by norm_num)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1
    (hev1.and ((hev_box (by positivity : 0 < c₁ / 10)).and (hev_box (by positivity : 0 < c₂ / 20))))
  obtain ⟨N₁_min, hN₁_min⟩ := exists_nat_gt (max 1 R₀)
  refine ⟨η, hη_pos, max 1 N₁_min, le_max_left _ _,
    fun V hV N N₁ z φ M_φ r₀ W hz hN₁ hMr₀ hW hWN hφ hnobad x hx1 hx2 ↦ ?_⟩
  have hN₁1 : 1 ≤ N₁ := le_trans (le_max_left 1 N₁_min) hN₁
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by positivity
  obtain ⟨hσ_b, hdec1, hdec2⟩ := hR₀ (N₁ : ℝ) ((le_max_right 1 R₀).trans
    (hN₁_min.le.trans (by exact_mod_cast le_trans (le_max_right 1 N₁_min) hN₁)))
  rw [Real.rpow_natCast] at hdec1 hdec2
  have hσ_mul : (N₁ : ℝ) ^ σ₁ ≤ (c₁ / 10) * (N₁ : ℝ) := by
    rwa [← div_le_iff₀ hN₁_pos, ← Real.rpow_sub_one hN₁_pos.ne']
  set H := longRangeOp A V; set u := saResolvent H z φ; let U₀ : ℝ := |z.im|⁻¹ * ‖φ‖
  let Φ (k : Fin d → ℤ) : ℝ := Real.exp (η * max 0 (min (‖k‖ - r₀) (r₀ + 2 * W - ‖k‖)))
  let S_A := (latticeBox d N).filter fun k ↦ r₀ ≤ ‖k‖ ∧ ‖k‖ ≤ r₀ + 2 * W
  let M_sup : ℝ := if h : S_A.Nonempty then max U₀ (S_A.sup' h fun k ↦ Φ k * ‖u k‖) else U₀
  have hU₀_le_M : U₀ ≤ M_sup := by
    dsimp only [M_sup]; split_ifs with h <;> [exact le_max_left _ _; exact le_rfl]
  have hM_nonneg : 0 ≤ M_sup := (by positivity : 0 ≤ U₀).trans hU₀_le_M
  have hΦu_le_M (k : Fin d → ℤ) : Φ k * ‖u k‖ ≤ M_sup := by
    by_cases hk : r₀ ≤ ‖k‖ ∧ ‖k‖ ≤ r₀ + 2 * W
    · have hk_SA : k ∈ S_A :=
        Finset.mem_filter.2 ⟨mem_latticeBox_iff_norm_le.2 (hk.2.trans hWN), hk⟩
      dsimp only [M_sup]; rw [dite_eq_left_of_eq_true (eq_true ⟨k, hk_SA⟩)]
      exact (Finset.le_sup' (fun j ↦ Φ j * ‖u j‖) hk_SA).trans (le_max_right _ _)
    · have hmin_neg : min (‖k‖ - r₀) (r₀ + 2 * W - ‖k‖) ≤ 0 := by
        rcases not_and_or.1 hk with h1 | h2
        · exact (min_le_left _ _).trans (by linarith)
        · exact (min_le_right _ _).trans (by linarith)
      rw [show Φ k = 1 by simp [Φ, max_eq_left hmin_neg], one_mul]
      exact ((lp.norm_apply_le_norm (by norm_num) _ _).trans (((saResolvent H z).le_opNorm φ).trans
        (mul_le_mul_of_nonneg_right (norm_saResolvent_le (isSelfAdjoint_longRangeOp hA V) hz)
          (norm_nonneg _)))).trans hU₀_le_M
  have hstep (k : Fin d → ℤ) (hk : k ∈ S_A) : Φ k * ‖u k‖ ≤ (1 / 2) * M_sup := by
    obtain ⟨hk_box, hk1, hk2⟩ := Finset.mem_filter.1 hk
    have hQ_mem : latticeBox d N₁ ∈ centeredElementaryRegions d N₁ := by
      rw [centeredElementaryRegions_def]; split_ifs <;> simp
    have hSG : IsStronglyGoodRegion c₂ σ₁ H z N₁ ((latticeBox d N₁).image fun q ↦ k + q) := by
      by_contra hnot
      exact hnobad k hk1 hk2 (mem_badShiftFinset_iff.2 ⟨hk_box, latticeBox d N₁, hQ_mem, hnot⟩)
    exact poisson_site_bound hA hV hz hN₁1 hη_pos (min_le_left _ _) (min_le_right _ _) hσ_mul
      rfl hdec1 hdec2 hφ hM_nonneg (by linarith) hSG hΦu_le_M
  have hM_le_U₀ : M_sup ≤ U₀ := by
    dsimp only [M_sup]; split_ifs with h
    · refine max_le le_rfl (Finset.sup'_le h _ fun k hk ↦ ?_); by_contra hlt; push Not at hlt
      obtain ⟨k₀, hk₀, hmax⟩ := S_A.exists_mem_eq_sup' h (fun k ↦ Φ k * ‖u k‖)
      have hM_eq : M_sup = Φ k₀ * ‖u k₀‖ := by
        dsimp only [M_sup]; rw [dite_eq_left_of_eq_true (eq_true h),
          max_eq_right (hlt.le.trans (Finset.le_sup' (fun j ↦ Φ j * ‖u j‖) hk)), ← hmax]
      have hhalf := hstep k₀ hk₀; rw [← hM_eq] at hhalf
      have hMpos : 0 < M_sup := lt_of_le_of_lt (by positivity : 0 ≤ U₀) (hlt.trans_le
        ((Finset.le_sup' (fun j ↦ Φ j * ‖u j‖) hk).trans (hmax.le.trans (by rw [← hM_eq]))))
      linarith
    · exact le_rfl
  have hx_SA : x ∈ S_A :=
    Finset.mem_filter.2 ⟨mem_latticeBox_iff_norm_le.2 (by linarith), by linarith, by linarith⟩
  have hΦx : Real.exp (η * W / 2) ≤ Φ x := by
    dsimp only [Φ]; rw [Real.exp_le_exp]
    have hmin : W / 2 ≤ min (‖x‖ - r₀) (r₀ + 2 * W - ‖x‖) := le_min (by linarith) (by linarith)
    nlinarith [hmin, le_max_right (0 : ℝ) (min (‖x‖ - r₀) (r₀ + 2 * W - ‖x‖))]
  have h2 : Real.exp (η * W / 2) * ‖u x‖ ≤ U₀ := (mul_le_mul_of_nonneg_right hΦx
    (norm_nonneg _)).trans (((hstep x hx_SA).trans (mul_le_mul_of_nonneg_left hM_le_U₀
      (by norm_num))).trans (by linarith [show 0 ≤ U₀ by positivity]))
  calc ‖u x‖ = Real.exp (-η * W / 2) * (Real.exp (η * W / 2) * ‖u x‖) := by
        rw [← mul_assoc, ← Real.exp_add,
          show -η * W / 2 + η * W / 2 = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ U₀ * Real.exp (-η * W / 2) := by rw [mul_comm]; gcongr

private lemma hasSchurBound_cutoff_hopping {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {r₀ W : ℝ} (Λ_out : Set (Fin d → ℤ)) (B₁ : Finset (Fin d → ℤ))
    (hΛ : ∀ m ∈ Λ_out, r₀ + W < ‖m‖) (hB : ∀ n ∈ B₁, ‖n‖ < r₀ + W / 2)
    (K₁ : (Fin d → ℤ) → (Fin d → ℤ) → ℂ)
    (hK₁_in : ∀ m ∈ Λ_out, ∀ n ∈ B₁, ‖K₁ m n‖ ≤ ‖A m n‖)
    (hK₁_out : ∀ m n, ¬(m ∈ Λ_out ∧ n ∈ B₁) → K₁ m n = 0) : HasSchurBound K₁
      (C₁ * Real.exp (-(c₁ / 4) * W) * ∑' k : Fin d → ℤ, Real.exp (-(c₁ / 2) * ‖k‖)) := by
  classical
  obtain ⟨hC₁, hc₁, hdec, _⟩ := isLongRangeKernel_iff.1 hA
  let g (k : Fin d → ℤ) : ℝ := C₁ * Real.exp (-(c₁ / 4) * W) * Real.exp (-(c₁ / 2) * ‖k‖)
  have h1 : HasSchurBound K₁ (∑' k : Fin d → ℤ, g k) :=
    hasSchurBound_of_radial_le K₁
      ((summable_exp_neg_mul_norm (half_pos hc₁)).mul_left _) fun m n ↦ by
      by_cases h : m ∈ Λ_out ∧ n ∈ B₁
      · have hdist : W / 2 < ‖m - n‖ := by linarith [hΛ m h.1, hB n h.2, norm_sub_norm_le m n]
        have hexp : Real.exp (-c₁ * ‖m - n‖) = Real.exp (-(c₁ / 2) * ‖m - n‖) *
            Real.exp (-(c₁ / 2) * ‖m - n‖) := by rw [← Real.exp_add]; congr 1; ring
        calc ‖K₁ m n‖ ≤ ‖A m n‖ := hK₁_in m h.1 n h.2
          _ ≤ C₁ * Real.exp (-c₁ * ‖m - n‖) := hdec m n
          _ = C₁ * Real.exp (-(c₁ / 2) * ‖m - n‖) *
                Real.exp (-(c₁ / 2) * ‖m - n‖) := by rw [hexp]; ring
          _ ≤ g (m - n) := by
              dsimp only [g]; refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left ?_ hC₁.le) (Real.exp_pos _).le
              rw [Real.exp_le_exp]; nlinarith
      · rw [hK₁_out m n h, norm_zero]; dsimp only [g]; positivity
  convert h1 using 1; dsimp only [g]; rw [tsum_mul_left]

/-- **Potential-uniform resolvent `ℓ²`-tail bound from sublinear bad shifts**:
uniformly over all bounded potentials `V : (Fin d → ℤ) → ℝ`, if `#(badShiftFinset ...)` is at
most `N^(1-δ)` with `δ ≤ 1`, then for `φ` supported in `latticeBox d M_φ`, `N ≥ N_min`, and
`N₁_min ≤ N₁ ≤ N/8`, the tail `∑' m : {m // N < ‖m‖}, ‖(saResolvent (longRangeOp A V) z φ) m‖^2`
is bounded by `C * N^d * |z.im|^(-4) * exp (-c * N^δ) * ‖φ‖^2`. -/
theorem exists_resolvent_tail_bound_of_sublinear_badShift_uniform {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {c₂ σ₁ δ : ℝ} (hc₂ : 0 < c₂) (hσ₁0 : 0 < σ₁) (hσ₁1 : σ₁ < 1) (hδ1 : δ ≤ 1) (M_φ : ℕ) :
    ∃ c > 0, ∃ C > 0, ∃ N_min N₁_min : ℕ, 1 ≤ N_min ∧ 1 ≤ N₁_min ∧
      ∀ (V : (Fin d → ℤ) → ℝ), BddAbove (Set.range fun n ↦ |V n|) →
        ∀ (N N₁ : ℕ) (z : ℂ) (φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2),
          N_min ≤ N → N₁_min ≤ N₁ → N₁ ≤ N / 8 → z.im ≠ 0 →
          (∀ n, n ∉ latticeBox d M_φ → φ n = 0) →
          ((badShiftFinset c₂ σ₁ (longRangeOp A V) z N N₁).card : ℝ) ≤ (N : ℝ) ^ (1 - δ) →
          Summable (fun m : {m : Fin d → ℤ // (N : ℝ) < ‖m‖} ↦
            ‖(saResolvent (longRangeOp A V) z φ) m.1‖ ^ 2) ∧
          (∑' m : {m : Fin d → ℤ // (N : ℝ) < ‖m‖}, ‖(saResolvent (longRangeOp A V) z φ) m.1‖ ^ 2) ≤
            C * (N : ℝ) ^ d * |z.im| ^ (-4 : ℤ) * Real.exp (-c * (N : ℝ) ^ δ) * ‖φ‖ ^ 2 := by
  classical
  obtain ⟨hC₁, hc₁, _, _⟩ := isLongRangeKernel_iff.1 hA
  obtain ⟨η, hη_pos, N₁_min, hN₁_min_pos, hann⟩ := annulus_interior_sup_bound hA hc₂ hσ₁0 hσ₁1
  let c₀ : ℝ := min (c₁ / 4) (η / 2); let c : ℝ := c₀ / 16
  let S₁ : ℝ := ∑' k : Fin d → ℤ, Real.exp (-(c₁ / 2) * ‖k‖)
  have hS₁_sum := summable_exp_neg_mul_norm (d := d) (half_pos hc₁)
  let M_A : ℝ := C₁ * ∑' m : Fin d → ℤ, Real.exp (-c₁ * ‖m‖)
  have hM_A : 0 ≤ M_A := mul_nonneg hC₁.le (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
  let C : ℝ := 2 * ((C₁ * S₁) ^ 2 + M_A ^ 2 * (3 : ℝ) ^ d)
  have hC_pos : 0 < C := by
    have : 0 < C₁ * S₁ := mul_pos hC₁ (lt_of_lt_of_le (Real.exp_pos _)
      (hS₁_sum.le_tsum 0 fun _ _ ↦ (Real.exp_pos _).le))
    positivity
  refine ⟨c, by positivity, C, hC_pos, max 8 (8 * (M_φ + 1)), N₁_min, by omega, hN₁_min_pos,
    fun V hV N N₁ z φ hN hN₁ hN₁_le hz hφ hbad ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (by omega) hN
  set H := longRangeOp A V; set u := saResolvent H z φ; have hsum_all := summable_lp_norm_sq u
  refine ⟨hsum_all.subtype _, ?_⟩
  obtain ⟨r₀, W, hr₀_ge, hr₀W_le, hW_ge, hnobad⟩ := exists_badFree_radial_interval hδ1 H z hN1 hbad
  have hW_pos' : 0 < W := lt_of_lt_of_le (by positivity) hW_ge
  have hMr₀ : (M_φ : ℝ) + (N₁ : ℝ) < r₀ := by
    have h1 : (N₁ : ℝ) * 8 ≤ (N : ℝ) := by exact_mod_cast (by omega : N₁ * 8 ≤ N)
    have h2 : 8 * ((M_φ : ℝ) + 1) ≤ (N : ℝ) := by
      exact_mod_cast (le_trans (le_max_right 8 (8 * (M_φ + 1))) hN)
    linarith
  have hann_bd := hann V hV N N₁ z φ M_φ r₀ W hz hN₁ hMr₀ hW_pos'.le (by linarith) hφ hnobad
  let Λ_in : Set (Fin d → ℤ) := {x | ‖x‖ ≤ r₀ + W}; let Λ_out := Λ_inᶜ
  have hφ_out : ∀ x ∈ Λ_out, φ x = 0 := fun x hx ↦ hφ x fun hm ↦
    (lt_of_not_ge hx).not_ge ((mem_latticeBox_iff_norm_le.1 hm).trans (by linarith))
  have hpois := norm_latticeRestriction_saResolvent_longRangeOp_le hA hV hz Λ_out hφ_out
  let v := latticeSubspaceIncl Λ_outᶜ (latticeRestriction Λ_outᶜ u)
  let B₁ := (latticeBox d N).filter fun n ↦ ‖n‖ < r₀ + W / 2
  let B₂ := (latticeBox d N).filter fun n ↦ r₀ + W / 2 ≤ ‖n‖ ∧ ‖n‖ ≤ r₀ + W
  let v₁ := restrictToFinset u B₁; let v₂ := restrictToFinset u B₂
  have hv_eq : v = v₁ + v₂ := by
    ext n; rw [lp.coeFn_add, Pi.add_apply, restrictToFinset_apply, restrictToFinset_apply]
    have hloutc : Λ_outᶜ = Λ_in := compl_compl Λ_in
    by_cases hn : n ∈ Λ_in
    · have hv_n : v n = u n := by
        simp only [v]
        rw [latticeSubspaceIncl_apply_of_mem _ (hloutc.symm ▸ hn), latticeRestriction_apply]
      rw [hv_n]
      have hbox : n ∈ latticeBox d N := mem_latticeBox_iff_norm_le.2 (hn.trans (by linarith))
      have hb1 : n ∈ B₁ ↔ ‖n‖ < r₀ + W / 2 := by simp [B₁, hbox]
      have hb2 : n ∈ B₂ ↔ r₀ + W / 2 ≤ ‖n‖ := by simp [B₂, hbox, show ‖n‖ ≤ r₀ + W from hn]
      by_cases h1 : ‖n‖ < r₀ + W / 2
      · have h2 : n ∉ B₂ := fun h ↦ not_le_of_gt h1 (hb2.1 h); simp [hb1.2 h1, h2]
      · have h2 : n ∉ B₁ := fun h ↦ h1 (hb1.1 h); simp [h2, hb2.2 (le_of_not_gt h1)]
    · have hb1 : n ∉ B₁ := fun h ↦ hn (by change ‖n‖ ≤ r₀ + W; linarith [(Finset.mem_filter.1 h).2])
      have hb2 : n ∉ B₂ := fun h ↦ hn (Finset.mem_filter.1 h).2.2
      simp only [v, latticeSubspaceIncl_apply_of_notMem _ (fun h ↦ hn (hloutc ▸ h)),
        hb1, hb2, ↓reduceIte, add_zero]
  have hu_le : ‖u‖ ≤ |z.im|⁻¹ * ‖φ‖ := ((saResolvent H z).le_opNorm φ).trans
    (mul_le_mul_of_nonneg_right
      (norm_saResolvent_le (isSelfAdjoint_longRangeOp hA V) hz) (norm_nonneg _))
  have hv₁_norm : ‖v₁‖ ≤ |z.im|⁻¹ * ‖φ‖ := (norm_restrictToFinset_le u B₁).trans hu_le
  have hv₂_norm_sq :
      ‖v₂‖ ^ 2 ≤ (3 : ℝ) ^ d * (N : ℝ) ^ d * (|z.im|⁻¹ * ‖φ‖ * Real.exp (-η * W / 2)) ^ 2 := by
    have hcard_B₂ : (B₂.card : ℝ) ≤ (3 : ℝ) ^ d * (N : ℝ) ^ d :=
      (by exact_mod_cast Finset.card_filter_le _ _ :
        (B₂.card : ℝ) ≤ ((latticeBox d N).card : ℝ)).trans
        (card_latticeBox_le_three_pow hN1)
    rw [norm_sq_restrictToFinset]
    calc ∑ n ∈ B₂, ‖u n‖ ^ 2 ≤ ∑ _n ∈ B₂, (|z.im|⁻¹ * ‖φ‖ * Real.exp (-η * W / 2)) ^ 2 :=
          Finset.sum_le_sum fun n hn ↦ pow_le_pow_left₀ (norm_nonneg _)
            (hann_bd n (Finset.mem_filter.1 hn).2.1 (by linarith [(Finset.mem_filter.1 hn).2.2])) 2
      _ = (B₂.card : ℝ) * (|z.im|⁻¹ * ‖φ‖ * Real.exp (-η * W / 2)) ^ 2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard_B₂ (sq_nonneg _)
  let K₁ (m n : Fin d → ℤ) : ℂ := if m ∈ Λ_out ∧ n ∈ B₁ then A m n else 0
  have hK₁_schur : HasSchurBound K₁ (C₁ * Real.exp (-(c₁ / 4) * W) * S₁) := by
    simpa only [S₁] using hasSchurBound_cutoff_hopping hA Λ_out B₁
      (fun m hm ↦ lt_of_not_ge hm) (fun n hn ↦ (Finset.mem_filter.1 hn).2) K₁
      (fun m hm n hn ↦ by simp [K₁, hm, hn]) (fun m n h ↦ by simp [K₁, h])
  let R_out := latticeRestriction Λ_out
  have hpiece1 : ‖R_out (longRangeHoppingOp A v₁)‖ ≤
      C₁ * S₁ * Real.exp (-(c₁ / 4) * W) * (|z.im|⁻¹ * ‖φ‖) := by
    have heq : R_out (longRangeHoppingOp A v₁) = R_out (longRangeHoppingOp K₁ v₁) := by
      ext m; rw [latticeRestriction_apply, latticeRestriction_apply,
        longRangeHoppingOp_apply hA, longRangeHoppingOp_apply_of_hasSchurBound hK₁_schur]
      refine tsum_congr fun n ↦ ?_; dsimp only [K₁]
      by_cases hn : n ∈ B₁ <;> simp [m.2, hn, v₁, restrictToFinset_apply]
    rw [heq]
    refine ((R_out.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((longRangeHoppingOp K₁).le_opNorm v₁) (norm_nonneg _))).trans ?_
    refine (mul_le_mul (norm_latticeRestriction_le_one Λ_out)
      (mul_le_mul (norm_longRangeHoppingOp_le_of_hasSchurBound hK₁_schur) hv₁_norm
        (norm_nonneg _) (by positivity))
      (by positivity) zero_le_one).trans_eq (by ring)
  have hpiece2_sq : ‖R_out (longRangeHoppingOp A v₂)‖ ^ 2 ≤ M_A ^ 2 * (3 : ℝ) ^ d * (N : ℝ) ^ d *
      (|z.im|⁻¹ * ‖φ‖ * Real.exp (-η * W / 2)) ^ 2 := by
    have hnorm : ‖R_out (longRangeHoppingOp A v₂)‖ ≤ M_A * ‖v₂‖ :=
      (R_out.le_opNorm _).trans <| (mul_le_mul (norm_latticeRestriction_le_one Λ_out)
        ((longRangeHoppingOp A).le_opNorm v₂) (norm_nonneg _) zero_le_one).trans <| by
          rw [one_mul]; gcongr; exact norm_longRangeHoppingOp_le hA
    exact ((pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (mul_pow _ _ _)).trans
      ((mul_le_mul_of_nonneg_left hv₂_norm_sq (sq_nonneg _)).trans_eq (by ring))
  have hsum_out_le : (∑' m : {m : Fin d → ℤ // (N : ℝ) < ‖m‖}, ‖u m.1‖ ^ 2) ≤ ‖R_out u‖ ^ 2 := by
    have hts := tsum_lp_norm_sq (R_out u); simp only [R_out, latticeRestriction_apply] at hts
    rw [← hts]
    exact tsum_subtype_mono (s := {m : Fin d → ℤ | (N : ℝ) < ‖m‖}) (t := Λ_out) hsum_all
      (fun _ ↦ sq_nonneg _) fun m hm ↦ by
        change ¬ ‖m‖ ≤ r₀ + W; linarith [show (N : ℝ) < ‖m‖ from hm]
  have hcomb : ‖R_out (longRangeHoppingOp A v)‖ ^ 2 ≤
      2 * ‖R_out (longRangeHoppingOp A v₁)‖ ^ 2 + 2 * ‖R_out (longRangeHoppingOp A v₂)‖ ^ 2 := by
    rw [hv_eq, map_add, map_add]
    have htr := pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (R_out (longRangeHoppingOp A v₁)) (R_out (longRangeHoppingOp A v₂))) 2
    have hsq_diff :=
      sq_nonneg (‖R_out (longRangeHoppingOp A v₁)‖ - ‖R_out (longRangeHoppingOp A v₂)‖)
    linarith
  have hc₀0 : 0 ≤ c₀ := le_min (by positivity) (by positivity)
  have hW_c₀ : c * (N : ℝ) ^ δ ≤ c₀ * W :=
    (mul_le_mul_of_nonneg_left hW_ge hc₀0).trans_eq' (by dsimp only [c]; ring)
  have hexp_c1 : Real.exp (-(c₁ / 4) * W) ^ 2 ≤ Real.exp (-c * (N : ℝ) ^ δ) := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]; push_cast
    have h2 : c₀ * W ≤ (c₁ / 2) * W := mul_le_mul_of_nonneg_right
      (by dsimp only [c₀]; linarith [min_le_left (c₁ / 4) (η / 2)]) hW_pos'.le
    linarith [hW_c₀, h2]
  have hexp_eta : Real.exp (-η * W / 2) ^ 2 ≤ Real.exp (-c * (N : ℝ) ^ δ) := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]; push_cast
    have h2 : c₀ * W ≤ η * W := mul_le_mul_of_nonneg_right
      (by dsimp only [c₀]; linarith [min_le_right (c₁ / 4) (η / 2)]) hW_pos'.le
    linarith [hW_c₀, h2]
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast hN1)
  have hz4 : |z.im|⁻¹ ^ 2 * |z.im|⁻¹ ^ 2 = |z.im| ^ (-4 : ℤ) := by
    rw [← zpow_neg_one, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (abs_pos.2 hz).ne']; norm_num
  have hp1_sq : ‖R_out (longRangeHoppingOp A v₁)‖ ^ 2 ≤ (C₁ * S₁) ^ 2 * (N : ℝ) ^ d *
      Real.exp (-c * (N : ℝ) ^ δ) * (|z.im|⁻¹ ^ 2 * ‖φ‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hpiece1 2).trans ?_
    rw [show (C₁ * S₁ * Real.exp (-(c₁ / 4) * W) * (|z.im|⁻¹ * ‖φ‖)) ^ 2 =
      (C₁ * S₁) ^ 2 * 1 * Real.exp (-(c₁ / 4) * W) ^ 2 * (|z.im|⁻¹ ^ 2 * ‖φ‖ ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hN_ge_one (sq_nonneg _))
      hexp_c1 (sq_nonneg _) (by positivity)) (by positivity)
  have hp2_sq : ‖R_out (longRangeHoppingOp A v₂)‖ ^ 2 ≤ M_A ^ 2 * (3 : ℝ) ^ d * (N : ℝ) ^ d *
      Real.exp (-c * (N : ℝ) ^ δ) * (|z.im|⁻¹ ^ 2 * ‖φ‖ ^ 2) := by
    refine hpiece2_sq.trans ?_
    rw [show M_A ^ 2 * (3 : ℝ) ^ d * (N : ℝ) ^ d * (|z.im|⁻¹ * ‖φ‖ * Real.exp (-η * W / 2)) ^ 2 =
      M_A ^ 2 * (3 : ℝ) ^ d * (N : ℝ) ^ d * Real.exp (-η * W / 2) ^ 2 *
        (|z.im|⁻¹ ^ 2 * ‖φ‖ ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_eta (by positivity)) (by positivity)
  have hpois_sq : ‖R_out u‖ ^ 2 ≤ |z.im|⁻¹ ^ 2 * ‖R_out (longRangeHoppingOp A v)‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hpois 2
  refine hsum_out_le.trans <| (hpois_sq.trans (mul_le_mul_of_nonneg_left hcomb (sq_nonneg _))).trans
    ((mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hp1_sq zero_le_two)
      (mul_le_mul_of_nonneg_left hp2_sq zero_le_two)) (sq_nonneg _)).trans_eq ?_)
  rw [← hz4]; dsimp only [C]; ring

/-- **Resolvent `ℓ²`-tail bound from sublinear bad shifts**: if `#(badShiftFinset ...)` is at
most `N^(1-δ)` with `δ ≤ 1`, then for `φ` supported in `latticeBox d M_φ`, `N ≥ N_min`, and
`N₁_min ≤ N₁ ≤ N/8`, the tail `∑' m : {m // N < ‖m‖}, ‖(saResolvent (longRangeOp A V) z φ) m‖^2`
is bounded by `C * N^d * |z.im|^(-4) * exp (-c * N^δ) * ‖φ‖^2`. -/
theorem exists_resolvent_tail_bound_of_sublinear_badShift {d : ℕ} {C₁ c₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    {V : (Fin d → ℤ) → ℝ} (hV : BddAbove (Set.range fun n ↦ |V n|))
    {c₂ σ₁ δ : ℝ} (hc₂ : 0 < c₂) (hσ₁0 : 0 < σ₁) (hσ₁1 : σ₁ < 1) (hδ1 : δ ≤ 1) (M_φ : ℕ) :
    ∃ c > 0, ∃ C > 0, ∃ N_min N₁_min : ℕ, 1 ≤ N_min ∧ 1 ≤ N₁_min ∧
      ∀ (N N₁ : ℕ) (z : ℂ) (φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2),
        N_min ≤ N → N₁_min ≤ N₁ → N₁ ≤ N / 8 → z.im ≠ 0 →
        (∀ n, n ∉ latticeBox d M_φ → φ n = 0) →
        ((badShiftFinset c₂ σ₁ (longRangeOp A V) z N N₁).card : ℝ) ≤ (N : ℝ) ^ (1 - δ) →
        Summable (fun m : {m : Fin d → ℤ // (N : ℝ) < ‖m‖} ↦
          ‖(saResolvent (longRangeOp A V) z φ) m.1‖ ^ 2) ∧
        (∑' m : {m : Fin d → ℤ // (N : ℝ) < ‖m‖}, ‖(saResolvent (longRangeOp A V) z φ) m.1‖ ^ 2) ≤
          C * (N : ℝ) ^ d * |z.im| ^ (-4 : ℤ) * Real.exp (-c * (N : ℝ) ^ δ) * ‖φ‖ ^ 2 := by
  obtain ⟨c, hc, C, hC, N_min, N₁_min, hN_min, hN₁_min, h⟩ :=
    exists_resolvent_tail_bound_of_sublinear_badShift_uniform hA hc₂ hσ₁0 hσ₁1 hδ1 M_φ
  exact ⟨c, hc, C, hC, N_min, N₁_min, hN_min, hN₁_min, h V hV⟩

/-! ### 3. Riesz Rectangular Contour Representation of the Schrödinger Group -/

private lemma intervalIntegral_inv_add_mul_I (a b r : ℝ) (hr : r ≠ 0) :
    (∫ t : ℝ in a..b, ((r : ℂ) + (t : ℂ) * Complex.I)⁻¹) =
      ((Real.arctan (b / r) - Real.arctan (a / r) : ℝ) : ℂ) -
        Complex.I * (((Real.log (r ^ 2 + b ^ 2) - Real.log (r ^ 2 + a ^ 2)) / 2 : ℝ) : ℂ) := by
  have hpos (t : ℝ) : 0 < r ^ 2 + t ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr) (sq_nonneg t)
  have heq (t : ℝ) : ((r : ℂ) + (t : ℂ) * Complex.I)⁻¹ =
      ((r / (r ^ 2 + t ^ 2) : ℝ) : ℂ) - Complex.I * ((t / (r ^ 2 + t ^ 2) : ℝ) : ℂ) := by
    have h2 : ((r : ℂ) ^ 2 + (t : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (hpos t).ne'
    apply inv_eq_of_mul_eq_one_right; push_cast; field_simp [h2]
    rw [show ((r : ℂ) + t * Complex.I) * (r - t * Complex.I) =
      r ^ 2 - t ^ 2 * Complex.I ^ 2 by ring, Complex.I_sq]; ring
  have hc1 : Continuous fun t : ℝ ↦ ((r / (r ^ 2 + t ^ 2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      (continuous_const.div (continuous_const.add (continuous_pow 2)) fun t ↦ (hpos t).ne')
  have hc2 : Continuous fun t : ℝ ↦ Complex.I * ((t / (r ^ 2 + t ^ 2) : ℝ) : ℂ) :=
    continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.div (continuous_const.add (continuous_pow 2)) fun t ↦ (hpos t).ne'))
  simp_rw [heq]
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable a b) (hc2.intervalIntegrable a b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, integral_div_sq_add_sq, integral_id_div_sq_add_sq hr]

private lemma intervalIntegral_inv_sub_rect_eq {K ε x : ℝ} (hε : 0 < ε)
    (hx : x ∈ Set.Icc (-K + 1) (K - 1)) :
    (∫ u : ℝ in (-K)..K, (((u : ℂ) - (ε : ℂ) * Complex.I) - (x : ℂ))⁻¹) -
      (∫ u : ℝ in (-K)..K, (((u : ℂ) + (ε : ℂ) * Complex.I) - (x : ℂ))⁻¹) +
      Complex.I * (∫ y : ℝ in (-ε)..ε, (((K : ℂ) + (y : ℂ) * Complex.I) - (x : ℂ))⁻¹) -
      Complex.I * (∫ y : ℝ in (-ε)..ε, (((-K : ℂ) + (y : ℂ) * Complex.I) - (x : ℂ))⁻¹) =
      2 * (Real.pi : ℂ) * Complex.I := by
  let a : ℝ := K + x; let b : ℝ := K - x
  have ha : 0 < a := by dsimp [a]; linarith [hx.1]
  have hb : 0 < b := by dsimp [b]; linarith [hx.2]
  have hhor (s : ℝ) (hs : s ≠ 0) :
      Continuous fun u : ℝ ↦ (((u : ℂ) + (s : ℂ) * Complex.I) - (x : ℂ))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun u h ↦ by have := congrArg Complex.im h; simp [hs] at this
  have hbot_top : (∫ u : ℝ in (-K)..K, (((u : ℂ) - (ε : ℂ) * Complex.I) - (x : ℂ))⁻¹) -
      (∫ u : ℝ in (-K)..K, (((u : ℂ) + (ε : ℂ) * Complex.I) - (x : ℂ))⁻¹) =
      2 * Complex.I * ((Real.arctan (b / ε) + Real.arctan (a / ε) : ℝ) : ℂ) := by
    have hbot : Continuous fun u : ℝ ↦ (((u : ℂ) - (ε : ℂ) * Complex.I) - (x : ℂ))⁻¹ := by
      convert hhor (-ε) (neg_ne_zero.2 hε.ne') using 2; push_cast; ring
    rw [← intervalIntegral.integral_sub (hbot.intervalIntegrable (-K) K)
      ((hhor ε hε.ne').intervalIntegrable (-K) K)]
    have heq (u : ℝ) : (((u : ℂ) - (ε : ℂ) * Complex.I) - (x : ℂ))⁻¹ -
        (((u : ℂ) + (ε : ℂ) * Complex.I) - (x : ℂ))⁻¹ =
        (2 * Complex.I) * ((ε / (ε ^ 2 + (u - x) ^ 2) : ℝ) : ℂ) := by
      have hne1 : ((u : ℂ) - (ε : ℂ) * Complex.I) - (x : ℂ) ≠ 0 :=
        fun h ↦ by have := congrArg Complex.im h; simp [hε.ne'] at this
      have hne2 : ((u : ℂ) + (ε : ℂ) * Complex.I) - (x : ℂ) ≠ 0 :=
        fun h ↦ by have := congrArg Complex.im h; simp [hε.ne'] at this
      have hden : ((ε ^ 2 + (u - x) ^ 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hε.ne') (sq_nonneg _)).ne'
      rw [inv_sub_inv hne1 hne2]; push_cast
      rw [show ((u : ℂ) - ε * Complex.I - x) * ((u : ℂ) + ε * Complex.I - x) =
          (ε : ℂ) ^ 2 + ((u : ℂ) - x) ^ 2 by
        rw [show ((u : ℂ) - ε * Complex.I - x) * ((u : ℂ) + ε * Complex.I - x) =
          ((u : ℂ) - x) ^ 2 - (ε : ℂ) ^ 2 * Complex.I ^ 2 by ring, Complex.I_sq]; ring]
      field_simp [hden]; ring
    simp_rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ ε / (ε ^ 2 + t ^ 2)) x,
      integral_div_sq_add_sq]
    rw [show -K - x = -a by dsimp [a]; ring, show K - x = b from rfl, neg_div, Real.arctan_neg,
      sub_neg_eq_add]
  have hright : (∫ y : ℝ in (-ε)..ε, (((K : ℂ) + (y : ℂ) * Complex.I) - (x : ℂ))⁻¹) =
      ((2 * Real.arctan (ε / b) : ℝ) : ℂ) := by
    simp_rw [show ∀ y : ℝ, (((K : ℂ) + (y : ℂ) * Complex.I) - (x : ℂ))⁻¹ =
      ((b : ℂ) + (y : ℂ) * Complex.I)⁻¹ from fun y ↦ by dsimp [b]; push_cast; ring_nf,
      intervalIntegral_inv_add_mul_I (-ε) ε b hb.ne', neg_sq, sub_self, zero_div,
      Complex.ofReal_zero, mul_zero, sub_zero, neg_div, Real.arctan_neg, sub_neg_eq_add, ← two_mul]
  have hleft : (∫ y : ℝ in (-ε)..ε, (((-K : ℂ) + (y : ℂ) * Complex.I) - (x : ℂ))⁻¹) =
      ((-2 * Real.arctan (ε / a) : ℝ) : ℂ) := by
    simp_rw [show ∀ y : ℝ, (((-K : ℂ) + (y : ℂ) * Complex.I) - (x : ℂ))⁻¹ =
        (((-a : ℝ) : ℂ) + (y : ℂ) * Complex.I)⁻¹ from
      fun y ↦ by congr 1; dsimp [a]; push_cast; ring,
      intervalIntegral_inv_add_mul_I (-ε) ε (-a) (neg_ne_zero.2 ha.ne'), neg_sq, sub_self,
      zero_div, Complex.ofReal_zero, mul_zero, sub_zero, neg_div, div_neg, neg_neg,
      Real.arctan_neg]
    push_cast; ring
  have hpi {c : ℝ} (hc : 0 < c) : Real.arctan (c / ε) + Real.arctan (ε / c) = Real.pi / 2 := by
    rw [show ε / c = (c / ε)⁻¹ by rw [inv_div], Real.arctan_inv_of_pos (div_pos hc hε)]; ring
  rw [hbot_top, hright, hleft]
  calc _ = 2 * Complex.I * (((Real.arctan (a / ε) + Real.arctan (ε / a) : ℝ) : ℂ) +
          ((Real.arctan (b / ε) + Real.arctan (ε / b) : ℝ) : ℂ)) := by push_cast; ring
    _ = 2 * (Real.pi : ℂ) * Complex.I := by rw [hpi ha, hpi hb]; push_cast; ring

private lemma cauchy_integral_rect_exp {K ε T x : ℝ} (hε : 0 < ε)
    (hx : x ∈ Set.Icc (-K + 1) (K - 1)) :
    let eT (z : ℂ) : ℂ := Complex.exp (-Complex.I * (T : ℂ) * z)
    (-(2 * (Real.pi : ℂ) * Complex.I)⁻¹) *
      ((∫ u : ℝ in (-K)..K,
          eT ((u : ℂ) - (ε : ℂ) * Complex.I) * ((x : ℂ) - ((u : ℂ) - (ε : ℂ) * Complex.I))⁻¹) -
        (∫ u : ℝ in (-K)..K,
          eT ((u : ℂ) + (ε : ℂ) * Complex.I) * ((x : ℂ) - ((u : ℂ) + (ε : ℂ) * Complex.I))⁻¹) +
        Complex.I * (∫ y : ℝ in (-ε)..ε,
          eT ((K : ℂ) + (y : ℂ) * Complex.I) * ((x : ℂ) - ((K : ℂ) + (y : ℂ) * Complex.I))⁻¹) -
        Complex.I * (∫ y : ℝ in (-ε)..ε, eT ((-K : ℂ) + (y : ℂ) * Complex.I) *
          ((x : ℂ) - ((-K : ℂ) + (y : ℂ) * Complex.I))⁻¹)) =
      eT (x : ℂ) := by
  intro f
  have hf_diff : Differentiable ℂ f :=
    Complex.differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id)
  let F : ℂ → ℂ := dslope f (x : ℂ)
  let z₀ : ℂ := (-K : ℂ) - (ε : ℂ) * Complex.I; let w₀ : ℂ := (K : ℂ) + (ε : ℂ) * Complex.I
  have hFc : ContinuousOn F ([[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]]) :=
    ((continuousOn_dslope Filter.univ_mem).2
      ⟨hf_diff.continuous.continuousOn, hf_diff.differentiableAt⟩).mono (Set.subset_univ _)
  have hFd : ∀ z ∈ (Ioo (min z₀.re w₀.re) (max z₀.re w₀.re) ×ℂ
      Ioo (min z₀.im w₀.im) (max z₀.im w₀.im)) \ {(x : ℂ)}, DifferentiableAt ℂ F z :=
    fun z hz ↦ (differentiableAt_dslope_of_ne (fun h ↦ hz.2 (by simpa using h))).2
      hf_diff.differentiableAt
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    F z₀ w₀ {(x : ℂ)} (Set.countable_singleton _) hFc hFd
  simp only [show z₀.re = -K by simp [z₀], show z₀.im = -ε by simp [z₀],
    show w₀.re = K by simp [w₀], show w₀.im = ε by simp [w₀],
    smul_eq_mul, Complex.ofReal_neg] at hrect
  have hside (γ : ℝ → ℂ) (hγc : Continuous γ) (hγ_ne : ∀ t, γ t ≠ (x : ℂ)) (a b : ℝ) :
      (∫ t in a..b, F (γ t)) = (∫ t in a..b, f (γ t) * (γ t - (x : ℂ))⁻¹) -
        f (x : ℂ) * (∫ t in a..b, (γ t - (x : ℂ))⁻¹) := by
    have hinv := (hγc.sub continuous_const).inv₀ fun t ↦ sub_ne_zero.2 (hγ_ne t)
    simp_rw [show ∀ t : ℝ, F (γ t) = f (γ t) * (γ t - (x : ℂ))⁻¹ - f (x : ℂ) * (γ t - (x : ℂ))⁻¹
      from fun t ↦ by simp only [F, dslope_of_ne _ (hγ_ne t), slope_def_module, smul_eq_mul]; ring]
    rw [intervalIntegral.integral_sub (f := fun t : ℝ ↦ f (γ t) * (γ t - (x : ℂ))⁻¹)
        (g := fun t : ℝ ↦ f (x : ℂ) * (γ t - (x : ℂ))⁻¹)
        ((hf_diff.continuous.comp hγc).mul hinv |>.intervalIntegrable a b)
        ((continuous_const.mul hinv).intervalIntegrable a b), intervalIntegral.integral_const_mul]
  rw [show (∫ u : ℝ in (-K)..K, F ((u : ℂ) + -(ε : ℂ) * Complex.I)) =
      (∫ u : ℝ in (-K)..K, F ((u : ℂ) - (ε : ℂ) * Complex.I)) from by
        congr 1; ext u; rw [neg_mul, sub_eq_add_neg],
    hside (fun u ↦ (u : ℂ) - (ε : ℂ) * Complex.I) (by fun_prop)
      (fun u h ↦ by have := congrArg Complex.im h; simp [hε.ne'] at this) (-K) K,
    hside (fun u ↦ (u : ℂ) + (ε : ℂ) * Complex.I) (by fun_prop)
      (fun u h ↦ by have := congrArg Complex.im h; simp [hε.ne'] at this) (-K) K,
    hside (fun y ↦ (K : ℂ) + (y : ℂ) * Complex.I) (by fun_prop)
      (fun y h ↦ by have := congrArg Complex.re h; simp at this; linarith [hx.2]) (-ε) ε,
    hside (fun y ↦ (-K : ℂ) + (y : ℂ) * Complex.I) (by fun_prop)
      (fun y h ↦ by have := congrArg Complex.re h; simp at this; linarith [hx.1]) (-ε) ε] at hrect
  have hpos_rect :
      (∫ u : ℝ in (-K)..K,
          f ((u : ℂ) - (ε : ℂ) * Complex.I) * (((u : ℂ) - (ε : ℂ) * Complex.I) - (x : ℂ))⁻¹) -
        (∫ u : ℝ in (-K)..K,
          f ((u : ℂ) + (ε : ℂ) * Complex.I) * (((u : ℂ) + (ε : ℂ) * Complex.I) - (x : ℂ))⁻¹) +
        Complex.I * (∫ y : ℝ in (-ε)..ε,
          f ((K : ℂ) + (y : ℂ) * Complex.I) * (((K : ℂ) + (y : ℂ) * Complex.I) - (x : ℂ))⁻¹) -
        Complex.I * (∫ y : ℝ in (-ε)..ε, f ((-K : ℂ) + (y : ℂ) * Complex.I) *
          (((-K : ℂ) + (y : ℂ) * Complex.I) - (x : ℂ))⁻¹) =
        2 * (Real.pi : ℂ) * Complex.I * f (x : ℂ) := by
    linear_combination hrect + f (x : ℂ) * intervalIntegral_inv_sub_rect_eq hε hx
  have hflip (γ : ℝ → ℂ) (a b : ℝ) : (∫ t : ℝ in a..b, f (γ t) * ((x : ℂ) - γ t)⁻¹) =
      -(∫ t : ℝ in a..b, f (γ t) * (γ t - (x : ℂ))⁻¹) := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext t; rw [← neg_sub (γ t) _, inv_neg, mul_neg]
  rw [hflip _ (-K) K, hflip _ (-K) K, hflip _ (-ε) ε, hflip _ (-ε) ε,
    show -_ - -_ + Complex.I * -_ - Complex.I * -_ = -(2 * (Real.pi : ℂ) * Complex.I * f (x : ℂ))
      by linear_combination -hpos_rect]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp [mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) Complex.I_ne_zero]

/-- Norm continuity of `t ↦ saResolvent H (γ t)` along a continuous path avoiding `spectrum ℂ H`. -/
theorem continuous_saResolvent_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (H : E →L[ℂ] E) {γ : ℝ → ℂ}
    (hγc : Continuous γ) (hγ_not : ∀ t : ℝ, γ t ∉ spectrum ℂ H) :
    Continuous fun t : ℝ ↦ saResolvent H (γ t) := by
  rw [continuous_iff_continuousAt]; intro t; obtain ⟨u, hu⟩ := spectrum.notMem_iff.1 (hγ_not t)
  have hca : ContinuousAt (fun s : ℝ ↦ algebraMap ℂ (E →L[ℂ] E) (γ s) - H) t := by
    have ha : Continuous fun s : ℝ ↦ (γ s) • ContinuousLinearMap.id ℂ E - H :=
      (hγc.smul continuous_const).sub continuous_const
    simpa only [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def] using ha.continuousAt
  exact ((hu ▸ NormedRing.inverse_continuousAt u).tendsto.comp hca.tendsto).neg

/-- **Riesz rectangular contour representation (operator level)**: for any bounded self-adjoint
operator `H` with `spectrum ℂ H ⊆ Complex.ofReal '' Set.Icc (-K + 1) (K - 1)` (`K > 0`), any
`T : ℝ`, and any `ε > 0`, `H.schrodingerGroup hH T` equals the `-(2πi)⁻¹`-weighted boundary
integral of `exp (-i T z) • saResolvent H z` around `[-K, K] × [-ε, ε]`. -/
theorem schrodingerGroup_eq_rieszContour_op {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε)
    (hspec : spectrum ℂ H ⊆ Complex.ofReal '' Set.Icc (-K + 1) (K - 1)) (T : ℝ) :
    H.schrodingerGroup hH T = (-(2 * (Real.pi : ℂ) * Complex.I)⁻¹) •
      ((∫ u : ℝ in (-K)..K, Complex.exp (-Complex.I * (T : ℂ) * ((u : ℂ) - (ε : ℂ) * Complex.I)) •
          saResolvent H ((u : ℂ) - (ε : ℂ) * Complex.I)) -
        (∫ u : ℝ in (-K)..K, Complex.exp (-Complex.I * (T : ℂ) * ((u : ℂ) + (ε : ℂ) * Complex.I)) •
          saResolvent H ((u : ℂ) + (ε : ℂ) * Complex.I)) +
        Complex.I • (∫ y : ℝ in (-ε)..ε,
          Complex.exp (-Complex.I * (T : ℂ) * ((K : ℂ) + (y : ℂ) * Complex.I)) •
            saResolvent H ((K : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y : ℝ in (-ε)..ε,
          Complex.exp (-Complex.I * (T : ℂ) * ((-K : ℂ) + (y : ℂ) * Complex.I)) •
            saResolvent H ((-K : ℂ) + (y : ℂ) * Complex.I))) := by
  have := hH.isStarNormal; let L : C(spectrum ℂ H, ℂ) →L[ℂ] (E →L[ℂ] E) := cfcL hH.isStarNormal
  let mkSide (γ : ℝ → ℂ) (hγ : ∀ t, γ t ∉ spectrum ℂ H) : ℝ → C(spectrum ℂ H, ℂ) :=
    fun t ↦ ⟨fun w ↦ Complex.exp (-Complex.I * (T : ℂ) * γ t) * (w.1 - γ t)⁻¹,
      continuous_const.mul ((continuous_subtype_val.sub continuous_const).inv₀
        fun w h ↦ hγ t ((by simpa using sub_eq_zero.1 h : w.1 = γ t) ▸ w.2))⟩
  have hside_c (γ : ℝ → ℂ) (hγc : Continuous γ) (hγ : ∀ t, γ t ∉ spectrum ℂ H) :
      Continuous (mkSide γ hγ) := ContinuousMap.continuous_of_continuous_uncurry _ <|
    (Complex.continuous_exp.comp (continuous_const.mul (hγc.comp continuous_fst))).mul
      (Continuous.inv₀ ((continuous_subtype_val.comp continuous_snd).sub (hγc.comp continuous_fst))
        fun ⟨t, w⟩ h ↦ hγ t ((by simpa using sub_eq_zero.1 h : w.1 = γ t) ▸ w.2))
  have hL_side (γ : ℝ → ℂ) (hγc : Continuous γ) (hγ : ∀ t, γ t ∉ spectrum ℂ H) (a b : ℝ) :
      L (∫ t in a..b, mkSide γ hγ t) =
        ∫ t in a..b, Complex.exp (-Complex.I * (T : ℂ) * γ t) • saResolvent H (γ t) := by
    rw [← L.intervalIntegral_comp_comm ((hside_c γ hγc hγ).intervalIntegrable a b)]; congr 1; ext1 t
    have hinv : ContinuousOn (fun w : ℂ ↦ (w - γ t)⁻¹) (spectrum ℂ H) :=
      (continuousOn_id.sub continuousOn_const).inv₀
        fun w hw h0 ↦ hγ t (sub_eq_zero.1 (by simpa using h0) ▸ hw)
    have hcont : ContinuousOn (fun w : ℂ ↦ Complex.exp (-Complex.I * (T : ℂ) * γ t) *
        (w - γ t)⁻¹) (spectrum ℂ H) := continuousOn_const.mul hinv
    rw [cfcL_apply, show mkSide γ hγ t = ⟨(spectrum ℂ H).domRestrict
        (fun w ↦ Complex.exp (-Complex.I * (T : ℂ) * γ t) * (w - γ t)⁻¹), hcont.domRestrict⟩ from
        ContinuousMap.ext fun _ ↦ rfl, ← cfc_apply _ H hH.isStarNormal hcont, cfc_const_mul
        (Complex.exp (-Complex.I * (T : ℂ) * γ t)) (fun w : ℂ ↦ (w - γ t)⁻¹) H hinv,
      saResolvent_eq_cfc_of_notMem_spectrum hH (hγ t)]
  have hb_not (u : ℝ) : (u : ℂ) - (ε : ℂ) * Complex.I ∉ spectrum ℂ H :=
    notMem_spectrum_of_im_ne_zero hH (by simp [hε.ne'])
  have ht_not (u : ℝ) : (u : ℂ) + (ε : ℂ) * Complex.I ∉ spectrum ℂ H :=
    notMem_spectrum_of_im_ne_zero hH (by simp [hε.ne'])
  have hr_not (y : ℝ) : (K : ℂ) + (y : ℂ) * Complex.I ∉ spectrum ℂ H :=
    (notMem_spectrum_and_norm_saResolvent_le_one_of_re_ge hH hspec (by simp [abs_of_pos hK])).1
  have hl_not (y : ℝ) : (-K : ℂ) + (y : ℂ) * Complex.I ∉ spectrum ℂ H :=
    (notMem_spectrum_and_norm_saResolvent_le_one_of_re_ge hH hspec (by simp [abs_of_pos hK])).1
  let gb := mkSide (fun u : ℝ ↦ (u : ℂ) - (ε : ℂ) * Complex.I) hb_not
  let gt := mkSide (fun u : ℝ ↦ (u : ℂ) + (ε : ℂ) * Complex.I) ht_not
  let gr := mkSide (fun y : ℝ ↦ (K : ℂ) + (y : ℂ) * Complex.I) hr_not
  let gl := mkSide (fun y : ℝ ↦ (-K : ℂ) + (y : ℂ) * Complex.I) hl_not
  let G : C(spectrum ℂ H, ℂ) := (-(2 * (Real.pi : ℂ) * Complex.I)⁻¹) •
    ((∫ u : ℝ in (-K)..K, gb u) - (∫ u : ℝ in (-K)..K, gt u) + Complex.I •
      (∫ y : ℝ in (-ε)..ε, gr y) - Complex.I • (∫ y : ℝ in (-ε)..ε, gl y))
  have hG_eq : G = ⟨fun w ↦ Complex.exp (-Complex.I * (T : ℂ) * w.1),
      Complex.continuous_exp.comp (continuous_const.mul continuous_subtype_val)⟩ := by
    ext w; obtain ⟨x, hx, hwx⟩ := hspec w.2
    have hev (g : ℝ → C(spectrum ℂ H, ℂ)) {a b : ℝ} (hg : IntervalIntegrable g volume a b) :
        (∫ t in a..b, g t) w = ∫ t in a..b, g t w :=
      ((ContinuousMap.evalCLM ℂ w).intervalIntegral_comp_comm hg).symm
    change (-(2 * (Real.pi : ℂ) * Complex.I)⁻¹) * ((∫ u : ℝ in (-K)..K, gb u) w -
      (∫ u : ℝ in (-K)..K, gt u) w + Complex.I * (∫ y : ℝ in (-ε)..ε, gr y) w -
      Complex.I * (∫ y : ℝ in (-ε)..ε, gl y) w) = Complex.exp (-Complex.I * (T : ℂ) * w.1)
    rw [hev gb ((hside_c _ (by fun_prop) hb_not).intervalIntegrable (-K) K),
      hev gt ((hside_c _ (by fun_prop) ht_not).intervalIntegrable (-K) K),
      hev gr ((hside_c _ (by fun_prop) hr_not).intervalIntegrable (-ε) ε),
      hev gl ((hside_c _ (by fun_prop) hl_not).intervalIntegrable (-ε) ε)]
    dsimp only [gb, gt, gr, gl, mkSide]; simp only [ContinuousMap.coe_mk, ← hwx]
    exact cauchy_integral_rect_exp hε hx
  have hschrod : H.schrodingerGroup hH T = L ⟨fun w ↦ Complex.exp (-Complex.I * (T : ℂ) * w.1),
      Complex.continuous_exp.comp (continuous_const.mul continuous_subtype_val)⟩ := by
    have hcont : ContinuousOn (fun w : ℂ ↦ Complex.exp (-Complex.I * (T : ℂ) * w)) (spectrum ℂ H) :=
      (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    rw [H.schrodingerGroup_eq_exp hH T, ← CFC.complex_exp_eq_normedSpace_exp, ← cfc_comp_const_mul
        (-Complex.I * (T : ℂ)) Complex.exp H Complex.continuous_exp.continuousOn,
      cfc_apply _ H hH.isStarNormal hcont, show (⟨fun w ↦ Complex.exp (-Complex.I * (T : ℂ) * w.1),
        Complex.continuous_exp.comp (continuous_const.mul continuous_subtype_val)⟩ :
          C(spectrum ℂ H, ℂ)) = ⟨_, hcont.domRestrict⟩ from ContinuousMap.ext fun _ ↦ rfl]
    simp only [L, cfcL_apply]
  rw [hschrod, ← hG_eq]; simp only [G, map_smul, map_sub, map_add]
  rw [hL_side _ (by fun_prop) hb_not, hL_side _ (by fun_prop) ht_not,
    hL_side _ (by fun_prop) hr_not, hL_side _ (by fun_prop) hl_not]

/-- **Riesz rectangular contour representation (coordinate level)** on `ℓ²(ℤ^d; ℂ)`. -/
theorem schrodingerGroup_eq_rieszContour {d : ℕ}
    (H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (hH : IsSelfAdjoint H) {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε)
    (hspec : spectrum ℂ H ⊆ Complex.ofReal '' Set.Icc (-K + 1) (K - 1))
    (T : ℝ) (φ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (m : Fin d → ℤ) :
    (H.schrodingerGroup hH T φ) m = (-(2 * (Real.pi : ℂ) * Complex.I)⁻¹) *
      ((∫ u : ℝ in (-K)..K, Complex.exp (-Complex.I * (T : ℂ) * ((u : ℂ) - (ε : ℂ) * Complex.I)) *
          (saResolvent H ((u : ℂ) - (ε : ℂ) * Complex.I) φ) m) -
        (∫ u : ℝ in (-K)..K, Complex.exp (-Complex.I * (T : ℂ) * ((u : ℂ) + (ε : ℂ) * Complex.I)) *
          (saResolvent H ((u : ℂ) + (ε : ℂ) * Complex.I) φ) m) +
        Complex.I * (∫ y : ℝ in (-ε)..ε,
          Complex.exp (-Complex.I * (T : ℂ) * ((K : ℂ) + (y : ℂ) * Complex.I)) *
          (saResolvent H ((K : ℂ) + (y : ℂ) * Complex.I) φ) m) -
        Complex.I * (∫ y : ℝ in (-ε)..ε,
          Complex.exp (-Complex.I * (T : ℂ) * ((-K : ℂ) + (y : ℂ) * Complex.I)) *
          (saResolvent H ((-K : ℂ) + (y : ℂ) * Complex.I) φ) m)) := by
  let L := (lp.evalCLM ℂ (fun _ : Fin d → ℤ ↦ ℂ) 2 m).comp (ContinuousLinearMap.apply ℂ _ φ)
  have hcomm {γ : ℝ → ℂ} (hγc : Continuous γ) (hγ : ∀ t, γ t ∉ spectrum ℂ H) (a b : ℝ) :
      L (∫ t in a..b, Complex.exp (-Complex.I * (T : ℂ) * γ t) • saResolvent H (γ t)) =
        ∫ t in a..b, L (Complex.exp (-Complex.I * (T : ℂ) * γ t) • saResolvent H (γ t)) :=
    (L.intervalIntegral_comp_comm (((Complex.continuous_exp.comp
      (continuous_const.mul hγc)).smul
        (continuous_saResolvent_comp H hγc hγ)).intervalIntegrable a b)).symm
  have hop := congrArg L (schrodingerGroup_eq_rieszContour_op H hH hK hε hspec T)
  rw [map_smul, map_sub, map_add, map_sub, map_smul, map_smul] at hop
  erw [hcomm (by fun_prop) (fun _ ↦ notMem_spectrum_of_im_ne_zero hH (by simp [hε.ne'])) (-K) K,
    hcomm (by fun_prop) (fun _ ↦ notMem_spectrum_of_im_ne_zero hH (by simp [hε.ne'])) (-K) K,
    hcomm (by fun_prop) (fun _ ↦ (notMem_spectrum_and_norm_saResolvent_le_one_of_re_ge hH hspec
      (by simp [abs_of_pos hK])).1) (-ε) ε,
    hcomm (by fun_prop) (fun _ ↦ (notMem_spectrum_and_norm_saResolvent_le_one_of_re_ge hH hspec
      (by simp [abs_of_pos hK])).1) (-ε) ε] at hop
  simpa only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    lp.evalCLM_apply, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] using hop

/-! ### 4. Non-Vacuity Witnesses -/

/-- Witness: for `H = longRangeOp 0 0 = 0`, `K = 2`, `ε = 1`, `T = 1`, and
`φ = lp.single 2 (fun _ ↦ 1) 1`, the spectral enclosure holds and `schrodingerGroup_eq_rieszContour`
evaluates both sides to `1` at `m = (fun _ ↦ 1)`. -/
theorem schrodingerGroup_rieszContour_witness_zero (d : ℕ) :
    let H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
      longRangeOp (fun _ _ ↦ (0 : ℂ)) (fun _ ↦ 0)
    spectrum ℂ H ⊆ Complex.ofReal '' Set.Icc (-2 + 1) (2 - 1) ∧
      ((H.schrodingerGroup (isSelfAdjoint_longRangeOp (isLongRangeKernel_zero d) (fun _ ↦ 0)) 1
        (lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 (fun _ ↦ 1) 1)) (fun _ ↦ 1) = 1) := by
  intro H
  have hHop : H = 0 := by
    ext u n; rw [longRangeOp_apply (isLongRangeKernel_zero d) ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩]; simp
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · have hz0 : z = 0 := by
      by_contra hne
      exact (spectrum.notMem_iff.2 ⟨⟨z • ContinuousLinearMap.id ℂ _,
        z⁻¹ • ContinuousLinearMap.id ℂ _, by ext; simp [hne], by ext; simp [hne]⟩, by
        rw [hHop, sub_zero, Algebra.algebraMap_eq_smul_one]
        change z • ContinuousLinearMap.id ℂ _ = z • 1; rw [ContinuousLinearMap.one_def]⟩) hz
    exact ⟨0, ⟨by norm_num, by norm_num⟩, by simp [hz0]⟩
  · rw [ContinuousLinearMap.schrodingerGroup_eq_exp, hHop, smul_zero, NormedSpace.exp_zero,
      one_apply_eq_self, lp.single_apply_self]

/-- Witness: for `H = 0` and `z = Complex.I`, `badShiftFinset 1 1 H Complex.I N 10 = ∅` for every
`N : ℕ`, showing the sublinear bad-shift hypothesis of `exists_badFree_radial_interval` and
`exists_resolvent_tail_bound_of_sublinear_badShift` is non-vacuous on the `[Nontrivial]` space
`lp (fun _ : Fin d → ℤ ↦ ℂ) 2`. -/
theorem badShiftFinset_zero_im_one_empty (d N : ℕ) :
    badShiftFinset 1 1
      (0 : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2) Complex.I N 10 =
      ∅ := by
  classical
  ext n; simp only [mem_badShiftFinset_iff, Finset.notMem_empty, iff_false, not_and, not_exists]
  intro _ Q _ hnot; apply hnot; rw [isStronglyGoodRegion_iff]; refine ⟨?_, fun x hx y hy hd ↦ ?_⟩
  · refine (norm_greenOp_le (IsSelfAdjoint.zero _) _ (by simp)).trans ?_
    simpa only [Complex.I_im, abs_one, inv_one] using Real.one_le_exp (by positivity)
  · have hne : x ≠ y := fun h ↦ by rw [h, sub_self, norm_zero] at hd; norm_num at hd
    let ΛS : Set (Fin d → ℤ) := ((Q.image fun q ↦ n + q : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))
    have hR0 : restrictedOp (0 : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] _) ΛS = 0 := by
      ext u k; rw [restrictedOp_apply]; simp
    have hx' : x ∈ ΛS := Finset.mem_coe.2 hx; have hy' : y ∈ ΛS := Finset.mem_coe.2 hy
    have hsa : saResolvent (0 : lp (fun _ : ΛS ↦ ℂ) 2 →L[ℂ] _) Complex.I
        (lp.single (E := fun _ : ΛS ↦ ℂ) 2 ⟨y, hy'⟩ (1 : ℂ)) =
          Complex.I • lp.single (E := fun _ : ΛS ↦ ℂ) 2 ⟨y, hy'⟩ 1 := by
      simpa [sub_apply, zero_apply, zero_sub, smul_smul] using
        saResolvent_sub_apply (IsSelfAdjoint.zero _) (by simp : Complex.I.im ≠ 0)
          (Complex.I • lp.single (E := fun _ : ΛS ↦ ℂ) 2 ⟨y, hy'⟩ (1 : ℂ))
    rw [greenEntry_apply_of_mem _ _ hx' hy', greenOp_def, hR0, hsa, lp.coeFn_smul, Pi.smul_apply,
      lp.single_apply_ne _ _ _ (fun h ↦ hne (congrArg Subtype.val h)), smul_zero, norm_zero]
    positivity

end Dynamics
