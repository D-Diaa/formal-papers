module

public import PaperLib.Probability.RandomMatrixUniversality.BeyLocalLaw
public import PaperLib.Probability.RandomMatrixUniversality.BeyRigidity
public import PaperLib.Probability.RandomMatrixUniversality.BeyEdgeBound
public import PaperLib.Probability.RandomMatrixUniversality.GaussianDivisible
public import PaperLib.Probability.RandomMatrixUniversality.SmoothGapObservable

/-!
# Hybrid Lindeberg Ensembles and Smooth Gap Approximation

This module provides the hybrid Lindeberg matrix interpolation between a complex Hermitian
asymptotic generalized Wigner matrix `H` and its Gaussian-divisible counterpart
`gaussianDivisibleMatrix H P t`, together with:

1. 5th-order Taylor remainder, global Lipschitz/boundedness, truncated moment tails, and
   measurability/closedness of resolvent-goodness and smooth gap observables.
2. `hybridMatrix H P t S` and `baseMatrix H P t S p`, mutual independence of all `2 N²` real
   coordinates on the product space, uniform Wigner parameters, and uniform `L^q` moments.
3. Expected smoothing error (`abs_integral_bulkGapTuple_sub_smoothGapTuple_le`), base-matrix
   resolvent-goodness probability (`prob_not_goodMatrix_baseMatrix_le`), and coordinate
   telescoping (`abs_integral_smoothGapTuple_telescope`).
-/

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped BigOperators ENNReal

public section

namespace ProbabilityTheory

/-! ### Section 1: Analytic, measurability, and truncation helpers -/

section Helpers

/-- 5th-order Taylor remainder bound for any `C^∞` function `f : ℝ → ℝ`: for every `x : ℝ`,
if `|iteratedDeriv 5 f s| ≤ B` for all `|s| ≤ |x|`, then
`|f x - ∑ k ∈ Finset.range 5, iteratedDeriv k f 0 / k! * x^k| ≤ B * |x|^5 / 120`. -/
theorem abs_sub_taylor5_le {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {x B : ℝ}
    (hB : ∀ s : ℝ, |s| ≤ |x| → |iteratedDeriv 5 f s| ≤ B) :
    |f x - ∑ k ∈ Finset.range 5, iteratedDeriv k f 0 / (k.factorial : ℝ) * x ^ k| ≤
      B * |x| ^ 5 / 120 := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by simp))
    simp [Finset.sum_range_succ]
  · have h0x : (0 : ℝ) ≠ x := hx.symm
    have hle5 : ((4 : ℕ) + 1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
      have h1 : ((4 : ℕ) + 1 : WithTop ℕ∞) = (((5 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
        norm_cast
      rw [h1]; exact WithTop.coe_le_coe.mpr le_top
    have hcd5 : ContDiffOn ℝ ((4 : ℕ) + 1) f (Set.uIcc 0 x) := (hf.of_le hle5).contDiffOn
    obtain ⟨s, hs, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv h0x hcd5
    have hpoly : taylorWithinEval f 4 (Set.uIcc 0 x) 0 x =
        ∑ k ∈ Finset.range 5, iteratedDeriv k f 0 / (k.factorial : ℝ) * x ^ k := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hlek : ((k : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
        WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤)
      have hid : iteratedDerivWithin k f (Set.uIcc 0 x) 0 = iteratedDeriv k f 0 := by
        rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
          iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc h0x)
            (hf.of_le hlek).contDiffAt (Set.left_mem_uIcc)]
      rw [hid, sub_zero, smul_eq_mul]; ring
    rw [← hpoly, hrem, sub_zero, show (4 + 1 : ℕ) = 5 from rfl,
      show ((5 : ℕ).factorial : ℝ) = 120 by norm_num]
    have hs_abs : |s| ≤ |x| := by
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [Set.uIoo_of_le hx0] at hs
        rw [abs_of_pos hs.1, abs_of_nonneg hx0]; exact hs.2.le
      · rw [Set.uIoo_of_ge hx0.le] at hs
        rw [abs_of_neg hs.2, abs_of_neg hx0]; linarith [hs.1]
    rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 120)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hB s hs_abs) (by positivity)) (by norm_num)

/-- Every smooth compactly supported function `O : (Fin m → ℝ) → ℝ` is globally bounded and
globally Lipschitz. -/
theorem exists_bound_and_lipschitz_of_hasCompactSupport {m : ℕ}
    {O : (Fin m → ℝ) → ℝ} (hO_smooth : ContDiff ℝ (⊤ : ℕ∞) O) (hO_supp : HasCompactSupport O) :
    ∃ CO LO : ℝ, 0 ≤ CO ∧ 0 ≤ LO ∧
      (∀ v, |O v| ≤ CO) ∧ (∀ v w, |O v - O w| ≤ LO * ‖v - w‖) := by
  obtain ⟨CO, hCO⟩ := hO_supp.exists_bound_of_continuous hO_smooth.continuous
  obtain ⟨LO, hLO_nn, hLO⟩ := hO_supp.exists_bound_iteratedFDeriv hO_smooth 1
  refine ⟨max 0 CO, LO, le_max_left _ _, hLO_nn,
    fun v ↦ (show |O v| ≤ CO by simpa only [Real.norm_eq_abs] using hCO v).trans
      (le_max_right _ _), fun v w ↦ ?_⟩
  have h1 : ∀ z : Fin m → ℝ, ‖fderiv ℝ O z‖ ≤ LO := fun z ↦ by
    simpa only [norm_iteratedFDeriv_one] using hLO 1 le_rfl z
  have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hO_smooth.differentiable (by simp)).differentiableAt)
    (fun z _ ↦ h1 z) convex_univ (Set.mem_univ w) (Set.mem_univ v)
  simpa only [Real.norm_eq_abs] using hlip

/-- Truncated moment tail bound: for `R > 0`, `k ≤ q`, and `MemLp X q P` on a finite measure space,
`∫ ω, (if R < |X ω| then |X ω| ^ k else 0) ∂P ≤ (∫ ω, |X ω| ^ q ∂P) / R ^ (q - k)`. -/
theorem integral_indicator_abs_gt_mul_pow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} {R : ℝ} {k q : ℕ} (hR : 0 < R) (hkq : k ≤ q)
    (hXq : MemLp X q P) (hX_meas : Measurable X) :
    ∫ ω, (if R < |X ω| then |X ω| ^ k else 0) ∂P ≤ (∫ ω, |X ω| ^ q ∂P) / R ^ (q - k) := by
  have hAq : Integrable (fun ω ↦ |X ω| ^ q) P := by
    have := hXq.integrable_norm_pow'
    simpa only [Real.norm_eq_abs] using this
  have hXabs : Measurable fun ω ↦ |X ω| := continuous_abs.measurable.comp hX_meas
  have hmeas_ind : Measurable fun ω ↦ if R < |X ω| then |X ω| ^ k else 0 :=
    Measurable.ite (measurableSet_lt measurable_const hXabs)
      (hXabs.pow_const k) measurable_const
  have hpt : ∀ ω, (if R < |X ω| then |X ω| ^ k else 0) ≤ |X ω| ^ q / R ^ (q - k) := fun ω ↦ by
    split_ifs with hgt
    · rw [le_div_iff₀ (pow_pos hR _)]
      calc |X ω| ^ k * R ^ (q - k)
          ≤ |X ω| ^ k * |X ω| ^ (q - k) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hgt.le _) (by positivity)
        _ = |X ω| ^ (k + (q - k)) := (pow_add _ _ _).symm
        _ = |X ω| ^ q := by rw [Nat.add_sub_of_le hkq]
    · positivity
  have hint_ind : Integrable (fun ω ↦ if R < |X ω| then |X ω| ^ k else 0) P :=
    (hAq.div_const (R ^ (q - k))).mono' hmeas_ind.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
        exact hpt ω)
  calc ∫ ω, (if R < |X ω| then |X ω| ^ k else 0) ∂P
      ≤ ∫ ω, |X ω| ^ q / R ^ (q - k) ∂P := integral_mono hint_ind (hAq.div_const _) hpt
    _ = (∫ ω, |X ω| ^ q ∂P) / R ^ (q - k) := integral_div _ _

/-- Adding a real multiple of a Hermitian matrix preserves `IsHermitian`. -/
theorem isHermitian_add_real_smul_matrix {N : ℕ} {A V : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hV : V.IsHermitian) (s : ℝ) : (A + s • V).IsHermitian := by
  ext u v
  have h1 := congr_fun (congr_fun hA u) v
  have h2 := congr_fun (congr_fun hV u) v
  simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
    star_add, star_mul', Complex.star_def, Complex.conj_ofReal] at h1 h2 ⊢
  rw [h1, h2, mul_comm]

/-- Matrix inversion on `Matrix (Fin N) (Fin N) ℂ` is continuous at every invertible matrix. -/
theorem continuousAt_matrix_inv_of_isUnit {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : IsUnit M) : ContinuousAt (fun B : Matrix (Fin N) (Fin N) ℂ ↦ B⁻¹) M := by
  have hdet : Continuous (Matrix.det : Matrix (Fin N) (Fin N) ℂ → ℂ) := by
    have heq : (Matrix.det : Matrix (Fin N) (Fin N) ℂ → ℂ) = fun B ↦
        ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin N, B (σ i) i :=
      funext fun B ↦ by simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact continuous_finsetSum _ fun σ _ ↦ continuous_const.mul
      (continuous_finsetProd _ fun i _ ↦ (continuous_apply i).comp (continuous_apply (σ i)))
  have hadj :
      Continuous (Matrix.adjugate : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have heq : (fun B : Matrix (Fin N) (Fin N) ℂ ↦ B.adjugate i j) =
        fun B ↦ (B.updateRow j (Pi.single i (1 : ℂ))).det :=
      funext fun B ↦ by rw [Matrix.adjugate_apply]
    rw [heq]
    refine hdet.comp (continuous_pi fun r ↦ continuous_pi fun c ↦ ?_)
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self]; exact continuous_const
    · simp only [Matrix.updateRow_ne hr]
      exact (continuous_apply c).comp (continuous_apply r)
  have hdet_ne : M.det ≠ 0 := by
    have hunit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
    exact hunit.ne_zero
  have heq : (fun B : Matrix (Fin N) (Fin N) ℂ ↦ B⁻¹) =
      fun B ↦ (B.det)⁻¹ • B.adjugate :=
    funext fun B ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact (hdet.continuousAt.inv₀ hdet_ne).smul hadj.continuousAt

/-- Deterministic resolvent-goodness predicate for an `N × N` matrix `A`: every entry of
`(A - (x + i η) • 1)⁻¹` has norm at most `M` for all `x ∈ [a, b]` and at `x = -4`. -/
@[expose] def GoodMatrix {N : ℕ} (a b η M : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  (∀ x ∈ Set.Icc a b, ∀ u v : Fin N, ‖(A - (⟨x, η⟩ : ℂ) • 1)⁻¹ u v‖ ≤ M) ∧
  (∀ u v : Fin N, ‖(A - (⟨-4, η⟩ : ℂ) • 1)⁻¹ u v‖ ≤ M)

/-- On Hermitian matrices, `GoodMatrix a b η M` defines a closed (hence Borel measurable) set
whenever `η ≠ 0`. -/
theorem isClosed_isHermitian_and_goodMatrix {N : ℕ} {a b η M : ℝ} (hη : η ≠ 0) :
    IsClosed {A : Matrix (Fin N) (Fin N) ℂ | A.IsHermitian ∧ GoodMatrix a b η M A} := by
  have hHerm : IsClosed {A : Matrix (Fin N) (Fin N) ℂ | A.IsHermitian} :=
    isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id
  have hpt : ∀ (x : ℝ) (u v : Fin N),
      IsClosed {A : Matrix (Fin N) (Fin N) ℂ |
        A.IsHermitian ∧ ‖(A - (⟨x, η⟩ : ℂ) • 1)⁻¹ u v‖ ≤ M} := fun x u v ↦ by
    have hcont : ContinuousOn (fun A : Matrix (Fin N) (Fin N) ℂ ↦
        ‖(A - (⟨x, η⟩ : ℂ) • 1)⁻¹ u v‖) {A | A.IsHermitian} := by
      intro A hA
      have hunit0 : IsUnit (A - (⟨x, η⟩ : ℂ) • 1) :=
        hA.isUnit_sub_smul_one_of_im_ne_zero (z := ⟨x, η⟩) (by simpa)
      have hsub : ContinuousAt (fun B : Matrix (Fin N) (Fin N) ℂ ↦ B - (⟨x, η⟩ : ℂ) • 1) A :=
        (continuous_id.sub continuous_const).continuousAt
      have hinv : ContinuousAt (fun B : Matrix (Fin N) (Fin N) ℂ ↦
          (B - (⟨x, η⟩ : ℂ) • 1)⁻¹) A :=
        (continuousAt_matrix_inv_of_isUnit hunit0).comp
          (f := fun B : Matrix (Fin N) (Fin N) ℂ ↦ B - (⟨x, η⟩ : ℂ) • 1) hsub
      have hproj : Continuous (fun C : Matrix (Fin N) (Fin N) ℂ ↦ ‖C u v‖) :=
        ((continuous_apply v).comp (continuous_apply u)).norm
      have hent : ContinuousAt (fun B : Matrix (Fin N) (Fin N) ℂ ↦
          ‖(B - (⟨x, η⟩ : ℂ) • 1)⁻¹ u v‖) A :=
        hproj.continuousAt.comp hinv
      exact hent.continuousWithinAt
    exact hcont.preimage_isClosed_of_isClosed hHerm isClosed_Iic
  have hset : {A : Matrix (Fin N) (Fin N) ℂ | A.IsHermitian ∧ GoodMatrix a b η M A} =
      (⋂ x ∈ Set.Icc a b, ⋂ u : Fin N, ⋂ v : Fin N,
        {A | A.IsHermitian ∧ ‖(A - (⟨x, η⟩ : ℂ) • 1)⁻¹ u v‖ ≤ M}) ∩
      (⋂ u : Fin N, ⋂ v : Fin N,
        {A | A.IsHermitian ∧ ‖(A - (⟨-4, η⟩ : ℂ) • 1)⁻¹ u v‖ ≤ M}) ∩
      {A | A.IsHermitian} := by
    ext A; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, GoodMatrix]
    exact ⟨fun ⟨hH, h1, h2⟩ ↦ ⟨⟨fun x hx u v ↦ ⟨hH, h1 x hx u v⟩, fun u v ↦ ⟨hH, h2 u v⟩⟩, hH⟩,
      fun ⟨⟨h1, h2⟩, hH⟩ ↦ ⟨hH, fun x hx u v ↦ (h1 x hx u v).2, fun u v ↦ (h2 u v).2⟩⟩
  rw [hset]
  exact ((isClosed_biInter fun x _ ↦ isClosed_iInter fun u ↦ isClosed_iInter fun v ↦
    hpt x u v).inter (isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ hpt (-4) u v)).inter hHerm

/-- Joint continuity of `(A, x) ↦ smoothEigCount A.1 η x` on `{A // A.IsHermitian} × ℝ` for
`η > 0`. -/
theorem continuous_smoothEigCount_on_hermitian {N : ℕ} {η : ℝ} (hη : 0 < η) :
    Continuous (fun q : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} × ℝ ↦
      smoothEigCount q.1.1 η q.2) := by
  have hsub : Continuous (fun r : ({A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} × ℝ) × ℝ ↦
      r.1.1.1 - (⟨r.2, η⟩ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
    have h1 : Continuous (fun r : ({A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} × ℝ) × ℝ ↦
        r.1.1.1) := continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    have h2 : Continuous (fun r : ({A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} × ℝ) × ℝ ↦
        (⟨r.2, η⟩ : ℂ)) := by
      have heq : (fun r : ({A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} × ℝ) × ℝ ↦
          (⟨r.2, η⟩ : ℂ)) = fun r ↦ (r.2 : ℂ) + (⟨0, η⟩ : ℂ) :=
        funext fun r ↦ by apply Complex.ext <;> simp
      rw [heq]
      exact (Complex.continuous_ofReal.comp continuous_snd).add continuous_const
    exact h1.sub (h2.smul continuous_const)
  have hinv : Continuous (fun r : ({A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} × ℝ) × ℝ ↦
      (r.1.1.1 - (⟨r.2, η⟩ : ℂ) • 1)⁻¹) := by
    rw [continuous_iff_continuousAt]; intro r
    have hunit0 : IsUnit (r.1.1.1 - (⟨r.2, η⟩ : ℂ) • 1) :=
      r.1.1.2.isUnit_sub_smul_one_of_im_ne_zero (z := ⟨r.2, η⟩) (by simpa using hη.ne')
    exact (continuousAt_matrix_inv_of_isUnit hunit0).comp
      (f := fun r : ({A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} × ℝ) × ℝ ↦
        r.1.1.1 - (⟨r.2, η⟩ : ℂ) • 1) hsub.continuousAt
  have htr : Continuous (Function.uncurry fun
      (q : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} × ℝ) (w : ℝ) ↦
      ((q.1.1 - (⟨w, η⟩ : ℂ) • 1)⁻¹.trace).im) := by
    have htr_lin : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M.trace) :=
      (Matrix.traceLinearMap (Fin N) ℂ ℂ).continuous_of_finiteDimensional
    exact Complex.continuous_im.comp (htr_lin.comp hinv)
  have hint := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := -4) htr continuous_snd
  change Continuous (fun q : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} × ℝ ↦
    (1 / Real.pi) * ∫ u in (-4 : ℝ)..q.2, ((q.1.1 - (⟨u, η⟩ : ℂ) • 1)⁻¹.trace).im)
  exact continuous_const.mul hint

/-- Continuity of `A ↦ smoothGapTuple A.1 i m a b η` on `{A // A.IsHermitian}` for `η > 0`. -/
theorem continuous_smoothGapTuple_on_hermitian {N : ℕ} (i : Fin N) (m : ℕ) {a b η : ℝ}
    (hη : 0 < η) :
    Continuous (fun A : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} ↦
      smoothGapTuple A.1 i m a b η) := by
  refine continuous_pi fun r ↦ ?_
  have hcont : Continuous (Function.uncurry fun
      (A : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian}) (x : ℝ) ↦
      gapCountCutoff i.val r.val (smoothEigCount A.1 η x)) :=
    (contDiff_gapCountCutoff i.val r.val).continuous.comp
      (continuous_smoothEigCount_on_hermitian hη)
  have hint := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hcont a b
  change Continuous (fun A : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} ↦
    (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
      ∫ x in a..b, gapCountCutoff i.val r.val (smoothEigCount A.1 η x))
  exact continuous_const.mul hint

/-- Measurability of `A ↦ iteratedDeriv k (y ↦ O (smoothGapTuple (A.1 + y • V) ...)) s` on
`{A // A.IsHermitian} × ℝ`, proved by finite-difference induction on `k`. -/
theorem measurable_iteratedDeriv_comp_smoothGapTuple {N m : ℕ} (i : Fin N) (p : Fin N × Fin N)
    {a b η : ℝ} (hη : 0 < η) {O : (Fin m → ℝ) → ℝ} (hO_smooth : ContDiff ℝ (⊤ : ℕ∞) O) :
    ∀ k : ℕ, Measurable (fun q : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} × ℝ ↦
      iteratedDeriv k (fun y ↦ O (smoothGapTuple (q.1.1 + y • hermitianDir p) i m a b η)) q.2) := by
  intro k
  induction k with
  | zero =>
    simp only [iteratedDeriv_zero]
    have hadd : Continuous (fun q : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} × ℝ ↦
        (⟨q.1.1 + q.2 • hermitianDir p,
          isHermitian_add_real_smul_matrix q.1.2 (isHermitian_hermitianDir p) q.2⟩ :
          {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian})) :=
      Continuous.subtype_mk
        ((continuous_subtype_val.comp continuous_fst).add (continuous_snd.smul continuous_const)) _
    exact (hO_smooth.continuous.comp
      ((continuous_smoothGapTuple_on_hermitian i m hη).comp hadd)).measurable
  | succ k ih =>
    have htend : ∀ q : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} × ℝ,
        Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) *
          (iteratedDeriv k (fun y ↦ O (smoothGapTuple (q.1.1 + y • hermitianDir p) i m a b η))
              (q.2 + ((n : ℝ) + 1)⁻¹) -
           iteratedDeriv k (fun y ↦ O (smoothGapTuple (q.1.1 + y • hermitianDir p) i m a b η))
              q.2))
          atTop
          (𝓝 (iteratedDeriv (k + 1)
            (fun y ↦ O (smoothGapTuple (q.1.1 + y • hermitianDir p) i m a b η)) q.2)) := by
      intro q
      have hcd : ContDiff ℝ (⊤ : ℕ∞)
          (fun y ↦ O (smoothGapTuple (q.1.1 + y • hermitianDir p) i m a b η)) :=
        hO_smooth.comp (contDiff_smoothGapTuple_perturbed q.1.1 (hermitianDir p) q.1.2
          (isHermitian_hermitianDir p) i m hη)
      have hlek : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
        WithTop.coe_le_coe.mpr (le_top : ((k + 1 : ℕ) : ℕ∞) ≤ ⊤)
      have hdiff : DifferentiableAt ℝ
          (iteratedDeriv k (fun y ↦ O (smoothGapTuple (q.1.1 + y • hermitianDir p) i m a b η)))
          q.2 :=
        ((hcd.of_le hlek).differentiable_iteratedDeriv
          k (by exact_mod_cast Nat.lt_succ_self k)).differentiableAt
      have hslope := hdiff.hasDerivAt.tendsto_slope_zero_right
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          (Filter.Eventually.of_forall fun n ↦ inv_pos.mpr (by positivity))
      have hcomp := hslope.comp hinv
      rw [iteratedDeriv_succ]
      refine hcomp.congr fun n ↦ ?_
      simp only [Function.comp_apply, smul_eq_mul, inv_inv]
    refine measurable_of_tendsto_metrizable (fun n ↦ ?_) (tendsto_pi_nhds.mpr htend)
    have hshift : Measurable (fun q : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} × ℝ ↦
        (q.1, q.2 + ((n : ℝ) + 1)⁻¹)) :=
      measurable_fst.prodMk (measurable_snd.add measurable_const)
    exact measurable_const.mul ((ih.comp hshift).sub ih)

/-- Composition of a continuous functional on Hermitian matrices with an entrywise-measurable
random Hermitian matrix is measurable. -/
theorem measurable_comp_hermitian {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ ω, (H ω).IsHermitian)
    (hmeas : ∀ u v : Fin N, Measurable fun ω ↦ H ω u v)
    {f : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} → ℝ} (hf : Continuous f) :
    Measurable fun ω ↦ f ⟨H ω, hH ω⟩ :=
  hf.measurable.comp (Matrix.measurable_iff.mpr hmeas).subtype_mk

/-- Measurability of `ω ↦ O (bulkGapTuple (H ω) (hH ω) i m)` whenever `H` has measurable entries
and `O` is continuous. -/
theorem measurable_comp_bulkGapTuple {Ω : Type*} [MeasurableSpace Ω] {N m : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ ω, (H ω).IsHermitian)
    (hmeas : ∀ u v : Fin N, Measurable fun ω ↦ H ω u v) (i : Fin N)
    {O : (Fin m → ℝ) → ℝ} (hO_cont : Continuous O) :
    Measurable fun ω ↦ O (bulkGapTuple (H ω) (hH ω) i m) := by
  have hcont_eig : ∀ k : Fin N, Continuous
      (fun A : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} ↦ eigAsc A.1 A.2 k) := fun k ↦
    (continuous_apply (k.rev.cast (Fintype.card_fin N).symm)).comp
      (Matrix.continuous_eigenvalues₀ (n := Fin N) (𝕜 := ℂ))
  have hcont_tup : Continuous (fun A : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} ↦
      bulkGapTuple A.1 A.2 i m) := by
    refine continuous_pi fun r ↦ ?_
    change Continuous (fun A : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} ↦
      (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
        if h : i.val + (r.val + 1) < N then
          eigAsc A.1 A.2 ⟨i.val + (r.val + 1), h⟩ - eigAsc A.1 A.2 i
        else 0)
    refine continuous_const.mul ?_
    by_cases hlt : i.val + (r.val + 1) < N
    · simp only [hlt, ↓reduceDIte]
      exact (hcont_eig ⟨i.val + (r.val + 1), hlt⟩).sub (hcont_eig i)
    · simp only [hlt, ↓reduceDIte]; exact continuous_const
  exact measurable_comp_hermitian hH hmeas (hO_cont.comp hcont_tup)

/-- Measurability of `ω ↦ O (smoothGapTuple (H ω) i m a b η)` whenever `H` has measurable entries
and `O` is continuous. -/
theorem measurable_comp_smoothGapTuple {Ω : Type*} [MeasurableSpace Ω] {N m : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ ω, (H ω).IsHermitian)
    (hmeas : ∀ u v : Fin N, Measurable fun ω ↦ H ω u v) (i : Fin N) {a b η : ℝ} (hη : 0 < η)
    {O : (Fin m → ℝ) → ℝ} (hO_cont : Continuous O) :
    Measurable fun ω ↦ O (smoothGapTuple (H ω) i m a b η) :=
  measurable_comp_hermitian hH hmeas (hO_cont.comp (continuous_smoothGapTuple_on_hermitian i m hη))

end Helpers

/-! ### Section 2: Lindeberg hybrid ensembles, independence, and uniform Wigner properties -/

section HybridEnsembles

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Hybrid real coordinate at `p`: takes the Gaussian-divisible matrix `H_t` coordinate when
`p ∈ S` and the original matrix `H` coordinate when `p ∉ S`. -/
noncomputable def bHybCoord {N : ℕ} (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (t : ℝ)
    (S : Finset (Fin N × Fin N)) (ω₂ : Ω × (Ω × (Fin N × Fin N → ℝ))) (p : Fin N × Fin N) : ℝ :=
  if p ∈ S then hermitianRealCoords (gaussianDivisibleMatrix H P t ω₂.2) p
  else hermitianRealCoords (H ω₂.1) p

/-- Hybrid Hermitian matrix interpolating from `H ω₂.1` (`S = ∅`) to
`gaussianDivisibleMatrix H P t ω₂.2` (`S = univ`). -/
noncomputable def hybridMatrix {N : ℕ} (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (t : ℝ)
    (S : Finset (Fin N × Fin N)) (ω₂ : Ω × (Ω × (Fin N × Fin N → ℝ))) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ p : Fin N × Fin N, bHybCoord H P t S ω₂ p • hermitianDir p

/-- Hybrid matrix with coordinate `p` zeroed out, independent of both coordinate `p` of `H ω₂.1`
and coordinate `p` of `gaussianDivisibleMatrix H P t ω₂.2`. -/
noncomputable def baseMatrix {N : ℕ} (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (t : ℝ)
    (S : Finset (Fin N × Fin N)) (p : Fin N × Fin N)
    (ω₂ : Ω × (Ω × (Fin N × Fin N → ℝ))) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ q ∈ Finset.univ.erase p, bHybCoord H P t S ω₂ q • hermitianDir q

@[simp] theorem hybridMatrix_empty {N : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω}
    {t : ℝ} (ω₂ : Ω × (Ω × (Fin N × Fin N → ℝ))) (hH : (H ω₂.1).IsHermitian) :
    hybridMatrix H P t ∅ ω₂ = H ω₂.1 := by
  have h := linearMatrixEnsemble_hermitianRealCoords hH
  rw [Matrix.linearMatrixEnsemble_def, zero_add] at h
  simpa only [hybridMatrix, bHybCoord, Finset.notMem_empty, ↓reduceIte] using h

@[simp] theorem hybridMatrix_univ {N : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω}
    {t : ℝ} (ω₂ : Ω × (Ω × (Fin N × Fin N → ℝ)))
    (hHt : (gaussianDivisibleMatrix H P t ω₂.2).IsHermitian) :
    hybridMatrix H P t Finset.univ ω₂ = gaussianDivisibleMatrix H P t ω₂.2 := by
  have h := linearMatrixEnsemble_hermitianRealCoords hHt
  rw [Matrix.linearMatrixEnsemble_def, zero_add] at h
  simpa only [hybridMatrix, bHybCoord, Finset.mem_univ, ↓reduceIte] using h

/-- Every `hybridMatrix H P t S ω₂` is Hermitian. -/
theorem isHermitian_hybridMatrix {N : ℕ} (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (t : ℝ) (S : Finset (Fin N × Fin N)) (ω₂ : Ω × (Ω × (Fin N × Fin N → ℝ))) :
    (hybridMatrix H P t S ω₂).IsHermitian := by
  unfold hybridMatrix
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h1 := isHermitian_add_real_smul_matrix (A := (0 : Matrix (Fin N) (Fin N) ℂ))
    (by simp [Matrix.IsHermitian]) (isHermitian_hermitianDir p) (bHybCoord H P t S ω₂ p)
  simpa [Matrix.IsHermitian] using h1

/-- Every `baseMatrix H P t S p ω₂` is Hermitian. -/
theorem isHermitian_baseMatrix {N : ℕ} (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (t : ℝ) (S : Finset (Fin N × Fin N)) (p : Fin N × Fin N)
    (ω₂ : Ω × (Ω × (Fin N × Fin N → ℝ))) :
    (baseMatrix H P t S p ω₂).IsHermitian := by
  unfold baseMatrix
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have h1 := isHermitian_add_real_smul_matrix (A := (0 : Matrix (Fin N) (Fin N) ℂ))
    (by simp [Matrix.IsHermitian]) (isHermitian_hermitianDir q) (bHybCoord H P t S ω₂ q)
  simpa [Matrix.IsHermitian] using h1

/-- Coordinate decomposition of `hybridMatrix H P t S` around `p ∉ S`. -/
theorem hybridMatrix_eq_baseMatrix_add {N : ℕ} (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (t : ℝ) {S : Finset (Fin N × Fin N)} {p : Fin N × Fin N} (hp : p ∉ S)
    (ω₂ : Ω × (Ω × (Fin N × Fin N → ℝ))) :
    hybridMatrix H P t S ω₂ =
      baseMatrix H P t S p ω₂ + hermitianRealCoords (H ω₂.1) p • hermitianDir p := by
  unfold hybridMatrix baseMatrix
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), add_comm]
  simp only [bHybCoord, hp, ↓reduceIte]

/-- Coordinate decomposition of `hybridMatrix H P t (insert p S)` around `p ∉ S`. -/
theorem hybridMatrix_insert_eq_baseMatrix_add {N : ℕ} (H : Ω → Matrix (Fin N) (Fin N) ℂ)
    (P : Measure Ω) (t : ℝ) {S : Finset (Fin N × Fin N)} {p : Fin N × Fin N} (_ : p ∉ S)
    (ω₂ : Ω × (Ω × (Fin N × Fin N → ℝ))) :
    hybridMatrix H P t (insert p S) ω₂ =
      baseMatrix H P t S p ω₂ +
        hermitianRealCoords (gaussianDivisibleMatrix H P t ω₂.2) p • hermitianDir p := by
  unfold hybridMatrix baseMatrix
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hne : q ≠ p := (Finset.mem_erase.mp hq).1
    simp only [bHybCoord, Finset.mem_insert, hne, false_or]
  · simp only [bHybCoord, Finset.mem_insert_self, ↓reduceIte]

/-- Entrywise formula for `hybridMatrix H P t S ω₂` in terms of `bHybCoord`:
for `a < b`, `(hybridMatrix)_ab = bHybCoord (a, b) + i * bHybCoord (b, a)`;
for `a = b`, `(hybridMatrix)_aa = bHybCoord (a, a)`. -/
theorem hybridMatrix_apply_re_im {N : ℕ} (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (t : ℝ) (S : Finset (Fin N × Fin N)) (ω₂ : Ω × (Ω × (Fin N × Fin N → ℝ))) (a b : Fin N) :
    (a ≤ b → (hybridMatrix H P t S ω₂ a b).re = bHybCoord H P t S ω₂ (a, b)) ∧
    (a < b → (hybridMatrix H P t S ω₂ a b).im = bHybCoord H P t S ω₂ (b, a)) ∧
    (a = b → (hybridMatrix H P t S ω₂ a b).im = 0) := by
  set c := bHybCoord H P t S ω₂
  let M : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦
    if i = j then (c (i, i) : ℂ)
    else if i < j then (c (i, j) : ℂ) + (c (j, i) : ℂ) * Complex.I
    else (c (j, i) : ℂ) - (c (i, j) : ℂ) * Complex.I
  have hM : M.IsHermitian := by
    ext i j
    simp only [M, Matrix.conjTranspose_apply, Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [hij.ne, hij.ne', hij, not_lt_of_gt hij, ↓reduceIte,
        star_sub, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      ring
    · simp
    · simp only [hji.ne, hji.ne', hji, not_lt_of_gt hji, ↓reduceIte,
        star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      ring
  have hM_coords : hermitianRealCoords M = c := by
    funext ⟨i, j⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [hermitianRealCoords_of_le M hij.le]
      simp [M, hij.ne, hij]
    · rw [hermitianRealCoords_of_le M le_rfl]
      simp [M]
    · rw [hermitianRealCoords_of_gt M hji]
      simp [M, hji.ne, hji]
  have hval : hybridMatrix H P t S ω₂ = M := by
    have h := linearMatrixEnsemble_hermitianRealCoords hM
    rw [Matrix.linearMatrixEnsemble_def, zero_add, hM_coords] at h
    exact h
  rw [hval]
  refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_, fun heq ↦ ?_⟩
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · simp [M]
    · simp [M, hlt.ne, hlt]
  · simp [M, hlt.ne, hlt]
  · subst heq; simp [M]

/-- Joint mutual independence of all `2 N²` real coordinates from `H ω₂.1` and
`gaussianDivisibleMatrix H P t ω₂.2` under the product measure
`P₂ = P.prod (P.prod (gaussianMatrixMeasure N))`. -/
theorem iIndepFun_prod_hermitianRealCoords {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure P] {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ t : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hC : IsComplexHermitianEnsemble H P)
    (ht0 : 0 ≤ t) (ht1 : t ≤ min (c₁ / 2) (1 / 2)) :
    iIndepFun
      (fun e : (Fin N × Fin N) ⊕ (Fin N × Fin N) ↦
        fun ω₂ : Ω × (Ω × (Fin N × Fin N → ℝ)) ↦
          Sum.elim (fun p ↦ hermitianRealCoords (H ω₂.1) p)
            (fun p ↦ hermitianRealCoords (gaussianDivisibleMatrix H P t ω₂.2) p) e)
      (P.prod (P.prod (gaussianMatrixMeasure N))) := by
  let P_G := P.prod (gaussianMatrixMeasure N)
  have h1 : iIndepFun (fun p : Fin N × Fin N ↦ fun ω ↦ hermitianRealCoords (H ω) p) P :=
    iIndepFun_hermitianRealCoords hW hC
  have h2 : iIndepFun (fun p : Fin N × Fin N ↦
      fun ωg ↦ hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p) P_G :=
    iIndepFun_hermitianRealCoords
      (isAsymptoticWignerMatrix_gaussianDivisibleMatrix hN hW ht0 ht1)
      (isComplexHermitianEnsemble_gaussianDivisibleMatrix hN hW hC ht0 ht1)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro T sets hsets
  let T₁ : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ Sum.inl p ∈ T
  let T₂ : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ Sum.inr p ∈ T
  let A₁ : Set Ω := ⋂ p ∈ T₁, (fun ω ↦ hermitianRealCoords (H ω) p) ⁻¹' sets (Sum.inl p)
  let A₂ : Set (Ω × (Fin N × Fin N → ℝ)) :=
    ⋂ p ∈ T₂, (fun ωg ↦ hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p) ⁻¹'
      sets (Sum.inr p)
  have hinter : (⋂ e ∈ T, (fun ω₂ : Ω × (Ω × (Fin N × Fin N → ℝ)) ↦
      Sum.elim (fun p ↦ hermitianRealCoords (H ω₂.1) p)
        (fun p ↦ hermitianRealCoords (gaussianDivisibleMatrix H P t ω₂.2) p) e) ⁻¹' sets e) =
      A₁ ×ˢ A₂ := by
    ext ⟨ω₁, ωg⟩
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, A₁, A₂, T₁, T₂, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨fun p hp ↦ by simpa using h (Sum.inl p) hp,
             fun p hp ↦ by simpa using h (Sum.inr p) hp⟩
    · rintro ⟨h1', h2'⟩ (p | p) hp
      · simpa using h1' p hp
      · simpa using h2' p hp
  rw [hinter, Measure.prod_prod]
  have hP1 : P A₁ = ∏ p ∈ T₁, P ((fun ω ↦ hermitianRealCoords (H ω) p) ⁻¹' sets (Sum.inl p)) :=
    h1.measure_inter_preimage_eq_mul T₁ fun p hp ↦
      hsets (Sum.inl p) (Finset.mem_filter.mp hp).2
  have hP2 : P_G A₂ = ∏ p ∈ T₂,
      P_G ((fun ωg ↦ hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p) ⁻¹'
        sets (Sum.inr p)) :=
    h2.measure_inter_preimage_eq_mul T₂ fun p hp ↦
      hsets (Sum.inr p) (Finset.mem_filter.mp hp).2
  rw [hP1, hP2]
  have hT_split : T = T₁.image Sum.inl ∪ T₂.image Sum.inr := by
    ext (p | p) <;> simp [T₁, T₂]
  have hdisj : Disjoint (T₁.image Sum.inl) (T₂.image Sum.inr) := by
    rw [Finset.disjoint_left]; rintro _ h1' h2'
    rcases Finset.mem_image.mp h1' with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2' with ⟨_, _, h⟩; cases h
  rw [hT_split, Finset.prod_union hdisj,
    Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
    Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
  congr 1
  · refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hpre : (fun ω₂ : Ω × (Ω × (Fin N × Fin N → ℝ)) ↦ hermitianRealCoords (H ω₂.1) p) ⁻¹'
        sets (Sum.inl p) =
        ((fun ω ↦ hermitianRealCoords (H ω) p) ⁻¹' sets (Sum.inl p)) ×ˢ Set.univ := by
      ext ⟨ω₁, ωg⟩; simp
    simp only [Sum.elim_inl, hpre, Measure.prod_prod, measure_univ, mul_one]
  · refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hpre : (fun ω₂ : Ω × (Ω × (Fin N × Fin N → ℝ)) ↦
        hermitianRealCoords (gaussianDivisibleMatrix H P t ω₂.2) p) ⁻¹' sets (Sum.inr p) =
        Set.univ ×ˢ ((fun ωg ↦ hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p) ⁻¹'
          sets (Sum.inr p)) := by
      ext ⟨ω₁, ωg⟩; simp
    simp only [Sum.elim_inr, hpre, Measure.prod_prod, measure_univ, one_mul, P_G]

/-- Measurability of `hermitianRealCoords (H ω) p`. -/
theorem measurable_hermitianRealCoords {Ω' : Type*} [MeasurableSpace Ω'] {N : ℕ}
    {A : Ω' → Matrix (Fin N) (Fin N) ℂ} (hmeas : ∀ u v : Fin N, Measurable fun ω ↦ A ω u v)
    (p : Fin N × Fin N) :
    Measurable fun ω ↦ hermitianRealCoords (A ω) p := by
  by_cases hle : p.1 ≤ p.2
  · simp_rw [hermitianRealCoords_of_le _ hle]
    exact Complex.measurable_re.comp (hmeas p.1 p.2)
  · simp_rw [hermitianRealCoords_of_gt _ (not_le.mp hle)]
    exact Complex.measurable_im.comp (hmeas p.2 p.1)

/-- Measurability of `hybridMatrix H P t S`. -/
theorem measurable_hybridMatrix_entry {N : ℕ} (hN : 1 ≤ N) [IsProbabilityMeasure P]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ t : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (ht0 : 0 ≤ t) (ht1 : t ≤ min (c₁ / 2) (1 / 2))
    (S : Finset (Fin N × Fin N)) (u v : Fin N) :
    Measurable fun ω₂ ↦ hybridMatrix H P t S ω₂ u v := by
  have hWm := ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW).2.2.2.2.1
  have hWtm := ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp
    (isAsymptoticWignerMatrix_gaussianDivisibleMatrix hN hW ht0 ht1)).2.2.2.2.1
  have hsum : (fun ω₂ ↦ hybridMatrix H P t S ω₂ u v) =
      fun ω₂ ↦ ∑ p : Fin N × Fin N,
        ((bHybCoord H P t S ω₂ p : ℝ) : ℂ) * hermitianDir p u v := by
    ext ω₂; simp [hybridMatrix, Matrix.sum_apply, Complex.real_smul]
  rw [hsum]
  refine Finset.measurable_sum _ fun p _ ↦ ?_
  have hc : Measurable fun ω₂ : Ω × (Ω × (Fin N × Fin N → ℝ)) ↦ bHybCoord H P t S ω₂ p := by
    unfold bHybCoord; split_ifs
    · exact (measurable_hermitianRealCoords hWtm p).comp measurable_snd
    · exact (measurable_hermitianRealCoords hWm p).comp measurable_fst
  exact (Complex.continuous_ofReal.measurable.comp hc).mul measurable_const

/-- `baseMatrix H P t S p` is independent of both coordinate `p` of `H ω₂.1` and coordinate `p` of
`gaussianDivisibleMatrix H P t ω₂.2` under `P₂`. -/
theorem indepFun_baseMatrix_coords {N : ℕ} (hN : 1 ≤ N) [IsProbabilityMeasure P]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ t : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hC : IsComplexHermitianEnsemble H P)
    (ht0 : 0 ≤ t) (ht1 : t ≤ min (c₁ / 2) (1 / 2))
    (S : Finset (Fin N × Fin N)) (p : Fin N × Fin N) :
    IndepFun (baseMatrix H P t S p)
      (fun ω₂ ↦ hermitianRealCoords (H ω₂.1) p)
      (P.prod (P.prod (gaussianMatrixMeasure N))) ∧
    IndepFun (baseMatrix H P t S p)
      (fun ω₂ ↦ hermitianRealCoords (gaussianDivisibleMatrix H P t ω₂.2) p)
      (P.prod (P.prod (gaussianMatrixMeasure N))) := by
  let P₂ := P.prod (P.prod (gaussianMatrixMeasure N))
  let F : (Fin N × Fin N) ⊕ (Fin N × Fin N) → Ω × (Ω × (Fin N × Fin N → ℝ)) → ℝ :=
    fun e ω₂ ↦ Sum.elim (fun q ↦ hermitianRealCoords (H ω₂.1) q)
      (fun q ↦ hermitianRealCoords (gaussianDivisibleMatrix H P t ω₂.2) q) e
  have hind := iIndepFun_prod_hermitianRealCoords hN hW hC ht0 ht1
  have hWm := ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW).2.2.2.2.1
  have hWtm := ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp
    (isAsymptoticWignerMatrix_gaussianDivisibleMatrix hN hW ht0 ht1)).2.2.2.2.1
  have hFmeas : ∀ e, Measurable (F e) := by
    rintro (q | q)
    · exact (measurable_hermitianRealCoords hWm q).comp measurable_fst
    · exact (measurable_hermitianRealCoords hWtm q).comp measurable_snd
  let I : Finset ((Fin N × Fin N) ⊕ (Fin N × Fin N)) :=
    (Finset.univ.erase p).image Sum.inl ∪ (Finset.univ.erase p).image Sum.inr
  let Φ : (I → ℝ) → Matrix (Fin N) (Fin N) ℂ := fun v ↦
    ∑ q ∈ (Finset.univ.erase p).attach,
      (if q.1 ∈ S then v ⟨Sum.inr q.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ q.2)⟩
       else v ⟨Sum.inl q.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ q.2)⟩) •
      hermitianDir q.1
  have hΦ_meas : Measurable Φ := by
    refine Matrix.measurable_iff.mpr fun u v ↦ ?_
    have hrew : (fun x : I → ℝ ↦ Φ x u v) = fun x ↦
        ∑ q ∈ (Finset.univ.erase p).attach,
          (((if q.1 ∈ S then
              x ⟨Sum.inr q.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ q.2)⟩
            else
              x ⟨Sum.inl q.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ q.2)⟩) : ℝ) : ℂ) *
          hermitianDir q.1 u v := by
      ext x; simp only [Φ, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
    rw [hrew]
    refine Finset.measurable_sum _ fun q _ ↦ ?_
    have hq : Measurable fun x : I → ℝ ↦
        if q.1 ∈ S then x ⟨Sum.inr q.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ q.2)⟩
        else x ⟨Sum.inl q.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ q.2)⟩ := by
      split_ifs <;> exact measurable_pi_apply _
    exact (Complex.continuous_ofReal.measurable.comp hq).mul measurable_const
  have hbase_eq : baseMatrix H P t S p = Φ ∘ fun ω₂ (e : I) ↦ F e.1 ω₂ := by
    ext ω₂ u v; simp only [Function.comp_apply, Φ, baseMatrix, Matrix.sum_apply]
    rw [← Finset.sum_attach (Finset.univ.erase p)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [bHybCoord, F]; split_ifs <;> simp
  have hnot_l : Sum.inl p ∉ I := by
    intro hm
    rcases Finset.mem_union.mp hm with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨q, hq, heq⟩
      exact (Finset.mem_erase.mp hq).1 (Sum.inl.inj heq)
    · rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; cases heq
  have hnot_r : Sum.inr p ∉ I := by
    intro hm
    rcases Finset.mem_union.mp hm with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩; cases heq
    · rcases Finset.mem_image.mp h2 with ⟨q, hq, heq⟩
      exact (Finset.mem_erase.mp hq).1 (Sum.inr.inj heq)
  constructor
  · have h1 := hind.indepFun_finset I {Sum.inl p}
      (Finset.disjoint_singleton_right.mpr hnot_l) hFmeas
    rw [hbase_eq]
    exact h1.comp hΦ_meas (measurable_pi_apply ⟨Sum.inl p, Finset.mem_singleton_self _⟩)
  · have h2 := hind.indepFun_finset I {Sum.inr p}
      (Finset.disjoint_singleton_right.mpr hnot_r) hFmeas
    rw [hbase_eq]
    exact h2.comp hΦ_meas (measurable_pi_apply ⟨Sum.inr p, Finset.mem_singleton_self _⟩)

/-- Uniform moment bound for hybrid ensembles covering both `H` and `H_t`. -/
@[expose] noncomputable def hybridMomentBound (μ : ℕ → ℝ) (q : ℕ) : ℝ :=
  2 ^ (q + 1) * max (μ q) (divisibleMomentBound μ q)

/-- Every `hybridMatrix H P t S` is an `IsAsymptoticWignerMatrix` with parameters
`(min (c₁ / 2) 1, max (2 * c₂) 1, 2 * (c₃ + c₂ + 1))` independent of `S`. -/
theorem isAsymptoticWignerMatrix_hybridMatrix {N : ℕ} (hN : 1 ≤ N) [IsProbabilityMeasure P]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ t : ℝ} {μ : ℕ → ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hC : IsComplexHermitianEnsemble H P)
    (ht0 : 0 ≤ t) (ht1 : t ≤ min (c₁ / 2) (1 / 2))
    (hMom : ∀ q : ℕ, 1 ≤ q → ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) q P ∧
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ q ∂P ≤ μ q)
    (S : Finset (Fin N × Fin N)) :
    IsAsymptoticWignerMatrix (hybridMatrix H P t S)
      (P.prod (P.prod (gaussianMatrixMeasure N)))
      (min (c₁ / 2) 1) (max (2 * c₂) 1) (2 * (c₃ + c₂ + 1)) := by
  let P_G := P.prod (gaussianMatrixMeasure N)
  let P₂ := P.prod P_G
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hWt := isAsymptoticWignerMatrix_gaussianDivisibleMatrix hN hW ht0 ht1
  have hWtd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hWt
  have hC' := (isComplexHermitianEnsemble_def _ _).mp hC
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcoord_lp2 : ∀ p : Fin N × Fin N, MemLp (fun ω₂ ↦ bHybCoord H P t S ω₂ p) 2 P₂ := by
    intro p; unfold bHybCoord; split_ifs
    · have h1 :
          MemLp (fun ωg ↦ hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p) 2 P_G := by
        by_cases hle : p.1 ≤ p.2
        · simp_rw [hermitianRealCoords_of_le _ hle]
          exact Complex.reCLM.comp_memLp' (hWtd.2.2.2.2.2.2.1 p.1 p.2)
        · simp_rw [hermitianRealCoords_of_gt _ (not_le.mp hle)]
          exact Complex.imCLM.comp_memLp' (hWtd.2.2.2.2.2.2.1 p.2 p.1)
      exact h1.comp_measurePreserving measurePreserving_snd
    · have h1 : MemLp (fun ω ↦ hermitianRealCoords (H ω) p) 2 P := by
        by_cases hle : p.1 ≤ p.2
        · simp_rw [hermitianRealCoords_of_le _ hle]
          exact Complex.reCLM.comp_memLp' (hWd.2.2.2.2.2.2.1 p.1 p.2)
        · simp_rw [hermitianRealCoords_of_gt _ (not_le.mp hle)]
          exact Complex.imCLM.comp_memLp' (hWd.2.2.2.2.2.2.1 p.2 p.1)
      exact h1.comp_measurePreserving measurePreserving_fst
  have hcoord_mean0 : ∀ p : Fin N × Fin N, ∫ ω₂, bHybCoord H P t S ω₂ p ∂P₂ = 0 := by
    intro p; unfold bHybCoord; split_ifs
    · dsimp only [P₂]
      rw [integral_fun_snd (μ := P) (ν := P_G)
        (f := fun ωg ↦ hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p),
        probReal_univ, one_smul]
      exact integral_hermitianRealCoords_eq_zero hWt p
    · dsimp only [P₂]
      rw [integral_fun_fst (μ := P) (ν := P_G)
        (f := fun ω ↦ hermitianRealCoords (H ω) p),
        probReal_univ, one_smul]
      exact integral_hermitianRealCoords_eq_zero hW p
  have hcoord_sq : ∀ p : Fin N × Fin N,
      (p.1 ≠ p.2 → ∫ ω₂, bHybCoord H P t S ω₂ p ^ 2 ∂P₂ =
        ∫ ω, hermitianRealCoords (H ω) p ^ 2 ∂P) ∧
      (p.1 = p.2 → ∫ ω₂, bHybCoord H P t S ω₂ p ^ 2 ∂P₂ ≤ max (2 * c₂) 1 / (N : ℝ)) := by
    intro p
    have hmc := hermitianRealCoords_moment_comparison hN hW hC ht0 ht1 hMom p
    constructor
    · intro hne; unfold bHybCoord; split_ifs
      · dsimp only [P₂]
        rw [integral_fun_snd (μ := P) (ν := P_G)
          (f := fun ωg ↦ hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p ^ 2),
          probReal_univ, one_smul]
        exact hmc.1 hne
      · dsimp only [P₂]
        rw [integral_fun_fst (μ := P) (ν := P_G)
          (f := fun ω ↦ hermitianRealCoords (H ω) p ^ 2),
          probReal_univ, one_smul]
    · intro heq; unfold bHybCoord; split_ifs
      · dsimp only [P₂]
        rw [integral_fun_snd (μ := P) (ν := P_G)
          (f := fun ωg ↦ hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p ^ 2),
          probReal_univ, one_smul]
        calc ∫ ωg, hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p ^ 2 ∂P_G
            ≤ ∫ ωg, ‖gaussianDivisibleMatrix H P t ωg p.1 p.2‖ ^ 2 ∂P_G := by
              refine integral_mono
                ((Complex.reCLM.comp_memLp' (hWtd.2.2.2.2.2.2.1 p.1 p.2)).integrable_sq.congr
                  (Filter.Eventually.of_forall fun ωg ↦ by
                    simp [hermitianRealCoords_of_le _ heq.le]))
                (hWtd.2.2.2.2.2.2.1 p.1 p.2).norm.integrable_sq fun ωg ↦ ?_
              simp only [hermitianRealCoords_of_le _ heq.le]
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
          _ ≤ max (2 * c₂) 1 / (N : ℝ) := hWtd.2.2.2.2.2.2.2.2.2.2 p.1 p.2
      · dsimp only [P₂]
        rw [integral_fun_fst (μ := P) (ν := P_G)
          (f := fun ω ↦ hermitianRealCoords (H ω) p ^ 2),
          probReal_univ, one_smul]
        calc ∫ ω, hermitianRealCoords (H ω) p ^ 2 ∂P
            ≤ ∫ ω, ‖H ω p.1 p.2‖ ^ 2 ∂P := by
              refine integral_mono
                ((Complex.reCLM.comp_memLp' (hWd.2.2.2.2.2.2.1 p.1 p.2)).integrable_sq.congr
                  (Filter.Eventually.of_forall fun ω ↦ by
                    simp [hermitianRealCoords_of_le _ heq.le]))
                (hWd.2.2.2.2.2.2.1 p.1 p.2).norm.integrable_sq fun ω ↦ ?_
              simp only [hermitianRealCoords_of_le _ heq.le]
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
          _ ≤ c₂ / (N : ℝ) := hWd.2.2.2.2.2.2.2.2.2.2 p.1 p.2
          _ ≤ max (2 * c₂) 1 / (N : ℝ) :=
              div_le_div_of_nonneg_right (le_trans (by linarith [hWd.1, hWd.2.1]) (le_max_left _ _))
                hN_pos.le
  have hentry_var : ∀ a b : Fin N, a ≠ b →
      ∫ ω₂, ‖hybridMatrix H P t S ω₂ a b‖ ^ 2 ∂P₂ = ∫ ω, ‖H ω a b‖ ^ 2 ∂P := by
    intro a b hne
    have hlt_case : ∀ u v : Fin N, u < v →
        ∫ ω₂, ‖hybridMatrix H P t S ω₂ u v‖ ^ 2 ∂P₂ = ∫ ω, ‖H ω u v‖ ^ 2 ∂P := by
      intro u v huv
      have hnorm : ∀ ω₂, ‖hybridMatrix H P t S ω₂ u v‖ ^ 2 =
          bHybCoord H P t S ω₂ (u, v) ^ 2 + bHybCoord H P t S ω₂ (v, u) ^ 2 := fun ω₂ ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq,
          (hybridMatrix_apply_re_im H P t S ω₂ u v).1 huv.le,
          (hybridMatrix_apply_re_im H P t S ω₂ u v).2.1 huv]
      have hnormH : ∀ ω, ‖H ω u v‖ ^ 2 =
          hermitianRealCoords (H ω) (u, v) ^ 2 + hermitianRealCoords (H ω) (v, u) ^ 2 := fun ω ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq,
          hermitianRealCoords_of_le _ huv.le, hermitianRealCoords_of_gt _ huv]
      simp_rw [hnorm, hnormH]
      rw [integral_add (hcoord_lp2 (u, v)).integrable_sq (hcoord_lp2 (v, u)).integrable_sq,
        integral_add
          ((Complex.reCLM.comp_memLp' (hWd.2.2.2.2.2.2.1 u v)).integrable_sq.congr
            (Filter.Eventually.of_forall fun ω ↦ by
              simp only [Function.comp_apply, Complex.reCLM_apply,
                hermitianRealCoords_of_le _ huv.le]))
          ((Complex.imCLM.comp_memLp' (hWd.2.2.2.2.2.2.1 u v)).integrable_sq.congr
            (Filter.Eventually.of_forall fun ω ↦ by
              simp only [Function.comp_apply, Complex.imCLM_apply,
                hermitianRealCoords_of_gt _ huv])),
        (hcoord_sq (u, v)).1 huv.ne, (hcoord_sq (v, u)).1 huv.ne']
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact hlt_case a b hab
    · have h1 : ∀ ω₂, ‖hybridMatrix H P t S ω₂ a b‖ ^ 2 = ‖hybridMatrix H P t S ω₂ b a‖ ^ 2 :=
        fun ω₂ ↦ by
          have hst := congr_fun (congr_fun (isHermitian_hybridMatrix H P t S ω₂) a) b
          simp only [Matrix.conjTranspose_apply] at hst; rw [← hst, norm_star]
      have h2 : ∀ ω, ‖H ω a b‖ ^ 2 = ‖H ω b a‖ ^ 2 := fun ω ↦ by
        have hst := congr_fun (congr_fun (hWd.2.2.2.1 ω) a) b
        simp only [Matrix.conjTranspose_apply] at hst; rw [← hst, norm_star]
      simp_rw [h1, h2]; exact hlt_case b a hba
  have hentry_diag : ∀ a : Fin N,
      ∫ ω₂, ‖hybridMatrix H P t S ω₂ a a‖ ^ 2 ∂P₂ =
        ∫ ω₂, bHybCoord H P t S ω₂ (a, a) ^ 2 ∂P₂ := fun a ↦ by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω₂ ↦ ?_)
    dsimp only
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq,
      (hybridMatrix_apply_re_im H P t S ω₂ a a).1 le_rfl,
      (hybridMatrix_apply_re_im H P t S ω₂ a a).2.2 rfl, zero_pow two_ne_zero, add_zero]
  have hlp2_ent : ∀ a b : Fin N, MemLp (fun ω₂ ↦ hybridMatrix H P t S ω₂ a b) 2 P₂ := by
    intro a b
    have hsum : (fun ω₂ ↦ hybridMatrix H P t S ω₂ a b) =
        fun ω₂ ↦ ∑ p : Fin N × Fin N,
          ((bHybCoord H P t S ω₂ p : ℝ) : ℂ) * hermitianDir p a b := by
      ext ω₂; simp [hybridMatrix, Matrix.sum_apply, Complex.real_smul]
    rw [hsum]
    have hsum_lp : ∀ (T : Finset (Fin N × Fin N)),
        MemLp (fun ω₂ ↦ ∑ p ∈ T,
          ((bHybCoord H P t S ω₂ p : ℝ) : ℂ) * hermitianDir p a b) 2 P₂ := by
      intro T; induction T using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact memLp_const (0 : ℂ)
      | @insert p T' hp ih =>
        have hrew : (fun ω₂ ↦ ∑ q ∈ insert p T',
            ((bHybCoord H P t S ω₂ q : ℝ) : ℂ) * hermitianDir q a b) =
            fun ω₂ ↦ ((bHybCoord H P t S ω₂ p : ℝ) : ℂ) * hermitianDir p a b +
              ∑ q ∈ T', ((bHybCoord H P t S ω₂ q : ℝ) : ℂ) * hermitianDir q a b :=
          funext fun ω₂ ↦ Finset.sum_insert hp
        rw [hrew]
        exact ((Complex.ofRealCLM.comp_memLp' (hcoord_lp2 p)).mul_const _).add ih
    exact hsum_lp Finset.univ
  rw [isAsymptoticWignerMatrix_def]
  refine ⟨by have := hWd.1; positivity,
    le_trans (min_le_right _ _) (le_max_right _ _),
    by linarith [hWd.1, hWd.2.1, hWd.2.2.1],
    isHermitian_hybridMatrix H P t S,
    measurable_hybridMatrix_entry hN hW ht0 ht1 S, ?_, hlp2_ent, ?_, ?_, ?_, ?_⟩
  · -- Independence of upper-triangular entries via disjoint coordinate groups
    have hind_all := iIndepFun_prod_hermitianRealCoords hN hW hC ht0 ht1
    let g_idx : Fin N × Fin N → (Fin N × Fin N) ⊕ (Fin N × Fin N) :=
      fun p ↦ if p ∈ S then Sum.inr p else Sum.inl p
    have hg_inj : Function.Injective g_idx := by
      intro p q h
      dsimp only [g_idx] at h
      by_cases hp : p ∈ S <;> by_cases hq : q ∈ S <;> simp only [hp, hq, ↓reduceIte] at h
      · exact Sum.inr.inj h
      · cases h
      · cases h
      · exact Sum.inl.inj h
    have hind_c : iIndepFun (fun p : Fin N × Fin N ↦ fun ω₂ ↦ bHybCoord H P t S ω₂ p) P₂ := by
      refine (hind_all.precomp hg_inj).congr fun p ↦ Filter.Eventually.of_forall fun ω₂ ↦ ?_
      dsimp only [g_idx, bHybCoord]; split_ifs <;> rfl
    have hc_meas : ∀ p : Fin N × Fin N, Measurable fun ω₂ ↦ bHybCoord H P t S ω₂ p := by
      intro p; unfold bHybCoord; split_ifs
      · exact (measurable_hermitianRealCoords hWtd.2.2.2.2.1 p).comp measurable_snd
      · exact (measurable_hermitianRealCoords hWd.2.2.2.2.1 p).comp measurable_fst
    let grp : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Finset (Fin N × Fin N) :=
      fun u ↦ {(u.1.1, u.1.2), (u.1.2, u.1.1)}
    have hdisj_grp : Pairwise fun u v ↦ Disjoint (grp u) (grp v) := by
      intro u v huv
      rw [Finset.disjoint_left]; intro p hpu hpv
      simp only [grp, Finset.mem_insert, Finset.mem_singleton] at hpu hpv
      apply huv; apply Subtype.ext
      rcases hpu with rfl | rfl <;> rcases hpv with h | h
      · exact h
      · rcases Prod.mk.inj h with ⟨h1, h2⟩
        have h11 : u.1.1 = v.1.1 := le_antisymm (h2 ▸ u.2) (h1 ▸ v.2)
        exact Prod.ext h11 (h2.trans (h11.symm.trans h1))
      · rcases Prod.mk.inj h with ⟨h1, h2⟩
        have h11 : u.1.1 = v.1.1 := le_antisymm (h1 ▸ u.2) (h2 ▸ v.2)
        exact Prod.ext h11 (h1.trans (h11.symm.trans h2))
      · rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h2 h1
    let entOf : ∀ (u : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) (W : Finset (Fin N × Fin N)),
        grp u ⊆ W → (W → ℝ) → ℂ := fun u W hsub f ↦
      if u.1.1 = u.1.2 then
        (f ⟨(u.1.1, u.1.2), hsub (by simp [grp])⟩ : ℂ)
      else
        (f ⟨(u.1.1, u.1.2), hsub (by simp [grp])⟩ : ℂ) +
        (f ⟨(u.1.2, u.1.1), hsub (by simp [grp])⟩ : ℂ) * Complex.I
    have hentOf_meas : ∀ u W (hsub : grp u ⊆ W), Measurable (entOf u W hsub) := by
      intro u W hsub; dsimp only [entOf]; split_ifs
      · exact Complex.continuous_ofReal.measurable.comp (measurable_pi_apply _)
      · exact (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply _)).add
          ((Complex.continuous_ofReal.measurable.comp (measurable_pi_apply _)).mul measurable_const)
    have hentOf_eq : ∀ u W (hsub : grp u ⊆ W) ω₂,
        entOf u W hsub (fun q : W ↦ bHybCoord H P t S ω₂ q.1) =
          hybridMatrix H P t S ω₂ u.1.1 u.1.2 := fun u W hsub ω₂ ↦ by
      apply Complex.ext
      · rcases eq_or_lt_of_le u.2 with heq | hlt
        · rw [(hybridMatrix_apply_re_im H P t S ω₂ u.1.1 u.1.2).1 u.2]
          dsimp only [entOf]; split_ifs; simp
        · rw [(hybridMatrix_apply_re_im H P t S ω₂ u.1.1 u.1.2).1 u.2]
          dsimp only [entOf]; split_ifs with h; · exact (hlt.ne h).elim
          · simp
      · rcases eq_or_lt_of_le u.2 with heq | hlt
        · rw [(hybridMatrix_apply_re_im H P t S ω₂ u.1.1 u.1.2).2.2 heq]
          dsimp only [entOf]; split_ifs; simp
        · rw [(hybridMatrix_apply_re_im H P t S ω₂ u.1.1 u.1.2).2.1 hlt]
          dsimp only [entOf]; split_ifs with h; · exact (hlt.ne h).elim
          · simp
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro T sets hsets
    induction T using Finset.induction_on with
    | empty => simp [measure_univ]
    | @insert u T' hu ih =>
      rw [Finset.set_biInter_insert, Finset.prod_insert hu]
      let W' : Finset (Fin N × Fin N) := T'.biUnion grp
      have hdisj : Disjoint (grp u) W' := by
        rw [Finset.disjoint_biUnion_right]
        exact fun v hv ↦ hdisj_grp (fun heq ↦ hu (heq ▸ hv))
      have hind_pair := hind_c.indepFun_finset (grp u) W' hdisj hc_meas
      let A : Set (grp u → ℝ) := entOf u (grp u) Subset.rfl ⁻¹' sets u
      let B : Set (W' → ℝ) :=
        ⋂ v ∈ T'.attach, entOf v.1 W' (Finset.subset_biUnion_of_mem grp v.2) ⁻¹' sets v.1
      have hA_meas : MeasurableSet A :=
        (hentOf_meas u (grp u) Subset.rfl) (hsets u (Finset.mem_insert_self _ _))
      have hB_meas : MeasurableSet B :=
        MeasurableSet.biInter (Finset.countable_toSet _) fun v _ ↦
          (hentOf_meas v.1 W' _) (hsets v.1 (Finset.mem_insert_of_mem v.2))
      have hpreA : (fun ω₂ ↦ hybridMatrix H P t S ω₂ u.1.1 u.1.2) ⁻¹' sets u =
          (fun ω₂ (q : grp u) ↦ bHybCoord H P t S ω₂ q.1) ⁻¹' A := by
        ext ω₂; simp only [Set.mem_preimage, A]; rw [hentOf_eq u (grp u) Subset.rfl ω₂]
      have hpreB : (⋂ v ∈ T', (fun ω₂ ↦ hybridMatrix H P t S ω₂ v.1.1 v.1.2) ⁻¹' sets v) =
          (fun ω₂ (q : W') ↦ bHybCoord H P t S ω₂ q.1) ⁻¹' B := by
        ext ω₂; simp only [Set.mem_iInter, Set.mem_preimage, B, Finset.mem_attach, true_imp_iff,
          Subtype.forall, hentOf_eq]
      rw [hpreA, hpreB, hind_pair.measure_inter_preimage_eq_mul A B hA_meas hB_meas, ← hpreA,
        ← hpreB, ih (fun v hv ↦ hsets v (Finset.mem_insert_of_mem hv))]
  · -- Zero mean
    intro a b
    have hsum : (fun ω₂ ↦ hybridMatrix H P t S ω₂ a b) =
        fun ω₂ ↦ ∑ p : Fin N × Fin N,
          ((bHybCoord H P t S ω₂ p : ℝ) : ℂ) * hermitianDir p a b := by
      ext ω₂; simp [hybridMatrix, Matrix.sum_apply, Complex.real_smul]
    have hint_p : ∀ p : Fin N × Fin N,
        Integrable (fun ω₂ ↦ ((bHybCoord H P t S ω₂ p : ℝ) : ℂ) * hermitianDir p a b) P₂ :=
      fun p ↦ ((Complex.ofRealCLM.comp_memLp' (hcoord_lp2 p)).mul_const _).integrable one_le_two
    change ∫ ω₂, hybridMatrix H P t S ω₂ a b ∂P₂ = 0
    rw [hsum, integral_finsetSum (μ := P₂) _ fun p _ ↦ hint_p p]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [integral_mul_const,
      show (∫ ω₂, ((bHybCoord H P t S ω₂ p : ℝ) : ℂ) ∂P₂) =
        ((∫ ω₂, bHybCoord H P t S ω₂ p ∂P₂ : ℝ) : ℂ) from
        Complex.ofRealCLM.integral_comp_comm ((hcoord_lp2 p).integrable one_le_two),
      hcoord_mean0 p, Complex.ofReal_zero, zero_mul]
  · -- Row-sum defect
    intro a
    have hdiff : (∑ b : Fin N, ∫ ω₂, ‖hybridMatrix H P t S ω₂ a b‖ ^ 2 ∂P₂) -
        (∑ b : Fin N, ∫ ω, ‖H ω a b‖ ^ 2 ∂P) =
        (∫ ω₂, ‖hybridMatrix H P t S ω₂ a a‖ ^ 2 ∂P₂) - (∫ ω, ‖H ω a a‖ ^ 2 ∂P) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a
        (fun b _ hba ↦ by rw [hentry_var a b hba.symm, sub_self])
        (fun h ↦ (h (Finset.mem_univ a)).elim)]
    have hHrow := hWd.2.2.2.2.2.2.2.2.1 a
    have hdiag_hyb_nn : 0 ≤ ∫ ω₂, ‖hybridMatrix H P t S ω₂ a a‖ ^ 2 ∂P₂ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hdiag_hyb_le : ∫ ω₂, ‖hybridMatrix H P t S ω₂ a a‖ ^ 2 ∂P₂ ≤ max (2 * c₂) 1 / (N : ℝ) :=
      (hentry_diag a).symm ▸ (hcoord_sq (a, a)).2 rfl
    have hdiag_H_nn : 0 ≤ ∫ ω, ‖H ω a a‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hdiag_H_le : ∫ ω, ‖H ω a a‖ ^ 2 ∂P ≤ c₂ / (N : ℝ) := hWd.2.2.2.2.2.2.2.2.2.2 a a
    have hdiag_diff : |(∫ ω₂, ‖hybridMatrix H P t S ω₂ a a‖ ^ 2 ∂P₂) -
        (∫ ω, ‖H ω a a‖ ^ 2 ∂P)| ≤ (2 * c₂ + 1) / (N : ℝ) := by
      have hm : max (2 * c₂) 1 ≤ 2 * c₂ + 1 := max_le (by linarith) (by linarith [hWd.1, hWd.2.1])
      have h1 : max (2 * c₂) 1 / (N : ℝ) ≤ (2 * c₂ + 1) / (N : ℝ) :=
        div_le_div_of_nonneg_right hm hN_pos.le
      have h2 : c₂ / (N : ℝ) ≤ (2 * c₂ + 1) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by linarith [hWd.1, hWd.2.1]) hN_pos.le
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    calc |∑ b : Fin N, ∫ ω₂, ‖hybridMatrix H P t S ω₂ a b‖ ^ 2 ∂P₂ - 1|
        = |((∑ b : Fin N, ∫ ω₂, ‖hybridMatrix H P t S ω₂ a b‖ ^ 2 ∂P₂) -
            (∑ b : Fin N, ∫ ω, ‖H ω a b‖ ^ 2 ∂P)) +
           ((∑ b : Fin N, ∫ ω, ‖H ω a b‖ ^ 2 ∂P) - 1)| := by ring_nf
      _ ≤ |(∫ ω₂, ‖hybridMatrix H P t S ω₂ a a‖ ^ 2 ∂P₂) - (∫ ω, ‖H ω a a‖ ^ 2 ∂P)| +
            |∑ b : Fin N, ∫ ω, ‖H ω a b‖ ^ 2 ∂P - 1| := by
            rw [hdiff]; exact abs_add_le _ _
      _ ≤ (2 * c₂ + 1) / (N : ℝ) + c₃ / (N : ℝ) := add_le_add hdiag_diff hHrow
      _ = (2 * c₂ + 1 + c₃) / (N : ℝ) := (add_div _ _ _).symm
      _ ≤ 2 * (c₃ + c₂ + 1) / (N : ℝ) :=
          div_le_div_of_nonneg_right (by linarith [hWd.2.2.1]) hN_pos.le
  · -- Off-diagonal lower bound
    intro a b hne; rw [hentry_var a b hne]
    exact le_trans (div_le_div_of_nonneg_right
      ((min_le_left _ _).trans (by linarith [hWd.1])) hN_pos.le)
      (hWd.2.2.2.2.2.2.2.2.2.1 a b hne)
  · -- Upper bound
    intro a b
    by_cases hne : a = b
    · subst hne; rw [hentry_diag a]; exact (hcoord_sq (a, a)).2 rfl
    · rw [hentry_var a b hne]
      exact (hWd.2.2.2.2.2.2.2.2.2.2 a b).trans
        (div_le_div_of_nonneg_right (le_trans (by linarith [hWd.1, hWd.2.1]) (le_max_left _ _))
          hN_pos.le)

/-- Uniform `q`-th moment bound `hybridMomentBound μ q` for every `hybridMatrix H P t S`. -/
theorem uniformMoments_hybridMatrix {N : ℕ} (hN : 1 ≤ N) [IsProbabilityMeasure P]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ t : ℝ} {μ : ℕ → ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (ht0 : 0 ≤ t) (ht1 : t ≤ min (c₁ / 2) (1 / 2))
    (hMom : ∀ q : ℕ, 1 ≤ q → ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) q P ∧
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ q ∂P ≤ μ q)
    (S : Finset (Fin N × Fin N)) (q : ℕ) (hq : 1 ≤ q) (a b : Fin N) :
    MemLp (fun ω₂ ↦ ((Real.sqrt N : ℝ) : ℂ) * hybridMatrix H P t S ω₂ a b) q
      (P.prod (P.prod (gaussianMatrixMeasure N))) ∧
    ∫ ω₂, ‖((Real.sqrt N : ℝ) : ℂ) * hybridMatrix H P t S ω₂ a b‖ ^ q
      ∂(P.prod (P.prod (gaussianMatrixMeasure N))) ≤ hybridMomentBound μ q := by
  let P_G := P.prod (gaussianMatrixMeasure N)
  let P₂ := P.prod P_G
  have hMom_t := uniformMoments_gaussianDivisibleMatrix hN hW ht0 ht1 hMom q hq
  have hcoord : ∀ p : Fin N × Fin N,
      MemLp (fun ω₂ ↦ Real.sqrt N * bHybCoord H P t S ω₂ p) q P₂ ∧
      ∫ ω₂, |Real.sqrt N * bHybCoord H P t S ω₂ p| ^ q ∂P₂ ≤
        max (μ q) (divisibleMomentBound μ q) := by
    intro p; unfold bHybCoord; split_ifs
    · have h1 : MemLp (fun ωg ↦ Real.sqrt N *
          hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p) q P_G ∧
          ∫ ωg, |Real.sqrt N * hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p| ^ q ∂P_G ≤
            divisibleMomentBound μ q := by
        by_cases hle : p.1 ≤ p.2
        · simp_rw [hermitianRealCoords_of_le _ hle]
          have hm := hMom_t p.1 p.2
          refine ⟨(Complex.reCLM.comp_memLp' hm.1).ae_eq
            (Filter.Eventually.of_forall fun ωg ↦ by simp), ?_⟩
          refine (integral_mono
            (((Complex.reCLM.comp_memLp' hm.1).integrable_norm_pow').congr
              (Filter.Eventually.of_forall fun ωg ↦ by simp [Real.norm_eq_abs]))
            hm.1.integrable_norm_pow' fun ωg ↦ ?_).trans hm.2
          simpa only [Complex.re_ofReal_mul] using
            pow_le_pow_left₀ (abs_nonneg _)
              (Complex.abs_re_le_norm
                (((Real.sqrt N : ℝ) : ℂ) * gaussianDivisibleMatrix H P t ωg p.1 p.2)) q
        · simp_rw [hermitianRealCoords_of_gt _ (not_le.mp hle)]
          have hm := hMom_t p.2 p.1
          refine ⟨(Complex.imCLM.comp_memLp' hm.1).ae_eq
            (Filter.Eventually.of_forall fun ωg ↦ by simp), ?_⟩
          refine (integral_mono
            (((Complex.imCLM.comp_memLp' hm.1).integrable_norm_pow').congr
              (Filter.Eventually.of_forall fun ωg ↦ by simp [Real.norm_eq_abs]))
            hm.1.integrable_norm_pow' fun ωg ↦ ?_).trans hm.2
          simpa only [Complex.im_ofReal_mul] using
            pow_le_pow_left₀ (abs_nonneg _)
              (Complex.abs_im_le_norm
                (((Real.sqrt N : ℝ) : ℂ) * gaussianDivisibleMatrix H P t ωg p.2 p.1)) q
      refine ⟨h1.1.comp_measurePreserving measurePreserving_snd, ?_⟩
      dsimp only [P₂]
      rw [integral_fun_snd (μ := P) (ν := P_G)
        (f := fun ωg ↦
          |Real.sqrt N * hermitianRealCoords (gaussianDivisibleMatrix H P t ωg) p| ^ q),
        probReal_univ, one_smul]
      exact h1.2.trans (le_max_right _ _)
    · have h1 : MemLp (fun ω ↦ Real.sqrt N * hermitianRealCoords (H ω) p) q P ∧
          ∫ ω, |Real.sqrt N * hermitianRealCoords (H ω) p| ^ q ∂P ≤ μ q := by
        by_cases hle : p.1 ≤ p.2
        · simp_rw [hermitianRealCoords_of_le _ hle]
          have hm := hMom q hq p.1 p.2
          refine ⟨(Complex.reCLM.comp_memLp' hm.1).ae_eq
            (Filter.Eventually.of_forall fun ω ↦ by simp), ?_⟩
          refine (integral_mono
            (((Complex.reCLM.comp_memLp' hm.1).integrable_norm_pow').congr
              (Filter.Eventually.of_forall fun ω ↦ by simp [Real.norm_eq_abs]))
            hm.1.integrable_norm_pow' fun ω ↦ ?_).trans hm.2
          simpa only [Complex.re_ofReal_mul] using
            pow_le_pow_left₀ (abs_nonneg _)
              (Complex.abs_re_le_norm (((Real.sqrt N : ℝ) : ℂ) * H ω p.1 p.2)) q
        · simp_rw [hermitianRealCoords_of_gt _ (not_le.mp hle)]
          have hm := hMom q hq p.2 p.1
          refine ⟨(Complex.imCLM.comp_memLp' hm.1).ae_eq
            (Filter.Eventually.of_forall fun ω ↦ by simp), ?_⟩
          refine (integral_mono
            (((Complex.imCLM.comp_memLp' hm.1).integrable_norm_pow').congr
              (Filter.Eventually.of_forall fun ω ↦ by simp [Real.norm_eq_abs]))
            hm.1.integrable_norm_pow' fun ω ↦ ?_).trans hm.2
          simpa only [Complex.im_ofReal_mul] using
            pow_le_pow_left₀ (abs_nonneg _)
              (Complex.abs_im_le_norm (((Real.sqrt N : ℝ) : ℂ) * H ω p.2 p.1)) q
      refine ⟨h1.1.comp_measurePreserving measurePreserving_fst, ?_⟩
      dsimp only [P₂]
      rw [integral_fun_fst (μ := P) (ν := P_G)
        (f := fun ω ↦ |Real.sqrt N * hermitianRealCoords (H ω) p| ^ q),
        probReal_univ, one_smul]
      exact h1.2.trans (le_max_left _ _)
  have hlt_case : ∀ u v : Fin N, u ≤ v →
      MemLp (fun ω₂ ↦ ((Real.sqrt N : ℝ) : ℂ) * hybridMatrix H P t S ω₂ u v) q P₂ ∧
      ∫ ω₂, ‖((Real.sqrt N : ℝ) : ℂ) * hybridMatrix H P t S ω₂ u v‖ ^ q ∂P₂ ≤
        hybridMomentBound μ q := by
    intro u v huv
    have hre_lp := hcoord (u, v)
    have him_lp := hcoord (v, u)
    have hdecomp : ∀ ω₂, ((Real.sqrt N : ℝ) : ℂ) * hybridMatrix H P t S ω₂ u v =
        ((Real.sqrt N * bHybCoord H P t S ω₂ (u, v) : ℝ) : ℂ) +
        (if u = v then 0 else
          ((Real.sqrt N * bHybCoord H P t S ω₂ (v, u) : ℝ) : ℂ) * Complex.I) := by
      intro ω₂; apply Complex.ext
      · rcases eq_or_lt_of_le huv with rfl | hlt
        · simp [(hybridMatrix_apply_re_im H P t S ω₂ u u).1 huv]
        · simp [hlt.ne, (hybridMatrix_apply_re_im H P t S ω₂ u v).1 huv]
      · rcases eq_or_lt_of_le huv with rfl | hlt
        · simp [(hybridMatrix_apply_re_im H P t S ω₂ u u).2.2 rfl]
        · simp [hlt.ne, (hybridMatrix_apply_re_im H P t S ω₂ u v).2.1 hlt]
    have hlp : MemLp (fun ω₂ ↦ ((Real.sqrt N : ℝ) : ℂ) * hybridMatrix H P t S ω₂ u v) q P₂ := by
      rw [show (fun ω₂ ↦ ((Real.sqrt N : ℝ) : ℂ) * hybridMatrix H P t S ω₂ u v) = _ from
        funext hdecomp]
      refine (Complex.ofRealCLM.comp_memLp' hre_lp.1).add ?_
      split_ifs
      · exact memLp_const 0
      · exact (Complex.ofRealCLM.comp_memLp' him_lp.1).mul_const Complex.I
    refine ⟨hlp, ?_⟩
    have hpt : ∀ ω₂, ‖((Real.sqrt N : ℝ) : ℂ) * hybridMatrix H P t S ω₂ u v‖ ^ q ≤
        2 ^ q * |Real.sqrt N * bHybCoord H P t S ω₂ (u, v)| ^ q +
        2 ^ q * |Real.sqrt N * bHybCoord H P t S ω₂ (v, u)| ^ q := fun ω₂ ↦ by
      set x₁ := |Real.sqrt N * bHybCoord H P t S ω₂ (u, v)|
      set x₂ := |Real.sqrt N * bHybCoord H P t S ω₂ (v, u)|
      have htri : ‖((Real.sqrt N : ℝ) : ℂ) * hybridMatrix H P t S ω₂ u v‖ ≤ x₁ + x₂ := by
        rw [hdecomp ω₂]
        refine (norm_add_le _ _).trans (add_le_add (by simp [x₁]) ?_)
        split_ifs
        · simp only [norm_zero]; positivity
        · simp [x₂]
      calc ‖((Real.sqrt N : ℝ) : ℂ) * hybridMatrix H P t S ω₂ u v‖ ^ q
          ≤ (x₁ + x₂) ^ q := pow_le_pow_left₀ (norm_nonneg _) htri q
        _ ≤ (2 * max x₁ x₂) ^ q :=
            pow_le_pow_left₀ (by positivity)
              (by linarith [le_max_left x₁ x₂, le_max_right x₁ x₂]) q
        _ = 2 ^ q * (max x₁ x₂) ^ q := mul_pow _ _ _
        _ ≤ 2 ^ q * (x₁ ^ q + x₂ ^ q) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total x₁ x₂ with h | h
            · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg
                (Real.sqrt N * bHybCoord H P t S ω₂ (u, v))) q]
            · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg
                (Real.sqrt N * bHybCoord H P t S ω₂ (v, u))) q]
        _ = _ := by ring
    have hi1 : Integrable (fun ω₂ ↦ |Real.sqrt N * bHybCoord H P t S ω₂ (u, v)| ^ q) P₂ := by
      simpa only [Real.norm_eq_abs] using hre_lp.1.integrable_norm_pow'
    have hi2 : Integrable (fun ω₂ ↦ |Real.sqrt N * bHybCoord H P t S ω₂ (v, u)| ^ q) P₂ := by
      simpa only [Real.norm_eq_abs] using him_lp.1.integrable_norm_pow'
    calc ∫ ω₂, ‖((Real.sqrt N : ℝ) : ℂ) * hybridMatrix H P t S ω₂ u v‖ ^ q ∂P₂
        ≤ ∫ ω₂, (2 ^ q * |Real.sqrt N * bHybCoord H P t S ω₂ (u, v)| ^ q +
            2 ^ q * |Real.sqrt N * bHybCoord H P t S ω₂ (v, u)| ^ q) ∂P₂ :=
          integral_mono hlp.integrable_norm_pow'
            ((hi1.const_mul _).add (hi2.const_mul _)) hpt
      _ = 2 ^ q * (∫ ω₂, |Real.sqrt N * bHybCoord H P t S ω₂ (u, v)| ^ q ∂P₂) +
          2 ^ q * (∫ ω₂, |Real.sqrt N * bHybCoord H P t S ω₂ (v, u)| ^ q ∂P₂) := by
          rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul,
            integral_const_mul]
      _ ≤ 2 ^ q * max (μ q) (divisibleMomentBound μ q) +
          2 ^ q * max (μ q) (divisibleMomentBound μ q) :=
          add_le_add (mul_le_mul_of_nonneg_left hre_lp.2 (by positivity))
            (mul_le_mul_of_nonneg_left him_lp.2 (by positivity))
      _ = hybridMomentBound μ q := by unfold hybridMomentBound; ring
  rcases le_total a b with hab | hba
  · exact hlt_case a b hab
  · have hst : ∀ ω₂, ((Real.sqrt N : ℝ) : ℂ) * hybridMatrix H P t S ω₂ a b =
        star (((Real.sqrt N : ℝ) : ℂ) * hybridMatrix H P t S ω₂ b a) := fun ω₂ ↦ by
      have h := congr_fun (congr_fun (isHermitian_hybridMatrix H P t S ω₂) a) b
      simp only [Matrix.conjTranspose_apply] at h
      rw [← h, star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
    have hba' := hlt_case b a hba
    refine ⟨?_, ?_⟩
    · rw [show (fun ω₂ ↦ ((Real.sqrt N : ℝ) : ℂ) * hybridMatrix H P t S ω₂ a b) =
        fun ω₂ ↦ Complex.conjCLE (((Real.sqrt N : ℝ) : ℂ) * hybridMatrix H P t S ω₂ b a) from
        funext hst]
      exact Complex.conjCLE.toContinuousLinearMap.comp_memLp' hba'.1
    · simp_rw [hst, norm_star]; exact hba'.2

end HybridEnsembles

/-! ### Section 4: Smoothing error and base-matrix resolvent goodness probability -/

section SmoothingAndGoodEvent

/-- Expected smoothing error `|E[O(bulkGapTuple)] - E[O(smoothGapTuple)]|` from bulk rigidity,
spectral edge control, and the bulk local law on `[a, b] × [η₀, 10]`. -/
theorem abs_integral_bulkGapTuple_sub_smoothGapTuple_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N m : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ ω, (H ω).IsHermitian)
    (hmeas : ∀ u v : Fin N, Measurable fun ω ↦ H ω u v)
    (i : Fin N) (hm_lt : i.val + m < N)
    {a b η ℓ η₀ CO LO p_rig p_edge p_ll : ℝ}
    {O : (Fin m → ℝ) → ℝ} (hO_cont : Continuous O)
    (hCO_nn : 0 ≤ CO) (hCO : ∀ v, |O v| ≤ CO) (hLO_nn : 0 ≤ LO)
    (hLO : ∀ v w, |O v - O w| ≤ LO * ‖v - w‖)
    (hab : a ≤ b) (ha2 : |a| ≤ 2) (hb2 : |b| ≤ 2)
    (hη : 0 < η) (hℓ : 0 < ℓ) (hℓ_le : ℓ ≤ η₀) (hη₀_le : η₀ ≤ 1 / 2)
    (herr : 4 * (N : ℝ) * η₀ * (η / ℓ) + 10 * (N : ℝ) * η * Real.log (10 / η₀) < 1 / 4)
    (hrig : P.real {ω | ¬ (a ≤ eigAsc (H ω) (hH ω) i ∧
      eigAsc (H ω) (hH ω) ⟨i.val + m, hm_lt⟩ ≤ b)} ≤ p_rig)
    (hedge : P.real {ω | ∃ k : Fin N, (3 : ℝ) < |(hH ω).eigenvalues k|} ≤ p_edge)
    (hll : P.real {ω | ¬ ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc η₀ 10,
      ((H ω - (⟨x, y⟩ : ℂ) • 1)⁻¹.trace).im ≤ 2 * (N : ℝ)} ≤ p_ll) :
    |(∫ ω, O (bulkGapTuple (H ω) (hH ω) i m) ∂P) -
     (∫ ω, O (smoothGapTuple (H ω) i m a b η) ∂P)| ≤
      LO * (8 * (N : ℝ) ^ 2 * max η₀ (b - a + 2 * ℓ) * ℓ) +
      2 * CO * (p_rig + p_edge + p_ll) := by
  let err_det : ℝ := LO * (8 * (N : ℝ) ^ 2 * max η₀ (b - a + 2 * ℓ) * ℓ)
  let B_rig : Set Ω :=
    {ω | ¬ (a ≤ eigAsc (H ω) (hH ω) i ∧ eigAsc (H ω) (hH ω) ⟨i.val + m, hm_lt⟩ ≤ b)}
  let B_edge : Set Ω := {ω | ∃ k : Fin N, (3 : ℝ) < |(hH ω).eigenvalues k|}
  let B_ll : Set Ω := {ω | ¬ ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc η₀ 10,
    ((H ω - (⟨x, y⟩ : ℂ) • 1)⁻¹.trace).im ≤ 2 * (N : ℝ)}
  let B_all : Set Ω := B_rig ∪ B_edge ∪ B_ll
  have h1_int : Integrable (fun ω ↦ O (bulkGapTuple (H ω) (hH ω) i m)) P :=
    Integrable.of_bound
      (measurable_comp_bulkGapTuple hH hmeas i hO_cont).aestronglyMeasurable CO
      (Filter.Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hCO _)
  have h2_int : Integrable (fun ω ↦ O (smoothGapTuple (H ω) i m a b η)) P :=
    Integrable.of_bound
      (measurable_comp_smoothGapTuple hH hmeas i hη hO_cont).aestronglyMeasurable CO
      (Filter.Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hCO _)
  let D_fun : Ω → ℝ := fun ω ↦
    |O (bulkGapTuple (H ω) (hH ω) i m) - O (smoothGapTuple (H ω) i m a b η)|
  have hD_meas : Measurable D_fun :=
    continuous_abs.measurable.comp
      ((measurable_comp_bulkGapTuple hH hmeas i hO_cont).sub
        (measurable_comp_smoothGapTuple hH hmeas i hη hO_cont))
  have hD_bound : ∀ ω, D_fun ω ≤ 2 * CO := fun ω ↦ by
    dsimp only [D_fun]
    have h1 := hCO (bulkGapTuple (H ω) (hH ω) i m)
    have h2 := hCO (smoothGapTuple (H ω) i m a b η)
    linarith [abs_sub (O (bulkGapTuple (H ω) (hH ω) i m)) (O (smoothGapTuple (H ω) i m a b η))]
  have hD_good : ∀ ω, ω ∉ B_all → D_fun ω ≤ err_det := by
    intro ω hω
    have hnr : a ≤ eigAsc (H ω) (hH ω) i ∧ eigAsc (H ω) (hH ω) ⟨i.val + m, hm_lt⟩ ≤ b := by
      by_contra hc; exact hω (Or.inl (Or.inl hc))
    have hne : ∀ k : Fin N, |(hH ω).eigenvalues k| ≤ 3 := fun k ↦ by
      by_contra hc; exact hω (Or.inl (Or.inr ⟨k, not_le.mp hc⟩))
    have hnl : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc η₀ 10,
        ((H ω - (⟨x, y⟩ : ℂ) • 1)⁻¹.trace).im ≤ 2 * (N : ℝ) := by
      by_contra hc; exact hω (Or.inr hc)
    exact (hLO _ _).trans (mul_le_mul_of_nonneg_left
      (norm_bulkGapTuple_sub_smoothGapTuple_le (H ω) (hH ω) i m hm_lt hab ha2 hb2
        hnr.1 hnr.2 hη hℓ hℓ_le hη₀_le hne hnl herr) hLO_nn)
  let E_gt : Set Ω := {ω | err_det < D_fun ω}
  have hE_meas : MeasurableSet E_gt := measurableSet_lt measurable_const hD_meas
  have hE_sub : E_gt ⊆ B_all := fun ω hω ↦ by
    by_contra hnot; linarith [hD_good ω hnot, show err_det < D_fun ω from hω]
  have hE_prob : P.real E_gt ≤ p_rig + p_edge + p_ll := by
    calc P.real E_gt ≤ P.real B_all := measureReal_mono hE_sub
      _ ≤ P.real (B_rig ∪ B_edge) + P.real B_ll := measureReal_union_le _ _
      _ ≤ P.real B_rig + P.real B_edge + P.real B_ll :=
          add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ p_rig + p_edge + p_ll := add_le_add (add_le_add hrig hedge) hll
  have hpt : ∀ ω, D_fun ω ≤ err_det + E_gt.indicator (fun _ ↦ 2 * CO) ω := fun ω ↦ by
    by_cases h : ω ∈ E_gt
    · rw [Set.indicator_of_mem h]
      have herr_nn : 0 ≤ err_det := by
        have h1 : 0 ≤ max η₀ (b - a + 2 * ℓ) :=
          le_trans (lt_of_lt_of_le hℓ hℓ_le).le (le_max_left _ _)
        dsimp only [err_det]; positivity
      linarith [hD_bound ω]
    · rw [Set.indicator_of_notMem h, add_zero]
      exact not_lt.mp h
  rw [← integral_sub h1_int h2_int]
  calc |∫ ω, (O (bulkGapTuple (H ω) (hH ω) i m) - O (smoothGapTuple (H ω) i m a b η)) ∂P|
      ≤ ∫ ω, D_fun ω ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (err_det + E_gt.indicator (fun _ ↦ 2 * CO) ω) ∂P :=
        integral_mono (h1_int.sub h2_int).abs
          ((integrable_const _).add ((integrable_const _).indicator hE_meas)) hpt
    _ = err_det + P.real E_gt * (2 * CO) := by
        rw [integral_add (integrable_const _) ((integrable_const _).indicator hE_meas),
          integral_const, integral_indicator_const _ hE_meas, smul_eq_mul, smul_eq_mul,
          probReal_univ, one_mul]
    _ ≤ err_det + 2 * CO * (p_rig + p_edge + p_ll) := by
        have := mul_le_mul_of_nonneg_left hE_prob (by linarith : (0 : ℝ) ≤ 2 * CO)
        linarith

/-- Probability bound for `¬ GoodMatrix a b η (2 * M₀) (baseMatrix H P t S p ω₂)` from bulk local
law, spectral edge bound, and entry tail bound on `hybridMatrix H P t S`. -/
theorem prob_not_goodMatrix_baseMatrix_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (_hN : 1 ≤ N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (S : Finset (Fin N × Fin N)) (p : Fin N × Fin N) (hp : p ∉ S)
    {a b η η₀ M₀ R p_ll p_edge p_tail : ℝ}
    (ha2 : |a| ≤ 2) (hb2 : |b| ≤ 2)
    (hη : 0 < η) (hη_le : η ≤ η₀) (hη₀_le : η₀ ≤ 1 / 2)
    (hM₀_ge1 : 1 ≤ M₀) (hM₀_ge : 4 * (η₀ / η) + 10 * Real.log (10 / η₀) ≤ M₀)
    (hWood : 4 * R * M₀ ≤ 1)
    (hll : (P.prod (P.prod (gaussianMatrixMeasure N))).real
      {ω₂ | ¬ ∀ x ∈ Set.Icc a b, ∀ u : Fin N, ∀ y ∈ Set.Icc η₀ 10,
        ((hybridMatrix H P t S ω₂ - (⟨x, y⟩ : ℂ) • 1)⁻¹ u u).im ≤ 2} ≤ p_ll)
    (hedge : (P.prod (P.prod (gaussianMatrixMeasure N))).real
      {ω₂ | ∃ k : Fin N, (3 : ℝ) < |(isHermitian_hybridMatrix H P t S ω₂).eigenvalues k|} ≤
        p_edge)
    (htail : (P.prod (P.prod (gaussianMatrixMeasure N))).real
      {ω₂ | R < |hermitianRealCoords (H ω₂.1) p|} ≤ p_tail) :
    (P.prod (P.prod (gaussianMatrixMeasure N))).real
      {ω₂ | ¬ GoodMatrix a b η (2 * M₀) (baseMatrix H P t S p ω₂)} ≤
      p_ll + p_edge + p_tail := by
  let P₂ := P.prod (P.prod (gaussianMatrixMeasure N))
  let B_ll : Set (Ω × (Ω × (Fin N × Fin N → ℝ))) :=
    {ω₂ | ¬ ∀ x ∈ Set.Icc a b, ∀ u : Fin N, ∀ y ∈ Set.Icc η₀ 10,
      ((hybridMatrix H P t S ω₂ - (⟨x, y⟩ : ℂ) • 1)⁻¹ u u).im ≤ 2}
  let B_edge : Set (Ω × (Ω × (Fin N × Fin N → ℝ))) :=
    {ω₂ | ∃ k : Fin N, (3 : ℝ) < |(isHermitian_hybridMatrix H P t S ω₂).eigenvalues k|}
  let B_tail : Set (Ω × (Ω × (Fin N × Fin N → ℝ))) :=
    {ω₂ | R < |hermitianRealCoords (H ω₂.1) p|}
  have hsub : {ω₂ | ¬ GoodMatrix a b η (2 * M₀) (baseMatrix H P t S p ω₂)} ⊆
      B_ll ∪ B_edge ∪ B_tail := by
    intro ω₂ hω₂
    by_contra hnot
    have h1 : ∀ x ∈ Set.Icc a b, ∀ u : Fin N, ∀ y ∈ Set.Icc η₀ 10,
        ((hybridMatrix H P t S ω₂ - (⟨x, y⟩ : ℂ) • 1)⁻¹ u u).im ≤ 2 := by
      by_contra hc; exact hnot (Or.inl (Or.inl hc))
    have h2 : ∀ k : Fin N, |(isHermitian_hybridMatrix H P t S ω₂).eigenvalues k| ≤ 3 := fun k ↦ by
      by_contra hc; exact hnot (Or.inl (Or.inr ⟨k, not_le.mp hc⟩))
    have h3 : |hermitianRealCoords (H ω₂.1) p| ≤ R := by
      by_contra hc; exact hnot (Or.inr (not_le.mp hc))
    have hbase : baseMatrix H P t S p ω₂ =
        hybridMatrix H P t S ω₂ + (-hermitianRealCoords (H ω₂.1) p) • hermitianDir p := by
      have heq := hybridMatrix_eq_baseMatrix_add H P t hp ω₂
      rw [heq, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    have hW : 4 * |-hermitianRealCoords (H ω₂.1) p| * M₀ ≤ 1 := by
      rw [abs_neg]; nlinarith
    have hgoodS : GoodMatrix a b η M₀ (hybridMatrix H P t S ω₂) := by
      refine ⟨fun x hx u v ↦ ?_, fun u v ↦ ?_⟩
      · have hx2 : |x| ≤ 2 := abs_le.mpr
          ⟨by linarith [(abs_le.mp ha2).1, hx.1], by linarith [(abs_le.mp hb2).2, hx.2]⟩
        exact (norm_resolvent_apply_le_of_diag_im_le (hybridMatrix H P t S ω₂)
          (isHermitian_hybridMatrix H P t S ω₂) hη hη_le hη₀_le hx2 h2 (h1 x hx) u v).trans hM₀_ge
      · exact (norm_resolvent_neg_four_le_one (hybridMatrix H P t S ω₂)
          (isHermitian_hybridMatrix H P t S ω₂) hη h2 u v).trans hM₀_ge1
    apply hω₂; rw [hbase]
    refine ⟨fun x hx u v ↦ ?_, fun u v ↦ ?_⟩
    · exact norm_perturbedResolvent_apply_le_of_woodbury (hybridMatrix H P t S ω₂)
        (isHermitian_hybridMatrix H P t S ω₂) p (z := ⟨x, η⟩) (by simpa using hη.ne')
        (by linarith) (hgoodS.1 x hx) hW u v
    · exact norm_perturbedResolvent_apply_le_of_woodbury (hybridMatrix H P t S ω₂)
        (isHermitian_hybridMatrix H P t S ω₂) p (z := ⟨-4, η⟩) (by simpa using hη.ne')
        (by linarith) hgoodS.2 hW u v
  calc P₂.real {ω₂ | ¬ GoodMatrix a b η (2 * M₀) (baseMatrix H P t S p ω₂)}
      ≤ P₂.real (B_ll ∪ B_edge ∪ B_tail) := measureReal_mono hsub
    _ ≤ P₂.real (B_ll ∪ B_edge) + P₂.real B_tail := measureReal_union_le _ _
    _ ≤ P₂.real B_ll + P₂.real B_edge + P₂.real B_tail :=
        add_le_add (measureReal_union_le _ _) le_rfl
    _ ≤ p_ll + p_edge + p_tail := add_le_add (add_le_add hll hedge) htail

end SmoothingAndGoodEvent

/-! ### Section 4: Coordinate telescoping -/

section Telescoping

/-- Telescoping bound over all `N²` real coordinates `Fin N × Fin N`. -/
theorem abs_integral_smoothGapTuple_telescope {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N m : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {t : ℝ} (hW : ∀ ω, (H ω).IsHermitian)
    (i : Fin N) {a b η : ℝ} (O : (Fin m → ℝ) → ℝ)
    {B_diag B_off : ℝ} (hBoff_nn : 0 ≤ B_off)
    (hstep : ∀ (S : Finset (Fin N × Fin N)) (p : Fin N × Fin N), p ∉ S →
      |(∫ ω₂, O (smoothGapTuple (hybridMatrix H P t (insert p S) ω₂) i m a b η)
          ∂(P.prod (P.prod (gaussianMatrixMeasure N)))) -
       (∫ ω₂, O (smoothGapTuple (hybridMatrix H P t S ω₂) i m a b η)
          ∂(P.prod (P.prod (gaussianMatrixMeasure N))))| ≤
        if p.1 = p.2 then B_diag else B_off) :
    |(∫ ωg, O (smoothGapTuple (gaussianDivisibleMatrix H P t ωg) i m a b η)
        ∂(P.prod (gaussianMatrixMeasure N))) -
     (∫ ω, O (smoothGapTuple (H ω) i m a b η) ∂P)| ≤
      (N : ℝ) * B_diag + (N : ℝ) ^ 2 * B_off := by
  let P_G := P.prod (gaussianMatrixMeasure N)
  let P₂ := P.prod P_G
  let I : Finset (Fin N × Fin N) → ℝ := fun S ↦
    ∫ ω₂, O (smoothGapTuple (hybridMatrix H P t S ω₂) i m a b η) ∂P₂
  have hI_empty : I ∅ = ∫ ω, O (smoothGapTuple (H ω) i m a b η) ∂P := by
    have hfun : (fun ω₂ : Ω × (Ω × (Fin N × Fin N → ℝ)) ↦
        O (smoothGapTuple (hybridMatrix H P t ∅ ω₂) i m a b η)) =
        fun ω₂ ↦ O (smoothGapTuple (H ω₂.1) i m a b η) :=
      funext fun ω₂ ↦ by rw [hybridMatrix_empty ω₂ (hW ω₂.1)]
    dsimp only [I, P₂]; rw [hfun,
      integral_fun_fst (μ := P) (ν := P_G)
        (f := fun ω ↦ O (smoothGapTuple (H ω) i m a b η)),
      probReal_univ, one_smul]
  have hI_univ : I Finset.univ =
      ∫ ωg, O (smoothGapTuple (gaussianDivisibleMatrix H P t ωg) i m a b η) ∂P_G := by
    have hfun : (fun ω₂ : Ω × (Ω × (Fin N × Fin N → ℝ)) ↦
        O (smoothGapTuple (hybridMatrix H P t Finset.univ ω₂) i m a b η)) =
        fun ω₂ ↦ O (smoothGapTuple (gaussianDivisibleMatrix H P t ω₂.2) i m a b η) :=
      funext fun ω₂ ↦ by
        rw [hybridMatrix_univ ω₂ (isHermitian_gaussianDivisibleMatrix hW P t ω₂.2)]
    dsimp only [I, P₂]; rw [hfun,
      integral_fun_snd (μ := P) (ν := P_G)
        (f := fun ωg ↦ O (smoothGapTuple (gaussianDivisibleMatrix H P t ωg) i m a b η)),
      probReal_univ, one_smul]
  have hind : ∀ T : Finset (Fin N × Fin N),
      |I T - I ∅| ≤ ∑ p ∈ T, (if p.1 = p.2 then B_diag else B_off) := by
    intro T; induction T using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      rw [Finset.sum_insert hp]
      calc |I (insert p S) - I ∅| = |(I (insert p S) - I S) + (I S - I ∅)| := by congr 1; ring
        _ ≤ |I (insert p S) - I S| + |I S - I ∅| := abs_add_le _ _
        _ ≤ (if p.1 = p.2 then B_diag else B_off) +
            ∑ q ∈ S, (if q.1 = q.2 then B_diag else B_off) := add_le_add (hstep S p hp) ih
  rw [← hI_univ, ← hI_empty]
  refine (hind Finset.univ).trans ?_
  have hdiag_card : ((Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = p.2).card : ℝ) = N := by
    have hbij : (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = p.2) =
        Finset.univ.image (fun k : Fin N ↦ (k, k)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ congr_arg Prod.fst h), Finset.card_univ,
      Fintype.card_fin]
  have hoff_card : ((Finset.univ.filter fun p : Fin N × Fin N ↦ ¬ p.1 = p.2).card : ℝ) ≤
      (N : ℝ) ^ 2 := by
    have h1 : (Finset.univ.filter fun p : Fin N × Fin N ↦ ¬ p.1 = p.2).card ≤
        (Finset.univ : Finset (Fin N × Fin N)).card := Finset.card_filter_le _ _
    have h2 : ((Finset.univ : Finset (Fin N × Fin N)).card : ℝ) = (N : ℝ) ^ 2 := by
      simp [sq]
    exact (Nat.cast_le.mpr h1).trans_eq h2
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hdiag_card]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hoff_card hBoff_nn)

end Telescoping

end ProbabilityTheory

end
