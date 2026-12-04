module

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import PaperLib.Probability.ParabolicSPDE.CovarianceModes
public import TauCeti.Analysis.PDE.HeatKernel.Bounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Countable Gaussian Test-Function Space and Density

This module constructs a concrete countable test-function family `TestFnCode d` on $\mathbb{R}^d$
consisting of the constant function $1$, the smooth radial cutoffs `covRadialCutoff (R + 1)`,
and all
finite rational linear combinations of shifted heat kernels `heatKernel (1/(k+1)) (· - q)`.

## Main results

* `TestFnCode` and `testFnEval`: countable test family containing $1$, radial barriers, and
  rational Gaussian combinations.
* `isBoundedC2_testFnEval`, `exists_norm_iteratedFDeriv_three_le_testFnEval`: global smoothness
  and third-derivative bounds for every test function.
* `abs_secondDiff_sub_laplacian_le` and `abs_secondDiff_radialCutoff_le`: second-order finite
  difference approximation of the Euclidean Laplacian.
* `exists_gaussianComb_approx_cc`, `exists_gaussianComb_approx_c2_compact`, and
  `exists_gaussianComb_approx_c0`: uniform approximation of $C_c$, $C_c^2$ (simultaneously with
  $\Delta$), and $C_0$ functions by rational Gaussian combinations, preserving nonnegativity.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace Laplacian TauCeti
open scoped NNReal ENNReal CompactlySupported Convolution

namespace ProbabilityTheory

/-! ### 1. Countable Gaussian Atom & Test-Function Encoding -/

section TestFnDef

/-- A single rational-weighted shifted Euclidean heat-kernel atom on $\mathbb{R}^d$. -/
structure GaussianAtom (d : ℕ) where
  /-- Rational coefficient. -/
  coeff : ℚ
  /-- Scale index `k : ℕ`, corresponding to heat kernel time `1 / (k + 1) > 0`. -/
  scale : ℕ
  /-- Rational center coordinates in $\mathbb{Q}^d$. -/
  center : Fin d → ℚ
  deriving DecidableEq

/-- Countable test-function index for the canonical path space on $\mathbb{R}^d$. -/
inductive TestFnCode (d : ℕ) where
  /-- The constant function $1$. -/
  | constOne : TestFnCode d
  /-- The smooth radial cutoff `covRadialCutoff (R + 1)`. -/
  | cutoff : ℕ → TestFnCode d
  /-- A finite rational linear combination of shifted heat kernels. -/
  | gauss : List (GaussianAtom d) → TestFnCode d
  deriving DecidableEq

instance instCountableGaussianAtom (d : ℕ) : Countable (GaussianAtom d) := by
  refine Function.Injective.countable (f := fun a : GaussianAtom d ↦ (a.coeff, a.scale, a.center))
    ?_
  rintro ⟨c₁, s₁, q₁⟩ ⟨c₂, s₂, q₂⟩ h
  cases h; rfl

instance instCountableTestFnCode (d : ℕ) : Countable (TestFnCode d) := by
  let enc : TestFnCode d → Option (ℕ ⊕ List (GaussianAtom d))
    | .constOne => none
    | .cutoff R => some (Sum.inl R)
    | .gauss l => some (Sum.inr l)
  refine Function.Injective.countable (f := enc) ?_
  intro a b h
  cases a <;> cases b <;> simp only [enc, Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq] at h
  · rfl
  · subst h; rfl
  · subst h; rfl

/-- Embed a rational coordinate tuple `q : Fin d → ℚ` into `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def atomCenter {d : ℕ} (q : Fin d → ℚ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (q i : ℝ))

/-- Positive heat-kernel time associated with scale index `k : ℕ`. -/
noncomputable def atomTime (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

lemma atomTime_pos (k : ℕ) : 0 < atomTime k := by
  unfold atomTime; positivity

/-- Evaluate a single `GaussianAtom d` at `x : EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gaussianAtomEval {d : ℕ} (a : GaussianAtom d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (a.coeff : ℝ) * TauCeti.heatKernel (atomTime a.scale) (x - atomCenter a.center)

/-- Evaluate a list of `GaussianAtom d` as their finite sum. -/
noncomputable def gaussianCombEval {d : ℕ} (l : List (GaussianAtom d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (l.map fun a ↦ gaussianAtomEval a x).sum

/-- Scale a `GaussianAtom d` list by a rational scalar `q : ℚ`. -/
def scaleGaussianComb {d : ℕ} (q : ℚ) (l : List (GaussianAtom d)) : List (GaussianAtom d) :=
  l.map fun a ↦ ⟨q * a.coeff, a.scale, a.center⟩

@[simp]
lemma gaussianCombEval_nil {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    gaussianCombEval ([] : List (GaussianAtom d)) x = 0 := rfl

@[simp]
lemma gaussianCombEval_cons {d : ℕ} (a : GaussianAtom d) (l : List (GaussianAtom d))
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianCombEval (a :: l) x = gaussianAtomEval a x + gaussianCombEval l x := rfl

@[simp]
lemma gaussianCombEval_append {d : ℕ} (l₁ l₂ : List (GaussianAtom d))
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianCombEval (l₁ ++ l₂) x = gaussianCombEval l₁ x + gaussianCombEval l₂ x := by
  simp only [gaussianCombEval, List.map_append, List.sum_append]

@[simp]
lemma gaussianCombEval_scale {d : ℕ} (q : ℚ) (l : List (GaussianAtom d))
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianCombEval (scaleGaussianComb q l) x = (q : ℝ) * gaussianCombEval l x := by
  induction l with
  | nil => simp [scaleGaussianComb]
  | cons a l ih =>
    simp only [scaleGaussianComb, List.map_cons, gaussianCombEval_cons, gaussianAtomEval,
      Rat.cast_mul, mul_assoc, mul_add]
    rw [← ih]; rfl

/-- Evaluate a `TestFnCode d` at `x : EuclideanSpace ℝ (Fin d)`. -/
noncomputable def testFnEval {d : ℕ} : TestFnCode d → EuclideanSpace ℝ (Fin d) → ℝ
  | .constOne => fun _ ↦ (1 : ℝ)
  | .cutoff R => covRadialCutoff ((R : ℝ) + 1)
  | .gauss l => gaussianCombEval l

@[simp]
lemma testFnEval_constOne {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    testFnEval (.constOne : TestFnCode d) x = 1 := rfl

@[simp]
lemma testFnEval_cutoff {d : ℕ} (R : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    testFnEval (.cutoff R : TestFnCode d) x = covRadialCutoff ((R : ℝ) + 1) x := rfl

@[simp]
lemma testFnEval_gauss {d : ℕ} (l : List (GaussianAtom d)) (x : EuclideanSpace ℝ (Fin d)) :
    testFnEval (.gauss l) x = gaussianCombEval l x := rfl

lemma gaussianCombEval_nonneg {d : ℕ} {l : List (GaussianAtom d)}
    (hl : ∀ a ∈ l, (0 : ℚ) ≤ a.coeff) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gaussianCombEval l x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [gaussianCombEval_cons]
    refine add_nonneg ?_ (ih fun b hb ↦ hl b (List.mem_cons_of_mem a hb))
    exact mul_nonneg (Rat.cast_nonneg.mpr (hl a (List.mem_cons_self ..)))
      (TauCeti.heatKernel_pos (atomTime_pos a.scale) _).le

end TestFnDef

/-! ### 2. Smoothness, Derivative Bounds, and Decay of Test Functions -/

section TestFnRegularity

variable {d : ℕ}

private lemma exists_bound_norm_iteratedFDeriv_heatKernel (t : ℝ) (ht : 0 < t) (k : ℕ) :
    ∃ C ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ k (TauCeti.heatKernel t) x‖ ≤ C := by
  obtain ⟨C₀, hC₀, hbd⟩ := TauCeti.exists_norm_iteratedFDeriv_heatKernel_le
    (E := EuclideanSpace ℝ (Fin d)) ht k
  set M := (4 * Real.pi * (2 * t)) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2)
  refine ⟨C₀ * M, mul_nonneg hC₀.le (Real.rpow_nonneg (by positivity) _), fun x ↦ ?_⟩
  exact (hbd x).trans (mul_le_mul_of_nonneg_left (TauCeti.heatKernel_le (by positivity) x) hC₀.le)

private lemma exists_decay_norm_iteratedFDeriv_heatKernel (t : ℝ) (ht : 0 < t) (k p : ℕ) :
    ∃ C ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d),
      (1 + ‖x‖) ^ p * ‖iteratedFDeriv ℝ k (TauCeti.heatKernel t) x‖ ≤ C := by
  obtain ⟨C₀, hC₀, hbd⟩ :=
    TauCeti.exists_one_add_norm_pow_mul_norm_iteratedFDeriv_heatKernel_le
      (E := EuclideanSpace ℝ (Fin d)) ht k p
  set M := (4 * Real.pi * (2 * t)) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2)
  refine ⟨C₀ * M, mul_nonneg hC₀.le (Real.rpow_nonneg (by positivity) _), fun x ↦ ?_⟩
  exact (hbd x).trans (mul_le_mul_of_nonneg_left (TauCeti.heatKernel_le (by positivity) x) hC₀.le)

private lemma norm_iteratedFDeriv_comp_sub_const {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (q : EuclideanSpace ℝ (Fin d)) (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ k (fun y ↦ f (y - q)) x‖ = ‖iteratedFDeriv ℝ k f (x - q)‖ := by
  have hfun : (fun y ↦ f (y - q)) = fun y ↦ f (y + (-q)) := by ext y; rw [sub_eq_add_neg]
  rw [hfun, iteratedFDeriv_comp_add_right, sub_eq_add_neg]

private lemma norm_fderiv_eq_iteratedFDeriv_one {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ f x‖ = ‖iteratedFDeriv ℝ 1 f x‖ :=
  (norm_iteratedFDeriv_one (𝕜 := ℝ) f).symm

private lemma abs_laplacian_le_finrank_mul_iteratedFDeriv_two
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (x : EuclideanSpace ℝ (Fin d)) :
    |Δ f x| ≤
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) * ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← Real.norm_eq_abs]
  refine (TauCeti.norm_laplacian_le f x).trans ?_
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]

lemma contDiff_gaussianAtomEval (a : GaussianAtom d) {n : ℕ∞} :
    ContDiff ℝ n (gaussianAtomEval a) :=
  contDiff_const.mul ((TauCeti.contDiff_heatKernel (atomTime a.scale)).comp
    (contDiff_id.sub contDiff_const))

lemma contDiff_gaussianCombEval (l : List (GaussianAtom d)) {n : ℕ∞} :
    ContDiff ℝ n (gaussianCombEval l) := by
  induction l with
  | nil => exact contDiff_const
  | cons a l ih =>
    have hfun : gaussianCombEval (a :: l) =
        fun x ↦ gaussianAtomEval a x + gaussianCombEval l x := rfl
    rw [hfun]
    exact (contDiff_gaussianAtomEval a).add ih

/-- Every test function in `TestFnCode d` is `C^n` for every `n : ℕ∞`. -/
theorem contDiff_testFnEval (c : TestFnCode d) {n : ℕ∞} :
    ContDiff ℝ n (testFnEval c) := by
  cases c with
  | constOne => exact contDiff_const
  | cutoff R => exact contDiff_radialCutoff ((R : ℝ) + 1)
  | gauss l => exact contDiff_gaussianCombEval l

lemma laplacian_gaussianAtomEval (a : GaussianAtom d) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (gaussianAtomEval a) x =
      (a.coeff : ℝ) *
        Δ (TauCeti.heatKernel (atomTime a.scale) : EuclideanSpace ℝ (Fin d) → ℝ)
          (x - atomCenter a.center) := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ TauCeti.heatKernel (atomTime a.scale) (y - atomCenter a.center)
  have hg_cd : ContDiffAt ℝ 2 g x :=
    ((TauCeti.contDiff_heatKernel (k := 2) (atomTime a.scale)).comp
      (contDiff_id.sub contDiff_const)).contDiffAt
  have hshift :
      g = fun y ↦ TauCeti.heatKernel (atomTime a.scale) (y + (-atomCenter a.center)) := by
    ext y; simp only [g, sub_eq_add_neg]
  have hfun : gaussianAtomEval a = (a.coeff : ℝ) • g := rfl
  rw [hfun, InnerProductSpace.laplacian_smul (a.coeff : ℝ) hg_cd, smul_eq_mul, hshift,
    TauCeti.laplacian_comp_add_right, sub_eq_add_neg]

lemma laplacian_gaussianCombEval (l : List (GaussianAtom d)) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (gaussianCombEval l) x = (l.map fun a ↦ Δ (gaussianAtomEval a) x).sum := by
  induction l with
  | nil =>
    have h0 : gaussianCombEval ([] : List (GaussianAtom d)) = fun _ ↦ (0 : ℝ) := rfl
    rw [h0]; simp
  | cons a l ih =>
    have hfun : gaussianCombEval (a :: l) = gaussianAtomEval a + gaussianCombEval l := rfl
    rw [hfun, ((contDiff_gaussianAtomEval a (n := 2)).contDiffAt (x := x)).laplacian_add
      ((contDiff_gaussianCombEval l (n := 2)).contDiffAt (x := x)), List.map_cons, List.sum_cons,
      ih]

lemma exists_norm_iteratedFDeriv_le_gaussianCombEval (l : List (GaussianAtom d)) (k : ℕ) :
    ∃ C ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ k (gaussianCombEval l) x‖ ≤ C := by
  induction l with
  | nil =>
    refine ⟨0, le_rfl, fun x ↦ ?_⟩
    have h0 : gaussianCombEval ([] : List (GaussianAtom d)) = fun _ ↦ (0 : ℝ) := rfl
    rw [h0]
    cases k with
    | zero => simp
    | succ k => simp
  | cons a l ih =>
    obtain ⟨C₁, hC₁, hbd₁⟩ := exists_bound_norm_iteratedFDeriv_heatKernel (d := d)
      (atomTime a.scale) (atomTime_pos a.scale) k
    obtain ⟨C₂, hC₂, hbd₂⟩ := ih
    refine ⟨|(a.coeff : ℝ)| * C₁ + C₂, by positivity, fun x ↦ ?_⟩
    have hfun : gaussianCombEval (a :: l) = gaussianAtomEval a + gaussianCombEval l := rfl
    rw [hfun, iteratedFDeriv_add_apply ((contDiff_gaussianAtomEval a (n := k)).contDiffAt)
      ((contDiff_gaussianCombEval l (n := k)).contDiffAt)]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hbd₂ x))
    let g : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ TauCeti.heatKernel (atomTime a.scale) (y - atomCenter a.center)
    have hg_cd : ContDiffAt ℝ k g x :=
      ((TauCeti.contDiff_heatKernel (k := k) (atomTime a.scale)).comp
        (contDiff_id.sub contDiff_const)).contDiffAt
    have hsm : gaussianAtomEval a = (a.coeff : ℝ) • g := rfl
    rw [hsm, iteratedFDeriv_const_smul_apply hg_cd, norm_smul, Real.norm_eq_abs]
    dsimp only [g]
    rw [norm_iteratedFDeriv_comp_sub_const]
    exact mul_le_mul_of_nonneg_left (hbd₁ _) (abs_nonneg _)

/-- Every `gaussianCombEval l` belongs to `IsBoundedC2`. -/
theorem isBoundedC2_gaussianCombEval (l : List (GaussianAtom d)) :
    IsBoundedC2 (gaussianCombEval l) := by
  obtain ⟨C₀, _, hC₀⟩ := exists_norm_iteratedFDeriv_le_gaussianCombEval l 0
  obtain ⟨C₁, _, hC₁⟩ := exists_norm_iteratedFDeriv_le_gaussianCombEval l 1
  obtain ⟨C₂, _, hC₂⟩ := exists_norm_iteratedFDeriv_le_gaussianCombEval l 2
  refine ⟨contDiff_gaussianCombEval l,
    ⟨C₀, fun x ↦ by simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hC₀ x⟩,
    ⟨C₁, fun x ↦ by rw [norm_fderiv_eq_iteratedFDeriv_one]; exact hC₁ x⟩,
    ⟨(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) * C₂, fun x ↦
      (abs_laplacian_le_finrank_mul_iteratedFDeriv_two x).trans
        (mul_le_mul_of_nonneg_left (hC₂ x) (Nat.cast_nonneg _))⟩⟩

/-- Every test function in `TestFnCode d` belongs to `IsBoundedC2`. -/
theorem isBoundedC2_testFnEval (c : TestFnCode d) : IsBoundedC2 (testFnEval c) := by
  cases c with
  | constOne => exact isBoundedC2_one d
  | cutoff R => exact isBoundedC2_radialCutoff (by positivity)
  | gauss l => exact isBoundedC2_gaussianCombEval l

private lemma exists_norm_iteratedFDeriv_le_unitRadialCutoff (k : ℕ) (hk : 1 ≤ k) :
    ∃ C ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ k (unitRadialCutoff (d := d)) x‖ ≤ C := by
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
      ‖iteratedFDeriv ℝ k (unitRadialCutoff (d := d)) y‖) :=
    ((contDiff_unitRadialCutoff (n := k)).continuous_iteratedFDeriv le_rfl).norm
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 2).exists_bound_of_continuousOn
      hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ 2
  · have h := hC x (mem_closedBall_zero_iff.mpr hx)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  · push Not at hx
    have hev : (unitRadialCutoff (d := d)) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards
        [(isOpen_lt continuous_const continuous_norm).mem_nhds (by linarith : 1 < ‖x‖)]
        with y hy
      exact unitRadialCutoff_eq_one_of_le_norm hy.le
    have heq := (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev k).eq_of_nhds
    rw [heq, iteratedFDeriv_const_of_ne (by omega : k ≠ 0)]
    simp

/-- Uniform `O(R⁻²)` bound on the full second Fréchet derivative of `covRadialCutoff R`. -/
theorem exists_radialCutoff_iteratedFDeriv_two_bound (d : ℕ) :
    ∃ C₂ ≥ 0, ∀ {R : ℝ}, 0 < R → ∀ x : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ 2 (covRadialCutoff R) x‖ ≤ C₂ / R ^ 2 := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_iteratedFDeriv_le_unitRadialCutoff (d := d) 2 (by norm_num)
  refine ⟨C, hC, fun {R} hR x ↦ ?_⟩
  let e : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    R⁻¹ • ContinuousLinearMap.id ℝ _
  have hfun : covRadialCutoff R = unitRadialCutoff ∘ e := rfl
  rw [hfun, e.iteratedFDeriv_comp_right (contDiff_unitRadialCutoff (n := 2)) x le_rfl]
  have hnorm := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ 2 (unitRadialCutoff (d := d)) (e x)) (fun _ : Fin 2 ↦ e)
  refine hnorm.trans ?_
  have he_le : ‖e‖ ≤ R⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hR.le) fun v ↦ ?_
    simp only [e, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    exact le_rfl
  have hprod : ∏ _i : Fin 2, ‖e‖ ≤ (R⁻¹) ^ 2 := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) he_le 2
  calc ‖iteratedFDeriv ℝ 2 (unitRadialCutoff (d := d)) (e x)‖ * ∏ _i : Fin 2, ‖e‖
      ≤ C * (R⁻¹) ^ 2 :=
        mul_le_mul (hbd (e x)) hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hC
    _ = C / R ^ 2 := by rw [inv_pow, div_eq_mul_inv]

/-- Global uniform third-derivative bound for every test function in `TestFnCode d`. -/
theorem exists_norm_iteratedFDeriv_three_le_testFnEval (c : TestFnCode d) :
    ∃ C₃ ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ 3 (testFnEval c) x‖ ≤ C₃ := by
  cases c with
  | constOne =>
    refine ⟨0, le_rfl, fun x ↦ ?_⟩
    change ‖iteratedFDeriv ℝ 3 (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) x‖ ≤ 0
    simp [iteratedFDeriv_const_of_ne (by decide : (3 : ℕ) ≠ 0)]
  | cutoff R =>
    obtain ⟨C, hC, hbd⟩ :=
      exists_norm_iteratedFDeriv_le_unitRadialCutoff (d := d) 3 (by norm_num)
    set r : ℝ := (R : ℝ) + 1
    have hr : 0 < r := by positivity
    refine ⟨C * (r⁻¹) ^ 3, by positivity, fun x ↦ ?_⟩
    let e : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      r⁻¹ • ContinuousLinearMap.id ℝ _
    have hfun : testFnEval (.cutoff R) = unitRadialCutoff ∘ e := rfl
    rw [hfun, e.iteratedFDeriv_comp_right (contDiff_unitRadialCutoff (n := 3)) x le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _
      (fun _ : Fin 3 ↦ e)).trans ?_
    have he_le : ‖e‖ ≤ r⁻¹ :=
      ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hr.le) fun v ↦ by
        simp only [e, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
          Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
        exact le_rfl
    have hprod : ∏ _i : Fin 3, ‖e‖ ≤ (r⁻¹) ^ 3 := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg _) he_le 3
    exact mul_le_mul (hbd (e x)) hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hC
  | gauss l => exact exists_norm_iteratedFDeriv_le_gaussianCombEval l 3

/-- Radial monotonicity: `covRadialCutoff R` is nondecreasing in `‖x‖`. -/
theorem covRadialCutoff_mono_norm {R : ℝ} (hR : 0 < R) {x y : EuclideanSpace ℝ (Fin d)}
    (hxy : ‖x‖ ≤ ‖y‖) : covRadialCutoff R x ≤ covRadialCutoff R y := by
  refine Real.smoothTransition.monotone ?_
  have hsm : ‖R⁻¹ • x‖ ≤ ‖R⁻¹ • y‖ := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    exact mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr hR.le)
  have hsq : ‖R⁻¹ • x‖ ^ 2 ≤ ‖R⁻¹ • y‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsm 2
  linarith

private lemma exists_decay_sq_gaussianCombEval (l : List (GaussianAtom d)) (k : ℕ) :
    ∃ C ≥ 0, ∃ R₀ ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d), R₀ ≤ ‖x‖ →
      (1 + ‖x‖) ^ 2 * ‖iteratedFDeriv ℝ k (gaussianCombEval l) x‖ ≤ C := by
  induction l with
  | nil =>
    refine ⟨0, le_rfl, 0, le_rfl, fun x _ ↦ ?_⟩
    have h0 : gaussianCombEval ([] : List (GaussianAtom d)) = fun _ ↦ (0 : ℝ) := rfl
    rw [h0]
    cases k with
    | zero => simp
    | succ k => simp
  | cons a l ih =>
    obtain ⟨C₁, hC₁, hbd₁⟩ := exists_decay_norm_iteratedFDeriv_heatKernel (d := d)
      (atomTime a.scale) (atomTime_pos a.scale) k 2
    obtain ⟨C₂, hC₂, R₂, hR₂, hbd₂⟩ := ih
    set q := atomCenter a.center
    refine ⟨4 * |(a.coeff : ℝ)| * C₁ + C₂, by positivity, max (2 * ‖q‖) R₂,
      le_trans hR₂ (le_max_right _ _), fun x hx ↦ ?_⟩
    have hx_q : 2 * ‖q‖ ≤ ‖x‖ := (le_max_left _ _).trans hx
    have hx_R₂ : R₂ ≤ ‖x‖ := (le_max_right _ _).trans hx
    have hfun : gaussianCombEval (a :: l) = gaussianAtomEval a + gaussianCombEval l := rfl
    rw [hfun, iteratedFDeriv_add_apply ((contDiff_gaussianAtomEval a (n := k)).contDiffAt)
      ((contDiff_gaussianCombEval l (n := k)).contDiffAt)]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)).trans ?_
    rw [mul_add]
    refine add_le_add ?_ (hbd₂ x hx_R₂)
    let g : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ TauCeti.heatKernel (atomTime a.scale) (y - q)
    have hg_cd : ContDiffAt ℝ k g x :=
      ((TauCeti.contDiff_heatKernel (k := k) (atomTime a.scale)).comp
        (contDiff_id.sub contDiff_const)).contDiffAt
    have hsm : gaussianAtomEval a = (a.coeff : ℝ) • g := rfl
    rw [hsm, iteratedFDeriv_const_smul_apply hg_cd, norm_smul, Real.norm_eq_abs]
    dsimp only [g]
    rw [norm_iteratedFDeriv_comp_sub_const]
    have htri : ‖x‖ ≤ 2 * ‖x - q‖ := by
      have h1 : ‖x‖ - ‖q‖ ≤ ‖x - q‖ := norm_sub_norm_le x q
      linarith
    have hsq_le : (1 + ‖x‖) ^ 2 ≤ 4 * (1 + ‖x - q‖) ^ 2 := by
      have h1 : 1 + ‖x‖ ≤ 2 * (1 + ‖x - q‖) := by linarith
      nlinarith [norm_nonneg x, norm_nonneg (x - q)]
    calc (1 + ‖x‖) ^ 2 * (|(a.coeff : ℝ)| * ‖iteratedFDeriv ℝ k
            (TauCeti.heatKernel (atomTime a.scale)) (x - q)‖)
        ≤ (4 * (1 + ‖x - q‖) ^ 2) * (|(a.coeff : ℝ)| * ‖iteratedFDeriv ℝ k
            (TauCeti.heatKernel (atomTime a.scale)) (x - q)‖) :=
          mul_le_mul_of_nonneg_right hsq_le (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      _ = 4 * |(a.coeff : ℝ)| * ((1 + ‖x - q‖) ^ 2 * ‖iteratedFDeriv ℝ k
            (TauCeti.heatKernel (atomTime a.scale)) (x - q)‖) := by ring
      _ ≤ 4 * |(a.coeff : ℝ)| * C₁ :=
          mul_le_mul_of_nonneg_left (hbd₁ (x - q)) (by positivity)

/-- Every `gaussianCombEval l` vanishes at infinity. -/
theorem tendsto_zero_at_infinity_gaussianCombEval (l : List (GaussianAtom d)) :
    ∀ ε > 0, ∃ R > 0, ∀ x : EuclideanSpace ℝ (Fin d),
      R ≤ ‖x‖ → |gaussianCombEval l x| ≤ ε := by
  obtain ⟨C, hC, R₀, hR₀, hbd⟩ := exists_decay_sq_gaussianCombEval l 0
  intro ε hε
  refine ⟨max R₀ (Real.sqrt (C / ε) + 1), by positivity, fun x hx ↦ ?_⟩
  have h1 := hbd x ((le_max_left _ _).trans hx)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
  have h2 : Real.sqrt (C / ε) + 1 ≤ ‖x‖ := (le_max_right _ _).trans hx
  have hsq : C / ε ≤ (1 + ‖x‖) ^ 2 := by
    have hpos : 0 ≤ Real.sqrt (C / ε) := Real.sqrt_nonneg _
    have hle : Real.sqrt (C / ε) ≤ 1 + ‖x‖ := by linarith
    calc C / ε = (Real.sqrt (C / ε)) ^ 2 := (Real.sq_sqrt (div_nonneg hC hε.le)).symm
      _ ≤ (1 + ‖x‖) ^ 2 := pow_le_pow_left₀ hpos hle 2
  have hpos2 : 0 < (1 + ‖x‖) ^ 2 := by positivity
  rw [div_le_iff₀ hε] at hsq
  have : (1 + ‖x‖) ^ 2 * |gaussianCombEval l x| ≤ (1 + ‖x‖) ^ 2 * ε := by nlinarith
  exact le_of_mul_le_mul_left this hpos2

/-- Far-field decay of `fderiv` and `Δ` for every `TestFnCode d`, ensuring boundary
finite-difference errors vanish uniformly as the spatial box radius `n + 1 → ∞`. -/
theorem boundary_decay_testFnEval (c : TestFnCode d) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x : EuclideanSpace ℝ (Fin d),
      ((n : ℝ) + 1) / 2 ≤ ‖x‖ →
      ((n : ℝ) + 1) * ‖fderiv ℝ (testFnEval c) x‖ ≤ ε ∧
        |Δ (testFnEval c) x| ≤ ε := by
  intro ε hε
  cases c with
  | constOne =>
    refine ⟨0, fun _ _ x _ ↦ ?_⟩
    change _ * ‖fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) x‖ ≤ ε ∧
      |Δ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) x| ≤ ε
    simp [hε.le]
  | cutoff R =>
    refine ⟨2 * (R + 2), fun n hn x hx ↦ ?_⟩
    have hr : (0 : ℝ) < (R : ℝ) + 1 := by positivity
    have hx_gt : (R : ℝ) + 1 < ‖x‖ := by
      have : (2 * (R + 2) : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hev : covRadialCutoff ((R : ℝ) + 1) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx_gt] with y hy
      exact covRadialCutoff_eq_one_of_le_norm hr hy.le
    rw [show testFnEval (.cutoff R) = covRadialCutoff ((R : ℝ) + 1) from rfl,
      hev.fderiv_eq, (laplacian_congr_nhds hev).eq_of_nhds]
    simp [hε.le]
  | gauss l =>
    obtain ⟨C₁, hC₁, R₁, _, hbd₁⟩ := exists_decay_sq_gaussianCombEval l 1
    obtain ⟨C₂, hC₂, R₂, _, hbd₂⟩ := exists_decay_sq_gaussianCombEval l 2
    set M := (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)
    set B := max (2 * max R₁ R₂) (max (4 * C₁ / ε) (4 * M * C₂ / ε))
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt B
    refine ⟨N₀, fun n hn x hx ↦ ?_⟩
    have hn_gt : B < (n : ℝ) := hN₀.trans_le (Nat.cast_le.mpr hn)
    have hR₁ : R₁ ≤ ‖x‖ := by
      have h1 : 2 * max R₁ R₂ ≤ B := le_max_left _ _
      have h2 : R₁ ≤ max R₁ R₂ := le_max_left _ _
      linarith
    have hR₂ : R₂ ≤ ‖x‖ := by
      have h1 : 2 * max R₁ R₂ ≤ B := le_max_left _ _
      have h2 : R₂ ≤ max R₁ R₂ := le_max_right _ _
      linarith
    have h1 := hbd₁ x hR₁
    rw [← norm_fderiv_eq_iteratedFDeriv_one] at h1
    have h2 := hbd₂ x hR₂
    have hsq_lb : (((n : ℝ) + 1) / 2) ^ 2 ≤ (1 + ‖x‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    constructor
    · change ((n : ℝ) + 1) * ‖fderiv ℝ (gaussianCombEval l) x‖ ≤ ε
      have hmul : ((n : ℝ) + 1) ^ 2 / 4 * ‖fderiv ℝ (gaussianCombEval l) x‖ ≤ C₁ := by
        have hstep : (((n : ℝ) + 1) / 2) ^ 2 * ‖fderiv ℝ (gaussianCombEval l) x‖ ≤ C₁ :=
          (mul_le_mul_of_nonneg_right hsq_lb (norm_nonneg _)).trans h1
        linarith
      have hC₁_le : 4 * C₁ / ε ≤ (n : ℝ) + 1 := by
        have : 4 * C₁ / ε ≤ B := (le_max_left _ _).trans (le_max_right _ _)
        linarith
      have h4 : 4 * C₁ ≤ ((n : ℝ) + 1) * ε := (div_le_iff₀ hε).mp hC₁_le
      have hpos : 0 < (n : ℝ) + 1 := by positivity
      nlinarith
    · change |Δ (gaussianCombEval l) x| ≤ ε
      have hΔ := (abs_laplacian_le_finrank_mul_iteratedFDeriv_two (f := gaussianCombEval l) x)
      have hmul : (((n : ℝ) + 1) / 2) ^ 2 * |Δ (gaussianCombEval l) x| ≤ M * C₂ := by
        calc (((n : ℝ) + 1) / 2) ^ 2 * |Δ (gaussianCombEval l) x|
            ≤ (1 + ‖x‖) ^ 2 * (M * ‖iteratedFDeriv ℝ 2 (gaussianCombEval l) x‖) :=
              mul_le_mul hsq_lb hΔ (abs_nonneg _) (sq_nonneg _)
          _ = M * ((1 + ‖x‖) ^ 2 * ‖iteratedFDeriv ℝ 2 (gaussianCombEval l) x‖) := by ring
          _ ≤ M * C₂ := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      have hmul' : ((n : ℝ) + 1) ^ 2 * |Δ (gaussianCombEval l) x| ≤ 4 * M * C₂ := by
        have heq : ((n : ℝ) + 1) ^ 2 = 4 * (((n : ℝ) + 1) / 2) ^ 2 := by ring
        rw [heq, mul_assoc]; linarith
      have hC₂_le : 4 * M * C₂ / ε ≤ (n : ℝ) + 1 := by
        have : 4 * M * C₂ / ε ≤ B := (le_max_right _ _).trans (le_max_right _ _)
        linarith
      have h4 : 4 * M * C₂ ≤ ((n : ℝ) + 1) * ε := (div_le_iff₀ hε).mp hC₂_le
      have hge1 : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h5 : ((n : ℝ) + 1) * |Δ (gaussianCombEval l) x| ≤
          ((n : ℝ) + 1) ^ 2 * |Δ (gaussianCombEval l) x| :=
        mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
      nlinarith

/-- The Laplacian of every test function in `TestFnCode d` vanishes at infinity. -/
theorem tendsto_zero_at_infinity_laplacian_testFnEval (c : TestFnCode d) :
    ∀ ε > 0, ∃ R > 0, ∀ x : EuclideanSpace ℝ (Fin d),
      R ≤ ‖x‖ → |Δ (testFnEval c) x| ≤ ε := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := boundary_decay_testFnEval c ε hε
  exact ⟨((N₀ : ℝ) + 1) / 2, by positivity, fun x hx ↦ (hN₀ N₀ le_rfl x hx).2⟩

end TestFnRegularity

/-! ### 3. Second-Order Finite-Difference Laplacian Bounds -/

section FiniteDifference

variable {d : ℕ}

private lemma abs_secondDiff_oneD_le {g : ℝ → ℝ} {C₂ : ℝ} (hg : ContDiff ℝ 2 g)
    (hC₂ : 0 ≤ C₂) (hbd : ∀ s, |deriv (deriv g) s| ≤ C₂) {h : ℝ} (hh : 0 < h) :
    |g h + g (-h) - 2 * g 0| ≤ 2 * C₂ * h ^ 2 := by
  let ψ : ℝ → ℝ := fun s ↦ g s + g (-s) - 2 * g 0
  let ψ' : ℝ → ℝ := fun s ↦ deriv g s - deriv g (-s)
  let ψ'' : ℝ → ℝ := fun s ↦ deriv (deriv g) s + deriv (deriv g) (-s)
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg2 : Differentiable ℝ (deriv g) := hg.differentiable_deriv_two
  have hψ1 : ∀ s, HasDerivAt ψ (ψ' s) s := fun s ↦ by
    have h1 := (hg1 s).hasDerivAt
    have h2 : HasDerivAt (fun u ↦ g (-u)) (-deriv g (-s)) s := by
      simpa only [Function.comp_def, mul_neg, mul_one] using
        (hg1 (-s)).hasDerivAt.comp s (hasDerivAt_neg s)
    simpa only [ψ, ψ', sub_eq_add_neg, add_zero, neg_zero] using
      (h1.fun_add h2).fun_sub (hasDerivAt_const s (2 * g 0))
  have hψ2 : ∀ s, HasDerivAt ψ' (ψ'' s) s := fun s ↦ by
    have h1 := (hg2 s).hasDerivAt
    have h2 : HasDerivAt (fun u ↦ deriv g (-u)) (-deriv (deriv g) (-s)) s := by
      simpa only [Function.comp_def, mul_neg, mul_one] using
        (hg2 (-s)).hasDerivAt.comp s (hasDerivAt_neg s)
    simpa only [ψ', ψ'', sub_neg_eq_add] using h1.fun_sub h2
  have hbd2 : ∀ s, ‖deriv ψ' s‖ ≤ 2 * C₂ := fun s ↦ by
    rw [(hψ2 s).deriv, Real.norm_eq_abs]
    linarith [abs_add_le (deriv (deriv g) s) (deriv (deriv g) (-s)), hbd s, hbd (-s)]
  have hbd1 : ∀ s ∈ Icc (0 : ℝ) h, ‖deriv ψ s‖ ≤ 2 * C₂ * h := fun s hs ↦ by
    rw [(hψ1 s).deriv, Real.norm_eq_abs]
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := ψ') (s := Icc 0 s)
      (fun u _ ↦ (hψ2 u).differentiableAt) (fun u _ ↦ hbd2 u) (convex_Icc 0 s)
      (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
    have h0 : ψ' 0 = 0 := by simp [ψ']
    rw [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left hs.2 (by positivity))
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := ψ) (s := Icc 0 h)
    (fun u _ ↦ (hψ1 u).differentiableAt) hbd1 (convex_Icc 0 h)
    (left_mem_Icc.mpr hh.le) (right_mem_Icc.mpr hh.le)
  have h0 : ψ 0 = 0 := by simp [ψ]; ring
  rw [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos hh] at hmvt
  linarith

private lemma abs_secondDiff_sub_deriv2_oneD_le {g : ℝ → ℝ} {C₃ : ℝ}
    (hg : ContDiff ℝ 3 g) (hC₃ : 0 ≤ C₃)
    (hbd : ∀ s, |deriv (deriv (deriv g)) s| ≤ C₃) {h : ℝ} (hh : 0 < h) :
    |(g h + g (-h) - 2 * g 0) / h ^ 2 - deriv (deriv g) 0| ≤ 2 * C₃ * h := by
  let φ : ℝ → ℝ := fun s ↦ g s + g (-s) - 2 * g 0 - s ^ 2 * deriv (deriv g) 0
  let φ' : ℝ → ℝ := fun s ↦ deriv g s - deriv g (-s) - 2 * s * deriv (deriv g) 0
  let φ'' : ℝ → ℝ :=
    fun s ↦ deriv (deriv g) s + deriv (deriv g) (-s) - 2 * deriv (deriv g) 0
  let φ''' : ℝ → ℝ := fun s ↦ deriv (deriv (deriv g)) s - deriv (deriv (deriv g)) (-s)
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hdg : ContDiff ℝ 2 (deriv g) := hg.deriv'
  have hg2 : Differentiable ℝ (deriv g) := hdg.differentiable (by norm_num)
  have hg3 : Differentiable ℝ (deriv (deriv g)) := hdg.differentiable_deriv_two
  have hφ1 : ∀ s, HasDerivAt φ (φ' s) s := fun s ↦ by
    have h1 := (hg1 s).hasDerivAt
    have h2 : HasDerivAt (fun u ↦ g (-u)) (-deriv g (-s)) s := by
      simpa only [Function.comp_def, mul_neg, mul_one] using
        (hg1 (-s)).hasDerivAt.comp s (hasDerivAt_neg s)
    have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 2 * deriv (deriv g) 0)
        (2 * s * deriv (deriv g) 0) s := by
      simpa [pow_one] using (hasDerivAt_pow 2 s).mul_const (deriv (deriv g) 0)
    have h12 := ((h1.fun_add h2).fun_sub (hasDerivAt_const s (2 * g 0))).fun_sub h3
    convert h12 using 1; ring
  have hφ2 : ∀ s, HasDerivAt φ' (φ'' s) s := fun s ↦ by
    have h1 := (hg2 s).hasDerivAt
    have h2 : HasDerivAt (fun u ↦ deriv g (-u)) (-deriv (deriv g) (-s)) s := by
      simpa only [Function.comp_def, mul_neg, mul_one] using
        (hg2 (-s)).hasDerivAt.comp s (hasDerivAt_neg s)
    have h3 : HasDerivAt (fun u : ℝ ↦ 2 * u * deriv (deriv g) 0) (2 * deriv (deriv g) 0) s := by
      simpa using ((hasDerivAt_id s).const_mul 2).mul_const (deriv (deriv g) 0)
    have h12 := (h1.fun_sub h2).fun_sub h3
    convert h12 using 1; ring
  have hφ3 : ∀ s, HasDerivAt φ'' (φ''' s) s := fun s ↦ by
    have h1 := (hg3 s).hasDerivAt
    have h2 : HasDerivAt (fun u ↦ deriv (deriv g) (-u)) (-deriv (deriv (deriv g)) (-s)) s := by
      simpa only [Function.comp_def, mul_neg, mul_one] using
        (hg3 (-s)).hasDerivAt.comp s (hasDerivAt_neg s)
    have h12 := (h1.fun_add h2).fun_sub (hasDerivAt_const s (2 * deriv (deriv g) 0))
    convert h12 using 1; ring
  have hbd3 : ∀ s, ‖deriv φ'' s‖ ≤ 2 * C₃ := fun s ↦ by
    rw [(hφ3 s).deriv, Real.norm_eq_abs]
    linarith [abs_sub (deriv (deriv (deriv g)) s) (deriv (deriv (deriv g)) (-s)), hbd s, hbd (-s)]
  have hbd2 : ∀ s ∈ Icc (0 : ℝ) h, ‖deriv φ' s‖ ≤ 2 * C₃ * s := fun s hs ↦ by
    rw [(hφ2 s).deriv, Real.norm_eq_abs]
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := φ'') (s := Icc 0 s)
      (fun u _ ↦ (hφ3 u).differentiableAt) (fun u _ ↦ hbd3 u) (convex_Icc 0 s)
      (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
    have h0 : φ'' 0 = 0 := by simp [φ'']; ring
    rw [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hmvt
    exact hmvt
  have hbd1 : ∀ s ∈ Icc (0 : ℝ) h, ‖deriv φ s‖ ≤ 2 * C₃ * h ^ 2 := fun s hs ↦ by
    rw [(hφ1 s).deriv, Real.norm_eq_abs]
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := φ') (s := Icc 0 s)
      (fun u _ ↦ (hφ2 u).differentiableAt)
      (fun u hu ↦ (hbd2 u ⟨hu.1, hu.2.trans hs.2⟩).trans
        (mul_le_mul_of_nonneg_left (hu.2.trans hs.2) (by positivity)))
      (convex_Icc 0 s) (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
    have h0 : φ' 0 = 0 := by simp [φ']
    rw [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hmvt
    calc |φ' s| ≤ 2 * C₃ * h * s := hmvt
      _ ≤ 2 * C₃ * h * h := mul_le_mul_of_nonneg_left hs.2 (by positivity)
      _ = 2 * C₃ * h ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := φ) (s := Icc 0 h)
    (fun u _ ↦ (hφ1 u).differentiableAt) hbd1 (convex_Icc 0 h)
    (left_mem_Icc.mpr hh.le) (right_mem_Icc.mpr hh.le)
  have h0 : φ 0 = 0 := by simp [φ]; ring
  rw [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos hh] at hmvt
  have hdiv : (g h + g (-h) - 2 * g 0) / h ^ 2 - deriv (deriv g) 0 = φ h / h ^ 2 := by
    dsimp only [φ]; field_simp [hh.ne']
  rw [hdiv, abs_div, abs_of_pos (sq_pos_of_pos hh), div_le_iff₀ (sq_pos_of_pos hh)]
  linarith

private lemma deriv_line {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f)
    (x v : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    deriv (fun r : ℝ ↦ f (x + r • v)) s = fderiv ℝ f (x + s • v) v := by
  have h1 : HasDerivAt (fun r : ℝ ↦ x + r • v) v s := by
    simpa only [zero_add, one_smul] using
      (hasDerivAt_const s x).fun_add ((hasDerivAt_id' s).smul_const v)
  exact ((hf (x + s • v)).hasFDerivAt.comp_hasDerivAt s h1).deriv

private lemma deriv_deriv_line {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (x v : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    deriv (deriv (fun r : ℝ ↦ f (x + r • v))) s =
      iteratedFDeriv ℝ 2 f (x + s • v) ![v, v] := by
  have h1 : deriv (fun r : ℝ ↦ f (x + r • v)) = fun r ↦ fderiv ℝ f (x + r • v) v :=
    funext fun r ↦ deriv_line (hf.differentiable (by norm_num)) x v r
  rw [h1]
  have hd : DifferentiableAt ℝ (fderiv ℝ f) (x + s • v) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (x + s • v)
  have hline : HasDerivAt (fun r : ℝ ↦ x + r • v) v s := by
    simpa only [zero_add, one_smul] using
      (hasDerivAt_const s x).fun_add ((hasDerivAt_id' s).smul_const v)
  have hcomp : HasDerivAt (fun r : ℝ ↦ fderiv ℝ f (x + r • v) v)
      (fderiv ℝ (fderiv ℝ f) (x + s • v) v v) s := by
    have ha := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt (x := fderiv ℝ f (x + s • v))
    exact (ha.comp _ hd.hasFDerivAt).comp_hasDerivAt s hline
  simp [hcomp.deriv, iteratedFDeriv_two_apply]

private lemma deriv_deriv_deriv_line {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 3 f) (x v : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    deriv (deriv (deriv (fun r : ℝ ↦ f (x + r • v)))) s =
      iteratedFDeriv ℝ 3 f (x + s • v) ![v, v, v] := by
  have h1 : deriv (deriv (fun r : ℝ ↦ f (x + r • v))) =
      fun r ↦ iteratedFDeriv ℝ 2 f (x + r • v) ![v, v] :=
    funext fun r ↦ deriv_deriv_line (hf.of_le (by norm_num)) x v r
  rw [h1]
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 f) (x + s • v) :=
    (hf.iteratedFDeriv_right (i := 2) (m := 1) (by norm_num)).differentiable one_ne_zero
      (x + s • v)
  have hline : HasDerivAt (fun r : ℝ ↦ x + r • v) v s := by
    simpa only [zero_add, one_smul] using
      (hasDerivAt_const s x).fun_add ((hasDerivAt_id' s).smul_const v)
  have hcomp : HasDerivAt (fun r : ℝ ↦ iteratedFDeriv ℝ 2 f (x + r • v) ![v, v])
      (fderiv ℝ (iteratedFDeriv ℝ 2 f) (x + s • v) v ![v, v]) s := by
    have ha := (ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d)) ℝ ![v, v]).hasFDerivAt
      (x := iteratedFDeriv ℝ 2 f (x + s • v))
    exact (ha.comp _ hd.hasFDerivAt).comp_hasDerivAt s hline
  rw [hcomp.deriv, iteratedFDeriv_succ_apply_left]
  simp only [Matrix.cons_val_zero]
  congr 1

/-- Second-order centered finite difference approximation of the Euclidean Laplacian along the
standard coordinate axes `EuclideanSpace.basisFun (Fin d) ℝ`. -/
theorem abs_secondDiff_sub_laplacian_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {C₃ : ℝ}
    (hf : ContDiff ℝ 3 f) (hC₃ : 0 ≤ C₃)
    (hbd : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ C₃)
    (x : EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 < h) :
    |∑ i : Fin d, (f (x + h • EuclideanSpace.basisFun (Fin d) ℝ i) +
        f (x - h • EuclideanSpace.basisFun (Fin d) ℝ i) - 2 * f x) / h ^ 2 - Δ f x| ≤
      2 * (d : ℝ) * C₃ * h := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hΔ : Δ f x = ∑ i : Fin d, iteratedFDeriv ℝ 2 f x ![b i, b i] := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  rw [hΔ, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i : Fin d, |(f (x + h • b i) + f (x - h • b i) - 2 * f x) / h ^ 2 -
      iteratedFDeriv ℝ 2 f x ![b i, b i]| ≤ 2 * C₃ * h := fun i ↦ by
    let g : ℝ → ℝ := fun r ↦ f (x + r • b i)
    have hg : ContDiff ℝ 3 g := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
    have hbd_g : ∀ s, |deriv (deriv (deriv g)) s| ≤ C₃ := fun s ↦ by
      rw [deriv_deriv_deriv_line hf x (b i) s, ← Real.norm_eq_abs]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      have hprod :
          (∏ j : Fin 3,
            ‖(![b i, b i, b i] : Fin 3 → EuclideanSpace ℝ (Fin d)) j‖) = 1 := by
        simp [Fin.prod_univ_three, hbi]
      rw [hprod, mul_one]; exact hbd _
    have h20 : deriv (deriv g) 0 = iteratedFDeriv ℝ 2 f x ![b i, b i] := by
      simpa [g] using deriv_deriv_line (hf.of_le (by norm_num)) x (b i) 0
    have hneg : g (-h) = f (x - h • b i) := by simp [g, sub_eq_add_neg]
    have h0 : g 0 = f x := by simp [g]
    have h1 := abs_secondDiff_sub_deriv2_oneD_le hg hC₃ hbd_g hh
    simpa only [g, hneg, h0, h20] using h1
  calc ∑ i : Fin d, |(f (x + h • b i) + f (x - h • b i) - 2 * f x) / h ^ 2 -
          iteratedFDeriv ℝ 2 f x ![b i, b i]|
      ≤ ∑ _i : Fin d, (2 * C₃ * h) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 2 * (d : ℝ) * C₃ * h := by simp; ring

/-- Uniform `O(R⁻² h²)` bound on the second-order coordinate difference of `covRadialCutoff R`. -/
theorem exists_secondDiff_radialCutoff_bound (d : ℕ) :
    ∃ C₂ ≥ 0, ∀ {R : ℝ}, 0 < R → ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d)
      {h : ℝ}, 0 < h →
      |covRadialCutoff R (x + h • EuclideanSpace.basisFun (Fin d) ℝ i) +
        covRadialCutoff R (x - h • EuclideanSpace.basisFun (Fin d) ℝ i) -
        2 * covRadialCutoff R x| ≤ (C₂ / R ^ 2) * h ^ 2 := by
  obtain ⟨C, hC, hbd⟩ := exists_radialCutoff_iteratedFDeriv_two_bound d
  refine ⟨2 * C, by positivity, fun {R} hR x i {h} hh ↦ ?_⟩
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let g : ℝ → ℝ := fun r ↦ covRadialCutoff R (x + r • b i)
  have hg : ContDiff ℝ 2 g :=
    (contDiff_radialCutoff R).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
  have hbd_g : ∀ s, |deriv (deriv g) s| ≤ C / R ^ 2 := fun s ↦ by
    rw [deriv_deriv_line (contDiff_radialCutoff R) x (b i) s, ← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have hprod :
        (∏ j : Fin 2, ‖(![b i, b i] : Fin 2 → EuclideanSpace ℝ (Fin d)) j‖) = 1 := by
      simp [Fin.prod_univ_two, hbi]
    rw [hprod, mul_one]; exact hbd hR _
  have hneg : g (-h) = covRadialCutoff R (x - h • b i) := by simp [g, sub_eq_add_neg]
  have h0 : g 0 = covRadialCutoff R x := by simp [g]
  have h1 := abs_secondDiff_oneD_le hg (div_nonneg hC (sq_nonneg R)) hbd_g hh
  simpa only [g, hneg, h0, mul_div_assoc] using h1

end FiniteDifference

/-! ### 4. Density of Rational Gaussian Combinations in `C_c`, `C_c²`, and `C_0` -/

section GaussianDensity

variable {d : ℕ}

private lemma uniform_tendsto_heatSemigroupApply_of_compactSupport
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) :
    ∀ ε > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ x : EuclideanSpace ℝ (Fin d),
      |heatSemigroupApply ⟨atomTime k, (atomTime_pos k).le⟩ f x - f x| ≤ ε := by
  obtain ⟨M, hM⟩ := hf_supp.exists_bound_of_continuous hf_cont
  have hM' : ∀ x, |f x| ≤ max M 0 := fun x ↦ by
    have := hM x; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  have huc : UniformContinuous f := hf_supp.uniformContinuous_of_continuous hf_cont
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  have htail : Tendsto (fun k : ℕ ↦
      ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ,
        TauCeti.heatKernel (atomTime k) y) atTop (𝓝 0) := by
    have hbd_int : ∀ k : ℕ, ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ,
        TauCeti.heatKernel (atomTime k) y ≤
        (1 / δ ^ 2) * ∫ y : EuclideanSpace ℝ (Fin d),
          ‖y‖ ^ 2 * TauCeti.heatKernel (atomTime k) y :=
      fun k ↦ by
        have ht : 0 < atomTime k := atomTime_pos k
        obtain ⟨C, _, hC⟩ := TauCeti.exists_norm_rpow_mul_heatKernel_le
          (E := EuclideanSpace ℝ (Fin d)) (show (0 : ℝ) ≤ 2 by norm_num)
        have hint2 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
            ‖y‖ ^ 2 * TauCeti.heatKernel (atomTime k) y) := by
          refine ((TauCeti.integrable_heatKernel (by positivity : 0 < 2 * atomTime k)).const_mul
            (C * (atomTime k) ^ ((2 : ℝ) / 2))).mono'
            ((continuous_norm.pow 2).mul (TauCeti.contDiff_heatKernel (k := 0) _).continuous
              ).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
            (TauCeti.heatKernel_pos ht y).le)]
          simpa [Real.rpow_two, mul_assoc] using hC (atomTime k) ht y
        have hsub : ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ,
            TauCeti.heatKernel (atomTime k) y ≤
            ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ,
              (1 / δ ^ 2) * (‖y‖ ^ 2 * TauCeti.heatKernel (atomTime k) y) := by
          refine setIntegral_mono_on (TauCeti.integrable_heatKernel ht).integrableOn
            (hint2.const_mul _).integrableOn Metric.isOpen_ball.isClosed_compl.measurableSet
            fun y hy ↦ ?_
          rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hy
          have hsq : δ ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ hδ_pos.le hy 2
          have h1 : 1 ≤ ‖y‖ ^ 2 / δ ^ 2 := (one_le_div (sq_pos_of_pos hδ_pos)).mpr hsq
          have hk_nn := (TauCeti.heatKernel_pos ht y).le
          rw [one_div, ← mul_assoc, inv_mul_eq_div]
          nlinarith
        refine hsub.trans ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hint2
          (ae_of_all _ fun y ↦ mul_nonneg (sq_nonneg _) (TauCeti.heatKernel_pos ht y).le))
          (by positivity)
    obtain ⟨C, hCpos, hC⟩ := TauCeti.exists_norm_rpow_mul_heatKernel_le
      (E := EuclideanSpace ℝ (Fin d)) (show (0 : ℝ) ≤ 2 by norm_num)
    have hupper : ∀ k : ℕ, ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ,
        TauCeti.heatKernel (atomTime k) y ≤ (C / δ ^ 2) * atomTime k := fun k ↦ by
      have ht : 0 < atomTime k := atomTime_pos k
      have h2t : 0 < 2 * atomTime k := by positivity
      have hint2 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
          ‖y‖ ^ 2 * TauCeti.heatKernel (atomTime k) y) := by
        refine ((TauCeti.integrable_heatKernel h2t).const_mul (C * atomTime k)).mono'
          ((continuous_norm.pow 2).mul (TauCeti.contDiff_heatKernel (k := 0) _).continuous
            ).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
          (TauCeti.heatKernel_pos ht y).le)]
        simpa [Real.rpow_two, mul_assoc] using hC (atomTime k) ht y
      have hle : ∫ y : EuclideanSpace ℝ (Fin d),
          ‖y‖ ^ 2 * TauCeti.heatKernel (atomTime k) y ≤ C * atomTime k := by
        calc ∫ y, ‖y‖ ^ 2 * TauCeti.heatKernel (atomTime k) y
            ≤ ∫ y, C * atomTime k * TauCeti.heatKernel (2 * atomTime k) y :=
              integral_mono hint2 ((TauCeti.integrable_heatKernel h2t).const_mul _) fun y ↦ by
                simpa [Real.rpow_two, mul_assoc] using hC (atomTime k) ht y
          _ = C * atomTime k := by
              rw [integral_const_mul, TauCeti.integral_heatKernel h2t, mul_one]
      calc ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ,
            TauCeti.heatKernel (atomTime k) y
          ≤ (1 / δ ^ 2) * (C * atomTime k) :=
            (hbd_int k).trans (mul_le_mul_of_nonneg_left hle (by positivity))
        _ = (C / δ ^ 2) * atomTime k := by ring
    refine squeeze_zero (fun k ↦ setIntegral_nonneg
      Metric.isOpen_ball.isClosed_compl.measurableSet
      fun y _ ↦ (TauCeti.heatKernel_pos (atomTime_pos k) y).le) hupper ?_
    have h0 : Tendsto atomTime atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [mul_zero] using h0.const_mul (C / δ ^ 2)
  set B := max M 0
  have hB : 0 ≤ B := le_max_right _ _
  have hev : ∀ᶠ k : ℕ in atTop,
      ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ,
        TauCeti.heatKernel (atomTime k) y < ε / (4 * (B + 1)) :=
    htail.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev
  refine ⟨k₀, fun k hk x ↦ ?_⟩
  have ht : 0 < atomTime k := atomTime_pos k
  set t_nn : ℝ≥0 := ⟨atomTime k, ht.le⟩
  have ht_nn : (0 : ℝ≥0) < t_nn := ht
  rw [heatSemigroupApply_of_pos ht_nn]
  change |(∫ y, TauCeti.heatKernel (atomTime k) (x - y) * f y) - f x| ≤ ε
  have hsub_eq : (∫ y, TauCeti.heatKernel (atomTime k) (x - y) * f y) - f x =
      ∫ z, TauCeti.heatKernel (atomTime k) z * (f (x - z) - f x) := by
    have h1 : ∫ y, TauCeti.heatKernel (atomTime k) (x - y) * f y =
        ∫ z, TauCeti.heatKernel (atomTime k) z * f (x - z) := by
      have := MeasureTheory.integral_sub_left_eq_self
        (fun z ↦ TauCeti.heatKernel (atomTime k) z * f (x - z)) volume x
      simpa only [sub_sub_cancel] using this
    have h2 : f x =
        ∫ z : EuclideanSpace ℝ (Fin d), TauCeti.heatKernel (atomTime k) z * f x := by
      rw [integral_mul_const, TauCeti.integral_heatKernel ht, one_mul]
    conv_lhs => rw [h1, h2]
    rw [← integral_sub]
    · congr 1; ext z; ring
    · exact ((TauCeti.integrable_heatKernel ht).mul_const B).mono'
        ((TauCeti.contDiff_heatKernel (k := 0) _).continuous.mul
          (hf_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos ht z)]
          exact mul_le_mul_of_nonneg_left (hM' _) (TauCeti.heatKernel_pos ht z).le)
    · exact (TauCeti.integrable_heatKernel ht).mul_const (f x)
  rw [hsub_eq]
  have hint_abs : Integrable (fun z ↦
      TauCeti.heatKernel (atomTime k) z * |f (x - z) - f x|) := by
    refine ((TauCeti.integrable_heatKernel ht).mul_const (2 * B)).mono'
      ((TauCeti.contDiff_heatKernel (k := 0) _).continuous.mul
        ((hf_cont.comp (continuous_const.sub continuous_id)).sub continuous_const).abs
        ).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (TauCeti.heatKernel_pos ht z).le (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_left (by linarith [abs_sub (f (x - z)) (f x), hM' (x - z), hM' x])
      (TauCeti.heatKernel_pos ht z).le
  have hnorm : |∫ z, TauCeti.heatKernel (atomTime k) z * (f (x - z) - f x)| ≤
      ∫ z, TauCeti.heatKernel (atomTime k) z * |f (x - z) - f x| := by
    refine Real.norm_eq_abs _ ▸ (norm_integral_le_integral_norm _).trans_eq ?_
    congr 1; ext z
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos ht z)]
  refine hnorm.trans ?_
  rw [← integral_add_compl
    (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin d))) (ε := δ)).measurableSet hint_abs]
  have h_in : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
      TauCeti.heatKernel (atomTime k) z * |f (x - z) - f x| ≤ ε / 2 := by
    calc ∫ z in Metric.ball 0 δ, TauCeti.heatKernel (atomTime k) z * |f (x - z) - f x|
        ≤ ∫ z in Metric.ball 0 δ, TauCeti.heatKernel (atomTime k) z * (ε / 2) := by
          refine setIntegral_mono_on hint_abs.integrableOn
            ((TauCeti.integrable_heatKernel ht).mul_const _).integrableOn
            Metric.isOpen_ball.measurableSet fun z hz ↦ ?_
          rw [Metric.mem_ball, dist_zero_right] at hz
          have hd : dist (x - z) x < δ := by simpa [dist_eq_norm] using hz
          exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (hδ hd).le)
            (TauCeti.heatKernel_pos ht z).le
      _ ≤ ∫ z : EuclideanSpace ℝ (Fin d), TauCeti.heatKernel (atomTime k) z * (ε / 2) :=
          setIntegral_le_integral ((TauCeti.integrable_heatKernel ht).mul_const _)
            (ae_of_all _ fun z ↦ mul_nonneg (TauCeti.heatKernel_pos ht z).le (by positivity))
      _ = ε / 2 := by rw [integral_mul_const, TauCeti.integral_heatKernel ht, one_mul]
  have h_out : ∫ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ,
      TauCeti.heatKernel (atomTime k) z * |f (x - z) - f x| ≤ ε / 2 := by
    calc ∫ z in (Metric.ball 0 δ)ᶜ, TauCeti.heatKernel (atomTime k) z * |f (x - z) - f x|
        ≤ ∫ z in (Metric.ball 0 δ)ᶜ, TauCeti.heatKernel (atomTime k) z * (2 * B) :=
          setIntegral_mono_on hint_abs.integrableOn
            ((TauCeti.integrable_heatKernel ht).mul_const _).integrableOn
            Metric.isOpen_ball.isClosed_compl.measurableSet fun z _ ↦
              mul_le_mul_of_nonneg_left
                (by linarith [abs_sub (f (x - z)) (f x), hM' (x - z), hM' x])
                (TauCeti.heatKernel_pos ht z).le
      _ = (∫ z in (Metric.ball 0 δ)ᶜ, TauCeti.heatKernel (atomTime k) z) * (2 * B) :=
          integral_mul_const _ _
      _ ≤ (ε / (4 * (B + 1))) * (2 * B) :=
          mul_le_mul_of_nonneg_right (hk₀ k hk).le (by positivity)
      _ ≤ ε / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
          nlinarith
  linarith

private lemma abs_kernel_conv_sub_riemann_le'
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f)
    {R : ℕ} (hR_pos : 0 < R)
    (hsupp : ∀ y : EuclideanSpace ℝ (Fin d), y ∈ tsupport f → ∀ i : Fin d,
      -(R : ℝ) ≤ y i ∧ y i < (R : ℝ))
    {m : ℕ} (hm_pos : 0 < m)
    {c : (Fin d → Fin m) → ℚ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ α : Fin d → Fin m,
      |(c α : ℝ) - ∫ y in {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d,
        -(R : ℝ) + ((α i).1 : ℝ) * ((2 * (R : ℝ)) / m) ≤ y i ∧
        y i < -(R : ℝ) + (((α i).1 : ℝ) + 1) * ((2 * (R : ℝ)) / m)}, f y| ≤ δ)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK_cont : Continuous K)
    {M_K L_K : ℝ} (hL_nn : 0 ≤ L_K) (hM_K : ∀ z, |K z| ≤ M_K)
    (hL_K : ∀ z₁ z₂, |K z₁ - K z₂| ≤ L_K * ‖z₁ - z₂‖)
    (x : EuclideanSpace ℝ (Fin d)) :
    |(∫ y, K (x - y) * f y) -
      ∑ α : Fin d → Fin m, (c α : ℝ) * K (x - atomCenter (fun i ↦
        -(R : ℚ) + ((α i).1 : ℚ) * (2 * (R : ℚ) / (m : ℚ))))| ≤
      L_K * (Real.sqrt (d : ℝ) * ((2 * (R : ℝ)) / m)) * (∫ y, |f y|) +
        ((m ^ d : ℕ) : ℝ) * δ * M_K := by
  set step : ℝ := (2 * (R : ℝ)) / m
  have hstep_pos : 0 < step := by positivity
  let cell : (Fin d → Fin m) → Set (EuclideanSpace ℝ (Fin d)) := fun α ↦
    {y | ∀ i : Fin d, -(R : ℝ) + ((α i).1 : ℝ) * step ≤ y i ∧
      y i < -(R : ℝ) + (((α i).1 : ℝ) + 1) * step}
  let q_pt : (Fin d → Fin m) → Fin d → ℚ := fun α i ↦
    -(R : ℚ) + ((α i).1 : ℚ) * (2 * (R : ℚ) / (m : ℚ))
  have hcell_meas : ∀ α, MeasurableSet (cell α) := fun α ↦ by
    have hce : cell α = ⋂ i : Fin d,
        ({y : EuclideanSpace ℝ (Fin d) | -(R : ℝ) + ((α i).1 : ℝ) * step ≤ y i} ∩
          {y : EuclideanSpace ℝ (Fin d) | y i < -(R : ℝ) + (((α i).1 : ℝ) + 1) * step}) := by
      ext y; simp [cell]
    rw [hce]
    exact MeasurableSet.iInter fun i ↦
      (measurableSet_le measurable_const (EuclideanSpace.proj i).continuous.measurable).inter
        (measurableSet_lt (EuclideanSpace.proj i).continuous.measurable measurable_const)
  have hcell_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin d → Fin m)) cell := by
    intro α _ β _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hyα hyβ
    apply hne; funext i
    have h1 := hyα i; have h2 := hyβ i
    have hlt1 : ((α i).1 : ℝ) < ((β i).1 : ℝ) + 1 := by nlinarith
    have hlt2 : ((β i).1 : ℝ) < ((α i).1 : ℝ) + 1 := by nlinarith
    have hn1 : (α i).1 < (β i).1 + 1 := by exact_mod_cast hlt1
    have hn2 : (β i).1 < (α i).1 + 1 := by exact_mod_cast hlt2
    exact Fin.ext (by omega)
  have hcover : tsupport f ⊆ ⋃ α ∈ (Finset.univ : Finset (Fin d → Fin m)), cell α := by
    intro y hy
    have hyR := hsupp y hy
    refine Set.mem_iUnion₂.mpr
      ⟨fun i ↦ ⟨Nat.floor ((y i + (R : ℝ)) / step), ?_⟩, Finset.mem_univ _, ?_⟩
    · have hlt : (y i + (R : ℝ)) / step < (m : ℝ) := by
        rw [div_lt_iff₀ hstep_pos]
        have : step * (m : ℝ) = 2 * (R : ℝ) := div_mul_cancel₀ _ (by positivity)
        linarith [(hyR i).2]
      exact (Nat.floor_lt (div_nonneg (by linarith [(hyR i).1]) hstep_pos.le)).mpr hlt
    · intro i
      have hnn : 0 ≤ (y i + (R : ℝ)) / step :=
        div_nonneg (by linarith [(hyR i).1]) hstep_pos.le
      have hfl1 := Nat.floor_le hnn
      have hfl2 := Nat.lt_floor_add_one ((y i + (R : ℝ)) / step)
      rw [le_div_iff₀ hstep_pos] at hfl1
      rw [div_lt_iff₀ hstep_pos] at hfl2
      constructor <;> linarith
  have hbox_supp : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt (d : ℝ) * (R : ℝ))) ?_
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := hsupp y (subset_tsupport f hy)
    have hsq : ‖y‖ ^ 2 ≤ (Real.sqrt (d : ℝ) * (R : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      calc ∑ i : Fin d, ‖y i‖ ^ 2
          ≤ ∑ _i : Fin d, (R : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs, sq_abs]
            exact sq_le_sq' (h1 i).1 (h1 i).2.le
        _ = (d : ℝ) * (R : ℝ) ^ 2 := by simp
    exact (sq_le_sq₀ (norm_nonneg y) (by positivity)).mp hsq
  have hint_Kf : Integrable (fun y ↦ K (x - y) * f y) :=
    ((hK_cont.comp (continuous_const.sub continuous_id)).mul hf_cont
      ).integrable_of_hasCompactSupport hbox_supp.mul_left
  have hint_f : Integrable f := hf_cont.integrable_of_hasCompactSupport hbox_supp
  have hint_absf : Integrable (fun y ↦ |f y|) := hint_f.abs
  have hsplit_Kf : ∫ y, K (x - y) * f y =
      ∑ α : Fin d → Fin m, ∫ y in cell α, K (x - y) * f y := by
    have hcompl :
        ∫ y in ⋃ α ∈ (Finset.univ : Finset (Fin d → Fin m)), cell α, K (x - y) * f y =
        ∫ y, K (x - y) * f y := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
      have hnot : y ∉ tsupport f := fun h ↦ hy (hcover h)
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    rw [← hcompl, integral_biUnion_finset _ (fun α _ ↦ hcell_meas α) hcell_disj
      (fun α _ ↦ hint_Kf.integrableOn)]
  have hsplit_absf : ∫ y, |f y| = ∑ α : Fin d → Fin m, ∫ y in cell α, |f y| := by
    have hcompl : ∫ y in ⋃ α ∈ (Finset.univ : Finset (Fin d → Fin m)), cell α, |f y| =
        ∫ y, |f y| := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
      have hnot : y ∉ tsupport f := fun h ↦ hy (hcover h)
      rw [image_eq_zero_of_notMem_tsupport hnot, abs_zero]
    rw [← hcompl, integral_biUnion_finset _ (fun α _ ↦ hcell_meas α) hcell_disj
      (fun α _ ↦ hint_absf.integrableOn)]
  rw [hsplit_Kf, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ α : Fin d → Fin m,
      |(∫ y in cell α, K (x - y) * f y) - (c α : ℝ) * K (x - atomCenter (q_pt α))| ≤
        L_K * (Real.sqrt (d : ℝ) * step) * (∫ y in cell α, |f y|) + δ * M_K := fun α ↦ by
    have hrew : (∫ y in cell α, K (x - y) * f y) - (c α : ℝ) * K (x - atomCenter (q_pt α)) =
        (∫ y in cell α, (K (x - y) - K (x - atomCenter (q_pt α))) * f y) +
        ((∫ y in cell α, f y) - (c α : ℝ)) * K (x - atomCenter (q_pt α)) := by
      have h1 : ∫ y in cell α, (K (x - y) - K (x - atomCenter (q_pt α))) * f y =
          (∫ y in cell α, K (x - y) * f y) -
          K (x - atomCenter (q_pt α)) * ∫ y in cell α, f y := by
        simp_rw [sub_mul]
        rw [integral_sub hint_Kf.integrableOn (hint_f.integrableOn.const_mul _),
          integral_const_mul]
      rw [h1]; ring
    rw [hrew]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · have hdom :
          IntegrableOn (fun y ↦ (L_K * (Real.sqrt (d : ℝ) * step)) * |f y|) (cell α) :=
        hint_absf.integrableOn.const_mul _
      have hle : |∫ y in cell α, (K (x - y) - K (x - atomCenter (q_pt α))) * f y| ≤
          ∫ y in cell α, (L_K * (Real.sqrt (d : ℝ) * step)) * |f y| := by
        refine Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le hdom
          ((ae_restrict_iff' (hcell_meas α)).mpr (ae_of_all _ fun y hy ↦ ?_))
        rw [Real.norm_eq_abs, abs_mul]
        have hdist : ‖(x - y) - (x - atomCenter (q_pt α))‖ ≤ Real.sqrt (d : ℝ) * step := by
          have hsub : (x - y) - (x - atomCenter (q_pt α)) = atomCenter (q_pt α) - y := by abel
          rw [hsub]
          have hsq : ‖atomCenter (q_pt α) - y‖ ^ 2 ≤ (Real.sqrt (d : ℝ) * step) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
            calc ∑ i : Fin d, ‖(atomCenter (q_pt α) - y) i‖ ^ 2
                ≤ ∑ _i : Fin d, step ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                  have hqi : (atomCenter (q_pt α)) i = -(R : ℝ) + ((α i).1 : ℝ) * step := by
                    simp [atomCenter, q_pt, step]
                  change |((atomCenter (q_pt α)) i) - y i| ^ 2 ≤ step ^ 2
                  rw [hqi, sq_abs]
                  exact sq_le_sq' (by linarith [(hy i).1, (hy i).2])
                    (by linarith [(hy i).1, (hy i).2])
              _ = (d : ℝ) * step ^ 2 := by simp
          exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
        exact mul_le_mul_of_nonneg_right
          ((hL_K _ _).trans (mul_le_mul_of_nonneg_left hdist hL_nn)) (abs_nonneg _)
      rwa [integral_const_mul] at hle
    · rw [abs_mul, abs_sub_comm]
      exact mul_le_mul (hc α) (hM_K _) (abs_nonneg _) hδ
  calc ∑ α : Fin d → Fin m,
          |(∫ y in cell α, K (x - y) * f y) - (c α : ℝ) * K (x - atomCenter (q_pt α))|
      ≤ ∑ α : Fin d → Fin m,
          (L_K * (Real.sqrt (d : ℝ) * step) * (∫ y in cell α, |f y|) + δ * M_K) :=
        Finset.sum_le_sum fun α _ ↦ hterm α
    _ = L_K * (Real.sqrt (d : ℝ) * step) * (∑ α : Fin d → Fin m, ∫ y in cell α, |f y|) +
          (Finset.univ : Finset (Fin d → Fin m)).card * (δ * M_K) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ = L_K * (Real.sqrt (d : ℝ) * step) * (∫ y, |f y|) + ((m ^ d : ℕ) : ℝ) * δ * M_K := by
        rw [hsplit_absf, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        ring

private lemma exists_lipschitz_bound_heatKernel_and_laplacian (k : ℕ) :
    ∃ M₀ L₀ M₂ L₂ : ℝ, 0 ≤ M₀ ∧ 0 ≤ L₀ ∧ 0 ≤ M₂ ∧ 0 ≤ L₂ ∧
      (∀ z : EuclideanSpace ℝ (Fin d), |TauCeti.heatKernel (atomTime k) z| ≤ M₀) ∧
      (∀ z₁ z₂ : EuclideanSpace ℝ (Fin d),
        |TauCeti.heatKernel (atomTime k) z₁ - TauCeti.heatKernel (atomTime k) z₂| ≤
          L₀ * ‖z₁ - z₂‖) ∧
      (∀ z : EuclideanSpace ℝ (Fin d),
        |Δ (TauCeti.heatKernel (atomTime k) : EuclideanSpace ℝ (Fin d) → ℝ) z| ≤ M₂) ∧
      (∀ z₁ z₂ : EuclideanSpace ℝ (Fin d),
        |Δ (TauCeti.heatKernel (atomTime k) : EuclideanSpace ℝ (Fin d) → ℝ) z₁ -
          Δ (TauCeti.heatKernel (atomTime k) : EuclideanSpace ℝ (Fin d) → ℝ) z₂| ≤
          L₂ * ‖z₁ - z₂‖) := by
  have ht := atomTime_pos k
  obtain ⟨M₀, hM₀, hbd0⟩ :=
    exists_bound_norm_iteratedFDeriv_heatKernel (d := d) (atomTime k) ht 0
  obtain ⟨L₀, hL₀, hbd1⟩ :=
    exists_bound_norm_iteratedFDeriv_heatKernel (d := d) (atomTime k) ht 1
  obtain ⟨C₂, hC₂, hbd2⟩ :=
    exists_bound_norm_iteratedFDeriv_heatKernel (d := d) (atomTime k) ht 2
  obtain ⟨C₃, hC₃, hbd3⟩ :=
    exists_bound_norm_iteratedFDeriv_heatKernel (d := d) (atomTime k) ht 3
  set D : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  refine ⟨M₀, L₀, D * C₂, D * C₃, hM₀, hL₀, by positivity, by positivity,
    ?_, ?_, ?_, ?_⟩
  · intro z; simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hbd0 z
  · intro z₁ z₂
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := TauCeti.heatKernel (atomTime k)) (s := Set.univ)
      (fun u _ ↦ (TauCeti.contDiff_heatKernel (k := 1) _).differentiable one_ne_zero u)
      (fun u _ ↦ by rw [norm_fderiv_eq_iteratedFDeriv_one]; exact hbd1 u)
      convex_univ (Set.mem_univ z₂) (Set.mem_univ z₁)
    simpa only [Real.norm_eq_abs] using hmvt
  · intro z
    exact (abs_laplacian_le_finrank_mul_iteratedFDeriv_two z).trans
      (mul_le_mul_of_nonneg_left (hbd2 z) hD)
  · intro z₁ z₂
    have hΔ_cd : ContDiff ℝ 1
        (Δ (TauCeti.heatKernel (atomTime k) : EuclideanSpace ℝ (Fin d) → ℝ)) :=
      (TauCeti.contDiff_heatKernel (k := 3) (atomTime k)).laplacian (by norm_num)
    have hfd_Δ : ∀ u : EuclideanSpace ℝ (Fin d),
        ‖fderiv ℝ (Δ (TauCeti.heatKernel (atomTime k) :
          EuclideanSpace ℝ (Fin d) → ℝ)) u‖ ≤ D * C₃ := fun u ↦ by
      let b := EuclideanSpace.basisFun (Fin d) ℝ
      have hΔ_eq : Δ (TauCeti.heatKernel (atomTime k) : EuclideanSpace ℝ (Fin d) → ℝ) =
          fun y ↦ ∑ i : Fin d,
            iteratedFDeriv ℝ 2 (TauCeti.heatKernel (atomTime k)) y ![b i, b i] :=
        InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b
      rw [hΔ_eq]
      have hterm_diff : ∀ i : Fin d, DifferentiableAt ℝ
          (fun y ↦ iteratedFDeriv ℝ 2 (TauCeti.heatKernel (atomTime k)) y ![b i, b i]) u :=
        fun i ↦ by
          have hd2 := ((TauCeti.contDiff_heatKernel (k := 3) (atomTime k)).iteratedFDeriv_right
            (i := 2) (m := 1) (by norm_num)).differentiable one_ne_zero u
          exact (ContinuousMultilinearMap.apply ℝ
            (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d)) ℝ ![b i, b i]
            ).differentiableAt.comp u hd2
      rw [fderiv_fun_sum fun i _ ↦ hterm_diff i]
      refine (norm_sum_le _ _).trans ?_
      have hterm_le : ∀ i : Fin d,
          ‖fderiv ℝ (fun y ↦
            iteratedFDeriv ℝ 2 (TauCeti.heatKernel (atomTime k)) y ![b i, b i]) u‖ ≤ C₃ :=
        fun i ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ hC₃ fun v ↦ ?_
        have hd2 := ((TauCeti.contDiff_heatKernel (k := 3) (atomTime k)).iteratedFDeriv_right
          (i := 2) (m := 1) (by norm_num)).differentiable one_ne_zero u
        have hha : fderiv ℝ (fun y ↦
            iteratedFDeriv ℝ 2 (TauCeti.heatKernel (atomTime k)) y ![b i, b i]) u =
            (ContinuousMultilinearMap.apply ℝ
              (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d)) ℝ ![b i, b i]).comp
              (fderiv ℝ (iteratedFDeriv ℝ 2 (TauCeti.heatKernel (atomTime k))) u) :=
          ((ContinuousMultilinearMap.apply ℝ
            (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d)) ℝ ![b i, b i]).hasFDerivAt.comp u
            hd2.hasFDerivAt).fderiv
        rw [hha]
        have hval : ((ContinuousMultilinearMap.apply ℝ
            (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d)) ℝ ![b i, b i]).comp
            (fderiv ℝ (iteratedFDeriv ℝ 2 (TauCeti.heatKernel (atomTime k))) u)) v =
            iteratedFDeriv ℝ 3 (TauCeti.heatKernel (atomTime k)) u ![v, b i, b i] := by
          simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
            iteratedFDeriv_succ_apply_left, Matrix.cons_val_zero]
          congr 1
        rw [hval]
        refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
        have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
        have hprod : ∏ j : Fin 3,
            ‖(![v, b i, b i] : Fin 3 → EuclideanSpace ℝ (Fin d)) j‖ = ‖v‖ := by
          simp [Fin.prod_univ_three, hbi]
        rw [hprod]
        exact mul_le_mul_of_nonneg_right (hbd3 u) (norm_nonneg v)
      calc ∑ i : Fin d, _ ≤ ∑ _i : Fin d, C₃ := Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = D * C₃ := by simp [D]
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ)
      (fun u _ ↦ hΔ_cd.differentiable one_ne_zero u) (fun u _ ↦ hfd_Δ u)
      convex_univ (Set.mem_univ z₂) (Set.mem_univ z₁)
    simpa only [Real.norm_eq_abs] using hmvt

private lemma exists_rat_approx_preserving_nonneg (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℚ, |(q : ℝ) - a| ≤ δ ∧ (0 ≤ a → 0 ≤ q) := by
  by_cases ha : 0 ≤ a
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a < a + δ by linarith)
    exact ⟨q, abs_le.mpr ⟨by linarith, by linarith⟩,
      fun _ ↦ Rat.cast_nonneg.mp (ha.trans hq1.le)⟩
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a - δ < a + δ by linarith)
    exact ⟨q, abs_le.mpr ⟨by linarith, by linarith⟩, fun h ↦ absurd h ha⟩

private lemma exists_box_radius_of_hasCompactSupport {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasCompactSupport f) :
    ∃ R : ℕ, 0 < R ∧ ∀ y : EuclideanSpace ℝ (Fin d), y ∈ tsupport f → ∀ i : Fin d,
      -(R : ℝ) ≤ y i ∧ y i < (R : ℝ) := by
  obtain ⟨r, hr⟩ := hf.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  obtain ⟨R, hR⟩ := exists_nat_gt (max r 0 + 1)
  refine ⟨R, by
    by_contra h0
    have hR0 : R = 0 := by omega
    subst hR0; norm_num at hR; linarith [le_max_right r 0], fun y hy i ↦ ?_⟩
  have hy_norm : ‖y‖ ≤ r := by
    have := hr hy; rwa [Metric.mem_closedBall, dist_zero_right] at this
  have hyi : |y i| ≤ ‖y‖ := by
    have := PiLp.norm_apply_le y i; rwa [Real.norm_eq_abs] at this
  have hlt : |y i| < (R : ℝ) := by linarith [le_max_left r 0]
  exact ⟨by linarith [(abs_lt.mp hlt).1], (abs_lt.mp hlt).2⟩

private lemma exists_gaussianComb_approx_compact_core
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : List (GaussianAtom d),
      (∀ x, |gaussianCombEval l x -
        heatSemigroupApply ⟨atomTime k, (atomTime_pos k).le⟩ f x| ≤ ε) ∧
      (∀ x, |Δ (gaussianCombEval l) x -
        (Δ (TauCeti.heatKernel (atomTime k) : EuclideanSpace ℝ (Fin d) → ℝ) ⋆ f) x|
          ≤ ε) ∧
      ((∀ x, 0 ≤ f x) → ∀ a ∈ l, 0 ≤ a.coeff) := by
  obtain ⟨R, hR_pos, hsupp⟩ := exists_box_radius_of_hasCompactSupport hf_supp
  obtain ⟨M₀, L₀, M₂, L₂, hM₀, hL₀, hM₂, hL₂, hK0, hLK0, hK2, hLK2⟩ :=
    exists_lipschitz_bound_heatKernel_and_laplacian (d := d) k
  set I_abs : ℝ := ∫ y, |f y|
  have hI_nn : 0 ≤ I_abs := integral_nonneg fun _ ↦ abs_nonneg _
  set L_max := max L₀ L₂
  set M_max := max M₀ M₂
  have hL_max : 0 ≤ L_max := le_trans hL₀ (le_max_left _ _)
  have hM_max : 0 ≤ M_max := le_trans hM₀ (le_max_left _ _)
  obtain ⟨m, hm_gt⟩ :=
    exists_nat_gt (L_max * Real.sqrt (d : ℝ) * (2 * (R : ℝ)) * I_abs / (ε / 2) + 1)
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0; norm_num at hm_gt
    have : 0 ≤ L_max * Real.sqrt (d : ℝ) * (2 * (R : ℝ)) * I_abs / (ε / 2) := by positivity
    linarith
  set δ : ℝ := (ε / 2) / (((m ^ d : ℕ) : ℝ) * (M_max + 1))
  have hδ_pos : 0 < δ := by
    have hmd : (0 : ℝ) < ((m ^ d : ℕ) : ℝ) := by exact_mod_cast pow_pos hm_pos d
    positivity
  set step : ℝ := (2 * (R : ℝ)) / m
  let cell : (Fin d → Fin m) → Set (EuclideanSpace ℝ (Fin d)) := fun α ↦
    {y | ∀ i : Fin d, -(R : ℝ) + ((α i).1 : ℝ) * step ≤ y i ∧
      y i < -(R : ℝ) + (((α i).1 : ℝ) + 1) * step}
  let q_pt : (Fin d → Fin m) → Fin d → ℚ := fun α i ↦
    -(R : ℚ) + ((α i).1 : ℚ) * (2 * (R : ℚ) / (m : ℚ))
  choose c hc_err hc_nn using fun α : Fin d → Fin m ↦
    exists_rat_approx_preserving_nonneg (∫ y in cell α, f y) hδ_pos
  let l : List (GaussianAtom d) :=
    (Finset.univ : Finset (Fin d → Fin m)).toList.map fun α ↦ ⟨c α, k, q_pt α⟩
  have hl_eval : ∀ x, gaussianCombEval l x =
      ∑ α : Fin d → Fin m, (c α : ℝ) *
        TauCeti.heatKernel (atomTime k) (x - atomCenter (q_pt α)) := fun x ↦ by
    simp only [l, gaussianCombEval, List.map_map, Function.comp_def, gaussianAtomEval]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  have hl_lap : ∀ x, Δ (gaussianCombEval l) x =
      ∑ α : Fin d → Fin m, (c α : ℝ) *
        Δ (TauCeti.heatKernel (atomTime k) : EuclideanSpace ℝ (Fin d) → ℝ)
          (x - atomCenter (q_pt α)) := fun x ↦ by
    rw [laplacian_gaussianCombEval]
    simp only [l, List.map_map, Function.comp_def, laplacian_gaussianAtomEval]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  have h1_le : L_max * (Real.sqrt (d : ℝ) * step) * I_abs ≤ ε / 2 := by
    have hm_gt' : L_max * Real.sqrt (d : ℝ) * (2 * (R : ℝ)) * I_abs / (ε / 2) < (m : ℝ) := by
      linarith
    have hmul := (div_lt_iff₀ (half_pos hε)).mp hm_gt'
    have hm_pos' : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have : L_max * (Real.sqrt (d : ℝ) * step) * I_abs =
        (L_max * Real.sqrt (d : ℝ) * (2 * (R : ℝ)) * I_abs) / (m : ℝ) := by
      dsimp only [step]; ring
    rw [this, div_le_iff₀ hm_pos']
    linarith
  have h2_le : ((m ^ d : ℕ) : ℝ) * δ * M_max ≤ ε / 2 := by
    have hmd : (0 : ℝ) < ((m ^ d : ℕ) : ℝ) := by exact_mod_cast pow_pos hm_pos d
    have heq : ((m ^ d : ℕ) : ℝ) * δ * M_max = (ε / 2) * (M_max / (M_max + 1)) := by
      dsimp only [δ]; field_simp [hmd.ne', (show M_max + 1 ≠ 0 by linarith)]
    rw [heq]
    have hfrac : M_max / (M_max + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    nlinarith
  refine ⟨l, fun x ↦ ?_, fun x ↦ ?_, fun hf_nn a ha ↦ ?_⟩
  · set t_nn : ℝ≥0 := ⟨atomTime k, (atomTime_pos k).le⟩
    rw [hl_eval, heatSemigroupApply_of_pos (show (0 : ℝ≥0) < t_nn from atomTime_pos k),
      abs_sub_comm]
    change |(∫ y, TauCeti.heatKernel (atomTime k) (x - y) * f y) -
      ∑ α : Fin d → Fin m, (c α : ℝ) *
        TauCeti.heatKernel (atomTime k) (x - atomCenter (q_pt α))| ≤ ε
    have h := abs_kernel_conv_sub_riemann_le' hf_cont hR_pos hsupp hm_pos hδ_pos.le hc_err
      (TauCeti.contDiff_heatKernel (k := 0) (atomTime k)).continuous hL₀ hK0 hLK0 x
    have hL : L₀ * (Real.sqrt (d : ℝ) * step) * I_abs ≤
        L_max * (Real.sqrt (d : ℝ) * step) * I_abs :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hI_nn
    have hM : ((m ^ d : ℕ) : ℝ) * δ * M₀ ≤ ((m ^ d : ℕ) : ℝ) * δ * M_max :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    linarith
  · rw [hl_lap, abs_sub_comm]
    have hconv :
        (Δ (TauCeti.heatKernel (atomTime k) : EuclideanSpace ℝ (Fin d) → ℝ) ⋆ f) x =
        ∫ y, Δ (TauCeti.heatKernel (atomTime k) : EuclideanSpace ℝ (Fin d) → ℝ)
          (x - y) * f y := by
      rw [convolution_def]
      have hsub := MeasureTheory.integral_sub_left_eq_self
        (fun y ↦ Δ (TauCeti.heatKernel (atomTime k) : EuclideanSpace ℝ (Fin d) → ℝ)
          (x - y) * f y) volume x
      simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_sub_cancel] using hsub
    rw [hconv]
    have h := abs_kernel_conv_sub_riemann_le' hf_cont hR_pos hsupp hm_pos hδ_pos.le hc_err
      (TauCeti.contDiff_heatKernel (k := 2) (atomTime k)).continuous_laplacian hL₂ hK2 hLK2 x
    have hL : L₂ * (Real.sqrt (d : ℝ) * step) * I_abs ≤
        L_max * (Real.sqrt (d : ℝ) * step) * I_abs :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hI_nn
    have hM : ((m ^ d : ℕ) : ℝ) * δ * M₂ ≤ ((m ^ d : ℕ) : ℝ) * δ * M_max :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    linarith
  · simp only [l, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at ha
    obtain ⟨α, rfl⟩ := ha
    have hce : cell α = ⋂ i : Fin d,
        ({y : EuclideanSpace ℝ (Fin d) | -(R : ℝ) + ((α i).1 : ℝ) * step ≤ y i} ∩
          {y : EuclideanSpace ℝ (Fin d) | y i < -(R : ℝ) + (((α i).1 : ℝ) + 1) * step}) := by
      ext y; simp [cell]
    have hm : MeasurableSet (cell α) := by
      rw [hce]
      exact MeasurableSet.iInter fun i ↦
        (measurableSet_le measurable_const (EuclideanSpace.proj i).continuous.measurable).inter
          (measurableSet_lt (EuclideanSpace.proj i).continuous.measurable measurable_const)
    exact hc_nn α (setIntegral_nonneg hm fun y _ ↦ hf_nn y)

/-- Uniform density of rational Gaussian combinations in `C_c(ℝ^d, ℝ)`, preserving
nonnegativity. -/
theorem exists_gaussianComb_approx_cc
    (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : List (GaussianAtom d),
      (∀ x, |gaussianCombEval l x - f x| ≤ ε) ∧
      ((∀ x, 0 ≤ f x) → ∀ a ∈ l, 0 ≤ a.coeff) := by
  obtain ⟨k₀, hk₀⟩ := uniform_tendsto_heatSemigroupApply_of_compactSupport f.continuous
    f.hasCompactSupport (ε / 2) (half_pos hε)
  obtain ⟨l, hl_val, _, hl_nn⟩ := exists_gaussianComb_approx_compact_core f.continuous
    f.hasCompactSupport k₀ (half_pos hε)
  refine ⟨l, fun x ↦ ?_, hl_nn⟩
  change |gaussianCombEval l x - f.toContinuousMap x| ≤ ε
  linarith [abs_sub_le (gaussianCombEval l x)
      (heatSemigroupApply ⟨atomTime k₀, (atomTime_pos k₀).le⟩ f.toContinuousMap x)
      (f.toContinuousMap x),
    hl_val x, hk₀ k₀ le_rfl x]

/-- Simultaneous uniform approximation of `f` and `Δ f` for compactly supported
`f ∈ IsBoundedC2`. -/
theorem exists_gaussianComb_approx_c2_compact
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedC2 f) (hsupp : HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l : List (GaussianAtom d),
      (∀ x, |gaussianCombEval l x - f x| ≤ ε) ∧
      (∀ x, |Δ (gaussianCombEval l) x - Δ f x| ≤ ε) := by
  obtain ⟨k₁, hk₁⟩ := uniform_tendsto_heatSemigroupApply_of_compactSupport hf.continuous
    hsupp (ε / 2) (half_pos hε)
  obtain ⟨k₂, hk₂⟩ := uniform_tendsto_heatSemigroupApply_of_compactSupport
    hf.1.continuous_laplacian hsupp.laplacian (ε / 2) (half_pos hε)
  set k := max k₁ k₂
  obtain ⟨l, hl_val, hl_lap, _⟩ := exists_gaussianComb_approx_compact_core hf.continuous
    hsupp k (half_pos hε)
  refine ⟨l, fun x ↦ ?_, fun x ↦ ?_⟩
  · linarith [abs_sub_le (gaussianCombEval l x)
        (heatSemigroupApply ⟨atomTime k, (atomTime_pos k).le⟩ f x) (f x),
      hl_val x, hk₁ k (le_max_left _ _) x]
  · set t_nn : ℝ≥0 := ⟨atomTime k, (atomTime_pos k).le⟩
    have hΔ_eq :
        (Δ (TauCeti.heatKernel (atomTime k) : EuclideanSpace ℝ (Fin d) → ℝ) ⋆ f) x =
        heatSemigroupApply t_nn (Δ f) x := by
      have ht : (0 : ℝ≥0) < t_nn := atomTime_pos k
      rw [← laplacian_heatSemigroupApply_of_isBoundedC2 hf t_nn,
        heatSemigroupApply_eq_convolution ht]
      exact (TauCeti.laplacian_heatKernel_convolution (atomTime_pos k)
        hf.measurable.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hf.2.1.choose_spec y) x).symm
    have hl_lapx := hl_lap x
    rw [hΔ_eq] at hl_lapx
    linarith [abs_sub_le (Δ (gaussianCombEval l) x)
        (heatSemigroupApply t_nn (Δ f) x) (Δ f x),
      hl_lapx, hk₂ k (le_max_right _ _) x]

/-- Uniform approximation of any continuous function vanishing at infinity by rational Gaussian
combinations. -/
theorem exists_gaussianComb_approx_c0
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f)
    (hf_van : ∀ ε > 0, ∃ R > 0, ∀ x : EuclideanSpace ℝ (Fin d),
      R ≤ ‖x‖ → |f x| ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l : List (GaussianAtom d), ∀ x, |gaussianCombEval l x - f x| ≤ ε := by
  obtain ⟨R, hR, hR_bd⟩ := hf_van (ε / 2) (half_pos hε)
  set R' := 2 * R
  have hR' : 0 < R' := by positivity
  let f_cut : C_c(EuclideanSpace ℝ (Fin d), ℝ) :=
    ⟨⟨fun x ↦ f x * (1 - covRadialCutoff R' x),
      hf_cont.mul (continuous_const.sub (contDiff_radialCutoff R' (n := 0)).continuous)⟩,
      (hasCompactSupport_one_sub_radialCutoff hR').mul_left⟩
  obtain ⟨l, hl, _⟩ := exists_gaussianComb_approx_cc f_cut (half_pos hε)
  refine ⟨l, fun x ↦ ?_⟩
  have hcut_err : |f_cut x - f x| ≤ ε / 2 := by
    have hrew : f_cut x - f x = -(f x * covRadialCutoff R' x) := by dsimp [f_cut]; ring
    rw [hrew, abs_neg, abs_mul, abs_of_nonneg (covRadialCutoff_nonneg R' x)]
    by_cases hx : ‖x‖ ≤ R
    · have : covRadialCutoff R' x = 0 :=
        covRadialCutoff_eq_zero_of_norm_le hR' (by linarith)
      rw [this, mul_zero]; positivity
    · push Not at hx
      exact (mul_le_mul (hR_bd x hx.le) (covRadialCutoff_le_one R' x)
        (covRadialCutoff_nonneg R' x) (by positivity)).trans_eq (mul_one _)
  linarith [abs_sub_le (gaussianCombEval l x) (f_cut x) (f x), hl x]

end GaussianDensity

end ProbabilityTheory
