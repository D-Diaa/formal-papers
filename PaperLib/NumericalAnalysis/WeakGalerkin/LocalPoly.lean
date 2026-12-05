module

public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Local Polynomial Spaces, $L^2$ Projections, Hyperplane Factorization, and Scaled Inverse Estimates

Single-cell polynomial and $L^2$ projection theory for weak Galerkin finite element methods on
bounded open domains `K : Opens (EuclideanSpace ℝ (Fin d))` and hyperplane faces
`e : Set (EuclideanSpace ℝ (Fin d))`:

1. **Polynomial spaces and smoothness**: `polyFunSubmodulePred` (guarded at `k = 0` by `⊥`),
   `ContDiff ℝ (⊤ : ℕ∞)` smoothness (`contDiff_of_mem_polyFunSubmodule`), affine pullback
   invariance (`comp_affineMap_mem_polyFunSubmodule`), and directional derivative closure
   (`fderiv_apply_mem_polyFunSubmodulePred`).
2. **Local cell and face $L^2$ projections**: `polyToLpLM`, `polyToCellLp`, `cellPolySubmodule`,
   `cellPolyEquiv`, `cellPolyFun`, `projCell` ($Q_0$), `polyToFaceLp`, `facePolySubmodule`, and
   `projFace` ($Q_b$), with full orthogonality, idempotence, and best-approximation APIs.
3. **Hyperplane vanishing and Bézout factorization**: weighted and unweighted polynomial vanishing
   on convex hyperplane subsets of positive $(d - 1)$-dimensional Hausdorff measure
   (`eq_zero_on_hyperplane_of_setIntegral_mul_sq_eq_zero`,
   `eq_zero_on_hyperplane_of_setIntegral_sq_eq_zero`) and exact division by signed distance
   (`eq_zero_on_hyperplane_iff_exists_mul_signedDist`).
4. **Uniform scaled $L^2$ gradient inverse inequality**: `exists_poly_grad_l2_inverse_const`.

## Main declarations

* `WeakGalerkin.polyFunSubmodulePred`, `WeakGalerkin.contDiff_of_mem_polyFunSubmodule`,
  `WeakGalerkin.fderiv_apply_mem_polyFunSubmodulePred`
* `WeakGalerkin.polyToLpLM`, `WeakGalerkin.polyToCellLp`, `WeakGalerkin.cellPolySubmodule`,
  `WeakGalerkin.cellPolyEquiv`, `WeakGalerkin.cellPolyFun`, `WeakGalerkin.projCell`
* `WeakGalerkin.polyToFaceLp`, `WeakGalerkin.facePolySubmodule`, `WeakGalerkin.projFace`
* `WeakGalerkin.eq_zero_on_hyperplane_of_setIntegral_mul_sq_eq_zero`,
  `WeakGalerkin.eq_zero_on_hyperplane_of_setIntegral_sq_eq_zero`,
  `WeakGalerkin.eq_zero_on_hyperplane_iff_exists_mul_signedDist`,
  `WeakGalerkin.eq_zero_on_hyperplane_iff_existsUnique_mul_signedDist`
* `WeakGalerkin.exists_poly_grad_l2_inverse_const`

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace WeakGalerkin

/-! ### 1. Reduced-Degree Polynomials, Smoothness, and Derivative Closure -/

section PolyPred

variable (E : Type*) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- Polynomial functions of degree at most `k - 1`, guarded at `k = 0` by `⊥`. -/
def polyFunSubmodulePred : ℕ → Submodule ℝ (E → ℝ)
  | 0 => ⊥
  | k + 1 => Module.polyFunSubmodule E k

variable {E}

@[simp, grind =] theorem polyFunSubmodulePred_zero : polyFunSubmodulePred E 0 = ⊥ := rfl

@[simp, grind =] theorem polyFunSubmodulePred_succ (k : ℕ) :
    polyFunSubmodulePred E (k + 1) = Module.polyFunSubmodule E k := rfl

theorem polyFunSubmodulePred_le (k : ℕ) :
    polyFunSubmodulePred E k ≤ Module.polyFunSubmodule E k := by
  cases k with
  | zero => exact bot_le
  | succ k => exact Module.polyFunSubmodule_mono (Nat.le_succ k)

theorem polyFunSubmodulePred_mono : Monotone (polyFunSubmodulePred E) := by
  intro a b hab; cases a with
  | zero => exact bot_le
  | succ a => cases b with
    | zero => exact (Nat.not_succ_le_zero a hab).elim
    | succ b => exact Module.polyFunSubmodule_mono (Nat.succ_le_succ_iff.mp hab)

instance instModuleFinitePolyFunSubmodulePred (k : ℕ) :
    Module.Finite ℝ (polyFunSubmodulePred E k) :=
  Submodule.finiteDimensional_of_le (polyFunSubmodulePred_le k)

/-- The reduced-degree polynomial submodule at degree `0` has `finrank` equal to `0`. -/
theorem finrank_polyFunSubmodulePred_zero :
    Module.finrank ℝ (polyFunSubmodulePred E 0) = 0 := by
  rw [polyFunSubmodulePred_zero, finrank_bot]

/-- The reduced-degree polynomial submodule at degree `k + 1` has `finrank` equal to
`(finrank ℝ E + k).choose k`. -/
theorem finrank_polyFunSubmodulePred_succ (k : ℕ) :
    Module.finrank ℝ (polyFunSubmodulePred E (k + 1)) = (Module.finrank ℝ E + k).choose k := by
  rw [polyFunSubmodulePred_succ, Module.finrank_polyFunSubmodule]

theorem finrank_polyFunSubmodulePred (k : ℕ) :
    Module.finrank ℝ (polyFunSubmodulePred E k) =
      if k = 0 then 0 else (Module.finrank ℝ E + (k - 1)).choose (k - 1) := by
  cases k with
  | zero => exact finrank_polyFunSubmodulePred_zero.trans (by simp)
  | succ k => exact (finrank_polyFunSubmodulePred_succ k).trans (by simp)

/-- Degree-`≤ 0` polynomials are precisely constant functions. -/
theorem mem_polyFunSubmodule_zero_iff {f : E → ℝ} :
    f ∈ Module.polyFunSubmodule E 0 ↔ ∃ c : ℝ, f = fun _ ↦ c := by
  let e := (Module.finBasis ℝ E).equivFun
  rw [Module.mem_polyFunSubmodule_iff_of_linearEquiv e]; constructor
  · rintro ⟨p, hp, hfp⟩
    rw [MvPolynomial.mem_restrictTotalDegree, Nat.le_zero,
      MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hp
    exact ⟨p.coeff 0, funext fun x ↦ by rw [hfp x, hp, MvPolynomial.eval_C]; simp⟩
  · rintro ⟨c, rfl⟩
    exact ⟨MvPolynomial.C c, by rw [MvPolynomial.mem_restrictTotalDegree]; simp, fun _ ↦ by simp⟩

/-- Precomposition with an affine map preserves `Module.polyFunSubmodule`. -/
theorem comp_affineMap_mem_polyFunSubmodule {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] {k : ℕ} {q : F → ℝ} (hq : q ∈ Module.polyFunSubmodule F k)
    (A : E →ᵃ[ℝ] F) : (fun x ↦ q (A x)) ∈ Module.polyFunSubmodule E k := by
  classical
  let eE := (Module.finBasis ℝ E).equivFun.toAffineEquiv
  let eF := (Module.finBasis ℝ F).equivFun.toAffineEquiv
  obtain ⟨p, hp, hqp⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv eF).mp hq
  let T := (eF.toAffineMap.comp A).comp eE.symm.toAffineMap
  let fT : Fin (Module.finrank ℝ F) → MvPolynomial (Fin (Module.finrank ℝ E)) ℝ := fun i ↦
    MvPolynomial.C (T 0 i) + ∑ j : Fin (Module.finrank ℝ E),
      MvPolynomial.C (T.linear (Pi.single j 1) i) * MvPolynomial.X j
  have hfT : ∀ i, (fT i).totalDegree ≤ 1 := fun i ↦ (MvPolynomial.totalDegree_add _ _).trans <|
    max_le (by simp) <| MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans <| by simp [MvPolynomial.totalDegree_X]
  refine (Module.mem_polyFunSubmodule_iff_of_affineEquiv eE).mpr
    ⟨MvPolynomial.aeval fT p, MvPolynomial.aeval_mem_restrictTotalDegree hfT hp, fun x ↦ ?_⟩
  have hcoord : (fun i ↦ MvPolynomial.eval (eE x) (fT i)) = eF (A x) := by
    ext i
    have hT : T (eE x) = T 0 + T.linear (eE x) := by
      simpa [vadd_eq_add, add_comm] using T.map_vadd (0 : Fin (Module.finrank ℝ E) → ℝ) (eE x)
    have hlin : T.linear (eE x) = ∑ j, eE x j • T.linear (Pi.single j 1) := by
      have hy : eE x = ∑ j, eE x j • Pi.single j (1 : ℝ) := by
        ext t; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
    have hTe : T (eE x) = eF (A x) := by simp [T]
    rw [← hTe, hT, Pi.add_apply, hlin, Finset.sum_apply]
    simp only [fT, Pi.smul_apply, smul_eq_mul, map_add, MvPolynomial.eval_C, map_sum, map_mul,
      MvPolynomial.eval_X]
    exact congrArg (T 0 i + ·) (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
  rw [hqp (A x), ← MvPolynomial.aeval_eq_eval (eE x), MvPolynomial.comp_aeval_apply]
  simp_rw [MvPolynomial.aeval_eq_eval]; rw [hcoord]

theorem comp_affineMap_mem_polyFunSubmodulePred {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] {k : ℕ} {q : F → ℝ} (hq : q ∈ polyFunSubmodulePred F k)
    (A : E →ᵃ[ℝ] F) : (fun x ↦ q (A x)) ∈ polyFunSubmodulePred E k := by
  cases k with
  | zero => rw [polyFunSubmodulePred_zero, Submodule.mem_bot] at hq ⊢; rw [hq]; rfl
  | succ k => exact comp_affineMap_mem_polyFunSubmodule hq A

theorem mul_mem_polyFunSubmodule_of_mem_one_of_mem_pred {k : ℕ} {a q : E → ℝ}
    (ha : a ∈ Module.polyFunSubmodule E 1) (hq : q ∈ polyFunSubmodulePred E k) :
    (fun x ↦ a x * q x) ∈ Module.polyFunSubmodule E k := by
  cases k with
  | zero =>
    rw [polyFunSubmodulePred_zero, Submodule.mem_bot] at hq
    rw [hq]; simp only [Pi.zero_apply, mul_zero]; exact Submodule.zero_mem _
  | succ k =>
    let e := (Module.finBasis ℝ E).equivFun
    obtain ⟨pa, hpa, ha_eq⟩ := (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mp ha
    obtain ⟨pq, hpq, hq_eq⟩ := (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mp hq
    refine (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mpr
      ⟨pa * pq, ?_, fun x ↦ by simp [ha_eq x, hq_eq x]⟩
    rw [MvPolynomial.mem_restrictTotalDegree] at hpa hpq ⊢
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

end PolyPred

section PolyCalcHelpers

private def homothetyAffineEquiv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ : E) {h : ℝ} (hh : h ≠ 0) : E ≃ᵃ[ℝ] E :=
  (LinearEquiv.smulOfNeZero (K := ℝ) (M := E) h hh).toAffineEquiv.trans
    (AffineEquiv.vaddConst ℝ x₀)

private lemma homothetyAffineEquiv_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ : E) {h : ℝ} (hh : h ≠ 0) (u : E) :
    homothetyAffineEquiv x₀ hh u = x₀ + h • u := by
  simp [homothetyAffineEquiv, vadd_eq_add, add_comm]

private lemma analyticOnNhd_of_mem_polyFunSubmodule {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} {f : E → ℝ}
    (hf : f ∈ Module.polyFunSubmodule E k) : AnalyticOnNhd ℝ f Set.univ := by
  let e := (Module.finBasis ℝ E).equivFun
  obtain ⟨p, _, hfp⟩ := (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mp hf
  have heq : f = fun x ↦ MvPolynomial.eval (e x) p := funext hfp
  rw [heq]
  exact AnalyticOnNhd.eval_linearMap e.toLinearMap p

private lemma differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} {f : E → ℝ}
    (hf : f ∈ Module.polyFunSubmodule E k) :
    Differentiable ℝ f ∧ Continuous (fun x ↦ fderiv ℝ f x) := by
  have han : AnalyticOnNhd ℝ f Set.univ := analyticOnNhd_of_mem_polyFunSubmodule hf
  have hcd : ContDiff ℝ (1 : ℕ∞) f := han.contDiff
  exact ⟨hcd.differentiable (by decide), hcd.continuous_fderiv (by decide)⟩

private lemma polyFunSubmodule_eq_zero_of_eqOn_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} {K : Set E}
    (hK : (interior K).Nonempty) {f : E → ℝ} (hf : f ∈ Module.polyFunSubmodule E k)
    (hzero : ∀ x ∈ K, f x = 0) : f = 0 := by
  obtain ⟨x₀, hx₀⟩ := hK
  have hmem : K ∈ nhds x₀ := mem_interior_iff_mem_nhds.mp hx₀
  have hev : f =ᶠ[nhds x₀] (0 : E → ℝ) :=
    Filter.eventually_of_mem hmem fun x hx ↦ hzero x hx
  exact (analyticOnNhd_of_mem_polyFunSubmodule hf).eq_of_eventuallyEq
    analyticOnNhd_const hev

private def polyFunFDerivRestrictLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (k : ℕ) (K : Set E) :
    Module.polyFunSubmodule E k →ₗ[ℝ] C(K, E →L[ℝ] ℝ) where
  toFun p := ⟨fun x ↦ fderiv ℝ p.1 x.1,
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule p.2).2.comp
      continuous_subtype_val⟩
  map_add' p q := by
    ext x v
    have hp := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule p.2).1 x.1
    have hq := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule q.2).1 x.1
    change fderiv ℝ (p.1 + q.1) x.1 v = fderiv ℝ p.1 x.1 v + fderiv ℝ q.1 x.1 v
    rw [fderiv_add hp hq, add_apply]
  map_smul' c p := by
    ext x v
    have hp := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule p.2).1 x.1
    change fderiv ℝ (c • p.1) x.1 v = c • fderiv ℝ p.1 x.1 v
    rw [fderiv_const_smul hp, smul_apply]

end PolyCalcHelpers

section PolySmoothDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every polynomial function in `Module.polyFunSubmodule E k` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_of_mem_polyFunSubmodule {k : ℕ} {q : E → ℝ}
    (hq : q ∈ Module.polyFunSubmodule E k) : ContDiff ℝ (⊤ : ℕ∞) q :=
  (analyticOnNhd_of_mem_polyFunSubmodule hq).contDiff

private lemma eval_differentiable {σ : Type*} [Finite σ] (e : E ≃L[ℝ] (σ → ℝ))
    (p : MvPolynomial σ ℝ) : Differentiable ℝ (fun z ↦ MvPolynomial.eval (e z) p) :=
  (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
    ((Module.mem_polyFunSubmodule_iff_of_linearEquiv e.toLinearEquiv).mpr
      ⟨p, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr le_rfl, fun _ ↦ rfl⟩)).1

/-- Directional derivatives of polynomials in `Module.polyFunSubmodule E k` lie in
`polyFunSubmodulePred E k`. -/
theorem fderiv_apply_mem_polyFunSubmodulePred {k : ℕ} {q : E → ℝ}
    (hq : q ∈ Module.polyFunSubmodule E k) (v : E) :
    (fun x ↦ fderiv ℝ q x v) ∈ polyFunSubmodulePred E k := by
  classical
  cases k with
  | zero =>
    obtain ⟨c, rfl⟩ := mem_polyFunSubmodule_zero_iff.mp hq
    rw [show (fun x ↦ fderiv ℝ (fun _ ↦ c) x v) = 0 from funext fun _ ↦ by simp]
    exact Submodule.zero_mem _
  | succ k =>
    let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
    rw [polyFunSubmodulePred_succ, Module.mem_polyFunSubmodule_iff_of_linearEquiv e.toLinearEquiv]
    obtain ⟨p, hp, hqp⟩ := (Module.mem_polyFunSubmodule_iff_of_linearEquiv e.toLinearEquiv).mp hq
    rw [show q = fun x ↦ MvPolynomial.eval (e x) p from funext hqp]
    suffices h : ∀ r ∈ MvPolynomial.restrictTotalDegree (Fin (Module.finrank ℝ E)) ℝ (k + 1),
        ∃ r' ∈ MvPolynomial.restrictTotalDegree (Fin (Module.finrank ℝ E)) ℝ k,
          ∀ x : E, fderiv ℝ (fun z ↦ MvPolynomial.eval (e z) r) x v = MvPolynomial.eval (e x) r'
      from h p hp
    intro r hr; rw [MvPolynomial.restrictTotalDegree_eq_span] at hr
    induction hr using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨s, hs, rfl⟩ := h
      let f : (Fin (Module.finrank ℝ E) → ℝ) → ℝ := fun y ↦ ∏ i, (y i) ^ (s i)
      have hhas : ∀ y, HasFDerivAt f (∑ j, (∏ i ∈ Finset.univ.erase j, (y i) ^ (s i)) •
          (((s j : ℝ) * (y j) ^ (s j - 1)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j)) y := fun y ↦
        HasFDerivAt.finsetProd fun j _ ↦ (hasDerivAt_pow (s j) (y j)).comp_hasFDerivAt y
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).hasFDerivAt
      let qPoly : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ := ∑ j,
        MvPolynomial.C ((s j : ℝ) * e v j) * MvPolynomial.monomial (s.update j (s j - 1)) 1
      have hqPoly_mem :
          qPoly ∈ MvPolynomial.restrictTotalDegree (Fin (Module.finrank ℝ E)) ℝ k := by
        refine Submodule.sum_mem _ fun j _ ↦ ?_; by_cases hsj : s j = 0
        · simp [hsj]
        · rw [← MvPolynomial.smul_eq_C_mul]
          refine Submodule.smul_mem _ _ (MvPolynomial.monomial_mem_restrictTotalDegree ?_ 1)
          have hdeg_s : s.degree = ∑ i, s i := Finsupp.degree_eq_sum s
          have hdeg_u : (s.update j (s j - 1)).degree = ∑ i, (s.update j (s j - 1)) i := by
            simp [Finsupp.degree_eq_sum]
          have hsum_upd : ∑ i, (s.update j (s j - 1)) i + 1 = ∑ i, s i := by
            rw [← Finset.add_sum_erase Finset.univ (s.update j (s j - 1)) (Finset.mem_univ j),
              ← Finset.add_sum_erase Finset.univ s (Finset.mem_univ j)]
            simp only [Finsupp.coe_update, Function.update_self]
            have her : ∑ i ∈ Finset.univ.erase j, Function.update (⇑s) j (s j - 1) i =
                ∑ i ∈ Finset.univ.erase j, s i := Finset.sum_congr rfl fun i hi ↦
              Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
            rw [her]; omega
          have hs_le : s.degree ≤ k + 1 := hs; omega
      refine ⟨qPoly, hqPoly_mem, fun x ↦ ?_⟩
      have hfeq : (fun z : E ↦ MvPolynomial.eval (e z) (MvPolynomial.monomial s 1)) = f ∘ e :=
        funext fun z ↦ by simp [f, MvPolynomial.eval_monomial, Finsupp.prod_fintype]
      rw [hfeq, ((hhas (e x)).comp x e.toContinuousLinearMap.hasFDerivAt).fderiv]
      simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, qPoly, map_sum, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_monomial, one_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), ← Finset.mul_prod_erase Finset.univ
        (fun i ↦ (e x i) ^ ((s.update j (s j - 1)) i)) (Finset.mem_univ j),
        Finsupp.coe_update, Function.update_self]
      have her : ∏ i ∈ Finset.univ.erase j, (e x i) ^ Function.update (⇑s) j (s j - 1) i =
          ∏ i ∈ Finset.univ.erase j, (e x i) ^ (s i) := Finset.prod_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have hev : (e.toContinuousLinearMap v) j = e v j := rfl; rw [her, hev]; ring
    | zero => exact ⟨0, Submodule.zero_mem _, fun _ ↦ by simp⟩
    | add p₁ p₂ _ _ ih₁ ih₂ =>
      obtain ⟨q₁, hq₁, h₁⟩ := ih₁; obtain ⟨q₂, hq₂, h₂⟩ := ih₂
      refine ⟨q₁ + q₂, Submodule.add_mem _ hq₁ hq₂, fun x ↦ ?_⟩
      have hsum : (fun z ↦ MvPolynomial.eval (e z) (p₁ + p₂)) =
          (fun z ↦ MvPolynomial.eval (e z) p₁) + (fun z ↦ MvPolynomial.eval (e z) p₂) := by
        ext z; simp
      rw [hsum, fderiv_add (eval_differentiable e p₁ x) (eval_differentiable e p₂ x), add_apply,
        h₁ x, h₂ x, map_add]
    | smul a p₁ _ ih₁ =>
      obtain ⟨q₁, hq₁, h₁⟩ := ih₁; refine ⟨a • q₁, Submodule.smul_mem _ a hq₁, fun x ↦ ?_⟩
      have hsmul : (fun z ↦ MvPolynomial.eval (e z) (a • p₁)) =
          a • (fun z ↦ MvPolynomial.eval (e z) p₁) := by
        ext z; rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]; rfl
      rw [hsmul, fderiv_const_smul (eval_differentiable e p₁ x), smul_apply, smul_eq_mul, h₁ x,
        MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

theorem fderiv_apply_mem_polyFunSubmodule {k : ℕ} {q : E → ℝ}
    (hq : q ∈ Module.polyFunSubmodule E k) (v : E) :
    (fun x ↦ fderiv ℝ q x v) ∈ Module.polyFunSubmodule E k :=
  polyFunSubmodulePred_le k (fderiv_apply_mem_polyFunSubmodulePred hq v)

end PolySmoothDeriv

/-! ### 2. Cell and Face $L^2$ Spaces and Local Orthogonal Projections -/

section L2Helpers

theorem memLp_of_mem_polyFunSubmodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {s : Set E}
    (hs_meas : MeasurableSet s) (hs_bdd : Bornology.IsBounded s) (hs_fin : μ s ≠ ⊤)
    {k : ℕ} {q : E → ℝ} (hq : q ∈ Module.polyFunSubmodule E k) : MemLp q 2 (μ.restrict s) := by
  have _ : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hs_fin
  have hcont := (contDiff_of_mem_polyFunSubmodule hq).continuous
  obtain ⟨C, hC⟩ := hs_bdd.isCompact_closure.exists_bound_of_continuousOn hcont.continuousOn
  refine MemLp.of_bound (hcont.aestronglyMeasurable.mono_measure Measure.restrict_le_self) C ?_
  filter_upwards [ae_restrict_mem hs_meas] with x hx; exact hC x (subset_closure hx)

/-- Generic linear map embedding `Module.polyFunSubmodule E k` into `Lp ℝ 2 (μ.restrict s)`. -/
noncomputable def polyToLpLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) (s : Set E)
    (hs_meas : MeasurableSet s) (hs_bdd : Bornology.IsBounded s) (hs_fin : μ s ≠ ⊤)
    (k : ℕ) : Module.polyFunSubmodule E k →ₗ[ℝ] Lp ℝ 2 (μ.restrict s) where
  toFun q := (memLp_of_mem_polyFunSubmodule hs_meas hs_bdd hs_fin q.2).toLp q.1
  map_add' q₁ q₂ := by
    apply Lp.ext
    let m₁ := memLp_of_mem_polyFunSubmodule hs_meas hs_bdd hs_fin q₁.2
    let m₂ := memLp_of_mem_polyFunSubmodule hs_meas hs_bdd hs_fin q₂.2
    let m₁₂ := memLp_of_mem_polyFunSubmodule hs_meas hs_bdd hs_fin (q₁ + q₂).2
    filter_upwards [m₁₂.coeFn_toLp, m₁.coeFn_toLp, m₂.coeFn_toLp,
      Lp.coeFn_add (m₁.toLp q₁.1) (m₂.toLp q₂.1)] with x h12 h1 h2 hadd
    rw [h12, hadd, Pi.add_apply, h1, h2]; rfl
  map_smul' c q := by
    apply Lp.ext
    let m := memLp_of_mem_polyFunSubmodule hs_meas hs_bdd hs_fin q.2
    let mc := memLp_of_mem_polyFunSubmodule hs_meas hs_bdd hs_fin (c • q).2
    filter_upwards [mc.coeFn_toLp, m.coeFn_toLp, Lp.coeFn_smul c (m.toLp q.1)] with x hcq hq hs
    rw [hcq, RingHom.id_apply, hs, Pi.smul_apply, hq]; rfl

theorem polyToLpLM_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) (s : Set E)
    (hs_meas : MeasurableSet s) (hs_bdd : Bornology.IsBounded s) (hs_fin : μ s ≠ ⊤) (k : ℕ)
    (q : Module.polyFunSubmodule E k) : polyToLpLM μ s hs_meas hs_bdd hs_fin k q =
      (memLp_of_mem_polyFunSubmodule hs_meas hs_bdd hs_fin q.2).toLp q.1 := rfl

theorem coeFn_polyToLpLM_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) (s : Set E)
    (hs_meas : MeasurableSet s) (hs_bdd : Bornology.IsBounded s) (hs_fin : μ s ≠ ⊤) (k : ℕ)
    (q : Module.polyFunSubmodule E k) :
    (polyToLpLM μ s hs_meas hs_bdd hs_fin k q : E → ℝ) =ᵐ[μ.restrict s] q.1 :=
  (memLp_of_mem_polyFunSubmodule hs_meas hs_bdd hs_fin q.2).coeFn_toLp

theorem l2_norm_sq_eq_setIntegral_sq {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {s : Set E} {f : E → ℝ} (g : Lp ℝ 2 (μ.restrict s)) (hg : (g : E → ℝ) =ᵐ[μ.restrict s] f) :
    ‖g‖ ^ 2 = ∫ x in s, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae (hg.mono fun x hx ↦ ?_)
  change ⟪(g : E → ℝ) x, (g : E → ℝ) x⟫_ℝ = (f x) ^ 2
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem l2_inner_eq_setIntegral_mul {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {s : Set E} (u : Lp ℝ 2 (μ.restrict s)) {f : E → ℝ} (g : Lp ℝ 2 (μ.restrict s))
    (hg : (g : E → ℝ) =ᵐ[μ.restrict s] f) : ⟪u, g⟫_ℝ = ∫ x in s, u x * f x ∂μ := by
  rw [L2.inner_def]; refine integral_congr_ae (hg.mono fun x hx ↦ ?_)
  change ⟪(u : E → ℝ) x, (g : E → ℝ) x⟫_ℝ = u x * f x
  rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]

theorem integrableOn_mul_of_memLp {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {s : Set E} (u : Lp ℝ 2 (μ.restrict s)) {f : E → ℝ} (g : Lp ℝ 2 (μ.restrict s))
    (hg : (g : E → ℝ) =ᵐ[μ.restrict s] f) : IntegrableOn (fun x ↦ u x * f x) s μ := by
  refine (L2.integrable_inner u g).congr (hg.mono fun x hx ↦ ?_)
  change ⟪(u : E → ℝ) x, (g : E → ℝ) x⟫_ℝ = u x * f x
  rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma continuous_eq_zero_on_open_of_ae_zero {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsOpenPosMeasure] {U : Set E}
    (hU : IsOpen U) {f : E → ℝ} (hf : Continuous f) (hae : f =ᵐ[μ.restrict U] 0) :
    ∀ x ∈ U, f x = 0 := fun x hx ↦ by
  by_contra hne; have hpos := (hU.inter (isOpen_ne.preimage hf)).measure_pos μ ⟨x, hx, hne⟩
  rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet] at hae
  exact hpos.ne' (by simpa [ae_iff, Set.inter_def] using hae)

theorem continuous_eq_zero_on_open_of_nonneg_integral_eq_zero {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsOpenPosMeasure]
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : ContinuousOn f U) (hnn : ∀ x ∈ U, 0 ≤ f x)
    (hint : IntegrableOn f U μ) (hzero : ∫ x in U, f x ∂μ = 0) : ∀ x ∈ U, f x = 0 := by
  have hae : f =ᵐ[μ.restrict U] 0 := (integral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_iff' hU.measurableSet).mpr (Filter.Eventually.of_forall hnn)) hint).mp hzero
  intro x hx; by_contra hne; have hpos_val : 0 < f x := lt_of_le_of_ne (hnn x hx) (Ne.symm hne)
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp
    (isOpen_lt continuous_const (continuousOn_iff_continuous_domRestrict.mp hf))
  have hxV : x ∈ U ∩ V := ⟨hx, by
    have : (⟨x, hx⟩ : U) ∈ Subtype.val ⁻¹' V := by rw [hV_eq]; exact hpos_val
    exact this⟩
  have hpos := (hU.inter hV_open).measure_pos μ ⟨x, hxV⟩
  rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet] at hae
  have hnull : μ {a | a ∈ U ∧ f a ≠ 0} = 0 := by simpa [ae_iff] using hae
  have hsub : U ∩ V ⊆ {a | a ∈ U ∧ f a ≠ 0} := fun y hy ↦ ⟨hy.1, by
    have hyV : (⟨y, hy.1⟩ : U) ∈ Subtype.val ⁻¹' V := hy.2; rw [hV_eq] at hyV; exact hyV.ne'⟩
  exact hpos.ne' (measure_mono_null hsub hnull)

theorem polyToLpLM_injective_of_isOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsOpenPosMeasure] {U : Set E} (hU : IsOpen U) (hUne : U.Nonempty)
    (hUbdd : Bornology.IsBounded U) (hUfin : μ U ≠ ⊤) (k : ℕ) :
    Function.Injective (polyToLpLM μ U hU.measurableSet hUbdd hUfin k) := by
  intro q₁ q₂ h
  have hae : (q₁.1 - q₂.1) =ᵐ[μ.restrict U] 0 := by
    filter_upwards [coeFn_polyToLpLM_ae μ U hU.measurableSet hUbdd hUfin k q₁,
      coeFn_polyToLpLM_ae μ U hU.measurableSet hUbdd hUfin k q₂] with x h1 h2
    have hx : (polyToLpLM μ U hU.measurableSet hUbdd hUfin k q₁ : E → ℝ) x =
        (polyToLpLM μ U hU.measurableSet hUbdd hUfin k q₂ : E → ℝ) x := by rw [h]
    exact sub_eq_zero.mpr (h1.symm.trans (hx.trans h2))
  have hmem := Submodule.sub_mem _ q₁.2 q₂.2
  exact Subtype.ext <| sub_eq_zero.mp <| polyFunSubmodule_eq_zero_of_eqOn_zero
    (by rwa [hU.interior_eq]) hmem
    (continuous_eq_zero_on_open_of_ae_zero hU
      (contDiff_of_mem_polyFunSubmodule hmem).continuous hae)

theorem exists_norm_le_mul_norm_of_injective {P E₁ E₂ : Type*} [AddCommGroup P] [Module ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] (T₁ : P →ₗ[ℝ] E₁) (hT₁ : Function.Injective T₁) (T₂ : P →ₗ[ℝ] E₂) :
    ∃ C > 0, ∀ p : P, ‖T₂ p‖ ≤ C * ‖T₁ p‖ := by
  let e := LinearEquiv.ofInjective T₁ hT₁
  have _ : FiniteDimensional ℝ (LinearMap.range T₁) := LinearMap.finiteDimensional_range T₁
  let L : LinearMap.range T₁ →L[ℝ] E₂ := (T₂.comp e.symm.toLinearMap).toContinuousLinearMap
  refine ⟨‖L‖ + 1, by positivity, fun p ↦ ?_⟩
  have hLp : L (e p) = T₂ p := by simp [L, e]
  calc ‖T₂ p‖ = ‖L (e p)‖ := by rw [hLp]
    _ ≤ ‖L‖ * ‖e p‖ := L.le_opNorm (e p)
    _ ≤ (‖L‖ + 1) * ‖T₁ p‖ := by have he : ‖e p‖ = ‖T₁ p‖ := rfl; rw [he]; gcongr; linarith

end L2Helpers

section CellAndFaceLp

variable {d : ℕ}

/-- Canonical linear embedding of `Module.polyFunSubmodule` into `Lp ℝ 2 (volume.restrict K)`. -/
noncomputable def polyToCellLp (K : Opens (EuclideanSpace ℝ (Fin d)))
    (hKbdd : Bornology.IsBounded (K : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (K : Set (EuclideanSpace ℝ (Fin d)))) :=
  polyToLpLM (E := EuclideanSpace ℝ (Fin d)) volume (K : Set _) K.isOpen.measurableSet hKbdd
    hKbdd.measure_lt_top.ne k

/-- Finite-dimensional $L^2(K)$ subspace of degree-`≤ k` polynomials on `K`. -/
noncomputable def cellPolySubmodule (K : Opens (EuclideanSpace ℝ (Fin d)))
    (hKbdd : Bornology.IsBounded (K : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (K : Set (EuclideanSpace ℝ (Fin d))))) :=
  LinearMap.range (polyToCellLp K hKbdd k)

instance instModuleFiniteCellPolySubmodule (K : Opens (EuclideanSpace ℝ (Fin d)))
    (hKbdd : Bornology.IsBounded (K : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    Module.Finite ℝ (cellPolySubmodule K hKbdd k) :=
  LinearMap.finiteDimensional_range (polyToCellLp K hKbdd k)

instance instCompleteSpaceCellPolySubmodule (K : Opens (EuclideanSpace ℝ (Fin d)))
    (hKbdd : Bornology.IsBounded (K : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    CompleteSpace (cellPolySubmodule K hKbdd k) :=
  (cellPolySubmodule K hKbdd k).isClosed_of_finiteDimensional.completeSpace_coe

instance instHasOrthogonalProjectionCellPolySubmodule (K : Opens (EuclideanSpace ℝ (Fin d)))
    (hKbdd : Bornology.IsBounded (K : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    (cellPolySubmodule K hKbdd k).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

theorem polyToCellLp_injective (K : Opens (EuclideanSpace ℝ (Fin d)))
    (hKbdd : Bornology.IsBounded (K : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    (hKne : (K : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    Function.Injective (polyToCellLp K hKbdd k) :=
  polyToLpLM_injective_of_isOpen (E := EuclideanSpace ℝ (Fin d)) K.isOpen hKne hKbdd
    hKbdd.measure_lt_top.ne k

/-- Linear equivalence between ambient degree-`≤ k` polynomials and `cellPolySubmodule`. -/
noncomputable def cellPolyEquiv (K : Opens (EuclideanSpace ℝ (Fin d)))
    (hKbdd : Bornology.IsBounded (K : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    (hKne : (K : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k ≃ₗ[ℝ] cellPolySubmodule K hKbdd k :=
  LinearEquiv.ofInjective (polyToCellLp K hKbdd k) (polyToCellLp_injective K hKbdd k hKne)

/-- Canonical ambient polynomial representative of an element of `cellPolySubmodule`. -/
noncomputable def cellPolyFun (K : Opens (EuclideanSpace ℝ (Fin d)))
    (hKbdd : Bornology.IsBounded (K : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    (hKne : (K : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    cellPolySubmodule K hKbdd k →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ) :=
  (Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k).subtype.comp
    (cellPolyEquiv K hKbdd k hKne).symm.toLinearMap

/-- Local cell $L^2$ orthogonal projection onto `cellPolySubmodule K hKbdd k`. -/
noncomputable def projCell (K : Opens (EuclideanSpace ℝ (Fin d)))
    (hKbdd : Bornology.IsBounded (K : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    Lp ℝ 2 (volume.restrict (K : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (K : Set (EuclideanSpace ℝ (Fin d)))) :=
  (cellPolySubmodule K hKbdd k).starProjection

section CellAPI
variable (K : Opens (EuclideanSpace ℝ (Fin d)))
  (hKbdd : Bornology.IsBounded (K : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
theorem polyToCellLp_def : polyToCellLp K hKbdd k = polyToLpLM (E := EuclideanSpace ℝ (Fin d))
    volume (K : Set _) K.isOpen.measurableSet hKbdd hKbdd.measure_lt_top.ne k := rfl

theorem coeFn_polyToCellLp_ae (q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    (polyToCellLp K hKbdd k q : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (K : Set (EuclideanSpace ℝ (Fin d)))] q.1 := by
  rw [polyToCellLp_def]; exact coeFn_polyToLpLM_ae _ _ _ _ _ _ _

theorem norm_sq_polyToCellLp (q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    ‖polyToCellLp K hKbdd k q‖ ^ 2 = ∫ x in (K : Set (EuclideanSpace ℝ (Fin d))), (q.1 x) ^ 2 :=
  l2_norm_sq_eq_setIntegral_sq (polyToCellLp K hKbdd k q) (coeFn_polyToCellLp_ae K hKbdd k q)

theorem norm_polyToCellLp (q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    ‖polyToCellLp K hKbdd k q‖ =
      Real.sqrt (∫ x in (K : Set (EuclideanSpace ℝ (Fin d))), (q.1 x) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_polyToCellLp]

theorem inner_polyToCellLp_eq_setIntegral
    (u : Lp ℝ 2 (volume.restrict (K : Set (EuclideanSpace ℝ (Fin d)))))
    (q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    ⟪u, polyToCellLp K hKbdd k q⟫_ℝ = ∫ x in (K : Set (EuclideanSpace ℝ (Fin d))), u x * q.1 x :=
  l2_inner_eq_setIntegral_mul u (polyToCellLp K hKbdd k q) (coeFn_polyToCellLp_ae K hKbdd k q)

theorem cellPolySubmodule_def :
    cellPolySubmodule K hKbdd k = LinearMap.range (polyToCellLp K hKbdd k) := rfl

@[simp, grind =] theorem mem_cellPolySubmodule_iff
    {u : Lp ℝ 2 (volume.restrict (K : Set (EuclideanSpace ℝ (Fin d))))} :
    u ∈ cellPolySubmodule K hKbdd k ↔
      ∃ q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k, polyToCellLp K hKbdd k q = u :=
  LinearMap.mem_range

@[simp, grind =] theorem cellPolyEquiv_apply (hKne : (K : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    (cellPolyEquiv K hKbdd k hKne q :
        Lp ℝ 2 (volume.restrict (K : Set (EuclideanSpace ℝ (Fin d))))) =
      polyToCellLp K hKbdd k q := rfl

theorem cellPolyFun_def (hKne : (K : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (u : cellPolySubmodule K hKbdd k) :
    cellPolyFun K hKbdd k hKne u = ((cellPolyEquiv K hKbdd k hKne).symm u).1 := rfl

theorem cellPolyFun_mem (hKne : (K : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (u : cellPolySubmodule K hKbdd k) :
    cellPolyFun K hKbdd k hKne u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k :=
  ((cellPolyEquiv K hKbdd k hKne).symm u).2

@[simp] theorem polyToCellLp_cellPolyFun (hKne : (K : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (u : cellPolySubmodule K hKbdd k) :
    polyToCellLp K hKbdd k ⟨cellPolyFun K hKbdd k hKne u, cellPolyFun_mem K hKbdd k hKne u⟩ =
      u.1 := congrArg Subtype.val ((cellPolyEquiv K hKbdd k hKne).apply_symm_apply u)

@[simp] theorem cellPolyFun_polyToCellLp (hKne : (K : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    cellPolyFun K hKbdd k hKne ⟨polyToCellLp K hKbdd k q, ⟨q, rfl⟩⟩ = q.1 :=
  congrArg Subtype.val ((cellPolyEquiv K hKbdd k hKne).symm_apply_apply q)

theorem coeFn_cellPolyFun_ae (hKne : (K : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (u : cellPolySubmodule K hKbdd k) :
    (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (K : Set (EuclideanSpace ℝ (Fin d)))] cellPolyFun K hKbdd k hKne u := by
  conv_lhs => rw [← polyToCellLp_cellPolyFun K hKbdd k hKne u]
  exact coeFn_polyToCellLp_ae K hKbdd k _

theorem projCell_def : projCell K hKbdd k = (cellPolySubmodule K hKbdd k).starProjection := rfl

theorem projCell_mem (u : Lp ℝ 2 (volume.restrict (K : Set (EuclideanSpace ℝ (Fin d))))) :
    projCell K hKbdd k u ∈ cellPolySubmodule K hKbdd k := Submodule.starProjection_apply_mem _ u

theorem inner_sub_projCell_eq_zero
    (u : Lp ℝ 2 (volume.restrict (K : Set (EuclideanSpace ℝ (Fin d)))))
    {z : Lp ℝ 2 (volume.restrict (K : Set (EuclideanSpace ℝ (Fin d))))}
    (hz : z ∈ cellPolySubmodule K hKbdd k) : ⟪u - projCell K hKbdd k u, z⟫_ℝ = 0 :=
  Submodule.starProjection_inner_eq_zero u z hz

theorem setIntegral_sub_projCell_mul_eq_zero
    (u : Lp ℝ 2 (volume.restrict (K : Set (EuclideanSpace ℝ (Fin d)))))
    (q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    ∫ x in (K : Set (EuclideanSpace ℝ (Fin d))), (u x - projCell K hKbdd k u x) * q.1 x = 0 := by
  have h0 := inner_sub_projCell_eq_zero K hKbdd k u (z := polyToCellLp K hKbdd k q) ⟨q, rfl⟩
  rw [inner_polyToCellLp_eq_setIntegral] at h0; refine (integral_congr_ae ?_).symm.trans h0
  filter_upwards [Lp.coeFn_sub u (projCell K hKbdd k u)] with x hx; rw [hx, Pi.sub_apply]

theorem norm_projCell_le (u : Lp ℝ 2 (volume.restrict (K : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖projCell K hKbdd k u‖ ≤ ‖u‖ := Submodule.norm_starProjection_apply_le _ u

@[simp] theorem projCell_polyToCellLp (q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    projCell K hKbdd k (polyToCellLp K hKbdd k q) = polyToCellLp K hKbdd k q :=
  Submodule.starProjection_eq_self_iff.mpr ⟨q, rfl⟩

@[simp] theorem projCell_idem (u : Lp ℝ 2 (volume.restrict (K : Set (EuclideanSpace ℝ (Fin d))))) :
    projCell K hKbdd k (projCell K hKbdd k u) = projCell K hKbdd k u :=
  Submodule.starProjection_eq_self_iff.mpr (projCell_mem K hKbdd k u)

theorem norm_sub_projCell_le_of_mem_polyFunSubmodule
    (u : Lp ℝ 2 (volume.restrict (K : Set (EuclideanSpace ℝ (Fin d)))))
    (q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    ‖u - projCell K hKbdd k u‖ ≤ ‖u - polyToCellLp K hKbdd k q‖ := by
  rw [projCell_def, ← dist_eq_norm, ← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]
  exact Metric.infDist_le_dist_of_mem ⟨q, rfl⟩
end CellAPI

/-- Canonical linear embedding of `Module.polyFunSubmodule` into
`Lp ℝ 2 (μHE[d - 1].restrict e)`. -/
noncomputable def polyToFaceLp (e : Set (EuclideanSpace ℝ (Fin d))) (he_meas : MeasurableSet e)
    (he_bdd : Bornology.IsBounded e) (he_fin : μHE[d - 1] e ≠ ⊤) (k : ℕ) :
    Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k →ₗ[ℝ] Lp ℝ 2 (μHE[d - 1].restrict e) :=
  polyToLpLM (E := EuclideanSpace ℝ (Fin d)) μHE[d - 1] e he_meas he_bdd he_fin k

/-- Finite-dimensional $L^2(e)$ subspace of degree-`≤ k` polynomial traces on face `e`. -/
noncomputable def facePolySubmodule (e : Set (EuclideanSpace ℝ (Fin d))) (he_meas : MeasurableSet e)
    (he_bdd : Bornology.IsBounded e) (he_fin : μHE[d - 1] e ≠ ⊤) (k : ℕ) :
    Submodule ℝ (Lp ℝ 2 (μHE[d - 1].restrict e)) :=
  LinearMap.range (polyToFaceLp e he_meas he_bdd he_fin k)

instance instModuleFiniteFacePolySubmodule (e : Set (EuclideanSpace ℝ (Fin d)))
    (he_meas : MeasurableSet e) (he_bdd : Bornology.IsBounded e) (he_fin : μHE[d - 1] e ≠ ⊤)
    (k : ℕ) : Module.Finite ℝ (facePolySubmodule e he_meas he_bdd he_fin k) :=
  LinearMap.finiteDimensional_range (polyToFaceLp e he_meas he_bdd he_fin k)

instance instCompleteSpaceFacePolySubmodule (e : Set (EuclideanSpace ℝ (Fin d)))
    (he_meas : MeasurableSet e) (he_bdd : Bornology.IsBounded e) (he_fin : μHE[d - 1] e ≠ ⊤)
    (k : ℕ) : CompleteSpace (facePolySubmodule e he_meas he_bdd he_fin k) :=
  (facePolySubmodule e he_meas he_bdd he_fin k).isClosed_of_finiteDimensional.completeSpace_coe

instance instHasOrthogonalProjectionFacePolySubmodule (e : Set (EuclideanSpace ℝ (Fin d)))
    (he_meas : MeasurableSet e) (he_bdd : Bornology.IsBounded e) (he_fin : μHE[d - 1] e ≠ ⊤)
    (k : ℕ) : (facePolySubmodule e he_meas he_bdd he_fin k).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- Local face $L^2$ orthogonal projection onto `facePolySubmodule e he_meas he_bdd he_fin k`. -/
noncomputable def projFace (e : Set (EuclideanSpace ℝ (Fin d))) (he_meas : MeasurableSet e)
    (he_bdd : Bornology.IsBounded e) (he_fin : μHE[d - 1] e ≠ ⊤) (k : ℕ) :
    Lp ℝ 2 (μHE[d - 1].restrict e) →L[ℝ] Lp ℝ 2 (μHE[d - 1].restrict e) :=
  (facePolySubmodule e he_meas he_bdd he_fin k).starProjection

section FaceAPI
variable (e : Set (EuclideanSpace ℝ (Fin d))) (he_meas : MeasurableSet e)
  (he_bdd : Bornology.IsBounded e) (he_fin : μHE[d - 1] e ≠ ⊤) (k : ℕ)
theorem polyToFaceLp_def : polyToFaceLp e he_meas he_bdd he_fin k =
    polyToLpLM (E := EuclideanSpace ℝ (Fin d)) μHE[d - 1] e he_meas he_bdd he_fin k := rfl

theorem coeFn_polyToFaceLp_ae (q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    (polyToFaceLp e he_meas he_bdd he_fin k q : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      μHE[d - 1].restrict e] q.1 := by
  rw [polyToFaceLp_def]; exact coeFn_polyToLpLM_ae _ _ _ _ _ _ _

theorem norm_sq_polyToFaceLp (q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    ‖polyToFaceLp e he_meas he_bdd he_fin k q‖ ^ 2 = ∫ y in e, (q.1 y) ^ 2 ∂μHE[d - 1] :=
  l2_norm_sq_eq_setIntegral_sq (polyToFaceLp e he_meas he_bdd he_fin k q)
    (coeFn_polyToFaceLp_ae e he_meas he_bdd he_fin k q)

theorem norm_polyToFaceLp (q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    ‖polyToFaceLp e he_meas he_bdd he_fin k q‖ =
      Real.sqrt (∫ y in e, (q.1 y) ^ 2 ∂μHE[d - 1]) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_polyToFaceLp]

theorem inner_polyToFaceLp_eq_setIntegral (w : Lp ℝ 2 (μHE[d - 1].restrict e))
    (q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    ⟪w, polyToFaceLp e he_meas he_bdd he_fin k q⟫_ℝ = ∫ y in e, w y * q.1 y ∂μHE[d - 1] :=
  l2_inner_eq_setIntegral_mul w (polyToFaceLp e he_meas he_bdd he_fin k q)
    (coeFn_polyToFaceLp_ae e he_meas he_bdd he_fin k q)

theorem facePolySubmodule_def : facePolySubmodule e he_meas he_bdd he_fin k =
    LinearMap.range (polyToFaceLp e he_meas he_bdd he_fin k) := rfl

@[simp, grind =] theorem mem_facePolySubmodule_iff {w : Lp ℝ 2 (μHE[d - 1].restrict e)} :
    w ∈ facePolySubmodule e he_meas he_bdd he_fin k ↔
      ∃ q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k,
        polyToFaceLp e he_meas he_bdd he_fin k q = w := LinearMap.mem_range

theorem projFace_def : projFace e he_meas he_bdd he_fin k =
    (facePolySubmodule e he_meas he_bdd he_fin k).starProjection := rfl

theorem projFace_mem (w : Lp ℝ 2 (μHE[d - 1].restrict e)) :
    projFace e he_meas he_bdd he_fin k w ∈ facePolySubmodule e he_meas he_bdd he_fin k :=
  Submodule.starProjection_apply_mem _ w

theorem inner_sub_projFace_eq_zero (w : Lp ℝ 2 (μHE[d - 1].restrict e))
    {z : Lp ℝ 2 (μHE[d - 1].restrict e)} (hz : z ∈ facePolySubmodule e he_meas he_bdd he_fin k) :
    ⟪w - projFace e he_meas he_bdd he_fin k w, z⟫_ℝ = 0 :=
  Submodule.starProjection_inner_eq_zero w z hz

theorem setIntegral_sub_projFace_mul_eq_zero (w : Lp ℝ 2 (μHE[d - 1].restrict e))
    (q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    ∫ y in e, (w y - projFace e he_meas he_bdd he_fin k w y) * q.1 y ∂μHE[d - 1] = 0 := by
  have h0 := inner_sub_projFace_eq_zero e he_meas he_bdd he_fin k w
    (z := polyToFaceLp e he_meas he_bdd he_fin k q) ⟨q, rfl⟩
  rw [inner_polyToFaceLp_eq_setIntegral] at h0; refine (integral_congr_ae ?_).symm.trans h0
  filter_upwards [Lp.coeFn_sub w (projFace e he_meas he_bdd he_fin k w)] with y hy
  rw [hy, Pi.sub_apply]

theorem norm_projFace_le (w : Lp ℝ 2 (μHE[d - 1].restrict e)) :
    ‖projFace e he_meas he_bdd he_fin k w‖ ≤ ‖w‖ := Submodule.norm_starProjection_apply_le _ w

@[simp] theorem projFace_polyToFaceLp (q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    projFace e he_meas he_bdd he_fin k (polyToFaceLp e he_meas he_bdd he_fin k q) =
      polyToFaceLp e he_meas he_bdd he_fin k q := Submodule.starProjection_eq_self_iff.mpr ⟨q, rfl⟩

@[simp] theorem projFace_idem (w : Lp ℝ 2 (μHE[d - 1].restrict e)) :
    projFace e he_meas he_bdd he_fin k (projFace e he_meas he_bdd he_fin k w) =
      projFace e he_meas he_bdd he_fin k w :=
  Submodule.starProjection_eq_self_iff.mpr (projFace_mem e he_meas he_bdd he_fin k w)

theorem norm_sub_projFace_le_of_mem_polyFunSubmodule (w : Lp ℝ 2 (μHE[d - 1].restrict e))
    (q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    ‖w - projFace e he_meas he_bdd he_fin k w‖ ≤
      ‖w - polyToFaceLp e he_meas he_bdd he_fin k q‖ := by
  rw [projFace_def, ← dist_eq_norm, ← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]
  exact Metric.infDist_le_dist_of_mem ⟨q, rfl⟩
end FaceAPI

end CellAndFaceLp

/-! ### 3. Hyperplane Frame, Vanishing, and Bézout Factorization -/

section Hyperplane

variable {d : ℕ}

theorem norm_single_one {d : ℕ} (i : Fin d) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  have h2 : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]; simp
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))]

theorem dim_pos_of_unit {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) : 0 < d := by
  by_contra h; have hd0 : d = 0 := Nat.eq_zero_of_not_pos h; subst hd0
  simp [Subsingleton.elim ν 0] at hν

/-- Orthonormal basis of `EuclideanSpace ℝ (Fin d)` whose `0`-th vector is the unit vector `ν`. -/
noncomputable def unitVectorOrthonormalBasis {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) :
    OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  have hd : 0 < d := dim_pos_of_unit hν
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = (d - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin, Nat.sub_add_cancel hd]⟩
  let bW : OrthonormalBasis (Fin (d - 1)) ℝ (ℝ ∙ ν)ᗮ :=
    OrthonormalBasis.fromOrthogonalSpanSingleton (d - 1) (norm_ne_zero_iff.mp (hν ▸ one_ne_zero))
  let v : Fin ((d - 1) + 1) → EuclideanSpace ℝ (Fin d) :=
    Fin.cons ν (fun i ↦ (bW i : EuclideanSpace ℝ (Fin d)))
  have hv_orth : Orthonormal ℝ v := orthonormal_iff_ite.mpr fun i j ↦ by
    cases i using Fin.cases with
    | zero => cases j using Fin.cases with
      | zero => simp [v, hν]
      | succ j => simp [v, Submodule.mem_orthogonal_singleton_iff_inner_right.mp (bW j).2,
          (Fin.succ_ne_zero j).symm]
    | succ i => cases j using Fin.cases with
      | zero => simp [v, Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW i).2,
          Fin.succ_ne_zero i]
      | succ j => have h := bW.orthonormal; rw [orthonormal_iff_ite] at h; simpa [v] using h i j
  have hv_bot : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    have hxν : ⟪ν, x⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ x).mp hx ν (Submodule.subset_span ⟨0, by simp [v]⟩)
    let xW : (ℝ ∙ ν)ᗮ := ⟨x, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hxν⟩
    have hxW0 : xW = 0 := by
      rw [← bW.sum_repr' xW]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : bW.repr xW i = 0 := by
        rw [OrthonormalBasis.repr_apply_apply]
        exact (Submodule.mem_orthogonal _ x).mp hx (bW i : EuclideanSpace ℝ (Fin d))
          (Submodule.subset_span ⟨i.succ, by simp [v]⟩)
      rw [OrthonormalBasis.repr_apply_apply] at hi; rw [hi, zero_smul]
    exact congrArg Subtype.val hxW0
  (OrthonormalBasis.mkOfOrthogonalEqBot hv_orth hv_bot).reindex (finCongr (Nat.sub_add_cancel hd))

@[simp] theorem unitVectorOrthonormalBasis_zero {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) :
    unitVectorOrthonormalBasis hν ⟨0, dim_pos_of_unit hν⟩ = ν := by
  dsimp [unitVectorOrthonormalBasis]
  rw [OrthonormalBasis.reindex_apply, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]; rfl

@[simp] theorem unitVectorBasis_repr_zero {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    (unitVectorOrthonormalBasis hν).repr x ⟨0, dim_pos_of_unit hν⟩ = ⟪x, ν⟫_ℝ := by
  rw [OrthonormalBasis.repr_apply_apply, unitVectorOrthonormalBasis_zero, real_inner_comm]

@[simp] theorem unitVectorBasis_repr_unit {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) :
    (unitVectorOrthonormalBasis hν).repr ν =
      EuclideanSpace.single ⟨0, dim_pos_of_unit hν⟩ (1 : ℝ) := by
  have h1 := (unitVectorOrthonormalBasis hν).repr_self ⟨0, dim_pos_of_unit hν⟩
  rwa [unitVectorOrthonormalBasis_zero hν] at h1

/-- Any bounded subset of `{x | ⟪x, ν⟫ = c}` (`‖ν‖ = 1`) has finite `(d - 1)`-Hausdorff measure. -/
theorem hyperplane_hausdorffMeasure_ne_top_of_isBounded {e : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) {c : ℝ} (he_sub : e ⊆ {x | ⟪x, ν⟫_ℝ = c})
    (he_bdd : Bornology.IsBounded e) : μHE[d - 1] e ≠ ⊤ := by
  obtain ⟨R, hR⟩ := he_bdd.subset_closedBall 0
  have hsub : e ⊆ Metric.closedBall 0 R ∩ {x | ⟪x, ν⟫_ℝ = c} := fun x hx ↦ ⟨hR hx, he_sub hx⟩
  refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ⟪x, ν⟫_ℝ = c} :=
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hmap := TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hν c
  rw [finrank_euclideanSpace_fin] at hmap
  rw [← Measure.restrict_apply' hmeas, hmap,
    Measure.map_apply (TauCeti.isometry_smul_add_coe c).continuous.measurable
      measurableSet_closedBall]
  exact ((TauCeti.isometry_smul_add_coe (ν := ν) c).isClosedEmbedding.isCompact_preimage
    (isCompact_closedBall 0 R)).measure_lt_top.ne

/-- Canonical affine parameterization `y ↦ c • ν + y` of `{x | ⟪x, ν⟫ = c}` from `(ℝ ∙ ν)ᗮ`. -/
noncomputable def hyperplaneParam (ν : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    (ℝ ∙ ν)ᗮ →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun y := c • ν + (y : EuclideanSpace ℝ (Fin d)); linear := (ℝ ∙ ν)ᗮ.subtype
  map_vadd' p v := by
    change c • ν + ((v : EuclideanSpace ℝ (Fin d)) + p) =
      (v : EuclideanSpace ℝ (Fin d)) + (c • ν + p); abel

@[simp, grind =] theorem hyperplaneParam_apply (ν : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (y : (ℝ ∙ ν)ᗮ) : hyperplaneParam ν c y = c • ν + (y : EuclideanSpace ℝ (Fin d)) := rfl

theorem hyperplaneParam_range {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) (c : ℝ) :
    Set.range (hyperplaneParam ν c) = {x : EuclideanSpace ℝ (Fin d) | ⟪x, ν⟫_ℝ = c} := by
  ext x; constructor
  · rintro ⟨y, rfl⟩; simp [hyperplaneParam, inner_add_left, real_inner_smul_left, hν,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2]
  · intro hx
    have hy : x - c • ν ∈ (ℝ ∙ ν)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hν, hx.out]; ring
    exact ⟨⟨x - c • ν, hy⟩, by simp [hyperplaneParam]⟩

/-- **Weighted hyperplane polynomial vanishing**. -/
theorem eq_zero_on_hyperplane_of_setIntegral_mul_sq_eq_zero {e : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) {c : ℝ} (he_sub : e ⊆ {x | ⟪x, ν⟫_ℝ = c})
    (he_meas : MeasurableSet e) (he_conv : Convex ℝ e) (he_pos : 0 < μHE[d - 1] e) {k : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_cont : ContinuousOn w e) (hw_nn : ∀ y ∈ e, 0 ≤ w y)
    (hw_pos : ∃ x₀ ∈ e, 0 < w x₀) (hint : IntegrableOn (fun y ↦ w y * (p y) ^ 2) e μHE[d - 1])
    (hzero : ∫ y in e, w y * (p y) ^ 2 ∂μHE[d - 1] = 0) :
    ∀ x ∈ {x : EuclideanSpace ℝ (Fin d) | ⟪x, ν⟫_ℝ = c}, p x = 0 := by
  let W := (ℝ ∙ ν)ᗮ; let φ : W → EuclideanSpace ℝ (Fin d) := hyperplaneParam ν c
  have hφ_iso : Isometry φ := TauCeti.isometry_smul_add_coe c
  have hφ_range := hyperplaneParam_range hν c; let e' : Set W := φ ⁻¹' e
  have he'_meas : MeasurableSet e' := he_meas.preimage hφ_iso.continuous.measurable
  have he'_conv : Convex ℝ e' := fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
    change φ (a • y₁ + b • y₂) ∈ e
    have haff : φ (a • y₁ + b • y₂) = a • φ y₁ + b • φ y₂ := by
      simp only [φ, hyperplaneParam, AffineMap.coe_mk, Submodule.coe_add, Submodule.coe_smul]
      calc c • ν + (a • (y₁ : EuclideanSpace ℝ (Fin d)) + b • (y₂ : EuclideanSpace ℝ (Fin d)))
          = (a + b) • (c • ν) +
              (a • (y₁ : EuclideanSpace ℝ (Fin d)) + b • (y₂ : EuclideanSpace ℝ (Fin d))) := by
            rw [hab, one_smul]
        _ = a • (c • ν + (y₁ : EuclideanSpace ℝ (Fin d))) +
              b • (c • ν + (y₂ : EuclideanSpace ℝ (Fin d))) := by module
    rw [haff]; exact he_conv hy₁ hy₂ ha hb hab
  have hmap := TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hν c
  rw [finrank_euclideanSpace_fin] at hmap
  have he_restr : μHE[d - 1].restrict e = (volume.restrict e').map φ := by
    have hφ_eq : (fun y : W ↦ c • ν + (y : EuclideanSpace ℝ (Fin d))) = φ := rfl
    have h1 : μHE[d - 1].restrict e = (μHE[d - 1].restrict {x | ⟪x, ν⟫_ℝ = c}).restrict e := by
      rw [Measure.restrict_restrict he_meas, Set.inter_eq_left.mpr he_sub]
    rw [h1, hmap, hφ_eq, Measure.restrict_map hφ_iso.continuous.measurable he_meas]
  have he'_pos : 0 < volume e' := by
    have he_eq : μHE[d - 1] e = (μHE[d - 1].restrict e) Set.univ := by simp
    rw [he_eq, he_restr, Measure.map_apply hφ_iso.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ] at he_pos; exact he_pos
  have he'_int : (interior e').Nonempty := by
    rw [he'_conv.interior_nonempty_iff_affineSpan_eq_top]; by_contra hne
    exact he'_pos.ne' (measure_mono_null (subset_affineSpan ℝ e')
      (MeasureTheory.Measure.addHaar_affineSubspace volume _ hne))
  obtain ⟨x₀, hx₀e, _⟩ := hw_pos; obtain ⟨y₀, hy₀⟩ := hφ_range.ge (he_sub hx₀e)
  have hy₀e' : y₀ ∈ e' := by change hyperplaneParam ν c y₀ ∈ e; rw [hy₀]; exact hx₀e
  obtain ⟨y₁, hy₁_int⟩ := he'_int
  have hw_nhds : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), 0 < w (φ ((1 - t) • y₀ + t • y₁)) := by
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ φ ((1 - t) • y₀ + t • y₁)
    have hcont_seg : Continuous γ := hφ_iso.continuous.comp
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
    have hlim0 : γ 0 = x₀ := by simpa [γ, φ] using hy₀
    have hmaps : Set.MapsTo γ (Ico 0 1) e := fun t ht ↦
      he'_conv hy₀e' (interior_subset hy₁_int) (by linarith [ht.2]) ht.1 (by ring)
    have hcomp_cont : ContinuousWithinAt (w ∘ γ) (Ico 0 1) 0 :=
      (hw_cont (γ 0) (hlim0.symm ▸ hx₀e)).comp hcont_seg.continuousWithinAt hmaps
    have h0 : 0 < (w ∘ γ) 0 := by change 0 < w (γ 0); rwa [hlim0]
    have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioo 0 1), 0 < (w ∘ γ) t :=
      (hcomp_cont.mono Ioo_subset_Ico_self).eventually (Ioi_mem_nhds h0)
    rwa [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one] at hev
  obtain ⟨t, ht_w, ht_pos, ht_lt⟩ := (hw_nhds.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  let y₂ : W := (1 - t) • y₀ + t • y₁
  have hy₂_int : y₂ ∈ interior e' :=
    he'_conv.combo_self_interior_mem_interior hy₀e' hy₁_int (by linarith) ht_pos (by ring)
  have hcont_wφ : ContinuousOn (fun y : W ↦ w (φ y)) (interior e') :=
    ContinuousOn.comp hw_cont hφ_iso.continuous.continuousOn
      (fun y (hy : y ∈ interior e') ↦ (interior_subset hy : y ∈ e'))
  obtain ⟨U₀, hU₀_open, hU₀_eq⟩ := isOpen_induced_iff.mp
    (isOpen_lt continuous_const (continuousOn_iff_continuous_domRestrict.mp hcont_wφ))
  let U : Set W := interior e' ∩ U₀; have hU_open : IsOpen U := isOpen_interior.inter hU₀_open
  have hU_pos : ∀ y ∈ U, 0 < w (φ y) := fun y hy ↦ by
    have : (⟨y, hy.1⟩ : interior e') ∈ Subtype.val ⁻¹' U₀ := hy.2; rw [hU₀_eq] at this; exact this
  have hy₂U : y₂ ∈ U := ⟨hy₂_int, by
    have : (⟨y₂, hy₂_int⟩ : interior e') ∈ Subtype.val ⁻¹' U₀ := by rw [hU₀_eq]; exact ht_w
    exact this⟩
  have hU_sub : U ⊆ e' := Set.inter_subset_left.trans interior_subset
  have hint_e' : IntegrableOn (fun y : W ↦ w (φ y) * (p (φ y)) ^ 2) e' volume := by
    change Integrable ((fun x ↦ w x * (p x) ^ 2) ∘ φ) (volume.restrict e')
    rw [← hφ_iso.isClosedEmbedding.measurableEmbedding.integrable_map_iff, ← he_restr]; exact hint
  have hint_eq : ∫ y in e', w (φ y) * (p (φ y)) ^ 2 = ∫ x in e, w x * (p x) ^ 2 ∂μHE[d - 1] := by
    have hm := hφ_iso.isClosedEmbedding.measurableEmbedding.integral_map
      (μ := volume.restrict e') (fun x ↦ w x * (p x) ^ 2)
    rw [← he_restr] at hm; exact hm.symm
  have hnn_e' : ∀ y ∈ e', 0 ≤ w (φ y) * (p (φ y)) ^ 2 := fun y hy ↦
    mul_nonneg (hw_nn (φ y) hy) (sq_nonneg _)
  have hU_zero : ∫ y in U, w (φ y) * (p (φ y)) ^ 2 = 0 := by
    have h1 : 0 ≤ ∫ y in U, w (φ y) * (p (φ y)) ^ 2 ∂volume :=
      setIntegral_nonneg hU_open.measurableSet fun y hy ↦ hnn_e' y (hU_sub hy)
    have h2 := setIntegral_mono_set hint_e'
      ((ae_restrict_iff' he'_meas).mpr (Filter.Eventually.of_forall hnn_e'))
        (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hU_sub, measure_empty]))
    linarith [hint_eq, hzero]
  have hp_cont : ContinuousOn (fun y : W ↦ w (φ y) * (p (φ y)) ^ 2) U :=
    (hcont_wφ.mono Set.inter_subset_left).mul
      (((contDiff_of_mem_polyFunSubmodule hp).continuous.comp hφ_iso.continuous).pow 2).continuousOn
  have hp_U : ∀ y ∈ U, p (φ y) = 0 := fun y hy ↦ sq_eq_zero_iff.mp <|
    (mul_eq_zero.mp (continuous_eq_zero_on_open_of_nonneg_integral_eq_zero hU_open hp_cont
      (fun z hz ↦ hnn_e' z (hU_sub hz)) (hint_e'.mono_set hU_sub) hU_zero y hy)).resolve_left
      (hU_pos y hy).ne'
  have hpφ_zero : (fun y : W ↦ p (φ y)) = 0 :=
    polyFunSubmodule_eq_zero_of_eqOn_zero
      (by rw [hU_open.interior_eq]; exact ⟨y₂, hy₂U⟩)
      (comp_affineMap_mem_polyFunSubmodule hp (hyperplaneParam ν c)) hp_U
  intro x hx; obtain ⟨y, rfl⟩ := hφ_range.ge hx; exact congrFun hpφ_zero y

theorem eq_zero_on_hyperplane_of_isClosed_setIntegral_mul_sq_eq_zero
    {e : Set (EuclideanSpace ℝ (Fin d))} {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) {c : ℝ}
    (he_sub : e ⊆ {x | ⟪x, ν⟫_ℝ = c}) (he_closed : IsClosed e) (he_bdd : Bornology.IsBounded e)
    (he_conv : Convex ℝ e) (he_pos : 0 < μHE[d - 1] e) {k : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_cont : ContinuousOn w e) (hw_nn : ∀ y ∈ e, 0 ≤ w y)
    (hw_pos : ∃ x₀ ∈ e, 0 < w x₀) (hzero : ∫ y in e, w y * (p y) ^ 2 ∂μHE[d - 1] = 0) :
    ∀ x ∈ {x : EuclideanSpace ℝ (Fin d) | ⟪x, ν⟫_ℝ = c}, p x = 0 := by
  have _ : IsFiniteMeasure (μHE[d - 1].restrict e) :=
    isFiniteMeasure_restrict.mpr (hyperplane_hausdorffMeasure_ne_top_of_isBounded hν he_sub he_bdd)
  have he_comp : IsCompact e := by rw [← he_closed.closure_eq]; exact he_bdd.isCompact_closure
  have hprod_cont : ContinuousOn (fun y ↦ w y * (p y) ^ 2) e :=
    hw_cont.mul ((contDiff_of_mem_polyFunSubmodule hp).continuous.pow 2).continuousOn
  obtain ⟨M, hM⟩ := he_comp.exists_bound_of_continuousOn hprod_cont
  exact eq_zero_on_hyperplane_of_setIntegral_mul_sq_eq_zero hν he_sub he_closed.measurableSet
    he_conv he_pos hp hw_cont hw_nn hw_pos (Integrable.of_bound
      (hprod_cont.aestronglyMeasurable he_closed.measurableSet) M
      (by filter_upwards [ae_restrict_mem he_closed.measurableSet] with y hy; exact hM y hy)) hzero

/-- **Unweighted hyperplane polynomial vanishing**. -/
theorem eq_zero_on_hyperplane_of_setIntegral_sq_eq_zero {e : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) {c : ℝ} (he_sub : e ⊆ {x | ⟪x, ν⟫_ℝ = c})
    (he_meas : MeasurableSet e) (he_bdd : Bornology.IsBounded e) (he_conv : Convex ℝ e)
    (he_pos : 0 < μHE[d - 1] e) {k : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k)
    (hzero : ∫ y in e, (p y) ^ 2 ∂μHE[d - 1] = 0) :
    ∀ x ∈ {x : EuclideanSpace ℝ (Fin d) | ⟪x, ν⟫_ℝ = c}, p x = 0 := by
  obtain ⟨x₀, hx₀⟩ : e.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at he_pos
    exact lt_irrefl 0 he_pos
  have hint : IntegrableOn (fun y ↦ (1 : ℝ) * (p y) ^ 2) e μHE[d - 1] := by
    simp only [one_mul]
    exact (memLp_of_mem_polyFunSubmodule (μ := μHE[d - 1]) he_meas he_bdd
      (hyperplane_hausdorffMeasure_ne_top_of_isBounded hν he_sub he_bdd) hp).integrable_sq
  exact eq_zero_on_hyperplane_of_setIntegral_mul_sq_eq_zero hν he_sub he_meas he_conv he_pos hp
    continuousOn_const (fun _ _ ↦ zero_le_one) ⟨x₀, hx₀, zero_lt_one⟩ hint (by simpa using hzero)

theorem polyToFaceLp_eq_zero_iff_eq_zero_on_hyperplane {e : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) {c : ℝ} (he_sub : e ⊆ {x | ⟪x, ν⟫_ℝ = c})
    (he_meas : MeasurableSet e) (he_bdd : Bornology.IsBounded e) (he_conv : Convex ℝ e)
    (he_pos : 0 < μHE[d - 1] e) (he_fin : μHE[d - 1] e ≠ ⊤) {k : ℕ}
    (q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    polyToFaceLp e he_meas he_bdd he_fin k q = 0 ↔
      ∀ x ∈ {x : EuclideanSpace ℝ (Fin d) | ⟪x, ν⟫_ℝ = c}, q.1 x = 0 := by
  constructor
  · intro h0; have hsq : ∫ y in e, (q.1 y) ^ 2 ∂μHE[d - 1] = 0 := by
      rw [← norm_sq_polyToFaceLp e he_meas he_bdd he_fin k q, h0, norm_zero, sq, zero_mul]
    exact eq_zero_on_hyperplane_of_setIntegral_sq_eq_zero hν he_sub he_meas he_bdd he_conv
      he_pos q.2 hsq
  · intro hzero; apply Lp.ext
    filter_upwards [coeFn_polyToFaceLp_ae e he_meas he_bdd he_fin k q, ae_restrict_mem he_meas,
      Lp.coeFn_zero ℝ 2 (μHE[d - 1].restrict e)] with y hy hye hy0
    rw [hy, hy0, hzero y (he_sub hye)]; rfl

/-- **Exact hyperplane Bézout factorization**. -/
theorem eq_zero_on_hyperplane_iff_exists_mul_signedDist {ν : EuclideanSpace ℝ (Fin d)}
    (hν : ‖ν‖ = 1) (c : ℝ) (k : ℕ) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    (∀ x ∈ {x : EuclideanSpace ℝ (Fin d) | ⟪x, ν⟫_ℝ = c}, p x = 0) ↔
      ∃ q ∈ polyFunSubmodulePred (EuclideanSpace ℝ (Fin d)) k,
        ∀ x, p x = (c - ⟪x, ν⟫_ℝ) * q x := by
  classical
  constructor
  · intro hvanish; have hd : 0 < d := dim_pos_of_unit hν; let i₀ : Fin d := ⟨0, hd⟩
    let Lcoord : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ) :=
      { toFun := fun y ↦ Function.update y i₀ (c - y i₀)
        invFun := fun y ↦ Function.update y i₀ (c - y i₀)
        left_inv := fun y ↦ by ext i; by_cases hi : i = i₀ <;> simp [hi]
        right_inv := fun y ↦ by ext i; by_cases hi : i = i₀ <;> simp [hi]
        linear :=
          { toFun := fun y ↦ Function.update y i₀ (-y i₀)
            invFun := fun y ↦ Function.update y i₀ (-y i₀)
            map_add' := fun x y ↦ by ext i; by_cases hi : i = i₀ <;> simp [hi]; ring
            map_smul' := fun r x ↦ by ext i; by_cases hi : i = i₀ <;> simp [hi]
            left_inv := fun y ↦ by ext i; by_cases hi : i = i₀ <;> simp [hi]
            right_inv := fun y ↦ by ext i; by_cases hi : i = i₀ <;> simp [hi] }
        map_vadd' := fun p v ↦ by ext i; by_cases hi : i = i₀ <;> simp [hi, vadd_eq_add]; ring }
    let T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] (Fin d → ℝ) :=
      ((unitVectorOrthonormalBasis hν).repr.toLinearEquiv.trans
        (WithLp.linearEquiv 2 ℝ (Fin d → ℝ))).toAffineEquiv.trans Lcoord
    have hT0 : ∀ x, T x i₀ = c - ⟪x, ν⟫_ℝ := fun x ↦ by
      simp [T, Lcoord, unitVectorBasis_repr_zero, i₀]
    obtain ⟨P, hP_mem, hP_eq⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv T).mp hp
    have hP_vanish : ∀ y : Fin d → ℝ, y i₀ = 0 → MvPolynomial.eval y P = 0 := fun y hy0 ↦ by
      have hx : ⟪T.symm y, ν⟫_ℝ = c := by
        have h1 : c - ⟪T.symm y, ν⟫_ℝ = 0 := by
          rw [← hT0 (T.symm y), AffineEquiv.apply_symm_apply, hy0]
        linarith
      rw [← AffineEquiv.apply_symm_apply T y, ← hP_eq (T.symm y)]; exact hvanish (T.symm y) hx
    let P₀ := ∑ s ∈ P.support.filter (fun s ↦ s i₀ = 0), MvPolynomial.monomial s (P.coeff s)
    let Q := ∑ s ∈ P.support.filter (fun s ↦ 0 < s i₀),
      MvPolynomial.monomial (s - Finsupp.single i₀ 1) (P.coeff s)
    have hsplit : P = P₀ + MvPolynomial.X i₀ * Q := by
      rw [Finset.mul_sum]
      have hmul : ∀ s ∈ P.support.filter (fun s ↦ 0 < s i₀),
          MvPolynomial.X i₀ * MvPolynomial.monomial (s - Finsupp.single i₀ 1) (P.coeff s) =
            MvPolynomial.monomial s (P.coeff s) := fun s hs ↦ by
        have hle := Finsupp.single_le_iff.mpr (Nat.succ_le_of_lt (Finset.mem_filter.mp hs).2)
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hle]
      rw [Finset.sum_congr rfl hmul]
      have hfil : P.support.filter (fun s ↦ ¬ s i₀ = 0) = P.support.filter (fun s ↦ 0 < s i₀) := by
        ext s; simp [Nat.pos_iff_ne_zero]
      rw [← hfil, Finset.sum_filter_add_sum_filter_not, ← MvPolynomial.as_sum]
    have hP₀_zero : P₀ = 0 := by
      apply MvPolynomial.funext; intro z; let z' := Function.update z i₀ 0
      have heval_eq : MvPolynomial.eval z P₀ = MvPolynomial.eval z' P₀ := by
        simp only [P₀, map_sum, MvPolynomial.eval_monomial]
        refine Finset.sum_congr rfl fun s hs ↦ ?_; congr 1; refine Finsupp.prod_congr fun i _ ↦ ?_
        by_cases hi : i = i₀
        · subst hi; simp [(Finset.mem_filter.mp hs).2]
        · simp [z', hi]
      have hs := congrArg (MvPolynomial.eval z') hsplit
      rw [map_add, map_mul, MvPolynomial.eval_X, show z' i₀ = 0 by simp [z'], zero_mul,
        add_zero] at hs
      rw [heval_eq, ← hs, hP_vanish z' (by simp [z']), map_zero]
    rw [hP₀_zero, zero_add] at hsplit
    cases k with
    | zero =>
      refine ⟨0, Submodule.zero_mem _, fun x ↦ ?_⟩
      have hempty : P.support.filter (fun s ↦ 0 < s i₀) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro s hs
        have hdeg : s.degree ≤ 0 := (MvPolynomial.le_totalDegree hs).trans
          ((MvPolynomial.mem_restrictTotalDegree (Fin d) 0 P).mp hP_mem)
        have hsi : s i₀ ≤ s.degree := Finsupp.le_degree i₀ s; omega
      have hQ0 : Q = 0 := by simp [Q, hempty]
      rw [hP_eq x, hsplit, hQ0, mul_zero, map_zero]; simp
    | succ k =>
      have hQ_mem : Q ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k := by
        refine Submodule.sum_mem _ fun s hs ↦ ?_
        have hs_deg : s.degree ≤ k + 1 :=
          (MvPolynomial.le_totalDegree (Finset.mem_filter.mp hs).1).trans
            ((MvPolynomial.mem_restrictTotalDegree (Fin d) (k + 1) P).mp hP_mem)
        have hle := Finsupp.single_le_iff.mpr (Nat.succ_le_of_lt (Finset.mem_filter.mp hs).2)
        have hsub_deg : (s - Finsupp.single i₀ 1).degree ≤ k := by
          have h1 : (s - Finsupp.single i₀ 1 + Finsupp.single i₀ 1).degree = s.degree := by
            rw [tsub_add_cancel_of_le hle]
          simp only [Finsupp.degree_eq_sum, Finsupp.coe_add, Pi.add_apply,
            Finset.sum_add_distrib] at h1
          have h2 : ∑ x : Fin d, (Finsupp.single i₀ 1) x = 1 := by simp [Finsupp.single_apply]
          rw [h2] at h1; rw [Finsupp.degree_eq_sum] at hs_deg ⊢; omega
        exact MvPolynomial.monomial_mem_restrictTotalDegree hsub_deg (P.coeff s)
      refine ⟨fun x ↦ MvPolynomial.eval (T x) Q, ?_, fun x ↦ ?_⟩
      · rw [polyFunSubmodulePred_succ]
        exact (Module.mem_polyFunSubmodule_iff_of_affineEquiv T).mpr ⟨Q, hQ_mem, fun _ ↦ rfl⟩
      · rw [hP_eq x, hsplit, map_mul, MvPolynomial.eval_X, hT0 x]
  · rintro ⟨q, _, hq⟩ x hx; rw [hq x, hx.out, sub_self, zero_mul]

/-- **Unique hyperplane Bézout factorization**. -/
theorem eq_zero_on_hyperplane_iff_existsUnique_mul_signedDist {ν : EuclideanSpace ℝ (Fin d)}
    (hν : ‖ν‖ = 1) (c : ℝ) (k : ℕ) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    (∀ x ∈ {x : EuclideanSpace ℝ (Fin d) | ⟪x, ν⟫_ℝ = c}, p x = 0) ↔
      ∃! q, q ∈ polyFunSubmodulePred (EuclideanSpace ℝ (Fin d)) k ∧
        ∀ x, p x = (c - ⟪x, ν⟫_ℝ) * q x := by
  rw [eq_zero_on_hyperplane_iff_exists_mul_signedDist hν c k hp]
  constructor
  · rintro ⟨q, hq_mem, hq⟩
    refine ⟨q, ⟨hq_mem, hq⟩, fun q' ⟨hq'_mem, hq'⟩ ↦ ?_⟩
    have hdiff : (q' - q) ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k :=
      Submodule.sub_mem _ (polyFunSubmodulePred_le k hq'_mem) (polyFunSubmodulePred_le k hq_mem)
    have hU : IsOpen {x : EuclideanSpace ℝ (Fin d) | c - ⟪x, ν⟫_ℝ ≠ 0} :=
      isOpen_ne.preimage (continuous_const.sub (continuous_id.inner continuous_const))
    have hne : {x : EuclideanSpace ℝ (Fin d) | c - ⟪x, ν⟫_ℝ ≠ 0}.Nonempty :=
      ⟨(c + 1) • ν, by simp [real_inner_smul_left, hν]⟩
    have hvan : ∀ x ∈ {x : EuclideanSpace ℝ (Fin d) | c - ⟪x, ν⟫_ℝ ≠ 0}, (q' - q) x = 0 := by
      intro x hx; rw [Pi.sub_apply, sub_eq_zero]
      exact mul_left_cancel₀ hx ((hq' x).symm.trans (hq x))
    have hzero := polyFunSubmodule_eq_zero_of_eqOn_zero
      (by rw [hU.interior_eq]; exact hne) hdiff hvan
    exact sub_eq_zero.mp hzero
  · rintro ⟨q, ⟨hq_mem, hq⟩, _⟩; exact ⟨q, hq_mem, hq⟩

end Hyperplane

/-! ### 4. Uniform Scaled $L^2$ Polynomial Gradient Inverse Inequality -/

section InverseInequality

theorem setIntegral_homothety {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {h_K : ℝ} (hhK : 0 < h_K)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in (fun z ↦ x₀ + h_K • z) '' s, g x =
      h_K ^ d * ∫ u in s, g (x₀ + h_K • u) := by
  let A := homothetyAffineEquiv x₀ hhK.ne'
  let Alin : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    h_K • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  have hA_has : ∀ u, HasFDerivAt (fun z ↦ x₀ + h_K • z) (0 + Alin) u := fun u ↦
    (hasFDerivAt_const (𝕜 := ℝ) x₀ u).add ((hasFDerivAt_id (𝕜 := ℝ) u).const_smul h_K)
  have hA_eq : (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = fun z ↦ x₀ + h_K • z :=
    funext (homothetyAffineEquiv_apply x₀ hhK.ne')
  have hdet : |(0 + Alin).det| = h_K ^ d := by
    rw [zero_add]
    change |LinearMap.det (h_K • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin d)))| = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos hhK d)]
  have h := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun u _ ↦ (hA_has u).hasFDerivWithinAt) (hA_eq ▸ A.injective).injOn (g := g)
  rw [hdet] at h; simpa [smul_eq_mul, integral_const_mul] using h

/-- **Uniform scaled $L^2$ polynomial gradient inverse inequality**: on bounded open cells `K`
satisfying `ball x₀ (ρ₀ * h_K) ⊆ K ⊆ closedBall x₀ h_K`, the $L^2(K)$ gradient norm of any
degree-`≤ k` polynomial is bounded by `C_inv * h_K⁻¹` times its $L^2(K)$ norm, with `C_inv > 0`
depending only on `d`, `k`, and `ρ₀`. -/
theorem exists_poly_grad_l2_inverse_const (d k : ℕ) (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀) :
    ∃ C_inv > 0, ∀ (K : Opens (EuclideanSpace ℝ (Fin d)))
      (x₀ : EuclideanSpace ℝ (Fin d)) {h_K : ℝ}, 0 < h_K →
      Metric.ball x₀ (ρ₀ * h_K) ⊆ (K : Set (EuclideanSpace ℝ (Fin d))) →
      (K : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.closedBall x₀ h_K →
      ∀ q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k,
        (∫ x in (K : Set (EuclideanSpace ℝ (Fin d))), ‖fderiv ℝ q x‖ ^ 2).sqrt ≤
          C_inv * h_K⁻¹ * (∫ x in (K : Set (EuclideanSpace ℝ (Fin d))), (q x) ^ 2).sqrt := by
  let E := EuclideanSpace ℝ (Fin d)
  let Bρ : Opens E := ⟨Metric.ball 0 ρ₀, Metric.isOpen_ball⟩
  let T₁ := polyToCellLp Bρ Metric.isBounded_ball k
  have _ : CompactSpace (Metric.closedBall (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let T₂ := polyFunFDerivRestrictLM (E := E) k (Metric.closedBall 0 1)
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_norm_le_mul_norm_of_injective
    (E₂ := C(Metric.closedBall (0 : E) 1, E →L[ℝ] ℝ)) T₁
    (polyToCellLp_injective Bρ Metric.isBounded_ball k ⟨0, Metric.mem_ball_self hρ₀⟩) T₂
  have hV₁_pos : 0 < volume.real (Metric.closedBall (0 : E) 1) := ENNReal.toReal_pos
    (lt_of_lt_of_le (Metric.measure_ball_pos volume 0 zero_lt_one)
      (measure_mono Metric.ball_subset_closedBall)).ne'
    (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  let C_inv : ℝ := Real.sqrt (volume.real (Metric.closedBall (0 : E) 1)) * C₀
  refine ⟨C_inv, mul_pos (Real.sqrt_pos.mpr hV₁_pos) hC₀_pos,
    fun K x₀ h_K hhK hball_sub hsub_closed q hq ↦ ?_⟩
  let A := homothetyAffineEquiv x₀ hhK.ne'
  have hA_eq : (A : E → E) = fun z ↦ x₀ + h_K • z :=
    funext (homothetyAffineEquiv_apply x₀ hhK.ne')
  let Khat : Set E := A ⁻¹' (K : Set _)
  have hKhat_open : IsOpen Khat := K.isOpen.preimage A.toContinuousAffineEquiv.continuous
  have hBρ_sub : Metric.ball (0 : E) ρ₀ ⊆ Khat := fun u hu ↦ hball_sub <| by
    rw [Metric.mem_ball, dist_zero_right] at hu
    rw [Metric.mem_ball, dist_eq_norm, homothetyAffineEquiv_apply,
      add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hhK.le, mul_comm]
    exact mul_lt_mul_of_pos_right hu hhK
  have hKhat_sub : Khat ⊆ Metric.closedBall (0 : E) 1 := fun u hu ↦ by
    have hmem : A u ∈ Metric.closedBall x₀ h_K := hsub_closed hu
    rw [Metric.mem_closedBall, dist_eq_norm, homothetyAffineEquiv_apply,
      add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hhK.le, mul_comm] at hmem
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_mul_le_mul_right (by simpa using hmem) hhK
  let p : E → ℝ := fun u ↦ q (x₀ + h_K • u)
  have hp : p ∈ Module.polyFunSubmodule E k := by
    have hp_eq : p = fun u ↦ q (A u) := funext fun u ↦ by simp [p, hA_eq]
    rw [hp_eq]; exact comp_affineMap_mem_polyFunSubmodule hq A.toAffineMap
  have hderiv_scale : ∀ u : E, ‖fderiv ℝ q (x₀ + h_K • u)‖ = h_K⁻¹ * ‖fderiv ℝ p u‖ := fun u ↦ by
    have hA_has : HasFDerivAt (fun z ↦ x₀ + h_K • z) (h_K • ContinuousLinearMap.id ℝ E) u := by
      have h0 := (hasFDerivAt_const (𝕜 := ℝ) x₀ u).add ((hasFDerivAt_id (𝕜 := ℝ) u).const_smul h_K)
      rwa [zero_add] at h0
    have hq_diff :=
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq).1
        (x₀ + h_K • u)
    have hlin : fderiv ℝ p u = h_K • fderiv ℝ q (x₀ + h_K • u) := by
      change fderiv ℝ (q ∘ fun z ↦ x₀ + h_K • z) u = _
      rw [(hq_diff.hasFDerivAt.comp u hA_has).fderiv, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.comp_id]
    rw [hlin, norm_smul, Real.norm_of_nonneg hhK.le, inv_mul_cancel_left₀ hhK.ne']
  have hAK : (fun z ↦ x₀ + h_K • z) '' Khat = (K : Set E) := by
    rw [← hA_eq]; exact A.image_preimage _
  have hInt_grad : ∫ x in (K : Set E), ‖fderiv ℝ q x‖ ^ 2 =
      h_K ^ d * (h_K⁻¹ ^ 2 * ∫ u in Khat, ‖fderiv ℝ p u‖ ^ 2) := by
    rw [← hAK, setIntegral_homothety x₀ hhK hKhat_open.measurableSet]
    simp_rw [hderiv_scale, mul_pow, integral_const_mul]; rfl
  have hInt_val : ∫ x in (K : Set E), (q x) ^ 2 = h_K ^ d * ∫ u in Khat, (p u) ^ 2 := by
    rw [← hAK, setIntegral_homothety x₀ hhK hKhat_open.measurableSet]
  have hint_B1 : IntegrableOn (fun u : E ↦ ‖fderiv ℝ p u‖ ^ 2) (Metric.closedBall 0 1) volume :=
    ((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).2.norm.pow 2
      ).continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
  have hint_Khat : IntegrableOn (fun u : E ↦ (p u) ^ 2) Khat volume :=
    (memLp_of_mem_polyFunSubmodule hKhat_open.measurableSet
      (Metric.isBounded_closedBall.subset hKhat_sub)
      (ne_top_of_le_ne_top (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
        (measure_mono hKhat_sub)) hp).integrable_sq
  have h1 : ∫ u in Khat, ‖fderiv ℝ p u‖ ^ 2 ≤
      (volume.real (Metric.closedBall (0 : E) 1) * C₀ ^ 2) * ∫ u in Khat, (p u) ^ 2 := by
    have hB1 : ∫ u in Metric.closedBall (0 : E) 1, ‖fderiv ℝ p u‖ ^ 2 ≤
        volume.real (Metric.closedBall (0 : E) 1) * (C₀ * ‖T₁ ⟨p, hp⟩‖) ^ 2 := by
      calc ∫ u in Metric.closedBall (0 : E) 1, ‖fderiv ℝ p u‖ ^ 2
          ≤ ∫ _ in Metric.closedBall (0 : E) 1, (C₀ * ‖T₁ ⟨p, hp⟩‖) ^ 2 :=
            setIntegral_mono_on hint_B1
              (integrableOn_const (isCompact_closedBall 0 1).measure_lt_top.ne)
              measurableSet_closedBall fun u hu ↦ sq_le_sq'
                (by have := mul_nonneg hC₀_pos.le (norm_nonneg (T₁ ⟨p, hp⟩));
                    linarith [norm_nonneg (fderiv ℝ p u)])
                ((ContinuousMap.norm_coe_le_norm (T₂ ⟨p, hp⟩) ⟨u, hu⟩).trans (hC₀ ⟨p, hp⟩))
        _ = volume.real (Metric.closedBall (0 : E) 1) * (C₀ * ‖T₁ ⟨p, hp⟩‖) ^ 2 := by
            rw [setIntegral_const, smul_eq_mul]
    calc ∫ u in Khat, ‖fderiv ℝ p u‖ ^ 2
        ≤ ∫ u in Metric.closedBall (0 : E) 1, ‖fderiv ℝ p u‖ ^ 2 :=
          setIntegral_mono_set hint_B1 (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hKhat_sub, measure_empty]))
      _ ≤ volume.real (Metric.closedBall (0 : E) 1) * (C₀ * ‖T₁ ⟨p, hp⟩‖) ^ 2 := hB1
      _ = (volume.real (Metric.closedBall (0 : E) 1) * C₀ ^ 2) *
            ∫ u in Metric.ball (0 : E) ρ₀, (p u) ^ 2 := by
          have hn := norm_sq_polyToCellLp Bρ Metric.isBounded_ball k ⟨p, hp⟩
          change ‖T₁ ⟨p, hp⟩‖ ^ 2 = ∫ u in Metric.ball (0 : E) ρ₀, (p u) ^ 2 at hn
          rw [mul_pow, hn]; ring
      _ ≤ (volume.real (Metric.closedBall (0 : E) 1) * C₀ ^ 2) * ∫ u in Khat, (p u) ^ 2 :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_Khat
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hBρ_sub, measure_empty])))
            (by positivity)
  have hsq_bound : ∫ x in (K : Set E), ‖fderiv ℝ q x‖ ^ 2 ≤
      (C_inv * h_K⁻¹) ^ 2 * ∫ x in (K : Set E), (q x) ^ 2 := by
    rw [hInt_grad, hInt_val]
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (pow_nonneg hhK.le d) (sq_nonneg h_K⁻¹))
    calc h_K ^ d * (h_K⁻¹ ^ 2 * ∫ u in Khat, ‖fderiv ℝ p u‖ ^ 2)
        = (h_K ^ d * h_K⁻¹ ^ 2) * ∫ u in Khat, ‖fderiv ℝ p u‖ ^ 2 := by ring
      _ ≤ (h_K ^ d * h_K⁻¹ ^ 2) * ((volume.real (Metric.closedBall (0 : E) 1) * C₀ ^ 2) *
            ∫ u in Khat, (p u) ^ 2) := h2
      _ = (C_inv * h_K⁻¹) ^ 2 * (h_K ^ d * ∫ u in Khat, (p u) ^ 2) := by
          simp only [C_inv, mul_pow, Real.sq_sqrt hV₁_pos.le]; ring
  calc (∫ x in (K : Set E), ‖fderiv ℝ q x‖ ^ 2).sqrt
      ≤ ((C_inv * h_K⁻¹) ^ 2 * ∫ x in (K : Set E), (q x) ^ 2).sqrt := Real.sqrt_le_sqrt hsq_bound
    _ = C_inv * h_K⁻¹ * (∫ x in (K : Set E), (q x) ^ 2).sqrt := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

end InverseInequality

end WeakGalerkin
end
