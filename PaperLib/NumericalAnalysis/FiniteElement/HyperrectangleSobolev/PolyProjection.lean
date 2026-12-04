module

public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Approximation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Orthogonal Polynomial Projections on Hyperrectangles and Intervals

Develops the $L^2(\mathrm{openBox}\;a\;b)$-orthogonal projection `FiniteElement.coordPolyProj`
onto the tensor-product polynomial space `coordPolySubmodule p` (`ℚ_p`), affine equivariance via
change of variables on `openBox a b`, the 1D interval projection `intervalPolyProj` onto univariate
polynomials `intervalPolySubmodule k` (`ℙ_k`), orthonormal-basis expansions, inverse inequalities,
and 1D $H^1((0, 1))$-stability of `intervalPolyProjCont`.

## Main declarations
- `FiniteElement.polyToWkp_value_injective_openBox`, `FiniteElement.coordPolyLpMap`,
  `FiniteElement.coordPolyLpSubmodule`, `FiniteElement.coordPolyLpEquiv`,
  `FiniteElement.coordPolyLpProj`, `FiniteElement.coordPolyProj`,
  `FiniteElement.coordPolyProjWkp`
- `FiniteElement.integral_coordPolyProj_mul`, `FiniteElement.eq_coordPolyProj_of_integral_eq`,
  `FiniteElement.setIntegral_openBox_eq_mul_zero_one`,
  `FiniteElement.coordPolyProj_comp_boxAffineMap`
- `FiniteElement.intervalPolySubmodule`, `FiniteElement.intervalPolyLpMap`,
  `FiniteElement.intervalPolyLpSubmodule`, `FiniteElement.intervalPolyProj`,
  `FiniteElement.intervalPolyProjCont`, `FiniteElement.intervalPolyBasis`
- `FiniteElement.exists_iteratedDeriv_intervalPoly_unit_le`,
  `FiniteElement.exists_deriv_intervalPolyProj_unit_le`
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff InnerProductSpace

namespace FiniteElement

section BoxPolyProjection

variable {n : ℕ}

/-- Injectivity of `L^2(openBox a b)` evaluation on `coordPolySubmodule p` whenever `a i < b i`
  for all coordinates `i`. -/
theorem polyToWkp_value_injective_openBox {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) (k : ℕ)
    (p : Fin n → ℕ) :
    Function.Injective (fun q : coordPolySubmodule p ↦
      TauCeti.Wkp.value k (polyToWkp (openBox a b) (isBounded_openBox a b) k q)) := by
  intro q₁ q₂ h
  let Q₀ := openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)
  let Q := openBox a b
  have hfun : ∀ x, boxLinearEquiv hab x + WithLp.toLp 2 a = boxAffineMap a b x := fun x ↦
    (boxAffineMap_eq_boxLinearEquiv_add hab x).symm
  have hUV : (Q₀ : Set _) =
      (fun x ↦ boxLinearEquiv hab x + WithLp.toLp 2 a) ⁻¹' (Q : Set _) := by
    have hEq : (fun x ↦ boxLinearEquiv hab x + WithLp.toLp 2 a) = boxAffineMap a b :=
      funext hfun
    rw [hEq, preimage_boxAffineMap_openBox hab]
  have hqmp := qmp_affine_restrict (boxLinearEquiv hab) (WithLp.toLp 2 a) hUV
  have haeQ : (q₁.1 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Q : Set _)] q₂.1 := by
    have h1 := value_polyToWkp_ae Q (isBounded_openBox a b) k q₁
    have h2 := value_polyToWkp_ae Q (isBounded_openBox a b) k q₂
    change TauCeti.Wkp.value k (polyToWkp Q (isBounded_openBox a b) k q₁) =
      TauCeti.Wkp.value k (polyToWkp Q (isBounded_openBox a b) k q₂) at h
    rw [h] at h1
    exact h1.symm.trans h2
  have hae0 : (fun x ↦ q₁.1 (boxAffineMap a b x)) =ᵐ[volume.restrict (Q₀ : Set _)]
      (fun x ↦ q₂.1 (boxAffineMap a b x)) := by
    filter_upwards [hqmp.ae haeQ] with x hx
    change q₁.1 (boxLinearEquiv hab x + WithLp.toLp 2 a) =
      q₂.1 (boxLinearEquiv hab x + WithLp.toLp 2 a) at hx
    rw [← hfun x]
    exact hx
  let q₁hat : coordPolySubmodule p :=
    ⟨fun x ↦ q₁.1 (boxAffineMap a b x), comp_boxAffineMap_mem_coordPolySubmodule a b q₁.2⟩
  let q₂hat : coordPolySubmodule p :=
    ⟨fun x ↦ q₂.1 (boxAffineMap a b x), comp_boxAffineMap_mem_coordPolySubmodule a b q₂.2⟩
  have hval_eq : TauCeti.Wkp.value k (polyToWkp Q₀ (isBounded_openBox 0 1) k q₁hat) =
      TauCeti.Wkp.value k (polyToWkp Q₀ (isBounded_openBox 0 1) k q₂hat) := by
    apply Lp.ext
    exact (value_polyToWkp_ae Q₀ (isBounded_openBox 0 1) k q₁hat).trans
      (hae0.trans (value_polyToWkp_ae Q₀ (isBounded_openBox 0 1) k q₂hat).symm)
  have hhat_eq : q₁hat = q₂hat := polyToWkp_value_injective_zero_one k p hval_eq
  ext y
  have hy := congrFun (congrArg Subtype.val hhat_eq) (boxAffineMapInv hab y)
  simpa only [q₁hat, q₂hat, boxAffineMap_comp_boxAffineMapInv] using hy

/-- Canonical `L^2(openBox a b)` embedding of `coordPolySubmodule p`. -/
def coordPolyLpMap (a b : Fin n → ℝ) (p : Fin n → ℕ) :
    coordPolySubmodule p →ₗ[ℝ]
      Lp ℝ (2 : ℝ≥0∞) (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin n)))) :=
  (TauCeti.Wkp.valueL (mu := volume) (Omega := openBox a b) (p := 2) 0).toLinearMap.comp
    (polyToWkpLM (openBox a b) (isBounded_openBox a b) 0 p)

/-- Evaluation of `coordPolyLpMap a b p` via `polyToWkp`. -/
@[grind =]
theorem coordPolyLpMap_apply (a b : Fin n → ℝ) (p : Fin n → ℕ) (q : coordPolySubmodule p) :
    coordPolyLpMap a b p q =
      TauCeti.Wkp.value 0 (polyToWkp (openBox a b) (isBounded_openBox a b) 0 q) := by
  rw [coordPolyLpMap, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    TauCeti.Wkp.valueL_apply, polyToWkpLM_apply]

/-- Injectivity of `coordPolyLpMap a b p` when `a i < b i` for all `i`. -/
theorem coordPolyLpMap_injective {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) (p : Fin n → ℕ) :
    Function.Injective (coordPolyLpMap a b p) := by
  intro q₁ q₂ h
  simp only [coordPolyLpMap_apply] at h
  exact polyToWkp_value_injective_openBox hab 0 p h

/-- Closed finite-dimensional polynomial subspace inside `L^2(openBox a b)`. -/
def coordPolyLpSubmodule (a b : Fin n → ℝ) (p : Fin n → ℕ) :
    Submodule ℝ
      (Lp ℝ (2 : ℝ≥0∞) (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin n))))) :=
  LinearMap.range (coordPolyLpMap a b p)

/-- Explicit definition of `coordPolyLpSubmodule`. -/
theorem coordPolyLpSubmodule_def (a b : Fin n → ℝ) (p : Fin n → ℕ) :
    coordPolyLpSubmodule a b p = LinearMap.range (coordPolyLpMap a b p) := by
  rfl

/-- Finite-dimensionality of `coordPolyLpSubmodule a b p`. -/
instance instFiniteDimensionalCoordPolyLpSubmodule (a b : Fin n → ℝ) (p : Fin n → ℕ) :
    FiniteDimensional ℝ (coordPolyLpSubmodule a b p) := by
  rw [coordPolyLpSubmodule_def]
  exact LinearMap.finiteDimensional_range (coordPolyLpMap a b p)

@[simp, grind =]
theorem mem_coordPolyLpSubmodule_iff {a b : Fin n → ℝ} {p : Fin n → ℕ}
    {u : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin n))))} :
    u ∈ coordPolyLpSubmodule a b p ↔ ∃ q : coordPolySubmodule p, coordPolyLpMap a b p q = u := by
  rw [coordPolyLpSubmodule_def, LinearMap.mem_range]

/-- Canonical linear equivalence between `coordPolySubmodule p` and `coordPolyLpSubmodule a b p`
  when `a i < b i` for all `i`. -/
def coordPolyLpEquiv {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) (p : Fin n → ℕ) :
    coordPolySubmodule p ≃ₗ[ℝ] coordPolyLpSubmodule a b p :=
  (LinearEquiv.ofInjective (coordPolyLpMap a b p) (coordPolyLpMap_injective hab p)).trans
    (LinearEquiv.ofEq _ _ (coordPolyLpSubmodule_def a b p).symm)

@[simp, grind =]
theorem coordPolyLpEquiv_apply {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) (p : Fin n → ℕ)
    (q : coordPolySubmodule p) :
    ((coordPolyLpEquiv hab p q : coordPolyLpSubmodule a b p) :
      Lp ℝ (2 : ℝ≥0∞) (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin n))))) =
      coordPolyLpMap a b p q := by
  rfl

@[simp, grind =]
theorem coordPolyLpMap_coordPolyLpEquiv_symm {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    (p : Fin n → ℕ) (y : coordPolyLpSubmodule a b p) :
    coordPolyLpMap a b p ((coordPolyLpEquiv hab p).symm y) = y.1 := by
  have h := congrArg Subtype.val ((coordPolyLpEquiv hab p).apply_symm_apply y)
  simpa only [coordPolyLpEquiv_apply] using h

/-- `L^2(openBox a b)`-orthogonal projection onto `coordPolyLpSubmodule a b p`. -/
def coordPolyLpProj (a b : Fin n → ℝ) (p : Fin n → ℕ) :
    Lp ℝ (2 : ℝ≥0∞) (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp ℝ (2 : ℝ≥0∞) (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin n)))) :=
  (coordPolyLpSubmodule a b p).starProjection

/-- Explicit definition of `coordPolyLpProj`. -/
theorem coordPolyLpProj_def (a b : Fin n → ℝ) (p : Fin n → ℕ) :
    coordPolyLpProj a b p = (coordPolyLpSubmodule a b p).starProjection := by
  rfl

/-- Membership of `coordPolyLpProj a b p u` in `coordPolyLpSubmodule a b p`. -/
theorem coordPolyLpProj_mem (a b : Fin n → ℝ) (p : Fin n → ℕ)
    (u : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin n))))) :
    coordPolyLpProj a b p u ∈ coordPolyLpSubmodule a b p := by
  rw [coordPolyLpProj_def]
  exact (coordPolyLpSubmodule a b p).starProjection_apply_mem u

/-- `L^2(openBox a b)`-orthogonal projection returning a genuine coordinate polynomial in
  `coordPolySubmodule p`. -/
def coordPolyProj {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) (p : Fin n → ℕ) :
    Lp ℝ (2 : ℝ≥0∞) (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin n)))) →ₗ[ℝ]
      coordPolySubmodule p :=
  (coordPolyLpEquiv hab p).symm.toLinearMap.comp
    ((coordPolyLpProj a b p).toLinearMap.codRestrict (coordPolyLpSubmodule a b p)
      (coordPolyLpProj_mem a b p))

@[simp, grind =]
theorem coordPolyLpMap_coordPolyProj {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) (p : Fin n → ℕ)
    (u : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin n))))) :
    coordPolyLpMap a b p (coordPolyProj hab p u) = coordPolyLpProj a b p u := by
  rw [coordPolyProj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    coordPolyLpMap_coordPolyLpEquiv_symm, LinearMap.codRestrict_apply,
    ContinuousLinearMap.coe_coe]

/-- Almost-everywhere agreement of `coordPolyProj hab p u` with `coordPolyLpProj a b p u` on
  `openBox a b`. -/
theorem coordPolyProj_ae_eq {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) (p : Fin n → ℕ)
    (u : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin n))))) :
    ((coordPolyProj hab p u).1 : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin n)))]
      (coordPolyLpProj a b p u : EuclideanSpace ℝ (Fin n) → ℝ) := by
  rw [← coordPolyLpMap_coordPolyProj hab p u, coordPolyLpMap_apply]
  exact (value_polyToWkp_ae (openBox a b) (isBounded_openBox a b) 0
    (coordPolyProj hab p u)).symm

/-- `L^2(openBox a b)`-orthogonal projection embedded into `W^{m, 2}(openBox a b)`. -/
def coordPolyProjWkp {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) (p : Fin n → ℕ) (m : ℕ)
    (u : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin n))))) :
    TauCeti.Wkp volume (openBox a b) 2 m :=
  polyToWkp (openBox a b) (isBounded_openBox a b) m (coordPolyProj hab p u)

/-- Explicit definition of `coordPolyProjWkp`. -/
theorem coordPolyProjWkp_def {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) (p : Fin n → ℕ) (m : ℕ)
    (u : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin n))))) :
    coordPolyProjWkp hab p m u =
      polyToWkp (openBox a b) (isBounded_openBox a b) m (coordPolyProj hab p u) := by
  rfl

/-- Almost-everywhere value of `coordPolyProjWkp hab p m u` on `openBox a b`. -/
theorem value_coordPolyProjWkp_ae {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) (p : Fin n → ℕ)
    (m : ℕ)
    (u : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin n))))) :
    (TauCeti.Wkp.value m (coordPolyProjWkp hab p m u) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin n)))]
      (coordPolyProj hab p u).1 := by
  rw [coordPolyProjWkp_def]
  exact value_polyToWkp_ae (openBox a b) (isBounded_openBox a b) m (coordPolyProj hab p u)

/-- Integral formula for the `L^2(openBox a b)` inner product with `coordPolyLpMap a b p q`. -/
theorem inner_coordPolyLpMap_eq_setIntegral (a b : Fin n → ℝ) (p : Fin n → ℕ)
    (u : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin n)))))
    (q : coordPolySubmodule p) :
    ⟪u, coordPolyLpMap a b p q⟫_ℝ =
      ∫ x in openBox a b, u x * q.1 x := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [value_polyToWkp_ae (openBox a b) (isBounded_openBox a b) 0 q] with x hx
  rw [coordPolyLpMap_apply, hx, real_inner_comm]
  rfl

/-- Orthogonality characterization `∫_{openBox a b} (coordPolyProj u) * q = ∫_{openBox a b} u * q`
  for every `q ∈ coordPolySubmodule p`. -/
theorem integral_coordPolyProj_mul {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) (p : Fin n → ℕ)
    (u : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin n)))))
    {q : EuclideanSpace ℝ (Fin n) → ℝ} (hq : q ∈ coordPolySubmodule p) :
    ∫ x in openBox a b, (coordPolyProj hab p u).1 x * q x =
      ∫ x in openBox a b, u x * q x := by
  let qp : coordPolySubmodule p := ⟨q, hq⟩
  have horth : ⟪u - coordPolyLpProj a b p u, coordPolyLpMap a b p qp⟫_ℝ = 0 := by
    rw [coordPolyLpProj_def]
    exact (coordPolyLpSubmodule a b p).starProjection_inner_eq_zero u _
      (mem_coordPolyLpSubmodule_iff.mpr ⟨qp, rfl⟩)
  rw [inner_sub_left, sub_eq_zero] at horth
  have hL := inner_coordPolyLpMap_eq_setIntegral a b p (coordPolyLpProj a b p u) qp
  have hR := inner_coordPolyLpMap_eq_setIntegral a b p u qp
  have hsub : ∫ x in openBox a b, (coordPolyLpProj a b p u) x * q x =
      ∫ x in openBox a b, (coordPolyProj hab p u).1 x * q x := by
    refine integral_congr_ae ?_
    filter_upwards [coordPolyProj_ae_eq hab p u] with x hx
    rw [hx]
  linarith [hL, hR, hsub, horth]

/-- Uniqueness of the `L^2(openBox a b)`-orthogonal polynomial projection. -/
theorem eq_coordPolyProj_of_integral_eq {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) (p : Fin n → ℕ)
    (u : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin n)))))
    (r : coordPolySubmodule p)
    (hr : ∀ q ∈ coordPolySubmodule p,
      ∫ x in openBox a b, r.1 x * q x = ∫ x in openBox a b, u x * q x) :
    r = coordPolyProj hab p u := by
  have hdiff : coordPolyLpMap a b p r - coordPolyLpProj a b p u = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
    have hlhs : ⟪coordPolyLpMap a b p r - coordPolyLpProj a b p u,
        coordPolyLpMap a b p (r - coordPolyProj hab p u)⟫_ℝ = 0 := by
      have h1 := inner_coordPolyLpMap_eq_setIntegral a b p (coordPolyLpMap a b p r)
        (r - coordPolyProj hab p u)
      have h2 := inner_coordPolyLpMap_eq_setIntegral a b p (coordPolyLpProj a b p u)
        (r - coordPolyProj hab p u)
      have hr_ae := value_polyToWkp_ae (openBox a b) (isBounded_openBox a b) 0 r
      have hp_ae := coordPolyProj_ae_eq hab p u
      have hi1 : ∫ x in openBox a b, (coordPolyLpMap a b p r) x * (r - coordPolyProj hab p u).1 x =
          ∫ x in openBox a b, r.1 x * (r - coordPolyProj hab p u).1 x := by
        refine integral_congr_ae ?_
        filter_upwards [hr_ae] with x hx
        rw [coordPolyLpMap_apply, hx]
      have hi2 : ∫ x in openBox a b, (coordPolyLpProj a b p u) x * (r - coordPolyProj hab p u).1 x =
          ∫ x in openBox a b, (coordPolyProj hab p u).1 x * (r - coordPolyProj hab p u).1 x := by
        refine integral_congr_ae ?_
        filter_upwards [hp_ae] with x hx
        rw [hx]
      have hmem := (r - coordPolyProj hab p u).2
      have hi3 := integral_coordPolyProj_mul hab p u hmem
      have hi4 := hr (r - coordPolyProj hab p u).1 hmem
      rw [inner_sub_left]
      linarith
    simpa only [map_sub, coordPolyLpMap_coordPolyProj] using hlhs
  exact coordPolyLpMap_injective hab p
    ((sub_eq_zero.mp hdiff).trans (coordPolyLpMap_coordPolyProj hab p u).symm)

@[simp, grind =]
theorem coordPolyProj_self {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) (p : Fin n → ℕ)
    (q : coordPolySubmodule p) :
    coordPolyProj hab p (coordPolyLpMap a b p q) = q :=
  (eq_coordPolyProj_of_integral_eq hab p (coordPolyLpMap a b p q) q fun g _ ↦ by
    refine integral_congr_ae ?_
    filter_upwards [value_polyToWkp_ae (openBox a b) (isBounded_openBox a b) 0 q] with x hx
    rw [coordPolyLpMap_apply, hx]).symm

/-- Reproduction of lower-degree coordinate polynomials under `coordPolyProj`. -/
theorem coordPolyProj_of_le {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) {p₁ p₂ : Fin n → ℕ}
    (hp : ∀ i, p₁ i ≤ p₂ i) (q : coordPolySubmodule p₁) :
    (coordPolyProj hab p₂ (coordPolyLpMap a b p₁ q)).1 = q.1 := by
  have hmono : coordPolySubmodule p₁ ≤ coordPolySubmodule p₂ := by
    rw [coordPolySubmodule_def]
    refine Submodule.span_le.mpr fun _ hf ↦ ?_
    rcases hf with ⟨α, hα, rfl⟩
    exact monomialFun_mem_coordPolySubmodule fun i ↦ (hα i).trans (hp i)
  let q₂ : coordPolySubmodule p₂ := ⟨q.1, hmono q.2⟩
  have heq : coordPolyLpMap a b p₁ q = coordPolyLpMap a b p₂ q₂ := by
    apply Lp.ext
    rw [coordPolyLpMap_apply, coordPolyLpMap_apply]
    exact (value_polyToWkp_ae (openBox a b) (isBounded_openBox a b) 0 q).trans
      (value_polyToWkp_ae (openBox a b) (isBounded_openBox a b) 0 q₂).symm
  rw [heq, coordPolyProj_self]

/-- `L^2(openBox a b)` norm contractivity of `coordPolyProj`. -/
theorem norm_coordPolyProj_le {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) (p : Fin n → ℕ)
    (u : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin n))))) :
    ‖coordPolyLpMap a b p (coordPolyProj hab p u)‖ ≤ ‖u‖ := by
  rw [coordPolyLpMap_coordPolyProj, coordPolyLpProj_def]
  exact (ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_of_le_one_left (norm_nonneg u) (coordPolyLpSubmodule a b p).starProjection_norm_le)

/-- Best `L^2(openBox a b)`-approximation property of `coordPolyProj`. -/
theorem norm_sub_coordPolyProj_le {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) (p : Fin n → ℕ)
    (u : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin n)))))
    (q : coordPolySubmodule p) :
    ‖u - coordPolyLpMap a b p (coordPolyProj hab p u)‖ ≤ ‖u - coordPolyLpMap a b p q‖ := by
  rw [coordPolyLpMap_coordPolyProj]
  have hmem : coordPolyLpProj a b p u - coordPolyLpMap a b p q ∈ coordPolyLpSubmodule a b p :=
    Submodule.sub_mem _ (coordPolyLpProj_mem a b p u)
      (mem_coordPolyLpSubmodule_iff.mpr ⟨q, rfl⟩)
  have horth : ⟪u - coordPolyLpProj a b p u,
      coordPolyLpProj a b p u - coordPolyLpMap a b p q⟫_ℝ = 0 := by
    rw [coordPolyLpProj_def]
    exact (coordPolyLpSubmodule a b p).starProjection_inner_eq_zero u _ hmem
  have hsplit : u - coordPolyLpMap a b p q =
      (u - coordPolyLpProj a b p u) + (coordPolyLpProj a b p u - coordPolyLpMap a b p q) := by
    abel
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Affine change of variables from `openBox a b` onto `(0, 1)^n` under `boxAffineMap a b`. -/
theorem setIntegral_openBox_eq_mul_zero_one {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ y in openBox a b, g y =
      (∏ i : Fin n, (b i - a i)) *
        ∫ x in openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ), g (boxAffineMap a b x) := by
  let Q₀ := openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)
  let Q := openBox a b
  let e := boxLinearEquiv hab
  let eCLM : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := e.toContinuousLinearMap
  let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 a
  let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ e x + c
  have hT_eq : T = boxAffineMap a b :=
    funext fun x ↦ (boxAffineMap_eq_boxLinearEquiv_add hab x).symm
  have hJ_pos : 0 < ∏ i : Fin n, (b i - a i) := Finset.prod_pos fun i _ ↦ sub_pos.mpr (hab i)
  have hdet_val : LinearMap.det (eCLM : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)) = ∏ i : Fin n, (b i - a i) := det_boxLinearEquiv hab
  have hdet_ne : LinearMap.det (eCLM : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)) ≠ 0 := by rw [hdet_val]; exact hJ_pos.ne'
  have hemb : MeasurableEmbedding T :=
    (Homeomorph.addRight c).measurableEmbedding.comp e.toHomeomorph.measurableEmbedding
  have hmap : Measure.map T volume = ENNReal.ofReal (∏ i : Fin n, (b i - a i))⁻¹ • volume := by
    have hcomp : T = (fun y ↦ y + c) ∘ (eCLM : EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n)) := rfl
    have heCLM_map :
        Measure.map (eCLM : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) volume =
          ENNReal.ofReal |(LinearMap.det (eCLM : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin n)))⁻¹| • volume :=
      Measure.map_linearMap_addHaar_eq_smul_addHaar
        (f := (eCLM : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) volume hdet_ne
    rw [hcomp, ← Measure.map_map (measurable_add_const c) eCLM.continuous.measurable,
      heCLM_map, Measure.map_smul, (measurePreserving_add_right volume c).map_eq, hdet_val,
      abs_of_pos (inv_pos.mpr hJ_pos)]
    exact (measurable_add_const c).aemeasurable
  have hres1 : (Measure.map T volume).restrict (Q : Set _) =
      Measure.map T (volume.restrict (Q₀ : Set _)) := by
    rw [hemb.restrict_map, hT_eq, preimage_boxAffineMap_openBox hab]
  have hres2 : (Measure.map T volume).restrict (Q : Set _) =
      ENNReal.ofReal (∏ i : Fin n, (b i - a i))⁻¹ • volume.restrict (Q : Set _) := by
    rw [hmap, Measure.restrict_smul]
  have hint_eq : ∫ x in (Q₀ : Set _), g (boxAffineMap a b x) =
      (∏ i : Fin n, (b i - a i))⁻¹ * ∫ y in (Q : Set _), g y := by
    calc ∫ x in (Q₀ : Set _), g (boxAffineMap a b x)
        = ∫ x in (Q₀ : Set _), g (T x) := by simp_rw [hT_eq]
      _ = ∫ y, g y ∂(Measure.map T (volume.restrict (Q₀ : Set _))) :=
          (hemb.integral_map g).symm
      _ = ∫ y in (Q : Set _), g y ∂(Measure.map T volume) := by rw [← hres1]
      _ = (ENNReal.ofReal (∏ i : Fin n, (b i - a i))⁻¹).toReal * ∫ y in (Q : Set _), g y := by
          rw [hres2, integral_smul_measure, smul_eq_mul]
      _ = (∏ i : Fin n, (b i - a i))⁻¹ * ∫ y in (Q : Set _), g y := by
          rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hJ_pos.le)]
  rw [hint_eq, ← mul_assoc, mul_inv_cancel₀ hJ_pos.ne', one_mul]

/-- Invariance of `coordPolySubmodule p` under pullback along `boxAffineMapInv hab`. -/
theorem comp_boxAffineMapInv_mem_coordPolySubmodule {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    {p : Fin n → ℕ} {q : EuclideanSpace ℝ (Fin n) → ℝ} (hq : q ∈ coordPolySubmodule p) :
    (fun y ↦ q (boxAffineMapInv hab y)) ∈ coordPolySubmodule p := by
  have heq : (fun y ↦ q (boxAffineMapInv hab y)) =
      fun y ↦ q (WithLp.toLp 2 (fun i ↦ (-((b i - a i)⁻¹ * a i)) + (b i - a i)⁻¹ * y i)) := by
    ext y; congr 1; ext i; simp only [boxAffineMapInv_apply]; ring
  rw [heq]
  exact comp_axisAffine_mem_coordPolySubmodule (fun i ↦ -((b i - a i)⁻¹ * a i))
    (fun i ↦ (b i - a i)⁻¹) hq

/-- Affine equivariance of `coordPolyProj` between `openBox a b` and `(0, 1)^n`. -/
theorem coordPolyProj_comp_boxAffineMap {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    (p : Fin n → ℕ)
    (u : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin n)))))
    (uhat : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ) : Set _)))
    (huhat : (uhat : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ) : Set _)]
      fun x ↦ u (boxAffineMap a b x)) :
    ∀ x, (coordPolyProj hab p u).1 (boxAffineMap a b x) =
      (coordPolyProj (fun _ ↦ zero_lt_one) p uhat).1 x := by
  let r : coordPolySubmodule p :=
    ⟨fun x ↦ (coordPolyProj hab p u).1 (boxAffineMap a b x),
      comp_boxAffineMap_mem_coordPolySubmodule a b (coordPolyProj hab p u).2⟩
  have hJ_pos : 0 < ∏ i : Fin n, (b i - a i) := Finset.prod_pos fun i _ ↦ sub_pos.mpr (hab i)
  have hreq : r = coordPolyProj (fun _ ↦ zero_lt_one) p uhat := by
    refine eq_coordPolyProj_of_integral_eq (fun _ ↦ zero_lt_one) p uhat r fun qhat hqhat ↦ ?_
    let q : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ qhat (boxAffineMapInv hab y)
    have hq : q ∈ coordPolySubmodule p := comp_boxAffineMapInv_mem_coordPolySubmodule hab hqhat
    have h1 := setIntegral_openBox_eq_mul_zero_one hab fun y ↦ (coordPolyProj hab p u).1 y * q y
    have h2 := setIntegral_openBox_eq_mul_zero_one hab fun y ↦ (u : _ → ℝ) y * q y
    have hq_comp : ∀ x, q (boxAffineMap a b x) = qhat x := fun x ↦ by
      simp [q, boxAffineMapInv_comp_boxAffineMap]
    simp only [hq_comp] at h1 h2
    have h3 : ∫ x in openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ), (uhat : _ → ℝ) x * qhat x =
        ∫ x in openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ), (u : _ → ℝ) (boxAffineMap a b x) * qhat x :=
      integral_congr_ae (huhat.mono fun x hx ↦ by
        have hx' : (uhat : _ → ℝ) x = (u : _ → ℝ) (boxAffineMap a b x) := hx
        dsimp only
        rw [hx'])
    have horth := integral_coordPolyProj_mul hab p u hq
    rw [h1, h2] at horth
    have hmul : ∫ x in openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ), r.1 x * qhat x =
        ∫ x in openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ),
          (u : _ → ℝ) (boxAffineMap a b x) * qhat x :=
      mul_left_cancel₀ hJ_pos.ne' horth
    exact hmul.trans h3.symm
  intro x
  exact congrFun (congrArg Subtype.val hreq) x

end BoxPolyProjection

section IntervalPolyProjection

/-- Subspace `ℙ_k` of univariate real polynomials of degree at most `k` inside `ℝ → ℝ`. -/
def intervalPolySubmodule (k : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {f : ℝ → ℝ | ∃ j ≤ k, f = fun t ↦ t ^ j}

/-- Explicit definition of `intervalPolySubmodule`. -/
theorem intervalPolySubmodule_def (k : ℕ) :
    intervalPolySubmodule k = Submodule.span ℝ {f : ℝ → ℝ | ∃ j ≤ k, f = fun t ↦ t ^ j} := by
  rfl

/-- Membership of `t ↦ t ^ j` in `intervalPolySubmodule k` when `j ≤ k`. -/
theorem monomial_mem_intervalPolySubmodule {j k : ℕ} (hjk : j ≤ k) :
    (fun t : ℝ ↦ t ^ j) ∈ intervalPolySubmodule k :=
  Submodule.subset_span ⟨j, hjk, rfl⟩

/-- Monotonicity of `intervalPolySubmodule k` in the degree bound `k`. -/
theorem intervalPolySubmodule_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    intervalPolySubmodule k₁ ≤ intervalPolySubmodule k₂ := by
  rw [intervalPolySubmodule_def]
  refine Submodule.span_le.mpr fun _ hf ↦ ?_
  rcases hf with ⟨j, hj, rfl⟩
  exact monomial_mem_intervalPolySubmodule (hj.trans hk)

/-- Finite-dimensionality of `intervalPolySubmodule k`. -/
instance instFiniteDimensionalIntervalPolySubmodule (k : ℕ) :
    FiniteDimensional ℝ (intervalPolySubmodule k) := by
  have hgen : {f : ℝ → ℝ | ∃ j ≤ k, f = fun t ↦ t ^ j} =
      (fun (j : ℕ) (t : ℝ) ↦ t ^ j) '' Set.Iic k := by
    ext f; simp [eq_comm]
  rw [intervalPolySubmodule_def, hgen]
  exact FiniteDimensional.span_of_finite ℝ ((Set.finite_Iic k).image _)

/-- Equivalence between `f ∈ intervalPolySubmodule k` and representation by a univariate
  `Polynomial ℝ` of `natDegree ≤ k`. -/
theorem mem_intervalPolySubmodule_iff_exists_polynomial {k : ℕ} {f : ℝ → ℝ} :
    f ∈ intervalPolySubmodule k ↔ ∃ P : Polynomial ℝ, P.natDegree ≤ k ∧ f = fun t ↦ P.eval t := by
  constructor
  · intro hf
    rw [intervalPolySubmodule_def] at hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨j, hjk, rfl⟩
      exact ⟨Polynomial.X ^ j, (Polynomial.natDegree_X_pow_le j).trans hjk, by ext t; simp⟩
    · exact ⟨0, Nat.zero_le k, by ext t; simp⟩
    · rintro _ _ _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
      exact ⟨P + Q, (Polynomial.natDegree_add_le P Q).trans (max_le hP hQ), by ext t; simp⟩
    · rintro c _ _ ⟨P, hP, rfl⟩
      exact ⟨Polynomial.C c * P, (Polynomial.natDegree_C_mul_le c P).trans hP, by ext t; simp⟩
  · rintro ⟨P, hP, rfl⟩
    have hsum : (fun t : ℝ ↦ P.eval t) =
        ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i) • (fun t : ℝ ↦ t ^ i) := by
      ext t
      rw [Polynomial.eval_eq_sum_range, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [smul_eq_mul]
    rw [hsum]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
    exact monomial_mem_intervalPolySubmodule
      ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hP)

/-- Smoothness (`C^∞`) of every polynomial in `intervalPolySubmodule k`. -/
theorem contDiff_of_mem_intervalPolySubmodule {k : ℕ} {q : ℝ → ℝ}
    (hq : q ∈ intervalPolySubmodule k) : ContDiff ℝ (⊤ : ℕ∞) q := by
  rw [intervalPolySubmodule_def] at hq
  refine Submodule.span_induction ?_ contDiff_const (fun _ _ _ _ hf hg ↦ hf.add hg)
    (fun c _ _ hf ↦ hf.const_smul c) hq
  rintro _ ⟨j, _, rfl⟩
  exact contDiff_id.pow j

/-- Stability of `intervalPolySubmodule` under differentiation (`ℙ_k → ℙ_{k - 1}`). -/
theorem deriv_mem_intervalPolySubmodule {k : ℕ} {q : ℝ → ℝ} (hq : q ∈ intervalPolySubmodule k) :
    deriv q ∈ intervalPolySubmodule (k - 1) := by
  rw [intervalPolySubmodule_def] at hq
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨j, hj, rfl⟩
    cases j with
    | zero =>
      have h0 : deriv (fun t : ℝ ↦ t ^ 0) = 0 := by ext t; simp
      rw [h0]; exact (intervalPolySubmodule (k - 1)).zero_mem
    | succ j =>
      have hd : deriv (fun t : ℝ ↦ t ^ (j + 1)) = (j + 1 : ℝ) • (fun t : ℝ ↦ t ^ j) := by
        ext t
        rw [Pi.smul_apply, smul_eq_mul, (hasDerivAt_pow (j + 1) t).deriv]
        simp only [Nat.add_sub_cancel]; push_cast; ring
      rw [hd]
      exact Submodule.smul_mem _ _ (monomial_mem_intervalPolySubmodule (by omega))
  · have h0 : deriv (0 : ℝ → ℝ) = 0 := by ext t; simp
    rw [h0]; exact (intervalPolySubmodule (k - 1)).zero_mem
  · intro f g hf hg ihf ihg
    have hfc : Differentiable ℝ f :=
      (contDiff_of_mem_intervalPolySubmodule
        (intervalPolySubmodule_def k ▸ hf)).differentiable (by simp)
    have hgc : Differentiable ℝ g :=
      (contDiff_of_mem_intervalPolySubmodule
        (intervalPolySubmodule_def k ▸ hg)).differentiable (by simp)
    have hd : deriv (f + g) = deriv f + deriv g := by
      ext t; exact deriv_add hfc.differentiableAt hgc.differentiableAt
    rw [hd]; exact Submodule.add_mem _ ihf ihg
  · intro c f hf ihf
    have hfc : Differentiable ℝ f :=
      (contDiff_of_mem_intervalPolySubmodule
        (intervalPolySubmodule_def k ▸ hf)).differentiable (by simp)
    have hd : deriv (c • f) = c • deriv f := by
      ext t; exact deriv_const_smul c hfc.differentiableAt
    rw [hd]; exact Submodule.smul_mem _ _ ihf

/-- Stability of `intervalPolySubmodule k` under iterated differentiation of any order `r`. -/
theorem iteratedDeriv_mem_intervalPolySubmodule :
    ∀ (r : ℕ) {k : ℕ} {q : ℝ → ℝ}, q ∈ intervalPolySubmodule k →
      iteratedDeriv r q ∈ intervalPolySubmodule k
  | 0, _, _, hq => by simpa only [iteratedDeriv_zero] using hq
  | r + 1, k, q, hq => by
    rw [iteratedDeriv_succ']
    exact iteratedDeriv_mem_intervalPolySubmodule r
      (intervalPolySubmodule_mono (Nat.sub_le k 1) (deriv_mem_intervalPolySubmodule hq))

/-- Vanishing of the derivative of any degree-`0` polynomial in `intervalPolySubmodule 0`. -/
theorem deriv_eq_zero_of_mem_intervalPolySubmodule_zero {q : ℝ → ℝ}
    (hq : q ∈ intervalPolySubmodule 0) : deriv q = 0 := by
  rw [intervalPolySubmodule_def] at hq
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨j, hj, rfl⟩
    obtain rfl := Nat.le_zero.mp hj
    ext t; simp
  · ext t; simp
  · intro f g hf hg ihf ihg
    have hfc := (contDiff_of_mem_intervalPolySubmodule
      (intervalPolySubmodule_def 0 ▸ hf)).differentiable (by simp)
    have hgc := (contDiff_of_mem_intervalPolySubmodule
      (intervalPolySubmodule_def 0 ▸ hg)).differentiable (by simp)
    ext t; rw [deriv_add hfc.differentiableAt hgc.differentiableAt]; simp [ihf, ihg]
  · intro c f hf ihf
    have hfc := (contDiff_of_mem_intervalPolySubmodule
      (intervalPolySubmodule_def 0 ▸ hf)).differentiable (by simp)
    ext t; rw [deriv_const_smul c hfc.differentiableAt]; simp [ihf]

private theorem eq_zero_of_ae_zero_Ioo {a b : ℝ} (hab : a < b) {k : ℕ} {q : ℝ → ℝ}
    (hq : q ∈ intervalPolySubmodule k) (hae : q =ᵐ[volume.restrict (Ioo a b)] 0) : q = 0 := by
  have hcont := (contDiff_of_mem_intervalPolySubmodule hq).continuous
  have hzero : ∀ t ∈ Ioo a b, q t = 0 := by
    intro t ht
    by_contra hne
    have hopen : IsOpen (Ioo a b ∩ {s | q s ≠ 0}) := isOpen_Ioo.inter (isOpen_ne.preimage hcont)
    have hpos : 0 < volume (Ioo a b ∩ {s | q s ≠ 0}) := hopen.measure_pos volume ⟨t, ht, hne⟩
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hae
    have hnull : volume (Ioo a b ∩ {s | q s ≠ 0}) = 0 := by
      rw [ae_iff] at hae
      refine measure_mono_null (fun s hs ↦ ?_) hae
      simp only [mem_inter_iff, mem_ofPred_eq] at hs ⊢
      intro h0
      exact hs.2 (h0 hs.1)
    exact hpos.ne' hnull
  obtain ⟨P, _, rfl⟩ := mem_intervalPolySubmodule_iff_exists_polynomial.mp hq
  have hP : P = 0 := by
    by_contra hne
    have hsub : Ioo a b ⊆ (P.roots.toFinset : Set ℝ) := fun t ht ↦ by
      simp [Polynomial.mem_roots hne, hzero t ht]
    exact (Set.Ioo_infinite hab) ((P.roots.toFinset.finite_toSet).subset hsub)
  subst hP; ext t; simp

private theorem memLp_of_continuousOn_Icc (a b : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    MemLp f 2 (volume.restrict (Ioo a b)) :=
  hf.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

private theorem memLp_poly (a b : ℝ) {k : ℕ} (q : intervalPolySubmodule k) :
    MemLp q.1 2 (volume.restrict (Ioo a b)) :=
  memLp_of_continuousOn_Icc a b (contDiff_of_mem_intervalPolySubmodule q.2).continuous.continuousOn

/-- Canonical `L^2(a, b)` embedding of `intervalPolySubmodule k`. -/
def intervalPolyLpMap (a b : ℝ) (k : ℕ) :
    intervalPolySubmodule k →ₗ[ℝ] Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Ioo a b)) where
  toFun q := (memLp_poly a b q).toLp q.1
  map_add' q₁ q₂ := by
    apply Lp.ext
    filter_upwards [(memLp_poly a b (q₁ + q₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_poly a b q₁).toLp q₁.1) ((memLp_poly a b q₂).toLp q₂.1),
      (memLp_poly a b q₁).coeFn_toLp, (memLp_poly a b q₂).coeFn_toLp] with t ha hb hc hd
    rw [ha, hb, Pi.add_apply, hc, hd]; rfl
  map_smul' c q := by
    apply Lp.ext
    filter_upwards [(memLp_poly a b (c • q)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_poly a b q).toLp q.1),
      (memLp_poly a b q).coeFn_toLp] with t ha hb hc
    rw [ha, RingHom.id_apply, hb, Pi.smul_apply, smul_eq_mul, hc]; rfl

/-- Almost-everywhere agreement of `intervalPolyLpMap a b k q` with `q` on `Ioo a b`. -/
theorem intervalPolyLpMap_coeFn_ae (a b : ℝ) (k : ℕ) (q : intervalPolySubmodule k) :
    (intervalPolyLpMap a b k q : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] q.1 :=
  (memLp_poly a b q).coeFn_toLp

/-- Injectivity of `intervalPolyLpMap a b k` when `a < b`. -/
theorem intervalPolyLpMap_injective {a b : ℝ} (hab : a < b) (k : ℕ) :
    Function.Injective (intervalPolyLpMap a b k) := by
  intro q₁ q₂ h
  have hae : (q₁.1 - q₂.1) =ᵐ[volume.restrict (Ioo a b)] 0 := by
    filter_upwards [intervalPolyLpMap_coeFn_ae a b k q₁,
      intervalPolyLpMap_coeFn_ae a b k q₂] with t h1 h2
    change q₁.1 t - q₂.1 t = 0
    rw [← h1, ← h2, h, sub_self]
  exact Subtype.ext
    (sub_eq_zero.mp (eq_zero_of_ae_zero_Ioo hab (Submodule.sub_mem _ q₁.2 q₂.2) hae))

/-- Finite-dimensional univariate polynomial subspace inside `L^2(a, b)`. -/
def intervalPolyLpSubmodule (a b : ℝ) (k : ℕ) :
    Submodule ℝ (Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Ioo a b))) :=
  LinearMap.range (intervalPolyLpMap a b k)

/-- Explicit definition of `intervalPolyLpSubmodule`. -/
theorem intervalPolyLpSubmodule_def (a b : ℝ) (k : ℕ) :
    intervalPolyLpSubmodule a b k = LinearMap.range (intervalPolyLpMap a b k) := by
  rfl

/-- Finite-dimensionality of `intervalPolyLpSubmodule a b k`. -/
instance instFiniteDimensionalIntervalPolyLpSubmodule (a b : ℝ) (k : ℕ) :
    FiniteDimensional ℝ (intervalPolyLpSubmodule a b k) := by
  rw [intervalPolyLpSubmodule_def]
  exact LinearMap.finiteDimensional_range (intervalPolyLpMap a b k)

@[simp, grind =]
theorem mem_intervalPolyLpSubmodule_iff {a b : ℝ} {k : ℕ}
    {u : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Ioo a b))} :
    u ∈ intervalPolyLpSubmodule a b k ↔
      ∃ q : intervalPolySubmodule k, intervalPolyLpMap a b k q = u := by
  rw [intervalPolyLpSubmodule_def, LinearMap.mem_range]

/-- Canonical linear equivalence between `intervalPolySubmodule k` and
  `intervalPolyLpSubmodule a b k` when `a < b`. -/
def intervalPolyLpEquiv {a b : ℝ} (hab : a < b) (k : ℕ) :
    intervalPolySubmodule k ≃ₗ[ℝ] intervalPolyLpSubmodule a b k :=
  (LinearEquiv.ofInjective (intervalPolyLpMap a b k) (intervalPolyLpMap_injective hab k)).trans
    (LinearEquiv.ofEq _ _ (intervalPolyLpSubmodule_def a b k).symm)

@[simp, grind =]
theorem intervalPolyLpEquiv_apply {a b : ℝ} (hab : a < b) (k : ℕ) (q : intervalPolySubmodule k) :
    ((intervalPolyLpEquiv hab k q : intervalPolyLpSubmodule a b k) :
      Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Ioo a b))) = intervalPolyLpMap a b k q := by
  rfl

@[simp, grind =]
theorem intervalPolyLpMap_intervalPolyLpEquiv_symm {a b : ℝ} (hab : a < b) (k : ℕ)
    (y : intervalPolyLpSubmodule a b k) :
    intervalPolyLpMap a b k ((intervalPolyLpEquiv hab k).symm y) = y.1 := by
  have h := congrArg Subtype.val ((intervalPolyLpEquiv hab k).apply_symm_apply y)
  simpa only [intervalPolyLpEquiv_apply] using h

/-- `L^2(a, b)`-orthogonal projection onto `intervalPolyLpSubmodule a b k`. -/
def intervalPolyLpProj (a b : ℝ) (k : ℕ) :
    Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Ioo a b)) →L[ℝ]
      Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Ioo a b)) :=
  (intervalPolyLpSubmodule a b k).starProjection

/-- Explicit definition of `intervalPolyLpProj`. -/
theorem intervalPolyLpProj_def (a b : ℝ) (k : ℕ) :
    intervalPolyLpProj a b k = (intervalPolyLpSubmodule a b k).starProjection := by
  rfl

/-- Membership of `intervalPolyLpProj a b k u` in `intervalPolyLpSubmodule a b k`. -/
theorem intervalPolyLpProj_mem (a b : ℝ) (k : ℕ)
    (u : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Ioo a b))) :
    intervalPolyLpProj a b k u ∈ intervalPolyLpSubmodule a b k := by
  rw [intervalPolyLpProj_def]
  exact (intervalPolyLpSubmodule a b k).starProjection_apply_mem u

/-- `L^2(a, b)`-orthogonal projection returning a genuine polynomial in
  `intervalPolySubmodule k`. -/
def intervalPolyProj {a b : ℝ} (hab : a < b) (k : ℕ) :
    Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Ioo a b)) →ₗ[ℝ] intervalPolySubmodule k :=
  (intervalPolyLpEquiv hab k).symm.toLinearMap.comp
    ((intervalPolyLpProj a b k).toLinearMap.codRestrict (intervalPolyLpSubmodule a b k)
      (intervalPolyLpProj_mem a b k))

@[simp, grind =]
theorem intervalPolyLpMap_intervalPolyProj {a b : ℝ} (hab : a < b) (k : ℕ)
    (u : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Ioo a b))) :
    intervalPolyLpMap a b k (intervalPolyProj hab k u) = intervalPolyLpProj a b k u := by
  rw [intervalPolyProj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    intervalPolyLpMap_intervalPolyLpEquiv_symm, LinearMap.codRestrict_apply,
    ContinuousLinearMap.coe_coe]

/-- Almost-everywhere agreement of `intervalPolyProj hab k u` with `intervalPolyLpProj a b k u` on
  `Ioo a b`. -/
theorem intervalPolyProj_ae_eq {a b : ℝ} (hab : a < b) (k : ℕ)
    (u : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Ioo a b))) :
    (intervalPolyProj hab k u).1 =ᵐ[volume.restrict (Ioo a b)]
      (intervalPolyLpProj a b k u : ℝ → ℝ) := by
  rw [← intervalPolyLpMap_intervalPolyProj hab k u]
  exact (intervalPolyLpMap_coeFn_ae a b k (intervalPolyProj hab k u)).symm

/-- `L^2(a, b)`-orthogonal projection of a function continuous on `[a, b]` onto
  `intervalPolySubmodule k`. -/
def intervalPolyProjCont {a b : ℝ} (hab : a < b) (k : ℕ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) : intervalPolySubmodule k :=
  intervalPolyProj hab k ((memLp_of_continuousOn_Icc a b hf).toLp f)

/-- Integral formula for the `L^2(a, b)` inner product with `intervalPolyLpMap a b k q`. -/
theorem inner_intervalPolyLpMap_eq_setIntegral (a b : ℝ) (k : ℕ)
    (u : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Ioo a b))) (q : intervalPolySubmodule k) :
    ⟪u, intervalPolyLpMap a b k q⟫_ℝ = ∫ t in Ioo a b, u t * q.1 t := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [intervalPolyLpMap_coeFn_ae a b k q] with t ht
  rw [ht, real_inner_comm]
  rfl

/-- Squared `L^2` norm of `MemLp.toLp` expressed as a set integral. -/
theorem norm_sq_toLp_eq_setIntegral {s : Set ℝ} {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict s)) :
    ‖hg.toLp g‖ ^ 2 = ∫ t in s, (g t) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with t ht
  rw [ht, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- Galerkin orthogonality of `intervalPolyProj hab k u` against `intervalPolySubmodule k`. -/
theorem integral_intervalPolyProj_mul {a b : ℝ} (hab : a < b) (k : ℕ)
    (u : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Ioo a b))) {q : ℝ → ℝ}
    (hq : q ∈ intervalPolySubmodule k) :
    ∫ t in Ioo a b, (intervalPolyProj hab k u).1 t * q t =
      ∫ t in Ioo a b, u t * q t := by
  let qp : intervalPolySubmodule k := ⟨q, hq⟩
  have horth : ⟪u - intervalPolyLpProj a b k u, intervalPolyLpMap a b k qp⟫_ℝ = 0 := by
    rw [intervalPolyLpProj_def]
    exact (intervalPolyLpSubmodule a b k).starProjection_inner_eq_zero u _
      (mem_intervalPolyLpSubmodule_iff.mpr ⟨qp, rfl⟩)
  rw [inner_sub_left, sub_eq_zero] at horth
  have hL := inner_intervalPolyLpMap_eq_setIntegral a b k (intervalPolyLpProj a b k u) qp
  have hR := inner_intervalPolyLpMap_eq_setIntegral a b k u qp
  have hsub : ∫ t in Ioo a b, (intervalPolyLpProj a b k u) t * q t =
      ∫ t in Ioo a b, (intervalPolyProj hab k u).1 t * q t := by
    refine integral_congr_ae ?_
    filter_upwards [intervalPolyProj_ae_eq hab k u] with t ht
    rw [ht]
  linarith [hL, hR, hsub, horth]

/-- Variational uniqueness of `intervalPolyProj hab k u`. -/
theorem eq_intervalPolyProj_of_integral_eq {a b : ℝ} (hab : a < b) (k : ℕ)
    (u : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Ioo a b))) (r : intervalPolySubmodule k)
    (hr : ∀ q ∈ intervalPolySubmodule k,
      ∫ t in Ioo a b, r.1 t * q t = ∫ t in Ioo a b, u t * q t) :
    r = intervalPolyProj hab k u := by
  have hdiff : intervalPolyLpMap a b k r - intervalPolyLpProj a b k u = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
    have hlhs : ⟪intervalPolyLpMap a b k r - intervalPolyLpProj a b k u,
        intervalPolyLpMap a b k (r - intervalPolyProj hab k u)⟫_ℝ = 0 := by
      have h1 := inner_intervalPolyLpMap_eq_setIntegral a b k (intervalPolyLpMap a b k r)
        (r - intervalPolyProj hab k u)
      have h2 := inner_intervalPolyLpMap_eq_setIntegral a b k (intervalPolyLpProj a b k u)
        (r - intervalPolyProj hab k u)
      have hi1 : ∫ t in Ioo a b, (intervalPolyLpMap a b k r) t *
            (r - intervalPolyProj hab k u).1 t =
          ∫ t in Ioo a b, r.1 t * (r - intervalPolyProj hab k u).1 t := by
        refine integral_congr_ae ?_
        filter_upwards [intervalPolyLpMap_coeFn_ae a b k r] with t ht
        rw [ht]
      have hi2 : ∫ t in Ioo a b, (intervalPolyLpProj a b k u) t *
            (r - intervalPolyProj hab k u).1 t =
          ∫ t in Ioo a b, (intervalPolyProj hab k u).1 t * (r - intervalPolyProj hab k u).1 t := by
        refine integral_congr_ae ?_
        filter_upwards [intervalPolyProj_ae_eq hab k u] with t ht
        rw [ht]
      have hmem := (r - intervalPolyProj hab k u).2
      have hi3 := integral_intervalPolyProj_mul hab k u hmem
      have hi4 := hr (r - intervalPolyProj hab k u).1 hmem
      rw [inner_sub_left]
      linarith
    simpa only [map_sub, intervalPolyLpMap_intervalPolyProj] using hlhs
  exact intervalPolyLpMap_injective hab k
    ((sub_eq_zero.mp hdiff).trans (intervalPolyLpMap_intervalPolyProj hab k u).symm)

@[simp, grind =]
theorem intervalPolyProj_self {a b : ℝ} (hab : a < b) (k : ℕ) (q : intervalPolySubmodule k) :
    intervalPolyProj hab k (intervalPolyLpMap a b k q) = q :=
  (eq_intervalPolyProj_of_integral_eq hab k (intervalPolyLpMap a b k q) q fun g _ ↦ by
    refine integral_congr_ae ?_
    filter_upwards [intervalPolyLpMap_coeFn_ae a b k q] with t ht
    rw [ht]).symm

/-- `L^2(a, b)` norm contractivity of `intervalPolyProj`. -/
theorem norm_intervalPolyProj_le {a b : ℝ} (hab : a < b) (k : ℕ)
    (u : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Ioo a b))) :
    ‖intervalPolyLpMap a b k (intervalPolyProj hab k u)‖ ≤ ‖u‖ := by
  rw [intervalPolyLpMap_intervalPolyProj, intervalPolyLpProj_def]
  exact (ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_of_le_one_left (norm_nonneg u) (intervalPolyLpSubmodule a b k).starProjection_norm_le)

/-- Best `L^2(a, b)`-approximation property of `intervalPolyProj`. -/
theorem norm_sub_intervalPolyProj_le {a b : ℝ} (hab : a < b) (k : ℕ)
    (u : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Ioo a b))) (q : intervalPolySubmodule k) :
    ‖u - intervalPolyLpMap a b k (intervalPolyProj hab k u)‖ ≤
      ‖u - intervalPolyLpMap a b k q‖ := by
  rw [intervalPolyLpMap_intervalPolyProj]
  have hmem :
      intervalPolyLpProj a b k u - intervalPolyLpMap a b k q ∈ intervalPolyLpSubmodule a b k :=
    Submodule.sub_mem _ (intervalPolyLpProj_mem a b k u)
      (mem_intervalPolyLpSubmodule_iff.mpr ⟨q, rfl⟩)
  have horth : ⟪u - intervalPolyLpProj a b k u,
      intervalPolyLpProj a b k u - intervalPolyLpMap a b k q⟫_ℝ = 0 := by
    rw [intervalPolyLpProj_def]
    exact (intervalPolyLpSubmodule a b k).starProjection_inner_eq_zero u _ hmem
  have hsplit : u - intervalPolyLpMap a b k q =
      (u - intervalPolyLpProj a b k u) +
        (intervalPolyLpProj a b k u - intervalPolyLpMap a b k q) := by
    abel
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Galerkin orthogonality of `intervalPolyProjCont hab k f hf` against `intervalPolySubmodule k`.
-/
theorem integral_intervalPolyProjCont_mul {a b : ℝ} (hab : a < b) (k : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) {q : ℝ → ℝ} (hq : q ∈ intervalPolySubmodule k) :
    ∫ t in Ioo a b, (intervalPolyProjCont hab k f hf).1 t * q t =
      ∫ t in Ioo a b, f t * q t := by
  rw [intervalPolyProjCont, integral_intervalPolyProj_mul hab k _ hq]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_of_continuousOn_Icc a b hf).coeFn_toLp] with t ht
  rw [ht]

/-- Reproduction of polynomials in `intervalPolySubmodule m` (`m ≤ k`) under
  `intervalPolyProjCont`. -/
theorem intervalPolyProjCont_of_mem {a b : ℝ} (hab : a < b) {m k : ℕ} (hmk : m ≤ k)
    (q : intervalPolySubmodule m) :
    (intervalPolyProjCont hab k q.1
      (contDiff_of_mem_intervalPolySubmodule q.2).continuous.continuousOn).1 = q.1 := by
  let qk : intervalPolySubmodule k := ⟨q.1, intervalPolySubmodule_mono hmk q.2⟩
  have heq : (memLp_of_continuousOn_Icc a b
      (contDiff_of_mem_intervalPolySubmodule q.2).continuous.continuousOn).toLp q.1 =
      intervalPolyLpMap a b k qk := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_of_continuousOn_Icc a b
        (contDiff_of_mem_intervalPolySubmodule q.2).continuous.continuousOn),
      intervalPolyLpMap_coeFn_ae a b k qk] with t h1 h2
    rw [h1, h2]
  have hproj : intervalPolyProjCont hab k q.1
      (contDiff_of_mem_intervalPolySubmodule q.2).continuous.continuousOn = qk := by
    rw [intervalPolyProjCont, heq, intervalPolyProj_self]
  exact congrArg Subtype.val hproj

/-- Additivity of `intervalPolyProjCont`. -/
theorem intervalPolyProjCont_add {a b : ℝ} (hab : a < b) (k : ℕ) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    intervalPolyProjCont hab k (f + g) (hf.add hg) =
      intervalPolyProjCont hab k f hf + intervalPolyProjCont hab k g hg := by
  have heq : (memLp_of_continuousOn_Icc a b (hf.add hg)).toLp (f + g) =
      (memLp_of_continuousOn_Icc a b hf).toLp f + (memLp_of_continuousOn_Icc a b hg).toLp g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_of_continuousOn_Icc a b (hf.add hg)),
      Lp.coeFn_add ((memLp_of_continuousOn_Icc a b hf).toLp f)
        ((memLp_of_continuousOn_Icc a b hg).toLp g),
      MemLp.coeFn_toLp (memLp_of_continuousOn_Icc a b hf),
      MemLp.coeFn_toLp (memLp_of_continuousOn_Icc a b hg)] with t hfg hadd hf' hg'
    rw [hfg, hadd, Pi.add_apply, Pi.add_apply, hf', hg']
  rw [intervalPolyProjCont, heq, map_add]; rfl

/-- Scalar-multiplication linearity of `intervalPolyProjCont`. -/
theorem intervalPolyProjCont_smul {a b : ℝ} (hab : a < b) (k : ℕ) (c : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    intervalPolyProjCont hab k (fun t ↦ c * f t) (continuousOn_const.mul hf) =
      c • intervalPolyProjCont hab k f hf := by
  have heq : (memLp_of_continuousOn_Icc a b (continuousOn_const.mul hf)).toLp (fun t ↦ c * f t) =
      c • (memLp_of_continuousOn_Icc a b hf).toLp f := by
    apply Lp.ext
    have hcf0 : ((memLp_of_continuousOn_Icc a b (continuousOn_const.mul hf)).toLp
        (fun t ↦ c * f t) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun t ↦ c * f t :=
      MemLp.coeFn_toLp (memLp_of_continuousOn_Icc a b (continuousOn_const.mul hf))
    filter_upwards [hcf0, Lp.coeFn_smul c ((memLp_of_continuousOn_Icc a b hf).toLp f),
      MemLp.coeFn_toLp (memLp_of_continuousOn_Icc a b hf)] with t hcf hs hf'
    rw [hcf, hs, Pi.smul_apply, smul_eq_mul, hf']
  rw [intervalPolyProjCont, heq, map_smul]; rfl

/-- Subtraction linearity of `intervalPolyProjCont`. -/
theorem intervalPolyProjCont_sub {a b : ℝ} (hab : a < b) (k : ℕ) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    intervalPolyProjCont hab k (f - g) (hf.sub hg) =
      intervalPolyProjCont hab k f hf - intervalPolyProjCont hab k g hg := by
  have heq : (memLp_of_continuousOn_Icc a b (hf.sub hg)).toLp (f - g) =
      (memLp_of_continuousOn_Icc a b hf).toLp f - (memLp_of_continuousOn_Icc a b hg).toLp g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_of_continuousOn_Icc a b (hf.sub hg)),
      Lp.coeFn_sub ((memLp_of_continuousOn_Icc a b hf).toLp f)
        ((memLp_of_continuousOn_Icc a b hg).toLp g),
      MemLp.coeFn_toLp (memLp_of_continuousOn_Icc a b hf),
      MemLp.coeFn_toLp (memLp_of_continuousOn_Icc a b hg)] with t hfg hsub hf' hg'
    rw [hfg, hsub, Pi.sub_apply, Pi.sub_apply, hf', hg']
  rw [intervalPolyProjCont, heq, map_sub]; rfl

/-- `L^2(a, b)` energy bound for `intervalPolyProjCont`. -/
theorem setIntegral_sq_intervalPolyProjCont_le {a b : ℝ} (hab : a < b) (k : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    ∫ t in Ioo a b, ((intervalPolyProjCont hab k f hf).1 t) ^ 2 ≤
      ∫ t in Ioo a b, (f t) ^ 2 := by
  have hle := norm_intervalPolyProj_le hab k ((memLp_of_continuousOn_Icc a b hf).toLp f)
  have hsq : ‖intervalPolyLpMap a b k (intervalPolyProjCont hab k f hf)‖ ^ 2 ≤
      ‖(memLp_of_continuousOn_Icc a b hf).toLp f‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hL : ‖intervalPolyLpMap a b k (intervalPolyProjCont hab k f hf)‖ ^ 2 =
      ∫ t in Ioo a b, ((intervalPolyProjCont hab k f hf).1 t) ^ 2 :=
    norm_sq_toLp_eq_setIntegral (memLp_poly a b (intervalPolyProjCont hab k f hf))
  have hR : ‖(memLp_of_continuousOn_Icc a b hf).toLp f‖ ^ 2 = ∫ t in Ioo a b, (f t) ^ 2 :=
    norm_sq_toLp_eq_setIntegral (memLp_of_continuousOn_Icc a b hf)
  linarith

/-- Best `L^2(a, b)` polynomial approximation bound for `intervalPolyProjCont`. -/
theorem setIntegral_sub_intervalPolyProjCont_sq_le {a b : ℝ} (hab : a < b) (k : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (q : intervalPolySubmodule k) :
    ∫ t in Ioo a b, (f t - (intervalPolyProjCont hab k f hf).1 t) ^ 2 ≤
      ∫ t in Ioo a b, (f t - q.1 t) ^ 2 := by
  have hle := norm_sub_intervalPolyProj_le hab k ((memLp_of_continuousOn_Icc a b hf).toLp f) q
  have hsq : ‖(memLp_of_continuousOn_Icc a b hf).toLp f -
        intervalPolyLpMap a b k (intervalPolyProjCont hab k f hf)‖ ^ 2 ≤
      ‖(memLp_of_continuousOn_Icc a b hf).toLp f - intervalPolyLpMap a b k q‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hL_cont : ContinuousOn (fun t ↦ f t - (intervalPolyProjCont hab k f hf).1 t) (Icc a b) :=
    hf.sub (contDiff_of_mem_intervalPolySubmodule
      (intervalPolyProjCont hab k f hf).2).continuous.continuousOn
  have hR_cont : ContinuousOn (fun t ↦ f t - q.1 t) (Icc a b) :=
    hf.sub (contDiff_of_mem_intervalPolySubmodule q.2).continuous.continuousOn
  have hL_eq : (memLp_of_continuousOn_Icc a b hf).toLp f -
      intervalPolyLpMap a b k (intervalPolyProjCont hab k f hf) =
      (memLp_of_continuousOn_Icc a b hL_cont).toLp
        (fun t ↦ f t - (intervalPolyProjCont hab k f hf).1 t) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub ((memLp_of_continuousOn_Icc a b hf).toLp f)
        (intervalPolyLpMap a b k (intervalPolyProjCont hab k f hf)),
      MemLp.coeFn_toLp (memLp_of_continuousOn_Icc a b hf),
      intervalPolyLpMap_coeFn_ae a b k (intervalPolyProjCont hab k f hf),
      MemLp.coeFn_toLp (memLp_of_continuousOn_Icc a b hL_cont)] with t h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4]
  have hR_eq : (memLp_of_continuousOn_Icc a b hf).toLp f - intervalPolyLpMap a b k q =
      (memLp_of_continuousOn_Icc a b hR_cont).toLp (fun t ↦ f t - q.1 t) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub ((memLp_of_continuousOn_Icc a b hf).toLp f)
        (intervalPolyLpMap a b k q),
      MemLp.coeFn_toLp (memLp_of_continuousOn_Icc a b hf),
      intervalPolyLpMap_coeFn_ae a b k q,
      MemLp.coeFn_toLp (memLp_of_continuousOn_Icc a b hR_cont)] with t h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4]
  rw [hL_eq, hR_eq, norm_sq_toLp_eq_setIntegral, norm_sq_toLp_eq_setIntegral] at hsq
  exact hsq

/-- Orthonormal polynomial basis on `(a, b)` for `intervalPolySubmodule k`. -/
def intervalPolyBasis {a b : ℝ} (hab : a < b) (k : ℕ)
    (i : Fin (Module.finrank ℝ (intervalPolyLpSubmodule a b k))) : intervalPolySubmodule k :=
  (intervalPolyLpEquiv hab k).symm (stdOrthonormalBasis ℝ (intervalPolyLpSubmodule a b k) i)

/-- Expansion of `intervalPolyProj hab k u` in the orthonormal polynomial basis `intervalPolyBasis`.
-/
theorem intervalPolyProj_eq_sum_basis {a b : ℝ} (hab : a < b) (k : ℕ)
    (u : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Ioo a b))) :
    intervalPolyProj hab k u =
      ∑ i : Fin (Module.finrank ℝ (intervalPolyLpSubmodule a b k)),
        (∫ t in Ioo a b, (u : ℝ → ℝ) t * (intervalPolyBasis hab k i).1 t) •
          intervalPolyBasis hab k i := by
  let ob := stdOrthonormalBasis ℝ (intervalPolyLpSubmodule a b k)
  have hproj_eq : intervalPolyLpProj a b k u =
      ∑ i, ⟪((ob i : intervalPolyLpSubmodule a b k) : Lp ℝ 2 (volume.restrict (Ioo a b))), u⟫_ℝ •
        ((ob i : intervalPolyLpSubmodule a b k) : Lp ℝ 2 (volume.restrict (Ioo a b))) := by
    let p_sub : intervalPolyLpSubmodule a b k :=
      ⟨intervalPolyLpProj a b k u, intervalPolyLpProj_mem a b k u⟩
    have hsum := ob.sum_repr' p_sub
    have hcoe := congrArg Subtype.val hsum
    rw [Submodule.coe_sum] at hcoe
    change ∑ i, ⟪ob i, p_sub⟫_ℝ • (ob i : Lp ℝ 2 (volume.restrict (Ioo a b))) =
      intervalPolyLpProj a b k u at hcoe
    rw [← hcoe]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have horth : ⟪u - intervalPolyLpProj a b k u,
        (ob i : Lp ℝ 2 (volume.restrict (Ioo a b)))⟫_ℝ = 0 := by
      rw [intervalPolyLpProj_def]
      exact (intervalPolyLpSubmodule a b k).starProjection_inner_eq_zero u _ (ob i).2
    rw [inner_sub_left, sub_eq_zero] at horth
    change ⟪(ob i : Lp ℝ 2 (volume.restrict (Ioo a b))), intervalPolyLpProj a b k u⟫_ℝ =
      ⟪(ob i : Lp ℝ 2 (volume.restrict (Ioo a b))), u⟫_ℝ
    linarith [horth,
      real_inner_comm (ob i : Lp ℝ 2 (volume.restrict (Ioo a b))) (intervalPolyLpProj a b k u),
      real_inner_comm (ob i : Lp ℝ 2 (volume.restrict (Ioo a b))) u]
  have hmap : intervalPolyLpMap a b k
      (∑ i, (∫ t in Ioo a b, (u : ℝ → ℝ) t * (intervalPolyBasis hab k i).1 t) •
        intervalPolyBasis hab k i) = intervalPolyLpProj a b k u := by
    rw [hproj_eq, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    have hob_eq : (ob i : Lp ℝ 2 (volume.restrict (Ioo a b))) =
        intervalPolyLpMap a b k (intervalPolyBasis hab k i) := by
      rw [intervalPolyBasis, intervalPolyLpMap_intervalPolyLpEquiv_symm]
    rw [← hob_eq]
    congr 1
    rw [real_inner_comm, hob_eq, inner_intervalPolyLpMap_eq_setIntegral]
  exact intervalPolyLpMap_injective hab k
    ((intervalPolyLpMap_intervalPolyProj hab k u).trans hmap.symm)

/-- Pointwise orthonormal-basis expansion of `intervalPolyProjCont`. -/
theorem intervalPolyProjCont_eq_sum_basis {a b : ℝ} (hab : a < b) (k : ℕ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) (x : ℝ) :
    (intervalPolyProjCont hab k f hf).1 x =
      ∑ i : Fin (Module.finrank ℝ (intervalPolyLpSubmodule a b k)),
        (∫ t in Ioo a b, f t * (intervalPolyBasis hab k i).1 t) *
          (intervalPolyBasis hab k i).1 x := by
  have hsum := congrFun (congrArg Subtype.val
    (intervalPolyProj_eq_sum_basis hab k ((memLp_of_continuousOn_Icc a b hf).toLp f))) x
  rw [intervalPolyProjCont, hsum]
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(memLp_of_continuousOn_Icc a b hf).coeFn_toLp] with t ht
  rw [ht]

/-- Inverse inequality for the `r`-th derivative of a degree-`k` polynomial on `(0, 1)`. -/
theorem exists_iteratedDeriv_intervalPoly_unit_le (k r : ℕ) :
    ∃ C > 0, ∀ q : intervalPolySubmodule k,
      ∫ t in Ioo (0 : ℝ) 1, (iteratedDeriv r q.1 t) ^ 2 ≤
        C * ∫ t in Ioo (0 : ℝ) 1, (q.1 t) ^ 2 := by
  let Dderiv : intervalPolySubmodule k →ₗ[ℝ] intervalPolySubmodule k :=
    { toFun := fun q ↦ ⟨iteratedDeriv r q.1, iteratedDeriv_mem_intervalPolySubmodule r q.2⟩
      map_add' := fun q₁ q₂ ↦ Subtype.ext (by
        ext t
        exact iteratedDeriv_add
          ((contDiff_of_mem_intervalPolySubmodule q₁.2).of_le (by simp)).contDiffAt
          ((contDiff_of_mem_intervalPolySubmodule q₂.2).of_le (by simp)).contDiffAt)
      map_smul' := fun c q ↦ Subtype.ext (by
        ext t
        simpa only [Submodule.coe_smul_of_tower, RingHom.id_apply, Pi.smul_apply] using
          (iteratedDeriv_const_smul_field c q.1 :
            iteratedDeriv r (c • q.1) t = c • iteratedDeriv r q.1 t)) }
  let D : intervalPolySubmodule k →ₗ[ℝ] Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (intervalPolyLpMap 0 1 k).comp Dderiv
  let L :
      intervalPolyLpSubmodule 0 1 k →L[ℝ] Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (D.comp (intervalPolyLpEquiv zero_lt_one k).symm.toLinearMap).toContinuousLinearMap
  refine ⟨(‖L‖ + 1) ^ 2, by positivity, fun q ↦ ?_⟩
  let y : intervalPolyLpSubmodule 0 1 k := intervalPolyLpEquiv zero_lt_one k q
  have hLy : L y = intervalPolyLpMap 0 1 k
      ⟨iteratedDeriv r q.1, iteratedDeriv_mem_intervalPolySubmodule r q.2⟩ := by
    change D ((intervalPolyLpEquiv zero_lt_one k).symm (intervalPolyLpEquiv zero_lt_one k q)) = _
    rw [(intervalPolyLpEquiv zero_lt_one k).symm_apply_apply]
    rfl
  have hle : ‖L y‖ ≤ (‖L‖ + 1) * ‖y‖ :=
    (L.le_opNorm y).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y))
  have hsq : ‖L y‖ ^ 2 ≤ (‖L‖ + 1) ^ 2 * ‖y‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hL_int : ‖L y‖ ^ 2 = ∫ t in Ioo (0 : ℝ) 1, (iteratedDeriv r q.1 t) ^ 2 := by
    rw [hLy]
    exact norm_sq_toLp_eq_setIntegral (memLp_poly 0 1 _)
  have hy_int : ‖y‖ ^ 2 = ∫ t in Ioo (0 : ℝ) 1, (q.1 t) ^ 2 :=
    norm_sq_toLp_eq_setIntegral (memLp_poly 0 1 q)
  rw [← hL_int, ← hy_int]
  exact hsq

/-- Uniform `H^1((0, 1))`-stability of the 1D `L^2((0, 1))` polynomial projection `Π^k`. -/
theorem exists_deriv_intervalPolyProj_unit_le (k : ℕ) :
    ∃ C > 0, ∀ (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f),
      ∫ t in Ioo (0 : ℝ) 1,
          (deriv (intervalPolyProjCont zero_lt_one k f hf.continuous.continuousOn).1 t) ^ 2 ≤
        C * ∫ t in Ioo (0 : ℝ) 1, (deriv f t) ^ 2 := by
  obtain ⟨Cinv, hCinv, hinv⟩ := exists_iteratedDeriv_intervalPoly_unit_le k 1
  let Cpw : ℝ := (volume.real (Metric.ball (0 : ℝ) 1) *
      Metric.diam (Ioo (0 : ℝ) 1) ^ (Module.finrank ℝ ℝ + 1) / volume.real (Ioo (0 : ℝ) 1)) ^ 2
  have hCpw_nn : 0 ≤ Cpw := sq_nonneg _
  refine ⟨Cinv * (Cpw + 1), by positivity, fun f hf ↦ ?_⟩
  let c : ℝ := ⨍ t in Ioo (0 : ℝ) 1, f t
  let g : ℝ → ℝ := fun t ↦ f t - c
  have hg_cont : ContinuousOn g (Icc 0 1) := (hf.continuous.sub continuous_const).continuousOn
  have hc_mem : (fun _ : ℝ ↦ c) ∈ intervalPolySubmodule k := by
    have heq : (fun _ : ℝ ↦ c) = c • (fun t : ℝ ↦ t ^ 0) := by ext t; simp
    rw [heq]
    exact Submodule.smul_mem _ c (monomial_mem_intervalPolySubmodule (Nat.zero_le k))
  let qc : intervalPolySubmodule k := ⟨fun _ ↦ c, hc_mem⟩
  have hproj_sub : intervalPolyProjCont zero_lt_one k g hg_cont =
      intervalPolyProjCont zero_lt_one k f hf.continuous.continuousOn - qc := by
    have hq_cont : ContinuousOn qc.1 (Icc 0 1) :=
      (contDiff_of_mem_intervalPolySubmodule qc.2).continuous.continuousOn
    have h1 := intervalPolyProjCont_sub zero_lt_one k hf.continuous.continuousOn hq_cont
    have h2 : intervalPolyProjCont zero_lt_one k qc.1 hq_cont = qc := by
      ext t
      exact congrFun (intervalPolyProjCont_of_mem zero_lt_one le_rfl qc) t
    change intervalPolyProjCont zero_lt_one k (f - qc.1) _ = _
    rw [h1, h2]
  have hderiv_eq : ∀ t,
      deriv (intervalPolyProjCont zero_lt_one k f hf.continuous.continuousOn).1 t =
      deriv (intervalPolyProjCont zero_lt_one k g hg_cont).1 t := by
    intro t
    have h1 := contDiff_of_mem_intervalPolySubmodule
      (intervalPolyProjCont zero_lt_one k f hf.continuous.continuousOn).2
    have h2 := contDiff_of_mem_intervalPolySubmodule qc.2
    have hsub : (intervalPolyProjCont zero_lt_one k g hg_cont).1 =
        (intervalPolyProjCont zero_lt_one k f hf.continuous.continuousOn).1 - qc.1 := by
      rw [hproj_sub]; rfl
    rw [hsub, deriv_sub (h1.differentiable (by simp)).differentiableAt
      (h2.differentiable (by simp)).differentiableAt]
    simp [qc]
  have hinv_g := hinv (intervalPolyProjCont zero_lt_one k g hg_cont)
  simp_rw [iteratedDeriv_one] at hinv_g
  have hl2_g := setIntegral_sq_intervalPolyProjCont_le zero_lt_one k hg_cont
  have hvol_ne : volume (Ioo (0 : ℝ) 1) ≠ 0 := by simp [Real.volume_Ioo]
  have hpw := TauCeti.setIntegral_norm_sub_setAverage_sq_le_of_convex (μ := volume)
    (convex_Ioo 0 1) (Metric.isBounded_Ioo 0 1) hf subset_rfl hvol_ne
  have hpw_eq : ∫ t in Ioo (0 : ℝ) 1, (g t) ^ 2 ≤ Cpw * ∫ t in Ioo (0 : ℝ) 1, (deriv f t) ^ 2 := by
    refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)))
      (hpw.trans (le_of_eq (congrArg (Cpw * ·)
        (integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)))))
    · simp only [Real.norm_eq_abs, sq_abs]; rfl
    · dsimp only
      have hfd : ‖fderiv ℝ f t‖ = |deriv f t| := by
        rw [← toSpanSingleton_deriv, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]
      rw [hfd, sq_abs]
  have hint_nn : 0 ≤ ∫ t in Ioo (0 : ℝ) 1, (deriv f t) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  calc ∫ t in Ioo (0 : ℝ) 1,
        (deriv (intervalPolyProjCont zero_lt_one k f hf.continuous.continuousOn).1 t) ^ 2
      = ∫ t in Ioo (0 : ℝ) 1, (deriv (intervalPolyProjCont zero_lt_one k g hg_cont).1 t) ^ 2 := by
          simp_rw [hderiv_eq]
    _ ≤ Cinv * ∫ t in Ioo (0 : ℝ) 1, ((intervalPolyProjCont zero_lt_one k g hg_cont).1 t) ^ 2 :=
        hinv_g
    _ ≤ Cinv * ∫ t in Ioo (0 : ℝ) 1, (g t) ^ 2 :=
        mul_le_mul_of_nonneg_left hl2_g hCinv.le
    _ ≤ Cinv * (Cpw * ∫ t in Ioo (0 : ℝ) 1, (deriv f t) ^ 2) :=
        mul_le_mul_of_nonneg_left hpw_eq hCinv.le
    _ ≤ Cinv * (Cpw + 1) * ∫ t in Ioo (0 : ℝ) 1, (deriv f t) ^ 2 := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by linarith) hint_nn) hCinv.le

end IntervalPolyProjection

end FiniteElement

end
