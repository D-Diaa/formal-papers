module

public import PaperLib.Geometry.HamiltonianCircle.CartanAlgebra
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity

import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# Fixed-Point Restriction, Equivariant Pullback, and Oriented Fiber Integration

Develops fixed-point `ℝ[X]`-algebra evaluation $r_p : H^{\mathrm{even}}_{S^1,\mathrm{dR}}(M) \to
\mathbb{R}[X]$ at $p \in M^{S^1}$, contravariant `ℝ[X]`-algebra functoriality along smooth
`Circle`-equivariant maps, oriented `ℝ[X]`-linear fiber integration
$\pi_* : H^{\mathrm{even}}_{S^1,\mathrm{dR}}(M) \to \mathbb{R}[X]$ on compact Hausdorff
boundaryless $2n$-manifolds, and its localized `RatFunc ℝ`-linear base-change extension.

## Main declarations

- `PaperLib.Geometry.Symplectic.HamiltonianCircle.cartanFixedPtEval`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.cartanFixedPtRestrict`: fixed-point evaluation
  and `ℝ[X]`-algebra fixed-point restriction.
- `PaperLib.Geometry.Symplectic.HamiltonianCircle.cartanEvenMap`: contravariant `ℝ[X]`-algebra
  pullback along smooth `Circle`-equivariant maps.
- `PaperLib.Geometry.Symplectic.HamiltonianCircle.cartanFiberIntegralGen`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.cartanFiberIntegral`: scalar top-component
  equivariant integrals on compact oriented boundaryless manifolds.
- `PaperLib.Geometry.Symplectic.HamiltonianCircle.cartanFiberIntegralAlg`: oriented
  `ℝ[X]`-linear fiber integration on compact boundaryless $2n$-manifolds.
- `PaperLib.Geometry.Symplectic.HamiltonianCircle.cartanLocalizedFiberIntegral`: `RatFunc ℝ`-linear
  localized fiber integration on `RatFunc ℝ ⊗[ℝ[X]] CartanEvenEquivAlgebra I M`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Polynomial Set TauCeti
open scoped ContDiff DirectSum Manifold Topology TensorProduct

namespace PaperLib.Geometry.Symplectic.HamiltonianCircle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Fixed-Point Evaluation and `ℝ[X]`-Algebra Restriction -/

section FixedPointRestriction

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MulAction Circle M] [ContMDiffSMul (𝓡 1) I ∞ Circle M]

/-- Fixed-point evaluation $\mathrm{ev}_{p,k} : H^k_{S^1,\mathrm{dR}}(M) \to \mathbb{R}$ sending
$[\eta]$ to $\eta_0(p)$ at $p \in M^{S^1}$ (for arbitrary degree $k \in \mathbb{N}$). -/
def cartanFixedPtEvalGen (p : MulAction.fixedPoints Circle M) (k : ℕ) :
    cartanEquivCohomology I M k →ₗ[ℝ] ℝ :=
  Submodule.liftQ (cartanCoboundaries I M k)
    { toFun := fun η ↦ (η.1.1 0).1 p.1 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    fun η hη ↦ by
      simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk]
      rw [mem_cartanCoboundaries_iff] at hη
      cases k with
      | zero =>
        simp only [cartanCoboundariesData_zero, Submodule.mem_bot] at hη; rw [hη]; rfl
      | succ k' =>
        obtain ⟨τ, hτ⟩ := hη
        have h0 : (cartanDiff I M k' τ).1 0 = η.1.1 0 := congrArg (fun x ↦ x.1 0) hτ
        have hp0 : circleIntegralVectorField I M p.1 = 0 :=
          circleIntegralVectorField_eq_zero_of_mem_fixedPoints I p.2
        rw [← h0, coe_cartanDiff, cartanDiffRaw_zero]
        simp only [SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
          SmoothForm.interior_apply, neg_eq_zero]
        exact ((τ.1 1).1 p.1).map_coord_zero (0 : Fin 1) (by simpa using hp0)

/-- Degree-$2m$ fixed-point evaluation $\mathrm{ev}_{p,m} : H^{2m}_{S^1,\mathrm{dR}}(M) \to
\mathbb{R}$ sending $[\eta]$ to $\eta_0(p)$ at $p \in M^{S^1}$. -/
abbrev cartanFixedPtEval (p : MulAction.fixedPoints Circle M) (m : ℕ) :
    cartanEquivCohomology I M (2 * m) →ₗ[ℝ] ℝ :=
  cartanFixedPtEvalGen I M p (2 * m)

@[simp]
theorem cartanFixedPtEvalGen_mk (p : MulAction.fixedPoints Circle M) (k : ℕ)
    (η : cartanCocycles I M k) :
    cartanFixedPtEvalGen I M p k (cartanEquivCohomology.mk I M k η) = (η.1.1 0).1 p.1 0 := rfl

@[simp]
theorem cartanFixedPtEval_mk (p : MulAction.fixedPoints Circle M) (m : ℕ)
    (η : cartanCocycles I M (2 * m)) :
    cartanFixedPtEval I M p m (cartanEquivCohomology.mk I M (2 * m) η) = (η.1.1 0).1 p.1 0 := rfl

@[simp]
theorem cartanFixedPtEvalGen_cartanConst (p : MulAction.fixedPoints Circle M) (r : ℝ) :
    cartanFixedPtEvalGen I M p 0 (cartanConst I M r) = r := by
  rw [cartanConst_def, cartanFixedPtEvalGen_mk]
  change (r • cartanOneForm0 I M).1 p.1 0 = r
  simp

@[simp]
theorem cartanFixedPtEvalGen_cartanMulU (p : MulAction.fixedPoints Circle M) (k : ℕ)
    (α : cartanEquivCohomology I M k) :
    cartanFixedPtEvalGen I M p (k + 2) (cartanMulU I M k α) =
      cartanFixedPtEvalGen I M p k α := by
  obtain ⟨η, rfl⟩ := cartanEquivCohomology.mk_surjective I M k α; rfl

/-- Fixed-point degree-zero evaluation is multiplicative with respect to `cartanWedge`. -/
theorem cartanFixedPtEvalGen_cartanWedge (p : MulAction.fixedPoints Circle M) (k l : ℕ)
    (α : cartanEquivCohomology I M k) (β : cartanEquivCohomology I M l) :
    cartanFixedPtEvalGen I M p (k + l) (cartanWedge I M k l α β) =
      cartanFixedPtEvalGen I M p k α * cartanFixedPtEvalGen I M p l β := by
  obtain ⟨η, rfl⟩ := cartanEquivCohomology.mk_surjective I M k α
  obtain ⟨τ, rfl⟩ := cartanEquivCohomology.mk_surjective I M l β
  rw [cartanWedge_mk, cartanFixedPtEvalGen_mk, cartanFixedPtEvalGen_mk, cartanFixedPtEvalGen_mk]
  exact cartanRawWedge_zero_eval I M η.1.1 τ.1.1 p.1

/-- Underlying `ℝ`-linear map of `cartanFixedPtRestrict`. -/
def cartanFixedPtRestrictLinear (p : MulAction.fixedPoints Circle M) :
    CartanEvenEquivAlgebra I M →ₗ[ℝ] ℝ[X] :=
  DirectSum.toModule ℝ ℕ ℝ[X] fun k ↦
    (Polynomial.monomial (k / 2)).comp
      ((cartanFixedPtEvalGen I M p k).comp (cartanEvenSubmodule I M k).subtype)

@[simp]
theorem cartanFixedPtRestrictLinear_of (p : MulAction.fixedPoints Circle M) (k : ℕ)
    (a : CartanEvenPiece I M k) :
    cartanFixedPtRestrictLinear I M p (DirectSum.of (CartanEvenPiece I M) k a) =
      Polynomial.monomial (k / 2) (cartanFixedPtEvalGen I M p k a.1) := by
  rw [cartanFixedPtRestrictLinear, ← DirectSum.lof_eq_of ℝ, DirectSum.toModule_lof]; rfl

theorem cartanFixedPtRestrictLinear_one (p : MulAction.fixedPoints Circle M) :
    cartanFixedPtRestrictLinear I M p 1 = 1 := by
  rw [DirectSum.one_def, cartanFixedPtRestrictLinear_of, CartanEvenEquivAlgebra.gOne_coe,
    cartanFixedPtEvalGen_cartanConst]
  exact Polynomial.monomial_zero_one

theorem cartanFixedPtRestrictLinear_mul (p : MulAction.fixedPoints Circle M)
    (x y : CartanEvenEquivAlgebra I M) :
    cartanFixedPtRestrictLinear I M p (x * y) =
      cartanFixedPtRestrictLinear I M p x * cartanFixedPtRestrictLinear I M p y := by
  refine DirectSum.induction_on x (by simp) (fun k a ↦ ?_)
    (fun x₁ x₂ hx₁ hx₂ ↦ by rw [add_mul, map_add, map_add, hx₁, hx₂, add_mul])
  refine DirectSum.induction_on y (by simp) (fun l b ↦ ?_)
    (fun y₁ y₂ hy₁ hy₂ ↦ by rw [mul_add, map_add, map_add, hy₁, hy₂, mul_add])
  rw [DirectSum.of_mul_of, cartanFixedPtRestrictLinear_of, cartanFixedPtRestrictLinear_of,
    cartanFixedPtRestrictLinear_of, CartanEvenEquivAlgebra.gMul_coe]
  by_cases hk : Even k
  · by_cases hl : Even l
    · have hdiv : (k + l) / 2 = k / 2 + l / 2 := by
        rcases hk with ⟨m₁, rfl⟩; rcases hl with ⟨m₂, rfl⟩; omega
      rw [hdiv, cartanFixedPtEvalGen_cartanWedge, Polynomial.monomial_mul_monomial]
    · have hb0 : b.1 = 0 := by simpa [cartanEvenSubmodule_of_not_even I M hl] using b.2
      simp [hb0]
  · have ha0 : a.1 = 0 := by simpa [cartanEvenSubmodule_of_not_even I M hk] using a.2
    simp [ha0]

/-- Underlying `ℝ`-algebra homomorphism of `cartanFixedPtRestrict`. -/
def cartanFixedPtRestrictAlgHomℝ (p : MulAction.fixedPoints Circle M) :
    CartanEvenEquivAlgebra I M →ₐ[ℝ] ℝ[X] :=
  AlgHom.ofLinearMap (cartanFixedPtRestrictLinear I M p)
    (cartanFixedPtRestrictLinear_one I M p) (cartanFixedPtRestrictLinear_mul I M p)

/-- Fixed-point restriction `ℝ[X]`-algebra homomorphism
$r_p : H^{\mathrm{even}}_{S^1,\mathrm{dR}}(M) \to \mathbb{R}[X]$ sending
$[\eta] \in \mathcal{A}_{2m}(M)$ to $\eta_0(p)\, X^m$. -/
def cartanFixedPtRestrict (p : MulAction.fixedPoints Circle M) :
    CartanEvenEquivAlgebra I M →ₐ[ℝ[X]] ℝ[X] :=
  { cartanFixedPtRestrictAlgHomℝ I M p with
    commutes' := fun P ↦ by
      have hfU : cartanFixedPtRestrictAlgHomℝ I M p (cartanAlgebraU I M) = Polynomial.X := by
        change cartanFixedPtRestrictLinear I M p (cartanAlgebraU I M) = Polynomial.X
        rw [cartanAlgebraU_def, cartanFixedPtRestrictLinear_of]; simp [Polynomial.X]
      change cartanFixedPtRestrictAlgHomℝ I M p
        (algebraMap ℝ[X] (CartanEvenEquivAlgebra I M) P) = algebraMap ℝ[X] ℝ[X] P
      rw [algebraMap_polynomial_eq_aeval, ← Polynomial.aeval_algHom_apply, hfU,
        Polynomial.aeval_X_left_apply, Algebra.algebraMap_self_apply] }

@[simp]
theorem cartanFixedPtRestrict_of_even (p : MulAction.fixedPoints Circle M) (m : ℕ)
    (a : CartanEvenPiece I M (2 * m)) :
    cartanFixedPtRestrict I M p (DirectSum.of (CartanEvenPiece I M) (2 * m) a) =
      Polynomial.monomial m (cartanFixedPtEval I M p m a.1) := by
  change cartanFixedPtRestrictLinear I M p (DirectSum.of (CartanEvenPiece I M) (2 * m) a) = _
  rw [cartanFixedPtRestrictLinear_of]
  have hdiv : 2 * m / 2 = m := by omega
  rw [hdiv]

@[simp]
theorem cartanFixedPtRestrict_cartanEvenOf (p : MulAction.fixedPoints Circle M) (m : ℕ)
    (α : cartanEquivCohomology I M (2 * m)) :
    cartanFixedPtRestrict I M p (cartanEvenOf I M m α) =
      Polynomial.monomial m (cartanFixedPtEval I M p m α) := by
  rw [cartanEvenOf_apply, cartanFixedPtRestrict_of_even, cartanEvenPieceEquiv_symm_coe]

@[simp]
theorem cartanFixedPtRestrict_cartanAlgebraU (p : MulAction.fixedPoints Circle M) :
    cartanFixedPtRestrict I M p (cartanAlgebraU I M) = Polynomial.X := by
  simpa using (cartanFixedPtRestrict I M p).commutes Polynomial.X

end FixedPointRestriction

/-! ### 2. Smooth Pullback Compatibility and Contravariant `ℝ[X]`-Algebra Pullback -/

section SmoothPullbackHelpers

variable {E H E' H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- Smooth differential-form pullback commutes with `SmoothForm.castDegree`. -/
theorem SmoothForm.mpullback_castDegree {f : N → M} (hf : ContMDiff I' I ∞ f)
    {a b : ℕ} (h : a = b) (φ : SmoothForm I M ℝ a) :
    SmoothForm.mpullback f hf (SmoothForm.castDegree h φ) =
      SmoothForm.castDegree h (SmoothForm.mpullback f hf φ) := by
  subst h; rfl

end SmoothPullbackHelpers

section EquivariantAlgebraPullback

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  {M N : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [MulAction Circle M] [ContMDiffSMul (𝓡 1) I ∞ Circle M]
  [MulAction Circle N] [ContMDiffSMul (𝓡 1) I' ∞ Circle N]

/-- Equivariant pullback preserves degree-zero constant classes. -/
theorem cartanMap_cartanConst (f : N → M) (hf : ContMDiff I' I ∞ f)
    (heq : ∀ (g : Circle) (x : N), f (g • x) = g • f x) (r : ℝ) :
    cartanMapCartanCohomology f hf heq 0 (cartanConst I M r) = cartanConst I' N r := by
  rw [cartanConst_def, cartanConst_def, cartanMap_mk]
  congr 1; apply Subtype.ext; apply Subtype.ext; funext q
  simp only [coe_cartanCochainMap_apply, coe_cartanConstCocycle_apply]
  cases q with
  | zero =>
    apply Subtype.val_injective; funext x; ext v
    simp [cartanConstRaw_zero, SmoothForm.coe_mpullback]
  | succ _ => exact map_zero _

/-- Equivariant pullback commutes with `cartanWedge`. -/
theorem cartanMap_cartanWedge (f : N → M) (hf : ContMDiff I' I ∞ f)
    (heq : ∀ (g : Circle) (x : N), f (g • x) = g • f x) (k l : ℕ)
    (α : cartanEquivCohomology I M k) (β : cartanEquivCohomology I M l) :
    cartanMapCartanCohomology f hf heq (k + l) (cartanWedge I M k l α β) =
      cartanWedge I' N k l (cartanMapCartanCohomology f hf heq k α)
        (cartanMapCartanCohomology f hf heq l β) := by
  obtain ⟨η, rfl⟩ := cartanEquivCohomology.mk_surjective I M k α
  obtain ⟨τ, rfl⟩ := cartanEquivCohomology.mk_surjective I M l β
  rw [cartanWedge_mk, cartanMap_mk, cartanMap_mk, cartanMap_mk, cartanWedge_mk]
  congr 1; apply Subtype.ext; apply Subtype.ext; funext q
  simp only [coe_cartanCochainMap_apply, coe_cartanCocycleWedge_apply, cartanRawWedge_apply,
    map_sum, SmoothForm.mpullback_castDegree, SmoothForm.mpullback_wedge]

/-- Equivariant pullback maps `CartanEvenPiece` into `cartanEvenSubmodule`. -/
theorem cartanMap_mem_even (f : N → M) (hf : ContMDiff I' I ∞ f)
    (heq : ∀ (g : Circle) (x : N), f (g • x) = g • f x) {k : ℕ} (a : CartanEvenPiece I M k) :
    cartanMapCartanCohomology f hf heq k a.1 ∈ cartanEvenSubmodule I' N k := by
  by_cases hk : Even k
  · simp [cartanEvenSubmodule_of_even I' N hk]
  · have ha0 : a.1 = 0 := by simpa [cartanEvenSubmodule_of_not_even I M hk] using a.2
    rw [ha0, map_zero]; exact zero_mem _

/-- Underlying `ℝ`-linear map of `cartanEvenMap`. -/
def cartanEvenMapLinear (f : N → M) (hf : ContMDiff I' I ∞ f)
    (heq : ∀ (g : Circle) (x : N), f (g • x) = g • f x) :
    CartanEvenEquivAlgebra I M →ₗ[ℝ] CartanEvenEquivAlgebra I' N :=
  DirectSum.toModule ℝ ℕ (CartanEvenEquivAlgebra I' N) fun k ↦
    (DirectSum.lof ℝ ℕ (CartanEvenPiece I' N) k).comp
      ({ toFun := fun a ↦ ⟨cartanMapCartanCohomology f hf heq k a.1, cartanMap_mem_even f hf heq a⟩
         map_add' := fun a b ↦ Subtype.ext ((cartanMapCartanCohomology f hf heq k).map_add a.1 b.1)
         map_smul' := fun c a ↦
           Subtype.ext ((cartanMapCartanCohomology f hf heq k).map_smul c a.1) } :
        CartanEvenPiece I M k →ₗ[ℝ] CartanEvenPiece I' N k)

@[simp]
theorem cartanEvenMapLinear_of (f : N → M) (hf : ContMDiff I' I ∞ f)
    (heq : ∀ (g : Circle) (x : N), f (g • x) = g • f x) (k : ℕ) (a : CartanEvenPiece I M k) :
    cartanEvenMapLinear f hf heq (DirectSum.of (CartanEvenPiece I M) k a) =
      DirectSum.of (CartanEvenPiece I' N) k
        ⟨cartanMapCartanCohomology f hf heq k a.1, cartanMap_mem_even f hf heq a⟩ := by
  rw [cartanEvenMapLinear, ← DirectSum.lof_eq_of ℝ, DirectSum.toModule_lof]
  rfl

theorem cartanEvenMapLinear_one (f : N → M) (hf : ContMDiff I' I ∞ f)
    (heq : ∀ (g : Circle) (x : N), f (g • x) = g • f x) :
    cartanEvenMapLinear f hf heq 1 = 1 := by
  rw [DirectSum.one_def, DirectSum.one_def, cartanEvenMapLinear_of]
  congr 1; apply Subtype.ext
  exact cartanMap_cartanConst f hf heq 1

theorem cartanEvenMapLinear_mul (f : N → M) (hf : ContMDiff I' I ∞ f)
    (heq : ∀ (g : Circle) (x : N), f (g • x) = g • f x)
    (x y : CartanEvenEquivAlgebra I M) :
    cartanEvenMapLinear f hf heq (x * y) =
      cartanEvenMapLinear f hf heq x * cartanEvenMapLinear f hf heq y := by
  refine DirectSum.induction_on x (by simp) (fun k a ↦ ?_)
    (fun x₁ x₂ hx₁ hx₂ ↦ by rw [add_mul, map_add, map_add, hx₁, hx₂, add_mul])
  refine DirectSum.induction_on y (by simp) (fun l b ↦ ?_)
    (fun y₁ y₂ hy₁ hy₂ ↦ by rw [mul_add, map_add, map_add, hy₁, hy₂, mul_add])
  rw [DirectSum.of_mul_of, cartanEvenMapLinear_of, cartanEvenMapLinear_of, cartanEvenMapLinear_of,
    DirectSum.of_mul_of]
  congr 1; apply Subtype.ext
  exact cartanMap_cartanWedge f hf heq k l a.1 b.1

/-- Underlying `ℝ`-algebra homomorphism of `cartanEvenMap`. -/
def cartanEvenMapAlgHomℝ (f : N → M) (hf : ContMDiff I' I ∞ f)
    (heq : ∀ (g : Circle) (x : N), f (g • x) = g • f x) :
    CartanEvenEquivAlgebra I M →ₐ[ℝ] CartanEvenEquivAlgebra I' N :=
  AlgHom.ofLinearMap (cartanEvenMapLinear f hf heq)
    (cartanEvenMapLinear_one f hf heq) (cartanEvenMapLinear_mul f hf heq)

/-- Contravariant `ℝ[X]`-algebra pullback
$f^* : H^{\mathrm{even}}_{S^1,\mathrm{dR}}(M) \to H^{\mathrm{even}}_{S^1,\mathrm{dR}}(N)$ along a
smooth `Circle`-equivariant map $f : N \to M$. -/
def cartanEvenMap (f : N → M) (hf : ContMDiff I' I ∞ f)
    (heq : ∀ (g : Circle) (x : N), f (g • x) = g • f x) :
    CartanEvenEquivAlgebra I M →ₐ[ℝ[X]] CartanEvenEquivAlgebra I' N :=
  { cartanEvenMapAlgHomℝ f hf heq with
    commutes' := fun P ↦ by
      have hFU : cartanEvenMapAlgHomℝ f hf heq (cartanAlgebraU I M) = cartanAlgebraU I' N := by
        change cartanEvenMapLinear f hf heq (cartanAlgebraU I M) = cartanAlgebraU I' N
        rw [cartanAlgebraU_def, cartanEvenMapLinear_of, cartanAlgebraU_def]
        congr 1; apply Subtype.ext
        rw [cartanMap_cartanMulU, cartanMap_cartanConst]
      change cartanEvenMapAlgHomℝ f hf heq
        (algebraMap ℝ[X] (CartanEvenEquivAlgebra I M) P) =
        algebraMap ℝ[X] (CartanEvenEquivAlgebra I' N) P
      rw [algebraMap_polynomial_eq_aeval, algebraMap_polynomial_eq_aeval,
        ← Polynomial.aeval_algHom_apply, hFU] }

@[simp]
theorem cartanEvenMap_of (f : N → M) (hf : ContMDiff I' I ∞ f)
    (heq : ∀ (g : Circle) (x : N), f (g • x) = g • f x) (k : ℕ) (a : CartanEvenPiece I M k) :
    cartanEvenMap f hf heq (DirectSum.of (CartanEvenPiece I M) k a) =
      DirectSum.of (CartanEvenPiece I' N) k
        ⟨cartanMapCartanCohomology f hf heq k a.1, cartanMap_mem_even f hf heq a⟩ :=
  cartanEvenMapLinear_of f hf heq k a

@[simp]
theorem cartanEvenMap_id :
    cartanEvenMap (I := I) (I' := I) (M := M) (N := M) id contMDiff_id (fun _ _ ↦ rfl) =
      AlgHom.id ℝ[X] (CartanEvenEquivAlgebra I M) := by
  refine AlgHom.ext fun x ↦ DirectSum.induction_on x (by simp) (fun k a ↦ ?_)
    (fun x₁ x₂ hx₁ hx₂ ↦ by rw [map_add, map_add, hx₁, hx₂])
  rw [cartanEvenMap_of, AlgHom.id_apply]
  congr 1; apply Subtype.ext; simp

@[simp]
theorem cartanFixedPtRestrict_cartanEvenMap (f : N → M) (hf : ContMDiff I' I ∞ f)
    (heq : ∀ (g : Circle) (x : N), f (g • x) = g • f x)
    (q : MulAction.fixedPoints Circle N) (x : CartanEvenEquivAlgebra I M) :
    cartanFixedPtRestrict I' N q (cartanEvenMap f hf heq x) =
      cartanFixedPtRestrict I M ⟨f q.1, fun g ↦ (heq g q.1).symm.trans (congrArg f (q.2 g))⟩ x := by
  refine DirectSum.induction_on x (by simp) (fun k a ↦ ?_)
    (fun x₁ x₂ hx₁ hx₂ ↦ by rw [map_add, map_add, map_add, hx₁, hx₂])
  rw [cartanEvenMap_of]
  change cartanFixedPtRestrictLinear I' N q
      (DirectSum.of (CartanEvenPiece I' N) k ⟨cartanMapCartanCohomology f hf heq k a.1, _⟩) =
    cartanFixedPtRestrictLinear I M _ (DirectSum.of (CartanEvenPiece I M) k a)
  rw [cartanFixedPtRestrictLinear_of, cartanFixedPtRestrictLinear_of]
  congr 1; dsimp only
  obtain ⟨η, hη⟩ := cartanEquivCohomology.mk_surjective I M k a.1
  rw [← hη, cartanMap_mk, cartanFixedPtEvalGen_mk, cartanFixedPtEvalGen_mk,
    coe_cartanCochainMap_apply, SmoothForm.coe_mpullback, TauCeti.mpullback_apply]
  congr 1; funext i; exact Fin.elim0 i

end EquivariantAlgebraPullback

/-! ### 3. Oriented Fiber Integration on Compact Boundaryless Manifolds -/

section FiberIntegration

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [MulAction Circle M] [ContMDiffSMul (𝓡 1) I ∞ Circle M]

omit [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [MulAction Circle M]
  [ContMDiffSMul (𝓡 1) I ∞ Circle M] in
/-- Every smooth differential form of degree strictly exceeding the dimension of an oriented
manifold vanishes identically. -/
theorem smoothForm_eq_zero_of_orientation {d r : ℕ}
    (o : Manifold.Orientation I M (Fin d)) (hgt : d < r) (φ : SmoothForm I M ℝ r) :
    φ = 0 := by
  have hfin : Module.finrank ℝ E = d := by simpa using o.card_eq.symm
  apply Subtype.ext; funext x
  exact ContinuousAlternatingMap.eq_zero_of_finrank_lt (φ.1 x) (by simpa [hfin] using hgt)

/-- Scalar top-component equivariant integral $\int_M : H^k_{S^1,\mathrm{dR}}(M) \to \mathbb{R}$
sending $[\eta]$ to $\int_{(M, o)} \eta_d$ on an oriented compact boundaryless $d$-manifold. -/
def cartanFiberIntegralGen {d : ℕ} (o : Manifold.Orientation I M (Fin d)) (k : ℕ) :
    cartanEquivCohomology I M k →ₗ[ℝ] ℝ :=
  Submodule.liftQ (cartanCoboundaries I M k)
    { toFun := fun η ↦ integralTopForm o (η.1.1 d).1
      map_add' := fun η₁ η₂ ↦ integralTopForm_add_of_compactSpace o
        ((η₁.1.1 d).isSmoothForm.of_le (by simp)) ((η₂.1.1 d).isSmoothForm.of_le (by simp))
      map_smul' := fun c η ↦ integralTopForm_smul o c (η.1.1 d).1 }
    fun η hη ↦ by
      simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk]
      rw [mem_cartanCoboundaries_iff] at hη
      cases k with
      | zero =>
        simp only [cartanCoboundariesData_zero, Submodule.mem_bot] at hη
        rw [hη]; exact integralTopForm_zero o
      | succ k' =>
        obtain ⟨τ, hτ⟩ := hη
        have hd : (cartanDiff I M k' τ).1 d = η.1.1 d := congrArg (fun x ↦ x.1 d) hτ
        rw [← hd, coe_cartanDiff]
        cases d with
        | zero =>
          rw [cartanDiffRaw_zero]
          have hz : τ.1 1 = 0 := smoothForm_eq_zero_of_orientation I M o (by omega) (τ.1 1)
          rw [hz, SmoothForm.interior_zero, neg_zero]
          exact integralTopForm_zero o
        | succ d' =>
          rw [cartanDiffRaw_succ]
          have hz : τ.1 (d' + 2) = 0 :=
            smoothForm_eq_zero_of_orientation I M o (by omega) (τ.1 (d' + 2))
          rw [hz, SmoothForm.interior_zero, sub_zero, mextDerivₗ_apply]
          exact integralTopForm_mextDeriv_eq_zero o
            ((τ.1 d').isSmoothForm.of_le (by simp)) (isClosed_tsupport _).isCompact

/-- Scalar fiber integral $\int_M : H^{2m}_{S^1,\mathrm{dR}}(M) \to \mathbb{R}$ sending $[\eta]$ to
$\int_{(M, o)} \eta_{2n}$ on an oriented compact boundaryless $2n$-manifold. -/
abbrev cartanFiberIntegral {n : ℕ} (o : Manifold.Orientation I M (Fin (2 * n))) (m : ℕ) :
    cartanEquivCohomology I M (2 * m) →ₗ[ℝ] ℝ :=
  cartanFiberIntegralGen I M o (2 * m)

@[simp]
theorem cartanFiberIntegralGen_mk {d : ℕ} (o : Manifold.Orientation I M (Fin d)) (k : ℕ)
    (η : cartanCocycles I M k) :
    cartanFiberIntegralGen I M o k (cartanEquivCohomology.mk I M k η) =
      integralTopForm o (η.1.1 d).1 := rfl

@[simp]
theorem cartanFiberIntegral_mk {n : ℕ} (o : Manifold.Orientation I M (Fin (2 * n))) (m : ℕ)
    (η : cartanCocycles I M (2 * m)) :
    cartanFiberIntegral I M o m (cartanEquivCohomology.mk I M (2 * m) η) =
      integralTopForm o (η.1.1 (2 * n)).1 := rfl

/-- In total cohomological degrees $k < d$, `cartanFiberIntegralGen` vanishes identically. -/
theorem cartanFiberIntegralGen_eq_zero_of_lt {d : ℕ} (o : Manifold.Orientation I M (Fin d))
    {k : ℕ} (hk : k < d) (α : cartanEquivCohomology I M k) :
    cartanFiberIntegralGen I M o k α = 0 := by
  obtain ⟨η, rfl⟩ := cartanEquivCohomology.mk_surjective I M k α
  rw [cartanFiberIntegralGen_mk, η.1.2.1 d (by omega)]
  exact integralTopForm_zero o

/-- In even degrees $2m < 2n$, `cartanFiberIntegral` vanishes identically. -/
theorem cartanFiberIntegral_eq_zero_of_lt {n : ℕ} (o : Manifold.Orientation I M (Fin (2 * n)))
    {m : ℕ} (hm : m < n) (α : cartanEquivCohomology I M (2 * m)) :
    cartanFiberIntegral I M o m α = 0 :=
  cartanFiberIntegralGen_eq_zero_of_lt I M o (by omega) α

@[simp]
theorem cartanFiberIntegralGen_cartanMulU {d : ℕ} (o : Manifold.Orientation I M (Fin d))
    (k : ℕ) (α : cartanEquivCohomology I M k) :
    cartanFiberIntegralGen I M o (k + 2) (cartanMulU I M k α) =
      cartanFiberIntegralGen I M o k α := by
  obtain ⟨η, rfl⟩ := cartanEquivCohomology.mk_surjective I M k α
  rfl

/-- Underlying `ℝ`-linear map of `cartanFiberIntegralAlg`. -/
def cartanFiberIntegralLinear {n : ℕ} (o : Manifold.Orientation I M (Fin (2 * n))) :
    CartanEvenEquivAlgebra I M →ₗ[ℝ] ℝ[X] :=
  DirectSum.toModule ℝ ℕ ℝ[X] fun k ↦
    (Polynomial.monomial ((k - 2 * n) / 2)).comp
      ((cartanFiberIntegralGen I M o k).comp (cartanEvenSubmodule I M k).subtype)

@[simp]
theorem cartanFiberIntegralLinear_of {n : ℕ} (o : Manifold.Orientation I M (Fin (2 * n))) (k : ℕ)
    (a : CartanEvenPiece I M k) :
    cartanFiberIntegralLinear I M o (DirectSum.of (CartanEvenPiece I M) k a) =
      Polynomial.monomial ((k - 2 * n) / 2) (cartanFiberIntegralGen I M o k a.1) := by
  rw [cartanFiberIntegralLinear, ← DirectSum.lof_eq_of ℝ, DirectSum.toModule_lof]
  rfl

theorem cartanFiberIntegralLinear_mul_cartanAlgebraU {n : ℕ}
    (o : Manifold.Orientation I M (Fin (2 * n))) (x : CartanEvenEquivAlgebra I M) :
    cartanFiberIntegralLinear I M o (cartanAlgebraU I M * x) =
      Polynomial.X * cartanFiberIntegralLinear I M o x := by
  refine DirectSum.induction_on x (by simp) (fun k a ↦ ?_)
    (fun x₁ x₂ hx₁ hx₂ ↦ by rw [mul_add, map_add, map_add, hx₁, hx₂, mul_add])
  rw [cartanAlgebraU_mul_of, cartanFiberIntegralLinear_of, cartanFiberIntegralLinear_of,
    cartanFiberIntegralGen_cartanMulU]
  by_cases hk : Even k
  · by_cases hle : 2 * n ≤ k
    · have hdiv : (k + 2 - 2 * n) / 2 = (k - 2 * n) / 2 + 1 := by
        rcases hk with ⟨m, rfl⟩; omega
      rw [hdiv, Polynomial.X, Polynomial.monomial_mul_monomial, one_mul, add_comm 1]
    · rw [cartanFiberIntegralGen_eq_zero_of_lt I M o (by omega) a.1]
      simp
  · have ha0 : a.1 = 0 := by simpa [cartanEvenSubmodule_of_not_even I M hk] using a.2
    rw [ha0, map_zero, map_zero, map_zero, mul_zero]

/-- Oriented `ℝ[X]`-linear fiber integration
$\pi_* : H^{\mathrm{even}}_{S^1,\mathrm{dR}}(M) \to \mathbb{R}[X]$ on an oriented compact
boundaryless $2n$-manifold, sending $[\eta] \in \mathcal{A}_{2m}(M)$ to
$(\int_{(M, o)} \eta_{2n})\, X^{m-n}$ for $m \ge n$ and $0$ for $m < n$. -/
def cartanFiberIntegralAlg {n : ℕ} (o : Manifold.Orientation I M (Fin (2 * n))) :
    CartanEvenEquivAlgebra I M →ₗ[ℝ[X]] ℝ[X] :=
  { cartanFiberIntegralLinear I M o with
    map_smul' := fun P x ↦ by
      change cartanFiberIntegralLinear I M o
          (Polynomial.aeval (cartanAlgebraU I M) P * x) =
        P * cartanFiberIntegralLinear I M o x
      refine Polynomial.induction_on' P
        (fun P₁ P₂ h₁ h₂ ↦ by rw [map_add, add_mul, map_add, h₁, h₂, add_mul])
        fun d r ↦ ?_
      induction d with
      | zero =>
        rw [Polynomial.monomial_zero_left, Polynomial.aeval_C, Polynomial.C_mul',
          ← Algebra.smul_def, map_smul]
      | succ d' ih =>
        have hmon : Polynomial.monomial (d' + 1) r =
            Polynomial.X * Polynomial.monomial d' r := by
          rw [Polynomial.X, Polynomial.monomial_mul_monomial, one_mul, add_comm 1]
        rw [hmon, Polynomial.aeval_mul, Polynomial.aeval_X, mul_assoc,
          cartanFiberIntegralLinear_mul_cartanAlgebraU, ih, mul_assoc] }

@[simp]
theorem cartanFiberIntegralAlg_of_ge {n m : ℕ} (o : Manifold.Orientation I M (Fin (2 * n)))
    (hm : n ≤ m) (a : CartanEvenPiece I M (2 * m)) :
    cartanFiberIntegralAlg I M o (DirectSum.of (CartanEvenPiece I M) (2 * m) a) =
      Polynomial.monomial (m - n) (cartanFiberIntegral I M o m a.1) := by
  change cartanFiberIntegralLinear I M o (DirectSum.of (CartanEvenPiece I M) (2 * m) a) = _
  rw [cartanFiberIntegralLinear_of]
  have hdiv : (2 * m - 2 * n) / 2 = m - n := by omega
  rw [hdiv]

@[simp]
theorem cartanFiberIntegralAlg_of_lt {n m : ℕ} (o : Manifold.Orientation I M (Fin (2 * n)))
    (hm : m < n) (a : CartanEvenPiece I M (2 * m)) :
    cartanFiberIntegralAlg I M o (DirectSum.of (CartanEvenPiece I M) (2 * m) a) = 0 := by
  change cartanFiberIntegralLinear I M o (DirectSum.of (CartanEvenPiece I M) (2 * m) a) = 0
  rw [cartanFiberIntegralLinear_of,
    cartanFiberIntegralGen_eq_zero_of_lt I M o (by omega) a.1, map_zero]

/-- Localized `RatFunc ℝ`-linear fiber integration
$\pi_*^{\mathrm{loc}} : \mathrm{RatFunc}(\mathbb{R}) \otimes_{\mathbb{R}[X]}
H^{\mathrm{even}}_{S^1,\mathrm{dR}}(M) \to \mathrm{RatFunc}(\mathbb{R})$. -/
def cartanLocalizedFiberIntegral {n : ℕ} (o : Manifold.Orientation I M (Fin (2 * n))) :
    (RatFunc ℝ ⊗[ℝ[X]] CartanEvenEquivAlgebra I M) →ₗ[RatFunc ℝ] RatFunc ℝ :=
  ((Algebra.linearMap ℝ[X] (RatFunc ℝ)).comp (cartanFiberIntegralAlg I M o)).liftBaseChange
    (RatFunc ℝ)

@[simp]
theorem cartanLocalizedFiberIntegral_tmul {n : ℕ} (o : Manifold.Orientation I M (Fin (2 * n)))
    (q : RatFunc ℝ) (x : CartanEvenEquivAlgebra I M) :
    cartanLocalizedFiberIntegral I M o (q ⊗ₜ[ℝ[X]] x) =
      q * algebraMap ℝ[X] (RatFunc ℝ) (cartanFiberIntegralAlg I M o x) := rfl

end FiberIntegration

end PaperLib.Geometry.Symplectic.HamiltonianCircle

end
