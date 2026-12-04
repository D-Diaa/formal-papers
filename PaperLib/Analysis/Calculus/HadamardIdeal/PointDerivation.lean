module

public import PaperLib.Analysis.Calculus.HadamardIdeal.Factorization

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Point Derivations, Algebraic Cotangent Isomorphism, and Strict Filtration Witnesses

Building on the smooth scalar subalgebra, jet-vanishing ideals, and coordinate Hadamard
factorization in `PaperLib.Analysis.Calculus.HadamardIdeal.Factorization`, this module develops
the vector space `ContDiff.PointDerivationAt E a` of point derivations on
`ContDiff.smoothSubalgebra E`, establishes the canonical finite-dimensional linear equivalences
`E ≃ₗ[ℝ] PointDerivationAt E a` and `(vanishingIdeal a).Cotangent ≃ₗ[ℝ] StrongDual ℝ E`, proves
Hahn–Banach strict descending filtration witnesses at every order on any `[Nontrivial E]`, and
constructs explicit planar cotangent and Morse–Hadamard witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `ContDiff.IsPointDerivationAt`, `ContDiff.pointDerivationSubmodule`,
  `ContDiff.PointDerivationAt`, `ContDiff.tangentToPointDerivationAt`,
  `ContDiff.tangentEquivPointDerivationAt`,
  `ContDiff.tangentEquivPointDerivationAt_symm_eq_sum_basis`: point derivations and canonical
  tangent–point-derivation linear equivalence.
* `ContDiff.dualVanishingSmooth`, `ContDiff.fderivVanishingIdealLinearMap`,
  `ContDiff.strongDualToCotangentLinearMap`, `ContDiff.cotangentEquivStrongDual`: canonical
  algebraic cotangent isomorphism `(vanishingIdeal a).Cotangent ≃ₗ[ℝ] StrongDual ℝ E`.
* `ContDiff.dualPowSmooth`, `ContDiff.iteratedFDeriv_dualPowSmooth_self`,
  `ContDiff.exists_mem_vanishingIdeal_pow_notMem_jetVanishingIdeal_succ`,
  `ContDiff.jetVanishingIdeal_succ_ssubset`, `ContDiff.vanishingIdeal_pow_succ_ssubset`:
  Hahn–Banach strict filtration witnesses at every order on `[Nontrivial E]`.
* `ContDiff.planarStdBasis`, `ContDiff.planarCoord0`, `ContDiff.planarCoord1`,
  `ContDiff.planarPointDerivBasis`, `ContDiff.planarMixedQuad`,
  `ContDiff.morseHadamardBilin_planarMixedQuad_zero`: explicit planar Euclidean witnesses on
  `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

open scoped ContDiff

namespace ContDiff

/-! ### 1. Point derivations and algebraic cotangent isomorphism -/

section PointDerivations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Predicate that `δ : smoothSubalgebra E →ₗ[ℝ] ℝ` satisfies the point Leibniz rule at `a : E`. -/
def IsPointDerivationAt (a : E) (δ : smoothSubalgebra E →ₗ[ℝ] ℝ) : Prop :=
  ∀ f g : smoothSubalgebra E, δ (f * g) = (f : E → ℝ) a * δ g + δ f * (g : E → ℝ) a

/-- Definitional characterization of `ContDiff.IsPointDerivationAt`. -/
@[simp, grind =] theorem isPointDerivationAt_iff (a : E) (δ : smoothSubalgebra E →ₗ[ℝ] ℝ) :
    IsPointDerivationAt a δ ↔
      ∀ f g : smoothSubalgebra E, δ (f * g) = (f : E → ℝ) a * δ g + δ f * (g : E → ℝ) a :=
  Iff.rfl

/-- Submodule of `smoothSubalgebra E →ₗ[ℝ] ℝ` consisting of point derivations at `a : E`. -/
def pointDerivationSubmodule (a : E) : Submodule ℝ (smoothSubalgebra E →ₗ[ℝ] ℝ) where
  carrier := {δ | IsPointDerivationAt a δ}
  zero_mem' _ _ := by simp
  add_mem' {δ₁ δ₂} h₁ h₂ f g := by simp only [LinearMap.add_apply, h₁ f g, h₂ f g]; ring
  smul_mem' c {δ} h f g := by simp only [LinearMap.smul_apply, smul_eq_mul, h f g]; ring

/-- Carrier set characterization of `ContDiff.pointDerivationSubmodule`. -/
theorem pointDerivationSubmodule_def (a : E) :
    (pointDerivationSubmodule a : Set (smoothSubalgebra E →ₗ[ℝ] ℝ)) =
      {δ | IsPointDerivationAt a δ} := rfl

/-- Membership in `ContDiff.pointDerivationSubmodule a` holds iff `IsPointDerivationAt a δ`. -/
@[simp, grind =] theorem mem_pointDerivationSubmodule_iff {a : E}
    {δ : smoothSubalgebra E →ₗ[ℝ] ℝ} :
    δ ∈ pointDerivationSubmodule a ↔ IsPointDerivationAt a δ := Iff.rfl

variable (E) in
/-- Real vector space `Der_a(C^∞(E, ℝ))` of point derivations on `smoothSubalgebra E` at `a : E`. -/
def PointDerivationAt (a : E) : Type _ :=
  pointDerivationSubmodule (E := E) a

namespace PointDerivationAt

/-- Additive abelian group structure on `PointDerivationAt E a`. -/
instance instAddCommGroup (a : E) : AddCommGroup (PointDerivationAt E a) :=
  inferInstanceAs (AddCommGroup (pointDerivationSubmodule a))

/-- Real vector space structure on `PointDerivationAt E a`. -/
instance instModule (a : E) : Module ℝ (PointDerivationAt E a) :=
  inferInstanceAs (Module ℝ (pointDerivationSubmodule a))

/-- Coercion of `PointDerivationAt E a` to `smoothSubalgebra E → ℝ`. -/
instance instFunLike (a : E) : FunLike (PointDerivationAt E a) (smoothSubalgebra E) ℝ where
  coe δ := ⇑(δ.1 : smoothSubalgebra E →ₗ[ℝ] ℝ)
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

/-- `ℝ`-linear map class instance on `PointDerivationAt E a`. -/
instance instLinearMapClass (a : E) :
    LinearMapClass (PointDerivationAt E a) ℝ (smoothSubalgebra E) ℝ where
  map_add δ := δ.1.map_add
  map_smulₛₗ δ := δ.1.map_smul

/-- Underlying `ℝ`-linear map `smoothSubalgebra E →ₗ[ℝ] ℝ` of a point derivation. -/
def toLinearMap {a : E} (δ : PointDerivationAt E a) : smoothSubalgebra E →ₗ[ℝ] ℝ := δ.1

/-- Definitional unfolding of `PointDerivationAt.toLinearMap`. -/
theorem toLinearMap_def {a : E} (δ : PointDerivationAt E a) : δ.toLinearMap = δ.1 := rfl

/-- Pointwise evaluation of `δ.toLinearMap` agrees with `δ`. -/
@[simp, grind =] theorem toLinearMap_apply {a : E} (δ : PointDerivationAt E a)
    (f : smoothSubalgebra E) : δ.toLinearMap f = δ f := rfl

/-- Two point derivations at `a` are equal if they agree on every element of `smoothSubalgebra E`.
-/
@[ext] theorem ext {a : E} {δ₁ δ₂ : PointDerivationAt E a}
    (h : ∀ f : smoothSubalgebra E, δ₁ f = δ₂ f) : δ₁ = δ₂ :=
  DFunLike.ext δ₁ δ₂ h

/-- Evaluating the zero point derivation returns `0`. -/
@[simp] theorem zero_apply (a : E) (f : smoothSubalgebra E) :
    (0 : PointDerivationAt E a) f = 0 := rfl

/-- Pointwise addition of point derivations. -/
@[simp] theorem add_apply {a : E} (δ₁ δ₂ : PointDerivationAt E a) (f : smoothSubalgebra E) :
    (δ₁ + δ₂) f = δ₁ f + δ₂ f := rfl

/-- Pointwise subtraction of point derivations. -/
@[simp] theorem sub_apply {a : E} (δ₁ δ₂ : PointDerivationAt E a) (f : smoothSubalgebra E) :
    (δ₁ - δ₂) f = δ₁ f - δ₂ f := rfl

/-- Pointwise scalar multiplication of point derivations. -/
@[simp] theorem smul_apply {a : E} (c : ℝ) (δ : PointDerivationAt E a) (f : smoothSubalgebra E) :
    (c • δ) f = c * δ f := rfl

/-- Pointwise Leibniz identity `δ (f * g) = f(a) δ(g) + δ(f) g(a)`. -/
theorem leibniz {a : E} (δ : PointDerivationAt E a) (f g : smoothSubalgebra E) :
    δ (f * g) = (f : E → ℝ) a * δ g + δ f * (g : E → ℝ) a := δ.2 f g

/-- Every point derivation vanishes on the constant function `1`. -/
@[simp] theorem map_one {a : E} (δ : PointDerivationAt E a) : δ 1 = 0 := by
  have h := δ.leibniz 1 1
  simp only [mul_one, Subalgebra.coe_one, Pi.one_apply, one_mul] at h
  linarith

/-- Every point derivation vanishes on constant smooth scalar functions `algebraMap ℝ _ c`. -/
@[simp] theorem map_algebraMap {a : E} (δ : PointDerivationAt E a) (c : ℝ) :
    δ (algebraMap ℝ (smoothSubalgebra E) c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_zero]

/-- Every point derivation at `a` vanishes on `vanishingIdeal a ^ 2`, in arbitrary dimension. -/
theorem map_mem_vanishingIdeal_sq {a : E} (δ : PointDerivationAt E a) {f : smoothSubalgebra E}
    (hf : f ∈ vanishingIdeal a ^ 2) : δ f = 0 := by
  rw [sq] at hf
  refine Submodule.mul_induction_on hf (fun g hg h hh ↦ ?_) (fun g h hg hh ↦ ?_)
  · rw [mem_vanishingIdeal_iff] at hg hh
    rw [δ.leibniz g h, hg, hh, zero_mul, mul_zero, add_zero]
  · rw [map_add, hg, hh, add_zero]

/-- On finite-dimensional `E`, every point derivation at `a` vanishes on `jetVanishingIdeal a 2`. -/
theorem map_mem_jetVanishingIdeal_two [FiniteDimensional ℝ E] {a : E}
    (δ : PointDerivationAt E a) {f : smoothSubalgebra E} (hf : f ∈ jetVanishingIdeal a 2) :
    δ f = 0 := by
  rw [← vanishingIdeal_pow_eq_jetVanishingIdeal] at hf
  exact δ.map_mem_vanishingIdeal_sq hf

end PointDerivationAt

/-- Canonical `ℝ`-linear map `E →ₗ[ℝ] PointDerivationAt E a` sending `v` to
`f ↦ fderiv ℝ (f : E → ℝ) a v`. -/
noncomputable def tangentToPointDerivationAt (a : E) : E →ₗ[ℝ] PointDerivationAt E a where
  toFun v :=
    ⟨{ toFun := fun f ↦ fderiv ℝ (f : E → ℝ) a v
       map_add' := fun f g ↦ by
         change fderiv ℝ ((f : E → ℝ) + (g : E → ℝ)) a v = _
         rw [fderiv_add ((contDiff_coe f).differentiable (by simp) a)
           ((contDiff_coe g).differentiable (by simp) a), add_apply]
       map_smul' := fun c f ↦ by
         change fderiv ℝ (c • (f : E → ℝ)) a v = _
         rw [fderiv_const_smul ((contDiff_coe f).differentiable (by simp) a),
           smul_apply, RingHom.id_apply] },
     fun f g ↦ by
       change fderiv ℝ ((f : E → ℝ) * (g : E → ℝ)) a v =
         (f : E → ℝ) a * fderiv ℝ (g : E → ℝ) a v +
           fderiv ℝ (f : E → ℝ) a v * (g : E → ℝ) a
       rw [fderiv_mul ((contDiff_coe f).differentiable (by simp) a)
         ((contDiff_coe g).differentiable (by simp) a)]
       simp only [add_apply, smul_apply, smul_eq_mul]
       ring⟩
  map_add' v w := PointDerivationAt.ext fun f ↦ (fderiv ℝ (f : E → ℝ) a).map_add v w
  map_smul' c v := PointDerivationAt.ext fun f ↦ (fderiv ℝ (f : E → ℝ) a).map_smul c v

/-- Pointwise evaluation of `ContDiff.tangentToPointDerivationAt`. -/
@[simp, grind =] theorem tangentToPointDerivationAt_apply (a v : E) (f : smoothSubalgebra E) :
    tangentToPointDerivationAt a v f = fderiv ℝ (f : E → ℝ) a v := rfl

/-- Continuous dual functional `ℓ : StrongDual ℝ E` shifted to vanish at `a`, `y ↦ ℓ (y - a)`,
bundled as an element of `vanishingIdeal a`. -/
def dualVanishingSmooth (a : E) (ℓ : StrongDual ℝ E) : vanishingIdeal a :=
  ⟨⟨fun y ↦ ℓ (y - a),
    show ContDiff ℝ ∞ fun y ↦ ℓ (y - a) from ℓ.contDiff.comp (contDiff_id.sub contDiff_const)⟩,
    by simp [mem_vanishingIdeal_iff]⟩

/-- Underlying function of `ContDiff.dualVanishingSmooth a ℓ`. -/
theorem dualVanishingSmooth_def (a : E) (ℓ : StrongDual ℝ E) :
    ((dualVanishingSmooth a ℓ : smoothSubalgebra E) : E → ℝ) = fun y ↦ ℓ (y - a) := rfl

/-- Pointwise evaluation of `ContDiff.dualVanishingSmooth a ℓ`. -/
@[simp, grind =] theorem coe_dualVanishingSmooth_apply (a : E) (ℓ : StrongDual ℝ E) (y : E) :
    ((dualVanishingSmooth a ℓ : smoothSubalgebra E) : E → ℝ) y = ℓ (y - a) := rfl

/-- The Fréchet derivative of `dualVanishingSmooth a ℓ` at any point `x : E` equals `ℓ`. -/
@[simp] theorem fderiv_dualVanishingSmooth (a : E) (ℓ : StrongDual ℝ E) (x : E) :
    fderiv ℝ ((dualVanishingSmooth a ℓ : smoothSubalgebra E) : E → ℝ) x = ℓ := by
  have hEq : ((dualVanishingSmooth a ℓ : smoothSubalgebra E) : E → ℝ) = fun y ↦ ℓ y - ℓ a :=
    funext fun y ↦ map_sub ℓ y a
  rw [hEq, fderiv_sub_const, ℓ.fderiv]

/-- `ℝ`-linear map `vanishingIdeal a →ₗ[ℝ] StrongDual ℝ E` sending `f` to `fderiv ℝ f a`. -/
noncomputable def fderivVanishingIdealLinearMap (a : E) :
    vanishingIdeal a →ₗ[ℝ] StrongDual ℝ E where
  toFun f := fderiv ℝ (f.1 : E → ℝ) a
  map_add' f g := by
    change fderiv ℝ ((f.1 : E → ℝ) + (g.1 : E → ℝ)) a = _
    exact fderiv_add ((contDiff_coe f.1).differentiable (by simp) a)
      ((contDiff_coe g.1).differentiable (by simp) a)
  map_smul' c f := by
    change fderiv ℝ (c • (f.1 : E → ℝ)) a = _
    rw [fderiv_const_smul ((contDiff_coe f.1).differentiable (by simp) a), RingHom.id_apply]

/-- Pointwise evaluation of `ContDiff.fderivVanishingIdealLinearMap`. -/
@[simp, grind =] theorem fderivVanishingIdealLinearMap_apply (a : E) (f : vanishingIdeal a) :
    fderivVanishingIdealLinearMap a f = fderiv ℝ (f.1 : E → ℝ) a := rfl

/-- The differential at `a` vanishes on products of two elements of `vanishingIdeal a`. -/
theorem fderivVanishingIdealLinearMap_mul (a : E) (f g : vanishingIdeal a) :
    fderivVanishingIdealLinearMap a (f * g) = 0 := by
  rw [fderivVanishingIdealLinearMap_apply]
  change fderiv ℝ ((f.1 : E → ℝ) * (g.1 : E → ℝ)) a = 0
  rw [fderiv_mul ((contDiff_coe f.1).differentiable (by simp) a)
    ((contDiff_coe g.1).differentiable (by simp) a),
    mem_vanishingIdeal_iff.mp f.2, mem_vanishingIdeal_iff.mp g.2, zero_smul, zero_smul, add_zero]

/-- Explicit `ℝ`-linear section `StrongDual ℝ E →ₗ[ℝ] (vanishingIdeal a).Cotangent` sending `ℓ` to
the cotangent class of `dualVanishingSmooth a ℓ`. -/
noncomputable def strongDualToCotangentLinearMap (a : E) :
    StrongDual ℝ E →ₗ[ℝ] (vanishingIdeal a).Cotangent where
  toFun ℓ := (vanishingIdeal a).toCotangent (dualVanishingSmooth a ℓ)
  map_add' ℓ₁ ℓ₂ := by
    rw [← map_add]
    exact congrArg (vanishingIdeal a).toCotangent (by ext y; simp)
  map_smul' c ℓ := by
    have hc : dualVanishingSmooth a (c • ℓ) = c • dualVanishingSmooth a ℓ := by
      ext y; simp
    rw [RingHom.id_apply, hc]
    rfl

/-- Pointwise evaluation of `ContDiff.strongDualToCotangentLinearMap`. -/
@[simp, grind =] theorem strongDualToCotangentLinearMap_apply (a : E) (ℓ : StrongDual ℝ E) :
    strongDualToCotangentLinearMap a ℓ =
      (vanishingIdeal a).toCotangent (dualVanishingSmooth a ℓ) := rfl

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- Coordinate reconstruction linear map `PointDerivationAt E a →ₗ[ℝ] E` in a finite basis `b`,
sending `δ ↦ ∑ i, δ (coordSmooth b a i) • b i`. -/
noncomputable def pointDerivationAtToTangentOfBasis {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (a : E) : PointDerivationAt E a →ₗ[ℝ] E where
  toFun δ := ∑ i : ι, δ (coordSmooth b a i) • b i
  map_add' δ₁ δ₂ := by simp only [PointDerivationAt.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c δ := by
    simp only [PointDerivationAt.smul_apply, mul_smul, RingHom.id_apply, Finset.smul_sum]

/-- Pointwise evaluation of `ContDiff.pointDerivationAtToTangentOfBasis`. -/
@[simp, grind =] theorem pointDerivationAtToTangentOfBasis_apply {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (a : E) (δ : PointDerivationAt E a) :
    pointDerivationAtToTangentOfBasis b a δ = ∑ i : ι, δ (coordSmooth b a i) • b i := rfl

/-- Left-inverse identity for `pointDerivationAtToTangentOfBasis` and
`tangentToPointDerivationAt`. -/
theorem leftInv_pointDerivationAtToTangentOfBasis {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (a : E) (v : E) :
    pointDerivationAtToTangentOfBasis b a (tangentToPointDerivationAt a v) = v := by
  simp only [pointDerivationAtToTangentOfBasis_apply, tangentToPointDerivationAt_apply,
    fderiv_coordSmooth]
  exact b.sum_repr v

/-- Right-inverse identity for `tangentToPointDerivationAt` and
`pointDerivationAtToTangentOfBasis`. -/
theorem rightInv_pointDerivationAtToTangentOfBasis {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (a : E) (δ : PointDerivationAt E a) :
    tangentToPointDerivationAt a (pointDerivationAtToTangentOfBasis b a δ) = δ := by
  ext f
  let g : ι → smoothSubalgebra E := fun i ↦
    ⟨fun y ↦ hadamardFactor (f : E → ℝ) a y (b i),
      contDiff_hadamardFactor_apply (contDiff_coe f) a (b i)⟩
  have hg_a (i : ι) : (g i : E → ℝ) a = fderiv ℝ (f : E → ℝ) a (b i) := by simp [g]
  have hrem (i : ι) :
      coordSmooth b a i * (g i - algebraMap ℝ (smoothSubalgebra E) ((g i : E → ℝ) a)) ∈
        vanishingIdeal a ^ 2 := by
    rw [sq]
    exact Ideal.mul_mem_mul (coordSmooth_mem_vanishingIdeal b a i) (by simp)
  have hsplit : f = algebraMap ℝ (smoothSubalgebra E) ((f : E → ℝ) a) +
      ∑ i : ι, fderiv ℝ (f : E → ℝ) a (b i) • coordSmooth b a i +
      ∑ i : ι, coordSmooth b a i * (g i - algebraMap ℝ (smoothSubalgebra E) ((g i : E → ℝ) a)) := by
    ext y
    have hexp := sub_eq_sum_coord_smul_hadamardFactor b ((contDiff_coe f).of_le (by norm_num)) a y
    have hy : (f : E → ℝ) y = (f : E → ℝ) a +
        ∑ i : ι, b.coord i (y - a) * (g i : E → ℝ) y := by
      have hexp' : (f : E → ℝ) y - (f : E → ℝ) a =
          ∑ i : ι, b.coord i (y - a) * (g i : E → ℝ) y := by simpa [g, smul_eq_mul] using hexp
      linarith
    rw [hy]
    simp only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_smul,
      Subalgebra.coe_mul, Subalgebra.coe_sub, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      Pi.mul_apply, Pi.sub_apply, coe_algebraMap_smoothSubalgebra_apply, coe_coordSmooth_apply,
      hg_a, smul_eq_mul]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsq : δ (∑ i : ι, coordSmooth b a i *
      (g i - algebraMap ℝ (smoothSubalgebra E) ((g i : E → ℝ) a))) = 0 :=
    δ.map_mem_vanishingIdeal_sq (Ideal.sum_mem _ fun i _ ↦ hrem i)
  calc
    tangentToPointDerivationAt a (pointDerivationAtToTangentOfBasis b a δ) f
      = fderiv ℝ (f : E → ℝ) a (∑ i : ι, δ (coordSmooth b a i) • b i) := by
      rw [tangentToPointDerivationAt_apply, pointDerivationAtToTangentOfBasis_apply]
    _ = ∑ i : ι, δ (coordSmooth b a i) * fderiv ℝ (f : E → ℝ) a (b i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
    _ = δ f := by
      conv_rhs => rw [hsplit]
      rw [map_add, map_add, δ.map_algebraMap, zero_add, hsq, add_zero, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- **Tangent–point-derivation isomorphism `E ≃ₗ[ℝ] PointDerivationAt E a`.** -/
noncomputable def tangentEquivPointDerivationAt (a : E) :
    E ≃ₗ[ℝ] PointDerivationAt E a :=
  LinearEquiv.ofLinearMap
    (tangentToPointDerivationAt a)
    (pointDerivationAtToTangentOfBasis (Module.finBasis ℝ E) a)
    (LinearMap.ext (rightInv_pointDerivationAtToTangentOfBasis (Module.finBasis ℝ E) a))
    (LinearMap.ext (leftInv_pointDerivationAtToTangentOfBasis (Module.finBasis ℝ E) a))

/-- Underlying linear map of `ContDiff.tangentEquivPointDerivationAt a`. -/
theorem tangentEquivPointDerivationAt_def (a : E) :
    (tangentEquivPointDerivationAt a).toLinearMap = tangentToPointDerivationAt a := rfl

/-- Pointwise evaluation of `ContDiff.tangentEquivPointDerivationAt a`. -/
@[simp, grind =] theorem tangentEquivPointDerivationAt_apply (a v : E) (f : smoothSubalgebra E) :
    tangentEquivPointDerivationAt a v f = fderiv ℝ (f : E → ℝ) a v := rfl

/-- **Explicit basis inverse formula for `tangentEquivPointDerivationAt`.** -/
theorem tangentEquivPointDerivationAt_symm_eq_sum_basis {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (a : E) (δ : PointDerivationAt E a) :
    (tangentEquivPointDerivationAt a).symm δ = ∑ i : ι, δ (coordSmooth b a i) • b i := by
  apply (tangentEquivPointDerivationAt a).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (rightInv_pointDerivationAtToTangentOfBasis b a δ).symm

/-- **Algebraic cotangent isomorphism `(vanishingIdeal a).Cotangent ≃ₗ[ℝ] StrongDual ℝ E`.** -/
noncomputable def cotangentEquivStrongDual (a : E) :
    (vanishingIdeal a).Cotangent ≃ₗ[ℝ] StrongDual ℝ E :=
  LinearEquiv.ofLinearMap
    (Ideal.Cotangent.lift (fderivVanishingIdealLinearMap a) (fderivVanishingIdealLinearMap_mul a))
    (strongDualToCotangentLinearMap a)
    (LinearMap.ext fun ℓ ↦ by simp [strongDualToCotangentLinearMap_apply])
    (LinearMap.ext fun u ↦ by
      obtain ⟨f, rfl⟩ := (vanishingIdeal a).toCotangent_surjective u
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Ideal.Cotangent.lift_toCotangent,
        fderivVanishingIdealLinearMap_apply, strongDualToCotangentLinearMap_apply]
      rw [Ideal.toCotangent_eq, vanishingIdeal_pow_eq_jetVanishingIdeal,
        mem_jetVanishingIdeal_two_iff]
      refine ⟨by simp [mem_vanishingIdeal_iff.mp f.2], ?_⟩
      change fderiv ℝ (((dualVanishingSmooth a (fderiv ℝ (f.1 : E → ℝ) a) : smoothSubalgebra E) :
          E → ℝ) - (f.1 : E → ℝ)) a = 0
      rw [fderiv_sub
        ((contDiff_coe (dualVanishingSmooth a (fderiv ℝ (f.1 : E → ℝ) a)).1).differentiable
          (by simp) a)
        ((contDiff_coe f.1).differentiable (by simp) a), fderiv_dualVanishingSmooth, sub_self])

/-- Underlying linear map of `ContDiff.cotangentEquivStrongDual a`. -/
theorem cotangentEquivStrongDual_def (a : E) :
    (cotangentEquivStrongDual a).toLinearMap =
      Ideal.Cotangent.lift (fderivVanishingIdealLinearMap a)
        (fderivVanishingIdealLinearMap_mul a) := rfl

/-- Evaluating `ContDiff.cotangentEquivStrongDual a` on a cotangent class yields `fderiv ℝ f a`. -/
@[simp, grind =] theorem cotangentEquivStrongDual_toCotangent (a : E) (f : vanishingIdeal a) :
    cotangentEquivStrongDual a ((vanishingIdeal a).toCotangent f) =
      fderiv ℝ (f.1 : E → ℝ) a := rfl

/-- Evaluating `(ContDiff.cotangentEquivStrongDual a).symm` on `ℓ` yields the cotangent class of
`dualVanishingSmooth a ℓ`. -/
@[simp, grind =] theorem cotangentEquivStrongDual_symm_apply (a : E) (ℓ : StrongDual ℝ E) :
    (cotangentEquivStrongDual a).symm ℓ =
      (vanishingIdeal a).toCotangent (dualVanishingSmooth a ℓ) := rfl

end FiniteDimensional

end PointDerivations

/-! ### 2. Strict filtration witnesses on nontrivial spaces and planar cotangent witnesses -/

section Witnesses

section GeneralNontrivial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Homogeneous smooth polynomial `y ↦ (ℓ (y - a)) ^ k` in `smoothSubalgebra E`. -/
def dualPowSmooth (a : E) (ℓ : StrongDual ℝ E) (k : ℕ) : smoothSubalgebra E :=
  (dualVanishingSmooth a ℓ : smoothSubalgebra E) ^ k

/-- Definitional unfolding of `ContDiff.dualPowSmooth`. -/
theorem dualPowSmooth_def (a : E) (ℓ : StrongDual ℝ E) (k : ℕ) :
    dualPowSmooth a ℓ k = (dualVanishingSmooth a ℓ : smoothSubalgebra E) ^ k := rfl

/-- Pointwise evaluation of `ContDiff.dualPowSmooth a ℓ k`. -/
@[simp, grind =] theorem coe_dualPowSmooth_apply (a : E) (ℓ : StrongDual ℝ E) (k : ℕ) (y : E) :
    (dualPowSmooth a ℓ k : E → ℝ) y = (ℓ (y - a)) ^ k := by simp [dualPowSmooth_def]

/-- `dualPowSmooth a ℓ k` belongs to `vanishingIdeal a ^ k`. -/
theorem dualPowSmooth_mem_vanishingIdeal_pow (a : E) (ℓ : StrongDual ℝ E) (k : ℕ) :
    dualPowSmooth a ℓ k ∈ vanishingIdeal a ^ k :=
  Ideal.pow_mem_pow (dualVanishingSmooth a ℓ).2 k

private lemma iterate_lineDerivEnd_dualPowSmooth (a : E) {ℓ : StrongDual ℝ E} {v : E}
    (hℓv : ℓ v = 1) (k : ℕ) :
    (lineDerivEnd v)^[k] (dualPowSmooth a ℓ k) =
      algebraMap ℝ (smoothSubalgebra E) (k.factorial : ℝ) := by
  have hderiv : lineDerivEnd v (dualVanishingSmooth a ℓ : smoothSubalgebra E) = 1 := by
    ext x; simp [fderiv_dualVanishingSmooth, hℓv]
  induction k with
  | zero => simp [dualPowSmooth_def]
  | succ k ih =>
    have hstep : lineDerivEnd v (dualPowSmooth a ℓ (k + 1)) =
        ((k : ℝ) + 1) • dualPowSmooth a ℓ k := by
      rw [dualPowSmooth_def, Derivation.leibniz_pow, Nat.add_sub_cancel, hderiv,
        smul_eq_mul, mul_one, ← dualPowSmooth_def, ← Nat.cast_smul_eq_nsmul ℝ (k + 1),
        Nat.cast_add, Nat.cast_one]
    have hsmul : (lineDerivEnd v)^[k] (((k : ℝ) + 1) • dualPowSmooth a ℓ k) =
        ((k : ℝ) + 1) • (lineDerivEnd v)^[k] (dualPowSmooth a ℓ k) := by
      simpa only [pow_apply_eq_iterate, Derivation.coeFn_coe] using
        ((lineDerivEnd v).toLinearMap ^ k).map_smul ((k : ℝ) + 1) (dualPowSmooth a ℓ k)
    rw [Function.iterate_succ_apply, hstep, hsmul, ih, Algebra.smul_def,
      ← map_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

/-- Whenever `ℓ v = 1`, `D^k(dualPowSmooth a ℓ k)(a)(v, …, v) = k!`. -/
theorem iteratedFDeriv_dualPowSmooth_self (a : E) {ℓ : StrongDual ℝ E} {v : E} (hℓv : ℓ v = 1)
    (k : ℕ) :
    iteratedFDeriv ℝ k (dualPowSmooth a ℓ k : E → ℝ) a (fun _ ↦ v) = k.factorial := by
  rw [iteratedFDeriv_const_apply_eq_iterate_lineDerivEnd,
    iterate_lineDerivEnd_dualPowSmooth a hℓv k, coe_algebraMap_smoothSubalgebra_apply]

/-- Evaluation at `a` is not a point derivation (negative witness for `IsPointDerivationAt`). -/
theorem exists_not_isPointDerivationAt (a : E) :
    ∃ L : smoothSubalgebra E →ₗ[ℝ] ℝ, ¬ IsPointDerivationAt a L := by
  refine ⟨(evalAlgHom a).toLinearMap, fun h ↦ ?_⟩
  have h1 := h 1 1
  simp only [mul_one, AlgHom.toLinearMap_apply, evalAlgHom_apply, Subalgebra.coe_one,
    Pi.one_apply] at h1
  linarith

variable (E) in
private lemma exists_dual_pairing_eq_one [Nontrivial E] :
    ∃ (v : E) (ℓ : StrongDual ℝ E), ℓ v = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨g, -, hgv⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
  exact ⟨v, (‖v‖⁻¹ : ℝ) • g, by simp [hgv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩

/-- On any nontrivial real normed space `E`, there exists a nonzero point derivation at `a`
(positive witness for `IsPointDerivationAt`). -/
theorem exists_isPointDerivationAt_ne_zero [Nontrivial E] (a : E) :
    ∃ L : smoothSubalgebra E →ₗ[ℝ] ℝ, IsPointDerivationAt a L ∧ L ≠ 0 := by
  obtain ⟨v, ℓ, hℓv⟩ := exists_dual_pairing_eq_one E
  refine ⟨(tangentToPointDerivationAt a v).toLinearMap, (tangentToPointDerivationAt a v).2,
    fun hzero ↦ ?_⟩
  have hval := DFunLike.congr_fun hzero (dualVanishingSmooth a ℓ : smoothSubalgebra E)
  simp only [PointDerivationAt.toLinearMap_apply, tangentToPointDerivationAt_apply,
    fderiv_dualVanishingSmooth, hℓv, LinearMap.zero_apply] at hval
  exact one_ne_zero hval

/-- **Hahn–Banach separation of jet orders** on any nontrivial real normed space `E`. -/
theorem exists_mem_vanishingIdeal_pow_notMem_jetVanishingIdeal_succ [Nontrivial E] (a : E)
    (k : ℕ) :
    ∃ p : smoothSubalgebra E, p ∈ vanishingIdeal a ^ k ∧ p ∉ jetVanishingIdeal a (k + 1) := by
  obtain ⟨v, ℓ, hℓv⟩ := exists_dual_pairing_eq_one E
  refine ⟨dualPowSmooth a ℓ k, dualPowSmooth_mem_vanishingIdeal_pow a ℓ k, fun hmem ↦ ?_⟩
  have hk := DFunLike.congr_fun
    (mem_jetVanishingIdeal_iff.mp hmem k (Nat.lt_succ_self k)) (fun _ ↦ v)
  rw [iteratedFDeriv_dualPowSmooth_self a hℓv k] at hk
  exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) hk

/-- **Strict descending filtration of jet-vanishing ideals** at every order on `[Nontrivial E]`. -/
theorem jetVanishingIdeal_succ_ssubset [Nontrivial E] (a : E) (k : ℕ) :
    jetVanishingIdeal a (k + 1) < jetVanishingIdeal a k := by
  obtain ⟨p, hp_pow, hp_not⟩ := exists_mem_vanishingIdeal_pow_notMem_jetVanishingIdeal_succ a k
  exact lt_of_le_not_ge (jetVanishingIdeal_succ_le a k) fun hle ↦
    hp_not (hle (vanishingIdeal_pow_le_jetVanishingIdeal a k hp_pow))

/-- **Strict descending filtration of powers of the vanishing ideal** at every order on
`[Nontrivial E]`. -/
theorem vanishingIdeal_pow_succ_ssubset [Nontrivial E] (a : E) (k : ℕ) :
    vanishingIdeal a ^ (k + 1) < vanishingIdeal a ^ k := by
  obtain ⟨p, hp_pow, hp_not⟩ := exists_mem_vanishingIdeal_pow_notMem_jetVanishingIdeal_succ a k
  exact lt_of_le_not_ge (Ideal.pow_le_pow_right (Nat.le_succ k)) fun hge ↦
    hp_not (vanishingIdeal_pow_le_jetVanishingIdeal a (k + 1) (hge hp_pow))

end GeneralNontrivial

section PlanarEuclidean

/-- Standard orthonormal basis of `EuclideanSpace ℝ (Fin 2)` as a `Module.Basis`. -/
noncomputable def planarStdBasis : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

/-- Definitional unfolding of `ContDiff.planarStdBasis`. -/
theorem planarStdBasis_def :
    planarStdBasis = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := rfl

/-- The `i`-th standard planar basis vector is `EuclideanSpace.single i 1`. -/
@[simp, grind =] theorem planarStdBasis_apply (i : Fin 2) :
    planarStdBasis i = EuclideanSpace.single i 1 := by simp [planarStdBasis_def]

/-- The `i`-th coordinate of `x` in `planarStdBasis` is `x i`. -/
@[simp, grind =] theorem planarStdBasis_repr_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    planarStdBasis.repr x i = x i := by
  simp [planarStdBasis_def, EuclideanSpace.basisFun_repr]

/-- First smooth coordinate function `u_0(x) = x 0` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarCoord0 : smoothSubalgebra (EuclideanSpace ℝ (Fin 2)) :=
  coordSmooth planarStdBasis 0 0

/-- Definitional unfolding of `ContDiff.planarCoord0`. -/
theorem planarCoord0_def : planarCoord0 = coordSmooth planarStdBasis 0 0 := rfl

/-- Pointwise evaluation of `ContDiff.planarCoord0`. -/
@[simp, grind =] theorem coe_planarCoord0_apply (x : EuclideanSpace ℝ (Fin 2)) :
    (planarCoord0 : EuclideanSpace ℝ (Fin 2) → ℝ) x = x 0 := by
  simp [planarCoord0_def]

/-- Second smooth coordinate function `u_1(x) = x 1` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarCoord1 : smoothSubalgebra (EuclideanSpace ℝ (Fin 2)) :=
  coordSmooth planarStdBasis 0 1

/-- Definitional unfolding of `ContDiff.planarCoord1`. -/
theorem planarCoord1_def : planarCoord1 = coordSmooth planarStdBasis 0 1 := rfl

/-- Pointwise evaluation of `ContDiff.planarCoord1`. -/
@[simp, grind =] theorem coe_planarCoord1_apply (x : EuclideanSpace ℝ (Fin 2)) :
    (planarCoord1 : EuclideanSpace ℝ (Fin 2) → ℝ) x = x 1 := by
  simp [planarCoord1_def]

/-- Basis `(δ_0, δ_1)` of `PointDerivationAt (EuclideanSpace ℝ (Fin 2)) 0`. -/
noncomputable def planarPointDerivBasis :
    Module.Basis (Fin 2) ℝ (PointDerivationAt (EuclideanSpace ℝ (Fin 2)) 0) :=
  planarStdBasis.map (tangentEquivPointDerivationAt 0)

/-- Definitional unfolding of `ContDiff.planarPointDerivBasis`. -/
theorem planarPointDerivBasis_def :
    planarPointDerivBasis = planarStdBasis.map (tangentEquivPointDerivationAt 0) := rfl

/-- Evaluating `planarPointDerivBasis i` on `f` computes its `i`-th partial derivative at `0`. -/
@[simp, grind =] theorem planarPointDerivBasis_apply (i : Fin 2)
    (f : smoothSubalgebra (EuclideanSpace ℝ (Fin 2))) :
    planarPointDerivBasis i f =
      fderiv ℝ (f : EuclideanSpace ℝ (Fin 2) → ℝ) 0 (EuclideanSpace.single i 1) := by
  simp [planarPointDerivBasis_def]

/-- Kronecker-delta duality `δ_i(u_j) = δ_{i,j}` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem planarPointDerivBasis_coordSmooth (i j : Fin 2) :
    planarPointDerivBasis i (coordSmooth planarStdBasis 0 j) = if i = j then 1 else 0 := by
  rw [planarPointDerivBasis_apply, ← planarStdBasis_apply, ← coe_lineDerivEnd_apply,
    lineDerivEnd_coordSmooth, coe_algebraMap_smoothSubalgebra_apply]

/-- Mixed quadratic monomial `q(x) = x 0 * x 1` in `smoothSubalgebra (EuclideanSpace ℝ (Fin 2))`. -/
noncomputable def planarMixedQuad : smoothSubalgebra (EuclideanSpace ℝ (Fin 2)) :=
  planarCoord0 * planarCoord1

/-- Definitional unfolding of `ContDiff.planarMixedQuad`. -/
theorem planarMixedQuad_def : planarMixedQuad = planarCoord0 * planarCoord1 := rfl

/-- Pointwise evaluation of `ContDiff.planarMixedQuad`. -/
@[simp, grind =] theorem coe_planarMixedQuad_apply (x : EuclideanSpace ℝ (Fin 2)) :
    (planarMixedQuad : EuclideanSpace ℝ (Fin 2) → ℝ) x = x 0 * x 1 := by simp [planarMixedQuad_def]

/-- The mixed quadratic monomial `q(x) = x 0 * x 1` belongs to `vanishingIdeal 0 ^ 2`. -/
theorem planarMixedQuad_mem_vanishingIdeal_sq :
    planarMixedQuad ∈ vanishingIdeal (0 : EuclideanSpace ℝ (Fin 2)) ^ 2 := by
  rw [planarMixedQuad_def, planarCoord0_def, planarCoord1_def, sq]
  exact Ideal.mul_mem_mul (coordSmooth_mem_vanishingIdeal planarStdBasis 0 0)
    (coordSmooth_mem_vanishingIdeal planarStdBasis 0 1)

/-- Mixed second Fréchet derivative `D^2 q(0)(e_0, e_1) = 1` for `q(x) = x 0 * x 1`. -/
theorem iteratedFDeriv_two_planarMixedQuad_apply :
    iteratedFDeriv ℝ 2 (planarMixedQuad : EuclideanSpace ℝ (Fin 2) → ℝ) 0
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] = 1 := by
  have h1 : lineDerivEnd (EuclideanSpace.single 0 1) planarMixedQuad = planarCoord1 := by
    rw [planarMixedQuad_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      ← planarStdBasis_apply, planarCoord0_def, planarCoord1_def,
      lineDerivEnd_coordSmooth, lineDerivEnd_coordSmooth]
    simp
  have h2 : lineDerivEnd (EuclideanSpace.single 1 1) planarCoord1 = 1 := by
    rw [← planarStdBasis_apply, planarCoord1_def, lineDerivEnd_coordSmooth]
    simp
  have htail : Fin.tail (![EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      EuclideanSpace.single 1 1] : Fin 2 → EuclideanSpace ℝ (Fin 2)) 0 =
      EuclideanSpace.single 1 1 := rfl
  rw [iteratedFDeriv_succ_apply_eq_lineDerivEnd, Matrix.cons_val_zero, h1,
    iteratedFDeriv_succ_apply_eq_lineDerivEnd, htail, h2]
  simp

/-- At `0`, `morseHadamardBilin planarMixedQuad 0 0 e_0 e_1 = 2⁻¹`. -/
theorem morseHadamardBilin_planarMixedQuad_zero :
    morseHadamardBilin (planarMixedQuad : EuclideanSpace ℝ (Fin 2) → ℝ) 0 0
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) = (2 : ℝ)⁻¹ := by
  rw [morseHadamardBilin_self, smul_apply, smul_apply, smul_eq_mul]
  have h2 := iteratedFDeriv_two_planarMixedQuad_apply
  rw [iteratedFDeriv_two_apply] at h2
  change ((fderiv ℝ (fderiv ℝ (planarMixedQuad : EuclideanSpace ℝ (Fin 2) → ℝ)) 0)
    (EuclideanSpace.single 0 1)) (EuclideanSpace.single 1 1) = 1 at h2
  rw [h2, mul_one]

/-- `planarMixedQuad` does not belong to `vanishingIdeal 0 ^ 3`. -/
theorem planarMixedQuad_notMem_vanishingIdeal_cube :
    planarMixedQuad ∉ vanishingIdeal (0 : EuclideanSpace ℝ (Fin 2)) ^ 3 := by
  rw [vanishingIdeal_pow_eq_jetVanishingIdeal, mem_jetVanishingIdeal_iff]
  intro h
  have h2 := DFunLike.congr_fun (h 2 (by omega))
    ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
  rw [iteratedFDeriv_two_planarMixedQuad_apply] at h2
  exact one_ne_zero h2

/-- Every point derivation at `0` on `EuclideanSpace ℝ (Fin 2)` annihilates `planarMixedQuad`. -/
theorem pointDerivationAt_planarMixedQuad
    (δ : PointDerivationAt (EuclideanSpace ℝ (Fin 2)) 0) :
    δ planarMixedQuad = 0 :=
  δ.map_mem_vanishingIdeal_sq planarMixedQuad_mem_vanishingIdeal_sq

end PlanarEuclidean

end Witnesses

end ContDiff
