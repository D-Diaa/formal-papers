module

public import PaperLib.Algebra.Homology.MixedComplex
public import PaperLib.AlgebraicGeometry.Modules.Connection.Basic
public import Mathlib.Algebra.Polynomial.Derivation

import Mathlib.Data.Fin.Parity

/-!
# Twisted de Rham Cartan Calculus, Čech Total Complexes, and Čech Gauss–Manin Connections

This file develops the algebraic Cartan homotopy calculus for twisted de Rham differentials
`D_F = u • d - dF ∧ ·` over a commutative ring `K` with an invertible parameter `u : Kˣ` (such as
`R[T;T⁻¹]` or `ℂ((u))`), the finite ordered Čech total complex and its Gauss–Manin chain connection
`∇^tot = N₀ + N₁`, lift-independence via chain homotopies, 1D flatness, and primitive extraction.

## Main declarations

* **Cartan calculus & twisted de Rham**: `AlgebraicGeometry.IsDerivationLift`,
  `AlgebraicGeometry.verticalDiff`, `AlgebraicGeometry.verticalCommutator`,
  `AlgebraicGeometry.smulEnd`, `AlgebraicGeometry.extMul`, `AlgebraicGeometry.IsCartanCalculus`,
  `AlgebraicGeometry.twistedDiff`, `AlgebraicGeometry.isMixedPair_neg_extMul_d`,
  `AlgebraicGeometry.twistedDiff_sq_eq_zero`, `AlgebraicGeometry.liftConnection`,
  `AlgebraicGeometry.liftConnection_smul_base`,
  `AlgebraicGeometry.commute_liftConnection_twistedDiff`,
  `AlgebraicGeometry.cartan_homotopy_twistedDiff`, `AlgebraicGeometry.cartan_homotopy_scaled`,
  `AlgebraicGeometry.liftConnection_sub_eq_homotopy`, `AlgebraicGeometry.lie_liftConnection`,
  `AlgebraicGeometry.lie_liftConnection_of_commute`, `AlgebraicGeometry.curvature_liftConnection`,
  `AlgebraicGeometry.lie_liftConnection_eq_zero_of_lie_eq_zero`,
  `AlgebraicGeometry.polyRelExteriorD`, `AlgebraicGeometry.polyRelLieDeriv`,
  `AlgebraicGeometry.polyRelInterior`, `AlgebraicGeometry.instIsCartanCalculusPolyRel`,
  `AlgebraicGeometry.polyRel_twistedDiff_ne_zero`,
  `AlgebraicGeometry.not_isCartanCalculus_polyRel_id`.
* **Čech total complex & Gauss–Manin connection**: `AlgebraicGeometry.simplexSupport`,
  `AlgebraicGeometry.CechCochain`, `AlgebraicGeometry.CechTotal`,
  `AlgebraicGeometry.IsCechRestriction`, `AlgebraicGeometry.cechDiff`,
  `AlgebraicGeometry.cechDiff_comp_cechDiff`, `AlgebraicGeometry.IsCechDifferential`,
  `AlgebraicGeometry.cechTotalDiff`, `AlgebraicGeometry.cechTotalDiff_sq_eq_zero`,
  `AlgebraicGeometry.cechN0`, `AlgebraicGeometry.cechN1`, `AlgebraicGeometry.cechConnection`,
  `AlgebraicGeometry.IsCechLiftConnection`, `AlgebraicGeometry.cechConnection_smul_base`,
  `AlgebraicGeometry.commute_cechConnection_cechTotalDiff`, `AlgebraicGeometry.cechLiftHomotopy`,
  `AlgebraicGeometry.cechConnection_sub_eq_homotopy`, `AlgebraicGeometry.CechTotalCohomology`,
  `AlgebraicGeometry.cechCohomologyConnection`,
  `AlgebraicGeometry.cechCohomologyConnection_eq_of_homotopy`,
  `AlgebraicGeometry.lie_smul_leibniz_eq`, `AlgebraicGeometry.singleDerivConnection`,
  `AlgebraicGeometry.isIntegrable_singleDerivConnection`,
  `AlgebraicGeometry.isCechLiftConnection_of_cartanCalculus`,
  `AlgebraicGeometry.not_commute_cechConnection_of_noncocycle`.
* **Primitive extraction**: `AlgebraicGeometry.IsPrimitiveElement`,
  `AlgebraicGeometry.isPrimitiveElement_pi_iff`,
  `AlgebraicGeometry.eq_of_sub_smul_eq_zero_of_isPrimitive`,
  `AlgebraicGeometry.eq_of_sub_mul_eq_zero_of_exists_sum_mul_eq_one`,
  `AlgebraicGeometry.extraction_eq`, `AlgebraicGeometry.extraction_deriv_eq`,
  `AlgebraicGeometry.extraction_deriv_independent`, `AlgebraicGeometry.extractedConnection`,
  `AlgebraicGeometry.extractedConnection_eq_liftConnection`,
  `AlgebraicGeometry.extractedConnection_independent`,
  `AlgebraicGeometry.commute_extractedConnection_twistedDiff`,
  `AlgebraicGeometry.lie_extractedConnection_eq_zero`,
  `AlgebraicGeometry.isPrimitiveElement_pair_one`, `AlgebraicGeometry.not_isPrimitiveElement_zero`.
-/

@[expose] public section

open scoped Polynomial

namespace AlgebraicGeometry

/-! ### 1. Derivation Lifts, Relative Cartan Calculus, and Twisted de Rham Homotopy -/

section DerivationLift
variable {R : Type*} (B : Type*) {A : Type*}
  [CommRing R] [CommRing B] [Algebra R B] [CommRing A] [Algebra R A] [Algebra B A]

/-- A derivation `v : Derivation R A A` lifts `D₀ : Derivation R B B` if
`v (algebraMap B A b) = algebraMap B A (D₀ b)` for all `b : B`. -/
def IsDerivationLift (D₀ : Derivation R B B) (v : Derivation R A A) : Prop :=
  ∀ b : B, v (algebraMap B A b) = algebraMap B A (D₀ b)
theorem isDerivationLift_def (D₀ : Derivation R B B) (v : Derivation R A A) :
    IsDerivationLift B D₀ v = (∀ b : B, v (algebraMap B A b) = algebraMap B A (D₀ b)) := rfl
@[grind =]
theorem isDerivationLift_iff (D₀ : Derivation R B B) (v : Derivation R A A) :
    IsDerivationLift B D₀ v ↔ ∀ b : B, v (algebraMap B A b) = algebraMap B A (D₀ b) := Iff.rfl

theorem IsDerivationLift.add {D₁ D₂ : Derivation R B B} {v₁ v₂ : Derivation R A A}
    (h₁ : IsDerivationLift B D₁ v₁) (h₂ : IsDerivationLift B D₂ v₂) :
    IsDerivationLift B (D₁ + D₂) (v₁ + v₂) := fun b ↦ by
  simp only [add_apply, h₁ b, h₂ b, map_add]

theorem IsDerivationLift.sub {D₁ D₂ : Derivation R B B} {v₁ v₂ : Derivation R A A}
    (h₁ : IsDerivationLift B D₁ v₁) (h₂ : IsDerivationLift B D₂ v₂) :
    IsDerivationLift B (D₁ - D₂) (v₁ - v₂) := fun b ↦ by
  simp only [sub_apply, h₁ b, h₂ b, map_sub]

theorem IsDerivationLift.lie {D₁ D₂ : Derivation R B B} {v₁ v₂ : Derivation R A A}
    (h₁ : IsDerivationLift B D₁ v₁) (h₂ : IsDerivationLift B D₂ v₂) :
    IsDerivationLift B ⁅D₁, D₂⁆ ⁅v₁, v₂⁆ := fun b ↦ by
  rw [Derivation.commutator_apply, Derivation.commutator_apply, h₂ b, h₁ (D₂ b), h₁ b, h₂ (D₁ b),
    map_sub]

/-- The difference of two lifts `v'`, `v` of `D₀`, packaged as `Derivation B A A`. -/
def verticalDiff {D₀ : Derivation R B B} {v' v : Derivation R A A}
    (hv' : IsDerivationLift B D₀ v') (hv : IsDerivationLift B D₀ v) : Derivation B A A where
  toFun a := v' a - v a
  map_add' x y := by simp only [map_add]; abel
  map_smul' b x := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, v'.leibniz, v.leibniz, hv' b, hv b]
    simp only [smul_eq_mul]; ring
  map_one_eq_zero' := by simp
  leibniz' x y := by
    change v' (x * y) - v (x * y) = x • (v' y - v y) + y • (v' x - v x)
    rw [v'.leibniz, v.leibniz]; simp only [smul_eq_mul]; ring
@[simp, grind =]
theorem verticalDiff_apply {D₀ : Derivation R B B} {v' v : Derivation R A A}
    (hv' : IsDerivationLift B D₀ v') (hv : IsDerivationLift B D₀ v) (a : A) :
    verticalDiff B hv' hv a = v' a - v a := rfl

variable [IsScalarTower R B A]
/-- Every vertical `B`-derivation lifts `0 : Derivation R B B` after restricting scalars to `R`. -/
theorem isDerivationLift_zero_of_restrictScalars (w : Derivation B A A) :
    IsDerivationLift B (0 : Derivation R B B) (w.restrictScalars R) := fun b ↦ by
  change w (algebraMap B A b) = algebraMap B A 0
  rw [w.map_algebraMap, map_zero]
@[simp, grind =]
theorem verticalDiff_restrictScalars {D₀ : Derivation R B B} {v' v : Derivation R A A}
    (hv' : IsDerivationLift B D₀ v') (hv : IsDerivationLift B D₀ v) :
    (verticalDiff B hv' hv).restrictScalars R = v' - v :=
  Derivation.ext fun _ ↦ rfl

/-- The commutator of two lifts of commuting base derivations, packaged as `Derivation B A A`. -/
def verticalCommutator {D₁ D₂ : Derivation R B B} {v₁ v₂ : Derivation R A A}
    (h₁ : IsDerivationLift B D₁ v₁) (h₂ : IsDerivationLift B D₂ v₂)
    (hcomm : ⁅D₁, D₂⁆ = 0) : Derivation B A A :=
  verticalDiff B (D₀ := 0) (v' := ⁅v₁, v₂⁆) (fun b ↦ by have h := h₁.lie B h₂ b; rwa [hcomm] at h)
    (isDerivationLift_zero_of_restrictScalars B 0)
@[simp, grind =]
theorem verticalCommutator_apply {D₁ D₂ : Derivation R B B} {v₁ v₂ : Derivation R A A}
    (h₁ : IsDerivationLift B D₁ v₁) (h₂ : IsDerivationLift B D₂ v₂)
    (hcomm : ⁅D₁, D₂⁆ = 0) (a : A) :
    verticalCommutator B h₁ h₂ hcomm a = ⁅v₁, v₂⁆ a :=
  sub_zero (⁅v₁, v₂⁆ a)
@[simp, grind =]
theorem verticalCommutator_restrictScalars {D₁ D₂ : Derivation R B B} {v₁ v₂ : Derivation R A A}
    (h₁ : IsDerivationLift B D₁ v₁) (h₂ : IsDerivationLift B D₂ v₂)
    (hcomm : ⁅D₁, D₂⁆ = 0) :
    (verticalCommutator B h₁ h₂ hcomm).restrictScalars R = ⁅v₁, v₂⁆ :=
  Derivation.ext fun a ↦ verticalCommutator_apply B h₁ h₂ hcomm a
end DerivationLift

section SmulAndExtMul
attribute [local instance 100] LieRing.ofAssociativeRing
variable (K Ω : Type*) {A : Type*} [CommRing K] [CommRing A] [AddCommGroup Ω]
  [Module A Ω] [Module K Ω] [SMulCommClass K A Ω]

/-- Left scalar multiplication by `a : A` viewed as a `K`-linear endomorphism of `Ω`. -/
def smulEnd (a : A) : Module.End K Ω where
  toFun ω := a • ω
  map_add' := smul_add a
  map_smul' k ω := (smul_comm k a ω).symm
theorem smulEnd_def (a : A) (ω : Ω) : smulEnd K Ω a ω = a • ω := rfl
@[simp, grind =]
theorem smulEnd_apply (a : A) (ω : Ω) : smulEnd K Ω a ω = a • ω := rfl
@[simp]
private theorem smulEnd_zero : smulEnd K Ω (0 : A) = 0 := LinearMap.ext fun _ ↦ zero_smul A _
private theorem smulEnd_sub (a b : A) : smulEnd K Ω (a - b) = smulEnd K Ω a - smulEnd K Ω b :=
  LinearMap.ext fun _ ↦ sub_smul a b _
private theorem commute_smulEnd (a b : A) : Commute (smulEnd K Ω a) (smulEnd K Ω b) :=
  LinearMap.ext fun ω ↦ by simp only [_root_.mul_apply_eq_comp, smulEnd_apply, smul_smul, mul_comm]

variable {K Ω}
/-- Exterior multiplication `da ∧ · = [d, m_a]` induced by `d : Module.End K Ω` and `a : A`. -/
def extMul (d : Module.End K Ω) (a : A) : Module.End K Ω :=
  d * smulEnd K Ω a - smulEnd K Ω a * d
theorem extMul_def (d : Module.End K Ω) (a : A) :
    extMul d a = d * smulEnd K Ω a - smulEnd K Ω a * d := rfl
@[simp, grind =]
theorem extMul_apply (d : Module.End K Ω) (a : A) (ω : Ω) :
    extMul d a ω = d (a • ω) - a • d ω := rfl

/-- Any square-zero operator `d` anticommutes with `extMul d a = [d, m_a]`. -/
theorem d_mul_extMul_add_extMul_mul_d {d : Module.End K Ω} (hd : d * d = 0) (a : A) :
    d * extMul d a + extMul d a * d = 0 := by
  rw [extMul_def, mul_sub, sub_mul, ← mul_assoc, mul_assoc (smulEnd K Ω a), hd, zero_mul, mul_zero,
    zero_sub, sub_zero, mul_assoc, neg_add_cancel]
end SmulAndExtMul

section CartanClass
attribute [local instance 100] LieRing.ofAssociativeRing
/-- A relative Cartan calculus on a `(K, A)`-module `Ω` over an `R`-algebra map `B → A` consists of
a `B`-linear square-zero exterior derivative `d`, Lie derivatives `lieDeriv v`, and `A`-linear
interior products `interior w` satisfying Cartan's magic formula `d ∘ ι_w + ι_w ∘ d = ℒ_w`. -/
class IsCartanCalculus (R B A K Ω : Type*)
    [CommRing R] [CommRing B] [Algebra R B] [CommRing A] [Algebra R A] [Algebra B A]
    [IsScalarTower R B A] [CommRing K] [AddCommGroup Ω]
    [Module B Ω] [Module A Ω] [Module K Ω] [IsScalarTower B A Ω] [SMulCommClass K A Ω]
    (d : Module.End K Ω) (lieDeriv : Derivation R A A → Module.End K Ω)
    (interior : Derivation B A A → Module.End K Ω) : Prop where
  d_comp_d : d * d = 0
  d_smul_base : ∀ (b : B) (ω : Ω), d (b • ω) = b • d ω
  extMul_smul : ∀ (a c : A) (ω : Ω), extMul d a (c • ω) = c • extMul d a ω
  extMul_comp_self : ∀ a : A, extMul d a * extMul d a = 0
  lieDeriv_smul : ∀ (v : Derivation R A A) (a : A) (ω : Ω),
    lieDeriv v (a • ω) = v a • ω + a • lieDeriv v ω
  lieDeriv_add : ∀ v₁ v₂ : Derivation R A A, lieDeriv (v₁ + v₂) = lieDeriv v₁ + lieDeriv v₂
  lieDeriv_neg : ∀ v : Derivation R A A, lieDeriv (-v) = -lieDeriv v
  lieDeriv_comm_d : ∀ {D₀ : Derivation R B B} {v : Derivation R A A},
    IsDerivationLift B D₀ v → lieDeriv v * d = d * lieDeriv v
  lieDeriv_lie : ∀ {D₁ D₂ : Derivation R B B} {v₁ v₂ : Derivation R A A},
    IsDerivationLift B D₁ v₁ → IsDerivationLift B D₂ v₂ →
      ⁅lieDeriv v₁, lieDeriv v₂⁆ = lieDeriv ⁅v₁, v₂⁆
  interior_smul : ∀ (w : Derivation B A A) (a : A) (ω : Ω),
    interior w (a • ω) = a • interior w ω
  interior_add : ∀ w₁ w₂ : Derivation B A A, interior (w₁ + w₂) = interior w₁ + interior w₂
  interior_neg : ∀ w : Derivation B A A, interior (-w) = -interior w
  cartan_magic : ∀ w : Derivation B A A,
    d * interior w + interior w * d = lieDeriv (w.restrictScalars R)
end CartanClass

section TwistedDeRhamDefs
variable {R A K Ω : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing K]
  [AddCommGroup Ω] [Module A Ω] [Module K Ω] [SMulCommClass K A Ω]

/-- The twisted de Rham differential `D_F = u • d - dF ∧ ·`. -/
def twistedDiff (u : Kˣ) (d : Module.End K Ω) (F : A) : Module.End K Ω :=
  (u : K) • d - extMul d F
theorem twistedDiff_def (u : Kˣ) (d : Module.End K Ω) (F : A) :
    twistedDiff u d F = (u : K) • d - extMul d F := rfl
@[simp, grind =]
theorem twistedDiff_apply (u : Kˣ) (d : Module.End K Ω) (F : A) (ω : Ω) :
    twistedDiff u d F ω = (u : K) • d ω - extMul d F ω := rfl

/-- The lift Gauss–Manin operator `∇_v = ℒ_v - u⁻¹ (v F) • 1`. -/
def liftConnection (u : Kˣ) (lieDeriv : Derivation R A A → Module.End K Ω) (F : A)
    (v : Derivation R A A) : Module.End K Ω :=
  lieDeriv v - ((u⁻¹ : Kˣ) : K) • smulEnd K Ω (v F)
theorem liftConnection_def (u : Kˣ) (lieDeriv : Derivation R A A → Module.End K Ω) (F : A)
    (v : Derivation R A A) :
    liftConnection u lieDeriv F v = lieDeriv v - ((u⁻¹ : Kˣ) : K) • smulEnd K Ω (v F) := rfl
@[simp, grind =]
theorem liftConnection_apply (u : Kˣ) (lieDeriv : Derivation R A A → Module.End K Ω) (F : A)
    (v : Derivation R A A) (ω : Ω) :
    liftConnection u lieDeriv F v ω = lieDeriv v ω - ((u⁻¹ : Kˣ) : K) • (v F • ω) := rfl
end TwistedDeRhamDefs

section TwistedDeRhamTheorems
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R B A K Ω : Type*}
  [CommRing R] [CommRing B] [Algebra R B] [CommRing A] [Algebra R A] [Algebra B A]
  [IsScalarTower R B A] [CommRing K] [AddCommGroup Ω]
  [Module B Ω] [Module A Ω] [Module K Ω] [IsScalarTower B A Ω] [SMulCommClass K A Ω]
  {d : Module.End K Ω} {lieDeriv : Derivation R A A → Module.End K Ω}
  {interior : Derivation B A A → Module.End K Ω}
  [hc : IsCartanCalculus R B A K Ω d lieDeriv interior]

include hc
/-- In a relative Cartan calculus, `(-dF ∧ ·, d)` is a mixed pair of endomorphisms. -/
theorem isMixedPair_neg_extMul_d (F : A) : LinearMap.IsMixedPair (-extMul d F) d := by
  refine ⟨by rw [neg_mul_neg, hc.extMul_comp_self F], hc.d_comp_d, ?_⟩
  rw [neg_mul, mul_neg, ← neg_add, add_comm, d_mul_extMul_add_extMul_mul_d hc.d_comp_d F, neg_zero]

/-- The twisted de Rham differential squares to zero: `D_F^2 = 0`. -/
theorem twistedDiff_sq_eq_zero (u : Kˣ) (F : A) :
    twistedDiff u d F * twistedDiff u d F = 0 := by
  rw [twistedDiff_def, sub_mul, mul_sub, mul_sub]
  have hdd : ((u : K) • d) * ((u : K) • d) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, hc.d_comp_d, smul_zero, smul_zero]
  have hcross : ((u : K) • d) * extMul d F + extMul d F * ((u : K) • d) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, d_mul_extMul_add_extMul_mul_d hc.d_comp_d F,
      smul_zero]
  rw [hdd, hc.extMul_comp_self F, sub_zero, zero_sub, sub_eq_add_neg, ← neg_add, hcross, neg_zero]

/-- The twisted de Rham differential is `B`-linear on relative forms. -/
theorem twistedDiff_smul_base (u : Kˣ) (F : A) (b : B) (ω : Ω) :
    twistedDiff u d F (b • ω) = b • twistedDiff u d F ω := by
  have hsmulK : ∀ (k : K) (x : Ω), k • (b • x) = b • (k • x) := fun k x ↦ by
    rw [← algebraMap_smul A b x, ← algebraMap_smul A b (k • x), smul_comm]
  rw [twistedDiff_apply, twistedDiff_apply, hc.d_smul_base, hsmulK, ← algebraMap_smul A b ω,
    hc.extMul_smul, algebraMap_smul, smul_sub]

/-- **Leibniz rule for `∇_v`**: when `v` lifts `D₀`, `∇_v (b • ω) = D₀ b • ω + b • ∇_v ω`. -/
theorem liftConnection_smul_base (u : Kˣ) (F : A) {D₀ : Derivation R B B} {v : Derivation R A A}
    (hv : IsDerivationLift B D₀ v) (b : B) (ω : Ω) :
    liftConnection u lieDeriv F v (b • ω) = D₀ b • ω + b • liftConnection u lieDeriv F v ω := by
  rw [liftConnection_apply, liftConnection_apply, ← algebraMap_smul A b ω, hc.lieDeriv_smul,
    hv b, algebraMap_smul, smul_smul, mul_comm (v F), ← smul_smul,
    smul_comm ((u⁻¹ : Kˣ) : K) (algebraMap B A b), algebraMap_smul, algebraMap_smul, smul_sub]
  abel
private theorem lieDeriv_sub (v₁ v₂ : Derivation R A A) :
    lieDeriv (v₁ - v₂) = lieDeriv v₁ - lieDeriv v₂ := by
  rw [sub_eq_add_neg, hc.lieDeriv_add, hc.lieDeriv_neg, ← sub_eq_add_neg]
private theorem lieDeriv_zero : lieDeriv 0 = 0 := by
  simpa using lieDeriv_sub (hc := hc) 0 0
private theorem interior_sub (w₁ w₂ : Derivation B A A) :
    interior (w₁ - w₂) = interior w₁ - interior w₂ := by
  rw [sub_eq_add_neg, hc.interior_add, hc.interior_neg, ← sub_eq_add_neg]
private theorem lie_lieDeriv_smulEnd (v : Derivation R A A) (a : A) :
    ⁅lieDeriv v, smulEnd K Ω a⁆ = smulEnd K Ω (v a) :=
  LinearMap.ext fun ω ↦ by
    simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, smulEnd_apply,
      hc.lieDeriv_smul]; abel
private theorem lie_lieDeriv_extMul {D₀ : Derivation R B B} {v : Derivation R A A}
    (hv : IsDerivationLift B D₀ v) (F : A) : ⁅lieDeriv v, extMul d F⁆ = extMul d (v F) := by
  refine LinearMap.ext fun ω ↦ ?_
  have hcomm : ∀ x : Ω, lieDeriv v (d x) = d (lieDeriv v x) :=
    LinearMap.congr_fun (hc.lieDeriv_comm_d hv)
  simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, extMul_apply, hcomm,
    hc.lieDeriv_smul, map_sub, map_add]; abel
private theorem lie_smulEnd_twistedDiff (u : Kˣ) (F a : A) :
    ⁅smulEnd K Ω a, twistedDiff u d F⁆ = -((u : K) • extMul d a) :=
  LinearMap.ext fun ω ↦ by
    simp only [Ring.lie_def, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      _root_.mul_apply_eq_comp, smulEnd_apply, twistedDiff_apply, extMul_apply, hc.extMul_smul,
      smul_sub, smul_comm (u : K) a]; abel

/-- **Chain-map identity (`[∇_v, D_F] = 0`)**: for any lift `v` of a base derivation,
`∇_v` commutes with the twisted de Rham differential `D_F`. -/
theorem commute_liftConnection_twistedDiff (u : Kˣ) (F : A)
    {D₀ : Derivation R B B} {v : Derivation R A A} (hv : IsDerivationLift B D₀ v) :
    Commute (liftConnection u lieDeriv F v) (twistedDiff u d F) := by
  rw [commute_iff_eq, ← sub_eq_zero]
  change ⁅liftConnection u lieDeriv F v, twistedDiff u d F⁆ = 0
  rw [liftConnection_def, sub_lie, smul_lie]
  have h1 : ⁅lieDeriv v, twistedDiff u d F⁆ = -extMul d (v F) := by
    rw [twistedDiff_def, lie_sub, lie_smul, Ring.lie_def, hc.lieDeriv_comm_d hv, sub_self,
      smul_zero, zero_sub, lie_lieDeriv_extMul (hc := hc) hv F]
  rw [h1, lie_smulEnd_twistedDiff (hc := hc) u F (v F), smul_neg, smul_smul, Units.inv_mul,
    one_smul, sub_neg_eq_add, neg_add_cancel]

/-- Graded derivation rule `ι_w ∘ (dF ∧ ·) + (dF ∧ ·) ∘ ι_w = w(F) • 1`. -/
theorem interior_extMul_anticomm (w : Derivation B A A) (F : A) :
    interior w * extMul d F + extMul d F * interior w = smulEnd K Ω (w F) := by
  refine LinearMap.ext fun ω ↦ ?_
  have hmagic : ∀ x : Ω, d (interior w x) + interior w (d x) = lieDeriv (w.restrictScalars R) x :=
    LinearMap.congr_fun (hc.cartan_magic w)
  have h1 := hmagic (F • ω)
  rw [hc.lieDeriv_smul] at h1
  have hsub := congrArg₂ (· - ·) h1 (congrArg (F • ·) (hmagic ω))
  simp only [smul_add] at hsub
  simp only [LinearMap.add_apply, _root_.mul_apply_eq_comp, extMul_apply, smulEnd_apply,
    map_sub, hc.interior_smul]
  calc
    interior w (d (F • ω)) - F • interior w (d ω) +
        (d (F • interior w ω) - F • d (interior w ω))
      = (d (interior w (F • ω)) + interior w (d (F • ω))) -
          (F • d (interior w ω) + F • interior w (d ω)) := by rw [hc.interior_smul]; abel
    _ = (w.restrictScalars R) F • ω + F • lieDeriv (w.restrictScalars R) ω -
          F • lieDeriv (w.restrictScalars R) ω := hsub
    _ = w F • ω := add_sub_cancel_right _ _

/-- **Cartan homotopy formula for `D_F`**: `D_F ∘ ι_w + ι_w ∘ D_F = u • ℒ_w - (w F) • 1`. -/
theorem cartan_homotopy_twistedDiff (u : Kˣ) (F : A) (w : Derivation B A A) :
    twistedDiff u d F * interior w + interior w * twistedDiff u d F =
      (u : K) • lieDeriv (w.restrictScalars R) - smulEnd K Ω (w F) := by
  rw [twistedDiff_def, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
  calc
    (u : K) • (d * interior w) - extMul d F * interior w +
        ((u : K) • (interior w * d) - interior w * extMul d F)
      = (u : K) • (d * interior w + interior w * d) -
          (interior w * extMul d F + extMul d F * interior w) := by rw [smul_add]; abel
    _ = (u : K) • lieDeriv (w.restrictScalars R) - smulEnd K Ω (w F) := by
          rw [hc.cartan_magic w, interior_extMul_anticomm (hc := hc) w F]

/-- **Scaled Cartan homotopy**: `[D_F, u⁻¹ • ι_w] = ∇_w` for every vertical derivation `w`. -/
theorem cartan_homotopy_scaled (u : Kˣ) (F : A) (w : Derivation B A A) :
    twistedDiff u d F * (((u⁻¹ : Kˣ) : K) • interior w) +
        (((u⁻¹ : Kˣ) : K) • interior w) * twistedDiff u d F =
      liftConnection u lieDeriv F (w.restrictScalars R) := by
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, cartan_homotopy_twistedDiff (hc := hc) u F w,
    smul_sub, smul_smul, Units.inv_mul, one_smul, liftConnection_def]
  rfl

/-- **Lift-difference homotopy**: `∇_{v'} - ∇_v = [D_F, u⁻¹ • ι_{v' - v}]` for lifts of `D₀`. -/
theorem liftConnection_sub_eq_homotopy (u : Kˣ) (F : A) {D₀ : Derivation R B B}
    {v' v : Derivation R A A} (hv' : IsDerivationLift B D₀ v') (hv : IsDerivationLift B D₀ v) :
    liftConnection u lieDeriv F v' - liftConnection u lieDeriv F v =
      twistedDiff u d F * (((u⁻¹ : Kˣ) : K) • interior (verticalDiff B hv' hv)) +
        (((u⁻¹ : Kˣ) : K) • interior (verticalDiff B hv' hv)) * twistedDiff u d F := by
  rw [cartan_homotopy_scaled (hc := hc) u F (verticalDiff B hv' hv), verticalDiff_restrictScalars,
    liftConnection_def, liftConnection_def, liftConnection_def, lieDeriv_sub (hc := hc),
    sub_apply, smulEnd_sub, smul_sub]
  abel

/-- **Commutator of lift connections**: `[∇_{v_a}, ∇_{v_b}] = ∇_{[v_a, v_b]}`. -/
theorem lie_liftConnection (u : Kˣ) (F : A) {Da Db : Derivation R B B}
    {va vb : Derivation R A A} (hva : IsDerivationLift B Da va) (hvb : IsDerivationLift B Db vb) :
    ⁅liftConnection u lieDeriv F va, liftConnection u lieDeriv F vb⁆ =
      liftConnection u lieDeriv F ⁅va, vb⁆ := by
  rw [liftConnection_def, liftConnection_def, liftConnection_def,
    sub_lie, lie_sub, lie_sub, hc.lieDeriv_lie hva hvb, lie_smul, smul_lie, smul_lie, lie_smul,
    lie_lieDeriv_smulEnd (hc := hc) va (vb F), ← lie_skew (smulEnd K Ω (va F)) (lieDeriv vb),
    lie_lieDeriv_smulEnd (hc := hc) vb (va F)]
  have hcomm : ⁅smulEnd K Ω (va F), smulEnd K Ω (vb F)⁆ = 0 := by
    rw [Ring.lie_def, sub_eq_zero]; exact commute_smulEnd K Ω (va F) (vb F)
  rw [hcomm, smul_zero, smul_zero, sub_zero, Derivation.commutator_apply, smulEnd_sub, smul_sub,
    smul_neg, sub_neg_eq_add]
  abel

/-- **Commuting-base curvature homotopy**: `[∇_{v_a}, ∇_{v_b}] = [D_F, u⁻¹ • ι_{[v_a, v_b]}]`. -/
theorem lie_liftConnection_of_commute (u : Kˣ) (F : A) {Da Db : Derivation R B B}
    {va vb : Derivation R A A} (hva : IsDerivationLift B Da va) (hvb : IsDerivationLift B Db vb)
    (hcomm : ⁅Da, Db⁆ = 0) :
    ⁅liftConnection u lieDeriv F va, liftConnection u lieDeriv F vb⁆ =
      twistedDiff u d F * (((u⁻¹ : Kˣ) : K) • interior (verticalCommutator B hva hvb hcomm)) +
        (((u⁻¹ : Kˣ) : K) • interior (verticalCommutator B hva hvb hcomm)) *
          twistedDiff u d F := by
  rw [lie_liftConnection (hc := hc) u F hva hvb, cartan_homotopy_scaled (hc := hc) u F,
    verticalCommutator_restrictScalars]

/-- **General curvature homotopy**:
`[∇_{v_a}, ∇_{v_b}] - ∇_{v_c} = [D_F, u⁻¹ • ι_{[v_a, v_b] - v_c}]`. -/
theorem curvature_liftConnection (u : Kˣ) (F : A) {Da Db : Derivation R B B}
    {va vb vc : Derivation R A A} (hva : IsDerivationLift B Da va)
    (hvb : IsDerivationLift B Db vb) (hvc : IsDerivationLift B ⁅Da, Db⁆ vc) :
    ⁅liftConnection u lieDeriv F va, liftConnection u lieDeriv F vb⁆ -
        liftConnection u lieDeriv F vc =
      twistedDiff u d F * (((u⁻¹ : Kˣ) : K) • interior (verticalDiff B (hva.lie B hvb) hvc)) +
        (((u⁻¹ : Kˣ) : K) • interior (verticalDiff B (hva.lie B hvb) hvc)) *
          twistedDiff u d F := by
  rw [lie_liftConnection (hc := hc) u F hva hvb,
    liftConnection_sub_eq_homotopy (hc := hc) u F (hva.lie B hvb) hvc]

/-- **Product-family flatness (`prop:parameter-GM`)**: commuting lifts have zero curvature. -/
theorem lie_liftConnection_eq_zero_of_lie_eq_zero (u : Kˣ) (F : A) {Da Db : Derivation R B B}
    {va vb : Derivation R A A} (hva : IsDerivationLift B Da va) (hvb : IsDerivationLift B Db vb)
    (hlie : ⁅va, vb⁆ = 0) :
    ⁅liftConnection u lieDeriv F va, liftConnection u lieDeriv F vb⁆ = 0 := by
  rw [lie_liftConnection (hc := hc) u F hva hvb, hlie, liftConnection_def, lieDeriv_zero (hc := hc),
    zero_apply, smulEnd_zero, smul_zero, sub_zero]
end TwistedDeRhamTheorems

/-! ### 2. Concrete Polynomial Relative Forms Instance and Cartan Witnesses -/
private theorem poly_derivation_apply {S : Type*} [CommRing S] (D : Derivation S S[X] S[X])
    (f : S[X]) : D f = f.derivative * D Polynomial.X := by
  have heq : D = Polynomial.mkDerivation S (D Polynomial.X) :=
    Polynomial.derivation_ext (by simp)
  conv_lhs => rw [heq]
  simp [Polynomial.mkDerivation_apply, smul_eq_mul]

section PolynomialCartanWitness
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K B : Type*} [CommRing K] [CommRing B] [Algebra K B]
/-- Relative exterior derivative `d (f, g) = (0, ∂_X f)` on `Ω•(B[X] / B) ≃ B[X] × B[X]`. -/
noncomputable def polyRelExteriorD : Module.End K (B[X] × B[X]) where
  toFun ω := (0, ω.1.derivative)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
@[simp, grind =]
theorem polyRelExteriorD_apply (ω : B[X] × B[X]) :
    polyRelExteriorD (K := K) (B := B) ω = (0, ω.1.derivative) := rfl

/-- Relative Lie derivative `ℒ_v (f, g) = (v f, v g + g * ∂_X (v X))` on `B[X] × B[X]`. -/
noncomputable def polyRelLieDeriv (v : Derivation K B[X] B[X]) : Module.End K (B[X] × B[X]) where
  toFun ω := (v ω.1, v ω.2 + ω.2 * (v Polynomial.X).derivative)
  map_add' _ _ := by simp [add_mul]; abel
  map_smul' k x := Prod.ext (v.map_smul k x.1) (by
    simp only [Prod.smul_snd, v.map_smul, smul_mul_assoc, smul_add, RingHom.id_apply])
@[simp, grind =]
theorem polyRelLieDeriv_apply (v : Derivation K B[X] B[X]) (ω : B[X] × B[X]) :
    polyRelLieDeriv v ω = (v ω.1, v ω.2 + ω.2 * (v Polynomial.X).derivative) := rfl

/-- Interior product `ι_w (f, g) = (g * w X, 0)` on `B[X] × B[X]`. -/
noncomputable def polyRelInterior (w : Derivation B B[X] B[X]) : Module.End K (B[X] × B[X]) where
  toFun ω := (ω.2 * w Polynomial.X, 0)
  map_add' _ _ := by simp [add_mul]
  map_smul' _ _ := by simp
@[simp, grind =]
theorem polyRelInterior_apply (w : Derivation B B[X] B[X]) (ω : B[X] × B[X]) :
    polyRelInterior (K := K) w ω = (ω.2 * w Polynomial.X, 0) := rfl
private theorem poly_derivative_apply_lift {D₀ : Derivation K B B} {v : Derivation K B[X] B[X]}
    (hv : IsDerivationLift B D₀ v) (f : B[X]) :
    (v f).derivative = v f.derivative + f.derivative * (v Polynomial.X).derivative := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.derivative_add, Polynomial.derivative_add, map_add, hp, hq, add_mul]
    ring
  | monomial n b =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    induction n with
    | zero =>
      have hC : v (Polynomial.C b) = Polynomial.C (D₀ b) := hv b
      simp only [pow_zero, mul_one, hC, Polynomial.derivative_C, map_zero, zero_mul, add_zero]
    | succ m ih =>
      set P := Polynomial.C b * Polynomial.X ^ m
      have hX : Polynomial.C b * Polynomial.X ^ (m + 1) = P * Polynomial.X := by dsimp [P]; ring
      have hvX := v.leibniz P Polynomial.X
      have hvdP := v.leibniz P.derivative Polynomial.X
      simp only [smul_eq_mul] at hvX hvdP
      have hdPX : (P * Polynomial.X).derivative = P.derivative * Polynomial.X + P := by
        rw [Polynomial.derivative_mul, Polynomial.derivative_X, mul_one]
      have hd1 : (P * v Polynomial.X).derivative =
          P.derivative * v Polynomial.X + P * (v Polynomial.X).derivative :=
        Polynomial.derivative_mul
      have hd2 : (Polynomial.X * v P).derivative = v P + Polynomial.X * (v P).derivative := by
        rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
      rw [hX, hvX, hdPX, Polynomial.derivative_add, hd1, hd2, ih, map_add, hvdP]; ring

/-- Canonical `IsCartanCalculus` instance on `Ω•(B[X] / B) ≃ B[X] × B[X]`. -/
noncomputable instance instIsCartanCalculusPolyRel :
    IsCartanCalculus K B B[X] K (B[X] × B[X])
      (polyRelExteriorD (K := K) (B := B))
      (polyRelLieDeriv (K := K) (B := B))
      (polyRelInterior (K := K) (B := B)) where
  d_comp_d := LinearMap.ext fun _ ↦ by simp
  d_smul_base b ω := Prod.ext (by simp) (by
    simp only [polyRelExteriorD_apply, Prod.smul_snd]
    rw [Algebra.smul_def, Algebra.smul_def, Polynomial.algebraMap_eq]
    exact Polynomial.derivative_C_mul b ω.1)
  extMul_smul a c ω := Prod.ext (by simp) (by
    simp only [extMul_apply, polyRelExteriorD_apply, Prod.smul_fst, Prod.smul_snd, Prod.snd_sub,
      smul_eq_mul, Polynomial.derivative_mul]; ring)
  extMul_comp_self a := LinearMap.ext fun _ ↦ by simp [extMul_apply, Polynomial.derivative_zero]
  lieDeriv_smul v a ω := Prod.ext
    (by simp only [polyRelLieDeriv_apply, Prod.smul_fst, Prod.fst_add, smul_eq_mul, v.leibniz]
        ring)
    (by simp only [polyRelLieDeriv_apply, Prod.smul_snd, Prod.snd_add, smul_eq_mul, v.leibniz]
        ring)
  lieDeriv_add v₁ v₂ := LinearMap.ext fun ω ↦ Prod.ext rfl (by
    simp only [polyRelLieDeriv_apply, LinearMap.add_apply, Prod.snd_add, add_apply,
      Polynomial.derivative_add, mul_add]; abel)
  lieDeriv_neg v := LinearMap.ext fun ω ↦ Prod.ext rfl (by
    simp only [polyRelLieDeriv_apply, LinearMap.neg_apply, Prod.snd_neg, neg_apply,
      Polynomial.derivative_neg, mul_neg, neg_add])
  lieDeriv_comm_d hv := LinearMap.ext fun ω ↦ Prod.ext (by simp) (by
    simp only [_root_.mul_apply_eq_comp, polyRelLieDeriv_apply, polyRelExteriorD_apply,
      poly_derivative_apply_lift hv ω.1])
  lieDeriv_lie {D₁ D₂ v₁ v₂} hv₁ hv₂ := LinearMap.ext fun ω ↦ Prod.ext
    (by simp [Ring.lie_def, Derivation.commutator_apply])
    (by
      have hcomm : (⁅v₁, v₂⁆ Polynomial.X).derivative =
          v₁ (v₂ Polynomial.X).derivative - v₂ (v₁ Polynomial.X).derivative := by
        rw [Derivation.commutator_apply, Polynomial.derivative_sub,
          poly_derivative_apply_lift hv₁ (v₂ Polynomial.X),
          poly_derivative_apply_lift hv₂ (v₁ Polynomial.X)]; ring
      simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, polyRelLieDeriv_apply,
        Prod.snd_sub, hcomm]
      simp only [Derivation.commutator_apply, map_add, v₁.leibniz, v₂.leibniz, smul_eq_mul]; ring)
  interior_smul w a ω := Prod.ext
    (by simp only [polyRelInterior_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_assoc])
    (by simp)
  interior_add w₁ w₂ := LinearMap.ext fun ω ↦ Prod.ext (by simp [mul_add]) (by simp)
  interior_neg w := LinearMap.ext fun ω ↦ Prod.ext (by simp) (by simp)
  cartan_magic w := LinearMap.ext fun ω ↦ Prod.ext
    (by simp only [LinearMap.add_apply, _root_.mul_apply_eq_comp, polyRelExteriorD_apply,
          polyRelInterior_apply, polyRelLieDeriv_apply, Prod.fst_add, zero_add]
        exact (poly_derivation_apply w ω.1).symm)
    (by simp only [LinearMap.add_apply, _root_.mul_apply_eq_comp, polyRelExteriorD_apply,
          polyRelInterior_apply, polyRelLieDeriv_apply, Prod.snd_add, add_zero,
          Polynomial.derivative_mul]
        change ω.2.derivative * w Polynomial.X + ω.2 * (w Polynomial.X).derivative =
          w ω.2 + ω.2 * (w Polynomial.X).derivative
        rw [poly_derivation_apply w ω.2])

/-- Positive `[Nontrivial]` witness: `D_X ≠ 0` on `B[X] × B[X]` while `D_X^2 = 0`. -/
theorem polyRel_twistedDiff_ne_zero [Nontrivial B] (u : Kˣ) :
    twistedDiff u (polyRelExteriorD (K := K) (B := B)) (Polynomial.X : B[X]) ≠ 0 := fun h ↦ by
  have h1 := congrArg Prod.snd (LinearMap.congr_fun h (1, 0))
  simp [twistedDiff_apply, extMul_apply] at h1

/-- Negative `[Nontrivial]` witness: `d = LinearMap.id` violates `IsCartanCalculus`. -/
theorem not_isCartanCalculus_polyRel_id [Nontrivial B] :
    ¬ IsCartanCalculus K B B[X] K (B[X] × B[X]) LinearMap.id
        (polyRelLieDeriv (K := K) (B := B)) (polyRelInterior (K := K) (B := B)) := fun h ↦ by
  have h1 := congrArg Prod.fst (LinearMap.congr_fun h.d_comp_d (1, 0))
  simp at h1
end PolynomialCartanWitness

/-! ### 3. Ordered Čech Total Complex and Čech Gauss–Manin Connection -/

/-- Functoriality and `B`-linearity of restriction maps `res : M s →ₗ[K] M t` (`s ⊆ t`). -/
class IsCechRestriction (B K : Type*) {ι : Type*} [CommRing B] [CommRing K]
    (M : Finset ι → Type*) [∀ s, AddCommGroup (M s)] [∀ s, Module K (M s)]
    [∀ s, Module B (M s)] (res : ∀ {s t : Finset ι}, s ⊆ t → M s →ₗ[K] M t) : Prop where
  res_refl : ∀ s : Finset ι, res (Finset.Subset.refl s) = LinearMap.id
  res_comp : ∀ {s t u : Finset ι} (hst : s ⊆ t) (htu : t ⊆ u),
    res htu ∘ₗ res hst = res (hst.trans htu)
  res_smul_base : ∀ {s t : Finset ι} (h : s ⊆ t) (b : B) (x : M s),
    res h (b • x) = b • res h x

/-- Compatibility of local internal differentials `D s : Module.End K (M s)` with restrictions. -/
class IsCechDifferential (B K : Type*) {ι : Type*} [CommRing B] [CommRing K]
    (M : Finset ι → Type*) [∀ s, AddCommGroup (M s)] [∀ s, Module K (M s)]
    [∀ s, Module B (M s)] (res : ∀ {s t : Finset ι}, s ⊆ t → M s →ₗ[K] M t)
    (D : ∀ s : Finset ι, Module.End K (M s)) : Prop where
  D_comp_D : ∀ s : Finset ι, D s * D s = 0
  D_smul_base : ∀ (s : Finset ι) (b : B) (x : M s), D s (b • x) = b • D s x
  res_comm_D : ∀ {s t : Finset ι} (h : s ⊆ t), res h ∘ₗ D s = D t ∘ₗ res h

/-- Axioms for local connections `nabla_α` (along `D₀`) and overlap homotopies `h_{αβ}` satisfying
`[D, h_{αβ}] = ∇_β - ∇_α` and `h_{βγ} - h_{αγ} + h_{αβ} = 0`. -/
class IsCechLiftConnection (R B K : Type*) {ι : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [CommRing K] (M : Finset ι → Type*) [∀ s, AddCommGroup (M s)] [∀ s, Module K (M s)]
    [∀ s, Module B (M s)] (res : ∀ {s t : Finset ι}, s ⊆ t → M s →ₗ[K] M t)
    (D : ∀ s : Finset ι, Module.End K (M s)) (D₀ : Derivation R B B)
    (nabla : ∀ (α : ι) (s : Finset ι), α ∈ s → Module.End K (M s))
    (h : ∀ (α β : ι) (s : Finset ι), α ∈ s → β ∈ s → Module.End K (M s)) : Prop where
  nabla_smul_base : ∀ (α : ι) (s : Finset ι) (hα : α ∈ s) (b : B) (x : M s),
    nabla α s hα (b • x) = D₀ b • x + b • nabla α s hα x
  res_comm_nabla : ∀ (α : ι) {s t : Finset ι} (hα : α ∈ s) (hst : s ⊆ t),
    res hst ∘ₗ nabla α s hα = nabla α t (hst hα) ∘ₗ res hst
  nabla_comm_D : ∀ (α : ι) (s : Finset ι) (hα : α ∈ s),
    nabla α s hα * D s = D s * nabla α s hα
  homotopy_smul_base : ∀ (α β : ι) (s : Finset ι) (hα : α ∈ s) (hβ : β ∈ s) (b : B) (x : M s),
    h α β s hα hβ (b • x) = b • h α β s hα hβ x
  res_comm_homotopy : ∀ (α β : ι) {s t : Finset ι} (hα : α ∈ s) (hβ : β ∈ s) (hst : s ⊆ t),
    res hst ∘ₗ h α β s hα hβ = h α β t (hst hα) (hst hβ) ∘ₗ res hst
  homotopy_eq_sub : ∀ (α β : ι) (s : Finset ι) (hα : α ∈ s) (hβ : β ∈ s),
    D s * h α β s hα hβ + h α β s hα hβ * D s = nabla β s hβ - nabla α s hα
  homotopy_cocycle : ∀ (α β γ : ι) (s : Finset ι) (hα : α ∈ s) (hβ : β ∈ s) (hγ : γ ∈ s),
    h β γ s hβ hγ - h α γ s hα hγ + h α β s hα hβ = 0
private theorem res_comm_op1 {ι K : Type*} [CommRing K] {M : Finset ι → Type*}
    [∀ s, AddCommGroup (M s)] [∀ s, Module K (M s)]
    {res : ∀ {s t : Finset ι}, s ⊆ t → M s →ₗ[K] M t}
    {op : ∀ (α : ι) (s : Finset ι), α ∈ s → Module.End K (M s)}
    (hcomm : ∀ (α : ι) {s t : Finset ι} (hα : α ∈ s) (hst : s ⊆ t),
      res hst ∘ₗ op α s hα = op α t (hst hα) ∘ₗ res hst)
    {s t : Finset ι} (hst : s ⊆ t) {α α' : ι} (hα : α ∈ s) (hα' : α' ∈ t)
    (heq : α = α') (x : M s) : res hst (op α s hα x) = op α' t hα' (res hst x) := by
  subst heq; exact LinearMap.congr_fun (hcomm α hα hst) x
private theorem res_comm_op2 {ι K : Type*} [CommRing K] {M : Finset ι → Type*}
    [∀ s, AddCommGroup (M s)] [∀ s, Module K (M s)]
    {res : ∀ {s t : Finset ι}, s ⊆ t → M s →ₗ[K] M t}
    {op : ∀ (α β : ι) (s : Finset ι), α ∈ s → β ∈ s → Module.End K (M s)}
    (hcomm : ∀ (α β : ι) {s t : Finset ι} (hα : α ∈ s) (hβ : β ∈ s) (hst : s ⊆ t),
      res hst ∘ₗ op α β s hα hβ = op α β t (hst hα) (hst hβ) ∘ₗ res hst)
    {s t : Finset ι} (hst : s ⊆ t) {α α' β β' : ι} (hα : α ∈ s) (hβ : β ∈ s)
    (hα' : α' ∈ t) (hβ' : β' ∈ t) (ha : α = α') (hb : β = β') (x : M s) :
    res hst (op α β s hα hβ x) = op α' β' t hα' hβ' (res hst x) := by
  subst ha; subst hb; exact LinearMap.congr_fun (hcomm α β hα hβ hst) x

section CechTotalComplex
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι : Type*} [DecidableEq ι]
/-- Finite set of cover indices appearing in `σ : Fin (p + 1) → ι`. -/
def simplexSupport {p : ℕ} (σ : Fin (p + 1) → ι) : Finset ι := Finset.univ.image σ
theorem simplexSupport_def {p : ℕ} (σ : Fin (p + 1) → ι) :
    simplexSupport σ = Finset.univ.image σ := rfl
@[simp]
theorem mem_simplexSupport {p : ℕ} (σ : Fin (p + 1) → ι) (i : Fin (p + 1)) :
    σ i ∈ simplexSupport σ := Finset.mem_image_of_mem σ (Finset.mem_univ i)

theorem faceSupport_subset {p : ℕ} (σ : Fin (p + 2) → ι) (k : Fin (p + 2)) :
    simplexSupport (σ ∘ k.succAbove) ⊆ simplexSupport σ := fun _ hα ↦ by
  rcases Finset.mem_image.mp hα with ⟨i, _, rfl⟩
  exact mem_simplexSupport σ (k.succAbove i)

/-- Degree-`p` ordered Čech cochains for a diagram `M : Finset ι → Type*`. -/
abbrev CechCochain (M : Finset ι → Type*) (p : ℕ) : Type _ :=
  ∀ σ : Fin (p + 1) → ι, M (simplexSupport σ)

/-- The ordered Čech total complex `∏_{p : ℕ} CechCochain M p`. -/
abbrev CechTotal (M : Finset ι → Type*) : Type _ := ∀ p : ℕ, CechCochain M p

variable {B K : Type*} [CommRing B] [CommRing K]
  {M : Finset ι → Type*} [∀ s, AddCommGroup (M s)] [∀ s, Module K (M s)]
  [∀ s, Module B (M s)]

/-- Alternating Čech differential `δ̆ : CechCochain M p →ₗ[K] CechCochain M (p + 1)`. -/
def cechDiff (res : ∀ {s t : Finset ι}, s ⊆ t → M s →ₗ[K] M t) (p : ℕ) :
    CechCochain M p →ₗ[K] CechCochain M (p + 1) where
  toFun c σ :=
    ∑ k : Fin (p + 2), (-1 : ℤ) ^ (k : ℕ) • res (faceSupport_subset σ k) (c (σ ∘ k.succAbove))
  map_add' _ _ := funext fun _ ↦ by
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
theorem cechDiff_def (res : ∀ {s t : Finset ι}, s ⊆ t → M s →ₗ[K] M t) (p : ℕ)
    (c : CechCochain M p) (σ : Fin (p + 2) → ι) :
    cechDiff res p c σ =
      ∑ k : Fin (p + 2), (-1 : ℤ) ^ (k : ℕ) • res (faceSupport_subset σ k) (c (σ ∘ k.succAbove)) :=
  rfl
@[simp, grind =]
theorem cechDiff_apply (res : ∀ {s t : Finset ι}, s ⊆ t → M s →ₗ[K] M t) (p : ℕ)
    (c : CechCochain M p) (σ : Fin (p + 2) → ι) :
    cechDiff res p c σ =
      ∑ k : Fin (p + 2), (-1 : ℤ) ^ (k : ℕ) • res (faceSupport_subset σ k) (c (σ ∘ k.succAbove)) :=
  rfl

theorem cechDiff_smul_base {res : ∀ {s t : Finset ι}, s ⊆ t → M s →ₗ[K] M t}
    [hr : IsCechRestriction B K M res] (p : ℕ) (b : B) (c : CechCochain M p) :
    cechDiff res p (b • c) = b • cechDiff res p c := funext fun _ ↦ by
  simp only [cechDiff_apply, Pi.smul_apply, hr.res_smul_base, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
private theorem res_congr_cochain {res : ∀ {s t : Finset ι}, s ⊆ t → M s →ₗ[K] M t}
    {p : ℕ} {u : Finset ι} (c : CechCochain M p) {τ₁ τ₂ : Fin (p + 1) → ι}
    (h₁ : simplexSupport τ₁ ⊆ u) (h₂ : simplexSupport τ₂ ⊆ u) (hτ : τ₁ = τ₂) :
    res h₁ (c τ₁) = res h₂ (c τ₂) := by subst hτ; rfl
private theorem sum_fin_prod_eq_zero_of_antisym {G : Type*} [AddCommGroup G] {n : ℕ}
    (f : Fin (n + 2) → Fin (n + 1) → G)
    (hanti : ∀ (i : Fin (n + 2)) (j : Fin (n + 1)),
      f (i.succAbove j) (j.predAbove i) = -f i j) :
    ∑ i : Fin (n + 2), ∑ j : Fin (n + 1), f i j = 0 := by
  let S : Finset (Fin (n + 2) × Fin (n + 1)) := Finset.univ.filter fun p ↦ p.2.castSucc < p.1
  let T : Finset (Fin (n + 2) × Fin (n + 1)) := Finset.univ.filter fun p ↦ p.1 ≤ p.2.castSucc
  have hdisj : Disjoint S T := Finset.disjoint_filter.mpr fun _ _ hlt hle ↦ not_lt_of_ge hle hlt
  have hunion : S ∪ T = Finset.univ := by ext p; simp [S, T, lt_or_ge]
  have hbij : ∑ p ∈ T, f p.1 p.2 = ∑ p ∈ S, -f p.1 p.2 := by
    refine Finset.sum_bij (fun p _ ↦ (p.1.succAbove p.2, p.2.predAbove p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [Fin.succAbove_of_le_castSucc _ _ hp, Fin.predAbove_of_le_castSucc _ _ hp,
        Fin.castSucc_castPred]
      exact hp.trans_lt (Fin.castSucc_lt_succ (i := p.2))
    · intro p₁ _ p₂ _ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext
        (by rw [← Fin.succAbove_succAbove_predAbove p₁.1 p₁.2,
              ← Fin.succAbove_succAbove_predAbove p₂.1 p₂.2, h1, h2])
        (by rw [← Fin.predAbove_predAbove_succAbove p₁.1 p₁.2,
              ← Fin.predAbove_predAbove_succAbove p₂.1 p₂.2, h1, h2])
    · intro q hq
      refine ⟨(q.1.succAbove q.2, q.2.predAbove q.1), ?_,
        Prod.ext (Fin.succAbove_succAbove_predAbove q.1 q.2)
          (Fin.predAbove_predAbove_succAbove q.1 q.2)⟩
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rw [Fin.succAbove_of_castSucc_lt _ _ hq, Fin.predAbove_of_castSucc_lt _ _ hq]
      exact Fin.le_castSucc_iff.mpr (by rw [Fin.succ_pred]; exact hq)
    · intro p _; dsimp only; rw [hanti p.1 p.2, neg_neg]
  rw [← Fintype.sum_prod_type', ← hunion, Finset.sum_union hdisj, hbij, Finset.sum_neg_distrib,
    add_neg_cancel]

/-- The Čech differential squares to zero: `δ̆_{p+1} ∘ δ̆_p = 0`. -/
theorem cechDiff_comp_cechDiff {res : ∀ {s t : Finset ι}, s ⊆ t → M s →ₗ[K] M t}
    [hr : IsCechRestriction B K M res] (p : ℕ) :
    cechDiff res (p + 1) ∘ₗ cechDiff res p = 0 := by
  refine LinearMap.ext fun c ↦ funext fun σ ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, cechDiff_apply, map_sum, map_zsmul,
    Finset.smul_sum, smul_smul, ← pow_add]
  have hcomp : ∀ (i : Fin (p + 3)) (j : Fin (p + 2)),
      res (faceSupport_subset σ i)
        (res (faceSupport_subset (σ ∘ i.succAbove) j) (c ((σ ∘ i.succAbove) ∘ j.succAbove))) =
      res ((faceSupport_subset (σ ∘ i.succAbove) j).trans (faceSupport_subset σ i))
        (c ((σ ∘ i.succAbove) ∘ j.succAbove)) := fun i j ↦ LinearMap.congr_fun (hr.res_comp _ _) _
  simp_rw [hcomp]
  refine sum_fin_prod_eq_zero_of_antisym
    (fun i j ↦ (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) •
      res ((faceSupport_subset (σ ∘ i.succAbove) j).trans (faceSupport_subset σ i))
        (c ((σ ∘ i.succAbove) ∘ j.succAbove))) fun i j ↦ ?_
  have hface : ((σ ∘ (i.succAbove j).succAbove) ∘ (j.predAbove i).succAbove) =
      ((σ ∘ i.succAbove) ∘ j.succAbove) :=
    funext fun k ↦ congrArg σ (Fin.succAbove_succAbove_succAbove_predAbove i j k)
  rw [res_congr_cochain (res := res) c _ _ hface, Fin.neg_one_pow_succAbove_add_predAbove,
    neg_zsmul]

/-- Total differential `𝔻` on `CechTotal M`: `(𝔻 c) 0 = D (c 0)` and
`(𝔻 c) (p + 1) = δ̆ (c p) + (-1)^(p + 1) • D (c (p + 1))`. -/
def cechTotalDiff (res : ∀ {s t : Finset ι}, s ⊆ t → M s →ₗ[K] M t)
    (D : ∀ s : Finset ι, Module.End K (M s)) : Module.End K (CechTotal M) where
  toFun c
    | 0 => fun σ ↦ D (simplexSupport σ) (c 0 σ)
    | p + 1 => fun σ ↦
        cechDiff res p (c p) σ + (-1 : ℤ) ^ (p + 1) • D (simplexSupport σ) (c (p + 1) σ)
  map_add' c₁ c₂ := funext fun p ↦ funext fun σ ↦ by
    cases p with
    | zero => exact map_add (D (simplexSupport σ)) (c₁ 0 σ) (c₂ 0 σ)
    | succ p =>
      change cechDiff res p (c₁ p + c₂ p) σ +
          (-1 : ℤ) ^ (p + 1) • D (simplexSupport σ) (c₁ (p + 1) σ + c₂ (p + 1) σ) =
        (cechDiff res p (c₁ p) σ + (-1 : ℤ) ^ (p + 1) • D (simplexSupport σ) (c₁ (p + 1) σ)) +
          (cechDiff res p (c₂ p) σ + (-1 : ℤ) ^ (p + 1) • D (simplexSupport σ) (c₂ (p + 1) σ))
      rw [map_add, Pi.add_apply, map_add, smul_add]; abel
  map_smul' r c := funext fun p ↦ funext fun σ ↦ by
    cases p with
    | zero => exact map_smul (D (simplexSupport σ)) r (c 0 σ)
    | succ p =>
      change cechDiff res p (r • c p) σ +
          (-1 : ℤ) ^ (p + 1) • D (simplexSupport σ) (r • c (p + 1) σ) =
        r • (cechDiff res p (c p) σ + (-1 : ℤ) ^ (p + 1) • D (simplexSupport σ) (c (p + 1) σ))
      rw [map_smul, Pi.smul_apply, map_smul, smul_add, smul_comm ((-1 : ℤ) ^ (p + 1))]
@[simp, grind =]
theorem cechTotalDiff_zero_apply (res : ∀ {s t : Finset ι}, s ⊆ t → M s →ₗ[K] M t)
    (D : ∀ s : Finset ι, Module.End K (M s)) (c : CechTotal M) (σ : Fin 1 → ι) :
    cechTotalDiff res D c 0 σ = D (simplexSupport σ) (c 0 σ) := rfl
@[simp, grind =]
theorem cechTotalDiff_succ_apply (res : ∀ {s t : Finset ι}, s ⊆ t → M s →ₗ[K] M t)
    (D : ∀ s : Finset ι, Module.End K (M s)) (c : CechTotal M) (p : ℕ) (σ : Fin (p + 2) → ι) :
    cechTotalDiff res D c (p + 1) σ =
      cechDiff res p (c p) σ + (-1 : ℤ) ^ (p + 1) • D (simplexSupport σ) (c (p + 1) σ) := rfl

/-- Degree-preserving part `N₀` of the Čech Gauss–Manin connection. -/
def cechN0 (nabla : ∀ (α : ι) (s : Finset ι), α ∈ s → Module.End K (M s)) :
    Module.End K (CechTotal M) where
  toFun c p σ := nabla (σ 0) (simplexSupport σ) (mem_simplexSupport σ 0) (c p σ)
  map_add' c₁ c₂ := funext fun p ↦ funext fun σ ↦ map_add _ (c₁ p σ) (c₂ p σ)
  map_smul' r c := funext fun p ↦ funext fun σ ↦ map_smul _ r (c p σ)
@[simp, grind =]
theorem cechN0_apply (nabla : ∀ (α : ι) (s : Finset ι), α ∈ s → Module.End K (M s))
    (c : CechTotal M) (p : ℕ) (σ : Fin (p + 1) → ι) :
    cechN0 nabla c p σ = nabla (σ 0) (simplexSupport σ) (mem_simplexSupport σ 0) (c p σ) := rfl

/-- Čech-degree `+1` overlap-homotopy part `N₁` of the Čech Gauss–Manin connection. -/
def cechN1 (res : ∀ {s t : Finset ι}, s ⊆ t → M s →ₗ[K] M t)
    (h : ∀ (α β : ι) (s : Finset ι), α ∈ s → β ∈ s → Module.End K (M s)) :
    Module.End K (CechTotal M) where
  toFun c
    | 0 => 0
    | p + 1 => fun σ ↦ (-1 : ℤ) ^ p •
        h (σ 0) (σ 1) (simplexSupport σ) (mem_simplexSupport σ 0) (mem_simplexSupport σ 1)
          (res (faceSupport_subset σ 0) (c p (σ ∘ (0 : Fin (p + 2)).succAbove)))
  map_add' c₁ c₂ := funext fun p ↦ funext fun σ ↦ by
    cases p with
    | zero => simp
    | succ p =>
      change (-1 : ℤ) ^ p • h (σ 0) (σ 1) _ _ _ (res _ (c₁ p _ + c₂ p _)) = _
      rw [map_add, map_add, smul_add]; rfl
  map_smul' r c := funext fun p ↦ funext fun σ ↦ by
    cases p with
    | zero => simp
    | succ p =>
      change (-1 : ℤ) ^ p • h (σ 0) (σ 1) _ _ _ (res _ (r • c p _)) = _
      rw [map_smul, map_smul, smul_comm ((-1 : ℤ) ^ p)]; rfl
@[simp, grind =]
theorem cechN1_zero_apply (res : ∀ {s t : Finset ι}, s ⊆ t → M s →ₗ[K] M t)
    (h : ∀ (α β : ι) (s : Finset ι), α ∈ s → β ∈ s → Module.End K (M s))
    (c : CechTotal M) (σ : Fin 1 → ι) : cechN1 res h c 0 σ = 0 := rfl
@[simp, grind =]
theorem cechN1_succ_apply (res : ∀ {s t : Finset ι}, s ⊆ t → M s →ₗ[K] M t)
    (h : ∀ (α β : ι) (s : Finset ι), α ∈ s → β ∈ s → Module.End K (M s))
    (c : CechTotal M) (p : ℕ) (σ : Fin (p + 2) → ι) :
    cechN1 res h c (p + 1) σ = (-1 : ℤ) ^ p •
      h (σ 0) (σ 1) (simplexSupport σ) (mem_simplexSupport σ 0) (mem_simplexSupport σ 1)
        (res (faceSupport_subset σ 0) (c p (σ ∘ (0 : Fin (p + 2)).succAbove))) := rfl

/-- The Čech Gauss–Manin connection `∇^tot = N₀ + N₁` on `CechTotal M`. -/
def cechConnection (res : ∀ {s t : Finset ι}, s ⊆ t → M s →ₗ[K] M t)
    (nabla : ∀ (α : ι) (s : Finset ι), α ∈ s → Module.End K (M s))
    (h : ∀ (α β : ι) (s : Finset ι), α ∈ s → β ∈ s → Module.End K (M s)) :
    Module.End K (CechTotal M) := cechN0 nabla + cechN1 res h
theorem cechConnection_def (res : ∀ {s t : Finset ι}, s ⊆ t → M s →ₗ[K] M t)
    (nabla : ∀ (α : ι) (s : Finset ι), α ∈ s → Module.End K (M s))
    (h : ∀ (α β : ι) (s : Finset ι), α ∈ s → β ∈ s → Module.End K (M s)) :
    cechConnection res nabla h = cechN0 nabla + cechN1 res h := rfl
@[simp, grind =]
theorem cechConnection_zero_apply (res : ∀ {s t : Finset ι}, s ⊆ t → M s →ₗ[K] M t)
    (nabla : ∀ (α : ι) (s : Finset ι), α ∈ s → Module.End K (M s))
    (h : ∀ (α β : ι) (s : Finset ι), α ∈ s → β ∈ s → Module.End K (M s))
    (c : CechTotal M) (σ : Fin 1 → ι) :
    cechConnection res nabla h c 0 σ =
      nabla (σ 0) (simplexSupport σ) (mem_simplexSupport σ 0) (c 0 σ) := by
  simp [cechConnection_def]
@[simp, grind =]
theorem cechConnection_succ_apply (res : ∀ {s t : Finset ι}, s ⊆ t → M s →ₗ[K] M t)
    (nabla : ∀ (α : ι) (s : Finset ι), α ∈ s → Module.End K (M s))
    (h : ∀ (α β : ι) (s : Finset ι), α ∈ s → β ∈ s → Module.End K (M s))
    (c : CechTotal M) (p : ℕ) (σ : Fin (p + 2) → ι) :
    cechConnection res nabla h c (p + 1) σ =
      nabla (σ 0) (simplexSupport σ) (mem_simplexSupport σ 0) (c (p + 1) σ) +
        (-1 : ℤ) ^ p •
          h (σ 0) (σ 1) (simplexSupport σ) (mem_simplexSupport σ 0) (mem_simplexSupport σ 1)
            (res (faceSupport_subset σ 0) (c p (σ ∘ (0 : Fin (p + 2)).succAbove))) := rfl

/-- Lift-comparison chain homotopy `(J c)_{α₀...α_p} = (-1)^p • η_{α₀} c_{α₀...α_p}`. -/
def cechLiftHomotopy (eta : ∀ (α : ι) (s : Finset ι), α ∈ s → Module.End K (M s)) :
    Module.End K (CechTotal M) where
  toFun c p σ := (-1 : ℤ) ^ p • eta (σ 0) (simplexSupport σ) (mem_simplexSupport σ 0) (c p σ)
  map_add' c₁ c₂ := funext fun p ↦ funext fun σ ↦ by
    change (-1 : ℤ) ^ p • eta (σ 0) _ _ (c₁ p σ + c₂ p σ) = _; rw [map_add, smul_add]; rfl
  map_smul' r c := funext fun p ↦ funext fun σ ↦ by
    change (-1 : ℤ) ^ p • eta (σ 0) _ _ (r • c p σ) = _
    rw [map_smul, smul_comm ((-1 : ℤ) ^ p)]; rfl
@[simp, grind =]
theorem cechLiftHomotopy_apply (eta : ∀ (α : ι) (s : Finset ι), α ∈ s → Module.End K (M s))
    (c : CechTotal M) (p : ℕ) (σ : Fin (p + 1) → ι) :
    cechLiftHomotopy eta c p σ =
      (-1 : ℤ) ^ p • eta (σ 0) (simplexSupport σ) (mem_simplexSupport σ 0) (c p σ) := rfl

/-- Total cohomology `ker 𝔻 / im 𝔻` of the ordered Čech total complex. -/
abbrev CechTotalCohomology (res : ∀ {s t : Finset ι}, s ⊆ t → M s →ₗ[K] M t)
    (D : ∀ s : Finset ι, Module.End K (M s)) : Type _ :=
  LinearMap.ker (cechTotalDiff res D) ⧸
    (LinearMap.range (cechTotalDiff res D)).comap (LinearMap.ker (cechTotalDiff res D)).subtype

section CechTotalDiffTheorems
variable {res : ∀ {s t : Finset ι}, s ⊆ t → M s →ₗ[K] M t}
  {D : ∀ s : Finset ι, Module.End K (M s)}
private theorem cechDiff_apply_D [hD : IsCechDifferential B K M res D]
    (p : ℕ) (c : CechCochain M p) (σ : Fin (p + 2) → ι) :
    cechDiff res p (fun τ ↦ D (simplexSupport τ) (c τ)) σ =
      D (simplexSupport σ) (cechDiff res p c σ) := by
  have _ := (inferInstance : Module B (M ∅))
  simp only [cechDiff_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := LinearMap.congr_fun (hD.res_comm_D (faceSupport_subset σ k)) (c (σ ∘ k.succAbove))
  simp only [LinearMap.comp_apply] at hk; rw [hk]

/-- The total differential `𝔻` is `B`-linear. -/
theorem cechTotalDiff_smul_base [hr : IsCechRestriction B K M res]
    [hD : IsCechDifferential B K M res D] (b : B) (c : CechTotal M) :
    cechTotalDiff res D (b • c) = b • cechTotalDiff res D c := by
  funext p σ
  cases p with
  | zero => exact hD.D_smul_base (simplexSupport σ) b (c 0 σ)
  | succ p =>
    simp only [cechTotalDiff_succ_apply, Pi.smul_apply, smul_add]
    have h1 : cechDiff res p (b • c p) σ = b • cechDiff res p (c p) σ :=
      congrFun (cechDiff_smul_base (hr := hr) p b (c p)) σ
    rw [h1, hD.D_smul_base, smul_comm ((-1 : ℤ) ^ (p + 1))]

/-- **Total complex square-zero theorem (`𝔻^2 = 0`)**. -/
theorem cechTotalDiff_sq_eq_zero [hr : IsCechRestriction B K M res]
    [hD : IsCechDifferential B K M res D] :
    cechTotalDiff res D * cechTotalDiff res D = 0 := by
  refine LinearMap.ext fun c ↦ ?_
  have hD2 : ∀ (s : Finset ι) (x : M s), D s (D s x) = 0 := fun s ↦
    LinearMap.congr_fun (hD.D_comp_D s)
  funext p σ
  change cechTotalDiff res D (cechTotalDiff res D c) p σ = 0
  cases p with
  | zero => simp [hD2]
  | succ p =>
    cases p with
    | zero =>
      rw [cechTotalDiff_succ_apply]
      have hc0 : cechTotalDiff res D c 0 = fun τ ↦ D (simplexSupport τ) (c 0 τ) := rfl
      rw [hc0, cechDiff_apply_D (B := B) 0 (c 0) σ, cechTotalDiff_succ_apply,
        pow_one, neg_one_zsmul, neg_one_zsmul, map_add, map_neg, hD2, neg_zero, add_zero,
        add_neg_cancel]
    | succ q =>
      have hdd : cechDiff res (q + 1) (cechDiff res q (c q)) σ = 0 := by
        simpa only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply] using
          congrFun (LinearMap.congr_fun (cechDiff_comp_cechDiff (hr := hr) q) (c q)) σ
      have hsplit : cechTotalDiff res D c (q + 1) = cechDiff res q (c q) +
          (-1 : ℤ) ^ (q + 1) • (fun τ ↦ D (simplexSupport τ) (c (q + 1) τ)) := funext fun _ ↦ rfl
      rw [cechTotalDiff_succ_apply, hsplit, map_add, map_zsmul, Pi.add_apply, Pi.smul_apply,
        hdd, zero_add, cechDiff_apply_D (B := B) (q + 1) (c (q + 1)) σ,
        cechTotalDiff_succ_apply, map_add, map_zsmul, hD2, smul_zero, add_zero, ← add_smul,
        pow_succ (-1 : ℤ) (q + 1)]; simp
end CechTotalDiffTheorems

section CechGMTheorems
variable {R : Type*} [CommRing R] [Algebra R B]
  {res : ∀ {s t : Finset ι}, s ⊆ t → M s →ₗ[K] M t}
  {D : ∀ s : Finset ι, Module.End K (M s)}
  {D₀ : Derivation R B B}
  {nabla : ∀ (α : ι) (s : Finset ι), α ∈ s → Module.End K (M s)}
  {h : ∀ (α β : ι) (s : Finset ι), α ∈ s → β ∈ s → Module.End K (M s)}

/-- **Leibniz rule for `∇^tot`**: `∇^tot (b • c) = D₀ b • c + b • ∇^tot c`. -/
theorem cechConnection_smul_base [hr : IsCechRestriction B K M res]
    [hc : IsCechLiftConnection R B K M res D D₀ nabla h] (b : B) (c : CechTotal M) :
    cechConnection res nabla h (b • c) = D₀ b • c + b • cechConnection res nabla h c := by
  funext p σ
  cases p with
  | zero => simp only [cechConnection_zero_apply, Pi.smul_apply, Pi.add_apply, hc.nabla_smul_base]
  | succ p =>
    simp only [cechConnection_succ_apply, Pi.smul_apply, Pi.add_apply, hc.nabla_smul_base,
      hr.res_smul_base, hc.homotopy_smul_base, smul_add, smul_comm ((-1 : ℤ) ^ p)]; abel
private theorem cechN0_cechDiff_sub [hc : IsCechLiftConnection R B K M res D D₀ nabla h]
    (p : ℕ) (c : CechCochain M p) (σ : Fin (p + 2) → ι) :
    nabla (σ 0) (simplexSupport σ) (mem_simplexSupport σ 0) (cechDiff res p c σ) -
        cechDiff res p (fun τ ↦ nabla (τ 0) (simplexSupport τ) (mem_simplexSupport τ 0) (c τ)) σ =
      (nabla (σ 0) (simplexSupport σ) (mem_simplexSupport σ 0) -
        nabla (σ 1) (simplexSupport σ) (mem_simplexSupport σ 1))
        (res (faceSupport_subset σ 0) (c (σ ∘ (0 : Fin (p + 2)).succAbove))) := by
  simp only [cechDiff_apply, map_sum, map_zsmul, ← Finset.sum_sub_distrib, ← smul_sub]
  rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun k _ ↦ by
      rw [res_comm_op1 hc.res_comm_nabla (faceSupport_subset σ k.succ) _ (mem_simplexSupport σ 0)
            (by simp), sub_self, smul_zero],
    add_zero,
    res_comm_op1 hc.res_comm_nabla (faceSupport_subset σ 0) _ (mem_simplexSupport σ 1) (by simp)]
  simp only [Fin.val_zero, pow_zero, one_zsmul, LinearMap.sub_apply]
private theorem cechN1_cechDiff_sub [hr : IsCechRestriction B K M res]
    [hc : IsCechLiftConnection R B K M res D D₀ nabla h]
    (q : ℕ) (c : CechCochain M q) (σ : Fin (q + 3) → ι) :
    (-1 : ℤ) ^ (q + 1) •
        h (σ 0) (σ 1) (simplexSupport σ) (mem_simplexSupport σ 0) (mem_simplexSupport σ 1)
          (res (faceSupport_subset σ 0) (cechDiff res q c (σ ∘ (0 : Fin (q + 3)).succAbove))) -
      cechDiff res (q + 1)
        (fun τ ↦ (-1 : ℤ) ^ q •
          h (τ 0) (τ 1) (simplexSupport τ) (mem_simplexSupport τ 0) (mem_simplexSupport τ 1)
            (res (faceSupport_subset τ 0) (c (τ ∘ (0 : Fin (q + 2)).succAbove)))) σ = 0 := by
  let s := simplexSupport σ
  let f0 := faceSupport_subset σ 0
  let u0 := (faceSupport_subset (σ ∘ (0 : Fin (q + 3)).succAbove) 0).trans f0
  let x := res u0 (c ((σ ∘ (0 : Fin (q + 3)).succAbove) ∘ (0 : Fin (q + 2)).succAbove))
  let tailTerm (m : Fin (q + 1)) := (-1 : ℤ) ^ (q + 1 + (m.succ : ℕ)) •
    h (σ 0) (σ 1) s (mem_simplexSupport σ 0) (mem_simplexSupport σ 1)
      (res ((faceSupport_subset (σ ∘ (0 : Fin (q + 3)).succAbove) m.succ).trans f0)
        (c ((σ ∘ (0 : Fin (q + 3)).succAbove) ∘ m.succ.succAbove)))
  have hcomp_res : ∀ {t u : Finset ι} (htu : t ⊆ u) (hus : u ⊆ s) (y : M t),
      res hus (res htu y) = res (htu.trans hus) y := fun htu hus y ↦
    LinearMap.congr_fun (hr.res_comp htu hus) y
  have hLHS : (-1 : ℤ) ^ (q + 1) • h (σ 0) (σ 1) s (mem_simplexSupport σ 0) (mem_simplexSupport σ 1)
        (res f0 (cechDiff res q c (σ ∘ (0 : Fin (q + 3)).succAbove))) =
      (-1 : ℤ) ^ (q + 1) • h (σ 0) (σ 1) s (mem_simplexSupport σ 0) (mem_simplexSupport σ 1) x +
        ∑ m : Fin (q + 1), tailTerm m := by
    simp only [cechDiff_apply, map_sum, map_zsmul, Finset.smul_sum, smul_smul, ← pow_add,
      hcomp_res]
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, add_zero]; rfl
  have hRHS : cechDiff res (q + 1)
      (fun τ ↦ (-1 : ℤ) ^ q • h (τ 0) (τ 1) _ (mem_simplexSupport τ 0) (mem_simplexSupport τ 1)
        (res (faceSupport_subset τ 0) (c (τ ∘ (0 : Fin (q + 2)).succAbove)))) σ =
      (-1 : ℤ) ^ q • h (σ 1) (σ 2) s (mem_simplexSupport σ 1) (mem_simplexSupport σ 2) x +
      (-1 : ℤ) ^ (q + 1) • h (σ 0) (σ 2) s (mem_simplexSupport σ 0) (mem_simplexSupport σ 2) x +
      ∑ m : Fin (q + 1), tailTerm m := by
    simp only [cechDiff_apply, map_zsmul, smul_smul, ← pow_add]
    have hface1 : ((σ ∘ (Fin.succ (0 : Fin (q + 2))).succAbove) ∘ (0 : Fin (q + 2)).succAbove) =
        ((σ ∘ (0 : Fin (q + 3)).succAbove) ∘ (0 : Fin (q + 2)).succAbove) :=
      funext fun k ↦ by simp only [Function.comp_apply, Fin.succAbove_zero, Fin.succ_succAbove_succ]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ,
        res_comm_op2 hc.res_comm_homotopy f0 _ _
          (mem_simplexSupport σ 1) (mem_simplexSupport σ 2) (by simp) (by simp), hcomp_res,
        res_comm_op2 hc.res_comm_homotopy (faceSupport_subset σ (Fin.succ 0)) _ _
          (mem_simplexSupport σ 0) (mem_simplexSupport σ 2) (by simp) (by simp), hcomp_res,
        res_congr_cochain (res := res) c _ u0 hface1]
    have htail : ∑ m : Fin (q + 1), (-1 : ℤ) ^ (((m.succ.succ : Fin (q + 3)) : ℕ) + q) •
          res (faceSupport_subset σ m.succ.succ)
            (h _ _ _ (mem_simplexSupport _ 0) (mem_simplexSupport _ 1)
              (res (faceSupport_subset (σ ∘ m.succ.succ.succAbove) 0)
                (c ((σ ∘ m.succ.succ.succAbove) ∘ (0 : Fin (q + 2)).succAbove)))) =
        ∑ m : Fin (q + 1), tailTerm m := Finset.sum_congr rfl fun m _ ↦ by
      have hexp : ((m.succ.succ : Fin (q + 3)) : ℕ) + q = q + 1 + (m.succ : ℕ) := by simp; omega
      have hlt1 : (1 : Fin (q + 2)).castSucc < m.succ.succ := by change (1 : ℕ) < m.val + 2; omega
      have hfacem : ((σ ∘ m.succ.succ.succAbove) ∘ (0 : Fin (q + 2)).succAbove) =
          ((σ ∘ (0 : Fin (q + 3)).succAbove) ∘ m.succ.succAbove) :=
        funext fun k ↦ by
          simp only [Function.comp_apply, Fin.succAbove_zero, Fin.succ_succAbove_succ]
      rw [hexp, res_comm_op2 hc.res_comm_homotopy (faceSupport_subset σ m.succ.succ) _ _
            (mem_simplexSupport σ 0) (mem_simplexSupport σ 1) (by simp)
            (by simp [Fin.succAbove_of_castSucc_lt _ _ hlt1]), hcomp_res,
          res_congr_cochain (res := res) c _
            ((faceSupport_subset (σ ∘ (0 : Fin (q + 3)).succAbove) m.succ).trans f0) hfacem]
    rw [htail, Fin.val_zero, zero_add, Fin.val_succ, Fin.val_zero, zero_add, add_comm 1 q]; abel
  rw [hLHS, hRHS]
  have hcoc := LinearMap.congr_fun
    (hc.homotopy_cocycle (σ 0) (σ 1) (σ 2) s
      (mem_simplexSupport σ 0) (mem_simplexSupport σ 1) (mem_simplexSupport σ 2)) x
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.zero_apply] at hcoc
  have hsign : (-1 : ℤ) ^ q • h (σ 1) (σ 2) s (mem_simplexSupport σ 1) (mem_simplexSupport σ 2) x =
      -((-1 : ℤ) ^ (q + 1) • h (σ 1) (σ 2) s (mem_simplexSupport σ 1) (mem_simplexSupport σ 2) x) :=
    by rw [pow_succ, mul_neg_one, neg_zsmul, neg_neg]
  rw [hsign]
  calc
    (-1 : ℤ) ^ (q + 1) • h (σ 0) (σ 1) s _ _ x + _ -
        (-((-1 : ℤ) ^ (q + 1) • h (σ 1) (σ 2) s _ _ x) +
          (-1 : ℤ) ^ (q + 1) • h (σ 0) (σ 2) s _ _ x + _)
      = (-1 : ℤ) ^ (q + 1) •
          (h (σ 1) (σ 2) s _ _ x - h (σ 0) (σ 2) s _ _ x + h (σ 0) (σ 1) s _ _ x) := by
            rw [smul_add, smul_sub]; abel
    _ = 0 := by rw [hcoc, smul_zero]

/-- **Čech Gauss–Manin chain-map theorem (`thm:v5-Cech-GM`)**: `[∇^tot, 𝔻] = 0`. -/
theorem commute_cechConnection_cechTotalDiff [hr : IsCechRestriction B K M res]
    [hD : IsCechDifferential B K M res D] [hc : IsCechLiftConnection R B K M res D D₀ nabla h] :
    Commute (cechConnection res nabla h) (cechTotalDiff res D) := by
  rw [commute_iff_eq, ← sub_eq_zero]
  refine LinearMap.ext fun c ↦ ?_
  have hcommD : ∀ (α : ι) (s : Finset ι) (hα : α ∈ s) (x : M s),
      nabla α s hα (D s x) = D s (nabla α s hα x) := fun α s hα ↦
    LinearMap.congr_fun (hc.nabla_comm_D α s hα)
  funext p σ
  change cechConnection res nabla h (cechTotalDiff res D c) p σ -
    cechTotalDiff res D (cechConnection res nabla h c) p σ = 0
  cases p with
  | zero =>
    rw [cechConnection_zero_apply, cechTotalDiff_zero_apply, cechTotalDiff_zero_apply,
      cechConnection_zero_apply, hcommD, sub_self]
  | succ p =>
    let s := simplexSupport σ
    let x := res (faceSupport_subset σ 0) (c p (σ ∘ (0 : Fin (p + 2)).succAbove))
    have hDhom := LinearMap.congr_fun
      (hc.homotopy_eq_sub (σ 0) (σ 1) s (mem_simplexSupport σ 0) (mem_simplexSupport σ 1)) x
    simp only [LinearMap.add_apply, LinearMap.sub_apply, _root_.mul_apply_eq_comp] at hDhom
    have hN0_cech := cechN0_cechDiff_sub (hc := hc) p (c p) σ
    simp only [LinearMap.sub_apply] at hN0_cech
    have hresD := LinearMap.congr_fun (hD.res_comm_D (faceSupport_subset σ 0))
      (c p (σ ∘ (0 : Fin (p + 2)).succAbove))
    simp only [LinearMap.comp_apply] at hresD
    have hsign_even : (-1 : ℤ) ^ p * (-1 : ℤ) ^ p = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hsign_odd : (-1 : ℤ) ^ (p + 1) * (-1 : ℤ) ^ p = -1 := by
      rw [pow_succ, mul_assoc, mul_comm (-1 : ℤ), ← mul_assoc, hsign_even, one_mul]
    cases p with
    | zero =>
      rw [cechConnection_succ_apply, cechTotalDiff_succ_apply, cechTotalDiff_zero_apply,
        cechTotalDiff_succ_apply, cechConnection_succ_apply]
      have hcech0 : cechConnection res nabla h c 0 =
          fun τ ↦ nabla (τ 0) (simplexSupport τ) (mem_simplexSupport τ 0) (c 0 τ) :=
        funext fun τ ↦ cechConnection_zero_apply res nabla h c τ
      rw [hcech0, pow_zero, one_zsmul, one_zsmul, pow_one, neg_one_zsmul, neg_one_zsmul,
        map_add, map_neg, hcommD, hresD, map_add]
      have h_alg : ∀ a b d e f : M s,
          (a + -b + d) - (e + -(b + f)) = (a - e) + (f + d) := fun _ _ _ _ _ ↦ by abel
      rw [h_alg, hN0_cech, hDhom]; abel
    | succ q =>
      have hN1_cech := cechN1_cechDiff_sub (hr := hr) (hc := hc) q (c q) σ
      have hsplit_conn : cechConnection res nabla h c (q + 1) =
          (fun τ ↦ nabla (τ 0) (simplexSupport τ) (mem_simplexSupport τ 0) (c (q + 1) τ)) +
          (fun τ ↦ (-1 : ℤ) ^ q • h (τ 0) (τ 1) _ (mem_simplexSupport τ 0) (mem_simplexSupport τ 1)
            (res (faceSupport_subset τ 0) (c q (τ ∘ (0 : Fin (q + 2)).succAbove)))) :=
        funext fun _ ↦ rfl
      have hcech_split : cechDiff res (q + 1) (cechConnection res nabla h c (q + 1)) σ =
          cechDiff res (q + 1) (fun τ ↦ nabla (τ 0) _ (mem_simplexSupport τ 0) (c (q + 1) τ)) σ +
          cechDiff res (q + 1) (fun τ ↦ (-1 : ℤ) ^ q •
            h (τ 0) (τ 1) _ (mem_simplexSupport τ 0) (mem_simplexSupport τ 1)
              (res (faceSupport_subset τ 0) (c q (τ ∘ (0 : Fin (q + 2)).succAbove)))) σ := by
        rw [hsplit_conn, map_add, Pi.add_apply]
      rw [cechConnection_succ_apply, cechTotalDiff_succ_apply, cechTotalDiff_succ_apply,
        cechTotalDiff_succ_apply, hcech_split, cechConnection_succ_apply]
      simp only [map_add, map_zsmul, hcommD, hresD, smul_add, smul_smul, hsign_even, hsign_odd,
        one_zsmul, neg_one_zsmul]
      have h_alg : ∀ a b d e f g k : M s,
          (a + b + (d + e)) - (f + g + (b + -k)) = (a - f) + (k + e) + (d - g) :=
        fun _ _ _ _ _ _ _ ↦ by abel
      rw [h_alg, hN0_cech, hDhom, hN1_cech]; abel

/-- **Lift-independence chain homotopy (`eq:v5-Cech-independence`)**:
`∇'^tot - ∇^tot = 𝔻 ∘ J + J ∘ 𝔻`. -/
theorem cechConnection_sub_eq_homotopy
    {nabla' nabla : ∀ (α : ι) (s : Finset ι), α ∈ s → Module.End K (M s)}
    {h' h : ∀ (α β : ι) (s : Finset ι), α ∈ s → β ∈ s → Module.End K (M s)}
    {eta : ∀ (α : ι) (s : Finset ι), α ∈ s → Module.End K (M s)}
    (hres : ∀ (α : ι) {s t : Finset ι} (hα : α ∈ s) (hst : s ⊆ t),
      res hst ∘ₗ eta α s hα = eta α t (hst hα) ∘ₗ res hst)
    (hD_eta : ∀ (α : ι) (s : Finset ι) (hα : α ∈ s),
      D s * eta α s hα + eta α s hα * D s = nabla' α s hα - nabla α s hα)
    (hh_eta : ∀ (α β : ι) (s : Finset ι) (hα : α ∈ s) (hβ : β ∈ s),
      h' α β s hα hβ - h α β s hα hβ = eta β s hβ - eta α s hα) :
    cechConnection res nabla' h' - cechConnection res nabla h =
      cechTotalDiff res D * cechLiftHomotopy eta + cechLiftHomotopy eta * cechTotalDiff res D := by
  refine LinearMap.ext fun c ↦ ?_
  funext p σ
  change cechConnection res nabla' h' c p σ - cechConnection res nabla h c p σ =
    cechTotalDiff res D (cechLiftHomotopy eta c) p σ +
      cechLiftHomotopy eta (cechTotalDiff res D c) p σ
  cases p with
  | zero =>
    have hD0 := LinearMap.congr_fun
      (hD_eta (σ 0) (simplexSupport σ) (mem_simplexSupport σ 0)) (c 0 σ)
    simp only [LinearMap.add_apply, LinearMap.sub_apply, _root_.mul_apply_eq_comp] at hD0
    rw [cechConnection_zero_apply, cechConnection_zero_apply, cechTotalDiff_zero_apply,
      cechLiftHomotopy_apply, cechLiftHomotopy_apply, cechTotalDiff_zero_apply, pow_zero,
      one_zsmul, one_zsmul]
    exact hD0.symm
  | succ p =>
    let s := simplexSupport σ
    let x := res (faceSupport_subset σ 0) (c p (σ ∘ (0 : Fin (p + 2)).succAbove))
    have hD1 := LinearMap.congr_fun (hD_eta (σ 0) s (mem_simplexSupport σ 0)) (c (p + 1) σ)
    simp only [LinearMap.add_apply, LinearMap.sub_apply, _root_.mul_apply_eq_comp] at hD1
    have hsign_even : (-1 : ℤ) ^ (p + 1) * (-1 : ℤ) ^ (p + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hcech_eta : cechDiff res p (cechLiftHomotopy eta c p) σ +
        (-1 : ℤ) ^ (p + 1) • eta (σ 0) s (mem_simplexSupport σ 0) (cechDiff res p (c p) σ) =
        (-1 : ℤ) ^ p •
          (eta (σ 1) s (mem_simplexSupport σ 1) x - eta (σ 0) s (mem_simplexSupport σ 0) x) := by
      simp only [cechDiff_apply, cechLiftHomotopy_apply, map_sum, Finset.smul_sum,
        ← Finset.sum_add_distrib]
      rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun k _ ↦ by
          rw [map_zsmul, map_zsmul,
            res_comm_op1 hres (faceSupport_subset σ k.succ) _ (mem_simplexSupport σ 0) (by simp),
            smul_smul, smul_smul, ← add_smul, mul_comm ((-1 : ℤ) ^ (p + 1)), ← mul_add,
            pow_succ (-1 : ℤ) p]; simp,
        add_zero, map_zsmul, map_zsmul,
        res_comm_op1 hres (faceSupport_subset σ 0) _ (mem_simplexSupport σ 1) (by simp)]
      simp only [Fin.val_zero, pow_zero, one_zsmul, pow_succ (-1 : ℤ) p, mul_neg_one, neg_zsmul,
        smul_sub]; abel
    have hh0 := LinearMap.congr_fun
      (hh_eta (σ 0) (σ 1) s (mem_simplexSupport σ 0) (mem_simplexSupport σ 1)) x
    simp only [LinearMap.sub_apply] at hh0
    rw [cechConnection_succ_apply, cechConnection_succ_apply, cechTotalDiff_succ_apply,
      cechLiftHomotopy_apply, cechLiftHomotopy_apply, cechTotalDiff_succ_apply]
    simp only [map_add, map_zsmul, smul_add, smul_smul, hsign_even, one_zsmul]
    have h_alg : ∀ a b d e : M s, (a + (-1 : ℤ) ^ p • b) - (d + (-1 : ℤ) ^ p • e) =
        (a - d) + (-1 : ℤ) ^ p • (b - e) := fun _ _ _ _ ↦ by rw [smul_sub]; abel
    rw [h_alg, ← hD1, hh0, ← hcech_eta]; abel

/-- Induced `K`-linear Gauss–Manin connection on Čech total cohomology `ker 𝔻 / im 𝔻`. -/
def cechCohomologyConnection [hr : IsCechRestriction B K M res]
    [hD : IsCechDifferential B K M res D] [hc : IsCechLiftConnection R B K M res D D₀ nabla h] :
    Module.End K (CechTotalCohomology res D) :=
  Submodule.mapQ _ _
    ((cechConnection res nabla h).restrict fun c hker ↦ by
      rw [LinearMap.mem_ker] at hker ⊢
      have hcomm := LinearMap.congr_fun
        (commute_cechConnection_cechTotalDiff (hr := hr) (hD := hD) (hc := hc)) c
      simp only [_root_.mul_apply_eq_comp] at hcomm
      rw [← hcomm, hker, map_zero])
    (fun ⟨c, _⟩ ⟨x, hx⟩ ↦ ⟨cechConnection res nabla h x, by
      have hcomm := LinearMap.congr_fun
        (commute_cechConnection_cechTotalDiff (hr := hr) (hD := hD) (hc := hc)) x
      simp only [_root_.mul_apply_eq_comp] at hcomm
      have hxc : cechTotalDiff res D x = c := hx
      change cechTotalDiff res D (cechConnection res nabla h x) = cechConnection res nabla h c
      rw [← hcomm, hxc]⟩)
@[simp]
theorem cechCohomologyConnection_mk [hr : IsCechRestriction B K M res]
    [hD : IsCechDifferential B K M res D] [hc : IsCechLiftConnection R B K M res D D₀ nabla h]
    (c : LinearMap.ker (cechTotalDiff res D)) :
    cechCohomologyConnection (R := R) (B := B) (K := K) (res := res) (D := D)
        (D₀ := D₀) (nabla := nabla) (h := h) (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk
        ⟨cechConnection res nabla h c.1, by
          have hcomm := LinearMap.congr_fun
            (commute_cechConnection_cechTotalDiff (hr := hr) (hD := hD) (hc := hc)) c.1
          simp only [_root_.mul_apply_eq_comp] at hcomm
          rw [LinearMap.mem_ker, ← hcomm, LinearMap.mem_ker.mp c.2, map_zero]⟩ := rfl

/-- **Lift independence on cohomology**: homotopic lift families induce the same operator on
`CechTotalCohomology res D`. -/
theorem cechCohomologyConnection_eq_of_homotopy
    [hr : IsCechRestriction B K M res] [hD : IsCechDifferential B K M res D]
    {nabla' nabla : ∀ (α : ι) (s : Finset ι), α ∈ s → Module.End K (M s)}
    {h' h : ∀ (α β : ι) (s : Finset ι), α ∈ s → β ∈ s → Module.End K (M s)}
    [hc' : IsCechLiftConnection R B K M res D D₀ nabla' h']
    [hc : IsCechLiftConnection R B K M res D D₀ nabla h]
    {eta : ∀ (α : ι) (s : Finset ι), α ∈ s → Module.End K (M s)}
    (hres : ∀ (α : ι) {s t : Finset ι} (hα : α ∈ s) (hst : s ⊆ t),
      res hst ∘ₗ eta α s hα = eta α t (hst hα) ∘ₗ res hst)
    (hD_eta : ∀ (α : ι) (s : Finset ι) (hα : α ∈ s),
      D s * eta α s hα + eta α s hα * D s = nabla' α s hα - nabla α s hα)
    (hh_eta : ∀ (α β : ι) (s : Finset ι) (hα : α ∈ s) (hβ : β ∈ s),
      h' α β s hα hβ - h α β s hα hβ = eta β s hβ - eta α s hα) :
    cechCohomologyConnection (R := R) (B := B) (K := K) (res := res) (D := D)
        (D₀ := D₀) (nabla := nabla') (h := h') =
      cechCohomologyConnection (R := R) (B := B) (K := K) (res := res) (D := D)
        (D₀ := D₀) (nabla := nabla) (h := h) := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [cechCohomologyConnection_mk, cechCohomologyConnection_mk, Submodule.Quotient.eq]
  refine ⟨cechLiftHomotopy eta c.1, ?_⟩
  have hhom := LinearMap.congr_fun
    (cechConnection_sub_eq_homotopy (res := res) (D := D) hres hD_eta hh_eta) c.1
  simp only [LinearMap.sub_apply, LinearMap.add_apply, _root_.mul_apply_eq_comp,
    LinearMap.mem_ker.mp c.2, map_zero, add_zero] at hhom
  exact hhom.symm
end CechGMTheorems
end CechTotalComplex

section OneDimCurvatureAndBridge
attribute [local instance 100] LieRing.ofAssociativeRing
/-- **One-dimensional zero-curvature identity**: `[a • L, b • L] = (a * D₀ b - b * D₀ a) • L`. -/
theorem lie_smul_leibniz_eq {R B E : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [AddCommGroup E] [Module R E] [Module B E] [IsScalarTower R B E]
    (D₀ : Derivation R B B) (L : Module.End R E)
    (hleib : ∀ (b : B) (e : E), L (b • e) = D₀ b • e + b • L e) (a b : B) :
    ⁅(LinearMap.lsmul B E a).restrictScalars R * L,
      (LinearMap.lsmul B E b).restrictScalars R * L⁆ =
      (LinearMap.lsmul B E (a * D₀ b - b * D₀ a)).restrictScalars R * L :=
  LinearMap.ext fun e ↦ by
    simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
      LinearMap.restrictScalars_apply, LinearMap.lsmul_apply, hleib, smul_add, smul_smul, sub_smul]
    rw [mul_comm a b]; abel

/-- Any `R`-linear Leibniz operator `L` over `Polynomial.derivative'` on an `R[X]`-module `E`
upgrades canonically to an algebraic `ModuleConnection R R[X] E`. -/
noncomputable def singleDerivConnection {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    [Module R[X] E] [IsScalarTower R R[X] E] (L : Module.End R E)
    (hleib : ∀ (p : R[X]) (e : E), L (p • e) = p.derivative • e + p • L e) :
    ModuleConnection R R[X] E where
  toLinearMap := {
    toFun D := (LinearMap.lsmul R[X] E (D Polynomial.X)).restrictScalars R * L
    map_add' _ _ := LinearMap.ext fun _ ↦ by
      simp only [add_apply, LinearMap.add_apply, _root_.mul_apply_eq_comp,
        LinearMap.restrictScalars_apply, LinearMap.lsmul_apply, add_smul]
    map_smul' _ _ := LinearMap.ext fun _ ↦ by
      simp only [smul_apply, LinearMap.smul_apply, _root_.mul_apply_eq_comp,
        LinearMap.restrictScalars_apply, LinearMap.lsmul_apply, RingHom.id_apply, smul_assoc] }
  map_smul_left' _ _ _ := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, _root_.mul_apply_eq_comp,
      LinearMap.restrictScalars_apply, LinearMap.lsmul_apply, smul_apply, smul_eq_mul, mul_smul]
  leibniz' D p _ := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, _root_.mul_apply_eq_comp,
      LinearMap.restrictScalars_apply, LinearMap.lsmul_apply, Derivation.bracket_eq_fun,
      hleib, smul_add, smul_smul, poly_derivation_apply D p, mul_comm (D Polynomial.X)]
@[simp, grind =]
theorem singleDerivConnection_apply {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    [Module R[X] E] [IsScalarTower R R[X] E] (L : Module.End R E)
    (hleib : ∀ (p : R[X]) (e : E), L (p • e) = p.derivative • e + p • L e)
    (D : Derivation R R[X] R[X]) (e : E) :
    singleDerivConnection L hleib D e = D Polynomial.X • L e := rfl

/-- **One-dimensional flatness**: every `singleDerivConnection` over `R[X]` is integrable (flat). -/
theorem isIntegrable_singleDerivConnection {R E : Type*} [CommRing R] [AddCommGroup E]
    [Module R E] [Module R[X] E] [IsScalarTower R R[X] E] (L : Module.End R E)
    (hleib : ∀ (p : R[X]) (e : E), L (p • e) = p.derivative • e + p • L e) :
    (singleDerivConnection L hleib).IsIntegrable := fun D₁ D₂ ↦ LinearMap.ext fun e ↦ by
  have hlieX : ⁅D₁, D₂⁆ Polynomial.X =
      D₁ Polynomial.X * (D₂ Polynomial.X).derivative -
        D₂ Polynomial.X * (D₁ Polynomial.X).derivative := by
    rw [Derivation.commutator_apply, poly_derivation_apply D₁ (D₂ Polynomial.X),
      poly_derivation_apply D₂ (D₁ Polynomial.X)]; ring
  have hcurv := LinearMap.congr_fun
    (lie_smul_leibniz_eq (R := R) (B := R[X]) (E := E)
      Polynomial.derivative' L hleib (D₁ Polynomial.X) (D₂ Polynomial.X)) e
  simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
    LinearMap.restrictScalars_apply, LinearMap.lsmul_apply, Polynomial.derivative'_apply] at hcurv
  simpa only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
    singleDerivConnection_apply, hlieX] using hcurv.symm

/-- Local derivation lifts `v : ι → Derivation R A A` in a relative Cartan calculus define an
`IsCechLiftConnection` with `h_{αβ} = u⁻¹ • ι_{v_β - v_α}`. -/
theorem isCechLiftConnection_of_cartanCalculus {ι R B A K Ω : Type*}
    [CommRing R] [CommRing B] [Algebra R B] [CommRing A] [Algebra R A] [Algebra B A]
    [IsScalarTower R B A] [CommRing K] [AddCommGroup Ω]
    [Module B Ω] [Module A Ω] [Module K Ω] [IsScalarTower B A Ω] [SMulCommClass K A Ω]
    {d : Module.End K Ω} {lieDeriv : Derivation R A A → Module.End K Ω}
    {interior : Derivation B A A → Module.End K Ω}
    [hc : IsCartanCalculus R B A K Ω d lieDeriv interior] (u : Kˣ) (F : A)
    {D₀ : Derivation R B B} (v : ι → Derivation R A A)
    (hv : ∀ α : ι, IsDerivationLift B D₀ (v α)) :
    IsCechLiftConnection R B K (fun _ : Finset ι ↦ Ω) (fun _ ↦ LinearMap.id)
      (fun _ ↦ twistedDiff u d F) D₀
      (fun α _ _ ↦ liftConnection u lieDeriv F (v α))
      (fun α β _ _ _ ↦ ((u⁻¹ : Kˣ) : K) • interior (verticalDiff B (hv β) (hv α))) where
  nabla_smul_base α _ _ b ω := liftConnection_smul_base (hc := hc) u F (hv α) b ω
  res_comm_nabla _ {_ _} _ _ := rfl
  nabla_comm_D α _ _ := commute_liftConnection_twistedDiff (hc := hc) u F (hv α)
  homotopy_smul_base _ _ _ _ _ b ω := by
    simp only [LinearMap.smul_apply]
    rw [← algebraMap_smul A b ω, hc.interior_smul, smul_comm ((u⁻¹ : Kˣ) : K), algebraMap_smul]
  res_comm_homotopy _ _ {_ _} _ _ _ := rfl
  homotopy_eq_sub α β _ _ _ := (liftConnection_sub_eq_homotopy (hc := hc) u F (hv β) (hv α)).symm
  homotopy_cocycle α β γ _ _ _ _ := by
    have hsum : verticalDiff B (hv γ) (hv β) - verticalDiff B (hv γ) (hv α) +
        verticalDiff B (hv β) (hv α) = 0 :=
      Derivation.ext fun _ ↦ by
        simp only [add_apply, sub_apply, verticalDiff_apply, zero_apply]; abel
    have hi0 : interior (0 : Derivation B A A) = 0 := by simpa using interior_sub (hc := hc) 0 0
    rw [← smul_sub, ← smul_add, ← interior_sub (hc := hc), ← hc.interior_add, hsum, hi0, smul_zero]

/-- Negative `[Nontrivial]` Čech witness: non-cocycle homotopies (`h_{αβ} = id` on `Fin 3`) break
`[∇^tot, 𝔻] = 0`. -/
theorem not_commute_cechConnection_of_noncocycle {K : Type*} [CommRing K] [Nontrivial K] :
    ¬ Commute
        (cechConnection (ι := Fin 3) (M := fun _ ↦ K) (fun _ ↦ LinearMap.id)
          (fun _ _ _ ↦ (0 : Module.End K K)) (fun _ _ _ _ _ ↦ LinearMap.id))
        (cechTotalDiff (ι := Fin 3) (M := fun _ ↦ K) (fun _ ↦ LinearMap.id)
          (fun _ ↦ (0 : Module.End K K))) := fun hcomm ↦ by
  let c : CechTotal (fun _ : Finset (Fin 3) ↦ K) := fun p _ ↦ if p = 0 then 1 else 0
  have hev := congrFun (congrFun (LinearMap.congr_fun hcomm c) 2) (fun i : Fin 3 ↦ i)
  have hc0 : ∀ τ : Fin 1 → Fin 3, c 0 τ = 1 := fun _ ↦ rfl
  simp only [_root_.mul_apply_eq_comp, cechConnection_succ_apply, cechTotalDiff_succ_apply,
    cechDiff_apply, LinearMap.zero_apply, LinearMap.id_apply, smul_zero, add_zero, zero_add,
    hc0] at hev
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero] at hev
  simp only [Fin.val_zero, Fin.val_succ, zero_add, pow_zero, pow_one,
    show (-1 : ℤ) ^ (1 + 1) = 1 from rfl, one_zsmul, neg_one_zsmul, add_zero] at hev
  rw [add_neg_cancel, neg_zero, add_neg_cancel_left] at hev
  exact zero_ne_one hev
end OneDimCurvatureAndBridge

/-! ### 4. Primitive-Extraction Gluing and Extracted Connection -/

section PrimitiveExtraction
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
/-- An element `g : M` of an `A`-module is *primitive* if `∃ κ : M →ₗ[A] A, κ g = 1`. -/
def IsPrimitiveElement (g : M) : Prop := ∃ κ : M →ₗ[A] A, κ g = 1
theorem isPrimitiveElement_def (g : M) :
    IsPrimitiveElement (A := A) g = (∃ κ : M →ₗ[A] A, κ g = 1) := rfl
@[grind =]
theorem isPrimitiveElement_iff (g : M) :
    IsPrimitiveElement (A := A) g ↔ ∃ κ : M →ₗ[A] A, κ g = 1 := Iff.rfl

/-- Coordinate characterization of primitivity on `ι → A`: `∃ c : ι → A, ∑ a, c a * b a = 1`. -/
@[grind =]
theorem isPrimitiveElement_pi_iff {ι : Type*} [Fintype ι] (b : ι → A) :
    IsPrimitiveElement (A := A) b ↔ ∃ c : ι → A, ∑ a : ι, c a * b a = 1 := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨κ, hκ⟩
    refine ⟨fun a ↦ κ (Pi.single a 1), ?_⟩
    have hb : b = ∑ a : ι, b a • Pi.single a (1 : A) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    calc
      ∑ a : ι, κ (Pi.single a 1) * b a
        = ∑ a : ι, b a * κ (Pi.single a 1) := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = κ (∑ a : ι, b a • Pi.single a 1) := by
            rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul]
      _ = 1 := by rw [← hb, hκ]
  · rintro ⟨c, hc⟩
    exact ⟨{
      toFun := fun x ↦ ∑ a : ι, c a * x a
      map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }, hc⟩

/-- **Primitive gluing uniqueness**: if `g` is primitive and `(f₁ - f₂) • g = 0`, then `f₁ = f₂`. -/
theorem eq_of_sub_smul_eq_zero_of_isPrimitive {g : M} (hg : IsPrimitiveElement (A := A) g)
    {f₁ f₂ : A} (h : (f₁ - f₂) • g = 0) : f₁ = f₂ := by
  rcases hg with ⟨κ, hκ⟩
  rw [← sub_eq_zero]
  simpa only [map_smul, map_zero, hκ, smul_eq_mul, mul_one] using congrArg κ h

/-- Coordinate gluing uniqueness: if `∑ c_a b_a = 1` and `(f₁ - f₂) * b_a = 0`, then `f₁ = f₂`. -/
theorem eq_of_sub_mul_eq_zero_of_exists_sum_mul_eq_one {ι : Type*} [Fintype ι]
    {b : ι → A} (hb : ∃ c : ι → A, ∑ a : ι, c a * b a = 1) {f₁ f₂ : A}
    (h : ∀ a : ι, (f₁ - f₂) * b a = 0) : f₁ = f₂ :=
  eq_of_sub_smul_eq_zero_of_isPrimitive ((isPrimitiveElement_pi_iff b).mpr hb) (funext h)

/-- If `κ g = 1` and `ν = F • g`, then `κ ν = F`. -/
theorem extraction_eq {g ν : M} {F : A} {κ : M →ₗ[A] A} (hκ : κ g = 1) (hν : ν = F • g) :
    κ ν = F := by rw [hν, map_smul, hκ, smul_eq_mul, mul_one]

/-- Positive `[Nontrivial]` witness: `![1, a] : Fin 2 → A` is primitive for every `a : A`. -/
theorem isPrimitiveElement_pair_one (a : A) :
    IsPrimitiveElement (A := A) (![1, a] : Fin 2 → A) :=
  (isPrimitiveElement_pi_iff _).mpr ⟨![1, 0], by simp [Fin.sum_univ_two]⟩

/-- Negative `[Nontrivial]` witness: `0 : M` is not primitive over any nontrivial ring `A`. -/
theorem not_isPrimitiveElement_zero [Nontrivial A] : ¬ IsPrimitiveElement (A := A) (0 : M) := by
  rintro ⟨κ, hκ⟩; rw [map_zero] at hκ; exact zero_ne_one hκ

variable {R : Type*} [CommRing R] [Algebra R A] [Module R M]
/-- **Derivative extraction identity**: `κ (dM ν) - F * κ (dM g) = v F`. -/
theorem extraction_deriv_eq {v : Derivation R A A} {dM : Module.End R M}
    (hleib : ∀ (a : A) (m : M), dM (a • m) = v a • m + a • dM m)
    {g ν : M} {F : A} {κ : M →ₗ[A] A} (hκ : κ g = 1) (hν : ν = F • g) :
    κ (dM ν) - F * κ (dM g) = v F := by
  rw [hν, hleib, map_add, map_smul, map_smul, hκ, smul_eq_mul, smul_eq_mul, mul_one,
    add_sub_cancel_right]

/-- **Independence of `κ`** for the extracted derivative `κ (dM ν) - F * κ (dM g)`. -/
theorem extraction_deriv_independent {v : Derivation R A A} {dM : Module.End R M}
    (hleib : ∀ (a : A) (m : M), dM (a • m) = v a • m + a • dM m)
    {g ν : M} {F : A} {κ κ' : M →ₗ[A] A} (hκ : κ g = 1) (hκ' : κ' g = 1) (hν : ν = F • g) :
    κ (dM ν) - F * κ (dM g) = κ' (dM ν) - F * κ' (dM g) := by
  rw [extraction_deriv_eq hleib hκ hν, extraction_deriv_eq hleib hκ' hν]

variable {K Ω : Type*} [CommRing K] [AddCommGroup Ω] [Module A Ω] [Module K Ω]
  [SMulCommClass K A Ω]

/-- Primitive-extraction connection operator `ℒ_v - u⁻¹ (κ(dM ν) - κ(ν) κ(dM g)) • 1` on `Ω`. -/
def extractedConnection (u : Kˣ) (lieDeriv : Derivation R A A → Module.End K Ω)
    (v : Derivation R A A) (dM : Module.End R M) (κ : M →ₗ[A] A) (ν g : M) : Module.End K Ω :=
  lieDeriv v - ((u⁻¹ : Kˣ) : K) • smulEnd K Ω (κ (dM ν) - κ ν * κ (dM g))
theorem extractedConnection_def (u : Kˣ) (lieDeriv : Derivation R A A → Module.End K Ω)
    (v : Derivation R A A) (dM : Module.End R M) (κ : M →ₗ[A] A) (ν g : M) :
    extractedConnection u lieDeriv v dM κ ν g =
      lieDeriv v - ((u⁻¹ : Kˣ) : K) • smulEnd K Ω (κ (dM ν) - κ ν * κ (dM g)) := rfl
@[simp, grind =]
theorem extractedConnection_apply (u : Kˣ) (lieDeriv : Derivation R A A → Module.End K Ω)
    (v : Derivation R A A) (dM : Module.End R M) (κ : M →ₗ[A] A) (ν g : M) (ω : Ω) :
    extractedConnection u lieDeriv v dM κ ν g ω =
      lieDeriv v ω - ((u⁻¹ : Kˣ) : K) • ((κ (dM ν) - κ ν * κ (dM g)) • ω) := rfl

/-- When `ν = F • g` and `κ g = 1`, `extractedConnection` equals `liftConnection` for `F`. -/
theorem extractedConnection_eq_liftConnection (u : Kˣ)
    (lieDeriv : Derivation R A A → Module.End K Ω) {v : Derivation R A A} {dM : Module.End R M}
    (hleib : ∀ (a : A) (m : M), dM (a • m) = v a • m + a • dM m)
    {g ν : M} {F : A} {κ : M →ₗ[A] A} (hκ : κ g = 1) (hν : ν = F • g) :
    extractedConnection u lieDeriv v dM κ ν g = liftConnection u lieDeriv F v := by
  rw [extractedConnection_def, extraction_eq hκ hν, extraction_deriv_eq hleib hκ hν,
    liftConnection_def]

/-- **Independence of `κ` for the extracted connection (`cor:v5-product-GM`)**. -/
theorem extractedConnection_independent (u : Kˣ) (lieDeriv : Derivation R A A → Module.End K Ω)
    {v : Derivation R A A} {dM : Module.End R M}
    (hleib : ∀ (a : A) (m : M), dM (a • m) = v a • m + a • dM m)
    {g ν : M} {F : A} {κ κ' : M →ₗ[A] A} (hκ : κ g = 1) (hκ' : κ' g = 1) (hν : ν = F • g) :
    extractedConnection u lieDeriv v dM κ ν g = extractedConnection u lieDeriv v dM κ' ν g := by
  rw [extractedConnection_eq_liftConnection u lieDeriv hleib hκ hν,
    extractedConnection_eq_liftConnection u lieDeriv hleib hκ' hν]

variable {B : Type*} [CommRing B] [Algebra R B] [Algebra B A] [IsScalarTower R B A]
  [Module B Ω] [IsScalarTower B A Ω] {d : Module.End K Ω}
  {lieDeriv : Derivation R A A → Module.End K Ω} {interior : Derivation B A A → Module.End K Ω}

/-- **Chain-map property of the extracted connection (`cor:v5-product-GM`)**. -/
theorem commute_extractedConnection_twistedDiff
    [hc : IsCartanCalculus R B A K Ω d lieDeriv interior]
    (u : Kˣ) {D₀ : Derivation R B B} {v : Derivation R A A} (hv : IsDerivationLift B D₀ v)
    {dM : Module.End R M} (hleib : ∀ (a : A) (m : M), dM (a • m) = v a • m + a • dM m)
    {g ν : M} {F : A} {κ : M →ₗ[A] A} (hκ : κ g = 1) (hν : ν = F • g) :
    Commute (extractedConnection u lieDeriv v dM κ ν g) (twistedDiff u d F) := by
  rw [extractedConnection_eq_liftConnection u lieDeriv hleib hκ hν]
  exact commute_liftConnection_twistedDiff (hc := hc) u F hv

/-- **Zero curvature of commuting extracted connections (`cor:v5-product-GM`)**. -/
theorem lie_extractedConnection_eq_zero [hc : IsCartanCalculus R B A K Ω d lieDeriv interior]
    (u : Kˣ) {D₁ D₂ : Derivation R B B} {v₁ v₂ : Derivation R A A}
    (hv₁ : IsDerivationLift B D₁ v₁) (hv₂ : IsDerivationLift B D₂ v₂) (hlie : ⁅v₁, v₂⁆ = 0)
    {dM₁ dM₂ : Module.End R M}
    (hleib₁ : ∀ (a : A) (m : M), dM₁ (a • m) = v₁ a • m + a • dM₁ m)
    (hleib₂ : ∀ (a : A) (m : M), dM₂ (a • m) = v₂ a • m + a • dM₂ m)
    {g ν : M} {F : A} {κ₁ κ₂ : M →ₗ[A] A} (hκ₁ : κ₁ g = 1) (hκ₂ : κ₂ g = 1) (hν : ν = F • g) :
    ⁅extractedConnection u lieDeriv v₁ dM₁ κ₁ ν g,
      extractedConnection u lieDeriv v₂ dM₂ κ₂ ν g⁆ = 0 := by
  rw [extractedConnection_eq_liftConnection u lieDeriv hleib₁ hκ₁ hν,
    extractedConnection_eq_liftConnection u lieDeriv hleib₂ hκ₂ hν]
  exact lie_liftConnection_eq_zero_of_lie_eq_zero (hc := hc) u F hv₁ hv₂ hlie
end PrimitiveExtraction
end AlgebraicGeometry
