module

public import PaperLib.RingTheory.IntegralClosure.Seminormal
public import Mathlib.RingTheory.LocalRing.Pullback
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.RingTheory.Node.Conductor

/-!
# Milnor Unit Patching, Mayer--Vietoris Picard Descent, and Pinched Nodal Tori

For a fiber-product ring $A = A_1 \times_C A_2$ (`RingHom.pullback f g`) along commutative ring
homomorphisms $f : A_1 \to C$ and $g : A_2 \to C$ with $g$ surjective, this module develops Milnor
unit patching of invertible modules, the Mayer--Vietoris Picard connecting homomorphism, and the
contrast between the local Picard triviality of a split node and the multiplicative $\mathbb{G}_m$
Picard torus of a self-pinched nodal curve.

## Main declarations

- `CommRing.Pic.mapRingEquiv`, `CommRing.Pic.subsingleton_prod`: Picard equivalences and products.
- `RingHom.milnorPatchedModule`, `RingHom.milnorPatchedModuleOneEquiv`, `RingHom.milnorPatchedMul`,
  `RingHom.milnorPatchedMulEquiv`, `RingHom.milnorPatchedModule_invertible`,
  `RingHom.milnorPicConnectingHom`: Milnor unit patching modules and connecting homomorphism.
- `RingHom.milnorPatchedFstEquiv`, `RingHom.milnorPatchedSndEquiv`,
  `RingHom.milnorPicConnectingHom_eq_one_iff`, `RingHom.ker_milnorPicConnectingHom`,
  `RingHom.exists_milnorPatchedModule_equiv_of_free_baseChange`,
  `RingHom.range_milnorPicConnectingHom`, `RingHom.milnorPicQuotEquivKer`,
  `RingHom.milnorPicQuotEquivOfSubsingleton`: base-change trivializations and Mayer--Vietoris
  exactness.
- `NodeAlgebra.pullbackAlgEquiv`, `NodeAlgebra.units_map_branchValues_surjective`,
  `NodeAlgebra.milnorPicConnectingHom_eq_one`, `NodeAlgebra.subsingleton_pic`,
  `NodeAlgebra.subsingleton_pic_rat`: split-node Milnor presentation and Picard triviality.
- `Polynomial.evalZeroOne`, `Polynomial.evalZeroOne_surjective`,
  `Polynomial.pinchedNodalPullbackAlgEquiv`, `Polynomial.pinchedNodalTorusHom`,
  `Polynomial.pinchedNodalTorusHom_injective`, `Polynomial.range_pinchedNodalTorusHom`,
  `Polynomial.pinchedNodalPicEquivUnits`, `Polynomial.pinchedNodalTorusHom_rat_two_ne_one`,
  `Polynomial.nontrivial_pic_pinchedNodalSubalgebra_rat`: self-pinched nodal Milnor presentation,
  multiplicative Picard torus, and $\mathbb{Q}$-separation witnesses.
-/

public section

open Polynomial
open scoped TensorProduct

/-! ### Milnor unit patching modules and Mayer--Vietoris exactness -/

namespace RingHom

section MilnorPatching

variable {A₁ A₂ C : Type*} [CommRing A₁] [CommRing A₂] [CommRing C]

/-- For commutative ring homomorphisms `f : A₁ →+* C` and `g : A₂ →+* C` and a unit `u : Cˣ`, the
Milnor patched module `M(f, g; u)` is the `(f.pullback g)`-submodule of `A₁ × A₂` consisting of
pairs `(x₁, x₂)` satisfying `f x₁ * u = g x₂`. -/
def milnorPatchedModule (f : A₁ →+* C) (g : A₂ →+* C) (u : Cˣ) :
    Submodule (f.pullback g) (A₁ × A₂) where
  carrier := {x : A₁ × A₂ | f x.1 * u = g x.2}
  add_mem' {x y} hx hy := by
    change f x.1 * u = g x.2 at hx; change f y.1 * u = g y.2 at hy
    change f (x.1 + y.1) * u = g (x.2 + y.2); rw [map_add, add_mul, hx, hy, map_add]
  zero_mem' := by change f 0 * u = g 0; simp
  smul_mem' a x hx := by
    change f x.1 * u = g x.2 at hx; change f (a.1.1 * x.1) * u = g (a.1.2 * x.2)
    rw [map_mul, mul_assoc, hx, show f a.1.1 = g a.1.2 from a.2, ← map_mul]

/-- Underlying set characterization of `RingHom.milnorPatchedModule`. -/
lemma milnorPatchedModule_def (f : A₁ →+* C) (g : A₂ →+* C) (u : Cˣ) :
    (milnorPatchedModule f g u : Set (A₁ × A₂)) = {x : A₁ × A₂ | f x.1 * u = g x.2} := by rfl

/-- Membership in `RingHom.milnorPatchedModule f g u` holds iff `f x.1 * u = g x.2`. -/
@[simp, grind =]
lemma mem_milnorPatchedModule_iff (f : A₁ →+* C) (g : A₂ →+* C) (u : Cˣ) {x : A₁ × A₂} :
    x ∈ milnorPatchedModule f g u ↔ f x.1 * u = g x.2 := by rfl

/-- Canonical `(f.pullback g)`-linear isomorphism `f.pullback g ≃ₗ milnorPatchedModule f g 1`. -/
def milnorPatchedModuleOneEquiv (f : A₁ →+* C) (g : A₂ →+* C) :
    f.pullback g ≃ₗ[f.pullback g] milnorPatchedModule f g 1 :=
  ⟨⟨⟨fun a ↦ ⟨a.1, by simp [show f a.1.1 = g a.1.2 from a.2]⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
    fun x ↦ ⟨x.1, by simpa using (mem_milnorPatchedModule_iff f g 1).mp x.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Underlying pair in `A₁ × A₂` of `milnorPatchedModuleOneEquiv f g a`. -/
@[simp, grind =]
lemma coe_milnorPatchedModuleOneEquiv_apply (f : A₁ →+* C) (g : A₂ →+* C) (a : f.pullback g) :
    (milnorPatchedModuleOneEquiv f g a : A₁ × A₂) = a.1 := by rfl

/-- Underlying pair in `A₁ × A₂` of `(milnorPatchedModuleOneEquiv f g).symm x`. -/
@[simp, grind =] lemma coe_milnorPatchedModuleOneEquiv_symm_apply (f : A₁ →+* C) (g : A₂ →+* C)
    (x : milnorPatchedModule f g 1) :
    ((milnorPatchedModuleOneEquiv f g).symm x : A₁ × A₂) = x.1 := by rfl

/-- Coordinatewise multiplication induces `M(f, g; u) ⊗ M(f, g; v) →ₗ M(f, g; u * v)`. -/
def milnorPatchedMul (f : A₁ →+* C) (g : A₂ →+* C) (u v : Cˣ) :
    milnorPatchedModule f g u ⊗[f.pullback g] milnorPatchedModule f g v →ₗ[f.pullback g]
      milnorPatchedModule f g (u * v) :=
  TensorProduct.lift
    { toFun x :=
        { toFun y := ⟨x.1 * y.1, by
            have hx : f x.1.1 * u = g x.1.2 := x.2; have hy : f y.1.1 * v = g y.1.2 := y.2
            change f (x.1.1 * y.1.1) * (u * v) = g (x.1.2 * y.1.2)
            rw [map_mul, show f x.1.1 * f y.1.1 * (u * v) = (f x.1.1 * u) * (f y.1.1 * v) by ring,
              hx, hy, map_mul]⟩
          map_add' y₁ y₂ := Subtype.ext (mul_add x.1 y₁.1 y₂.1)
          map_smul' a y := Subtype.ext (mul_smul_comm a x.1 y.1) }
      map_add' x₁ x₂ := LinearMap.ext fun y ↦ Subtype.ext (add_mul x₁.1 x₂.1 y.1)
      map_smul' a x := LinearMap.ext fun y ↦ Subtype.ext (smul_mul_assoc a x.1 y.1) }

/-- Underlying pair in `A₁ × A₂` of `milnorPatchedMul f g u v (x ⊗ₜ y)`. -/
@[simp, grind =] lemma coe_milnorPatchedMul_tmul (f : A₁ →+* C) (g : A₂ →+* C) (u v : Cˣ)
    (x : milnorPatchedModule f g u) (y : milnorPatchedModule f g v) :
    (milnorPatchedMul f g u v (x ⊗ₜ[f.pullback g] y) : A₁ × A₂) = x.1 * y.1 := by rfl

private lemma milnorPatchedModule_mul (f : A₁ →+* C) {g : A₂ →+* C} (hg : Function.Surjective g)
    (u v : Cˣ) : milnorPatchedModule f g u * milnorPatchedModule f g v =
      milnorPatchedModule f g (u * v) := by
  apply le_antisymm
  · rw [Submodule.mul_le]; intro x hx y hy
    rw [mem_milnorPatchedModule_iff] at hx hy ⊢
    calc f (x * y).1 * (u * v) = (f x.1 * u) * (f y.1 * v) := by rw [Prod.fst_mul, map_mul]; ring
      _ = g (x * y).2 := by rw [hx, hy, ← map_mul, Prod.snd_mul]
  · intro z hz
    obtain ⟨b, hb⟩ := hg u; obtain ⟨b', hb'⟩ := hg ↑u⁻¹
    obtain ⟨c, hc⟩ := hg v; obtain ⟨c', hc'⟩ := hg ↑v⁻¹
    have heu : g (1 - b * b') = 0 := by simp [hb, hb']
    have hev : g (1 - c * c') = 0 := by simp [hc, hc']
    have hz_eq : z = (z.1, z.2 * c') * (1, c) + (1, b) * (0, z.2 * (1 - c * c') * b') +
        (0, z.2 * (1 - c * c')) * (0, 1 - b * b') := Prod.ext (by simp) (by simp; ring)
    rw [hz_eq]
    refine add_mem (add_mem (Submodule.mul_mem_mul ?_ (by simp [hc]))
      (Submodule.mul_mem_mul (by simp [hb]) (by simp [hev])))
      (Submodule.mul_mem_mul (by simp [hev]) (by simp [heu]))
    rw [mem_milnorPatchedModule_iff, Units.val_mul, ← mul_assoc] at hz
    rw [mem_milnorPatchedModule_iff, map_mul, hc', ← hz]; simp [mul_assoc]

private lemma milnorPatchedModule_one (f : A₁ →+* C) (g : A₂ →+* C) :
    milnorPatchedModule f g 1 = 1 := by
  ext x; rw [mem_milnorPatchedModule_iff, Units.val_one, mul_one, Submodule.one_eq_range,
    LinearMap.mem_range]
  exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩

private noncomputable def milnorSubmoduleUnitHom (f : A₁ →+* C) {g : A₂ →+* C}
    (hg : Function.Surjective g) : Cˣ →* (Submodule (f.pullback g) (A₁ × A₂))ˣ where
  toFun u := ⟨milnorPatchedModule f g u, milnorPatchedModule f g u⁻¹,
    by rw [milnorPatchedModule_mul f hg, mul_inv_cancel, milnorPatchedModule_one],
    by rw [milnorPatchedModule_mul f hg, inv_mul_cancel, milnorPatchedModule_one]⟩
  map_one' := Units.ext (milnorPatchedModule_one f g)
  map_mul' u v := Units.ext (milnorPatchedModule_mul f hg u v).symm

/-- When `g` is surjective, `milnorPatchedMul f g u v` is an `(f.pullback g)`-linear isomorphism. -/
noncomputable def milnorPatchedMulEquiv (f : A₁ →+* C) {g : A₂ →+* C}
    (hg : Function.Surjective g) (u v : Cˣ) :
    milnorPatchedModule f g u ⊗[f.pullback g] milnorPatchedModule f g v ≃ₗ[f.pullback g]
      milnorPatchedModule f g (u * v) := by
  let e := (Submodule.tensorEquivMul (milnorSubmoduleUnitHom f hg u)
    (milnorSubmoduleUnitHom f hg v)).trans
    (LinearEquiv.ofEq _ _ (milnorPatchedModule_mul f hg u v))
  have he : e.toLinearMap = milnorPatchedMul f g u v := TensorProduct.ext' fun _ _ ↦ rfl
  exact LinearEquiv.ofLinearMap (milnorPatchedMul f g u v) e.symm.toLinearMap
    (he ▸ LinearMap.ext e.apply_symm_apply) (he ▸ LinearMap.ext e.symm_apply_apply)

/-- The underlying linear map of `milnorPatchedMulEquiv f hg u v` is `milnorPatchedMul f g u v`. -/
lemma milnorPatchedMulEquiv_def (f : A₁ →+* C) {g : A₂ →+* C} (hg : Function.Surjective g)
    (u v : Cˣ) : (milnorPatchedMulEquiv f hg u v).toLinearMap = milnorPatchedMul f g u v := by rfl

/-- Pointwise evaluation of `milnorPatchedMulEquiv f hg u v` agrees with
`milnorPatchedMul f g u v`. -/
@[simp, grind =] lemma milnorPatchedMulEquiv_apply (f : A₁ →+* C) {g : A₂ →+* C}
    (hg : Function.Surjective g) (u v : Cˣ)
    (z : milnorPatchedModule f g u ⊗[f.pullback g] milnorPatchedModule f g v) :
    milnorPatchedMulEquiv f hg u v z = milnorPatchedMul f g u v z := by rfl

/-- Underlying pair in `A₁ × A₂` of `milnorPatchedMulEquiv f hg u v (x ⊗ₜ y)`. -/
lemma coe_milnorPatchedMulEquiv_tmul (f : A₁ →+* C) {g : A₂ →+* C}
    (hg : Function.Surjective g) (u v : Cˣ)
    (x : milnorPatchedModule f g u) (y : milnorPatchedModule f g v) :
    (milnorPatchedMulEquiv f hg u v (x ⊗ₜ[f.pullback g] y) : A₁ × A₂) = x.1 * y.1 := by rfl

/-- When `g` is surjective, every `milnorPatchedModule f g u` is an invertible module. -/
theorem milnorPatchedModule_invertible (f : A₁ →+* C) {g : A₂ →+* C} (hg : Function.Surjective g)
    (u : Cˣ) : Module.Invertible (f.pullback g) (milnorPatchedModule f g u) :=
  .left <| (milnorPatchedMulEquiv f hg u u⁻¹).trans <|
    (LinearEquiv.ofEq _ _ (by rw [mul_inv_cancel])).trans (milnorPatchedModuleOneEquiv f g).symm

/-- The Milnor--Mayer--Vietoris connecting homomorphism `Cˣ →* CommRing.Pic (f.pullback g)`. -/
noncomputable def milnorPicConnectingHom (f : A₁ →+* C) {g : A₂ →+* C}
    (hg : Function.Surjective g) : Cˣ →* CommRing.Pic (f.pullback g) where
  toFun u := let _ := milnorPatchedModule_invertible f hg u
    CommRing.Pic.mk (f.pullback g) (milnorPatchedModule f g u)
  map_one' := let _ := milnorPatchedModule_invertible f hg 1
    CommRing.Pic.mk_eq_one_iff.mpr ⟨(milnorPatchedModuleOneEquiv f g).symm⟩
  map_mul' u v := by
    let _ := milnorPatchedModule_invertible f hg u; let _ := milnorPatchedModule_invertible f hg v
    let _ := milnorPatchedModule_invertible f hg (u * v)
    rw [← CommRing.Pic.mk_tensor, CommRing.Pic.mk_eq_mk_iff]
    exact ⟨(milnorPatchedMulEquiv f hg u v).symm⟩

/-- Pointwise formula for `milnorPicConnectingHom f hg u` as the Picard class of
`milnorPatchedModule f g u`. -/
@[grind =] lemma milnorPicConnectingHom_apply (f : A₁ →+* C) {g : A₂ →+* C}
    (hg : Function.Surjective g) (u : Cˣ) :
    milnorPicConnectingHom f hg u =
      @CommRing.Pic.mk (f.pullback g) (milnorPatchedModule f g u) _ _ _
        (milnorPatchedModule_invertible f hg u) := by rfl

/-! ### Base-change trivializations, kernel, and simultaneous-trivialization image -/

private lemma exists_milnorPatched_decomp (f : A₁ →+* C) {g : A₂ →+* C}
    (hg : Function.Surjective g) (u : Cˣ) {b b' : A₂} (hb : g b = u) (hb' : g b' = ↑u⁻¹)
    (x : milnorPatchedModule f g u) :
    ∃ (q : A₂) (hq : g q = f x.1.1) (hkx : g (x.1.2 - q * b) = 0),
      x = (⟨(x.1.1, q + (x.1.2 - q * b) * b'), by simp [hq, hkx]⟩ : f.pullback g) •
            (⟨(1, b), by simp [hb]⟩ : milnorPatchedModule f g u) +
          (⟨(0, x.1.2 - q * b), by simp [hkx]⟩ : f.pullback g) •
            (⟨(0, 1 - b * b'), by simp [hb, hb']⟩ : milnorPatchedModule f g u) := by
  obtain ⟨q, hq⟩ := hg (f x.1.1)
  have hkx : g (x.1.2 - q * b) = 0 := by
    have hx : f x.1.1 * u = g x.1.2 := x.2; simp [hq, hb, hx]
  exact ⟨q, hq, hkx, Subtype.ext (Prod.ext (by change x.1.1 = x.1.1 * 1 + 0 * 0; ring)
    (by change x.1.2 = (q + (x.1.2 - q * b) * b') * b + (x.1.2 - q * b) * (1 - b * b'); ring))⟩

private def mkScalarMulLift {R B M : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B]
    [AddCommMonoid M] [Module R M] (φ : M →ₗ[R] B) : B ⊗[R] M →ₗ[B] B :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun b :=
        { toFun m := b * φ m
          map_add' x y := by rw [map_add, mul_add]
          map_smul' r x := by
            rw [φ.map_smul, Algebra.smul_def, RingHom.id_apply, Algebra.smul_def]
            exact mul_left_comm b (algebraMap R B r) (φ x) }
      map_add' b₁ b₂ := LinearMap.ext fun m ↦ add_mul b₁ b₂ (φ m)
      map_smul' b₁ b₂ := LinearMap.ext fun m ↦ mul_assoc b₁ b₂ (φ m) }

private def milnorPatchedFstMap (f : A₁ →+* C) (g : A₂ →+* C) (u : Cˣ) :
    let _ : Algebra (f.pullback g) A₁ := (f.pullbackFst g).toAlgebra
    A₁ ⊗[f.pullback g] milnorPatchedModule f g u →ₗ[A₁] A₁ :=
  let _ : Algebra (f.pullback g) A₁ := (f.pullbackFst g).toAlgebra
  mkScalarMulLift ⟨⟨fun x ↦ x.1.1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Base-change trivialization `A₁ ⊗_{f.pullback g} M(f, g; u) ≃ₗ[A₁] A₁` along `pullbackFst`. -/
noncomputable def milnorPatchedFstEquiv (f : A₁ →+* C) {g : A₂ →+* C}
    (hg : Function.Surjective g) (u : Cˣ) :
    let _ : Algebra (f.pullback g) A₁ := (f.pullbackFst g).toAlgebra
    A₁ ⊗[f.pullback g] milnorPatchedModule f g u ≃ₗ[A₁] A₁ := by
  let _ : Algebra (f.pullback g) A₁ := (f.pullbackFst g).toAlgebra
  let b := (hg u).choose; have hb : g b = u := (hg u).choose_spec
  let b' := (hg ↑u⁻¹).choose; have hb' : g b' = ↑u⁻¹ := (hg ↑u⁻¹).choose_spec
  let xb : milnorPatchedModule f g u := ⟨(1, b), by simp [hb]⟩
  let inv : A₁ →ₗ[A₁] A₁ ⊗[f.pullback g] milnorPatchedModule f g u :=
    { toFun a₁ := a₁ ⊗ₜ[f.pullback g] xb
      map_add' a₁ a₂ := TensorProduct.add_tmul a₁ a₂ xb
      map_smul' a₁ a₂ := TensorProduct.smul_tmul' a₁ a₂ xb }
  refine LinearEquiv.ofLinearMap (milnorPatchedFstMap f g u) inv
    (LinearMap.ext fun a₁ ↦ mul_one a₁) (TensorProduct.AlgebraTensorModule.ext fun a₁ x ↦ ?_)
  change (a₁ * x.1.1) ⊗ₜ[f.pullback g] xb = a₁ ⊗ₜ[f.pullback g] x
  obtain ⟨q, hq, hkx, hx⟩ := exists_milnorPatched_decomp f hg u hb hb' x
  conv_rhs => rw [hx]
  rw [TensorProduct.tmul_add, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
    show (⟨(x.1.1, q + (x.1.2 - q * b) * b'), by simp [hq, hkx]⟩ : f.pullback g) • a₁ =
      a₁ * x.1.1 from mul_comm _ _,
    show (⟨(0, x.1.2 - q * b), by simp [hkx]⟩ : f.pullback g) • a₁ = 0 from zero_mul a₁,
    TensorProduct.zero_tmul, add_zero]

/-- Action of `milnorPatchedFstEquiv f hg u` on a pure tensor `a₁ ⊗ₜ x`. -/
lemma milnorPatchedFstEquiv_tmul (f : A₁ →+* C) {g : A₂ →+* C}
    (hg : Function.Surjective g) (u : Cˣ) (a₁ : A₁) (x : milnorPatchedModule f g u) :
    let _ : Algebra (f.pullback g) A₁ := (f.pullbackFst g).toAlgebra
    milnorPatchedFstEquiv f hg u (a₁ ⊗ₜ[f.pullback g] x) = a₁ * x.1.1 := by
  let _ : Algebra (f.pullback g) A₁ := (f.pullbackFst g).toAlgebra
  change milnorPatchedFstMap f g u (a₁ ⊗ₜ[f.pullback g] x) = a₁ * x.1.1; rfl

private def milnorPatchedSndMap (f : A₁ →+* C) (g : A₂ →+* C) (u : Cˣ) :
    let _ : Algebra (f.pullback g) A₂ := (f.pullbackSnd g).toAlgebra
    A₂ ⊗[f.pullback g] milnorPatchedModule f g u →ₗ[A₂] A₂ :=
  let _ : Algebra (f.pullback g) A₂ := (f.pullbackSnd g).toAlgebra
  mkScalarMulLift ⟨⟨fun x ↦ x.1.2, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Base-change trivialization `A₂ ⊗_{f.pullback g} M(f, g; u) ≃ₗ[A₂] A₂` along `pullbackSnd`. -/
noncomputable def milnorPatchedSndEquiv (f : A₁ →+* C) {g : A₂ →+* C}
    (hg : Function.Surjective g) (u : Cˣ) :
    let _ : Algebra (f.pullback g) A₂ := (f.pullbackSnd g).toAlgebra
    A₂ ⊗[f.pullback g] milnorPatchedModule f g u ≃ₗ[A₂] A₂ := by
  let _ : Algebra (f.pullback g) A₂ := (f.pullbackSnd g).toAlgebra
  let b := (hg u).choose; have hb : g b = u := (hg u).choose_spec
  let b' := (hg ↑u⁻¹).choose; have hb' : g b' = ↑u⁻¹ := (hg ↑u⁻¹).choose_spec
  let eu : A₂ := 1 - b * b'; have heu : g eu = 0 := by simp [eu, hb, hb']
  let xb : milnorPatchedModule f g u := ⟨(1, b), by simp [hb]⟩
  let xeu : milnorPatchedModule f g u := ⟨(0, eu), by simp [heu]⟩
  let inv : A₂ →ₗ[A₂] A₂ ⊗[f.pullback g] milnorPatchedModule f g u :=
    { toFun a₂ := (a₂ * b') ⊗ₜ[f.pullback g] xb + a₂ ⊗ₜ[f.pullback g] xeu
      map_add' a₁ a₂ := by rw [add_mul, TensorProduct.add_tmul, TensorProduct.add_tmul]; abel
      map_smul' a₁ a₂ := by
        dsimp only [RingHom.id_apply, smul_eq_mul]
        rw [mul_assoc, smul_add, ← smul_eq_mul a₁, ← smul_eq_mul a₁,
          TensorProduct.smul_tmul', TensorProduct.smul_tmul'] }
  refine LinearEquiv.ofLinearMap (milnorPatchedSndMap f g u) inv
    (LinearMap.ext fun a₂ ↦ by change (a₂ * b') * b + a₂ * eu = a₂; simp only [eu]; ring)
    (TensorProduct.AlgebraTensorModule.ext fun a₂ x ↦ ?_)
  change (a₂ * x.1.2 * b') ⊗ₜ[f.pullback g] xb + (a₂ * x.1.2) ⊗ₜ[f.pullback g] xeu =
    a₂ ⊗ₜ[f.pullback g] x
  obtain ⟨q, hq, hkx, hx⟩ := exists_milnorPatched_decomp f hg u hb hb' x
  set kx : A₂ := x.1.2 - q * b; conv_rhs => rw [hx]
  rw [TensorProduct.tmul_add, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
    show (⟨(x.1.1, q + kx * b'), by simp [hq, hkx]⟩ : f.pullback g) • a₂ = a₂ * (q + kx * b')
      from mul_comm _ _,
    show (⟨(0, kx), by simp [hkx]⟩ : f.pullback g) • a₂ = a₂ * kx from mul_comm _ _,
    show a₂ * x.1.2 * b' = a₂ * (q + kx * b') - a₂ * q * eu by simp only [kx, eu]; ring,
    show a₂ * x.1.2 = a₂ * kx + a₂ * q * b by simp only [kx]; ring,
    sub_eq_add_neg, TensorProduct.add_tmul, TensorProduct.add_tmul]
  let aeu : f.pullback g := ⟨(0, eu), by simp [heu]⟩
  let aeb' : f.pullback g := ⟨(0, eu * b'), by simp [heu]⟩
  let abeu : f.pullback g := ⟨(0, b * eu), by simp [heu]⟩
  have hb_xeu : (a₂ * q * b) ⊗ₜ[f.pullback g] xeu = (a₂ * q * eu) ⊗ₜ[f.pullback g] xb := by
    conv_lhs => rw [show xeu = aeb' • xb + aeu • xeu from
      Subtype.ext (Prod.ext (by change (0 : A₁) = 0 * 1 + 0 * 0; ring)
        (by change eu = eu * b' * b + eu * eu; simp only [eu]; ring))]
    rw [TensorProduct.tmul_add, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
      show aeb' • (a₂ * q * b) = a₂ * q * eu * (1 - eu) by
        change eu * b' * (a₂ * q * b) = _; simp only [eu]; ring,
      show aeu • (a₂ * q * b) = abeu • (a₂ * q) by
        change eu * (a₂ * q * b) = (b * eu) * (a₂ * q); ring,
      TensorProduct.smul_tmul, show abeu • xeu = aeu • (aeu • xb) from
        Subtype.ext (Prod.ext (by change (0 : A₁) * 0 = 0 * (0 * 1); ring)
          (by change (b * eu) * eu = eu * (eu * b); ring)),
      ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1; change a₂ * q * eu * (1 - eu) + eu * (eu * (a₂ * q)) = a₂ * q * eu; ring
  rw [hb_xeu, show (⟨(1, b), _⟩ : milnorPatchedModule f g u) = xb from rfl,
    show (⟨(0, 1 - b * b'), _⟩ : milnorPatchedModule f g u) = xeu from rfl]
  have hneg : (-(a₂ * q * eu)) ⊗ₜ[f.pullback g] xb = -((a₂ * q * eu) ⊗ₜ[f.pullback g] xb) := by
    rw [TensorProduct.neg_tmul]
  rw [hneg]; abel

/-- Action of `milnorPatchedSndEquiv f hg u` on a pure tensor `a₂ ⊗ₜ x`. -/
lemma milnorPatchedSndEquiv_tmul (f : A₁ →+* C) {g : A₂ →+* C}
    (hg : Function.Surjective g) (u : Cˣ) (a₂ : A₂) (x : milnorPatchedModule f g u) :
    let _ : Algebra (f.pullback g) A₂ := (f.pullbackSnd g).toAlgebra
    milnorPatchedSndEquiv f hg u (a₂ ⊗ₜ[f.pullback g] x) = a₂ * x.1.2 := by
  let _ : Algebra (f.pullback g) A₂ := (f.pullbackSnd g).toAlgebra
  change milnorPatchedSndMap f g u (a₂ ⊗ₜ[f.pullback g] x) = a₂ * x.1.2; rfl

/-- Scalar extension along `pullbackFst` trivializes every Milnor connecting Picard class. -/
@[simp, grind =] theorem mapRingHom_pullbackFst_milnorPicConnectingHom (f : A₁ →+* C) {g : A₂ →+* C}
    (hg : Function.Surjective g) (u : Cˣ) :
    CommRing.Pic.mapRingHom (f.pullbackFst g) (milnorPicConnectingHom f hg u) = 1 := by
  let _ : Algebra (f.pullback g) A₁ := (f.pullbackFst g).toAlgebra
  let _ := milnorPatchedModule_invertible f hg u
  exact CommRing.Pic.mk_eq_one_iff.mpr ⟨(TensorProduct.AlgebraTensorModule.congr (.refl A₁ A₁)
    (milnorPicConnectingHom_apply f hg u ▸ CommRing.Pic.mk.linearEquiv (f.pullback g)
      (milnorPatchedModule f g u))).trans (milnorPatchedFstEquiv f hg u)⟩

/-- Scalar extension along `pullbackSnd` trivializes every Milnor connecting Picard class. -/
@[simp, grind =] theorem mapRingHom_pullbackSnd_milnorPicConnectingHom (f : A₁ →+* C) {g : A₂ →+* C}
    (hg : Function.Surjective g) (u : Cˣ) :
    CommRing.Pic.mapRingHom (f.pullbackSnd g) (milnorPicConnectingHom f hg u) = 1 := by
  let _ : Algebra (f.pullback g) A₂ := (f.pullbackSnd g).toAlgebra
  let _ := milnorPatchedModule_invertible f hg u
  exact CommRing.Pic.mk_eq_one_iff.mpr ⟨(TensorProduct.AlgebraTensorModule.congr (.refl A₂ A₂)
    (milnorPicConnectingHom_apply f hg u ▸ CommRing.Pic.mk.linearEquiv (f.pullback g)
      (milnorPatchedModule f g u))).trans (milnorPatchedSndEquiv f hg u)⟩

/-- `milnorPicConnectingHom f hg u = 1` iff `u = f(u₁)⁻¹ * g(u₂)` for some `u₁ : A₁ˣ, u₂ : A₂ˣ`. -/
theorem milnorPicConnectingHom_eq_one_iff (f : A₁ →+* C) {g : A₂ →+* C}
    (hg : Function.Surjective g) (u : Cˣ) : milnorPicConnectingHom f hg u = 1 ↔
      ∃ (u₁ : A₁ˣ) (u₂ : A₂ˣ),
        u = (Units.map (f : A₁ →* C) u₁)⁻¹ * Units.map (g : A₂ →* C) u₂ := by
  have hpic : milnorPicConnectingHom f hg u =
      Submodule.unitsToPic (f.pullback g) (A₁ × A₂) (milnorSubmoduleUnitHom f hg u) := by
    rw [milnorPicConnectingHom_apply, Submodule.unitsToPic_apply]
    exact (@CommRing.Pic.mk_eq_mk_iff (f.pullback g) _ _ _ _ _ _ _
      (milnorPatchedModule_invertible f hg u) (inferInstance : Module.Invertible (f.pullback g)
        (milnorSubmoduleUnitHom f hg u : Submodule (f.pullback g) (A₁ × A₂)))).mpr ⟨.refl _ _⟩
  rw [hpic, ← MonoidHom.mem_ker, Submodule.ker_unitsToPic, MonoidHom.mem_range]
  constructor
  · rintro ⟨w, hw⟩
    have hmem : (w : A₁ × A₂) ∈ milnorPatchedModule f g u := by
      have hw' : Submodule.span (f.pullback g) {(w : A₁ × A₂)} = milnorPatchedModule f g u :=
        congrArg Units.val hw
      rw [← hw']; exact Submodule.subset_span (Set.mem_singleton _)
    let u₁ : A₁ˣ := (MulEquiv.prodUnits w).1; let u₂ : A₂ˣ := (MulEquiv.prodUnits w).2
    have hmul : (Units.map (f : A₁ →* C) u₁ : Cˣ) * u = Units.map (g : A₂ →* C) u₂ :=
      Units.ext ((mem_milnorPatchedModule_iff f g u).mp hmem)
    exact ⟨u₁, u₂, by rw [← hmul, inv_mul_cancel_left]⟩
  · rintro ⟨u₁, u₂, rfl⟩
    let w : (A₁ × A₂)ˣ := MulEquiv.prodUnits.symm (u₁, u₂)
    refine ⟨w, Units.ext (le_antisymm ?_ ?_)⟩
    · change Submodule.span (f.pullback g) {(w : A₁ × A₂)} ≤ milnorPatchedModule f g _
      rw [Submodule.span_singleton_le_iff_mem, mem_milnorPatchedModule_iff]
      change (Units.map (f : A₁ →* C) u₁ : C) * (↑(Units.map (f : A₁ →* C) u₁)⁻¹ * g u₂) = g u₂
      rw [← mul_assoc, Units.mul_inv, one_mul]
    · intro x hx
      have hx' : f x.1 * (f ↑u₁⁻¹ * g u₂) = g x.2 := (mem_milnorPatchedModule_iff f g _).mp hx
      have ha : (x.1 * ↑u₁⁻¹, x.2 * ↑u₂⁻¹) ∈ f.pullback g := by
        change f (x.1 * ↑u₁⁻¹) = g (x.2 * ↑u₂⁻¹)
        have hgu2 : g u₂ * g ↑u₂⁻¹ = 1 := by rw [← map_mul, u₂.mul_inv, map_one]
        rw [map_mul, map_mul, ← mul_one (f x.1 * f ↑u₁⁻¹), ← hgu2,
          show f x.1 * f ↑u₁⁻¹ * (g u₂ * g ↑u₂⁻¹) = f x.1 * (f ↑u₁⁻¹ * g u₂) * g ↑u₂⁻¹ by ring, hx']
      exact Submodule.mem_span_singleton.mpr ⟨⟨(x.1 * ↑u₁⁻¹, x.2 * ↑u₂⁻¹), ha⟩, Prod.ext
        (by change (x.1 * ↑u₁⁻¹) * u₁ = x.1; rw [mul_assoc, u₁.inv_mul, mul_one])
        (by change (x.2 * ↑u₂⁻¹) * u₂ = x.2; rw [mul_assoc, u₂.inv_mul, mul_one])⟩

/-- The kernel of `milnorPicConnectingHom f hg` is `f(A₁ˣ) ⊔ g(A₂ˣ)` inside `Cˣ`. -/
theorem ker_milnorPicConnectingHom (f : A₁ →+* C) {g : A₂ →+* C} (hg : Function.Surjective g) :
    (milnorPicConnectingHom f hg).ker =
      (Units.map (f : A₁ →* C)).range ⊔ (Units.map (g : A₂ →* C)).range := by
  ext u; rw [MonoidHom.mem_ker, milnorPicConnectingHom_eq_one_iff, Subgroup.mem_sup]
  exact ⟨fun ⟨u₁, u₂, hu⟩ ↦ ⟨(Units.map (f : A₁ →* C) u₁)⁻¹, ⟨u₁⁻¹, map_inv _ u₁⟩,
      Units.map (g : A₂ →* C) u₂, ⟨u₂, rfl⟩, hu.symm⟩,
    fun ⟨_, ⟨u₁, rfl⟩, _, ⟨u₂, rfl⟩, hu⟩ ↦ ⟨u₁⁻¹, u₂, hu.symm.trans (by rw [map_inv, inv_inv])⟩⟩

private lemma invertible_dual_sum_smul
    {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P] [Module.Invertible R P] :
    ∃ T : Finset (Module.Dual R P × P), ∀ x : P, ∑ i ∈ T, (i.1 x) • i.2 = x := by
  obtain ⟨T, hT⟩ := TensorProduct.exists_finset ((Module.Invertible.linearEquiv R P).symm 1)
  refine ⟨T, fun x ↦ ?_⟩
  let F : (Module.Dual R P ⊗[R] P) ⊗[R] P →ₗ[R] P :=
    (TensorProduct.lid R P).toLinearMap ∘ₗ (Module.Invertible.linearEquiv R P).toLinearMap.rTensor P
  have hsum : F ((∑ i ∈ T, i.1 ⊗ₜ[R] i.2) ⊗ₜ[R] x) = x :=
    hT ▸ (by simp [F] : F (((Module.Invertible.linearEquiv R P).symm 1) ⊗ₜ[R] x) = x)
  rw [TensorProduct.sum_tmul, map_sum] at hsum
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum
  have hcomm : (i.1 ⊗ₜ[R] i.2) ⊗ₜ[R] x = (i.1 ⊗ₜ[R] x) ⊗ₜ[R] i.2 :=
    (TensorProduct.assoc R (Module.Dual R P) P P).injective
      (by simp [Module.Invertible.tmul_comm (R := R) (m₁ := i.2) (m₂ := x)])
  rw [hcomm]; simp [F, Module.Invertible.linearEquiv]

private lemma baseChange_trivialization_data
    {A B P : Type*} [CommRing A] [CommRing B] [AddCommGroup P] [Module A P] (p : A →+* B)
    (hfree : let _ : Algebra A B := p.toAlgebra; Module.Free B (B ⊗[A] P))
    [Module.Invertible A P] :
    ∃ (l : P →+ B) (S : Finset (B × P)),
      (∀ (a : A) (x : P), l (a • x) = p a * l x) ∧ (∑ item ∈ S, item.1 * l item.2 = 1) ∧
      (∀ (ξ : Module.Dual A P) (x : P), l x * (∑ item ∈ S, item.1 * p (ξ item.2)) = p (ξ x)) := by
  let _ : Algebra A B := p.toAlgebra
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.mp hfree
  let l : P →+ B :=
    { toFun x := e (1 ⊗ₜ[A] x)
      map_zero' := by rw [TensorProduct.tmul_zero, map_zero]
      map_add' x y := by rw [TensorProduct.tmul_add, map_add] }
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset (e.symm 1)
  refine ⟨l, S, fun a x ↦ ?_, ?_, fun ξ x ↦ ?_⟩
  · change e (1 ⊗ₜ[A] (a • x)) = p a * e (1 ⊗ₜ[A] x)
    rw [← TensorProduct.smul_tmul, show (a • (1 : B)) ⊗ₜ[A] x = p a • ((1 : B) ⊗ₜ[A] x) by
      rw [TensorProduct.smul_tmul']; rfl, e.map_smul, smul_eq_mul]
  · have h1 : (1 : B) = e (∑ item ∈ S, item.1 ⊗ₜ[A] item.2) := by rw [← hS, e.apply_symm_apply]
    rw [map_sum] at h1; refine (Finset.sum_congr rfl fun item _ ↦ ?_).trans h1.symm
    change item.1 * e (1 ⊗ₜ[A] item.2) = e (item.1 ⊗ₜ[A] item.2)
    rw [show item.1 ⊗ₜ[A] item.2 = item.1 • ((1 : B) ⊗ₜ[A] item.2) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], e.map_smul, smul_eq_mul]
  · let ξB : B ⊗[A] P →ₗ[B] B := mkScalarMulLift
      ⟨⟨fun m ↦ p (ξ m), fun _ _ ↦ by rw [map_add, map_add]⟩,
        fun a m ↦ by change p (ξ (a • m)) = p a * p (ξ m); rw [ξ.map_smul, smul_eq_mul, map_mul]⟩
    have hξB_tmul (b : B) (m : P) : ξB (b ⊗ₜ[A] m) = b * p (ξ m) := rfl
    have hx_eq : (1 : B) ⊗ₜ[A] x = l x • e.symm 1 :=
      e.injective (by rw [e.map_smul, e.apply_symm_apply, smul_eq_mul, mul_one]; rfl)
    have hξx : ξB ((1 : B) ⊗ₜ[A] x) = p (ξ x) := one_mul (p (ξ x))
    rw [hx_eq, hS, ξB.map_smul, map_sum, smul_eq_mul] at hξx; simp_rw [hξB_tmul] at hξx; exact hξx

private lemma cross_patch_eq
    {A B₁ B₂ D P : Type*} [CommRing A] [CommRing B₁] [CommRing B₂] [CommRing D]
    [AddCommGroup P] [Module A P] (p₁ : A →+* B₁) (p₂ : A →+* B₂)
    (f₁ : B₁ →+* D) (f₂ : B₂ →+* D) (hsq : ∀ a : A, f₁ (p₁ a) = f₂ (p₂ a))
    (l₁ : P →+ B₁) (l₂ : P →+ B₂) (hl₂ : ∀ (a : A) (x : P), l₂ (a • x) = p₂ a * l₂ x)
    (S₁ : Finset (B₁ × P))
    (hS₁ : ∀ (ξ : Module.Dual A P) (x : P), l₁ x * (∑ i ∈ S₁, i.1 * p₁ (ξ i.2)) = p₁ (ξ x))
    (T : Finset (Module.Dual A P × P)) (hT : ∀ x : P, ∑ k ∈ T, (k.1 x) • k.2 = x) (x : P) :
    f₁ (l₁ x) * (∑ i ∈ S₁, f₁ i.1 * f₂ (l₂ i.2)) = f₂ (l₂ x) := by
  symm
  calc f₂ (l₂ x) = f₂ (l₂ (∑ k ∈ T, (k.1 x) • k.2)) := by rw [hT]
    _ = ∑ k ∈ T, f₁ (l₁ x * ∑ i ∈ S₁, i.1 * p₁ (k.1 i.2)) * f₂ (l₂ k.2) := by
        rw [map_sum, map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hl₂, map_mul, ← hsq, ← hS₁]
    _ = ∑ k ∈ T, ∑ i ∈ S₁, f₁ (l₁ x) * f₁ i.1 * (f₂ (p₂ (k.1 i.2)) * f₂ (l₂ k.2)) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [map_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, hsq]; ring
    _ = ∑ i ∈ S₁, f₁ (l₁ x) * f₁ i.1 * (∑ k ∈ T, f₂ (p₂ (k.1 i.2)) * f₂ (l₂ k.2)) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
    _ = ∑ i ∈ S₁, f₁ (l₁ x) * f₁ i.1 * f₂ (l₂ i.2) :=
        Finset.sum_congr rfl fun i _ ↦ by
          congr 1; conv_rhs => rw [← hT i.2]
          rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hl₂, map_mul]
    _ = f₁ (l₁ x) * (∑ i ∈ S₁, f₁ i.1 * f₂ (l₂ i.2)) := by simp only [Finset.mul_sum, mul_assoc]

/-- Simultaneous-trivialization descent: every invertible `(f.pullback g)`-module `P` whose scalar
extensions along `pullbackFst` and `pullbackSnd` are free is `(f.pullback g)`-linearly isomorphic
to `milnorPatchedModule f g u` for some unit `u : Cˣ`. -/
theorem exists_milnorPatchedModule_equiv_of_free_baseChange
    (f : A₁ →+* C) {g : A₂ →+* C} (hg : Function.Surjective g)
    (P : Type*) [AddCommGroup P] [Module (f.pullback g) P] [Module.Invertible (f.pullback g) P]
    (hP₁ : let _ : Algebra (f.pullback g) A₁ := (f.pullbackFst g).toAlgebra
      Module.Free A₁ (A₁ ⊗[f.pullback g] P))
    (hP₂ : let _ : Algebra (f.pullback g) A₂ := (f.pullbackSnd g).toAlgebra
      Module.Free A₂ (A₂ ⊗[f.pullback g] P)) :
    ∃ u : Cˣ, Nonempty (P ≃ₗ[f.pullback g] milnorPatchedModule f g u) := by
  obtain ⟨l₁, S₁, hl₁_smul, hS₁_one, hS₁_dual⟩ :=
    baseChange_trivialization_data (f.pullbackFst g) hP₁
  obtain ⟨l₂, S₂, hl₂_smul, hS₂_one, hS₂_dual⟩ :=
    baseChange_trivialization_data (f.pullbackSnd g) hP₂
  obtain ⟨T, hP_expand⟩ := invertible_dual_sum_smul (R := f.pullback g) (P := P)
  let u_val : C := ∑ i ∈ S₁, f i.1 * g (l₂ i.2)
  let u_inv : C := ∑ j ∈ S₂, g j.1 * f (l₁ j.2)
  have hpatch₁ (x : P) : f (l₁ x) * u_val = g (l₂ x) :=
    cross_patch_eq (f.pullbackFst g) (f.pullbackSnd g) f g (fun a ↦ a.2)
      l₁ l₂ hl₂_smul S₁ hS₁_dual T hP_expand x
  have hpatch₂ (x : P) : g (l₂ x) * u_inv = f (l₁ x) :=
    cross_patch_eq (f.pullbackSnd g) (f.pullbackFst g) g f (fun a ↦ a.2.symm)
      l₂ l₁ hl₁_smul S₂ hS₂_dual T hP_expand x
  have hu_mul : u_val * u_inv = 1 := by
    calc u_val * u_inv = ∑ i ∈ S₁, f (i.1 * l₁ i.2) := by
          simp only [u_val, Finset.sum_mul, mul_assoc]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hpatch₂, map_mul]
      _ = f (∑ i ∈ S₁, i.1 * l₁ i.2) := (map_sum f _ _).symm
      _ = 1 := by rw [hS₁_one, map_one]
  let u : Cˣ := ⟨u_val, u_inv, hu_mul, mul_comm u_inv u_val ▸ hu_mul⟩
  have : Module.Invertible (f.pullback g) (milnorPatchedModule f g u) :=
    milnorPatchedModule_invertible f hg u
  let Φ : P →ₗ[f.pullback g] milnorPatchedModule f g u :=
    { toFun x := ⟨(l₁ x, l₂ x), hpatch₁ x⟩
      map_add' x y := Subtype.ext (Prod.ext (l₁.map_add x y) (l₂.map_add x y))
      map_smul' a x := Subtype.ext (Prod.ext (hl₁_smul a x) (hl₂_smul a x)) }
  have hΦ_surj : Function.Surjective Φ := fun y ↦ by
    let liftQ (i : A₁ × P) : A₂ := (hg (f (y.1.1 * i.1))).choose
    have hliftQ (i : A₁ × P) : g (liftQ i) = f (y.1.1 * i.1) := (hg (f (y.1.1 * i.1))).choose_spec
    let p₀ : P := ∑ i ∈ S₁, (⟨(y.1.1 * i.1, liftQ i), (hliftQ i).symm⟩ : f.pullback g) • i.2
    have hl₁_p₀ : l₁ p₀ = y.1.1 := by
      simp only [p₀, map_sum, hl₁_smul]; change ∑ i ∈ S₁, (y.1.1 * i.1) * l₁ i.2 = y.1.1
      simp_rw [mul_assoc, ← Finset.mul_sum, hS₁_one, mul_one]
    let k : A₂ := y.1.2 - l₂ p₀
    have hk : g k = 0 := by
      have hy : f y.1.1 * u_val = g y.1.2 := y.2
      simp only [k, map_sub, ← hpatch₁ p₀, hl₁_p₀, hy, sub_self]
    let p_ker : P := ∑ j ∈ S₂, (⟨(0, k * j.1), by simp [hk]⟩ : f.pullback g) • j.2
    have hl₁_ker : l₁ p_ker = 0 := by
      simp only [p_ker, map_sum, hl₁_smul]; exact Finset.sum_eq_zero fun j _ ↦ zero_mul _
    have hl₂_ker : l₂ p_ker = k := by
      simp only [p_ker, map_sum, hl₂_smul]; change ∑ j ∈ S₂, (k * j.1) * l₂ j.2 = k
      simp_rw [mul_assoc, ← Finset.mul_sum, hS₂_one, mul_one]
    exact ⟨p₀ + p_ker, Subtype.ext (Prod.ext
      (by change l₁ (p₀ + p_ker) = y.1.1; rw [l₁.map_add, hl₁_p₀, hl₁_ker, add_zero])
      (by change l₂ (p₀ + p_ker) = y.1.2; rw [l₂.map_add, hl₂_ker]; simp [k]))⟩
  exact ⟨u, ⟨LinearEquiv.ofBijective Φ (Module.Invertible.bijective_of_surjective hΦ_surj)⟩⟩

/-- The range of `milnorPicConnectingHom f hg` is `ker(Pic(f.pullback g) → Pic A₁ × Pic A₂)`. -/
theorem range_milnorPicConnectingHom (f : A₁ →+* C) {g : A₂ →+* C} (hg : Function.Surjective g) :
    (milnorPicConnectingHom f hg).range =
      ((CommRing.Pic.mapRingHom (f.pullbackFst g)).prod
        (CommRing.Pic.mapRingHom (f.pullbackSnd g))).ker := by
  ext M; rw [MonoidHom.mem_range, MonoidHom.mem_ker, MonoidHom.prod_apply, Prod.ext_iff]
  refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · rintro ⟨u, rfl⟩
    exact ⟨mapRingHom_pullbackFst_milnorPicConnectingHom f hg u,
      mapRingHom_pullbackSnd_milnorPicConnectingHom f hg u⟩
  · obtain ⟨u, ⟨e⟩⟩ := exists_milnorPatchedModule_equiv_of_free_baseChange f hg M
      (let _ : Algebra (f.pullback g) A₁ := (f.pullbackFst g).toAlgebra;
        CommRing.Pic.mk_eq_one_iff_free.mp h₁)
      (let _ : Algebra (f.pullback g) A₂ := (f.pullbackSnd g).toAlgebra;
        CommRing.Pic.mk_eq_one_iff_free.mp h₂)
    let _ := milnorPatchedModule_invertible f hg u
    exact ⟨u, by rw [milnorPicConnectingHom_apply, CommRing.Pic.mk_eq_iff]; exact ⟨e.symm⟩⟩

/-- Mayer--Vietoris isomorphism `Cˣ / (f(A₁ˣ) · g(A₂ˣ)) ≃* ker(Pic(A) → Pic A₁ × Pic A₂)`. -/
noncomputable def milnorPicQuotEquivKer (f : A₁ →+* C) {g : A₂ →+* C}
    (hg : Function.Surjective g) : Cˣ ⧸ ((Units.map (f : A₁ →* C)).range ⊔
      (Units.map (g : A₂ →* C)).range) ≃*
      ((CommRing.Pic.mapRingHom (f.pullbackFst g)).prod
        (CommRing.Pic.mapRingHom (f.pullbackSnd g))).ker :=
  (QuotientGroup.congr _ _ (.refl (Cˣ))
    ((Subgroup.map_id _).trans (ker_milnorPicConnectingHom f hg).symm)).trans <|
    (QuotientGroup.quotientKerEquivRange (milnorPicConnectingHom f hg)).trans <|
      MulEquiv.subgroupCongr (range_milnorPicConnectingHom f hg)

/-- Action of `milnorPicQuotEquivKer f hg` on a coset `QuotientGroup.mk u`. -/
@[simp, grind =] lemma milnorPicQuotEquivKer_mk (f : A₁ →+* C) {g : A₂ →+* C}
    (hg : Function.Surjective g) (u : Cˣ) :
    (milnorPicQuotEquivKer f hg (QuotientGroup.mk u) : CommRing.Pic (f.pullback g)) =
      milnorPicConnectingHom f hg u := by rfl

/-- When `Pic A₁` and `Pic A₂` are trivial, `Cˣ / (f(A₁ˣ) · g(A₂ˣ)) ≃* Pic (f.pullback g)`. -/
noncomputable def milnorPicQuotEquivOfSubsingleton (f : A₁ →+* C) {g : A₂ →+* C}
    (hg : Function.Surjective g) [Subsingleton (CommRing.Pic A₁)] [Subsingleton (CommRing.Pic A₂)] :
    Cˣ ⧸ ((Units.map (f : A₁ →* C)).range ⊔ (Units.map (g : A₂ →* C)).range) ≃*
      CommRing.Pic (f.pullback g) :=
  (milnorPicQuotEquivKer f hg).trans <|
    (MulEquiv.subgroupCongr (top_unique fun _ _ ↦ Subsingleton.elim _ _)).trans Subgroup.topEquiv

/-- Action of `milnorPicQuotEquivOfSubsingleton f hg` on a coset `QuotientGroup.mk u`. -/
@[simp, grind =] lemma milnorPicQuotEquivOfSubsingleton_mk (f : A₁ →+* C) {g : A₂ →+* C}
    (hg : Function.Surjective g) [Subsingleton (CommRing.Pic A₁)] [Subsingleton (CommRing.Pic A₂)]
    (u : Cˣ) :
    milnorPicQuotEquivOfSubsingleton f hg (QuotientGroup.mk u) =
      milnorPicConnectingHom f hg u := by rfl

end MilnorPatching

end RingHom

/-! ### Functorial Picard isomorphisms and binary direct products -/

namespace CommRing.Pic

section RingEquiv

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- A ring isomorphism `R ≃+* S` induces a group isomorphism `CommRing.Pic R ≃* CommRing.Pic S`. -/
noncomputable def mapRingEquiv (e : R ≃+* S) : CommRing.Pic R ≃* CommRing.Pic S :=
  MonoidHom.toMulEquiv (CommRing.Pic.mapRingHom e.toRingHom)
    (CommRing.Pic.mapRingHom e.symm.toRingHom)
    (by rw [CommRing.Pic.mapRingHom_comp_mapRingHom, e.symm_toRingHom_comp_toRingHom,
      CommRing.Pic.mapRingHom_id])
    (by rw [CommRing.Pic.mapRingHom_comp_mapRingHom, e.toRingHom_comp_symm_toRingHom,
      CommRing.Pic.mapRingHom_id])

/-- Forward action of `CommRing.Pic.mapRingEquiv e` as `CommRing.Pic.mapRingHom e.toRingHom`. -/
@[simp, grind =] lemma mapRingEquiv_apply (e : R ≃+* S) (c : CommRing.Pic R) :
    mapRingEquiv e c = CommRing.Pic.mapRingHom e.toRingHom c := by rfl

/-- Inverse action of `CommRing.Pic.mapRingEquiv e` as
`CommRing.Pic.mapRingHom e.symm.toRingHom`. -/
@[simp, grind =] lemma mapRingEquiv_symm_apply (e : R ≃+* S) (c : CommRing.Pic S) :
    (mapRingEquiv e).symm c = CommRing.Pic.mapRingHom e.symm.toRingHom c := by rfl

end RingEquiv

section Prod

variable (R₁ R₂ : Type*) [CommRing R₁] [CommRing R₂]

/-- If `CommRing.Pic R₁` and `CommRing.Pic R₂` are trivial, `CommRing.Pic (R₁ × R₂)` is trivial. -/
scoped instance subsingleton_prod [Subsingleton (CommRing.Pic R₁)]
    [Subsingleton (CommRing.Pic R₂)] :
    Subsingleton (CommRing.Pic (R₁ × R₂)) := by
  let f : R₁ →+* PUnit.{1} :=
    { toFun _ := (), map_one' := rfl, map_mul' _ _ := rfl, map_zero' := rfl, map_add' _ _ := rfl }
  let g : R₂ →+* PUnit.{1} :=
    { toFun _ := (), map_one' := rfl, map_mul' _ _ := rfl, map_zero' := rfl, map_add' _ _ := rfl }
  have hquot : Subsingleton
      (PUnit.{1}ˣ ⧸ ((Units.map (f : R₁ →* PUnit.{1})).range ⊔
        (Units.map (g : R₂ →* PUnit.{1})).range)) :=
    ⟨fun x y ↦ Quotient.inductionOn₂' x y fun u v ↦ by rw [Subsingleton.elim u v]⟩
  have hsub : Subsingleton (CommRing.Pic (f.pullback g)) :=
    (RingHom.milnorPicQuotEquivOfSubsingleton f fun _ ↦ ⟨0, rfl⟩).toEquiv.symm.subsingleton
  exact (mapRingEquiv ⟨⟨fun x : f.pullback g ↦ x.1, fun y ↦ ⟨y, rfl⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩).toEquiv.symm.subsingleton

end Prod

end CommRing.Pic

/-! ### Split-node Milnor presentation and local Picard triviality -/

private def algPullbackRingEquiv {S A B C : Type*} [CommSemiring S] [Ring A] [Ring B] [Semiring C]
    [Algebra S A] [Algebra S B] [Algebra S C] (f : A →ₐ[S] C) (g : B →ₐ[S] C) :
    AlgHom.pullback f g ≃+* f.toRingHom.pullback g.toRingHom :=
  ⟨⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

namespace NodeAlgebra

open TauCeti (NodeAlgebra)
open TauCeti.NodeAlgebra (branchMap branchMap_injective branchValues branchValues_surjective
  coeff_zero_branchMap_fst mem_range_branchMap_iff nodeValue)

section SplitNode

open scoped CommRing.Pic

variable (R : Type*) [CommRing R]

/-- The split node `NodeAlgebra R 0 = R[x, y] / (x y)` is canonically isomorphic as an `R`-algebra
to the Milnor fiber product `R ×_{R × R} (R[X] × R[X])` along `Algebra.ofId R (R × R)` and
`branchValues R`. -/
noncomputable def pullbackAlgEquiv :
    NodeAlgebra R 0 ≃ₐ[R] AlgHom.pullback (Algebra.ofId R (R × R)) (branchValues R) := by
  let eRange : NodeAlgebra R 0 ≃ₗ[R] LinearMap.range (branchMap R).toLinearMap :=
    LinearEquiv.ofInjective (branchMap R).toLinearMap (branchMap_injective R)
  have heRange (p : LinearMap.range (branchMap R).toLinearMap) :
      branchMap R (eRange.symm p) = p.1 := by
    change eRange (eRange.symm p) = p.1; rw [eRange.apply_symm_apply]
  have hp_mem (p : AlgHom.pullback (Algebra.ofId R (R × R)) (branchValues R)) :
      p.1.2 ∈ LinearMap.range (branchMap R).toLinearMap := by
    change p.1.2 ∈ (branchMap R).range; rw [mem_range_branchMap_iff]
    have hp : algebraMap R (R × R) p.1.1 = branchValues R p.1.2 := p.2
    exact (by simpa using congrArg Prod.fst hp : p.1.1 = p.1.2.1.coeff 0).symm.trans
      (by simpa using congrArg Prod.snd hp)
  refine AlgEquiv.ofAlgHom
    { toFun z := ⟨(nodeValue R z, branchMap R z), by
        change algebraMap R (R × R) (nodeValue R z) = branchValues R (branchMap R z); ext <;> simp⟩
      map_one' := Subtype.ext (Prod.ext (map_one _) (map_one _))
      map_zero' := Subtype.ext (Prod.ext (map_zero _) (map_zero _))
      map_mul' _ _ := Subtype.ext (Prod.ext (map_mul _ _ _) (map_mul _ _ _))
      map_add' _ _ := Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
      commutes' r := Subtype.ext (Prod.ext ((nodeValue R).commutes r) ((branchMap R).commutes r)) }
    { toFun p := eRange.symm ⟨p.1.2, hp_mem p⟩
      map_one' := branchMap_injective R <| (heRange _).trans (map_one _).symm
      map_mul' _ _ := branchMap_injective R <| by rw [map_mul, heRange, heRange, heRange]; rfl
      map_zero' := branchMap_injective R <| (heRange _).trans (map_zero _).symm
      map_add' _ _ := branchMap_injective R <| by rw [map_add, heRange, heRange, heRange]; rfl
      commutes' r := branchMap_injective R <| (heRange _).trans ((branchMap R).commutes r).symm }
    (AlgHom.ext fun p ↦ Subtype.ext (Prod.ext
      (by change nodeValue R (eRange.symm ⟨p.1.2, hp_mem p⟩) = p.1.1
          have hp : algebraMap R (R × R) p.1.1 = branchValues R p.1.2 := p.2
          rw [← coeff_zero_branchMap_fst, heRange,
            (by simpa using congrArg Prod.fst hp : p.1.1 = p.1.2.1.coeff 0)])
      (heRange _)))
    (AlgHom.ext fun _ ↦ branchMap_injective R (heRange _))

/-- Underlying pair in `R × (R[X] × R[X])` of `pullbackAlgEquiv R z`. -/
@[simp, grind =] lemma coe_pullbackAlgEquiv_apply (z : NodeAlgebra R 0) :
    (pullbackAlgEquiv R z : R × (R[X] × R[X])) = (nodeValue R z, branchMap R z) := by
  simp [pullbackAlgEquiv]

/-- Applying `branchMap R` to `(pullbackAlgEquiv R).symm p` recovers the second coordinate
`p.1.2`. -/
@[simp, grind =] lemma branchMap_pullbackAlgEquiv_symm
    (p : AlgHom.pullback (Algebra.ofId R (R × R)) (branchValues R)) :
    branchMap R ((pullbackAlgEquiv R).symm p) = p.1.2 := by
  have h := congrArg (fun q : AlgHom.pullback (Algebra.ofId R (R × R)) (branchValues R) ↦ q.1.2)
    ((pullbackAlgEquiv R).apply_symm_apply p)
  rwa [coe_pullbackAlgEquiv_apply] at h

/-- Origin evaluation `branchValues R` is surjective on unit groups over every `CommRing R`. -/
theorem units_map_branchValues_surjective :
    Function.Surjective
      (Units.map ((branchValues R).toRingHom : R[X] × R[X] →* R × R)) := fun u ↦ by
  let u₁ : Rˣ := (MulEquiv.prodUnits u).1; let u₂ : Rˣ := (MulEquiv.prodUnits u).2
  let P : (R[X] × R[X])ˣ :=
    MulEquiv.prodUnits.symm (Units.map C.toMonoidHom u₁, Units.map C.toMonoidHom u₂)
  refine ⟨P, Units.ext ?_⟩
  have hP : (P : R[X] × R[X]) = (C (u₁ : R), C (u₂ : R)) := rfl
  change branchValues R (P : R[X] × R[X]) = (u : R × R); rw [hP]; ext <;> simp [u₁, u₂] <;> rfl

/-- The Milnor connecting homomorphism for `NodeAlgebra R 0` is trivial over every `CommRing R`. -/
theorem milnorPicConnectingHom_eq_one :
    RingHom.milnorPicConnectingHom (algebraMap R (R × R)) (branchValues_surjective R) = 1 := by
  ext u; obtain ⟨P, rfl⟩ := units_map_branchValues_surjective R u
  rw [MonoidHom.one_apply, ← MonoidHom.mem_ker, RingHom.ker_milnorPicConnectingHom]
  exact Subgroup.mem_sup_right ⟨P, rfl⟩

/-- When `CommRing.Pic R[X]` is trivial, `CommRing.Pic (R[X] × R[X])` is trivial. -/
theorem subsingleton_pic_prod_polynomial [Subsingleton (CommRing.Pic R[X])] :
    Subsingleton (CommRing.Pic (R[X] × R[X])) := inferInstance

/-- When `CommRing.Pic R` and `CommRing.Pic R[X]` are trivial (in particular when `R` is a field or
a unique factorization domain), `CommRing.Pic (NodeAlgebra R 0)` is trivial. -/
scoped instance subsingleton_pic [Subsingleton (CommRing.Pic R)]
    [Subsingleton (CommRing.Pic R[X])] :
    Subsingleton (CommRing.Pic (NodeAlgebra R 0)) := by
  let eq := RingHom.milnorPicQuotEquivOfSubsingleton (Algebra.ofId R (R × R)).toRingHom
    (branchValues_surjective R)
  have hsub : Subsingleton
      (CommRing.Pic ((Algebra.ofId R (R × R)).toRingHom.pullback (branchValues R).toRingHom)) :=
    ⟨fun a b ↦ by
      obtain ⟨x, rfl⟩ := eq.surjective a; obtain ⟨y, rfl⟩ := eq.surjective b
      refine Quotient.inductionOn₂' x y fun u v ↦ ?_
      change RingHom.milnorPicConnectingHom (algebraMap R (R × R)) (branchValues_surjective R) u =
        RingHom.milnorPicConnectingHom (algebraMap R (R × R)) (branchValues_surjective R) v
      rw [milnorPicConnectingHom_eq_one R]; rfl⟩
  exact (CommRing.Pic.mapRingEquiv ((pullbackAlgEquiv R).toRingEquiv.trans
    (algPullbackRingEquiv (Algebra.ofId R (R × R)) (branchValues R)))).toEquiv.subsingleton

/-- Over `ℚ`, the local split node `NodeAlgebra ℚ 0 = ℚ[x, y] / (x y)` has trivial Picard group. -/
theorem subsingleton_pic_rat : Subsingleton (CommRing.Pic (NodeAlgebra ℚ 0)) := inferInstance

end SplitNode

end NodeAlgebra

/-! ### Self-pinched nodal curve Milnor presentation and multiplicative Picard torus -/

namespace Polynomial

section PinchedNode

variable (R : Type*) [CommRing R]

/-- Simultaneous evaluation `ev_{0, 1} : R[X] →ₐ[R] R × R` sending `P ↦ (P.eval 0, P.eval 1)`. -/
noncomputable def evalZeroOne : R[X] →ₐ[R] R × R := (aeval (0 : R)).prod (aeval (1 : R))

/-- Pointwise evaluation `evalZeroOne R P = (P.eval 0, P.eval 1)`. -/
@[simp, grind =] lemma evalZeroOne_apply (P : R[X]) :
    evalZeroOne R P = (P.eval 0, P.eval 1) := by simp [evalZeroOne]

/-- Two-point evaluation `evalZeroOne R` is surjective over every commutative ring `R`. -/
theorem evalZeroOne_surjective : Function.Surjective (evalZeroOne R) := fun r ↦
  ⟨C r.1 + C (r.2 - r.1) * X, by ext <;> simp⟩

/-- Over every commutative ring `R`, `pinchedNodalSubalgebra R` (`{P ∈ R[X] | P(0) = P(1)}`) is
canonically isomorphic as an `R`-algebra to the Milnor fiber product `R ×_{R × R} R[X]` along
`Algebra.ofId R (R × R)` and `evalZeroOne R`. -/
noncomputable def pinchedNodalPullbackAlgEquiv :
    pinchedNodalSubalgebra R ≃ₐ[R] AlgHom.pullback (Algebra.ofId R (R × R)) (evalZeroOne R) :=
  AlgEquiv.ofAlgHom
    { toFun P := ⟨(P.1.eval 0, P.1), by
        have hP : P.1.eval 0 = P.1.eval 1 := mem_pinchedNodalSubalgebra_iff.mp P.2
        change algebraMap R (R × R) (P.1.eval 0) = evalZeroOne R P.1; ext <;> simp [hP]⟩
      map_one' := Subtype.ext (Prod.ext eval_one rfl)
      map_zero' := Subtype.ext (Prod.ext eval_zero rfl)
      map_mul' _ _ := Subtype.ext (Prod.ext eval_mul rfl)
      map_add' _ _ := Subtype.ext (Prod.ext eval_add rfl)
      commutes' _ := Subtype.ext (Prod.ext eval_C rfl) }
    ⟨⟨⟨⟨fun q ↦ ⟨q.1.2, by
        rw [mem_pinchedNodalSubalgebra_iff]
        have hq : algebraMap R (R × R) q.1.1 = evalZeroOne R q.1.2 := q.2
        exact (by simpa using congrArg Prod.fst hq : q.1.1 = q.1.2.eval 0).symm.trans
          (by simpa using congrArg Prod.snd hq)⟩, rfl⟩, fun _ _ ↦ rfl⟩, rfl, fun _ _ ↦ rfl⟩,
      fun _ ↦ rfl⟩
    (AlgHom.ext fun q ↦ Subtype.ext (Prod.ext
      (by change q.1.2.eval 0 = q.1.1
          have hq : algebraMap R (R × R) q.1.1 = evalZeroOne R q.1.2 := q.2
          simpa using (congrArg Prod.fst hq).symm)
      rfl))
    (AlgHom.ext fun _ ↦ rfl)

/-- Underlying pair in `R × R[X]` of `pinchedNodalPullbackAlgEquiv R P`. -/
@[simp, grind =] lemma coe_pinchedNodalPullbackAlgEquiv_apply (P : pinchedNodalSubalgebra R) :
    (pinchedNodalPullbackAlgEquiv R P : R × R[X]) = (P.1.eval 0, P.1) := by
  simp [pinchedNodalPullbackAlgEquiv]

/-- Underlying polynomial in `R[X]` of `(pinchedNodalPullbackAlgEquiv R).symm q`. -/
@[simp, grind =] lemma coe_pinchedNodalPullbackAlgEquiv_symm_apply
    (q : AlgHom.pullback (Algebra.ofId R (R × R)) (evalZeroOne R)) :
    ((pinchedNodalPullbackAlgEquiv R).symm q : R[X]) = q.1.2 := by rfl

/-- Evaluation at `0` on `pinchedNodalSubalgebra R` as a ring homomorphism to `R`. -/
noncomputable def pinchedNodalEvalZeroHom : pinchedNodalSubalgebra R →+* R :=
  (aeval (0 : R)).toRingHom.comp (pinchedNodalSubalgebra R).val.toRingHom

/-- Pointwise evaluation `pinchedNodalEvalZeroHom R P = P.1.eval 0`. -/
@[simp, grind =] lemma pinchedNodalEvalZeroHom_apply (P : pinchedNodalSubalgebra R) :
    pinchedNodalEvalZeroHom R P = P.1.eval 0 := by simp [pinchedNodalEvalZeroHom]

private noncomputable def pinchedNodalPullbackRingEquiv :
    pinchedNodalSubalgebra R ≃+* (algebraMap R (R × R)).pullback (evalZeroOne R).toRingHom :=
  (pinchedNodalPullbackAlgEquiv R).toRingEquiv.trans
    (algPullbackRingEquiv (Algebra.ofId R (R × R)) (evalZeroOne R))

private def offDiagUnitHom : Rˣ →* (R × R)ˣ :=
  MulEquiv.prodUnits.symm.toMonoidHom.comp (MonoidHom.inr Rˣ Rˣ)

private def unitRatioHom : (R × R)ˣ →* Rˣ where
  toFun u := (MulEquiv.prodUnits u).1⁻¹ * (MulEquiv.prodUnits u).2
  map_one' := by simp
  map_mul' _ _ := by
    simp only [map_mul, Prod.fst_mul, Prod.snd_mul, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]

private lemma ker_unitRatioHom :
    (unitRatioHom R).ker = (Units.map (algebraMap R (R × R) : R →* R × R)).range := by
  ext u; rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  refine ⟨fun hu ↦ ⟨(MulEquiv.prodUnits u).1, Units.ext (Prod.ext rfl ?_)⟩, ?_⟩
  · exact congrArg Units.val (inv_mul_eq_one.mp hu)
  · rintro ⟨r, rfl⟩; exact inv_mul_cancel r

private lemma unitRatioHom_offDiagUnitHom (r : Rˣ) :
    unitRatioHom R (offDiagUnitHom R r) = r := by simp [unitRatioHom, offDiagUnitHom]

/-- Multiplicative Picard torus map `Rˣ →* CommRing.Pic (pinchedNodalSubalgebra R)` via `(1, λ)`. -/
noncomputable def pinchedNodalTorusHom : Rˣ →* CommRing.Pic (pinchedNodalSubalgebra R) :=
  (CommRing.Pic.mapRingEquiv (pinchedNodalPullbackRingEquiv R).symm).toMonoidHom.comp <|
    (RingHom.milnorPicConnectingHom (algebraMap R (R × R)) (evalZeroOne_surjective R)).comp
      (MulEquiv.prodUnits.symm.toMonoidHom.comp (MonoidHom.inr Rˣ Rˣ))

/-- Pointwise description of `pinchedNodalTorusHom R r` via `milnorPicConnectingHom` at `(1, r)`. -/
@[grind =] lemma pinchedNodalTorusHom_apply (r : Rˣ) : pinchedNodalTorusHom R r =
    CommRing.Pic.mapRingHom (pinchedNodalPullbackAlgEquiv R).symm.toRingEquiv.toRingHom
      (RingHom.milnorPicConnectingHom (algebraMap R (R × R)) (evalZeroOne_surjective R)
        (MulEquiv.prodUnits.symm (1, r))) := by
  change CommRing.Pic.mapRingHom (pinchedNodalPullbackRingEquiv R).symm.toRingHom _ = _; congr 2

section Reduced

variable [IsReduced R]

/-- Over a reduced commutative ring `R`, every polynomial unit is constant, so `evalZeroOne R` maps
`R[X]ˣ` onto the diagonal unit subgroup `Δ(Rˣ) ≤ (R × R)ˣ`. -/
theorem range_units_map_evalZeroOne :
    (Units.map ((evalZeroOne R).toRingHom : R[X] →* R × R)).range =
      (Units.map (algebraMap R (R × R) : R →* R × R)).range := by
  ext u; simp only [MonoidHom.mem_range]; refine ⟨?_, ?_⟩
  · rintro ⟨P, rfl⟩
    obtain ⟨⟨r, hr⟩, hnil⟩ := Polynomial.isUnit_iff_coeff_isUnit_isNilpotent.mp P.isUnit
    have hP_eq : (P : R[X]) = C (r : R) := by
      ext (_ | n); · simp [hr]
      · simp [(hnil (n + 1) (Nat.succ_ne_zero n)).eq_zero]
    exact ⟨r, Units.ext <| by
      change algebraMap R (R × R) (r : R) = evalZeroOne R (P : R[X]); rw [hP_eq]; ext <;> simp⟩
  · rintro ⟨r, rfl⟩; exact ⟨Units.map C.toMonoidHom r, Units.ext <| by
      change evalZeroOne R (C (r : R)) = algebraMap R (R × R) (r : R); ext <;> simp⟩

/-- Over reduced `R`, the unit subgroup generated by `Δ(Rˣ)` and `evalZeroOne(R[X]ˣ)` is `Δ(Rˣ)`. -/
theorem pinchedNodalUnitsSup_eq_range_diag :
    (Units.map (algebraMap R (R × R) : R →* R × R)).range ⊔
        (Units.map ((evalZeroOne R).toRingHom : R[X] →* R × R)).range =
      (Units.map (algebraMap R (R × R) : R →* R × R)).range := by
  rw [range_units_map_evalZeroOne, sup_idem]

/-- Over any reduced commutative ring `R`, `pinchedNodalTorusHom R` is injective. -/
theorem pinchedNodalTorusHom_injective : Function.Injective (pinchedNodalTorusHom R) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro r hr
  have hconn : RingHom.milnorPicConnectingHom (algebraMap R (R × R)) (evalZeroOne_surjective R)
        (offDiagUnitHom R r) = 1 :=
    (CommRing.Pic.mapRingEquiv (pinchedNodalPullbackRingEquiv R).symm).injective
      ((MonoidHom.mem_ker.mp hr).trans (map_one _).symm)
  have hmem : offDiagUnitHom R r ∈ (Units.map (algebraMap R (R × R) : R →* R × R)).range := by
    rw [← pinchedNodalUnitsSup_eq_range_diag R, ← RingHom.ker_milnorPicConnectingHom]; exact hconn
  rwa [← ker_unitRatioHom R, MonoidHom.mem_ker, unitRatioHom_offDiagUnitHom] at hmem

/-- Over any reduced commutative ring `R`, the image of `pinchedNodalTorusHom R` is the kernel of
scalar extension `Pic(pinchedNodalSubalgebra R) → Pic R × Pic R[X]` along evaluation at `0` and
the ambient inclusion into `R[X]`. -/
theorem range_pinchedNodalTorusHom :
    (pinchedNodalTorusHom R).range =
      ((CommRing.Pic.mapRingHom (pinchedNodalEvalZeroHom R)).prod
        (CommRing.Pic.mapRingHom (pinchedNodalSubalgebra R).val.toRingHom)).ker := by
  let e := pinchedNodalPullbackRingEquiv R
  let conn := RingHom.milnorPicConnectingHom (algebraMap R (R × R)) (evalZeroOne_surjective R)
  have hf_comp : ((algebraMap R (R × R)).pullbackFst (evalZeroOne R).toRingHom).comp e.toRingHom =
      pinchedNodalEvalZeroHom R := RingHom.ext fun P ↦ by
    change ((pinchedNodalPullbackAlgEquiv R P : R × R[X])).1 = P.1.eval 0; simp
  have hg_comp : ((algebraMap R (R × R)).pullbackSnd (evalZeroOne R).toRingHom).comp e.toRingHom =
      (pinchedNodalSubalgebra R).val.toRingHom := RingHom.ext fun P ↦ by
    change ((pinchedNodalPullbackAlgEquiv R P : R × R[X])).2 = P.1; simp
  have hrange_eq : (conn.comp (offDiagUnitHom R)).range = conn.range := by
    refine le_antisymm (by rintro _ ⟨r, rfl⟩; exact ⟨offDiagUnitHom R r, rfl⟩) ?_
    rintro _ ⟨u, rfl⟩; refine ⟨unitRatioHom R u, ?_⟩
    have hk : u * (offDiagUnitHom R (unitRatioHom R u))⁻¹ ∈ conn.ker := by
      rw [RingHom.ker_milnorPicConnectingHom, pinchedNodalUnitsSup_eq_range_diag,
        ← ker_unitRatioHom R, MonoidHom.mem_ker, map_mul, map_inv, unitRatioHom_offDiagUnitHom,
        mul_inv_cancel]
    have h1 : conn (u * (offDiagUnitHom R (unitRatioHom R u))⁻¹) = 1 := hk
    rw [map_mul, map_inv, mul_inv_eq_one] at h1; exact h1.symm
  ext M; rw [MonoidHom.mem_range, MonoidHom.mem_ker, MonoidHom.prod_apply, Prod.ext_iff]
  have hr (r : Rˣ) : pinchedNodalTorusHom R r =
      (CommRing.Pic.mapRingEquiv e).symm (conn (offDiagUnitHom R r)) := by rfl
  have hM : (∃ r, pinchedNodalTorusHom R r = M) ↔ CommRing.Pic.mapRingEquiv e M ∈ conn.range := by
    rw [← hrange_eq, MonoidHom.mem_range]; simp_rw [hr, MulEquiv.symm_apply_eq]; rfl
  rw [hM, RingHom.range_milnorPicConnectingHom, MonoidHom.mem_ker, MonoidHom.prod_apply,
    Prod.ext_iff]
  simp only [CommRing.Pic.mapRingEquiv_apply, CommRing.Pic.mapRingHom_mapRingHom, hf_comp, hg_comp,
    Prod.fst_one, Prod.snd_one]

/-- When `R` is reduced and both `Pic(R)` and `Pic(R[X])` are trivial (in particular over any field
or unique factorization domain), `pinchedNodalTorusHom R` promotes to a full group isomorphism
`Rˣ ≃* CommRing.Pic (pinchedNodalSubalgebra R)`. -/
noncomputable def pinchedNodalPicEquivUnits
    [Subsingleton (CommRing.Pic R)] [Subsingleton (CommRing.Pic R[X])] :
    Rˣ ≃* CommRing.Pic (pinchedNodalSubalgebra R) :=
  MulEquiv.ofBijective (pinchedNodalTorusHom R) ⟨pinchedNodalTorusHom_injective R, fun M ↦ by
    have hmem : M ∈ ((CommRing.Pic.mapRingHom (pinchedNodalEvalZeroHom R)).prod
        (CommRing.Pic.mapRingHom (pinchedNodalSubalgebra R).val.toRingHom)).ker :=
      Subsingleton.elim _ _
    rwa [← range_pinchedNodalTorusHom R] at hmem⟩

/-- Forward evaluation of `pinchedNodalPicEquivUnits R` agrees with `pinchedNodalTorusHom R`. -/
@[simp, grind =] lemma pinchedNodalPicEquivUnits_apply
    [Subsingleton (CommRing.Pic R)] [Subsingleton (CommRing.Pic R[X])] (r : Rˣ) :
    pinchedNodalPicEquivUnits R r = pinchedNodalTorusHom R r := by rfl

end Reduced

/-- Over `ℚ`, `pinchedNodalTorusHom ℚ 2 ≠ 1` in `CommRing.Pic (pinchedNodalSubalgebra ℚ)`. -/
theorem pinchedNodalTorusHom_rat_two_ne_one :
    pinchedNodalTorusHom ℚ (Units.mk0 (2 : ℚ) (by norm_num)) ≠ 1 := fun h ↦ by
  have hval : (2 : ℚ) = 1 :=
    congrArg Units.val (pinchedNodalTorusHom_injective ℚ (h.trans (map_one _).symm))
  norm_num at hval

/-- Over `ℚ`, `CommRing.Pic (pinchedNodalSubalgebra ℚ)` is nontrivial (unlike `NodeAlgebra ℚ 0`). -/
noncomputable scoped instance nontrivial_pic_pinchedNodalSubalgebra_rat :
    Nontrivial (CommRing.Pic (pinchedNodalSubalgebra ℚ)) :=
  ⟨⟨pinchedNodalTorusHom ℚ (Units.mk0 (2 : ℚ) (by norm_num)), 1,
    pinchedNodalTorusHom_rat_two_ne_one⟩⟩

end PinchedNode

end Polynomial
