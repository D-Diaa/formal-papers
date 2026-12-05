module

public import Mathlib.RingTheory.Coalgebra.Basic
public import PaperLib.Algebra.NonAssociative.BiHomAlgebra.Basic

/-!
# Unitary BiHom-Algebras and BiHom-Coalgebras

Foundational theory of units in BiHom-algebras, BiHom-coalgebras, comultiplicativity,
BiHom-coassociativity, regularity, counits, morphisms and equivalences of BiHom-coalgebras,
the bridge from ordinary coalgebras, Yau cotwisting, and concrete witnesses on `ℤ × ℤ` over a
commutative ring `R`. All results use only the standard Lean axioms.

## Main declarations

- `PaperLib.BiHomAlgebra.IsUnit`, `PaperLib.BiHomAlgebra.IsUnit.unique`,
  `PaperLib.BiHomAlgebra.IsUnit.yauTwist`, `PaperLib.BiHomAlgebra.isUnit_ofNonUnitalAlg_one`,
  `PaperLib.BiHomAlgebra.isUnit_ofNonUnitalAlgTwist_one`,
  `PaperLib.BiHomAlgebra.isUnit_ofNonUnitalAlgTwist_algHom_one`: units in BiHom-algebras.
- `PaperLib.BiHomCoalgebra`, `PaperLib.BiHomCoalgebra.IsComultiplicative`,
  `PaperLib.BiHomCoalgebra.IsBiHomCoassociative`, `PaperLib.BiHomCoalgebra.IsRegular`,
  `PaperLib.BiHomCoalgebra.IsCounit`, `PaperLib.BiHomCoalgebra.IsCounit.unique`:
  BiHom-coalgebras, axioms, regularity, and counits.
- `PaperLib.BiHomCoalgebraHom`, `PaperLib.BiHomCoalgebraEquiv`: morphisms and equivalences of
  BiHom-coalgebras.
- `PaperLib.BiHomCoalgebra.ofCoalgebra`, `PaperLib.BiHomCoalgebra.yauCotwist`,
  `PaperLib.BiHomCoalgebra.ofCoalgebraTwist`: ordinary coalgebra embedding and Yau cotwisting.
- `PaperLib.BiHomCoalgebra.Examples`: nontrivial positive and negative witnesses on `ℤ × ℤ`.
-/

public section

namespace PaperLib

universe u v w

open scoped TensorProduct

/-! ### 1. Unitary BiHom-Algebras -/

namespace BiHomAlgebra

section Unitary
variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
variable {B : Type w} [AddCommGroup B] [Module R B]

/-- An element `e : A` is a *unit* of `H = (A, μ, α, β)` if `α e = e`, `β e = e`,
`a * e = α a`, and `e * a = β a` for all `a : A`. -/
def IsUnit (H : BiHomAlgebra R A) (e : A) : Prop :=
  H.leftTwist e = e ∧ H.rightTwist e = e ∧
    (∀ a : A, H.mul a e = H.leftTwist a) ∧ (∀ a : A, H.mul e a = H.rightTwist a)

/-- Definitional unfolding of `BiHomAlgebra.IsUnit`. -/
theorem isUnit_def (H : BiHomAlgebra R A) (e : A) :
    H.IsUnit e ↔ H.leftTwist e = e ∧ H.rightTwist e = e ∧
      (∀ a : A, H.mul a e = H.leftTwist a) ∧ (∀ a : A, H.mul e a = H.rightTwist a) :=
  Iff.rfl

/-- Characterization of `BiHomAlgebra.IsUnit`. -/
@[grind =] theorem isUnit_iff (H : BiHomAlgebra R A) (e : A) :
    H.IsUnit e ↔ H.leftTwist e = e ∧ H.rightTwist e = e ∧
      (∀ a : A, H.mul a e = H.leftTwist a) ∧ (∀ a : A, H.mul e a = H.rightTwist a) :=
  isUnit_def H e

/-- A BiHom-algebra unit is fixed by `leftTwist`. -/
theorem IsUnit.leftTwist_eq {H : BiHomAlgebra R A} {e : A} (he : H.IsUnit e) :
    H.leftTwist e = e := he.1

/-- A BiHom-algebra unit is fixed by `rightTwist`. -/
theorem IsUnit.rightTwist_eq {H : BiHomAlgebra R A} {e : A} (he : H.IsUnit e) :
    H.rightTwist e = e := he.2.1

/-- Right multiplication by a unit applies `leftTwist`: `a * e = α a`. -/
theorem IsUnit.mul_unit {H : BiHomAlgebra R A} {e : A} (he : H.IsUnit e) (a : A) :
    H.mul a e = H.leftTwist a := he.2.2.1 a

/-- Left multiplication by a unit applies `rightTwist`: `e * a = β a`. -/
theorem IsUnit.unit_mul {H : BiHomAlgebra R A} {e : A} (he : H.IsUnit e) (a : A) :
    H.mul e a = H.rightTwist a := he.2.2.2 a

/-- A BiHom-algebra has at most one unit element. -/
theorem IsUnit.unique {H : BiHomAlgebra R A} {e₁ e₂ : A}
    (h₁ : H.IsUnit e₁) (h₂ : H.IsUnit e₂) : e₁ = e₂ := by
  calc e₁ = H.leftTwist e₁ := h₁.leftTwist_eq.symm
    _ = H.mul e₁ e₂ := (h₂.mul_unit e₁).symm
    _ = H.rightTwist e₂ := h₁.unit_mul e₂
    _ = e₂ := h₂.rightTwist_eq

/-- Surjective BiHom-algebra morphisms preserve units. -/
theorem IsUnit.map_surjective {H₁ : BiHomAlgebra R A} {H₂ : BiHomAlgebra R B}
    (f : BiHomAlgebraHom H₁ H₂) (hf : Function.Surjective f) {e : A} (he : H₁.IsUnit e) :
    H₂.IsUnit (f e) := by
  refine ⟨?_, ?_, fun b ↦ ?_, fun b ↦ ?_⟩
  · rw [← f.map_leftTwist, he.leftTwist_eq]
  · rw [← f.map_rightTwist, he.rightTwist_eq]
  · obtain ⟨a, rfl⟩ := hf b; rw [← f.map_mul, he.mul_unit, f.map_leftTwist]
  · obtain ⟨a, rfl⟩ := hf b; rw [← f.map_mul, he.unit_mul, f.map_rightTwist]

/-- BiHom-algebra equivalences preserve and reflect units. -/
theorem isUnit_map_equiv {H₁ : BiHomAlgebra R A} {H₂ : BiHomAlgebra R B}
    (e : BiHomAlgebraEquiv H₁ H₂) (x : A) : H₂.IsUnit (e x) ↔ H₁.IsUnit x := by
  constructor
  · intro hx
    have he := hx.map_surjective e.symm.toBiHomAlgebraHom (fun a ↦ ⟨e a, e.symm_apply_apply a⟩)
    change H₁.IsUnit (e.symm (e x)) at he
    simpa [e.symm_apply_apply] using he
  · exact fun hx ↦
      hx.map_surjective e.toBiHomAlgebraHom (fun b ↦ ⟨e.symm b, e.apply_symm_apply b⟩)

/-- Yau twisting preserves a unit fixed by both twisting endomorphisms. -/
theorem IsUnit.yauTwist {H : BiHomAlgebra R A} (α' β' : BiHomAlgebraHom H H)
    (hcomm : ∀ a : A, α' (β' a) = β' (α' a)) {e : A} (he : H.IsUnit e)
    (hα : α' e = e) (hβ : β' e = e) : (H.yauTwist α' β' hcomm).IsUnit e := by
  refine ⟨?_, ?_, fun a ↦ ?_, fun a ↦ ?_⟩
  · simp [hα, he.leftTwist_eq]
  · simp [hβ, he.rightTwist_eq]
  · simp [hβ, he.mul_unit]
  · simp [hα, he.unit_mul]
end Unitary

section OrdinaryUnitary
variable (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A]
/-- In an ordinary unital associative `R`-algebra, `1` is a unit of `ofNonUnitalAlg R A`. -/
theorem isUnit_ofNonUnitalAlg_one : (ofNonUnitalAlg R A).IsUnit (1 : A) := by
  refine ⟨rfl, rfl, fun a ↦ ?_, fun a ↦ ?_⟩
  · simp [ofNonUnitalAlg_mul, ofNonUnitalAlg_leftTwist]
  · simp [ofNonUnitalAlg_mul, ofNonUnitalAlg_rightTwist]
variable {R A}
/-- Yau twisting an ordinary unital `R`-algebra by commuting endomorphisms fixing `1` keeps
`1` as a BiHom-algebra unit. -/
theorem isUnit_ofNonUnitalAlgTwist_one (α' β' : A →ₙₐ[R] A)
    (hcomm : ∀ a : A, α' (β' a) = β' (α' a)) (hα : α' 1 = 1) (hβ : β' 1 = 1) :
    (ofNonUnitalAlgTwist α' β' hcomm).IsUnit (1 : A) :=
  (isUnit_ofNonUnitalAlg_one R A).yauTwist (endOfNonUnitalAlgHom α') (endOfNonUnitalAlgHom β')
    hcomm hα hβ

/-- Yau twisting an ordinary unital `R`-algebra by commuting unital algebra endomorphisms
`α', β' : A →ₐ[R] A` keeps `1` as a BiHom-algebra unit. -/
theorem isUnit_ofNonUnitalAlgTwist_algHom_one (α' β' : A →ₐ[R] A)
    (hcomm : ∀ a : A, α' (β' a) = β' (α' a)) :
    (ofNonUnitalAlgTwist (α' : A →ₙₐ[R] A) (β' : A →ₙₐ[R] A) hcomm).IsUnit (1 : A) :=
  isUnit_ofNonUnitalAlgTwist_one (α' : A →ₙₐ[R] A) (β' : A →ₙₐ[R] A) hcomm
    (map_one α') (map_one β')
end OrdinaryUnitary
end BiHomAlgebra

/-! ### 2. BiHom-Coalgebras, Coassociativity, Comultiplicativity, Regularity, and Counits -/

section BiHomCoalgebra

/-- A *BiHom-coalgebra* over a commutative ring `R` is a BiHom-module `(C, ψ, ω)` equipped with
an `R`-linear comultiplication `comul : C →ₗ[R] C ⊗[R] C`. -/
@[ext]
structure BiHomCoalgebra (R : Type u) (C : Type v) [CommRing R] [AddCommGroup C] [Module R C]
    extends BiHomModule R C where
  /-- The `R`-linear comultiplication `Δ : C →ₗ[R] C ⊗[R] C`. -/
  comul : C →ₗ[R] C ⊗[R] C

namespace BiHomCoalgebra
variable {R : Type u} [CommRing R] {C : Type v} [AddCommGroup C] [Module R C]

/-- Inhabited instance on `BiHomCoalgebra R C` (identity twists and zero comultiplication). -/
instance instInhabited : Inhabited (BiHomCoalgebra R C) :=
  ⟨{ leftTwist := LinearMap.id, rightTwist := LinearMap.id, comm_twist' := fun _ ↦ rfl,
     comul := 0 }⟩

/-- A BiHom-coalgebra `H = (C, Δ, ψ, ω)` is *comultiplicative* if `(ψ ⊗ ψ) ∘ Δ = Δ ∘ ψ` and
`(ω ⊗ ω) ∘ Δ = Δ ∘ ω`. -/
class IsComultiplicative (H : BiHomCoalgebra R C) : Prop where
  /-- Left twist intertwines comultiplication: `(ψ ⊗ ψ) ∘ Δ = Δ ∘ ψ`. -/
  map_comul_left :
    TensorProduct.map H.leftTwist H.leftTwist ∘ₗ H.comul = H.comul ∘ₗ H.leftTwist
  /-- Right twist intertwines comultiplication: `(ω ⊗ ω) ∘ Δ = Δ ∘ ω`. -/
  map_comul_right :
    TensorProduct.map H.rightTwist H.rightTwist ∘ₗ H.comul = H.comul ∘ₗ H.rightTwist

/-- Characterization of `BiHomCoalgebra.IsComultiplicative`. -/
@[grind =] theorem isComultiplicative_iff (H : BiHomCoalgebra R C) :
    H.IsComultiplicative ↔
      (TensorProduct.map H.leftTwist H.leftTwist ∘ₗ H.comul = H.comul ∘ₗ H.leftTwist) ∧
      (TensorProduct.map H.rightTwist H.rightTwist ∘ₗ H.comul = H.comul ∘ₗ H.rightTwist) :=
  ⟨fun h ↦ ⟨h.map_comul_left, h.map_comul_right⟩, fun ⟨hl, hr⟩ ↦ ⟨hl, hr⟩⟩

/-- Left-twist comultiplicativity in point-free form: `(ψ ⊗ ψ) ∘ Δ = Δ ∘ ψ`. -/
@[simp, grind =] theorem IsComultiplicative.leftTwist_comul {H : BiHomCoalgebra R C}
    [H.IsComultiplicative] :
    TensorProduct.map H.leftTwist H.leftTwist ∘ₗ H.comul = H.comul ∘ₗ H.leftTwist :=
  IsComultiplicative.map_comul_left

/-- Right-twist comultiplicativity in point-free form: `(ω ⊗ ω) ∘ Δ = Δ ∘ ω`. -/
@[simp, grind =] theorem IsComultiplicative.rightTwist_comul {H : BiHomCoalgebra R C}
    [H.IsComultiplicative] :
    TensorProduct.map H.rightTwist H.rightTwist ∘ₗ H.comul = H.comul ∘ₗ H.rightTwist :=
  IsComultiplicative.map_comul_right

/-- Left-twist comultiplicativity evaluated at `c : C`. -/
@[simp, grind =] theorem IsComultiplicative.leftTwist_comul_apply {H : BiHomCoalgebra R C}
    [H.IsComultiplicative] (c : C) :
    TensorProduct.map H.leftTwist H.leftTwist (H.comul c) = H.comul (H.leftTwist c) :=
  LinearMap.congr_fun IsComultiplicative.leftTwist_comul c

/-- Right-twist comultiplicativity evaluated at `c : C`. -/
@[simp, grind =] theorem IsComultiplicative.rightTwist_comul_apply {H : BiHomCoalgebra R C}
    [H.IsComultiplicative] (c : C) :
    TensorProduct.map H.rightTwist H.rightTwist (H.comul c) = H.comul (H.rightTwist c) :=
  LinearMap.congr_fun IsComultiplicative.rightTwist_comul c

/-- A BiHom-coalgebra `H = (C, Δ, ψ, ω)` is *BiHom-coassociative* if
`assoc ∘ (Δ ⊗ ψ) ∘ Δ = (ω ⊗ Δ) ∘ Δ`. -/
class IsBiHomCoassociative (H : BiHomCoalgebra R C) : Prop where
  /-- BiHom-coassociativity: `assoc ∘ ((Δ ⊗ ψ) ∘ Δ) = (ω ⊗ Δ) ∘ Δ`. -/
  coassoc :
    (TensorProduct.assoc R C C C).toLinearMap ∘ₗ
        TensorProduct.map H.comul H.leftTwist ∘ₗ H.comul =
      TensorProduct.map H.rightTwist H.comul ∘ₗ H.comul

/-- Characterization of `BiHomCoalgebra.IsBiHomCoassociative`. -/
@[grind =] theorem isBiHomCoassociative_iff (H : BiHomCoalgebra R C) :
    H.IsBiHomCoassociative ↔
      (TensorProduct.assoc R C C C).toLinearMap ∘ₗ
          TensorProduct.map H.comul H.leftTwist ∘ₗ H.comul =
        TensorProduct.map H.rightTwist H.comul ∘ₗ H.comul :=
  ⟨fun h ↦ h.coassoc, fun h ↦ ⟨h⟩⟩

/-- BiHom-coassociativity evaluated at `c : C`. -/
@[simp, grind =] theorem IsBiHomCoassociative.coassoc_apply {H : BiHomCoalgebra R C}
    [H.IsBiHomCoassociative] (c : C) :
    TensorProduct.assoc R C C C (TensorProduct.map H.comul H.leftTwist (H.comul c)) =
      TensorProduct.map H.rightTwist H.comul (H.comul c) :=
  LinearMap.congr_fun IsBiHomCoassociative.coassoc c

/-- Symmetric BiHom-coassociativity evaluated at `c : C`. -/
@[simp] theorem IsBiHomCoassociative.coassoc_symm_apply {H : BiHomCoalgebra R C}
    [H.IsBiHomCoassociative] (c : C) :
    (TensorProduct.assoc R C C C).symm (TensorProduct.map H.rightTwist H.comul (H.comul c)) =
      TensorProduct.map H.comul H.leftTwist (H.comul c) := by
  rw [(TensorProduct.assoc R C C C).symm_apply_eq, IsBiHomCoassociative.coassoc_apply]

/-- Symmetric BiHom-coassociativity in point-free form. -/
theorem IsBiHomCoassociative.coassoc_symm {H : BiHomCoalgebra R C} [H.IsBiHomCoassociative] :
    (TensorProduct.assoc R C C C).symm.toLinearMap ∘ₗ
        TensorProduct.map H.rightTwist H.comul ∘ₗ H.comul =
      TensorProduct.map H.comul H.leftTwist ∘ₗ H.comul :=
  LinearMap.ext IsBiHomCoassociative.coassoc_symm_apply

/-- A BiHom-coalgebra `H` is *regular* if it is comultiplicative and both twists are bijective. -/
class IsRegular (H : BiHomCoalgebra R C) : Prop extends
    H.IsComultiplicative, H.toBiHomModule.IsRegular

/-- Characterization of `BiHomCoalgebra.IsRegular`. -/
theorem isRegular_iff (H : BiHomCoalgebra R C) :
    H.IsRegular ↔ H.IsComultiplicative ∧ H.toBiHomModule.IsRegular :=
  ⟨fun h ↦ ⟨h.toIsComultiplicative, h.toIsRegular⟩, fun ⟨hm, hr⟩ ↦ { hm, hr with }⟩

private theorem inv_comul_apply (tw inv : C →ₗ[R] C) (comul : C →ₗ[R] C ⊗[R] C)
    (htw : ∀ c : C, tw (inv c) = c) (hinv : ∀ c : C, inv (tw c) = c)
    (hcomul : ∀ c : C, TensorProduct.map tw tw (comul c) = comul (tw c)) (c : C) :
    TensorProduct.map inv inv (comul c) = comul (inv c) := by
  have hid : inv ∘ₗ tw = LinearMap.id := LinearMap.ext hinv
  calc TensorProduct.map inv inv (comul c)
      = TensorProduct.map inv inv (comul (tw (inv c))) := by rw [htw]
    _ = TensorProduct.map inv inv (TensorProduct.map tw tw (comul (inv c))) := by rw [hcomul]
    _ = TensorProduct.map (inv ∘ₗ tw) (inv ∘ₗ tw) (comul (inv c)) := by rw [TensorProduct.map_map]
    _ = comul (inv c) := by rw [hid, TensorProduct.map_id, LinearMap.id_apply]

/-- The inverse `ψ⁻¹` of a regular BiHom-coalgebra intertwines comultiplication at `c : C`. -/
@[simp, grind =] theorem IsRegular.leftInv_comul_apply {H : BiHomCoalgebra R C} [H.IsRegular]
    (c : C) :
    TensorProduct.map H.toBiHomModule.leftInv H.toBiHomModule.leftInv (H.comul c) =
      H.comul (H.toBiHomModule.leftInv c) :=
  inv_comul_apply H.leftTwist H.toBiHomModule.leftInv H.comul
    H.toBiHomModule.leftTwist_leftInv H.toBiHomModule.leftInv_leftTwist
    IsComultiplicative.leftTwist_comul_apply c

/-- The inverse `ψ⁻¹` of a regular BiHom-coalgebra intertwines comultiplication. -/
theorem IsRegular.leftInv_comul {H : BiHomCoalgebra R C} [H.IsRegular] :
    TensorProduct.map H.toBiHomModule.leftInv H.toBiHomModule.leftInv ∘ₗ H.comul =
      H.comul ∘ₗ H.toBiHomModule.leftInv :=
  LinearMap.ext IsRegular.leftInv_comul_apply

/-- The inverse `ω⁻¹` of a regular BiHom-coalgebra intertwines comultiplication at `c : C`. -/
@[simp, grind =] theorem IsRegular.rightInv_comul_apply {H : BiHomCoalgebra R C} [H.IsRegular]
    (c : C) :
    TensorProduct.map H.toBiHomModule.rightInv H.toBiHomModule.rightInv (H.comul c) =
      H.comul (H.toBiHomModule.rightInv c) :=
  inv_comul_apply H.rightTwist H.toBiHomModule.rightInv H.comul
    H.toBiHomModule.rightTwist_rightInv H.toBiHomModule.rightInv_rightTwist
    IsComultiplicative.rightTwist_comul_apply c

/-- The inverse `ω⁻¹` of a regular BiHom-coalgebra intertwines comultiplication. -/
theorem IsRegular.rightInv_comul {H : BiHomCoalgebra R C} [H.IsRegular] :
    TensorProduct.map H.toBiHomModule.rightInv H.toBiHomModule.rightInv ∘ₗ H.comul =
      H.comul ∘ₗ H.toBiHomModule.rightInv :=
  LinearMap.ext IsRegular.rightInv_comul_apply

/-- An `R`-linear form `ε : C →ₗ[R] R` is a *counit* of `H = (C, Δ, ψ, ω)` if
`ε ∘ ψ = ε`, `ε ∘ ω = ε`, `(id ⊗ ε) ∘ Δ = ω`, and `(ε ⊗ id) ∘ Δ = ψ`. -/
def IsCounit (H : BiHomCoalgebra R C) (ε : C →ₗ[R] R) : Prop :=
  ε ∘ₗ H.leftTwist = ε ∧ ε ∘ₗ H.rightTwist = ε ∧
    (TensorProduct.rid R C).toLinearMap ∘ₗ ε.lTensor C ∘ₗ H.comul = H.rightTwist ∧
    (TensorProduct.lid R C).toLinearMap ∘ₗ ε.rTensor C ∘ₗ H.comul = H.leftTwist

/-- Definitional unfolding of `BiHomCoalgebra.IsCounit`. -/
theorem isCounit_def (H : BiHomCoalgebra R C) (ε : C →ₗ[R] R) :
    H.IsCounit ε ↔
      ε ∘ₗ H.leftTwist = ε ∧ ε ∘ₗ H.rightTwist = ε ∧
      (TensorProduct.rid R C).toLinearMap ∘ₗ ε.lTensor C ∘ₗ H.comul = H.rightTwist ∧
      (TensorProduct.lid R C).toLinearMap ∘ₗ ε.rTensor C ∘ₗ H.comul = H.leftTwist :=
  Iff.rfl

/-- Characterization of `BiHomCoalgebra.IsCounit`. -/
@[grind =] theorem isCounit_iff (H : BiHomCoalgebra R C) (ε : C →ₗ[R] R) :
    H.IsCounit ε ↔
      ε ∘ₗ H.leftTwist = ε ∧ ε ∘ₗ H.rightTwist = ε ∧
      (TensorProduct.rid R C).toLinearMap ∘ₗ ε.lTensor C ∘ₗ H.comul = H.rightTwist ∧
      (TensorProduct.lid R C).toLinearMap ∘ₗ ε.rTensor C ∘ₗ H.comul = H.leftTwist :=
  isCounit_def H ε

/-- A counit is invariant under `leftTwist`: `ε ∘ ψ = ε`. -/
theorem IsCounit.comp_leftTwist {H : BiHomCoalgebra R C} {ε : C →ₗ[R] R} (hε : H.IsCounit ε) :
    ε ∘ₗ H.leftTwist = ε := hε.1

/-- Pointwise invariance of a counit under `leftTwist`: `ε (ψ c) = ε c`. -/
theorem IsCounit.apply_leftTwist {H : BiHomCoalgebra R C} {ε : C →ₗ[R] R} (hε : H.IsCounit ε)
    (c : C) : ε (H.leftTwist c) = ε c := LinearMap.congr_fun hε.comp_leftTwist c

/-- A counit is invariant under `rightTwist`: `ε ∘ ω = ε`. -/
theorem IsCounit.comp_rightTwist {H : BiHomCoalgebra R C} {ε : C →ₗ[R] R} (hε : H.IsCounit ε) :
    ε ∘ₗ H.rightTwist = ε := hε.2.1

/-- Pointwise invariance of a counit under `rightTwist`: `ε (ω c) = ε c`. -/
theorem IsCounit.apply_rightTwist {H : BiHomCoalgebra R C} {ε : C →ₗ[R] R} (hε : H.IsCounit ε)
    (c : C) : ε (H.rightTwist c) = ε c := LinearMap.congr_fun hε.comp_rightTwist c

/-- Right counitality: `(id ⊗ ε) ∘ Δ = ω`. -/
theorem IsCounit.rid_lTensor_comul {H : BiHomCoalgebra R C} {ε : C →ₗ[R] R}
    (hε : H.IsCounit ε) :
    (TensorProduct.rid R C).toLinearMap ∘ₗ ε.lTensor C ∘ₗ H.comul = H.rightTwist := hε.2.2.1

/-- Pointwise right counitality: `rid ((id ⊗ ε) (Δ c)) = ω c`. -/
theorem IsCounit.rid_lTensor_comul_apply {H : BiHomCoalgebra R C} {ε : C →ₗ[R] R}
    (hε : H.IsCounit ε) (c : C) :
    TensorProduct.rid R C (ε.lTensor C (H.comul c)) = H.rightTwist c :=
  LinearMap.congr_fun hε.rid_lTensor_comul c

/-- Left counitality: `(ε ⊗ id) ∘ Δ = ψ`. -/
theorem IsCounit.lid_rTensor_comul {H : BiHomCoalgebra R C} {ε : C →ₗ[R] R}
    (hε : H.IsCounit ε) :
    (TensorProduct.lid R C).toLinearMap ∘ₗ ε.rTensor C ∘ₗ H.comul = H.leftTwist := hε.2.2.2

/-- Pointwise left counitality: `lid ((ε ⊗ id) (Δ c)) = ψ c`. -/
theorem IsCounit.lid_rTensor_comul_apply {H : BiHomCoalgebra R C} {ε : C →ₗ[R] R}
    (hε : H.IsCounit ε) (c : C) :
    TensorProduct.lid R C (ε.rTensor C (H.comul c)) = H.leftTwist c :=
  LinearMap.congr_fun hε.lid_rTensor_comul c

/-- A BiHom-coalgebra has at most one counit. -/
theorem IsCounit.unique {H : BiHomCoalgebra R C} {ε₁ ε₂ : C →ₗ[R] R}
    (h₁ : H.IsCounit ε₁) (h₂ : H.IsCounit ε₂) : ε₁ = ε₂ := by
  have hmid :
      (ε₁ ∘ₗ (TensorProduct.rid R C).toLinearMap) ∘ₗ ε₂.lTensor C =
        (ε₂ ∘ₗ (TensorProduct.lid R C).toLinearMap) ∘ₗ ε₁.rTensor C := by
    apply TensorProduct.ext'; intro x y; simp [smul_eq_mul, mul_comm]
  calc ε₁ = ε₁ ∘ₗ H.rightTwist := h₁.comp_rightTwist.symm
    _ = ε₁ ∘ₗ (TensorProduct.rid R C).toLinearMap ∘ₗ ε₂.lTensor C ∘ₗ H.comul := by
        rw [h₂.rid_lTensor_comul]
    _ = ((ε₁ ∘ₗ (TensorProduct.rid R C).toLinearMap) ∘ₗ ε₂.lTensor C) ∘ₗ H.comul := by
        simp only [← LinearMap.comp_assoc]
    _ = ((ε₂ ∘ₗ (TensorProduct.lid R C).toLinearMap) ∘ₗ ε₁.rTensor C) ∘ₗ H.comul := by
        rw [hmid]
    _ = ε₂ ∘ₗ H.leftTwist := by
        simp only [LinearMap.comp_assoc, h₁.lid_rTensor_comul]
    _ = ε₂ := h₂.comp_leftTwist

/-- A BiHom-coassociative BiHom-coalgebra admitting a counit is automatically
comultiplicative. -/
theorem IsBiHomCoassociative.isComultiplicative_of_isCounit {H : BiHomCoalgebra R C}
    [ha : H.IsBiHomCoassociative] {ε : C →ₗ[R] R} (hε : H.IsCounit ε) :
    H.IsComultiplicative := by
  refine ⟨?_, ?_⟩
  · have h1 :
        (TensorProduct.lid R (C ⊗[R] C)).toLinearMap ∘ₗ ε.rTensor (C ⊗[R] C) ∘ₗ
          (TensorProduct.assoc R C C C).toLinearMap =
          TensorProduct.map
            ((TensorProduct.lid R C).toLinearMap ∘ₗ ε.rTensor C) LinearMap.id := by
      apply TensorProduct.ext'; intro xy z
      induction xy using TensorProduct.inductionOn with
      | tmul x y => simp [TensorProduct.smul_tmul]
      | add _ _ ih1 ih2 => simp [TensorProduct.add_tmul, map_add, ih1, ih2]
    have h2 :
        (TensorProduct.lid R (C ⊗[R] C)).toLinearMap ∘ₗ TensorProduct.map ε H.comul =
          H.comul ∘ₗ (TensorProduct.lid R C).toLinearMap ∘ₗ ε.rTensor C := by
      apply TensorProduct.ext'; intro x y; simp
    calc TensorProduct.map H.leftTwist H.leftTwist ∘ₗ H.comul
        = TensorProduct.map ((TensorProduct.lid R C).toLinearMap ∘ₗ ε.rTensor C ∘ₗ H.comul)
            (LinearMap.id ∘ₗ H.leftTwist) ∘ₗ H.comul := by rw [hε.lid_rTensor_comul]; rfl
      _ = TensorProduct.map ((TensorProduct.lid R C).toLinearMap ∘ₗ ε.rTensor C) LinearMap.id ∘ₗ
            TensorProduct.map H.comul H.leftTwist ∘ₗ H.comul := by
          rw [← LinearMap.comp_assoc, TensorProduct.map_comp, LinearMap.comp_assoc]
      _ = (TensorProduct.lid R (C ⊗[R] C)).toLinearMap ∘ₗ ε.rTensor (C ⊗[R] C) ∘ₗ
            ((TensorProduct.assoc R C C C).toLinearMap ∘ₗ
              TensorProduct.map H.comul H.leftTwist ∘ₗ H.comul) := by
          simp only [← LinearMap.comp_assoc, h1]
      _ = (TensorProduct.lid R (C ⊗[R] C)).toLinearMap ∘ₗ
            TensorProduct.map (ε ∘ₗ H.rightTwist) H.comul ∘ₗ H.comul := by
          rw [ha.coassoc]; simp only [← LinearMap.comp_assoc, LinearMap.rTensor_comp_map]
      _ = ((TensorProduct.lid R (C ⊗[R] C)).toLinearMap ∘ₗ TensorProduct.map ε H.comul) ∘ₗ
            H.comul := by rw [hε.comp_rightTwist, LinearMap.comp_assoc]
      _ = (H.comul ∘ₗ (TensorProduct.lid R C).toLinearMap ∘ₗ ε.rTensor C) ∘ₗ H.comul := by
          rw [h2]
      _ = H.comul ∘ₗ ((TensorProduct.lid R C).toLinearMap ∘ₗ ε.rTensor C ∘ₗ H.comul) := by
          simp only [LinearMap.comp_assoc]
      _ = H.comul ∘ₗ H.leftTwist := by rw [hε.lid_rTensor_comul]
  · have h1 :
        TensorProduct.map LinearMap.id ((TensorProduct.rid R C).toLinearMap ∘ₗ ε.lTensor C) ∘ₗ
          (TensorProduct.assoc R C C C).toLinearMap =
          (TensorProduct.rid R (C ⊗[R] C)).toLinearMap ∘ₗ ε.lTensor (C ⊗[R] C) := by
      apply TensorProduct.ext'; intro xy z
      induction xy using TensorProduct.inductionOn with
      | tmul x y => simp [TensorProduct.tmul_smul]
      | add _ _ ih1 ih2 => simp [TensorProduct.add_tmul, map_add, ih1, ih2]
    have h2 :
        (TensorProduct.rid R (C ⊗[R] C)).toLinearMap ∘ₗ TensorProduct.map H.comul ε =
          H.comul ∘ₗ (TensorProduct.rid R C).toLinearMap ∘ₗ ε.lTensor C := by
      apply TensorProduct.ext'; intro x y; simp
    calc TensorProduct.map H.rightTwist H.rightTwist ∘ₗ H.comul
        = TensorProduct.map (LinearMap.id ∘ₗ H.rightTwist)
            ((TensorProduct.rid R C).toLinearMap ∘ₗ ε.lTensor C ∘ₗ H.comul) ∘ₗ H.comul := by
          rw [hε.rid_lTensor_comul]; rfl
      _ = TensorProduct.map LinearMap.id ((TensorProduct.rid R C).toLinearMap ∘ₗ ε.lTensor C) ∘ₗ
            (TensorProduct.map H.rightTwist H.comul ∘ₗ H.comul) := by
          rw [← LinearMap.comp_assoc, TensorProduct.map_comp, LinearMap.comp_assoc]
      _ = (TensorProduct.rid R (C ⊗[R] C)).toLinearMap ∘ₗ ε.lTensor (C ⊗[R] C) ∘ₗ
            TensorProduct.map H.comul H.leftTwist ∘ₗ H.comul := by
          rw [← ha.coassoc]; simp only [← LinearMap.comp_assoc, h1]
      _ = (TensorProduct.rid R (C ⊗[R] C)).toLinearMap ∘ₗ
            TensorProduct.map H.comul (ε ∘ₗ H.leftTwist) ∘ₗ H.comul := by
          simp only [← LinearMap.comp_assoc, LinearMap.lTensor_comp_map]
      _ = ((TensorProduct.rid R (C ⊗[R] C)).toLinearMap ∘ₗ TensorProduct.map H.comul ε) ∘ₗ
            H.comul := by rw [hε.comp_leftTwist, LinearMap.comp_assoc]
      _ = (H.comul ∘ₗ (TensorProduct.rid R C).toLinearMap ∘ₗ ε.lTensor C) ∘ₗ H.comul := by
          rw [h2]
      _ = H.comul ∘ₗ ((TensorProduct.rid R C).toLinearMap ∘ₗ ε.lTensor C ∘ₗ H.comul) := by
          simp only [LinearMap.comp_assoc]
      _ = H.comul ∘ₗ H.rightTwist := by rw [hε.rid_lTensor_comul]

end BiHomCoalgebra

/-! ### 3. Morphisms and Equivalences of BiHom-Coalgebras -/

/-- A morphism of BiHom-coalgebras `f : H₁ → H₂` is a BiHom-module morphism compatible with
comultiplication: `(f ⊗ f) ∘ Δ₁ = Δ₂ ∘ f`. -/
@[ext]
structure BiHomCoalgebraHom {R : Type u} [CommRing R]
    {C : Type v} [AddCommGroup C] [Module R C] {D : Type w} [AddCommGroup D] [Module R D]
    (H₁ : BiHomCoalgebra R C) (H₂ : BiHomCoalgebra R D) extends
    BiHomModuleHom H₁.toBiHomModule H₂.toBiHomModule where
  /-- Compatibility with comultiplication: `(f ⊗ f) ∘ Δ₁ = Δ₂ ∘ f`. -/
  map_comul' :
    TensorProduct.map toLinearMap toLinearMap ∘ₗ H₁.comul = H₂.comul ∘ₗ toLinearMap

namespace BiHomCoalgebraHom
variable {R : Type u} [CommRing R] {C : Type v} [AddCommGroup C] [Module R C]
variable {D : Type w} [AddCommGroup D] [Module R D] {E : Type*} [AddCommGroup E] [Module R E]
variable {H₁ : BiHomCoalgebra R C} {H₂ : BiHomCoalgebra R D} {H₃ : BiHomCoalgebra R E}

/-- Coercion of a BiHom-coalgebra morphism to a function `C → D`. -/
instance : FunLike (BiHomCoalgebraHom H₁ H₂) C D where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr; exact BiHomModuleHom.ext (LinearMap.ext fun c ↦ congrFun h c)

/-- Function extensionality for BiHom-coalgebra morphisms. -/
theorem ext_apply {f g : BiHomCoalgebraHom H₁ H₂} (h : ∀ c : C, f c = g c) : f = g :=
  DFunLike.ext f g h
section Lemmas
variable (f : BiHomCoalgebraHom H₁ H₂)
/-- A BiHom-coalgebra morphism preserves addition. -/
@[simp] theorem map_add (x y : C) : f (x + y) = f x + f y := f.toLinearMap.map_add x y

/-- A BiHom-coalgebra morphism preserves zero. -/
@[simp] theorem map_zero : f 0 = 0 := f.toLinearMap.map_zero

/-- A BiHom-coalgebra morphism preserves scalar multiplication. -/
@[simp] theorem map_smul (r : R) (x : C) : f (r • x) = r • f x := f.toLinearMap.map_smul r x

/-- A BiHom-coalgebra morphism commutes with left twisting maps. -/
@[simp, grind =] theorem map_leftTwist (c : C) : f (H₁.leftTwist c) = H₂.leftTwist (f c) :=
  f.map_leftTwist' c

/-- A BiHom-coalgebra morphism commutes with right twisting maps. -/
@[simp, grind =] theorem map_rightTwist (c : C) : f (H₁.rightTwist c) = H₂.rightTwist (f c) :=
  f.map_rightTwist' c

/-- A BiHom-coalgebra morphism intertwines comultiplication in point-free form. -/
@[simp, grind =] theorem map_comul :
    TensorProduct.map f.toLinearMap f.toLinearMap ∘ₗ H₁.comul = H₂.comul ∘ₗ f.toLinearMap :=
  f.map_comul'

/-- A BiHom-coalgebra morphism intertwines comultiplication at `c : C`. -/
@[simp, grind =] theorem map_comul_apply (c : C) :
    TensorProduct.map f.toLinearMap f.toLinearMap (H₁.comul c) = H₂.comul (f c) :=
  LinearMap.congr_fun f.map_comul c
end Lemmas
/-- Identity BiHom-coalgebra morphism. -/
def id (H : BiHomCoalgebra R C) : BiHomCoalgebraHom H H where
  toBiHomModuleHom := BiHomModuleHom.id H.toBiHomModule
  map_comul' := by
    change TensorProduct.map LinearMap.id LinearMap.id ∘ₗ H.comul = H.comul ∘ₗ LinearMap.id
    rw [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]

/-- Definitional linear map of `BiHomCoalgebraHom.id`. -/
theorem id_toLinearMap (H : BiHomCoalgebra R C) :
    (BiHomCoalgebraHom.id H).toLinearMap = LinearMap.id := by rfl

/-- Evaluation of `BiHomCoalgebraHom.id`. -/
@[simp, grind =] theorem id_apply (H : BiHomCoalgebra R C) (c : C) :
    BiHomCoalgebraHom.id H c = c := by rfl

/-- Composition of BiHom-coalgebra morphisms. -/
def comp (g : BiHomCoalgebraHom H₂ H₃) (f : BiHomCoalgebraHom H₁ H₂) :
    BiHomCoalgebraHom H₁ H₃ where
  toBiHomModuleHom := g.toBiHomModuleHom.comp f.toBiHomModuleHom
  map_comul' := by
    change TensorProduct.map (g.toLinearMap ∘ₗ f.toLinearMap) (g.toLinearMap ∘ₗ f.toLinearMap) ∘ₗ
        H₁.comul =
      H₃.comul ∘ₗ (g.toLinearMap ∘ₗ f.toLinearMap)
    rw [TensorProduct.map_comp, LinearMap.comp_assoc, f.map_comul, ← LinearMap.comp_assoc,
      g.map_comul, LinearMap.comp_assoc]

/-- Definitional linear map of `BiHomCoalgebraHom.comp`. -/
theorem comp_toLinearMap (g : BiHomCoalgebraHom H₂ H₃) (f : BiHomCoalgebraHom H₁ H₂) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := by rfl

/-- Evaluation of `BiHomCoalgebraHom.comp`. -/
@[simp, grind =] theorem comp_apply (g : BiHomCoalgebraHom H₂ H₃) (f : BiHomCoalgebraHom H₁ H₂)
    (c : C) : (g.comp f) c = g (f c) := by rfl

/-- Left identity law for composition of BiHom-coalgebra morphisms. -/
@[simp] theorem id_comp (f : BiHomCoalgebraHom H₁ H₂) :
    (BiHomCoalgebraHom.id H₂).comp f = f := by ext c; rfl

/-- Right identity law for composition of BiHom-coalgebra morphisms. -/
@[simp] theorem comp_id (f : BiHomCoalgebraHom H₁ H₂) :
    f.comp (BiHomCoalgebraHom.id H₁) = f := by ext c; rfl
end BiHomCoalgebraHom

/-- An equivalence (isomorphism) of BiHom-coalgebras. -/
@[ext]
structure BiHomCoalgebraEquiv {R : Type u} [CommRing R]
    {C : Type v} [AddCommGroup C] [Module R C] {D : Type w} [AddCommGroup D] [Module R D]
    (H₁ : BiHomCoalgebra R C) (H₂ : BiHomCoalgebra R D) extends
    BiHomModuleEquiv H₁.toBiHomModule H₂.toBiHomModule where
  /-- Compatibility with comultiplication: `(e ⊗ e) ∘ Δ₁ = Δ₂ ∘ e`. -/
  map_comul' :
    TensorProduct.map toLinearEquiv.toLinearMap toLinearEquiv.toLinearMap ∘ₗ H₁.comul =
      H₂.comul ∘ₗ toLinearEquiv.toLinearMap

namespace BiHomCoalgebraEquiv
variable {R : Type u} [CommRing R] {C : Type v} [AddCommGroup C] [Module R C]
variable {D : Type w} [AddCommGroup D] [Module R D] {E : Type*} [AddCommGroup E] [Module R E]
variable {H₁ : BiHomCoalgebra R C} {H₂ : BiHomCoalgebra R D} {H₃ : BiHomCoalgebra R E}

/-- Coercion of a BiHom-coalgebra equivalence to a function `C → D`. -/
instance : FunLike (BiHomCoalgebraEquiv H₁ H₂) C D where
  coe e := e.toLinearEquiv
  coe_injective e₁ e₂ h := by
    cases e₁; cases e₂; congr; exact BiHomModuleEquiv.ext (LinearEquiv.ext fun c ↦ congrFun h c)

/-- Function extensionality for BiHom-coalgebra equivalences. -/
theorem ext_apply {e₁ e₂ : BiHomCoalgebraEquiv H₁ H₂} (h : ∀ c : C, e₁ c = e₂ c) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Identity equivalence on a BiHom-coalgebra. -/
def refl (H : BiHomCoalgebra R C) : BiHomCoalgebraEquiv H H where
  toLinearEquiv := LinearEquiv.refl R C
  map_leftTwist' _ := rfl; map_rightTwist' _ := rfl
  map_comul' := by
    change TensorProduct.map LinearMap.id LinearMap.id ∘ₗ H.comul = H.comul ∘ₗ LinearMap.id
    rw [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]

/-- Definitional linear equivalence of `BiHomCoalgebraEquiv.refl`. -/
theorem refl_toLinearEquiv (H : BiHomCoalgebra R C) :
    (BiHomCoalgebraEquiv.refl H).toLinearEquiv = LinearEquiv.refl R C := by rfl

/-- Evaluation of `BiHomCoalgebraEquiv.refl`. -/
@[simp, grind =] theorem refl_apply (H : BiHomCoalgebra R C) (c : C) :
    BiHomCoalgebraEquiv.refl H c = c := by rfl

/-- Inverse of a BiHom-coalgebra equivalence. -/
def symm (e : BiHomCoalgebraEquiv H₁ H₂) : BiHomCoalgebraEquiv H₂ H₁ where
  toBiHomModuleEquiv := e.toBiHomModuleEquiv.symm
  map_comul' := by
    ext d
    change TensorProduct.map e.toLinearEquiv.symm.toLinearMap e.toLinearEquiv.symm.toLinearMap
        (H₂.comul d) = H₁.comul (e.toLinearEquiv.symm d)
    have h1 : TensorProduct.map e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap
        (H₁.comul (e.toLinearEquiv.symm d)) = H₂.comul d := by
      simpa [LinearEquiv.apply_symm_apply] using
        LinearMap.congr_fun e.map_comul' (e.toLinearEquiv.symm d)
    have hid : e.toLinearEquiv.symm.toLinearMap ∘ₗ e.toLinearEquiv.toLinearMap = LinearMap.id :=
      LinearMap.ext fun c ↦ e.toLinearEquiv.symm_apply_apply c
    rw [← h1, TensorProduct.map_map, hid, TensorProduct.map_id, LinearMap.id_apply]

/-- Definitional linear equivalence of `BiHomCoalgebraEquiv.symm`. -/
theorem symm_toLinearEquiv (e : BiHomCoalgebraEquiv H₁ H₂) :
    e.symm.toLinearEquiv = e.toLinearEquiv.symm := by rfl

/-- Composition of BiHom-coalgebra equivalences. -/
def trans (e₁ : BiHomCoalgebraEquiv H₁ H₂) (e₂ : BiHomCoalgebraEquiv H₂ H₃) :
    BiHomCoalgebraEquiv H₁ H₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_leftTwist' c := by
    change e₂.toLinearEquiv (e₁.toLinearEquiv (H₁.leftTwist c)) =
      H₃.leftTwist (e₂.toLinearEquiv (e₁.toLinearEquiv c))
    rw [e₁.map_leftTwist', e₂.map_leftTwist']
  map_rightTwist' c := by
    change e₂.toLinearEquiv (e₁.toLinearEquiv (H₁.rightTwist c)) =
      H₃.rightTwist (e₂.toLinearEquiv (e₁.toLinearEquiv c))
    rw [e₁.map_rightTwist', e₂.map_rightTwist']
  map_comul' := by
    change TensorProduct.map (e₂.toLinearEquiv.toLinearMap ∘ₗ e₁.toLinearEquiv.toLinearMap)
        (e₂.toLinearEquiv.toLinearMap ∘ₗ e₁.toLinearEquiv.toLinearMap) ∘ₗ H₁.comul =
      H₃.comul ∘ₗ (e₂.toLinearEquiv.toLinearMap ∘ₗ e₁.toLinearEquiv.toLinearMap)
    rw [TensorProduct.map_comp, LinearMap.comp_assoc, e₁.map_comul', ← LinearMap.comp_assoc,
      e₂.map_comul', LinearMap.comp_assoc]

/-- Definitional linear equivalence of `BiHomCoalgebraEquiv.trans`. -/
theorem trans_toLinearEquiv (e₁ : BiHomCoalgebraEquiv H₁ H₂) (e₂ : BiHomCoalgebraEquiv H₂ H₃) :
    (e₁.trans e₂).toLinearEquiv = e₁.toLinearEquiv.trans e₂.toLinearEquiv := by rfl

/-- Evaluation of `BiHomCoalgebraEquiv.trans`. -/
@[simp, grind =] theorem trans_apply (e₁ : BiHomCoalgebraEquiv H₁ H₂)
    (e₂ : BiHomCoalgebraEquiv H₂ H₃) (c : C) : (e₁.trans e₂) c = e₂ (e₁ c) := by rfl

section Lemmas
variable (e : BiHomCoalgebraEquiv H₁ H₂)
/-- A BiHom-coalgebra equivalence preserves addition. -/
@[simp] theorem map_add (x y : C) : e (x + y) = e x + e y := e.toLinearEquiv.map_add x y

/-- A BiHom-coalgebra equivalence preserves zero. -/
@[simp] theorem map_zero : e 0 = 0 := e.toLinearEquiv.map_zero

/-- A BiHom-coalgebra equivalence preserves scalar multiplication. -/
@[simp] theorem map_smul (r : R) (x : C) : e (r • x) = r • e x := e.toLinearEquiv.map_smul r x

/-- Evaluation of `e.symm (e c)`. -/
@[simp, grind =] theorem symm_apply_apply (c : C) : e.symm (e c) = c :=
  e.toLinearEquiv.symm_apply_apply c

/-- Evaluation of `e (e.symm d)`. -/
@[simp, grind =] theorem apply_symm_apply (d : D) : e (e.symm d) = d :=
  e.toLinearEquiv.apply_symm_apply d

/-- Double inversion of a BiHom-coalgebra equivalence. -/
@[simp] theorem symm_symm : e.symm.symm = e := by ext c; rfl

/-- Symmetry of the identity equivalence. -/
@[simp] theorem refl_symm (H : BiHomCoalgebra R C) :
    (BiHomCoalgebraEquiv.refl H).symm = BiHomCoalgebraEquiv.refl H := by ext c; rfl

/-- Right identity for equivalence composition. -/
@[simp] theorem trans_refl : e.trans (BiHomCoalgebraEquiv.refl H₂) = e := by ext c; rfl

/-- Left identity for equivalence composition. -/
@[simp] theorem refl_trans : (BiHomCoalgebraEquiv.refl H₁).trans e = e := by ext c; rfl

/-- Commutation with left twisting maps. -/
@[simp, grind =] theorem map_leftTwist (c : C) : e (H₁.leftTwist c) = H₂.leftTwist (e c) :=
  e.map_leftTwist' c

/-- Commutation with right twisting maps. -/
@[simp, grind =] theorem map_rightTwist (c : C) : e (H₁.rightTwist c) = H₂.rightTwist (e c) :=
  e.map_rightTwist' c

/-- Intertwining with comultiplication in point-free form. -/
@[simp, grind =] theorem map_comul :
    TensorProduct.map e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap ∘ₗ H₁.comul =
      H₂.comul ∘ₗ e.toLinearEquiv.toLinearMap := e.map_comul'

/-- Intertwining with comultiplication evaluated at `c : C`. -/
@[simp, grind =] theorem map_comul_apply (c : C) :
    TensorProduct.map e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap (H₁.comul c) =
      H₂.comul (e c) := LinearMap.congr_fun e.map_comul c

/-- Underlying BiHom-coalgebra morphism of a BiHom-coalgebra equivalence. -/
def toBiHomCoalgebraHom : BiHomCoalgebraHom H₁ H₂ where
  toBiHomModuleHom := e.toBiHomModuleEquiv.toBiHomModuleHom
  map_comul' := e.map_comul'

/-- Definitional linear map of `BiHomCoalgebraEquiv.toBiHomCoalgebraHom`. -/
theorem toBiHomCoalgebraHom_toLinearMap :
    e.toBiHomCoalgebraHom.toLinearMap = e.toLinearEquiv.toLinearMap := by rfl

/-- Evaluation of `BiHomCoalgebraEquiv.toBiHomCoalgebraHom`. -/
@[simp, grind =] theorem toBiHomCoalgebraHom_apply (c : C) :
    e.toBiHomCoalgebraHom c = e c := by rfl

/-- `toBiHomCoalgebraHom` sends `refl` to `id`. -/
@[simp] theorem toBiHomCoalgebraHom_refl (H : BiHomCoalgebra R C) :
    (BiHomCoalgebraEquiv.refl H).toBiHomCoalgebraHom = BiHomCoalgebraHom.id H := by ext c; rfl

/-- `toBiHomCoalgebraHom` preserves composition. -/
@[simp] theorem toBiHomCoalgebraHom_trans (e₁ : BiHomCoalgebraEquiv H₁ H₂)
    (e₂ : BiHomCoalgebraEquiv H₂ H₃) :
    (e₁.trans e₂).toBiHomCoalgebraHom = e₂.toBiHomCoalgebraHom.comp e₁.toBiHomCoalgebraHom := by
  ext c; rfl

private theorem isCounit_comp_equiv_push {R' : Type u} [CommRing R']
    {C' : Type*} [AddCommGroup C'] [Module R' C'] {D' : Type*} [AddCommGroup D'] [Module R' D']
    {H₁' : BiHomCoalgebra R' C'} {H₂' : BiHomCoalgebra R' D'}
    (f : BiHomCoalgebraEquiv H₁' H₂') (η : D' →ₗ[R'] R') (hη : H₂'.IsCounit η) :
    H₁'.IsCounit (η ∘ₗ f.toLinearEquiv.toLinearMap) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext c; change η (f (H₁'.leftTwist c)) = η (f c)
    rw [f.map_leftTwist, hη.apply_leftTwist]
  · ext c; change η (f (H₁'.rightTwist c)) = η (f c)
    rw [f.map_rightTwist, hη.apply_rightTwist]
  · ext c; apply f.toLinearEquiv.injective
    have hrid :
        f.toLinearEquiv.toLinearMap ∘ₗ (TensorProduct.rid R' C').toLinearMap ∘ₗ
          (η ∘ₗ f.toLinearEquiv.toLinearMap).lTensor C' =
        (TensorProduct.rid R' D').toLinearMap ∘ₗ η.lTensor D' ∘ₗ
          TensorProduct.map f.toLinearEquiv.toLinearMap f.toLinearEquiv.toLinearMap := by
      apply TensorProduct.ext'; intro x y; simp
    calc f ((TensorProduct.rid R' C') ((η ∘ₗ f.toLinearEquiv.toLinearMap).lTensor C'
            (H₁'.comul c)))
        = TensorProduct.rid R' D' (η.lTensor D' (TensorProduct.map f.toLinearEquiv.toLinearMap
            f.toLinearEquiv.toLinearMap (H₁'.comul c))) :=
            LinearMap.congr_fun hrid (H₁'.comul c)
      _ = TensorProduct.rid R' D' (η.lTensor D' (H₂'.comul (f c))) := by rw [f.map_comul_apply]
      _ = f (H₁'.rightTwist c) := by rw [hη.rid_lTensor_comul_apply, f.map_rightTwist]
  · ext c; apply f.toLinearEquiv.injective
    have hlid :
        f.toLinearEquiv.toLinearMap ∘ₗ (TensorProduct.lid R' C').toLinearMap ∘ₗ
          (η ∘ₗ f.toLinearEquiv.toLinearMap).rTensor C' =
        (TensorProduct.lid R' D').toLinearMap ∘ₗ η.rTensor D' ∘ₗ
          TensorProduct.map f.toLinearEquiv.toLinearMap f.toLinearEquiv.toLinearMap := by
      apply TensorProduct.ext'; intro x y; simp
    calc f ((TensorProduct.lid R' C') ((η ∘ₗ f.toLinearEquiv.toLinearMap).rTensor C'
            (H₁'.comul c)))
        = TensorProduct.lid R' D' (η.rTensor D' (TensorProduct.map f.toLinearEquiv.toLinearMap
            f.toLinearEquiv.toLinearMap (H₁'.comul c))) :=
            LinearMap.congr_fun hlid (H₁'.comul c)
      _ = TensorProduct.lid R' D' (η.rTensor D' (H₂'.comul (f c))) := by rw [f.map_comul_apply]
      _ = f (H₁'.leftTwist c) := by rw [hη.lid_rTensor_comul_apply, f.map_leftTwist]

/-- Counits transfer along a BiHom-coalgebra equivalence. -/
theorem isCounit_comp_equiv (ε : D →ₗ[R] R) :
    H₁.IsCounit (ε ∘ₗ e.toLinearEquiv.toLinearMap) ↔ H₂.IsCounit ε := by
  constructor
  · intro h
    have hback := isCounit_comp_equiv_push e.symm (ε ∘ₗ e.toLinearEquiv.toLinearMap) h
    have heq : (ε ∘ₗ e.toLinearEquiv.toLinearMap) ∘ₗ e.symm.toLinearEquiv.toLinearMap = ε := by
      ext d; simp [symm_toLinearEquiv]
    simpa [heq] using hback
  · exact isCounit_comp_equiv_push e ε
end Lemmas
end BiHomCoalgebraEquiv
end BiHomCoalgebra

/-! ### 4. Ordinary Coalgebras and Yau Cotwisting -/

namespace BiHomCoalgebra

section OrdinaryCoalgebra
variable (R : Type u) (C : Type v) [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]

/-- Viewing an ordinary `R`-coalgebra `(C, Δ, ε)` as a trivial BiHom-coalgebra
`(C, Δ, id_C, id_C)`. -/
def ofCoalgebra : BiHomCoalgebra R C where
  toBiHomModule := BiHomModule.id R C
  comul := Coalgebra.comul

/-- Definitional left twist of `BiHomCoalgebra.ofCoalgebra`. -/
theorem ofCoalgebra_leftTwist : (ofCoalgebra R C).leftTwist = LinearMap.id := by rfl

/-- Definitional right twist of `BiHomCoalgebra.ofCoalgebra`. -/
theorem ofCoalgebra_rightTwist : (ofCoalgebra R C).rightTwist = LinearMap.id := by rfl

/-- Definitional comultiplication of `BiHomCoalgebra.ofCoalgebra`. -/
theorem ofCoalgebra_comul : (ofCoalgebra R C).comul = Coalgebra.comul := by rfl

/-- Pointwise left twist of `BiHomCoalgebra.ofCoalgebra`. -/
@[simp, grind =] theorem ofCoalgebra_leftTwist_apply (c : C) :
    (ofCoalgebra R C).leftTwist c = c := by rfl

/-- Pointwise right twist of `BiHomCoalgebra.ofCoalgebra`. -/
@[simp, grind =] theorem ofCoalgebra_rightTwist_apply (c : C) :
    (ofCoalgebra R C).rightTwist c = c := by rfl

/-- Pointwise comultiplication of `BiHomCoalgebra.ofCoalgebra`. -/
@[simp, grind =] theorem ofCoalgebra_comul_apply (c : C) :
    (ofCoalgebra R C).comul c = Coalgebra.comul c := by rfl

/-- `BiHomCoalgebra.ofCoalgebra R C` is regular. -/
instance instIsRegularOfCoalgebra : (ofCoalgebra R C).IsRegular where
  map_comul_left := by simp [ofCoalgebra_leftTwist, ofCoalgebra_comul]
  map_comul_right := by simp [ofCoalgebra_rightTwist, ofCoalgebra_comul]
  bijective_leftTwist := Function.bijective_id
  bijective_rightTwist := Function.bijective_id

/-- `BiHomCoalgebra.ofCoalgebra R C` is BiHom-coassociative. -/
instance instIsBiHomCoassociativeOfCoalgebra : (ofCoalgebra R C).IsBiHomCoassociative where
  coassoc := by
    simpa [ofCoalgebra_leftTwist, ofCoalgebra_rightTwist, ofCoalgebra_comul,
      LinearMap.rTensor, LinearMap.lTensor] using Coalgebra.coassoc (R := R) (A := C)

/-- The counit of an ordinary `R`-coalgebra is a counit of `ofCoalgebra R C`. -/
theorem isCounit_ofCoalgebra : (ofCoalgebra R C).IsCounit (Coalgebra.counit (R := R)) := by
  refine ⟨LinearMap.comp_id _, LinearMap.comp_id _, ?_, ?_⟩
  · ext c; simp [ofCoalgebra_comul_apply, ofCoalgebra_rightTwist_apply]
  · ext c; simp [ofCoalgebra_comul_apply, ofCoalgebra_leftTwist_apply]
end OrdinaryCoalgebra

section YauCotwist
variable {R : Type u} [CommRing R] {C : Type v} [AddCommGroup C] [Module R C]
variable (H : BiHomCoalgebra R C) (ψ' ω' : BiHomCoalgebraHom H H)
variable (hcomm : ∀ c : C, ψ' (ω' c) = ω' (ψ' c))

/-- **Yau cotwisting** of `H = (C, Δ, ψ, ω)` by two commuting endomorphisms `ψ', ω'`: replaces
`Δ` by `(ω' ⊗ ψ') ∘ Δ`, `ψ` by `ψ ∘ ψ'`, and `ω` by `ω ∘ ω'`. -/
def yauCotwist : BiHomCoalgebra R C where
  leftTwist := H.leftTwist.comp ψ'.toLinearMap
  rightTwist := H.rightTwist.comp ω'.toLinearMap
  comm_twist' c := by
    change H.leftTwist (ψ' (H.rightTwist (ω' c))) = H.rightTwist (ω' (H.leftTwist (ψ' c)))
    rw [ψ'.map_rightTwist, H.comm_twist, hcomm, ← ω'.map_leftTwist]
  comul := TensorProduct.map ω'.toLinearMap ψ'.toLinearMap ∘ₗ H.comul

/-- Definitional left twist of `yauCotwist`. -/
theorem yauCotwist_leftTwist :
    (H.yauCotwist ψ' ω' hcomm).leftTwist = H.leftTwist.comp ψ'.toLinearMap := by rfl

/-- Definitional right twist of `yauCotwist`. -/
theorem yauCotwist_rightTwist :
    (H.yauCotwist ψ' ω' hcomm).rightTwist = H.rightTwist.comp ω'.toLinearMap := by rfl

/-- Definitional comultiplication of `yauCotwist`. -/
theorem yauCotwist_comul :
    (H.yauCotwist ψ' ω' hcomm).comul =
      TensorProduct.map ω'.toLinearMap ψ'.toLinearMap ∘ₗ H.comul := by rfl

/-- Evaluation of the left twist of `H.yauCotwist ψ' ω' hcomm`. -/
@[simp, grind =] theorem yauCotwist_leftTwist_apply (c : C) :
    (H.yauCotwist ψ' ω' hcomm).leftTwist c = H.leftTwist (ψ' c) := by rfl

/-- Evaluation of the right twist of `H.yauCotwist ψ' ω' hcomm`. -/
@[simp, grind =] theorem yauCotwist_rightTwist_apply (c : C) :
    (H.yauCotwist ψ' ω' hcomm).rightTwist c = H.rightTwist (ω' c) := by rfl

/-- Evaluation of the comultiplication of `H.yauCotwist ψ' ω' hcomm`. -/
@[simp, grind =] theorem yauCotwist_comul_apply (c : C) :
    (H.yauCotwist ψ' ω' hcomm).comul c =
      TensorProduct.map ω'.toLinearMap ψ'.toLinearMap (H.comul c) := by rfl

/-- Yau cotwisting preserves comultiplicativity. -/
instance isComultiplicative_yauCotwist [H.IsComultiplicative] :
    (H.yauCotwist ψ' ω' hcomm).IsComultiplicative := by
  refine ⟨?_, ?_⟩
  · rw [yauCotwist_leftTwist, yauCotwist_comul, ← LinearMap.comp_assoc, ← TensorProduct.map_comp]
    have h1 : (H.leftTwist ∘ₗ ψ'.toLinearMap) ∘ₗ ω'.toLinearMap =
        ω'.toLinearMap ∘ₗ H.leftTwist ∘ₗ ψ'.toLinearMap := by
      apply LinearMap.ext; intro c
      change H.leftTwist (ψ' (ω' c)) = ω' (H.leftTwist (ψ' c))
      rw [hcomm, ω'.map_leftTwist]
    have h2 : (H.leftTwist ∘ₗ ψ'.toLinearMap) ∘ₗ ψ'.toLinearMap =
        ψ'.toLinearMap ∘ₗ H.leftTwist ∘ₗ ψ'.toLinearMap := by
      apply LinearMap.ext; intro c
      change H.leftTwist (ψ' (ψ' c)) = ψ' (H.leftTwist (ψ' c))
      rw [ψ'.map_leftTwist]
    calc TensorProduct.map ((H.leftTwist ∘ₗ ψ'.toLinearMap) ∘ₗ ω'.toLinearMap)
          ((H.leftTwist ∘ₗ ψ'.toLinearMap) ∘ₗ ψ'.toLinearMap) ∘ₗ H.comul
        = TensorProduct.map ω'.toLinearMap ψ'.toLinearMap ∘ₗ
            TensorProduct.map H.leftTwist H.leftTwist ∘ₗ
            (TensorProduct.map ψ'.toLinearMap ψ'.toLinearMap ∘ₗ H.comul) := by
          rw [h1, h2, TensorProduct.map_comp, TensorProduct.map_comp]
          simp only [LinearMap.comp_assoc]
      _ = (TensorProduct.map ω'.toLinearMap ψ'.toLinearMap ∘ₗ H.comul) ∘ₗ
            (H.leftTwist ∘ₗ ψ'.toLinearMap) := by
          rw [ψ'.map_comul, ← LinearMap.comp_assoc _ H.comul,
            IsComultiplicative.leftTwist_comul]
          simp only [LinearMap.comp_assoc]
  · rw [yauCotwist_rightTwist, yauCotwist_comul, ← LinearMap.comp_assoc,
      ← TensorProduct.map_comp]
    have h1 : (H.rightTwist ∘ₗ ω'.toLinearMap) ∘ₗ ω'.toLinearMap =
        ω'.toLinearMap ∘ₗ H.rightTwist ∘ₗ ω'.toLinearMap := by
      apply LinearMap.ext; intro c
      change H.rightTwist (ω' (ω' c)) = ω' (H.rightTwist (ω' c))
      rw [ω'.map_rightTwist]
    have h2 : (H.rightTwist ∘ₗ ω'.toLinearMap) ∘ₗ ψ'.toLinearMap =
        ψ'.toLinearMap ∘ₗ H.rightTwist ∘ₗ ω'.toLinearMap := by
      apply LinearMap.ext; intro c
      change H.rightTwist (ω' (ψ' c)) = ψ' (H.rightTwist (ω' c))
      rw [← hcomm, ψ'.map_rightTwist]
    calc TensorProduct.map ((H.rightTwist ∘ₗ ω'.toLinearMap) ∘ₗ ω'.toLinearMap)
          ((H.rightTwist ∘ₗ ω'.toLinearMap) ∘ₗ ψ'.toLinearMap) ∘ₗ H.comul
        = TensorProduct.map ω'.toLinearMap ψ'.toLinearMap ∘ₗ
            TensorProduct.map H.rightTwist H.rightTwist ∘ₗ
            (TensorProduct.map ω'.toLinearMap ω'.toLinearMap ∘ₗ H.comul) := by
          rw [h1, h2, TensorProduct.map_comp, TensorProduct.map_comp]
          simp only [LinearMap.comp_assoc]
      _ = (TensorProduct.map ω'.toLinearMap ψ'.toLinearMap ∘ₗ H.comul) ∘ₗ
            (H.rightTwist ∘ₗ ω'.toLinearMap) := by
          rw [ω'.map_comul, ← LinearMap.comp_assoc _ H.comul,
            IsComultiplicative.rightTwist_comul]
          simp only [LinearMap.comp_assoc]

/-- Yau cotwisting preserves BiHom-coassociativity. -/
instance isBiHomCoassociative_yauCotwist [H.IsBiHomCoassociative] :
    (H.yauCotwist ψ' ω' hcomm).IsBiHomCoassociative := by
  refine ⟨?_⟩
  have hcomm' : ψ'.toLinearMap ∘ₗ ω'.toLinearMap = ω'.toLinearMap ∘ₗ ψ'.toLinearMap :=
    LinearMap.ext hcomm
  let F : C →ₗ[R] C := ω'.toLinearMap ∘ₗ ω'.toLinearMap
  let G : C →ₗ[R] C := ψ'.toLinearMap ∘ₗ ω'.toLinearMap
  let K : C →ₗ[R] C := ψ'.toLinearMap ∘ₗ ψ'.toLinearMap
  have hL : (H.leftTwist ∘ₗ ψ'.toLinearMap) ∘ₗ ψ'.toLinearMap = K ∘ₗ H.leftTwist := by
    apply LinearMap.ext; intro c
    change H.leftTwist (ψ' (ψ' c)) = ψ' (ψ' (H.leftTwist c))
    rw [ψ'.map_leftTwist, ψ'.map_leftTwist]
  have hR : (H.rightTwist ∘ₗ ω'.toLinearMap) ∘ₗ ω'.toLinearMap = F ∘ₗ H.rightTwist := by
    apply LinearMap.ext; intro c
    change H.rightTwist (ω' (ω' c)) = ω' (ω' (H.rightTwist c))
    rw [ω'.map_rightTwist, ω'.map_rightTwist]
  have hcomp1 : TensorProduct.map ω'.toLinearMap ψ'.toLinearMap ∘ₗ
      TensorProduct.map ω'.toLinearMap ω'.toLinearMap ∘ₗ H.comul =
      TensorProduct.map F G ∘ₗ H.comul := by
    rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp]
  have hcomp2 : TensorProduct.map ω'.toLinearMap ψ'.toLinearMap ∘ₗ
      TensorProduct.map ψ'.toLinearMap ψ'.toLinearMap ∘ₗ H.comul =
      TensorProduct.map G K ∘ₗ H.comul := by
    rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp, ← hcomm']
  have hlhs :
      TensorProduct.map (H.yauCotwist ψ' ω' hcomm).comul
          (H.yauCotwist ψ' ω' hcomm).leftTwist ∘ₗ (H.yauCotwist ψ' ω' hcomm).comul =
        TensorProduct.map (TensorProduct.map F G) K ∘ₗ
          TensorProduct.map H.comul H.leftTwist ∘ₗ H.comul := by
    rw [yauCotwist_comul, yauCotwist_leftTwist]
    calc TensorProduct.map (TensorProduct.map ω'.toLinearMap ψ'.toLinearMap ∘ₗ H.comul)
            (H.leftTwist ∘ₗ ψ'.toLinearMap) ∘ₗ
            (TensorProduct.map ω'.toLinearMap ψ'.toLinearMap ∘ₗ H.comul)
        = TensorProduct.map
            (TensorProduct.map ω'.toLinearMap ψ'.toLinearMap ∘ₗ (H.comul ∘ₗ ω'.toLinearMap))
            ((H.leftTwist ∘ₗ ψ'.toLinearMap) ∘ₗ ψ'.toLinearMap) ∘ₗ H.comul := by
          rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.comp_assoc _ H.comul]
      _ = TensorProduct.map (TensorProduct.map F G ∘ₗ H.comul) (K ∘ₗ H.leftTwist) ∘ₗ H.comul := by
          rw [← ω'.map_comul, hcomp1, hL]
      _ = TensorProduct.map (TensorProduct.map F G) K ∘ₗ
            TensorProduct.map H.comul H.leftTwist ∘ₗ H.comul := by
          rw [TensorProduct.map_comp, LinearMap.comp_assoc]
  have hrhs :
      TensorProduct.map (H.yauCotwist ψ' ω' hcomm).rightTwist
          (H.yauCotwist ψ' ω' hcomm).comul ∘ₗ (H.yauCotwist ψ' ω' hcomm).comul =
        TensorProduct.map F (TensorProduct.map G K) ∘ₗ
          TensorProduct.map H.rightTwist H.comul ∘ₗ H.comul := by
    rw [yauCotwist_comul, yauCotwist_rightTwist]
    calc TensorProduct.map (H.rightTwist ∘ₗ ω'.toLinearMap)
            (TensorProduct.map ω'.toLinearMap ψ'.toLinearMap ∘ₗ H.comul) ∘ₗ
            (TensorProduct.map ω'.toLinearMap ψ'.toLinearMap ∘ₗ H.comul)
        = TensorProduct.map ((H.rightTwist ∘ₗ ω'.toLinearMap) ∘ₗ ω'.toLinearMap)
            (TensorProduct.map ω'.toLinearMap ψ'.toLinearMap ∘ₗ (H.comul ∘ₗ ψ'.toLinearMap)) ∘ₗ
            H.comul := by
          rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.comp_assoc _ H.comul]
      _ = TensorProduct.map (F ∘ₗ H.rightTwist) (TensorProduct.map G K ∘ₗ H.comul) ∘ₗ
            H.comul := by
          rw [← ψ'.map_comul, hcomp2, hR]
      _ = TensorProduct.map F (TensorProduct.map G K) ∘ₗ
            TensorProduct.map H.rightTwist H.comul ∘ₗ H.comul := by
          rw [TensorProduct.map_comp, LinearMap.comp_assoc]
  rw [hlhs, hrhs, ← LinearMap.comp_assoc _ (TensorProduct.map (TensorProduct.map F G) K),
    ← TensorProduct.map_map_comp_assoc_eq]
  simp only [LinearMap.comp_assoc, IsBiHomCoassociative.coassoc]

/-- Yau cotwisting by bijective endomorphisms preserves regularity. -/
theorem isRegular_yauCotwist [hreg : H.IsRegular]
    (hψ : Function.Bijective ψ') (hω : Function.Bijective ω') :
    (H.yauCotwist ψ' ω' hcomm).IsRegular := by
  refine { toIsComultiplicative := inferInstance, bijective_leftTwist := ?_,
           bijective_rightTwist := ?_ }
  · rw [yauCotwist_leftTwist]; exact hreg.bijective_leftTwist.comp hψ
  · rw [yauCotwist_rightTwist]; exact hreg.bijective_rightTwist.comp hω

/-- Yau cotwisting by endomorphisms preserving a counit `ε` preserves `IsCounit ε`. -/
theorem isCounit_yauCotwist {ε : C →ₗ[R] R} (hε : H.IsCounit ε)
    (hεψ : ε ∘ₗ ψ'.toLinearMap = ε) (hεω : ε ∘ₗ ω'.toLinearMap = ε) :
    (H.yauCotwist ψ' ω' hcomm).IsCounit ε := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [yauCotwist_leftTwist, ← LinearMap.comp_assoc, hε.comp_leftTwist, hεψ]
  · rw [yauCotwist_rightTwist, ← LinearMap.comp_assoc, hε.comp_rightTwist, hεω]
  · ext c
    have hrid :
        (TensorProduct.rid R C).toLinearMap ∘ₗ ε.lTensor C ∘ₗ
            TensorProduct.map ω'.toLinearMap ψ'.toLinearMap =
          ω'.toLinearMap ∘ₗ (TensorProduct.rid R C).toLinearMap ∘ₗ ε.lTensor C := by
      apply TensorProduct.ext'; intro x y
      have hy : ε (ψ'.toLinearMap y) = ε y := LinearMap.congr_fun hεψ y
      simp [hy]
    calc TensorProduct.rid R C (ε.lTensor C ((H.yauCotwist ψ' ω' hcomm).comul c))
        = ω' (TensorProduct.rid R C (ε.lTensor C (H.comul c))) :=
          LinearMap.congr_fun hrid (H.comul c)
      _ = (H.yauCotwist ψ' ω' hcomm).rightTwist c := by
          rw [hε.rid_lTensor_comul_apply, ω'.map_rightTwist, yauCotwist_rightTwist_apply]
  · ext c
    have hlid :
        (TensorProduct.lid R C).toLinearMap ∘ₗ ε.rTensor C ∘ₗ
            TensorProduct.map ω'.toLinearMap ψ'.toLinearMap =
          ψ'.toLinearMap ∘ₗ (TensorProduct.lid R C).toLinearMap ∘ₗ ε.rTensor C := by
      apply TensorProduct.ext'; intro x y
      have hx : ε (ω'.toLinearMap x) = ε x := LinearMap.congr_fun hεω x
      simp [hx]
    calc TensorProduct.lid R C (ε.rTensor C ((H.yauCotwist ψ' ω' hcomm).comul c))
        = ψ' (TensorProduct.lid R C (ε.rTensor C (H.comul c))) :=
          LinearMap.congr_fun hlid (H.comul c)
      _ = (H.yauCotwist ψ' ω' hcomm).leftTwist c := by
          rw [hε.lid_rTensor_comul_apply, ψ'.map_leftTwist, yauCotwist_leftTwist_apply]
end YauCotwist

section OrdinaryYauCotwist
variable {R : Type u} [CommRing R] {C : Type v} [AddCommGroup C] [Module R C] [Coalgebra R C]

/-- Viewing a comultiplication-preserving endomorphism of `C` as a BiHom-coalgebra
endomorphism of `ofCoalgebra R C`. -/
def endOfCoalgebra (f : C →ₗ[R] C)
    (hf : TensorProduct.map f f ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ f) :
    BiHomCoalgebraHom (ofCoalgebra R C) (ofCoalgebra R C) where
  toLinearMap := f; map_leftTwist' _ := rfl; map_rightTwist' _ := rfl; map_comul' := hf

/-- Definitional linear map of `endOfCoalgebra`. -/
theorem endOfCoalgebra_toLinearMap (f : C →ₗ[R] C)
    (hf : TensorProduct.map f f ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ f) :
    (endOfCoalgebra f hf).toLinearMap = f := by rfl

/-- Evaluation of `endOfCoalgebra`. -/
@[simp, grind =] theorem endOfCoalgebra_apply (f : C →ₗ[R] C)
    (hf : TensorProduct.map f f ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ f) (c : C) :
    endOfCoalgebra f hf c = f c := by rfl

/-- Yau cotwist of an ordinary `R`-coalgebra along two commuting comultiplication-preserving
endomorphisms `ψ', ω' : C →ₗ[R] C`. -/
def ofCoalgebraTwist (ψ' ω' : C →ₗ[R] C)
    (hψ : TensorProduct.map ψ' ψ' ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ ψ')
    (hω : TensorProduct.map ω' ω' ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ ω')
    (hcomm : ∀ c : C, ψ' (ω' c) = ω' (ψ' c)) : BiHomCoalgebra R C :=
  (ofCoalgebra R C).yauCotwist (endOfCoalgebra ψ' hψ) (endOfCoalgebra ω' hω) hcomm

/-- Definitional left twist of `ofCoalgebraTwist`. -/
theorem ofCoalgebraTwist_leftTwist (ψ' ω' : C →ₗ[R] C)
    (hψ : TensorProduct.map ψ' ψ' ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ ψ')
    (hω : TensorProduct.map ω' ω' ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ ω')
    (hcomm : ∀ c : C, ψ' (ω' c) = ω' (ψ' c)) :
    (ofCoalgebraTwist ψ' ω' hψ hω hcomm).leftTwist = ψ' := by rfl

/-- Definitional right twist of `ofCoalgebraTwist`. -/
theorem ofCoalgebraTwist_rightTwist (ψ' ω' : C →ₗ[R] C)
    (hψ : TensorProduct.map ψ' ψ' ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ ψ')
    (hω : TensorProduct.map ω' ω' ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ ω')
    (hcomm : ∀ c : C, ψ' (ω' c) = ω' (ψ' c)) :
    (ofCoalgebraTwist ψ' ω' hψ hω hcomm).rightTwist = ω' := by rfl

/-- Definitional comultiplication of `ofCoalgebraTwist`. -/
theorem ofCoalgebraTwist_comul (ψ' ω' : C →ₗ[R] C)
    (hψ : TensorProduct.map ψ' ψ' ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ ψ')
    (hω : TensorProduct.map ω' ω' ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ ω')
    (hcomm : ∀ c : C, ψ' (ω' c) = ω' (ψ' c)) :
    (ofCoalgebraTwist ψ' ω' hψ hω hcomm).comul = TensorProduct.map ω' ψ' ∘ₗ Coalgebra.comul := by
  rfl

/-- Evaluation of the left twist of `ofCoalgebraTwist`. -/
@[simp, grind =] theorem ofCoalgebraTwist_leftTwist_apply (ψ' ω' : C →ₗ[R] C)
    (hψ : TensorProduct.map ψ' ψ' ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ ψ')
    (hω : TensorProduct.map ω' ω' ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ ω')
    (hcomm : ∀ c : C, ψ' (ω' c) = ω' (ψ' c)) (c : C) :
    (ofCoalgebraTwist ψ' ω' hψ hω hcomm).leftTwist c = ψ' c := by rfl

/-- Evaluation of the right twist of `ofCoalgebraTwist`. -/
@[simp, grind =] theorem ofCoalgebraTwist_rightTwist_apply (ψ' ω' : C →ₗ[R] C)
    (hψ : TensorProduct.map ψ' ψ' ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ ψ')
    (hω : TensorProduct.map ω' ω' ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ ω')
    (hcomm : ∀ c : C, ψ' (ω' c) = ω' (ψ' c)) (c : C) :
    (ofCoalgebraTwist ψ' ω' hψ hω hcomm).rightTwist c = ω' c := by rfl

/-- Evaluation of the comultiplication of `ofCoalgebraTwist`. -/
@[simp, grind =] theorem ofCoalgebraTwist_comul_apply (ψ' ω' : C →ₗ[R] C)
    (hψ : TensorProduct.map ψ' ψ' ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ ψ')
    (hω : TensorProduct.map ω' ω' ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ ω')
    (hcomm : ∀ c : C, ψ' (ω' c) = ω' (ψ' c)) (c : C) :
    (ofCoalgebraTwist ψ' ω' hψ hω hcomm).comul c =
      TensorProduct.map ω' ψ' (Coalgebra.comul c) := by rfl

/-- Yau cotwist of an ordinary `R`-coalgebra is comultiplicative. -/
instance isComultiplicative_ofCoalgebraTwist (ψ' ω' : C →ₗ[R] C)
    (hψ : TensorProduct.map ψ' ψ' ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ ψ')
    (hω : TensorProduct.map ω' ω' ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ ω')
    (hcomm : ∀ c : C, ψ' (ω' c) = ω' (ψ' c)) :
    (ofCoalgebraTwist ψ' ω' hψ hω hcomm).IsComultiplicative :=
  isComultiplicative_yauCotwist (ofCoalgebra R C) _ _ hcomm

/-- Yau cotwist of an ordinary `R`-coalgebra is BiHom-coassociative. -/
instance isBiHomCoassociative_ofCoalgebraTwist (ψ' ω' : C →ₗ[R] C)
    (hψ : TensorProduct.map ψ' ψ' ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ ψ')
    (hω : TensorProduct.map ω' ω' ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ ω')
    (hcomm : ∀ c : C, ψ' (ω' c) = ω' (ψ' c)) :
    (ofCoalgebraTwist ψ' ω' hψ hω hcomm).IsBiHomCoassociative :=
  isBiHomCoassociative_yauCotwist (ofCoalgebra R C) _ _ hcomm

/-- Yau cotwist of an ordinary `R`-coalgebra by bijective endomorphisms is regular. -/
theorem isRegular_ofCoalgebraTwist (ψ' ω' : C →ₗ[R] C)
    (hψ : TensorProduct.map ψ' ψ' ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ ψ')
    (hω : TensorProduct.map ω' ω' ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ ω')
    (hcomm : ∀ c : C, ψ' (ω' c) = ω' (ψ' c))
    (hbψ : Function.Bijective ψ') (hbω : Function.Bijective ω') :
    (ofCoalgebraTwist ψ' ω' hψ hω hcomm).IsRegular :=
  isRegular_yauCotwist (ofCoalgebra R C) _ _ hcomm hbψ hbω

/-- Yau cotwist of an ordinary `R`-coalgebra by counit-preserving endomorphisms inherits
`Coalgebra.counit`. -/
theorem isCounit_ofCoalgebraTwist (ψ' ω' : C →ₗ[R] C)
    (hψ : TensorProduct.map ψ' ψ' ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ ψ')
    (hω : TensorProduct.map ω' ω' ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ ω')
    (hcomm : ∀ c : C, ψ' (ω' c) = ω' (ψ' c))
    (hεψ : Coalgebra.counit (R := R) ∘ₗ ψ' = Coalgebra.counit)
    (hεω : Coalgebra.counit (R := R) ∘ₗ ω' = Coalgebra.counit) :
    (ofCoalgebraTwist ψ' ω' hψ hω hcomm).IsCounit (Coalgebra.counit (R := R)) :=
  isCounit_yauCotwist (ofCoalgebra R C) _ _ hcomm (isCounit_ofCoalgebra R C) hεψ hεω
end OrdinaryYauCotwist

/-! ### 5. Concrete Nontrivial Witnesses on `ℤ × ℤ` -/

namespace Examples

private def evalTriple {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f g h : M →ₗ[R] R) : M ⊗[R] (M ⊗[R] M) →ₗ[R] R :=
  (TensorProduct.lid R R).toLinearMap ∘ₗ
    TensorProduct.map f ((TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map g h)

private theorem evalTriple_tmul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f g h : M →ₗ[R] R) (a b c : M) :
    evalTriple f g h (a ⊗ₜ[R] (b ⊗ₜ[R] c)) = f a * (g b * h c) := by
  simp [evalTriple, smul_eq_mul]

/-- Coordinate-swap `ℤ`-linear endomorphism on `ℤ × ℤ`. -/
def swapLinearMap : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) where
  toFun x := (x.2, x.1); map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Evaluation of `swapLinearMap`. -/
@[simp, grind =] theorem swapLinearMap_apply (x : ℤ × ℤ) : swapLinearMap x = (x.2, x.1) := by rfl

/-- `swapLinearMap` is bijective. -/
theorem swapLinearMap_bijective : Function.Bijective swapLinearMap :=
  ⟨fun _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h),
   fun y ↦ ⟨(y.2, y.1), by ext <;> rfl⟩⟩

/-- `swapLinearMap` preserves the group-like comultiplication on `ℤ × ℤ`. -/
theorem swapLinearMap_comul :
    TensorProduct.map swapLinearMap swapLinearMap ∘ₗ Coalgebra.comul =
      Coalgebra.comul ∘ₗ swapLinearMap := by
  apply LinearMap.ext; intro ⟨x, y⟩; simp [Prod.comul_apply, add_comm]

/-- `swapLinearMap` preserves the counit on `ℤ × ℤ`. -/
theorem swapLinearMap_counit :
    Coalgebra.counit (R := ℤ) ∘ₗ swapLinearMap = Coalgebra.counit := by
  apply LinearMap.ext; intro ⟨x, y⟩; simp [add_comm]

private theorem id_comul_zz :
    TensorProduct.map (LinearMap.id : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)) LinearMap.id ∘ₗ
        Coalgebra.comul =
      Coalgebra.comul ∘ₗ LinearMap.id := by
  rw [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]

/-- Nontrivial regular BiHom-coassociative coalgebra on `ℤ × ℤ` obtained by Yau cotwisting the
group-like coalgebra along coordinate swap `ψ` and identity `ω`. -/
def swapIdCotwist : BiHomCoalgebra ℤ (ℤ × ℤ) :=
  ofCoalgebraTwist swapLinearMap LinearMap.id swapLinearMap_comul id_comul_zz (fun _ ↦ rfl)

/-- Left twist of `swapIdCotwist` is `swapLinearMap`. -/
@[simp, grind =] theorem swapIdCotwist_leftTwist_apply (x : ℤ × ℤ) :
    swapIdCotwist.leftTwist x = swapLinearMap x := by rfl

/-- Right twist of `swapIdCotwist` is the identity. -/
@[simp, grind =] theorem swapIdCotwist_rightTwist_apply (x : ℤ × ℤ) :
    swapIdCotwist.rightTwist x = x := by rfl

/-- Comultiplication of `swapIdCotwist`. -/
@[simp, grind =] theorem swapIdCotwist_comul_apply (x : ℤ × ℤ) :
    swapIdCotwist.comul x =
      TensorProduct.map LinearMap.id swapLinearMap (Coalgebra.comul x) := by rfl

/-- `swapIdCotwist` is regular (and in particular comultiplicative). -/
instance instIsRegularSwapIdCotwist : swapIdCotwist.IsRegular :=
  isRegular_ofCoalgebraTwist swapLinearMap LinearMap.id swapLinearMap_comul id_comul_zz
    (fun _ ↦ rfl) swapLinearMap_bijective Function.bijective_id

/-- `swapIdCotwist` is BiHom-coassociative. -/
instance instIsBiHomCoassociativeSwapIdCotwist : swapIdCotwist.IsBiHomCoassociative :=
  isBiHomCoassociative_ofCoalgebraTwist swapLinearMap LinearMap.id swapLinearMap_comul
    id_comul_zz (fun _ ↦ rfl)

/-- The two twists of `swapIdCotwist` are distinct (`ψ ≠ ω`). -/
theorem swapIdCotwist_leftTwist_ne_rightTwist :
    swapIdCotwist.leftTwist ≠ swapIdCotwist.rightTwist := by
  intro h
  have h1 := congrArg Prod.fst (LinearMap.congr_fun h (1, 0))
  simp [swapIdCotwist_leftTwist_apply, swapIdCotwist_rightTwist_apply] at h1

/-- `Coalgebra.counit` on `ℤ × ℤ` is a counit of `swapIdCotwist`. -/
theorem swapIdCotwist_isCounit : swapIdCotwist.IsCounit (Coalgebra.counit (R := ℤ)) :=
  isCounit_ofCoalgebraTwist swapLinearMap LinearMap.id swapLinearMap_comul id_comul_zz
    (fun _ ↦ rfl) swapLinearMap_counit (LinearMap.comp_id _)

/-- `swapIdCotwist` is not ordinarily coassociative. -/
theorem swapIdCotwist_not_coassociative :
    (TensorProduct.assoc ℤ (ℤ × ℤ) (ℤ × ℤ) (ℤ × ℤ)).toLinearMap ∘ₗ
        swapIdCotwist.comul.rTensor (ℤ × ℤ) ∘ₗ swapIdCotwist.comul ≠
      swapIdCotwist.comul.lTensor (ℤ × ℤ) ∘ₗ swapIdCotwist.comul := by
  intro h
  have h1 :
      evalTriple (LinearMap.fst ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ)
          ((1, 0) ⊗ₜ[ℤ] ((0, 1) ⊗ₜ[ℤ] (0, 1))) =
        evalTriple (LinearMap.fst ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ)
          ((1, 0) ⊗ₜ[ℤ] ((0, 1) ⊗ₜ[ℤ] (1, 0))) := by
    simpa [swapIdCotwist_comul_apply, Prod.comul_apply] using
      congrArg (evalTriple (LinearMap.fst ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ)
        (LinearMap.snd ℤ ℤ ℤ)) (LinearMap.congr_fun h (1, 0))
  rw [evalTriple_tmul, evalTriple_tmul] at h1
  simp at h1

/-- Negative witness on `ℤ × ℤ`: equipping the group-like comultiplication directly with
coordinate swap `ψ` and identity `ω` gives a regular BiHom-coalgebra with `ψ ≠ ω` that fails
both `Coalgebra.counit` and BiHom-coassociativity. -/
def swapIdUntwisted : BiHomCoalgebra ℤ (ℤ × ℤ) where
  leftTwist := swapLinearMap; rightTwist := LinearMap.id; comm_twist' _ := rfl
  comul := Coalgebra.comul

/-- Left twist of `swapIdUntwisted` is `swapLinearMap`. -/
@[simp, grind =] theorem swapIdUntwisted_leftTwist_apply (x : ℤ × ℤ) :
    swapIdUntwisted.leftTwist x = swapLinearMap x := by rfl

/-- Right twist of `swapIdUntwisted` is the identity. -/
@[simp, grind =] theorem swapIdUntwisted_rightTwist_apply (x : ℤ × ℤ) :
    swapIdUntwisted.rightTwist x = x := by rfl

/-- Comultiplication of `swapIdUntwisted`. -/
@[simp, grind =] theorem swapIdUntwisted_comul_apply (x : ℤ × ℤ) :
    swapIdUntwisted.comul x = Coalgebra.comul x := by rfl

/-- `swapIdUntwisted` is regular. -/
instance instIsRegularSwapIdUntwisted : swapIdUntwisted.IsRegular where
  map_comul_left := swapLinearMap_comul; map_comul_right := id_comul_zz
  bijective_leftTwist := swapLinearMap_bijective; bijective_rightTwist := Function.bijective_id

/-- The two twists of `swapIdUntwisted` are distinct (`ψ ≠ ω`). -/
theorem swapIdUntwisted_leftTwist_ne_rightTwist :
    swapIdUntwisted.leftTwist ≠ swapIdUntwisted.rightTwist := by
  intro h
  have h1 := congrArg Prod.fst (LinearMap.congr_fun h (1, 0))
  simp [swapIdUntwisted] at h1

/-- `Coalgebra.counit` on `ℤ × ℤ` is not a counit of `swapIdUntwisted`. -/
theorem swapIdUntwisted_not_isCounit :
    ¬ swapIdUntwisted.IsCounit (Coalgebra.counit (R := ℤ)) := by
  intro h
  have h1 := congrArg Prod.fst (h.lid_rTensor_comul_apply (1, 0))
  simp [swapIdUntwisted] at h1

/-- `swapIdUntwisted` fails BiHom-coassociativity. -/
theorem swapIdUntwisted_not_isBiHomCoassociative :
    ¬ swapIdUntwisted.IsBiHomCoassociative := by
  intro h
  have h1 :
      evalTriple (LinearMap.fst ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ)
          ((1, 0) ⊗ₜ[ℤ] ((1, 0) ⊗ₜ[ℤ] (0, 1))) =
        evalTriple (LinearMap.fst ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ)
          ((1, 0) ⊗ₜ[ℤ] ((1, 0) ⊗ₜ[ℤ] (1, 0))) := by
    simpa [swapIdUntwisted, Prod.comul_apply] using
      congrArg (evalTriple (LinearMap.fst ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ)
        (LinearMap.snd ℤ ℤ ℤ)) (h.coassoc_apply (1, 0))
  rw [evalTriple_tmul, evalTriple_tmul] at h1
  simp at h1

end Examples
end BiHomCoalgebra

end PaperLib
