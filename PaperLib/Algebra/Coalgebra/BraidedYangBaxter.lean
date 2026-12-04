module

public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Braided Yang–Baxter Operators on Module Tensor Squares

This module develops the linear (braided) Yang–Baxter equation on tensor squares `V ⊗[R] V` over
an arbitrary commutative semiring `R`:

1. **Three-factor extensions and Yang–Baxter composites (`LinearMap.braidedMap12`,
   `LinearMap.braidedMap23`, `LinearMap.braidedYBELeft`, `LinearMap.braidedYBERight`)**:
   the canonical extensions `α ∘ (r ⊗ id_V) ∘ α⁻¹` and `id_V ⊗ r` of an `R`-linear endomorphism
   `r : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)` to `V ⊗[R] (V ⊗[R] V)`, together with the triple composites
   `r₁₂ ∘ r₂₃ ∘ r₁₂` and `r₂₃ ∘ r₁₂ ∘ r₂₃`.
2. **Solutions and homomorphisms (`LinearMap.IsBraidedYBE`, `LinearMap.IsBraidedYBEHom`)**:
   pure-tensor (`isBraidedYBE_iff_tmul`) and left-associated (`isBraidedYBE_iff_leftAssoc`)
   characterizations of the braided Yang–Baxter equation, identity and composition of Yang–Baxter
   homomorphisms, intertwining along `braidedMap12`/`braidedMap23`/`braidedYBELeft`/
   `braidedYBERight`, pushforward along surjective homomorphisms, transport along linear
   equivalences (`IsBraidedYBE.congr`), and the canonical flip solution `TensorProduct.comm R V V`.
3. **Invertible braided Yang–Baxter operators (`LinearEquiv.IsBraidedYBEOperator`)**:
   equivalence-bundled solutions closed under inversion (`IsBraidedYBEOperator.symm`) and linear
   equivalence conjugation (`IsBraidedYBEOperator.congr`).

All declarations in this module hold under standard Lean axioms.

## Main declarations

- `LinearMap.braidedMap12`, `LinearMap.braidedMap23`, `LinearMap.braidedYBELeft`,
  `LinearMap.braidedYBERight`.
- `LinearMap.IsBraidedYBE`, `LinearMap.isBraidedYBE_iff_tmul`,
  `LinearMap.isBraidedYBE_iff_leftAssoc`, `LinearMap.isBraidedYBE_tensorComm`.
- `LinearMap.IsBraidedYBEHom`, `LinearMap.IsBraidedYBEHom.id`, `LinearMap.IsBraidedYBEHom.comp`,
  `LinearMap.IsBraidedYBEHom.isBraidedYBE_of_surjective`,
  `LinearMap.IsBraidedYBEHom.isBraidedYBE_iff_of_linearEquiv`, `LinearMap.IsBraidedYBE.congr`.
- `LinearEquiv.IsBraidedYBEOperator`, `LinearEquiv.IsBraidedYBEOperator.symm`,
  `LinearEquiv.IsBraidedYBEOperator.congr`, `LinearEquiv.isBraidedYBEOperator_tensorComm`.
-/

public section

open scoped TensorProduct

namespace LinearMap

section BraidedYBE

variable (R V : Type*) [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- Extension `α ∘ (r ⊗ id_V) ∘ α⁻¹` of `r : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)` to the first two factors
of `V ⊗[R] (V ⊗[R] V)`. -/
def braidedMap12 (r : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) :
    (V ⊗[R] (V ⊗[R] V)) →ₗ[R] (V ⊗[R] (V ⊗[R] V)) :=
  (_root_.TensorProduct.assoc R V V V).toLinearMap ∘ₗ
    _root_.TensorProduct.map r LinearMap.id ∘ₗ
    (_root_.TensorProduct.assoc R V V V).symm.toLinearMap

/-- Definitional unfolding of `LinearMap.braidedMap12`. -/
theorem braidedMap12_def (r : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) :
    braidedMap12 R V r =
      (_root_.TensorProduct.assoc R V V V).toLinearMap ∘ₗ
        _root_.TensorProduct.map r LinearMap.id ∘ₗ
        (_root_.TensorProduct.assoc R V V V).symm.toLinearMap := (rfl)

@[simp, grind =] theorem braidedMap12_tmul (r : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) (x y z : V) :
    braidedMap12 R V r (x ⊗ₜ[R] (y ⊗ₜ[R] z)) =
      _root_.TensorProduct.assoc R V V V (r (x ⊗ₜ[R] y) ⊗ₜ[R] z) := (rfl)

/-- Extension `id_V ⊗ r` of `r : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)` to the last two factors of
`V ⊗[R] (V ⊗[R] V)`. -/
def braidedMap23 (r : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) :
    (V ⊗[R] (V ⊗[R] V)) →ₗ[R] (V ⊗[R] (V ⊗[R] V)) :=
  _root_.TensorProduct.map LinearMap.id r

/-- Definitional unfolding of `LinearMap.braidedMap23`. -/
theorem braidedMap23_def (r : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) :
    braidedMap23 R V r = _root_.TensorProduct.map LinearMap.id r := (rfl)

@[simp, grind =] theorem braidedMap23_tmul (r : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) (x y z : V) :
    braidedMap23 R V r (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = x ⊗ₜ[R] r (y ⊗ₜ[R] z) := (rfl)

/-- Left-hand composite `r₁₂ ∘ r₂₃ ∘ r₁₂` of the braided Yang–Baxter equation on
`V ⊗[R] (V ⊗[R] V)`, corresponding under `TensorProduct.assoc R V V V` to
`(r ⊗ id_V) ∘ α⁻¹ ∘ (id_V ⊗ r) ∘ α ∘ (r ⊗ id_V)`. -/
def braidedYBELeft (r : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) :
    (V ⊗[R] (V ⊗[R] V)) →ₗ[R] (V ⊗[R] (V ⊗[R] V)) :=
  braidedMap12 R V r ∘ₗ braidedMap23 R V r ∘ₗ braidedMap12 R V r

/-- Definitional unfolding of `LinearMap.braidedYBELeft`. -/
theorem braidedYBELeft_def (r : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) :
    braidedYBELeft R V r =
      braidedMap12 R V r ∘ₗ braidedMap23 R V r ∘ₗ braidedMap12 R V r := (rfl)

@[simp, grind =] theorem braidedYBELeft_apply (r : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V))
    (t : V ⊗[R] (V ⊗[R] V)) :
    braidedYBELeft R V r t =
      braidedMap12 R V r (braidedMap23 R V r (braidedMap12 R V r t)) := (rfl)

/-- Explicit associator expansion of `LinearMap.braidedYBELeft` via
`TensorProduct.assoc R V V V`. -/
theorem braidedYBELeft_eq_assoc_comp (r : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) :
    braidedYBELeft R V r =
      (_root_.TensorProduct.assoc R V V V).toLinearMap ∘ₗ
        (_root_.TensorProduct.map r LinearMap.id ∘ₗ
          (_root_.TensorProduct.assoc R V V V).symm.toLinearMap ∘ₗ
          _root_.TensorProduct.map LinearMap.id r ∘ₗ
          (_root_.TensorProduct.assoc R V V V).toLinearMap ∘ₗ
          _root_.TensorProduct.map r LinearMap.id) ∘ₗ
        (_root_.TensorProduct.assoc R V V V).symm.toLinearMap := by
  refine _root_.TensorProduct.ext_threefold' fun x y z ↦ ?_
  simp [braidedYBELeft_def, braidedMap12_def, braidedMap23_def]

/-- Right-hand composite `r₂₃ ∘ r₁₂ ∘ r₂₃` of the braided Yang–Baxter equation on
`V ⊗[R] (V ⊗[R] V)`, corresponding under `TensorProduct.assoc R V V V` to
`α⁻¹ ∘ (id_V ⊗ r) ∘ α ∘ (r ⊗ id_V) ∘ α⁻¹ ∘ (id_V ⊗ r) ∘ α`. -/
def braidedYBERight (r : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) :
    (V ⊗[R] (V ⊗[R] V)) →ₗ[R] (V ⊗[R] (V ⊗[R] V)) :=
  braidedMap23 R V r ∘ₗ braidedMap12 R V r ∘ₗ braidedMap23 R V r

/-- Definitional unfolding of `LinearMap.braidedYBERight`. -/
theorem braidedYBERight_def (r : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) :
    braidedYBERight R V r =
      braidedMap23 R V r ∘ₗ braidedMap12 R V r ∘ₗ braidedMap23 R V r := (rfl)

@[simp, grind =] theorem braidedYBERight_apply (r : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V))
    (t : V ⊗[R] (V ⊗[R] V)) :
    braidedYBERight R V r t =
      braidedMap23 R V r (braidedMap12 R V r (braidedMap23 R V r t)) := (rfl)

/-- Explicit associator expansion of `LinearMap.braidedYBERight` via
`TensorProduct.assoc R V V V`. -/
theorem braidedYBERight_eq_assoc_comp (r : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) :
    braidedYBERight R V r =
      _root_.TensorProduct.map LinearMap.id r ∘ₗ
        (_root_.TensorProduct.assoc R V V V).toLinearMap ∘ₗ
        _root_.TensorProduct.map r LinearMap.id ∘ₗ
        (_root_.TensorProduct.assoc R V V V).symm.toLinearMap ∘ₗ
        _root_.TensorProduct.map LinearMap.id r := by
  refine _root_.TensorProduct.ext_threefold' fun x y z ↦ ?_
  simp [braidedYBERight_def, braidedMap12_def, braidedMap23_def]

/-- A linear map `r : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)` satisfies the braided (quantum) Yang–Baxter
equation on `V` if `r₁₂ ∘ r₂₃ ∘ r₁₂ = r₂₃ ∘ r₁₂ ∘ r₂₃` on `V ⊗[R] (V ⊗[R] V)`. -/
def IsBraidedYBE (r : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) : Prop :=
  braidedYBELeft R V r = braidedYBERight R V r

/-- Definitional unfolding of `LinearMap.IsBraidedYBE`. -/
theorem isBraidedYBE_def (r : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) :
    IsBraidedYBE R V r = (braidedYBELeft R V r = braidedYBERight R V r) := (rfl)

/-- Equivalence characterization of `LinearMap.IsBraidedYBE` as equality of triple composites. -/
theorem isBraidedYBE_iff (r : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) :
    IsBraidedYBE R V r ↔ braidedYBELeft R V r = braidedYBERight R V r := (Iff.rfl)

/-- Pure-tensor characterization of `LinearMap.IsBraidedYBE` on `x ⊗ₜ[R] (y ⊗ₜ[R] z)`. -/
theorem isBraidedYBE_iff_tmul (r : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) :
    IsBraidedYBE R V r ↔
      ∀ x y z : V,
        braidedYBELeft R V r (x ⊗ₜ[R] (y ⊗ₜ[R] z)) =
          braidedYBERight R V r (x ⊗ₜ[R] (y ⊗ₜ[R] z)) := by
  rw [isBraidedYBE_iff]
  exact ⟨fun h x y z ↦ DFunLike.congr_fun h _, fun h ↦ _root_.TensorProduct.ext_threefold' h⟩

/-- Left-associated characterization of `LinearMap.IsBraidedYBE` on `((V ⊗[R] V) ⊗[R] V)` as
`(r ⊗ id) ∘ α⁻¹ ∘ (id ⊗ r) ∘ α ∘ (r ⊗ id) =
α⁻¹ ∘ (id ⊗ r) ∘ α ∘ (r ⊗ id) ∘ α⁻¹ ∘ (id ⊗ r) ∘ α`. -/
theorem isBraidedYBE_iff_leftAssoc (r : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) :
    IsBraidedYBE R V r ↔
      _root_.TensorProduct.map r LinearMap.id ∘ₗ
          (_root_.TensorProduct.assoc R V V V).symm.toLinearMap ∘ₗ
          _root_.TensorProduct.map LinearMap.id r ∘ₗ
          (_root_.TensorProduct.assoc R V V V).toLinearMap ∘ₗ
          _root_.TensorProduct.map r LinearMap.id =
        (_root_.TensorProduct.assoc R V V V).symm.toLinearMap ∘ₗ
          _root_.TensorProduct.map LinearMap.id r ∘ₗ
          (_root_.TensorProduct.assoc R V V V).toLinearMap ∘ₗ
          _root_.TensorProduct.map r LinearMap.id ∘ₗ
          (_root_.TensorProduct.assoc R V V V).symm.toLinearMap ∘ₗ
          _root_.TensorProduct.map LinearMap.id r ∘ₗ
          (_root_.TensorProduct.assoc R V V V).toLinearMap := by
  let α := _root_.TensorProduct.assoc R V V V
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [isBraidedYBE_iff] at h
    refine _root_.TensorProduct.ext_threefold fun x y z ↦ ?_
    have hxyz := DFunLike.congr_fun h (x ⊗ₜ[R] (y ⊗ₜ[R] z))
    simpa [α, braidedYBELeft_def, braidedYBERight_def, braidedMap12_def, braidedMap23_def] using
      congrArg α.symm hxyz
  · rw [isBraidedYBE_iff_tmul]
    intro x y z
    have hxyz := DFunLike.congr_fun h ((x ⊗ₜ[R] y) ⊗ₜ[R] z)
    simpa [α, braidedYBELeft_def, braidedYBERight_def, braidedMap12_def, braidedMap23_def] using
      congrArg α hxyz

/-- The canonical tensor flip `TensorProduct.comm R V V` satisfies the braided Yang–Baxter
equation on `V`. -/
@[simp] theorem isBraidedYBE_tensorComm :
    IsBraidedYBE R V (_root_.TensorProduct.comm R V V).toLinearMap := by
  rw [isBraidedYBE_iff_tmul]; intro x y z; simp

end BraidedYBE

section BraidedYBEHom

variable (R V₁ V₂ V₃ : Type*) [CommSemiring R]
  [AddCommMonoid V₁] [Module R V₁]
  [AddCommMonoid V₂] [Module R V₂]
  [AddCommMonoid V₃] [Module R V₃]

/-- A linear map `f : V₁ →ₗ[R] V₂` is a homomorphism between braided operators `r₁` on `V₁` and
`r₂` on `V₂` if `(f ⊗ f) ∘ r₁ = r₂ ∘ (f ⊗ f)`. -/
def IsBraidedYBEHom (r₁ : (V₁ ⊗[R] V₁) →ₗ[R] (V₁ ⊗[R] V₁))
    (r₂ : (V₂ ⊗[R] V₂) →ₗ[R] (V₂ ⊗[R] V₂)) (f : V₁ →ₗ[R] V₂) : Prop :=
  _root_.TensorProduct.map f f ∘ₗ r₁ = r₂ ∘ₗ _root_.TensorProduct.map f f

/-- Definitional unfolding of `LinearMap.IsBraidedYBEHom`. -/
theorem isBraidedYBEHom_def (r₁ : (V₁ ⊗[R] V₁) →ₗ[R] (V₁ ⊗[R] V₁))
    (r₂ : (V₂ ⊗[R] V₂) →ₗ[R] (V₂ ⊗[R] V₂)) (f : V₁ →ₗ[R] V₂) :
    IsBraidedYBEHom R V₁ V₂ r₁ r₂ f =
      (_root_.TensorProduct.map f f ∘ₗ r₁ = r₂ ∘ₗ _root_.TensorProduct.map f f) := (rfl)

/-- Equivalence characterization of `LinearMap.IsBraidedYBEHom`. -/
theorem isBraidedYBEHom_iff (r₁ : (V₁ ⊗[R] V₁) →ₗ[R] (V₁ ⊗[R] V₁))
    (r₂ : (V₂ ⊗[R] V₂) →ₗ[R] (V₂ ⊗[R] V₂)) (f : V₁ →ₗ[R] V₂) :
    IsBraidedYBEHom R V₁ V₂ r₁ r₂ f ↔
      _root_.TensorProduct.map f f ∘ₗ r₁ = r₂ ∘ₗ _root_.TensorProduct.map f f := (Iff.rfl)

/-- Pure-tensor characterization of `LinearMap.IsBraidedYBEHom`. -/
theorem isBraidedYBEHom_iff_tmul (r₁ : (V₁ ⊗[R] V₁) →ₗ[R] (V₁ ⊗[R] V₁))
    (r₂ : (V₂ ⊗[R] V₂) →ₗ[R] (V₂ ⊗[R] V₂)) (f : V₁ →ₗ[R] V₂) :
    IsBraidedYBEHom R V₁ V₂ r₁ r₂ f ↔
      ∀ x y : V₁, _root_.TensorProduct.map f f (r₁ (x ⊗ₜ[R] y)) = r₂ (f x ⊗ₜ[R] f y) := by
  rw [isBraidedYBEHom_iff]
  exact ⟨fun h x y ↦ DFunLike.congr_fun h (x ⊗ₜ[R] y), fun h ↦ _root_.TensorProduct.ext' h⟩

/-- The identity linear map is a braided Yang–Baxter homomorphism. -/
@[simp] theorem IsBraidedYBEHom.id (r : (V₁ ⊗[R] V₁) →ₗ[R] (V₁ ⊗[R] V₁)) :
    IsBraidedYBEHom R V₁ V₁ r r LinearMap.id := by
  simp [isBraidedYBEHom_iff]

variable {R V₁ V₂ V₃}

/-- Composition of braided Yang–Baxter homomorphisms. -/
theorem IsBraidedYBEHom.comp {r₁ : (V₁ ⊗[R] V₁) →ₗ[R] (V₁ ⊗[R] V₁)}
    {r₂ : (V₂ ⊗[R] V₂) →ₗ[R] (V₂ ⊗[R] V₂)} {r₃ : (V₃ ⊗[R] V₃) →ₗ[R] (V₃ ⊗[R] V₃)}
    {g : V₂ →ₗ[R] V₃} {f : V₁ →ₗ[R] V₂}
    (hg : IsBraidedYBEHom R V₂ V₃ r₂ r₃ g) (hf : IsBraidedYBEHom R V₁ V₂ r₁ r₂ f) :
    IsBraidedYBEHom R V₁ V₃ r₁ r₃ (g ∘ₗ f) := by
  rw [isBraidedYBEHom_iff] at hg hf ⊢
  rw [_root_.TensorProduct.map_comp, LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc, hg,
    LinearMap.comp_assoc]

/-- Intertwining property of `IsBraidedYBEHom` on `braidedMap12`. -/
theorem IsBraidedYBEHom.braidedMap12_comp {r₁ : (V₁ ⊗[R] V₁) →ₗ[R] (V₁ ⊗[R] V₁)}
    {r₂ : (V₂ ⊗[R] V₂) →ₗ[R] (V₂ ⊗[R] V₂)} {f : V₁ →ₗ[R] V₂}
    (hf : IsBraidedYBEHom R V₁ V₂ r₁ r₂ f) :
    _root_.TensorProduct.map f (_root_.TensorProduct.map f f) ∘ₗ braidedMap12 R V₁ r₁ =
      braidedMap12 R V₂ r₂ ∘ₗ _root_.TensorProduct.map f (_root_.TensorProduct.map f f) := by
  have hf_id : _root_.TensorProduct.map (_root_.TensorProduct.map f f) f ∘ₗ
        _root_.TensorProduct.map r₁ LinearMap.id =
      _root_.TensorProduct.map r₂ LinearMap.id ∘ₗ
        _root_.TensorProduct.map (_root_.TensorProduct.map f f) f := by
    rw [← _root_.TensorProduct.map_comp, ← _root_.TensorProduct.map_comp,
      (isBraidedYBEHom_iff R V₁ V₂ r₁ r₂ f).mp hf, LinearMap.comp_id, LinearMap.id_comp]
  refine _root_.TensorProduct.ext_threefold' fun x y z ↦ ?_
  have hxyz := DFunLike.congr_fun hf_id ((x ⊗ₜ[R] y) ⊗ₜ[R] z)
  simpa [braidedMap12_def, _root_.TensorProduct.map_map_assoc] using
    (_root_.TensorProduct.map_map_assoc f f f (r₁ (x ⊗ₜ[R] y) ⊗ₜ[R] z)).trans
      (congrArg (_root_.TensorProduct.assoc R V₂ V₂ V₂) hxyz)

/-- Intertwining property of `IsBraidedYBEHom` on `braidedMap23`. -/
theorem IsBraidedYBEHom.braidedMap23_comp {r₁ : (V₁ ⊗[R] V₁) →ₗ[R] (V₁ ⊗[R] V₁)}
    {r₂ : (V₂ ⊗[R] V₂) →ₗ[R] (V₂ ⊗[R] V₂)} {f : V₁ →ₗ[R] V₂}
    (hf : IsBraidedYBEHom R V₁ V₂ r₁ r₂ f) :
    _root_.TensorProduct.map f (_root_.TensorProduct.map f f) ∘ₗ braidedMap23 R V₁ r₁ =
      braidedMap23 R V₂ r₂ ∘ₗ _root_.TensorProduct.map f (_root_.TensorProduct.map f f) := by
  rw [braidedMap23_def, braidedMap23_def, ← _root_.TensorProduct.map_comp,
    ← _root_.TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp,
    (isBraidedYBEHom_iff R V₁ V₂ r₁ r₂ f).mp hf]

/-- Intertwining property of `IsBraidedYBEHom` on `braidedYBELeft`. -/
theorem IsBraidedYBEHom.braidedYBELeft_comp {r₁ : (V₁ ⊗[R] V₁) →ₗ[R] (V₁ ⊗[R] V₁)}
    {r₂ : (V₂ ⊗[R] V₂) →ₗ[R] (V₂ ⊗[R] V₂)} {f : V₁ →ₗ[R] V₂}
    (hf : IsBraidedYBEHom R V₁ V₂ r₁ r₂ f) :
    _root_.TensorProduct.map f (_root_.TensorProduct.map f f) ∘ₗ braidedYBELeft R V₁ r₁ =
      braidedYBELeft R V₂ r₂ ∘ₗ _root_.TensorProduct.map f (_root_.TensorProduct.map f f) := by
  calc
    _root_.TensorProduct.map f (_root_.TensorProduct.map f f) ∘ₗ braidedYBELeft R V₁ r₁
      = (_root_.TensorProduct.map f (_root_.TensorProduct.map f f) ∘ₗ braidedMap12 R V₁ r₁) ∘ₗ
          braidedMap23 R V₁ r₁ ∘ₗ braidedMap12 R V₁ r₁ := by
          simp only [braidedYBELeft_def, LinearMap.comp_assoc]
    _ = braidedMap12 R V₂ r₂ ∘ₗ
          (_root_.TensorProduct.map f (_root_.TensorProduct.map f f) ∘ₗ braidedMap23 R V₁ r₁) ∘ₗ
          braidedMap12 R V₁ r₁ := by
          rw [hf.braidedMap12_comp]; simp only [LinearMap.comp_assoc]
    _ = braidedMap12 R V₂ r₂ ∘ₗ braidedMap23 R V₂ r₂ ∘ₗ
          (_root_.TensorProduct.map f (_root_.TensorProduct.map f f) ∘ₗ
            braidedMap12 R V₁ r₁) := by
          rw [hf.braidedMap23_comp]; simp only [LinearMap.comp_assoc]
    _ = braidedYBELeft R V₂ r₂ ∘ₗ
          _root_.TensorProduct.map f (_root_.TensorProduct.map f f) := by
          rw [hf.braidedMap12_comp, braidedYBELeft_def]; simp only [LinearMap.comp_assoc]

/-- Intertwining property of `IsBraidedYBEHom` on `braidedYBERight`. -/
theorem IsBraidedYBEHom.braidedYBERight_comp {r₁ : (V₁ ⊗[R] V₁) →ₗ[R] (V₁ ⊗[R] V₁)}
    {r₂ : (V₂ ⊗[R] V₂) →ₗ[R] (V₂ ⊗[R] V₂)} {f : V₁ →ₗ[R] V₂}
    (hf : IsBraidedYBEHom R V₁ V₂ r₁ r₂ f) :
    _root_.TensorProduct.map f (_root_.TensorProduct.map f f) ∘ₗ braidedYBERight R V₁ r₁ =
      braidedYBERight R V₂ r₂ ∘ₗ _root_.TensorProduct.map f (_root_.TensorProduct.map f f) := by
  calc
    _root_.TensorProduct.map f (_root_.TensorProduct.map f f) ∘ₗ braidedYBERight R V₁ r₁
      = (_root_.TensorProduct.map f (_root_.TensorProduct.map f f) ∘ₗ braidedMap23 R V₁ r₁) ∘ₗ
          braidedMap12 R V₁ r₁ ∘ₗ braidedMap23 R V₁ r₁ := by
          simp only [braidedYBERight_def, LinearMap.comp_assoc]
    _ = braidedMap23 R V₂ r₂ ∘ₗ
          (_root_.TensorProduct.map f (_root_.TensorProduct.map f f) ∘ₗ braidedMap12 R V₁ r₁) ∘ₗ
          braidedMap23 R V₁ r₁ := by
          rw [hf.braidedMap23_comp]; simp only [LinearMap.comp_assoc]
    _ = braidedMap23 R V₂ r₂ ∘ₗ braidedMap12 R V₂ r₂ ∘ₗ
          (_root_.TensorProduct.map f (_root_.TensorProduct.map f f) ∘ₗ
            braidedMap23 R V₁ r₁) := by
          rw [hf.braidedMap12_comp]; simp only [LinearMap.comp_assoc]
    _ = braidedYBERight R V₂ r₂ ∘ₗ
          _root_.TensorProduct.map f (_root_.TensorProduct.map f f) := by
          rw [hf.braidedMap23_comp, braidedYBERight_def]; simp only [LinearMap.comp_assoc]

/-- A surjective braided Yang–Baxter homomorphism pushes forward braided Yang–Baxter solutions. -/
theorem IsBraidedYBEHom.isBraidedYBE_of_surjective {r₁ : (V₁ ⊗[R] V₁) →ₗ[R] (V₁ ⊗[R] V₁)}
    {r₂ : (V₂ ⊗[R] V₂) →ₗ[R] (V₂ ⊗[R] V₂)} {f : V₁ →ₗ[R] V₂}
    (hf : IsBraidedYBEHom R V₁ V₂ r₁ r₂ f) (hsurj : Function.Surjective f)
    (hr₁ : IsBraidedYBE R V₁ r₁) : IsBraidedYBE R V₂ r₂ := by
  rw [isBraidedYBE_iff_tmul]
  intro x₂ y₂ z₂
  obtain ⟨x₁, rfl⟩ := hsurj x₂
  obtain ⟨y₁, rfl⟩ := hsurj y₂
  obtain ⟨z₁, rfl⟩ := hsurj z₂
  have hL := DFunLike.congr_fun hf.braidedYBELeft_comp (x₁ ⊗ₜ[R] (y₁ ⊗ₜ[R] z₁))
  have hR := DFunLike.congr_fun hf.braidedYBERight_comp (x₁ ⊗ₜ[R] (y₁ ⊗ₜ[R] z₁))
  rw [isBraidedYBE_iff] at hr₁
  simpa using hL.symm.trans (by rw [LinearMap.comp_apply, hr₁]; exact hR)

/-- Inverse of an intertwining linear equivalence is a braided Yang–Baxter homomorphism. -/
theorem IsBraidedYBEHom.symm_of_linearEquiv {r₁ : (V₁ ⊗[R] V₁) →ₗ[R] (V₁ ⊗[R] V₁)}
    {r₂ : (V₂ ⊗[R] V₂) →ₗ[R] (V₂ ⊗[R] V₂)}
    (e : V₁ ≃ₗ[R] V₂) (he : IsBraidedYBEHom R V₁ V₂ r₁ r₂ e.toLinearMap) :
    IsBraidedYBEHom R V₂ V₁ r₂ r₁ e.symm.toLinearMap := by
  rw [isBraidedYBEHom_iff_tmul]
  intro x y
  apply (_root_.TensorProduct.congr e e).injective
  have hxy := (isBraidedYBEHom_iff_tmul R V₁ V₂ r₁ r₂ e.toLinearMap).mp he (e.symm x) (e.symm y)
  have hcomp : (_root_.TensorProduct.congr e e).toLinearMap ∘ₗ
        _root_.TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap = LinearMap.id :=
    _root_.TensorProduct.ext' fun a b ↦ by simp
  have hlhs : (_root_.TensorProduct.congr e e)
        (_root_.TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap (r₂ (x ⊗ₜ[R] y))) =
      r₂ (x ⊗ₜ[R] y) :=
    DFunLike.congr_fun hcomp (r₂ (x ⊗ₜ[R] y))
  have hrhs : (_root_.TensorProduct.congr e e) (r₁ (e.symm x ⊗ₜ[R] e.symm y)) =
      _root_.TensorProduct.map e.toLinearMap e.toLinearMap (r₁ (e.symm x ⊗ₜ[R] e.symm y)) := rfl
  change (_root_.TensorProduct.congr e e)
      (_root_.TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap (r₂ (x ⊗ₜ[R] y))) =
    (_root_.TensorProduct.congr e e) (r₁ (e.symm x ⊗ₜ[R] e.symm y))
  rw [hlhs, hrhs, hxy]; simp

/-- A linear equivalence intertwining `r₁` and `r₂` preserves and reflects `IsBraidedYBE`. -/
theorem IsBraidedYBEHom.isBraidedYBE_iff_of_linearEquiv
    {r₁ : (V₁ ⊗[R] V₁) →ₗ[R] (V₁ ⊗[R] V₁)} {r₂ : (V₂ ⊗[R] V₂) →ₗ[R] (V₂ ⊗[R] V₂)}
    (e : V₁ ≃ₗ[R] V₂) (he : IsBraidedYBEHom R V₁ V₂ r₁ r₂ e.toLinearMap) :
    IsBraidedYBE R V₁ r₁ ↔ IsBraidedYBE R V₂ r₂ :=
  ⟨he.isBraidedYBE_of_surjective e.surjective,
    (he.symm_of_linearEquiv e).isBraidedYBE_of_surjective e.symm.surjective⟩

/-- Transport of a braided Yang–Baxter map along a linear equivalence `e : V₁ ≃ₗ[R] V₂` by
conjugating with `TensorProduct.congr e e`. -/
theorem IsBraidedYBE.congr {r : (V₁ ⊗[R] V₁) →ₗ[R] (V₁ ⊗[R] V₁)}
    (hr : IsBraidedYBE R V₁ r) (e : V₁ ≃ₗ[R] V₂) :
    IsBraidedYBE R V₂
      ((_root_.TensorProduct.congr e e).toLinearMap ∘ₗ r ∘ₗ
        (_root_.TensorProduct.congr e e).symm.toLinearMap) := by
  have he : IsBraidedYBEHom R V₁ V₂ r
      ((_root_.TensorProduct.congr e e).toLinearMap ∘ₗ r ∘ₗ
        (_root_.TensorProduct.congr e e).symm.toLinearMap) e.toLinearMap := by
    rw [isBraidedYBEHom_iff]
    refine _root_.TensorProduct.ext' fun x y ↦ ?_
    simp
  exact he.isBraidedYBE_of_surjective e.surjective hr

end BraidedYBEHom

end LinearMap

namespace LinearEquiv

section BraidedYBEOperator

variable (R V : Type*) [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- An invertible linear map `r : (V ⊗[R] V) ≃ₗ[R] (V ⊗[R] V)` is a braided Yang–Baxter operator
if its underlying linear map satisfies `LinearMap.IsBraidedYBE R V r.toLinearMap`. -/
def IsBraidedYBEOperator (r : (V ⊗[R] V) ≃ₗ[R] (V ⊗[R] V)) : Prop :=
  LinearMap.IsBraidedYBE R V r.toLinearMap

/-- Definitional unfolding of `LinearEquiv.IsBraidedYBEOperator`. -/
theorem isBraidedYBEOperator_def (r : (V ⊗[R] V) ≃ₗ[R] (V ⊗[R] V)) :
    IsBraidedYBEOperator R V r = LinearMap.IsBraidedYBE R V r.toLinearMap := (rfl)

/-- Equivalence characterization of `LinearEquiv.IsBraidedYBEOperator`. -/
theorem isBraidedYBEOperator_iff (r : (V ⊗[R] V) ≃ₗ[R] (V ⊗[R] V)) :
    IsBraidedYBEOperator R V r ↔ LinearMap.IsBraidedYBE R V r.toLinearMap := (Iff.rfl)

/-- The canonical tensor flip equivalence `TensorProduct.comm R V V` is a braided Yang–Baxter
operator. -/
@[simp] theorem isBraidedYBEOperator_tensorComm :
    IsBraidedYBEOperator R V (_root_.TensorProduct.comm R V V) :=
  LinearMap.isBraidedYBE_tensorComm R V

variable {R V}

/-- Underlying `LinearMap.IsBraidedYBE` proof of a braided Yang–Baxter operator. -/
theorem IsBraidedYBEOperator.isBraidedYBE {r : (V ⊗[R] V) ≃ₗ[R] (V ⊗[R] V)}
    (hr : IsBraidedYBEOperator R V r) : LinearMap.IsBraidedYBE R V r.toLinearMap := hr

/-- Inverse of a braided Yang–Baxter operator is again a braided Yang–Baxter operator. -/
theorem IsBraidedYBEOperator.symm {r : (V ⊗[R] V) ≃ₗ[R] (V ⊗[R] V)}
    (hr : IsBraidedYBEOperator R V r) : IsBraidedYBEOperator R V r.symm := by
  let α := _root_.TensorProduct.assoc R V V V
  let e12 : (V ⊗[R] (V ⊗[R] V)) ≃ₗ[R] (V ⊗[R] (V ⊗[R] V)) :=
    α.symm.trans ((_root_.TensorProduct.congr r (LinearEquiv.refl R V)).trans α)
  let e23 : (V ⊗[R] (V ⊗[R] V)) ≃ₗ[R] (V ⊗[R] (V ⊗[R] V)) :=
    _root_.TensorProduct.congr (LinearEquiv.refl R V) r
  have he12 : e12.toLinearMap = LinearMap.braidedMap12 R V r.toLinearMap :=
    _root_.TensorProduct.ext_threefold' fun _ _ _ ↦ rfl
  have he23 : e23.toLinearMap = LinearMap.braidedMap23 R V r.toLinearMap :=
    _root_.TensorProduct.ext_threefold' fun _ _ _ ↦ rfl
  have he12s : e12.symm.toLinearMap = LinearMap.braidedMap12 R V r.symm.toLinearMap :=
    _root_.TensorProduct.ext_threefold' fun _ _ _ ↦ by simp [e12, α]
  have he23s : e23.symm.toLinearMap = LinearMap.braidedMap23 R V r.symm.toLinearMap :=
    _root_.TensorProduct.ext_threefold' fun _ _ _ ↦ by simp [e23]
  have heq : e12.trans (e23.trans e12) = e23.trans (e12.trans e23) := by
    apply LinearEquiv.toLinearMap_injective
    have hL : (e12.trans (e23.trans e12)).toLinearMap =
        LinearMap.braidedYBELeft R V r.toLinearMap := by
      ext x; simp [LinearMap.braidedYBELeft_def, ← he12, ← he23]
    have hR : (e23.trans (e12.trans e23)).toLinearMap =
        LinearMap.braidedYBERight R V r.toLinearMap := by
      ext x; simp [LinearMap.braidedYBERight_def, ← he12, ← he23]
    rw [hL, hR]
    exact (LinearMap.isBraidedYBE_iff R V r.toLinearMap).mp hr.isBraidedYBE
  have hsymm := congrArg LinearEquiv.symm heq
  rw [isBraidedYBEOperator_iff, LinearMap.isBraidedYBE_iff]
  have hLs : (e12.trans (e23.trans e12)).symm.toLinearMap =
      LinearMap.braidedYBELeft R V r.symm.toLinearMap := by
    ext x; simp [LinearMap.braidedYBELeft_def, ← he12s, ← he23s]
  have hRs : (e23.trans (e12.trans e23)).symm.toLinearMap =
      LinearMap.braidedYBERight R V r.symm.toLinearMap := by
    ext x; simp [LinearMap.braidedYBERight_def, ← he12s, ← he23s]
  rw [← hLs, ← hRs, hsymm]

/-- Transport of a braided Yang–Baxter operator along a linear equivalence `e : V ≃ₗ[R] V₂`. -/
theorem IsBraidedYBEOperator.congr {V₂ : Type*} [AddCommMonoid V₂] [Module R V₂]
    {r : (V ⊗[R] V) ≃ₗ[R] (V ⊗[R] V)}
    (hr : IsBraidedYBEOperator R V r) (e : V ≃ₗ[R] V₂) :
    IsBraidedYBEOperator R V₂
      ((_root_.TensorProduct.congr e e).symm.trans
        (r.trans (_root_.TensorProduct.congr e e))) := by
  rw [isBraidedYBEOperator_iff]
  have hcoe : ((_root_.TensorProduct.congr e e).symm.trans
        (r.trans (_root_.TensorProduct.congr e e))).toLinearMap =
      (_root_.TensorProduct.congr e e).toLinearMap ∘ₗ r.toLinearMap ∘ₗ
        (_root_.TensorProduct.congr e e).symm.toLinearMap :=
    _root_.TensorProduct.ext' fun x y ↦ rfl
  rw [hcoe]
  exact hr.isBraidedYBE.congr e

end BraidedYBEOperator

end LinearEquiv

namespace LinearMap

/-- A linear equivalence intertwining two braided Yang–Baxter operators preserves and reflects
`LinearEquiv.IsBraidedYBEOperator`. -/
theorem IsBraidedYBEHom.isBraidedYBEOperator_iff_of_linearEquiv
    {R V₁ V₂ : Type*} [CommSemiring R]
    [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid V₂] [Module R V₂]
    {r₁ : (V₁ ⊗[R] V₁) ≃ₗ[R] (V₁ ⊗[R] V₁)} {r₂ : (V₂ ⊗[R] V₂) ≃ₗ[R] (V₂ ⊗[R] V₂)}
    (e : V₁ ≃ₗ[R] V₂) (he : IsBraidedYBEHom R V₁ V₂ r₁.toLinearMap r₂.toLinearMap e.toLinearMap) :
    LinearEquiv.IsBraidedYBEOperator R V₁ r₁ ↔ LinearEquiv.IsBraidedYBEOperator R V₂ r₂ :=
  he.isBraidedYBE_iff_of_linearEquiv e

end LinearMap

end
