module

public import PaperLib.Algebra.Coalgebra.BraidedYangBaxter
public import PaperLib.Algebra.Coalgebra.Basic
public import Mathlib.RingTheory.Coalgebra.Basic
public import Mathlib.RingTheory.Coalgebra.Hom
public import Mathlib.RingTheory.Coalgebra.TensorProduct

import TauCeti.Algebra.Coalgebra.Basic

/-!
# Linear Shelves, Linear Racks, and Lebed's Braiding Theorem

This module develops the coalgebraic theory of linear shelves, linear racks, and Lebed's braiding
construction over arbitrary commutative semirings:

1. **Linear shelves and linear racks (`Coalgebra.IsLinearShelf`, `Coalgebra.IsLinearRack`,
   `Coalgebra.IsLinearRackHom`)**: coalgebraic self-distributivity
   `(u ◁ v) ◁ w = (u ◁ w_{(1)}) ◁ (v ◁ w_{(2)})`, twisted rack invertibility
   `(u ◁ v_{(2)}) ◁⁻¹ v_{(1)} = ε(v) • u = (u ◁⁻¹ v_{(2)}) ◁ v_{(1)}`, automatic preservation of
   `invAct` by linear rack homomorphisms (`Coalgebra.IsLinearRackHom.invAct`), and uniqueness of
   `invAct` (`Coalgebra.IsLinearRack.invAct_unique`).
2. **Lebed's braiding (`Coalgebra.IsLinearShelf.braiding`, `Coalgebra.IsLinearShelf.isBraidedYBE`,
   `Coalgebra.IsLinearRack.braidingEquiv`, `Coalgebra.IsLinearRack.isBraidedYBEOperator`)**: the
   braiding `u ⊗ v ↦ v_{(1)} ⊗ (u ◁ v_{(2)})`, Lebed's theorem that every linear shelf on a
   cocommutative coalgebra yields a braided Yang–Baxter solution, two-sided invertibility for
   linear racks without assuming cocommutativity, and functoriality under linear rack homomorphisms
   (`Coalgebra.IsLinearRackHom.isBraidedYBEHom`).
3. **Canonical models and `[Nontrivial]` witnesses**: the trivial linear rack on any coalgebra
   (`Coalgebra.trivialLinearRackAct`), permutation linear racks on set-like coalgebras `X →₀ R`
   (`Finsupp.permLinearRackAct`), and the right-projection linear shelf
   (`Coalgebra.rightProjLinearShelfAct`) witnessing on `Fin 2 →₀ ℤ` that `Coalgebra.IsLinearShelf`
   is strictly weaker than `Coalgebra.IsLinearRack`.

All declarations in this module hold under standard Lean axioms.

## Main declarations

- `Coalgebra.IsLinearShelf`, `Coalgebra.IsLinearRack`, `Coalgebra.IsLinearRack.invAct_unique`,
  `Coalgebra.IsLinearRackHom`, `Coalgebra.IsLinearRackHom.invAct`.
- `Coalgebra.IsLinearShelf.braiding`, `Coalgebra.IsLinearShelf.isBraidedYBE`,
  `Coalgebra.IsLinearRack.braidingInv`, `Coalgebra.IsLinearRack.braidingEquiv`,
  `Coalgebra.IsLinearRack.isBraidedYBEOperator`, `Coalgebra.IsLinearRackHom.isBraidedYBEHom`.
- `Coalgebra.trivialLinearRackAct`, `Coalgebra.isLinearRack_trivial`,
  `Coalgebra.braiding_trivialLinearRackAct`, `Finsupp.permLinearRackAct`,
  `Finsupp.isLinearRack_permLinearRackAct`, `Coalgebra.rightProjLinearShelfAct`,
  `Coalgebra.isLinearShelf_rightProjLinearShelfAct`,
  `Finsupp.not_exists_isLinearRack_rightProjLinearShelfAct_fin_two`,
  `Finsupp.not_exists_isLinearRack_rightProjLinearShelfAct_fin_two_rat`.
-/

public section

open scoped TensorProduct

namespace Coalgebra

section LinearShelfAndRack

variable (R C : Type*) [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- A coalgebra homomorphism `act : (C ⊗[R] C) →ₗc[R] C` is a linear shelf on the `R`-coalgebra `C`
if it satisfies the coalgebraic right self-distributivity law
`(u ◁ v) ◁ w = (u ◁ w_{(1)}) ◁ (v ◁ w_{(2)})` as linear maps `((C ⊗[R] C) ⊗[R] C) →ₗ[R] C`. -/
def IsLinearShelf (act : (C ⊗[R] C) →ₗc[R] C) : Prop :=
  act.toLinearMap ∘ₗ _root_.TensorProduct.map act.toLinearMap LinearMap.id =
    act.toLinearMap ∘ₗ _root_.TensorProduct.map act.toLinearMap act.toLinearMap ∘ₗ
      (_root_.TensorProduct.tensorTensorTensorComm R C C C C).toLinearMap ∘ₗ
      _root_.TensorProduct.map LinearMap.id (comul (R := R) (A := C))

/-- Definitional unfolding of `Coalgebra.IsLinearShelf`. -/
theorem isLinearShelf_def (act : (C ⊗[R] C) →ₗc[R] C) :
    IsLinearShelf R C act =
      (act.toLinearMap ∘ₗ _root_.TensorProduct.map act.toLinearMap LinearMap.id =
        act.toLinearMap ∘ₗ _root_.TensorProduct.map act.toLinearMap act.toLinearMap ∘ₗ
          (_root_.TensorProduct.tensorTensorTensorComm R C C C C).toLinearMap ∘ₗ
          _root_.TensorProduct.map LinearMap.id (comul (R := R) (A := C))) := (rfl)

/-- Equivalence characterization of `Coalgebra.IsLinearShelf`. -/
theorem isLinearShelf_iff (act : (C ⊗[R] C) →ₗc[R] C) :
    IsLinearShelf R C act ↔
      act.toLinearMap ∘ₗ _root_.TensorProduct.map act.toLinearMap LinearMap.id =
        act.toLinearMap ∘ₗ _root_.TensorProduct.map act.toLinearMap act.toLinearMap ∘ₗ
          (_root_.TensorProduct.tensorTensorTensorComm R C C C C).toLinearMap ∘ₗ
          _root_.TensorProduct.map LinearMap.id (comul (R := R) (A := C)) := (Iff.rfl)

/-- Pure-tensor characterization of `Coalgebra.IsLinearShelf`. -/
theorem isLinearShelf_iff_tmul (act : (C ⊗[R] C) →ₗc[R] C) :
    IsLinearShelf R C act ↔
      ∀ u v w : C,
        act (act (u ⊗ₜ[R] v) ⊗ₜ[R] w) =
          act (_root_.TensorProduct.map act.toLinearMap act.toLinearMap
            (_root_.TensorProduct.tensorTensorTensorComm R C C C C
              ((u ⊗ₜ[R] v) ⊗ₜ[R] comul (R := R) w))) := by
  rw [isLinearShelf_iff]
  exact ⟨fun h u v w ↦ DFunLike.congr_fun h ((u ⊗ₜ[R] v) ⊗ₜ[R] w),
    fun h ↦ _root_.TensorProduct.ext_threefold h⟩

/-- A pair of coalgebra homomorphisms `act invAct : (C ⊗[R] C) →ₗc[R] C` forms a linear rack on `C`
if both `act` and `invAct` are linear shelves and satisfy the twisted inverse identities
`(u ◁ v_{(2)}) ◁⁻¹ v_{(1)} = ε(v) • u = (u ◁⁻¹ v_{(2)}) ◁ v_{(1)}`. -/
def IsLinearRack (act invAct : (C ⊗[R] C) →ₗc[R] C) : Prop :=
  IsLinearShelf R C act ∧
    IsLinearShelf R C invAct ∧
    invAct.toLinearMap ∘ₗ _root_.TensorProduct.map act.toLinearMap LinearMap.id ∘ₗ
        (_root_.TensorProduct.assoc R C C C).symm.toLinearMap ∘ₗ
        _root_.TensorProduct.map LinearMap.id
          ((_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ comul (R := R) (A := C)) =
      (_root_.TensorProduct.rid R C).toLinearMap ∘ₗ
        _root_.TensorProduct.map LinearMap.id (counit (R := R) (A := C)) ∧
    act.toLinearMap ∘ₗ _root_.TensorProduct.map invAct.toLinearMap LinearMap.id ∘ₗ
        (_root_.TensorProduct.assoc R C C C).symm.toLinearMap ∘ₗ
        _root_.TensorProduct.map LinearMap.id
          ((_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ comul (R := R) (A := C)) =
      (_root_.TensorProduct.rid R C).toLinearMap ∘ₗ
        _root_.TensorProduct.map LinearMap.id (counit (R := R) (A := C))

/-- Definitional unfolding of `Coalgebra.IsLinearRack`. -/
theorem isLinearRack_def (act invAct : (C ⊗[R] C) →ₗc[R] C) :
    IsLinearRack R C act invAct =
      (IsLinearShelf R C act ∧
        IsLinearShelf R C invAct ∧
        invAct.toLinearMap ∘ₗ _root_.TensorProduct.map act.toLinearMap LinearMap.id ∘ₗ
            (_root_.TensorProduct.assoc R C C C).symm.toLinearMap ∘ₗ
            _root_.TensorProduct.map LinearMap.id
              ((_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ comul (R := R) (A := C)) =
          (_root_.TensorProduct.rid R C).toLinearMap ∘ₗ
            _root_.TensorProduct.map LinearMap.id (counit (R := R) (A := C)) ∧
        act.toLinearMap ∘ₗ _root_.TensorProduct.map invAct.toLinearMap LinearMap.id ∘ₗ
            (_root_.TensorProduct.assoc R C C C).symm.toLinearMap ∘ₗ
            _root_.TensorProduct.map LinearMap.id
              ((_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ comul (R := R) (A := C)) =
          (_root_.TensorProduct.rid R C).toLinearMap ∘ₗ
            _root_.TensorProduct.map LinearMap.id (counit (R := R) (A := C))) := (rfl)

/-- Equivalence characterization of `Coalgebra.IsLinearRack`. -/
theorem isLinearRack_iff (act invAct : (C ⊗[R] C) →ₗc[R] C) :
    IsLinearRack R C act invAct ↔
      IsLinearShelf R C act ∧
        IsLinearShelf R C invAct ∧
        invAct.toLinearMap ∘ₗ _root_.TensorProduct.map act.toLinearMap LinearMap.id ∘ₗ
            (_root_.TensorProduct.assoc R C C C).symm.toLinearMap ∘ₗ
            _root_.TensorProduct.map LinearMap.id
              ((_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ comul (R := R) (A := C)) =
          (_root_.TensorProduct.rid R C).toLinearMap ∘ₗ
            _root_.TensorProduct.map LinearMap.id (counit (R := R) (A := C)) ∧
        act.toLinearMap ∘ₗ _root_.TensorProduct.map invAct.toLinearMap LinearMap.id ∘ₗ
            (_root_.TensorProduct.assoc R C C C).symm.toLinearMap ∘ₗ
            _root_.TensorProduct.map LinearMap.id
              ((_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ comul (R := R) (A := C)) =
          (_root_.TensorProduct.rid R C).toLinearMap ∘ₗ
            _root_.TensorProduct.map LinearMap.id (counit (R := R) (A := C)) := (Iff.rfl)

/-- Pure-tensor characterization of `Coalgebra.IsLinearRack`. -/
theorem isLinearRack_iff_tmul (act invAct : (C ⊗[R] C) →ₗc[R] C) :
    IsLinearRack R C act invAct ↔
      IsLinearShelf R C act ∧
        IsLinearShelf R C invAct ∧
        (∀ u v : C,
          invAct (_root_.TensorProduct.map act.toLinearMap LinearMap.id
            ((_root_.TensorProduct.assoc R C C C).symm
              (u ⊗ₜ[R] _root_.TensorProduct.comm R C C (comul (R := R) v)))) =
            counit (R := R) v • u) ∧
        (∀ u v : C,
          act (_root_.TensorProduct.map invAct.toLinearMap LinearMap.id
            ((_root_.TensorProduct.assoc R C C C).symm
              (u ⊗ₜ[R] _root_.TensorProduct.comm R C C (comul (R := R) v)))) =
            counit (R := R) v • u) := by
  rw [isLinearRack_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_ <;>
  · refine ⟨fun h u v ↦ by simpa using DFunLike.congr_fun h (u ⊗ₜ[R] v),
      fun h ↦ _root_.TensorProduct.ext' fun u v ↦ by simpa using h u v⟩

variable {R C}

/-- Sweedler `Coalgebra.Repr` evaluation of the self-distributive law of a linear shelf. -/
theorem IsLinearShelf.self_distrib_repr {act : (C ⊗[R] C) →ₗc[R] C}
    (h : IsLinearShelf R C act) (u v : C) {w : C} {ι : Type*} (rw : Repr R w ι) :
    act (act (u ⊗ₜ[R] v) ⊗ₜ[R] w) =
      ∑ i ∈ rw.index, act (act (u ⊗ₜ[R] rw.left i) ⊗ₜ[R] act (v ⊗ₜ[R] rw.right i)) := by
  rw [(isLinearShelf_iff_tmul R C act).mp h u v w, ← rw.eq, _root_.TensorProduct.tmul_sum,
    map_sum, map_sum, map_sum]; rfl

/-- On a group-like element `w`, a linear shelf satisfies the classical shelf identity
`(u ◁ v) ◁ w = (u ◁ w) ◁ (v ◁ w)`. -/
theorem IsLinearShelf.self_distrib_of_isGroupLikeElem {act : (C ⊗[R] C) →ₗc[R] C}
    (h : IsLinearShelf R C act) (u v : C) {w : C} (hw : IsGroupLikeElem R w) :
    act (act (u ⊗ₜ[R] v) ⊗ₜ[R] w) = act (act (u ⊗ₜ[R] w) ⊗ₜ[R] act (v ⊗ₜ[R] w)) := by
  rw [(isLinearShelf_iff_tmul R C act).mp h u v w, hw.comul_eq_tmul_self]; rfl

/-- Forward linear shelf projection from `Coalgebra.IsLinearRack`. -/
theorem IsLinearRack.isLinearShelf_left {act invAct : (C ⊗[R] C) →ₗc[R] C}
    (h : IsLinearRack R C act invAct) : IsLinearShelf R C act := h.1

/-- Inverse linear shelf projection from `Coalgebra.IsLinearRack`. -/
theorem IsLinearRack.isLinearShelf_right {act invAct : (C ⊗[R] C) →ₗc[R] C}
    (h : IsLinearRack R C act invAct) : IsLinearShelf R C invAct := h.2.1

/-- Symmetry of `Coalgebra.IsLinearRack` under exchanging `act` and `invAct`. -/
theorem IsLinearRack.symm {act invAct : (C ⊗[R] C) →ₗc[R] C}
    (h : IsLinearRack R C act invAct) : IsLinearRack R C invAct act :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Left twisted inverse identity `(u ◁ v_{(2)}) ◁⁻¹ v_{(1)} = ε(v) • u` along any `Coalgebra.Repr`
for `v`. -/
theorem IsLinearRack.invAct_act_repr {act invAct : (C ⊗[R] C) →ₗc[R] C}
    (h : IsLinearRack R C act invAct) (u : C) {v : C} {ι : Type*} (rv : Repr R v ι) :
    ∑ i ∈ rv.index, invAct (act (u ⊗ₜ[R] rv.right i) ⊗ₜ[R] rv.left i) =
      counit (R := R) v • u := by
  have h1 := ((isLinearRack_iff_tmul R C act invAct).mp h).2.2.1 u v
  rw [← rv.eq, map_sum, _root_.TensorProduct.tmul_sum, map_sum, map_sum, map_sum] at h1
  exact h1

/-- Right twisted inverse identity `(u ◁⁻¹ v_{(2)}) ◁ v_{(1)} = ε(v) • u` along any `Coalgebra.Repr`
for `v`. -/
theorem IsLinearRack.act_invAct_repr {act invAct : (C ⊗[R] C) →ₗc[R] C}
    (h : IsLinearRack R C act invAct) (u : C) {v : C} {ι : Type*} (rv : Repr R v ι) :
    ∑ i ∈ rv.index, act (invAct (u ⊗ₜ[R] rv.right i) ⊗ₜ[R] rv.left i) =
      counit (R := R) v • u :=
  h.symm.invAct_act_repr u rv

end LinearShelfAndRack

section LinearRackHom

variable (R C₁ C₂ : Type*) [CommSemiring R]
  [AddCommMonoid C₁] [Module R C₁] [Coalgebra R C₁]
  [AddCommMonoid C₂] [Module R C₂] [Coalgebra R C₂]

/-- A coalgebra homomorphism `f : C₁ →ₗc[R] C₂` is a linear rack (or linear shelf) homomorphism
from `(C₁, act₁)` to `(C₂, act₂)` if `f ∘ act₁ = act₂ ∘ (f ⊗ f)`. -/
def IsLinearRackHom (act₁ : (C₁ ⊗[R] C₁) →ₗc[R] C₁) (act₂ : (C₂ ⊗[R] C₂) →ₗc[R] C₂)
    (f : C₁ →ₗc[R] C₂) : Prop :=
  f.toLinearMap ∘ₗ act₁.toLinearMap =
    act₂.toLinearMap ∘ₗ _root_.TensorProduct.map f.toLinearMap f.toLinearMap

/-- Definitional unfolding of `Coalgebra.IsLinearRackHom`. -/
theorem isLinearRackHom_def (act₁ : (C₁ ⊗[R] C₁) →ₗc[R] C₁) (act₂ : (C₂ ⊗[R] C₂) →ₗc[R] C₂)
    (f : C₁ →ₗc[R] C₂) :
    IsLinearRackHom R C₁ C₂ act₁ act₂ f =
      (f.toLinearMap ∘ₗ act₁.toLinearMap =
        act₂.toLinearMap ∘ₗ _root_.TensorProduct.map f.toLinearMap f.toLinearMap) := (rfl)

/-- Equivalence characterization of `Coalgebra.IsLinearRackHom`. -/
theorem isLinearRackHom_iff (act₁ : (C₁ ⊗[R] C₁) →ₗc[R] C₁) (act₂ : (C₂ ⊗[R] C₂) →ₗc[R] C₂)
    (f : C₁ →ₗc[R] C₂) :
    IsLinearRackHom R C₁ C₂ act₁ act₂ f ↔
      f.toLinearMap ∘ₗ act₁.toLinearMap =
        act₂.toLinearMap ∘ₗ _root_.TensorProduct.map f.toLinearMap f.toLinearMap := (Iff.rfl)

/-- Pure-tensor characterization of `Coalgebra.IsLinearRackHom`. -/
theorem isLinearRackHom_iff_tmul (act₁ : (C₁ ⊗[R] C₁) →ₗc[R] C₁)
    (act₂ : (C₂ ⊗[R] C₂) →ₗc[R] C₂) (f : C₁ →ₗc[R] C₂) :
    IsLinearRackHom R C₁ C₂ act₁ act₂ f ↔
      ∀ x y : C₁, f (act₁ (x ⊗ₜ[R] y)) = act₂ (f x ⊗ₜ[R] f y) := by
  rw [isLinearRackHom_iff]
  exact ⟨fun h x y ↦ DFunLike.congr_fun h (x ⊗ₜ[R] y), fun h ↦ _root_.TensorProduct.ext' h⟩

/-- The identity coalgebra homomorphism is a linear rack homomorphism. -/
@[simp] theorem IsLinearRackHom.id (act : (C₁ ⊗[R] C₁) →ₗc[R] C₁) :
    IsLinearRackHom R C₁ C₁ act act (CoalgHom.id R C₁) := by
  simp [isLinearRackHom_iff]

variable {R C₁ C₂}

/-- Pointwise evaluation `f (act₁ (x ⊗ₜ y)) = act₂ (f x ⊗ₜ f y)` of a linear rack homomorphism. -/
theorem IsLinearRackHom.map_tmul {act₁ : (C₁ ⊗[R] C₁) →ₗc[R] C₁}
    {act₂ : (C₂ ⊗[R] C₂) →ₗc[R] C₂} {f : C₁ →ₗc[R] C₂}
    (hf : IsLinearRackHom R C₁ C₂ act₁ act₂ f) (x y : C₁) :
    f (act₁ (x ⊗ₜ[R] y)) = act₂ (f x ⊗ₜ[R] f y) :=
  (isLinearRackHom_iff_tmul R C₁ C₂ act₁ act₂ f).mp hf x y

/-- Composition of linear rack homomorphisms. -/
theorem IsLinearRackHom.comp {C₃ : Type*} [AddCommMonoid C₃] [Module R C₃] [Coalgebra R C₃]
    {act₁ : (C₁ ⊗[R] C₁) →ₗc[R] C₁} {act₂ : (C₂ ⊗[R] C₂) →ₗc[R] C₂}
    {act₃ : (C₃ ⊗[R] C₃) →ₗc[R] C₃} {g : C₂ →ₗc[R] C₃} {f : C₁ →ₗc[R] C₂}
    (hg : IsLinearRackHom R C₂ C₃ act₂ act₃ g) (hf : IsLinearRackHom R C₁ C₂ act₁ act₂ f) :
    IsLinearRackHom R C₁ C₃ act₁ act₃ (g.comp f) := by
  rw [isLinearRackHom_iff_tmul]; intro x y; simp [hg.map_tmul, hf.map_tmul]

/-- Every linear rack homomorphism `f : C₁ →ₗc[R] C₂` automatically preserves the twisted inverse
operations `invAct₁` and `invAct₂`. -/
theorem IsLinearRackHom.invAct {act₁ invAct₁ : (C₁ ⊗[R] C₁) →ₗc[R] C₁}
    {act₂ invAct₂ : (C₂ ⊗[R] C₂) →ₗc[R] C₂} {f : C₁ →ₗc[R] C₂}
    (h₁ : IsLinearRack R C₁ act₁ invAct₁) (h₂ : IsLinearRack R C₂ act₂ invAct₂)
    (hf : IsLinearRackHom R C₁ C₂ act₁ act₂ f) :
    IsLinearRackHom R C₁ C₂ invAct₁ invAct₂ f := by
  rw [isLinearRackHom_iff_tmul]
  intro u v
  let rv := Repr.arbitrary R v
  let rl := fun i ↦ Repr.arbitrary R (rv.left i)
  let rr := fun i ↦ Repr.arbitrary R (rv.right i)
  let Φ : (C₁ ⊗[R] (C₁ ⊗[R] C₁)) →ₗ[R] C₂ :=
    invAct₂.toLinearMap ∘ₗ (_root_.TensorProduct.comm R C₂ C₂).toLinearMap ∘ₗ
      _root_.TensorProduct.map f.toLinearMap
        (f.toLinearMap ∘ₗ act₁.toLinearMap ∘ₗ (_root_.TensorProduct.comm R C₁ C₁).toLinearMap ∘ₗ
          _root_.TensorProduct.map LinearMap.id
            (invAct₁.toLinearMap ∘ₗ _root_.TensorProduct.mk R C₁ C₁ u))
  have hΦ (a b c : C₁) :
      Φ (a ⊗ₜ[R] (b ⊗ₜ[R] c)) =
        invAct₂ (f (act₁ (invAct₁ (u ⊗ₜ[R] c) ⊗ₜ[R] b)) ⊗ₜ[R] f a) := rfl
  have hcoassoc := congrArg Φ (Coalgebra.sum_tmul_tmul_eq rv rl rr)
  simp only [map_sum, hΦ] at hcoassoc
  have hL : ∑ i ∈ rv.index, ∑ j ∈ (rl i).index,
        invAct₂ (f (act₁ (invAct₁ (u ⊗ₜ[R] rv.right i) ⊗ₜ[R] (rl i).right j)) ⊗ₜ[R]
          f ((rl i).left j)) =
      f (invAct₁ (u ⊗ₜ[R] v)) := by
    calc
      ∑ i ∈ rv.index, ∑ j ∈ (rl i).index,
          invAct₂ (f (act₁ (invAct₁ (u ⊗ₜ[R] rv.right i) ⊗ₜ[R] (rl i).right j)) ⊗ₜ[R]
            f ((rl i).left j))
        = ∑ i ∈ rv.index, ∑ j ∈ (rl i).index,
            invAct₂ (act₂ (f (invAct₁ (u ⊗ₜ[R] rv.right i)) ⊗ₜ[R]
              ((rl i).induced f).right j) ⊗ₜ[R] ((rl i).induced f).left j) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              rw [hf.map_tmul]; rfl
      _ = ∑ i ∈ rv.index,
            counit (R := R) (f (rv.left i)) • f (invAct₁ (u ⊗ₜ[R] rv.right i)) :=
            Finset.sum_congr rfl fun i _ ↦ h₂.invAct_act_repr _ ((rl i).induced f)
      _ = f (invAct₁ (u ⊗ₜ[R] ∑ i ∈ rv.index, counit (R := R) (rv.left i) • rv.right i)) := by
            rw [_root_.TensorProduct.tmul_sum, map_sum, map_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [CoalgHomClass.counit_comp_apply, ← map_smul, ← map_smul,
                _root_.TensorProduct.tmul_smul]
      _ = f (invAct₁ (u ⊗ₜ[R] v)) := by rw [Coalgebra.sum_counit_smul rv]
  have hR : ∑ i ∈ rv.index, ∑ j ∈ (rr i).index,
        invAct₂ (f (act₁ (invAct₁ (u ⊗ₜ[R] (rr i).right j) ⊗ₜ[R] (rr i).left j)) ⊗ₜ[R]
          f (rv.left i)) =
      invAct₂ (f u ⊗ₜ[R] f v) := by
    calc
      ∑ i ∈ rv.index, ∑ j ∈ (rr i).index,
          invAct₂ (f (act₁ (invAct₁ (u ⊗ₜ[R] (rr i).right j) ⊗ₜ[R] (rr i).left j)) ⊗ₜ[R]
            f (rv.left i))
        = ∑ i ∈ rv.index,
            invAct₂ (f (∑ j ∈ (rr i).index,
                act₁ (invAct₁ (u ⊗ₜ[R] (rr i).right j) ⊗ₜ[R] (rr i).left j)) ⊗ₜ[R]
              f (rv.left i)) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [map_sum, _root_.TensorProduct.sum_tmul, map_sum]
      _ = ∑ i ∈ rv.index,
            invAct₂ (f (counit (R := R) (rv.right i) • u) ⊗ₜ[R] f (rv.left i)) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [h₁.act_invAct_repr u (rr i)]
      _ = invAct₂ (f u ⊗ₜ[R] f (∑ i ∈ rv.index, counit (R := R) (rv.right i) • rv.left i)) := by
            rw [map_sum, _root_.TensorProduct.tmul_sum, map_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [map_smul, map_smul, _root_.TensorProduct.smul_tmul,
                _root_.TensorProduct.tmul_smul]
      _ = invAct₂ (f u ⊗ₜ[R] f v) := by rw [Coalgebra.sum_smul_counit rv]
  exact hL.symm.trans (hcoassoc.trans hR)

/-- In any linear rack `(C₁, act, invAct)`, the twisted inverse coalgebra morphism `invAct` is
uniquely determined by `act`. -/
theorem IsLinearRack.invAct_unique {act invAct₁ invAct₂ : (C₁ ⊗[R] C₁) →ₗc[R] C₁}
    (h₁ : IsLinearRack R C₁ act invAct₁) (h₂ : IsLinearRack R C₁ act invAct₂) :
    invAct₁ = invAct₂ := by
  have hid := (IsLinearRackHom.id R C₁ act).invAct h₁ h₂
  apply CoalgHom.linearMapOfClass_injective
  refine _root_.TensorProduct.ext' fun u v ↦ ?_
  simpa using hid.map_tmul u v

end LinearRackHom

section LebedBraiding

variable (R C : Type*) [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- Lebed's braiding map `(C ⊗[R] C) →ₗ[R] (C ⊗[R] C)` associated to `act : (C ⊗[R] C) →ₗc[R] C`,
sending `u ⊗ₜ v` to `v_{(1)} ⊗ₜ (u ◁ v_{(2)})`. -/
def IsLinearShelf.braiding (act : (C ⊗[R] C) →ₗc[R] C) : (C ⊗[R] C) →ₗ[R] (C ⊗[R] C) :=
  _root_.TensorProduct.map LinearMap.id act.toLinearMap ∘ₗ
    (_root_.TensorProduct.leftComm R C C C).toLinearMap ∘ₗ
    _root_.TensorProduct.map LinearMap.id (comul (R := R) (A := C))

/-- Definitional unfolding of `Coalgebra.IsLinearShelf.braiding`. -/
theorem IsLinearShelf.braiding_def (act : (C ⊗[R] C) →ₗc[R] C) :
    IsLinearShelf.braiding R C act =
      _root_.TensorProduct.map LinearMap.id act.toLinearMap ∘ₗ
        (_root_.TensorProduct.leftComm R C C C).toLinearMap ∘ₗ
        _root_.TensorProduct.map LinearMap.id (comul (R := R) (A := C)) := (rfl)

/-- Evaluation of `Coalgebra.IsLinearShelf.braiding` on a pure tensor `u ⊗ₜ[R] v`. -/
theorem IsLinearShelf.braiding_tmul (act : (C ⊗[R] C) →ₗc[R] C) (u v : C) :
    IsLinearShelf.braiding R C act (u ⊗ₜ[R] v) =
      _root_.TensorProduct.map LinearMap.id
        (act.toLinearMap ∘ₗ _root_.TensorProduct.mk R C C u) (comul (R := R) v) := by
  let rv := Repr.arbitrary R v
  rw [braiding_def, LinearMap.comp_apply, LinearMap.comp_apply, _root_.TensorProduct.map_tmul,
    LinearMap.id_apply, ← rv.eq, _root_.TensorProduct.tmul_sum, map_sum, map_sum, map_sum]; rfl

/-- Sweedler `Coalgebra.Repr` formula for `Coalgebra.IsLinearShelf.braiding`:
`braiding (u ⊗ₜ v) = ∑ i, v_{(1)i} ⊗ₜ (u ◁ v_{(2)i})`. -/
theorem IsLinearShelf.braiding_repr (act : (C ⊗[R] C) →ₗc[R] C) (u : C) {v : C} {ι : Type*}
    (rv : Repr R v ι) :
    IsLinearShelf.braiding R C act (u ⊗ₜ[R] v) =
      ∑ i ∈ rv.index, rv.left i ⊗ₜ[R] act (u ⊗ₜ[R] rv.right i) := by
  rw [braiding_tmul, ← rv.eq, map_sum]; rfl

/-- Inverse braiding linear map `(C ⊗[R] C) →ₗ[R] (C ⊗[R] C)` associated to `invAct`, sending
`u ⊗ₜ v` to `(v ◁⁻¹ u_{(2)}) ⊗ₜ u_{(1)}`. -/
def IsLinearRack.braidingInv (invAct : (C ⊗[R] C) →ₗc[R] C) : (C ⊗[R] C) →ₗ[R] (C ⊗[R] C) :=
  _root_.TensorProduct.map invAct.toLinearMap LinearMap.id ∘ₗ
    (_root_.TensorProduct.assoc R C C C).symm.toLinearMap ∘ₗ
    _root_.TensorProduct.map LinearMap.id
      ((_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ comul (R := R) (A := C)) ∘ₗ
    (_root_.TensorProduct.comm R C C).toLinearMap

/-- Definitional unfolding of `Coalgebra.IsLinearRack.braidingInv`. -/
theorem IsLinearRack.braidingInv_def (invAct : (C ⊗[R] C) →ₗc[R] C) :
    IsLinearRack.braidingInv R C invAct =
      _root_.TensorProduct.map invAct.toLinearMap LinearMap.id ∘ₗ
        (_root_.TensorProduct.assoc R C C C).symm.toLinearMap ∘ₗ
        _root_.TensorProduct.map LinearMap.id
          ((_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ comul (R := R) (A := C)) ∘ₗ
        (_root_.TensorProduct.comm R C C).toLinearMap := (rfl)

/-- Sweedler `Coalgebra.Repr` formula for `Coalgebra.IsLinearRack.braidingInv`:
`braidingInv (u ⊗ₜ v) = ∑ i, (v ◁⁻¹ u_{(2)i}) ⊗ₜ u_{(1)i}`. -/
theorem IsLinearRack.braidingInv_repr (invAct : (C ⊗[R] C) →ₗc[R] C) {u : C} {ι : Type*}
    (ru : Repr R u ι) (v : C) :
    IsLinearRack.braidingInv R C invAct (u ⊗ₜ[R] v) =
      ∑ i ∈ ru.index, invAct (v ⊗ₜ[R] ru.right i) ⊗ₜ[R] ru.left i := by
  simp only [braidingInv_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    _root_.TensorProduct.comm_tmul, _root_.TensorProduct.map_tmul, LinearMap.id_apply]
  rw [← ru.eq, map_sum, _root_.TensorProduct.tmul_sum, map_sum, map_sum]; rfl

variable {R C}

/-- On a group-like second tensor factor `v`, `braiding (u ⊗ₜ v) = v ⊗ₜ act (u ⊗ₜ v)`. -/
theorem IsLinearShelf.braiding_tmul_of_isGroupLikeElem (act : (C ⊗[R] C) →ₗc[R] C) (u : C)
    {v : C} (hv : IsGroupLikeElem R v) :
    IsLinearShelf.braiding R C act (u ⊗ₜ[R] v) = v ⊗ₜ[R] act (u ⊗ₜ[R] v) := by
  rw [braiding_tmul, hv.comul_eq_tmul_self]; rfl

/-- **Lebed's theorem (linear shelf Yang–Baxter solution)**: for any linear shelf `act` on a
cocommutative `R`-coalgebra `C`, the braiding `u ⊗ₜ v ↦ v_{(1)} ⊗ₜ (u ◁ v_{(2)})` satisfies the
braided Yang–Baxter equation on `C`. -/
theorem IsLinearShelf.isBraidedYBE [IsCocomm R C] {act : (C ⊗[R] C) →ₗc[R] C}
    (h : IsLinearShelf R C act) :
    LinearMap.IsBraidedYBE R C (IsLinearShelf.braiding R C act) := by
  rw [LinearMap.isBraidedYBE_iff_tmul]
  intro u v w
  let rv := Repr.arbitrary R v
  let rw := Repr.arbitrary R w
  let rwa := fun j ↦ Repr.arbitrary R (rw.left j)
  let rwb := fun j ↦ Repr.arbitrary R (rw.right j)
  let Φ : ((C ⊗[R] C) ⊗[R] ((C ⊗[R] C) ⊗[R] (C ⊗[R] C))) →ₗ[R] (C ⊗[R] (C ⊗[R] C)) :=
    (_root_.TensorProduct.assoc R C C C).toLinearMap ∘ₗ
      _root_.TensorProduct.map
        (_root_.TensorProduct.map LinearMap.id act.toLinearMap ∘ₗ
          (_root_.TensorProduct.leftComm R C C C).toLinearMap)
        (act.toLinearMap ∘ₗ _root_.TensorProduct.map LinearMap.id act.toLinearMap ∘ₗ
          (_root_.TensorProduct.leftComm R C C C).toLinearMap) ∘ₗ
      (_root_.TensorProduct.tensorTensorTensorComm R C C (C ⊗[R] C) (C ⊗[R] C)).toLinearMap ∘ₗ
      _root_.TensorProduct.map LinearMap.id
        (_root_.TensorProduct.map LinearMap.id
          (_root_.TensorProduct.map (act.toLinearMap ∘ₗ _root_.TensorProduct.mk R C C u)
            LinearMap.id))
  have hΦ (v₁ v₂ w₁ w₂ w₃ w₄ : C) :
      Φ ((v₁ ⊗ₜ[R] v₂) ⊗ₜ[R] ((w₁ ⊗ₜ[R] w₂) ⊗ₜ[R] (w₃ ⊗ₜ[R] w₄))) =
        w₁ ⊗ₜ[R] (act (v₁ ⊗ₜ[R] w₂) ⊗ₜ[R]
          act (act (u ⊗ₜ[R] w₃) ⊗ₜ[R] act (v₂ ⊗ₜ[R] w₄))) := rfl
  have hmap_w :
      _root_.TensorProduct.map (comul (R := R)) (comul (R := R)) (comul (R := R) w) =
        ∑ j ∈ rw.index, ∑ p ∈ (rwa j).index, ∑ q ∈ (rwb j).index,
          ((rwa j).left p ⊗ₜ[R] (rwa j).right p) ⊗ₜ[R]
            ((rwb j).left q ⊗ₜ[R] (rwb j).right q) := by
    rw [← rw.eq, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [_root_.TensorProduct.map_tmul, ← (rwa j).eq, ← (rwb j).eq, _root_.TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun p _ ↦ _root_.TensorProduct.tmul_sum ..
  have hL :
      LinearMap.braidedYBELeft R C (braiding R C act) (u ⊗ₜ[R] (v ⊗ₜ[R] w)) =
        Φ (comul (R := R) v ⊗ₜ[R]
          _root_.TensorProduct.map (comul (R := R)) (comul (R := R)) (comul (R := R) w)) := by
    calc
      LinearMap.braidedYBELeft R C (braiding R C act) (u ⊗ₜ[R] (v ⊗ₜ[R] w))
        = ∑ i ∈ rv.index, LinearMap.braidedMap12 R C (braiding R C act)
            (LinearMap.braidedMap23 R C (braiding R C act)
              (rv.left i ⊗ₜ[R] (act (u ⊗ₜ[R] rv.right i) ⊗ₜ[R] w))) := by
            rw [LinearMap.braidedYBELeft_apply, LinearMap.braidedMap12_tmul,
              braiding_repr R C act u rv, _root_.TensorProduct.sum_tmul, map_sum, map_sum,
              map_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [_root_.TensorProduct.assoc_tmul]
      _ = ∑ i ∈ rv.index, ∑ j ∈ rw.index, ∑ p ∈ (rwa j).index, ∑ q ∈ (rwb j).index,
            (rwa j).left p ⊗ₜ[R] (act (rv.left i ⊗ₜ[R] (rwa j).right p) ⊗ₜ[R]
              act (act (u ⊗ₜ[R] (rwb j).left q) ⊗ₜ[R] act (rv.right i ⊗ₜ[R] (rwb j).right q))) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [LinearMap.braidedMap23_tmul, braiding_repr R C act _ rw,
              _root_.TensorProduct.tmul_sum, map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [LinearMap.braidedMap12_tmul, braiding_repr R C act _ (rwa j),
              h.self_distrib_repr u (rv.right i) (rwb j), _root_.TensorProduct.sum_tmul, map_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [_root_.TensorProduct.assoc_tmul, _root_.TensorProduct.tmul_sum,
              _root_.TensorProduct.tmul_sum]
      _ = Φ (comul (R := R) v ⊗ₜ[R]
            _root_.TensorProduct.map (comul (R := R)) (comul (R := R)) (comul (R := R) w)) := by
            symm
            rw [hmap_w, ← rv.eq, _root_.TensorProduct.sum_tmul, map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [_root_.TensorProduct.tmul_sum, map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [_root_.TensorProduct.tmul_sum, map_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [_root_.TensorProduct.tmul_sum, map_sum]
            exact Finset.sum_congr rfl fun q _ ↦ hΦ ..
  have hR :
      LinearMap.braidedYBERight R C (braiding R C act) (u ⊗ₜ[R] (v ⊗ₜ[R] w)) =
        Φ (comul (R := R) v ⊗ₜ[R]
          _root_.TensorProduct.tensorTensorTensorComm R C C C C
            (_root_.TensorProduct.map (comul (R := R)) (comul (R := R)) (comul (R := R) w))) := by
    calc
      LinearMap.braidedYBERight R C (braiding R C act) (u ⊗ₜ[R] (v ⊗ₜ[R] w))
        = ∑ j ∈ rw.index, LinearMap.braidedMap23 R C (braiding R C act)
            (LinearMap.braidedMap12 R C (braiding R C act)
              (u ⊗ₜ[R] (rw.left j ⊗ₜ[R] act (v ⊗ₜ[R] rw.right j)))) := by
            rw [LinearMap.braidedYBERight_apply, LinearMap.braidedMap23_tmul,
              braiding_repr R C act v rw, _root_.TensorProduct.tmul_sum, map_sum, map_sum]
      _ = ∑ j ∈ rw.index, ∑ p ∈ (rwa j).index, ∑ i ∈ rv.index, ∑ q ∈ (rwb j).index,
            (rwa j).left p ⊗ₜ[R] (act (rv.left i ⊗ₜ[R] (rwb j).left q) ⊗ₜ[R]
              act (act (u ⊗ₜ[R] (rwa j).right p) ⊗ₜ[R]
                act (rv.right i ⊗ₜ[R] (rwb j).right q))) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hact_comul : comul (R := R) (act (v ⊗ₜ[R] rw.right j)) =
                ∑ i ∈ rv.index, ∑ q ∈ (rwb j).index,
                  act (rv.left i ⊗ₜ[R] (rwb j).left q) ⊗ₜ[R]
                    act (rv.right i ⊗ₜ[R] (rwb j).right q) := by
              have hc := (CoalgHomClass.map_comp_comul_apply act (v ⊗ₜ[R] rw.right j)).symm
              rw [_root_.TensorProduct.comul_tmul, ← rv.eq, ← (rwb j).eq,
                _root_.TensorProduct.sum_tmul, map_sum, map_sum] at hc
              refine hc.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
              rw [_root_.TensorProduct.tmul_sum, map_sum, map_sum]; rfl
            rw [LinearMap.braidedMap12_tmul, braiding_repr R C act u (rwa j),
              _root_.TensorProduct.sum_tmul, map_sum, map_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [_root_.TensorProduct.assoc_tmul, LinearMap.braidedMap23_tmul, braiding_tmul,
              hact_comul, map_sum, _root_.TensorProduct.tmul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_sum, _root_.TensorProduct.tmul_sum]; rfl
      _ = ∑ j ∈ rw.index, ∑ i ∈ rv.index, ∑ p ∈ (rwa j).index, ∑ q ∈ (rwb j).index,
            (rwa j).left p ⊗ₜ[R] (act (rv.left i ⊗ₜ[R] (rwb j).left q) ⊗ₜ[R]
              act (act (u ⊗ₜ[R] (rwa j).right p) ⊗ₜ[R]
                act (rv.right i ⊗ₜ[R] (rwb j).right q))) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i ∈ rv.index, ∑ j ∈ rw.index, ∑ p ∈ (rwa j).index, ∑ q ∈ (rwb j).index,
            (rwa j).left p ⊗ₜ[R] (act (rv.left i ⊗ₜ[R] (rwb j).left q) ⊗ₜ[R]
              act (act (u ⊗ₜ[R] (rwa j).right p) ⊗ₜ[R]
                act (rv.right i ⊗ₜ[R] (rwb j).right q))) := Finset.sum_comm
      _ = Φ (comul (R := R) v ⊗ₜ[R]
            _root_.TensorProduct.tensorTensorTensorComm R C C C C
              (_root_.TensorProduct.map (comul (R := R)) (comul (R := R)) (comul (R := R) w))) := by
            symm
            rw [hmap_w, map_sum, ← rv.eq, _root_.TensorProduct.sum_tmul, map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [_root_.TensorProduct.tmul_sum, map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_sum, _root_.TensorProduct.tmul_sum, map_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [map_sum, _root_.TensorProduct.tmul_sum, map_sum]
            exact Finset.sum_congr rfl fun q _ ↦ by
              rw [_root_.TensorProduct.tensorTensorTensorComm_tmul, hΦ]
  have hcocomm :
      _root_.TensorProduct.map (comul (R := R)) (comul (R := R)) (comul (R := R) w) =
        _root_.TensorProduct.tensorTensorTensorComm R C C C C
          (_root_.TensorProduct.map (comul (R := R)) (comul (R := R)) (comul (R := R) w)) :=
    CoalgHomClass.map_comp_comul_apply (comulCoalgHom R C) w
  rw [hL, hR, ← hcocomm]

/-- Left inverse identity `braidingInv ∘ braiding = id` for any linear rack `(C, act, invAct)`. -/
theorem IsLinearRack.braidingInv_comp_braiding {act invAct : (C ⊗[R] C) →ₗc[R] C}
    (h : IsLinearRack R C act invAct) :
    IsLinearRack.braidingInv R C invAct ∘ₗ IsLinearShelf.braiding R C act = LinearMap.id := by
  refine _root_.TensorProduct.ext' fun u v ↦ ?_
  let rv := Repr.arbitrary R v
  let rl := fun i ↦ Repr.arbitrary R (rv.left i)
  let rr := fun i ↦ Repr.arbitrary R (rv.right i)
  let Ψ : (C ⊗[R] (C ⊗[R] C)) →ₗ[R] (C ⊗[R] C) :=
    (_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ
      _root_.TensorProduct.map LinearMap.id
        (invAct.toLinearMap ∘ₗ (_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ
          _root_.TensorProduct.map LinearMap.id
            (act.toLinearMap ∘ₗ _root_.TensorProduct.mk R C C u))
  have hΨ (a b c : C) :
      Ψ (a ⊗ₜ[R] (b ⊗ₜ[R] c)) = invAct (act (u ⊗ₜ[R] c) ⊗ₜ[R] b) ⊗ₜ[R] a := rfl
  have hcoassoc := congrArg Ψ (Coalgebra.sum_tmul_tmul_eq rv rl rr)
  simp only [map_sum, hΨ] at hcoassoc
  simp only [LinearMap.comp_apply, LinearMap.id_apply, IsLinearShelf.braiding_repr R C act u rv,
    map_sum]
  calc
    ∑ i ∈ rv.index,
        IsLinearRack.braidingInv R C invAct (rv.left i ⊗ₜ[R] act (u ⊗ₜ[R] rv.right i))
      = ∑ i ∈ rv.index, ∑ j ∈ (rl i).index,
          invAct (act (u ⊗ₜ[R] rv.right i) ⊗ₜ[R] (rl i).right j) ⊗ₜ[R] (rl i).left j :=
          Finset.sum_congr rfl fun i _ ↦ braidingInv_repr R C invAct (rl i) _
    _ = ∑ i ∈ rv.index, ∑ j ∈ (rr i).index,
          invAct (act (u ⊗ₜ[R] (rr i).right j) ⊗ₜ[R] (rr i).left j) ⊗ₜ[R] rv.left i := hcoassoc
    _ = ∑ i ∈ rv.index, (counit (R := R) (rv.right i) • u) ⊗ₜ[R] rv.left i :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [← _root_.TensorProduct.sum_tmul, h.invAct_act_repr u (rr i)]
    _ = u ⊗ₜ[R] ∑ i ∈ rv.index, counit (R := R) (rv.right i) • rv.left i := by
          rw [_root_.TensorProduct.tmul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ _root_.TensorProduct.smul_tmul ..
    _ = u ⊗ₜ[R] v := by rw [Coalgebra.sum_smul_counit rv]

/-- Right inverse identity `braiding ∘ braidingInv = id` for any linear rack `(C, act, invAct)`. -/
theorem IsLinearRack.braiding_comp_braidingInv {act invAct : (C ⊗[R] C) →ₗc[R] C}
    (h : IsLinearRack R C act invAct) :
    IsLinearShelf.braiding R C act ∘ₗ IsLinearRack.braidingInv R C invAct = LinearMap.id := by
  refine _root_.TensorProduct.ext' fun x y ↦ ?_
  let rx := Repr.arbitrary R x
  let rl := fun i ↦ Repr.arbitrary R (rx.left i)
  let rr := fun i ↦ Repr.arbitrary R (rx.right i)
  let Ψ : (C ⊗[R] (C ⊗[R] C)) →ₗ[R] (C ⊗[R] C) :=
    _root_.TensorProduct.map LinearMap.id
      (act.toLinearMap ∘ₗ (_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ
        _root_.TensorProduct.map LinearMap.id
          (invAct.toLinearMap ∘ₗ _root_.TensorProduct.mk R C C y))
  have hΨ (a b c : C) :
      Ψ (a ⊗ₜ[R] (b ⊗ₜ[R] c)) = a ⊗ₜ[R] act (invAct (y ⊗ₜ[R] c) ⊗ₜ[R] b) := rfl
  have hcoassoc := congrArg Ψ (Coalgebra.sum_tmul_tmul_eq rx rl rr)
  simp only [map_sum, hΨ] at hcoassoc
  simp only [LinearMap.comp_apply, LinearMap.id_apply, braidingInv_repr R C invAct rx y, map_sum]
  calc
    ∑ i ∈ rx.index,
        IsLinearShelf.braiding R C act (invAct (y ⊗ₜ[R] rx.right i) ⊗ₜ[R] rx.left i)
      = ∑ i ∈ rx.index, ∑ j ∈ (rl i).index,
          (rl i).left j ⊗ₜ[R] act (invAct (y ⊗ₜ[R] rx.right i) ⊗ₜ[R] (rl i).right j) :=
          Finset.sum_congr rfl fun i _ ↦ IsLinearShelf.braiding_repr R C act _ (rl i)
    _ = ∑ i ∈ rx.index, ∑ j ∈ (rr i).index,
          rx.left i ⊗ₜ[R] act (invAct (y ⊗ₜ[R] (rr i).right j) ⊗ₜ[R] (rr i).left j) := hcoassoc
    _ = ∑ i ∈ rx.index, rx.left i ⊗ₜ[R] (counit (R := R) (rx.right i) • y) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [← _root_.TensorProduct.tmul_sum, h.act_invAct_repr y (rr i)]
    _ = (∑ i ∈ rx.index, counit (R := R) (rx.right i) • rx.left i) ⊗ₜ[R] y := by
          rw [_root_.TensorProduct.sum_tmul]
          exact Finset.sum_congr rfl fun i _ ↦ (_root_.TensorProduct.smul_tmul ..).symm
    _ = x ⊗ₜ[R] y := by rw [Coalgebra.sum_smul_counit rx]

/-- Bundled linear equivalence `(C ⊗[R] C) ≃ₗ[R] (C ⊗[R] C)` of a linear rack `(C, act, invAct)`,
with forward map `u ⊗ₜ v ↦ v_{(1)} ⊗ₜ (u ◁ v_{(2)})` and inverse
`u ⊗ₜ v ↦ (v ◁⁻¹ u_{(2)}) ⊗ₜ u_{(1)}`. -/
def IsLinearRack.braidingEquiv {act invAct : (C ⊗[R] C) →ₗc[R] C}
    (h : IsLinearRack R C act invAct) : (C ⊗[R] C) ≃ₗ[R] (C ⊗[R] C) :=
  LinearEquiv.ofLinearMap (IsLinearShelf.braiding R C act) (IsLinearRack.braidingInv R C invAct)
    h.braiding_comp_braidingInv h.braidingInv_comp_braiding

/-- Underlying forward linear map of `Coalgebra.IsLinearRack.braidingEquiv`. -/
theorem IsLinearRack.braidingEquiv_toLinearMap {act invAct : (C ⊗[R] C) →ₗc[R] C}
    (h : IsLinearRack R C act invAct) :
    h.braidingEquiv.toLinearMap = IsLinearShelf.braiding R C act := (rfl)

@[simp, grind =] theorem IsLinearRack.braidingEquiv_apply {act invAct : (C ⊗[R] C) →ₗc[R] C}
    (h : IsLinearRack R C act invAct) (t : C ⊗[R] C) :
    h.braidingEquiv t = IsLinearShelf.braiding R C act t := (rfl)

/-- Underlying inverse linear map of `Coalgebra.IsLinearRack.braidingEquiv`. -/
theorem IsLinearRack.braidingEquiv_symm_toLinearMap {act invAct : (C ⊗[R] C) →ₗc[R] C}
    (h : IsLinearRack R C act invAct) :
    h.braidingEquiv.symm.toLinearMap = IsLinearRack.braidingInv R C invAct := (rfl)

@[simp, grind =] theorem IsLinearRack.braidingEquiv_symm_apply {act invAct : (C ⊗[R] C) →ₗc[R] C}
    (h : IsLinearRack R C act invAct) (t : C ⊗[R] C) :
    h.braidingEquiv.symm t = IsLinearRack.braidingInv R C invAct t := (rfl)

/-- **Lebed's theorem (linear rack Yang–Baxter operator)**: for any linear rack `(C, act, invAct)`
on a cocommutative `R`-coalgebra `C`, `h.braidingEquiv` is an invertible braided Yang–Baxter
operator on `C`. -/
theorem IsLinearRack.isBraidedYBEOperator [IsCocomm R C] {act invAct : (C ⊗[R] C) →ₗc[R] C}
    (h : IsLinearRack R C act invAct) : LinearEquiv.IsBraidedYBEOperator R C h.braidingEquiv :=
  (LinearEquiv.isBraidedYBEOperator_iff R C h.braidingEquiv).mpr
    (h.braidingEquiv_toLinearMap.symm ▸ h.isLinearShelf_left.isBraidedYBE)

/-- Functoriality of Lebed's braiding: every linear rack homomorphism `f : C →ₗc[R] C₂` induces a
braided Yang–Baxter homomorphism between `IsLinearShelf.braiding R C act₁` and
`IsLinearShelf.braiding R C₂ act₂`. -/
theorem IsLinearRackHom.isBraidedYBEHom {C₂ : Type*} [AddCommMonoid C₂] [Module R C₂]
    [Coalgebra R C₂] {act₁ : (C ⊗[R] C) →ₗc[R] C} {act₂ : (C₂ ⊗[R] C₂) →ₗc[R] C₂}
    {f : C →ₗc[R] C₂} (hf : IsLinearRackHom R C C₂ act₁ act₂ f) :
    LinearMap.IsBraidedYBEHom R C C₂
      (IsLinearShelf.braiding R C act₁) (IsLinearShelf.braiding R C₂ act₂) f.toLinearMap := by
  rw [LinearMap.isBraidedYBEHom_iff_tmul]
  intro u v
  let rv := Repr.arbitrary R v
  rw [IsLinearShelf.braiding_repr R C act₁ u rv]
  simp only [CoalgHom.toLinearMap_eq_ofClass, CoalgHom.coe_linearMapOfClass,
    IsLinearShelf.braiding_repr R C₂ act₂ (f u) (rv.induced f), map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [hf.map_tmul]

end LebedBraiding

section CanonicalModels

variable (R C : Type*) [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- The trivial linear rack coalgebra homomorphism `u ⊗ₜ v ↦ ε(v) • u` on any `R`-coalgebra `C`
(in particular on `R` itself). -/
noncomputable def trivialLinearRackAct : (C ⊗[R] C) →ₗc[R] C :=
  (Coalgebra.TensorProduct.rid R R C).toCoalgHom.comp
    (Coalgebra.TensorProduct.map (CoalgHom.id R C) (counitCoalgHom R C))

/-- Definitional unfolding of `Coalgebra.trivialLinearRackAct`. -/
theorem trivialLinearRackAct_def :
    trivialLinearRackAct R C =
      (Coalgebra.TensorProduct.rid R R C).toCoalgHom.comp
        (Coalgebra.TensorProduct.map (CoalgHom.id R C) (counitCoalgHom R C)) := (rfl)

@[simp, grind =] theorem trivialLinearRackAct_tmul (u v : C) :
    trivialLinearRackAct R C (u ⊗ₜ[R] v) = counit (R := R) v • u := (rfl)

private lemma sum_counit_mul_counit {v : C} {ι : Type*} (rv : Repr R v ι) :
    ∑ i ∈ rv.index, counit (R := R) (rv.left i) * counit (R := R) (rv.right i) =
      counit (R := R) v := by
  calc
    ∑ i ∈ rv.index, counit (R := R) (rv.left i) * counit (R := R) (rv.right i)
      = counit (R := R) (∑ i ∈ rv.index, counit (R := R) (rv.left i) • rv.right i) := by
          rw [map_sum]; simp [smul_eq_mul]
    _ = counit (R := R) v := by rw [Coalgebra.sum_counit_smul rv]

/-- `trivialLinearRackAct R C` is a linear shelf on every `R`-coalgebra `C`. -/
@[simp] theorem isLinearShelf_trivial : IsLinearShelf R C (trivialLinearRackAct R C) := by
  rw [isLinearShelf_iff_tmul]
  intro u v w
  let rw := Repr.arbitrary R w
  rw [← rw.eq, _root_.TensorProduct.tmul_sum, map_sum, map_sum, map_sum]
  simp only [_root_.TensorProduct.tensorTensorTensorComm_tmul, _root_.TensorProduct.map_tmul,
    CoalgHom.toLinearMap_eq_ofClass, CoalgHom.coe_linearMapOfClass, trivialLinearRackAct_tmul,
    map_smul, smul_eq_mul]
  symm
  calc
    ∑ i ∈ rw.index, (counit (R := R) (rw.right i) * counit (R := R) v) •
        (counit (R := R) (rw.left i) • u)
      = ∑ i ∈ rw.index,
          (counit (R := R) (rw.left i) * counit (R := R) (rw.right i)) •
            (counit (R := R) v • u) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, smul_smul]; ring_nf
    _ = (∑ i ∈ rw.index, counit (R := R) (rw.left i) * counit (R := R) (rw.right i)) •
          (counit (R := R) v • u) := (Finset.sum_smul ..).symm
    _ = counit (R := R) w • (counit (R := R) v • u) := by rw [sum_counit_mul_counit R C rw]

/-- `trivialLinearRackAct R C` is a self-inverse linear rack on every `R`-coalgebra `C` (and in
particular on the cocommutative base coalgebra `R`). -/
@[simp] theorem isLinearRack_trivial :
    IsLinearRack R C (trivialLinearRackAct R C) (trivialLinearRackAct R C) := by
  rw [isLinearRack_iff_tmul]
  refine ⟨isLinearShelf_trivial R C, isLinearShelf_trivial R C, ?_, ?_⟩ <;>
  · intro u v
    let rv := Repr.arbitrary R v
    rw [← rv.eq, map_sum, _root_.TensorProduct.tmul_sum, map_sum, map_sum, map_sum]
    simp only [_root_.TensorProduct.comm_tmul, _root_.TensorProduct.assoc_symm_tmul,
      _root_.TensorProduct.map_tmul, LinearMap.id_apply, CoalgHom.toLinearMap_eq_ofClass,
      CoalgHom.coe_linearMapOfClass, trivialLinearRackAct_tmul, smul_smul]
    rw [← Finset.sum_smul, sum_counit_mul_counit R C rv]

/-- Lebed's braiding of `trivialLinearRackAct R C` is the canonical tensor flip
`TensorProduct.comm R C C`. -/
@[simp] theorem braiding_trivialLinearRackAct :
    IsLinearShelf.braiding R C (trivialLinearRackAct R C) =
      (_root_.TensorProduct.comm R C C).toLinearMap := by
  refine _root_.TensorProduct.ext' fun u v ↦ ?_
  let rv := Repr.arbitrary R v
  rw [IsLinearShelf.braiding_repr R C _ u rv]
  simp only [trivialLinearRackAct_tmul, LinearEquiv.coe_toLinearMap,
    _root_.TensorProduct.comm_tmul]
  calc
    ∑ i ∈ rv.index, rv.left i ⊗ₜ[R] (counit (R := R) (rv.right i) • u)
      = (∑ i ∈ rv.index, counit (R := R) (rv.right i) • rv.left i) ⊗ₜ[R] u := by
          rw [_root_.TensorProduct.sum_tmul]
          exact Finset.sum_congr rfl fun i _ ↦ (_root_.TensorProduct.smul_tmul ..).symm
    _ = v ⊗ₜ[R] u := by rw [Coalgebra.sum_smul_counit rv]

/-- The right-projection coalgebra homomorphism `u ⊗ₜ v ↦ ε(u) • v` on any `R`-coalgebra `C`,
which forms a linear shelf whose braiding is not invertible on nontrivial coalgebras of rank `≥ 2`.
-/
noncomputable def rightProjLinearShelfAct : (C ⊗[R] C) →ₗc[R] C :=
  (Coalgebra.TensorProduct.lid R C).toCoalgHom.comp
    (Coalgebra.TensorProduct.map (counitCoalgHom R C) (CoalgHom.id R C))

/-- Definitional unfolding of `Coalgebra.rightProjLinearShelfAct`. -/
theorem rightProjLinearShelfAct_def :
    rightProjLinearShelfAct R C =
      (Coalgebra.TensorProduct.lid R C).toCoalgHom.comp
        (Coalgebra.TensorProduct.map (counitCoalgHom R C) (CoalgHom.id R C)) := (rfl)

@[simp, grind =] theorem rightProjLinearShelfAct_tmul (u v : C) :
    rightProjLinearShelfAct R C (u ⊗ₜ[R] v) = counit (R := R) u • v := (rfl)

/-- `rightProjLinearShelfAct R C` is a linear shelf on every `R`-coalgebra `C`. -/
@[simp] theorem isLinearShelf_rightProjLinearShelfAct :
    IsLinearShelf R C (rightProjLinearShelfAct R C) := by
  rw [isLinearShelf_iff_tmul]
  intro u v w
  let rw := Repr.arbitrary R w
  rw [← rw.eq, _root_.TensorProduct.tmul_sum, map_sum, map_sum, map_sum]
  simp only [_root_.TensorProduct.tensorTensorTensorComm_tmul, _root_.TensorProduct.map_tmul,
    CoalgHom.toLinearMap_eq_ofClass, CoalgHom.coe_linearMapOfClass, rightProjLinearShelfAct_tmul,
    map_smul, smul_eq_mul, smul_smul]
  symm
  calc
    ∑ i ∈ rw.index,
        (counit (R := R) u * counit (R := R) (rw.left i) * counit (R := R) v) • rw.right i
      = (counit (R := R) u * counit (R := R) v) •
          ∑ i ∈ rw.index, counit (R := R) (rw.left i) • rw.right i := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]; ring_nf
    _ = (counit (R := R) u * counit (R := R) v) • w := by rw [Coalgebra.sum_counit_smul rw]

end CanonicalModels

end Coalgebra

namespace Finsupp

section SetLikeLinearRacks

variable (R : Type*) [CommSemiring R]

/-- Any permutation `σ : X ≃ X` induces a linear rack coalgebra homomorphism
`permLinearRackAct R σ : ((X →₀ R) ⊗[R] (X →₀ R)) →ₗc[R] (X →₀ R)` on the set-like coalgebra
`X →₀ R`, sending `u ⊗ₜ v` to `ε(v) • mapDomain σ u`. -/
noncomputable def permLinearRackAct {X : Type*} (σ : X ≃ X) :
    ((X →₀ R) ⊗[R] (X →₀ R)) →ₗc[R] (X →₀ R) :=
  (Finsupp.mapDomainCoalgHom R σ).comp (Coalgebra.trivialLinearRackAct R (X →₀ R))

/-- Definitional unfolding of `Finsupp.permLinearRackAct`. -/
theorem permLinearRackAct_def {X : Type*} (σ : X ≃ X) :
    permLinearRackAct R σ =
      (Finsupp.mapDomainCoalgHom R σ).comp (Coalgebra.trivialLinearRackAct R (X →₀ R)) := (rfl)

@[simp, grind =] theorem permLinearRackAct_tmul {X : Type*} (σ : X ≃ X) (u v : X →₀ R) :
    permLinearRackAct R σ (u ⊗ₜ[R] v) =
      Coalgebra.counit (R := R) v • Finsupp.mapDomain σ u := by
  simp [permLinearRackAct_def]

/-- For every permutation `σ : X ≃ X`, `permLinearRackAct R σ` is a linear shelf on `X →₀ R`. -/
theorem isLinearShelf_permLinearRackAct {X : Type*} (σ : X ≃ X) :
    Coalgebra.IsLinearShelf R (X →₀ R) (permLinearRackAct R σ) := by
  rw [Coalgebra.isLinearShelf_iff_tmul]
  intro u v w
  let rw := Coalgebra.Repr.arbitrary R w
  rw [← rw.eq, _root_.TensorProduct.tmul_sum, map_sum, map_sum, map_sum]
  simp only [_root_.TensorProduct.tensorTensorTensorComm_tmul, _root_.TensorProduct.map_tmul,
    CoalgHom.toLinearMap_eq_ofClass, CoalgHom.coe_linearMapOfClass, permLinearRackAct_tmul,
    map_smul, smul_eq_mul]
  have hcounit_map (f : X →₀ R) :
      Coalgebra.counit (R := R) (Finsupp.mapDomain σ f) = Coalgebra.counit (R := R) f := by
    simpa using CoalgHomClass.counit_comp_apply (Finsupp.mapDomainCoalgHom R σ) f
  simp only [hcounit_map]
  symm
  calc
    ∑ i ∈ rw.index, (Coalgebra.counit (R := R) (rw.right i) *
          Coalgebra.counit (R := R) v) •
        Finsupp.mapDomain σ (Coalgebra.counit (R := R) (rw.left i) • Finsupp.mapDomain σ u)
      = ∑ i ∈ rw.index,
          (Coalgebra.counit (R := R) (rw.left i) * Coalgebra.counit (R := R) (rw.right i)) •
            Finsupp.mapDomain σ (Coalgebra.counit (R := R) v • Finsupp.mapDomain σ u) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, smul_smul, smul_smul]
            ring_nf
    _ = (∑ i ∈ rw.index,
          Coalgebra.counit (R := R) (rw.left i) * Coalgebra.counit (R := R) (rw.right i)) •
          Finsupp.mapDomain σ (Coalgebra.counit (R := R) v • Finsupp.mapDomain σ u) :=
          (Finset.sum_smul ..).symm
    _ = Coalgebra.counit (R := R)
          (∑ i ∈ rw.index, Coalgebra.counit (R := R) (rw.left i) • rw.right i) •
          Finsupp.mapDomain σ (Coalgebra.counit (R := R) v • Finsupp.mapDomain σ u) := by
          rw [map_sum]; simp [smul_eq_mul]
    _ = Coalgebra.counit (R := R) w •
          Finsupp.mapDomain σ (Coalgebra.counit (R := R) v • Finsupp.mapDomain σ u) := by
          rw [Coalgebra.sum_counit_smul rw]

/-- For every permutation `σ : X ≃ X`, `(permLinearRackAct R σ, permLinearRackAct R σ.symm)` is a
linear rack on the cocommutative set-like coalgebra `X →₀ R`. -/
theorem isLinearRack_permLinearRackAct {X : Type*} (σ : X ≃ X) :
    Coalgebra.IsLinearRack R (X →₀ R) (permLinearRackAct R σ) (permLinearRackAct R σ.symm) := by
  have haux {τ₁ τ₂ : X ≃ X} (hτ : ∀ f : X →₀ R, Finsupp.mapDomain τ₂ (Finsupp.mapDomain τ₁ f) = f)
      (u v : X →₀ R) :
      permLinearRackAct R τ₂
          (_root_.TensorProduct.map (permLinearRackAct R τ₁).toLinearMap LinearMap.id
            ((_root_.TensorProduct.assoc R (X →₀ R) (X →₀ R) (X →₀ R)).symm
              (u ⊗ₜ[R] _root_.TensorProduct.comm R (X →₀ R) (X →₀ R)
                (Coalgebra.comul (R := R) v)))) =
        Coalgebra.counit (R := R) v • u := by
    let rv := Coalgebra.Repr.arbitrary R v
    rw [← rv.eq, map_sum, _root_.TensorProduct.tmul_sum, map_sum, map_sum, map_sum]
    simp only [_root_.TensorProduct.comm_tmul, _root_.TensorProduct.assoc_symm_tmul,
      _root_.TensorProduct.map_tmul, LinearMap.id_apply, CoalgHom.toLinearMap_eq_ofClass,
      CoalgHom.coe_linearMapOfClass, permLinearRackAct_tmul, Finsupp.mapDomain_smul, hτ,
      smul_smul]
    rw [← Finset.sum_smul]
    congr 1
    calc
      ∑ i ∈ rv.index,
          Coalgebra.counit (R := R) (rv.left i) * Coalgebra.counit (R := R) (rv.right i)
        = Coalgebra.counit (R := R)
            (∑ i ∈ rv.index, Coalgebra.counit (R := R) (rv.left i) • rv.right i) := by
            rw [map_sum]; simp [smul_eq_mul]
      _ = Coalgebra.counit (R := R) v := by rw [Coalgebra.sum_counit_smul rv]
  rw [Coalgebra.isLinearRack_iff_tmul]
  refine ⟨isLinearShelf_permLinearRackAct R σ, isLinearShelf_permLinearRackAct R σ.symm,
    haux fun f ↦ ?_, haux fun f ↦ ?_⟩
  · rw [← Finsupp.mapDomain_comp, σ.symm_comp_self, Finsupp.mapDomain_id]
  · rw [← Finsupp.mapDomain_comp, σ.self_comp_symm, Finsupp.mapDomain_id]

/-- Over any nontrivial commutative semiring `R`, the transposition `Equiv.swap 0 1` on `Fin 2 →₀ R`
yields a genuine non-trivial linear rack distinct from `Coalgebra.trivialLinearRackAct`. -/
theorem permLinearRackAct_swap_fin_two_ne_trivial [Nontrivial R] :
    permLinearRackAct R (Equiv.swap (0 : Fin 2) 1) ≠
      Coalgebra.trivialLinearRackAct R (Fin 2 →₀ R) := by
  intro h
  have happ :=
    CoalgHom.congr_fun h (Finsupp.single (0 : Fin 2) 1 ⊗ₜ[R] Finsupp.single (0 : Fin 2) 1)
  simp only [permLinearRackAct_tmul, Coalgebra.trivialLinearRackAct_tmul, Finsupp.counit_single,
    CommSemiring.counit_apply, one_smul, Finsupp.mapDomain_single, Equiv.swap_apply_left] at happ
  have hval := congrArg (fun f : Fin 2 →₀ R ↦ f 0) happ
  simp at hval

/-- Sharpness witness on the rank-`2` cocommutative coalgebra `Fin 2 →₀ R` over any nontrivial
commutative semiring `R`: `Coalgebra.rightProjLinearShelfAct R (Fin 2 →₀ R)` is a linear shelf
(hence induces a braided Yang–Baxter map by Lebed's theorem), yet admits no linear rack inverse
`invAct`. -/
theorem not_exists_isLinearRack_rightProjLinearShelfAct_fin_two [Nontrivial R] :
    ¬ ∃ invAct : ((Fin 2 →₀ R) ⊗[R] (Fin 2 →₀ R)) →ₗc[R] (Fin 2 →₀ R),
      Coalgebra.IsLinearRack R (Fin 2 →₀ R)
        (Coalgebra.rightProjLinearShelfAct R (Fin 2 →₀ R)) invAct := by
  rintro ⟨invAct, hrack⟩
  let e₀ : Fin 2 →₀ R := Finsupp.single 0 1
  let e₁ : Fin 2 →₀ R := Finsupp.single 1 1
  have hb₀ : hrack.braidingEquiv (e₀ ⊗ₜ[R] e₀) = e₀ ⊗ₜ[R] e₀ := by
    rw [Coalgebra.IsLinearRack.braidingEquiv_apply,
      Coalgebra.IsLinearShelf.braiding_tmul_of_isGroupLikeElem _ e₀
        (Finsupp.isGroupLikeElem_single_one R 0)]
    simp [e₀]
  have hb₁ : hrack.braidingEquiv (e₁ ⊗ₜ[R] e₀) = e₀ ⊗ₜ[R] e₀ := by
    rw [Coalgebra.IsLinearRack.braidingEquiv_apply,
      Coalgebra.IsLinearShelf.braiding_tmul_of_isGroupLikeElem _ e₁
        (Finsupp.isGroupLikeElem_single_one R 0)]
    simp [e₀, e₁]
  have heq : e₀ ⊗ₜ[R] e₀ = e₁ ⊗ₜ[R] e₀ := hrack.braidingEquiv.injective (hb₀.trans hb₁.symm)
  let proj₀₀ : ((Fin 2 →₀ R) ⊗[R] (Fin 2 →₀ R)) →ₗ[R] R :=
    (_root_.TensorProduct.lid R R).toLinearMap ∘ₗ
      _root_.TensorProduct.map (Finsupp.lapply (0 : Fin 2)) (Finsupp.lapply (0 : Fin 2))
  have h10 : proj₀₀ (e₀ ⊗ₜ[R] e₀) = proj₀₀ (e₁ ⊗ₜ[R] e₀) := congrArg proj₀₀ heq
  have h1 : proj₀₀ (e₀ ⊗ₜ[R] e₀) = 1 := by simp [proj₀₀, e₀]
  have h0 : proj₀₀ (e₁ ⊗ₜ[R] e₀) = 0 := by simp [proj₀₀, e₀, e₁]
  exact one_ne_zero (h1.symm.trans (h10.trans h0))

/-- Concrete zero-parameter sharpness witness over `ℚ`: `Coalgebra.rightProjLinearShelfAct ℚ
(Fin 2 →₀ ℚ)` is a linear shelf that admits no linear rack inverse `invAct`. -/
theorem not_exists_isLinearRack_rightProjLinearShelfAct_fin_two_rat :
    ¬ ∃ invAct : ((Fin 2 →₀ ℚ) ⊗[ℚ] (Fin 2 →₀ ℚ)) →ₗc[ℚ] (Fin 2 →₀ ℚ),
      Coalgebra.IsLinearRack ℚ (Fin 2 →₀ ℚ)
        (Coalgebra.rightProjLinearShelfAct ℚ (Fin 2 →₀ ℚ)) invAct :=
  not_exists_isLinearRack_rightProjLinearShelfAct_fin_two ℚ

end SetLikeLinearRacks

end Finsupp

end
