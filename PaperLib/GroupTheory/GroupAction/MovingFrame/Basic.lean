module

public import PaperLib.Geometry.Lie.MovingFrame.Basic
public import Mathlib.Algebra.Algebra.Pi

import Mathlib.GroupTheory.Perm.Fin

/-!
# Left Moving Frames, Cross-Sections, Algebraic Invariantization, and Cocycles

This module extends the canonical right moving frames, orbit normalization, and invariantization
from `PaperLib.Geometry.Lie.MovingFrame.Basic` (`MovingFrame.IsRightMovingFrame`,
`MovingFrame.orbitNormalize`, `MovingFrame.invariantization`) with pure group-action algebraic
constructions:

1. **Left moving frames and inversion duality (`PaperLib.MulAction.IsLeftMovingFrame`)**: the left
   equivariance predicate `L (g • x) = g * L x` together with pointwise inversion duality with
   `MovingFrame.IsRightMovingFrame` (`PaperLib.MulAction.isLeftMovingFrame_inv_iff`,
   `PaperLib.MulAction.isRightMovingFrame_inv_iff`).
2. **Global cross-section reconstruction
   (`PaperLib.MulAction.isRightMovingFrame_of_crossSection`)**:
   reconstruction of `MovingFrame.IsRightMovingFrame` from a cross-section `K : Set X` meeting
   every orbit freely, together with `PaperLib.MulAction.eq_one_of_mem_crossSection`,
   `PaperLib.MulAction.orbitNormalize_eq_self_of_mem`, and
   `PaperLib.MulAction.eq_one_iff_mem_range_orbitNormalize`.
3. **Algebraic invariantization (`PaperLib.MulAction.invariantizeRingHom`,
   `PaperLib.MulAction.invariantizeAlgHom`,
   `PaperLib.MulAction.invariant_iff_eq_invariantization`)**: ring and `K`-algebra endomorphism
   structures on `MovingFrame.invariantization ρ` and the `↔` Replacement Theorem.
4. **Multiplicative 1-cocycles and invariantized multipliers
   (`PaperLib.MulAction.IsMulActionCocycle₁`, `PaperLib.MulAction.invariantizeParam`)**:
   invariantizing a multiplicative action 1-cocycle `μ : G → X → M` along a right moving frame
   produces a weight-`(-1)` relative invariant (`PaperLib.MulAction.invariantizeParam_cocycle`),
   whose inverse has weight `+1` (`PaperLib.MulAction.invariantizeParam_inv_cocycle`).
5. **Nontrivial witnesses**: regular-translation moving frames on `Equiv.Perm (Fin 3) × ℤ` and
   separation from non-equivariant maps
   (`PaperLib.MulAction.exists_nontrivial_rightMovingFrame_and_not_rightMovingFrame`).

## Main definitions

- `PaperLib.MulAction.IsLeftMovingFrame`: left equivariance predicate for a moving frame.
- `PaperLib.MulAction.invariantizeRingHom`, `PaperLib.MulAction.invariantizeAlgHom`: ring and
  `K`-algebra endomorphisms induced by invariantization.
- `PaperLib.MulAction.IsMulActionCocycle₁`, `PaperLib.MulAction.invariantizeParam`: multiplicative
  `1`-cocycles for a group action and parameter invariantization along a moving frame.
- `PaperLib.MulAction.regularProdMulAction`, `PaperLib.MulAction.regularProdRightFrame`: left
  translation action and canonical right moving frame on `G × α`.

## Main results

- `PaperLib.MulAction.isLeftMovingFrame_iff`, `PaperLib.MulAction.isLeftMovingFrame_inv_iff`,
  `PaperLib.MulAction.isRightMovingFrame_inv_iff`.
- `PaperLib.MulAction.eq_one_iff_mem_range_orbitNormalize`,
  `PaperLib.MulAction.isRightMovingFrame_of_crossSection`,
  `PaperLib.MulAction.eq_one_of_mem_crossSection`,
  `PaperLib.MulAction.orbitNormalize_eq_self_of_mem`.
- `PaperLib.MulAction.invariant_iff_eq_invariantization`,
  `PaperLib.MulAction.invariantizeRingHom_apply`, `PaperLib.MulAction.invariantizeAlgHom_apply`.
- `PaperLib.MulAction.isMulActionCocycle₁_def`,
  `PaperLib.MulAction.isMulActionCocycle₁_one_apply`,
  `PaperLib.MulAction.isMulActionCocycle₁_inv_apply`,
  `PaperLib.MulAction.invariantizeParam_def`, `PaperLib.MulAction.invariantizeParam_apply`,
  `PaperLib.MulAction.invariantizeParam_cocycle`,
  `PaperLib.MulAction.invariantizeParam_inv_cocycle`.
- `PaperLib.MulAction.regularProdMulAction_smul`, `PaperLib.MulAction.regularProdRightFrame_apply`,
  `PaperLib.MulAction.isRightMovingFrame_regularProdRightFrame`,
  `PaperLib.MulAction.exists_nontrivial_rightMovingFrame_and_not_rightMovingFrame`.

## References

- P. J. Olver, *Equivalence, Invariants and Symmetry*, Cambridge University Press, 1995.
  DOI: `10.1017/cbo9780511609565`.
- P. J. Olver, *Classical Invariant Theory*, Cambridge University Press, 1999.
  DOI: `10.1017/cbo9780511623660`.
- M. Fels and P. J. Olver, *Moving Coframes: I. A Practical Algorithm*, Acta Appl. Math. 51 (1998),
  161–213. DOI: `10.1023/a:1005878210297`.
- M. Fels and P. J. Olver, *Moving Coframes: II. Regularization and Theoretical Foundations*,
  Acta Appl. Math. 55 (1999), 127–208. DOI: `10.1023/a:1006195823000`.
- M. L. Green, *The moving frame, differential invariants and rigidity theorems for curves in
  homogeneous spaces*, Duke Math. J. 45 (1978), 735–779. DOI: `10.1215/s0012-7094-78-04535-0`.
-/

public section

namespace PaperLib.MulAction

section MovingFrameDefs

/-- A map `L : X → G` is a left moving frame for a left `G`-action on `X` if it satisfies the
left equivariance law `L (g • x) = g * L x` for all `g : G` and `x : X`. -/
@[expose] def IsLeftMovingFrame (G : Type*) {X : Type*} [Group G] [MulAction G X] (L : X → G) :
    Prop :=
  ∀ g : G, ∀ x : X, L (g • x) = g * L x

/-- Definitional characterization of `PaperLib.MulAction.IsLeftMovingFrame`. -/
theorem isLeftMovingFrame_iff {G X : Type*} [Group G] [MulAction G X] (L : X → G) :
    IsLeftMovingFrame G L ↔ ∀ (g : G) (x : X), L (g • x) = g * L x :=
  Iff.rfl

/-- Pointwise inversion turns a map `ρ : X → G` into a left moving frame if and only if `ρ` is a
right moving frame (`MovingFrame.IsRightMovingFrame G ρ`). -/
theorem isLeftMovingFrame_inv_iff {G X : Type*} [Group G] [MulAction G X] (ρ : X → G) :
    IsLeftMovingFrame G (fun x ↦ (ρ x)⁻¹) ↔ MovingFrame.IsRightMovingFrame G ρ := by
  simp only [isLeftMovingFrame_iff, MovingFrame.isRightMovingFrame_iff]
  constructor
  · intro h g x
    have hg := congrArg Inv.inv (h g x)
    simpa [mul_inv_rev] using hg
  · intro h g x
    rw [h g x, mul_inv_rev, inv_inv]

/-- Pointwise inversion turns a map `L : X → G` into a right moving frame if and only if `L` is a
left moving frame. -/
theorem isRightMovingFrame_inv_iff {G X : Type*} [Group G] [MulAction G X] (L : X → G) :
    MovingFrame.IsRightMovingFrame G (fun x ↦ (L x)⁻¹) ↔ IsLeftMovingFrame G L := by
  rw [← isLeftMovingFrame_inv_iff]
  simp only [inv_inv]

end MovingFrameDefs

section CrossSection

variable {G X : Type*} [Group G] [MulAction G X]

/-- The image of `MovingFrame.orbitNormalize ρ` for a right moving frame `ρ` is precisely the
locus `{x | ρ x = 1}`. -/
theorem eq_one_iff_mem_range_orbitNormalize {ρ : X → G}
    (hρ : MovingFrame.IsRightMovingFrame G ρ) (x : X) :
    ρ x = 1 ↔ x ∈ Set.range (MovingFrame.orbitNormalize ρ) := by
  refine ⟨fun hx ↦ ⟨x, ?_⟩, ?_⟩
  · rw [MovingFrame.orbitNormalize_def, hx, one_smul]
  · rintro ⟨y, rfl⟩
    exact (hρ.isRightMovingFrameOn Set.univ).orbitNormalize_eq_one
      (Set.mem_univ _) (Set.mem_univ _)

/-- **Cross-section reconstruction of a right moving frame.** If `ρ x • x ∈ K` for all `x : X`
and `K : Set X` meets every `G`-orbit freely (`y ∈ K → g • y ∈ K → g = 1`), then `ρ` is a right
moving frame. -/
theorem isRightMovingFrame_of_crossSection (K : Set X) (ρ : X → G)
    (hmem : ∀ x : X, ρ x • x ∈ K)
    (huniq : ∀ ⦃g : G⦄ ⦃y : X⦄, y ∈ K → g • y ∈ K → g = 1) :
    MovingFrame.IsRightMovingFrame G ρ := by
  rw [MovingFrame.isRightMovingFrame_iff]
  intro g x
  have h1 : (ρ (g • x) * g * (ρ x)⁻¹) • (ρ x • x) = ρ (g • x) • (g • x) := by
    rw [mul_assoc, mul_smul, mul_smul, inv_smul_smul]
  have heq : ρ (g • x) * g * (ρ x)⁻¹ = 1 :=
    huniq (hmem x) (h1 ▸ hmem (g • x))
  calc
    ρ (g • x) = (ρ (g • x) * g * (ρ x)⁻¹) * (ρ x * g⁻¹) := by group
    _ = 1 * (ρ x * g⁻¹) := by rw [heq]
    _ = ρ x * g⁻¹ := one_mul _

/-- On a cross-section `K` meeting every `G`-orbit freely, every normalizer `ρ` sending `X` into
`K` takes value `1`. -/
theorem eq_one_of_mem_crossSection (K : Set X) (ρ : X → G)
    (hmem : ∀ x : X, ρ x • x ∈ K)
    (huniq : ∀ ⦃g : G⦄ ⦃y : X⦄, y ∈ K → g • y ∈ K → g = 1)
    {x : X} (hx : x ∈ K) :
    ρ x = 1 :=
  huniq hx (hmem x)

/-- On a cross-section `K` meeting every `G`-orbit freely, `MovingFrame.orbitNormalize ρ` fixes
every point of `K`. -/
theorem orbitNormalize_eq_self_of_mem (K : Set X) (ρ : X → G)
    (hmem : ∀ x : X, ρ x • x ∈ K)
    (huniq : ∀ ⦃g : G⦄ ⦃y : X⦄, y ∈ K → g • y ∈ K → g = 1)
    {x : X} (hx : x ∈ K) :
    MovingFrame.orbitNormalize ρ x = x := by
  rw [MovingFrame.orbitNormalize_def, eq_one_of_mem_crossSection K ρ hmem huniq hx, one_smul]

end CrossSection

section Invariantization

variable {G X α : Type*} [Group G] [MulAction G X]

/-- **Replacement equivalence:** a function `f : X → α` is `G`-invariant if and only if it equals
`MovingFrame.invariantization ρ f`. -/
theorem invariant_iff_eq_invariantization {ρ : X → G}
    (hρ : MovingFrame.IsRightMovingFrame G ρ) (f : X → α) :
    (∀ (g : G) (x : X), f (g • x) = f x) ↔ MovingFrame.invariantization ρ f = f := by
  refine ⟨fun hf ↦ funext fun x ↦ MovingFrame.invariantization_eq_self_of_invariant ρ hf x,
    fun h g x ↦ ?_⟩
  rw [← h]
  exact hρ.invariantization_smul f g x

/-- Invariantization as a ring endomorphism of `X → α` for any semiring `α`. -/
def invariantizeRingHom (ρ : X → G) (α : Type*) [Semiring α] : (X → α) →+* (X → α) where
  toFun := MovingFrame.invariantization ρ
  map_one' := by ext x; simp [MovingFrame.invariantization_apply]
  map_mul' _ _ := by ext x; simp [MovingFrame.invariantization_apply]
  map_zero' := by ext x; simp [MovingFrame.invariantization_apply]
  map_add' _ _ := by ext x; simp [MovingFrame.invariantization_apply]

/-- Evaluation of `PaperLib.MulAction.invariantizeRingHom`. -/
@[simp]
theorem invariantizeRingHom_apply (ρ : X → G) {α : Type*} [Semiring α] (f : X → α) :
    invariantizeRingHom ρ α f = MovingFrame.invariantization ρ f := by
  rfl

/-- Invariantization as a `K`-algebra endomorphism of `X → α`. -/
def invariantizeAlgHom (K α : Type*) [CommSemiring K] [Semiring α] [Algebra K α]
    (ρ : X → G) : (X → α) →ₐ[K] (X → α) where
  toFun := MovingFrame.invariantization ρ
  map_one' := by ext x; simp [MovingFrame.invariantization_apply]
  map_mul' _ _ := by ext x; simp [MovingFrame.invariantization_apply]
  map_zero' := by ext x; simp [MovingFrame.invariantization_apply]
  map_add' _ _ := by ext x; simp [MovingFrame.invariantization_apply]
  commutes' _ := by ext x; simp [MovingFrame.invariantization_apply]

/-- Evaluation of `PaperLib.MulAction.invariantizeAlgHom`. -/
@[simp]
theorem invariantizeAlgHom_apply (K α : Type*) [CommSemiring K] [Semiring α] [Algebra K α]
    (ρ : X → G) (f : X → α) :
    invariantizeAlgHom K α ρ f = MovingFrame.invariantization ρ f := by
  rfl

end Invariantization

section CocycleMultipliers

variable {G X M α : Type*}

/-- A map `μ : G → X → M` is a multiplicative `1`-cocycle for the `G`-action on `X` if
`μ (g₁ * g₂) x = μ g₁ (g₂ • x) * μ g₂ x` for all `g₁, g₂ : G` and `x : X`. -/
@[expose] def IsMulActionCocycle₁ [Mul G] [SMul G X] [Mul M] (μ : G → X → M) : Prop :=
  ∀ (g₁ g₂ : G) (x : X), μ (g₁ * g₂) x = μ g₁ (g₂ • x) * μ g₂ x

/-- Definitional characterization of `PaperLib.MulAction.IsMulActionCocycle₁`. -/
theorem isMulActionCocycle₁_def [Mul G] [SMul G X] [Mul M] (μ : G → X → M) :
    IsMulActionCocycle₁ μ ↔ ∀ (g₁ g₂ : G) (x : X), μ (g₁ * g₂) x = μ g₁ (g₂ • x) * μ g₂ x :=
  Iff.rfl

/-- Any multiplicative `1`-cocycle `μ : G → X → M` with values in a cancellative monoid takes value
`1` at the group identity. -/
theorem isMulActionCocycle₁_one_apply [Monoid G] [MulAction G X] [Monoid M] [IsRightCancelMul M]
    {μ : G → X → M} (hμ : IsMulActionCocycle₁ μ) (x : X) :
    μ 1 x = 1 := by
  have h := hμ 1 1 x
  rw [one_mul, one_smul] at h
  have h1 : 1 * μ 1 x = μ 1 x * μ 1 x := (one_mul _).trans h
  exact (mul_right_cancel h1).symm

/-- Inversion identity for a multiplicative `1`-cocycle `μ : G → X → M`:
`μ g⁻¹ (g • x) = (μ g x)⁻¹`. -/
theorem isMulActionCocycle₁_inv_apply [Group G] [MulAction G X] [Group M]
    {μ : G → X → M} (hμ : IsMulActionCocycle₁ μ) (g : G) (x : X) :
    μ g⁻¹ (g • x) = (μ g x)⁻¹ := by
  have h1 := isMulActionCocycle₁_one_apply hμ x
  have hcomp := hμ g⁻¹ g x
  rw [inv_mul_cancel, h1] at hcomp
  exact eq_inv_of_mul_eq_one_left hcomp.symm

/-- Parameter invariantization of a group-and-point function `F : G → X → α` along a moving
frame `ρ : X → G`, defined by `x ↦ F (ρ x) x`. -/
def invariantizeParam (ρ : X → G) (F : G → X → α) (x : X) : α :=
  F (ρ x) x

/-- Definitional equality for `PaperLib.MulAction.invariantizeParam`. -/
theorem invariantizeParam_def (ρ : X → G) :
    invariantizeParam (α := α) ρ = fun F x ↦ F (ρ x) x := by
  rfl

/-- Evaluation formula for `PaperLib.MulAction.invariantizeParam`. -/
@[simp, grind =]
theorem invariantizeParam_apply (ρ : X → G) (F : G → X → α) (x : X) :
    invariantizeParam ρ F x = F (ρ x) x := by
  rfl

/-- **Invariantization of a multiplier.** If `ρ` is a right moving frame and `μ : G → X → M` is a
multiplicative `1`-cocycle valued in a commutative group `M`, then `C := invariantizeParam ρ μ`
is a relative invariant of weight `-1`: `C (g • x) = (μ g x)⁻¹ * C x`. -/
theorem invariantizeParam_cocycle [Group G] [MulAction G X] [CommGroup M]
    (ρ : X → G) (hρ : MovingFrame.IsRightMovingFrame G ρ) {μ : G → X → M}
    (hμ : IsMulActionCocycle₁ μ) (g : G) (x : X) :
    invariantizeParam ρ μ (g • x) = (μ g x)⁻¹ * invariantizeParam ρ μ x := by
  rw [invariantizeParam_apply, (MovingFrame.isRightMovingFrame_iff.mp hρ) g x,
    hμ (ρ x) g⁻¹ (g • x), inv_smul_smul, isMulActionCocycle₁_inv_apply hμ g x, mul_comm,
    invariantizeParam_apply]

/-- The reciprocal of the invariantized multiplier `C := invariantizeParam ρ μ` is a relative
invariant of weight `+1`: `(C (g • x))⁻¹ = μ g x * (C x)⁻¹`. -/
theorem invariantizeParam_inv_cocycle [Group G] [MulAction G X] [CommGroup M]
    (ρ : X → G) (hρ : MovingFrame.IsRightMovingFrame G ρ) {μ : G → X → M}
    (hμ : IsMulActionCocycle₁ μ) (g : G) (x : X) :
    (invariantizeParam ρ μ (g • x))⁻¹ = μ g x * (invariantizeParam ρ μ x)⁻¹ := by
  rw [invariantizeParam_cocycle ρ hρ hμ g x, mul_inv, inv_inv]

end CocycleMultipliers

section Witnesses

/-- Left translation action `g • (h, a) = (g * h, a)` of `G` on `G × α`. -/
@[expose, reducible]
def regularProdMulAction (G α : Type*) [Group G] : MulAction G (G × α) where
  smul g p := (g * p.1, p.2)
  one_smul p := Prod.ext (one_mul p.1) rfl
  mul_smul g h p := Prod.ext (mul_assoc g h p.1) rfl

/-- Evaluation formula for `PaperLib.MulAction.regularProdMulAction`. -/
@[simp]
theorem regularProdMulAction_smul {G α : Type*} [Group G] (g : G) (p : G × α) :
    let _ : MulAction G (G × α) := regularProdMulAction G α
    g • p = (g * p.1, p.2) :=
  rfl

/-- Canonical right moving frame `(h, a) ↦ h⁻¹` for the left translation action of any group `G`
on `G × α`. -/
def regularProdRightFrame (G α : Type*) [Group G] : G × α → G :=
  fun p ↦ p.1⁻¹

/-- Evaluation formula for `PaperLib.MulAction.regularProdRightFrame`. -/
@[simp]
theorem regularProdRightFrame_apply {G α : Type*} [Group G] (p : G × α) :
    regularProdRightFrame G α p = p.1⁻¹ := by
  rfl

/-- Left translation `g • (h, a) = (g * h, a)` on `G × α` admits `regularProdRightFrame G α` as a
right moving frame, with cross-section `{1} × α`. -/
theorem isRightMovingFrame_regularProdRightFrame (G α : Type*) [Group G] :
    let _ : MulAction G (G × α) := regularProdMulAction G α
    MovingFrame.IsRightMovingFrame G (regularProdRightFrame G α) :=
  let _ : MulAction G (G × α) := regularProdMulAction G α
  MovingFrame.isRightMovingFrame_iff.mpr fun g p ↦ mul_inv_rev g p.1

/-- Concrete nontrivial witness: under left translation of the symmetric group `Equiv.Perm (Fin 3)`
on `Equiv.Perm (Fin 3) × ℤ`, `regularProdRightFrame` is a genuine right moving frame whose
invariantization recovers the `ℤ`-coordinate, while the constant map fails right equivariance. -/
theorem exists_nontrivial_rightMovingFrame_and_not_rightMovingFrame :
    let G := Equiv.Perm (Fin 3)
    let X := G × ℤ
    let _ : MulAction G X := regularProdMulAction G ℤ
    ∃ ρ₁ ρ₂ : X → G,
      MovingFrame.IsRightMovingFrame G ρ₁ ∧
      MovingFrame.invariantization ρ₁ (fun p : X ↦ p.2) = (fun p : X ↦ p.2) ∧
      ¬ MovingFrame.IsRightMovingFrame G ρ₂ := by
  let G := Equiv.Perm (Fin 3)
  let X := G × ℤ
  let _ : MulAction G X := regularProdMulAction G ℤ
  refine ⟨regularProdRightFrame G ℤ, fun _ ↦ (1 : G),
    isRightMovingFrame_regularProdRightFrame G ℤ,
    funext fun p ↦ MovingFrame.invariantization_apply _ _ _, ?_⟩
  intro h
  have hsmul := (MovingFrame.isRightMovingFrame_iff.mp h)
    (Equiv.swap (0 : Fin 3) 1) ((1 : G), (0 : ℤ))
  have heval := congrArg (fun g : Equiv.Perm (Fin 3) ↦ g (0 : Fin 3)) hsmul
  exact absurd heval (by decide)

end Witnesses

end PaperLib.MulAction
