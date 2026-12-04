module

public import PaperLib.GroupTheory.GroupAction.BinaryAction.Basic
public import Mathlib.GroupTheory.Commutator.Basic

import TauCeti.GroupTheory.GroupAction.Effective

/-!
# Induced Binary Actions, Natural $G$-Squares, and Commutator Obstructions

This module develops the natural $G$-square construction for binary actions and the properties of
binary actions induced by classical left unary actions:

1. **Natural $G$-square**: for any `α : PaperLib.BinaryMulAction G X`, the left unary action
   `PaperLib.BinaryMulAction.naturalSquare α : MulAction G (X × X)` given by
   `PaperLib.BinaryMulAction.naturalSquareAct α g (x₁, x₂) := (x₁, α.act g x₁ x₂)`, joint
   continuity `PaperLib.BinaryMulAction.continuousSMul_naturalSquare` under `α.IsContinuous`,
   and the characterization of `α`-bi-invariance of `A` as `naturalSquare`-invariance of `A ×ˢ A`.
2. **Induced binary action**: for any left unary `MulAction G X`, the induced binary action
   `PaperLib.BinaryMulAction.induced G X : PaperLib.BinaryMulAction G X` given by
   `(induced G X).act g _ x₂ := g • x₂`, continuity from `ContinuousSMul G X`, equivalence of
   `induced`-bi-invariance with unary $G$-invariance, identification of `pointImage x x` and
   `orbit x` with `MulAction.orbit G x`, bi-invariance of `pointImage x x`, and stage-`1` finite
   generation of binary orbits.
3. **Commutator characterization and effective obstruction**: for a group `G` acting on `X`,
   distributivity of `PaperLib.BinaryMulAction.induced G X` holds if and only if
   `_root_.commutator G` lies in the kernel `(MulAction.toPermHom G X).ker`. Under
   `[FaithfulSMul G X]`, `PaperLib.BinaryMulAction.induced G X` is distributive if and only if
   `IsMulCommutative G`, yielding continuous, faithful, non-distributive actions whose single-step
   images are nevertheless bi-invariant, witnessed concretely by `Equiv.Perm (Fin 3)` acting on
   `Fin 3`.

## Main definitions

- `PaperLib.BinaryMulAction.naturalSquareAct`, `PaperLib.BinaryMulAction.naturalSquare`:
  the underlying map and left monoid action for the natural $G$-square on `X × X`.
- `PaperLib.BinaryMulAction.induced`: the binary monoid action induced by a left unary
  `MulAction G X`.

## Main results

- `PaperLib.BinaryMulAction.naturalSquareAct_def`,
  `PaperLib.BinaryMulAction.naturalSquareAct_apply`,
  `PaperLib.BinaryMulAction.naturalSquareAct_one`,
  `PaperLib.BinaryMulAction.naturalSquareAct_mul`, `PaperLib.BinaryMulAction.naturalSquare_smul`,
  `PaperLib.BinaryMulAction.continuousSMul_naturalSquare`,
  `PaperLib.BinaryMulAction.isBiInvariant_iff_naturalSquare_invariant`,
  `PaperLib.BinaryMulAction.isBiInvariant_iff_naturalSquare_mapsTo`: evaluation, continuity, and
  bi-invariance equivalence on `A ×ˢ A` for the natural $G$-square action.
- `PaperLib.BinaryMulAction.induced_act`, `PaperLib.BinaryMulAction.isContinuous_induced`,
  `PaperLib.BinaryMulAction.isBiInvariant_induced_iff`,
  `PaperLib.BinaryMulAction.pointImage_induced_eq_orbit`,
  `PaperLib.BinaryMulAction.isBiInvariant_pointImage_induced`,
  `PaperLib.BinaryMulAction.orbit_induced_eq`,
  `PaperLib.BinaryMulAction.isFinitelyGeneratedOrbit_induced`: continuity, bi-invariance, and
  coincidence of unary and binary orbits for induced binary actions.
- `PaperLib.BinaryMulAction.isDistributive_induced_iff_commutator_le_ker`,
  `PaperLib.BinaryMulAction.isDistributive_induced_iff_isMulCommutative`,
  `PaperLib.BinaryMulAction.isBiInvariant_pointImage_and_not_isDistributive_of_not_isMulCommutative`
  : commutator criterion for induced distributivity and abelian characterization for faithful
  actions.

## References

- H. Wielandt, *Finite Permutation Groups*, Academic Press, 1964.
- P. Dehornoy, *Braids and Self-Distributivity*, Progress in Mathematics 192, Birkhäuser, 2000,
  DOI `10.1007/978-3-0348-8442-6`.
- J. J. Rotman, *An Introduction to the Theory of Groups*, Graduate Texts in Mathematics,
  Springer, 1995, DOI `10.1007/978-1-4612-4176-8`.
- P. S. Gevorgyan, *On binary G-spaces*, Mathematical Notes 96 (2014), no. 3–4, 600–602,
  DOI `10.1134/s0001434614090351`.
- P. S. Gevorgyan, *Groups of binary operations and binary G-spaces*, Topology and its Applications
  201 (2016), 18–28, DOI `10.1016/j.topol.2015.12.024`.
-/

public section

namespace PaperLib

namespace BinaryMulAction

/-! ### Natural $G$-Square of a Binary Action -/

section NaturalSquare

variable {G X : Type*} [Monoid G]

/-- The underlying map of the natural $G$-square action associated to a binary action `α`:
`α.naturalSquareAct g (x₁, x₂) = (x₁, α.act g x₁ x₂)`. -/
@[expose]
def naturalSquareAct (α : BinaryMulAction G X) (g : G) (p : X × X) : X × X :=
  (p.1, α.act g p.1 p.2)

/-- Definitional unfolding of `α.naturalSquareAct g p`. -/
theorem naturalSquareAct_def (α : BinaryMulAction G X) (g : G) (p : X × X) :
    α.naturalSquareAct g p = (p.1, α.act g p.1 p.2) := rfl

/-- Evaluating `α.naturalSquareAct` on a pair `(x₁, x₂)`. -/
@[simp, grind =]
theorem naturalSquareAct_apply (α : BinaryMulAction G X) (g : G) (x₁ x₂ : X) :
    α.naturalSquareAct g (x₁, x₂) = (x₁, α.act g x₁ x₂) := rfl

/-- The monoid identity acts trivially under `α.naturalSquareAct`. -/
@[simp, grind =]
theorem naturalSquareAct_one (α : BinaryMulAction G X) (p : X × X) :
    α.naturalSquareAct 1 p = p :=
  Prod.ext rfl (α.one_act p.1 p.2)

/-- Multiplicativity of `α.naturalSquareAct` in the monoid coordinate. -/
theorem naturalSquareAct_mul (α : BinaryMulAction G X) (g h : G) (p : X × X) :
    α.naturalSquareAct (g * h) p = α.naturalSquareAct g (α.naturalSquareAct h p) :=
  Prod.ext rfl (α.mul_act g h p.1 p.2)

/-- The *natural $G$-square* left monoid action of `G` on `X × X` induced by a binary action
`α : BinaryMulAction G X`. -/
@[expose, instance_reducible]
def naturalSquare (α : BinaryMulAction G X) : MulAction G (X × X) where
  smul := α.naturalSquareAct
  one_smul := α.naturalSquareAct_one
  mul_smul := α.naturalSquareAct_mul

/-- Scalar multiplication under `α.naturalSquare` evaluates to `α.naturalSquareAct`. -/
@[simp, grind =_]
theorem naturalSquare_smul (α : BinaryMulAction G X) (g : G) (p : X × X) :
    @SMul.smul G (X × X) α.naturalSquare.toSMul g p = α.naturalSquareAct g p := rfl

/-- If `α` is a continuous binary action, then its natural $G$-square `α.naturalSquare` is
jointly continuous on `G × (X × X)`. -/
theorem continuousSMul_naturalSquare [TopologicalSpace G] [TopologicalSpace X]
    {α : BinaryMulAction G X} (hα : α.IsContinuous) :
    @ContinuousSMul G (X × X) α.naturalSquare.toSMul _ _ :=
  @ContinuousSMul.mk G (X × X) α.naturalSquare.toSMul _ _
    ((continuous_fst.comp continuous_snd).prodMk (isContinuous_iff.mp hα))

/-- A subset `A ⊆ X` is `α`-bi-invariant if and only if `A ×ˢ A` is invariant under
`α.naturalSquareAct`. -/
theorem isBiInvariant_iff_naturalSquare_invariant (α : BinaryMulAction G X) (A : Set X) :
    α.IsBiInvariant A ↔ ∀ g : G, ∀ p ∈ A ×ˢ A, α.naturalSquareAct g p ∈ A ×ˢ A := by
  rw [isBiInvariant_iff]
  exact ⟨fun h g p hp ↦ ⟨hp.1, h g p.1 hp.1 p.2 hp.2⟩,
    fun h g a₁ ha₁ a₂ ha₂ ↦ (h g (a₁, a₂) ⟨ha₁, ha₂⟩).2⟩

/-- A subset `A ⊆ X` is `α`-bi-invariant if and only if `α.naturalSquareAct g` maps `A ×ˢ A`
into `A ×ˢ A` for every `g : G`. -/
theorem isBiInvariant_iff_naturalSquare_mapsTo (α : BinaryMulAction G X) (A : Set X) :
    α.IsBiInvariant A ↔ ∀ g : G, Set.MapsTo (α.naturalSquareAct g) (A ×ˢ A) (A ×ˢ A) :=
  α.isBiInvariant_iff_naturalSquare_invariant A

end NaturalSquare

/-! ### Binary Actions Induced by Left Unary Actions -/

section Induced

/-- The *induced binary action* of a monoid `G` on `X` associated with a left unary action
`MulAction G X`, defined by `(g, x₁, x₂) ↦ g • x₂`. -/
@[expose]
def induced (G X : Type*) [Monoid G] [MulAction G X] : BinaryMulAction G X where
  act g _ x₂ := g • x₂
  mul_act g h _ x₂ := mul_smul g h x₂
  one_act _ x₂ := one_smul G x₂

variable {G X : Type*} [Monoid G] [MulAction G X]

/-- Evaluating `(induced G X).act g x₁ x₂` returns `g • x₂`. -/
@[simp, grind =]
theorem induced_act (g : G) (x₁ x₂ : X) : (induced G X).act g x₁ x₂ = g • x₂ := rfl

/-- If `G` acts jointly continuously on `X`, then `induced G X` is a continuous binary action. -/
theorem isContinuous_induced [TopologicalSpace G] [TopologicalSpace X] [ContinuousSMul G X] :
    (induced G X).IsContinuous :=
  isContinuous_iff.mpr (continuous_fst.smul (continuous_snd.comp continuous_snd))

/-- A subset `A ⊆ X` is bi-invariant under `induced G X` if and only if it is invariant under
the underlying unary `G`-action. -/
theorem isBiInvariant_induced_iff {A : Set X} :
    (induced G X).IsBiInvariant A ↔ ∀ g : G, ∀ a ∈ A, g • a ∈ A := by
  rw [isBiInvariant_iff]
  exact ⟨fun h g a ha ↦ h g a ha a ha, fun h g _ _ a₂ ha₂ ↦ h g a₂ ha₂⟩

/-- The single-step binary image `(induced G X).pointImage x x` coincides with the unary orbit
`MulAction.orbit G x`. -/
theorem pointImage_induced_eq_orbit (x : X) :
    (induced G X).pointImage x x = MulAction.orbit G x := by
  ext y
  simp [mem_pointImage_iff, MulAction.mem_orbit_iff]

/-- Every single-step image `(induced G X).pointImage x x` is bi-invariant under `induced G X`. -/
theorem isBiInvariant_pointImage_induced (x : X) :
    (induced G X).IsBiInvariant ((induced G X).pointImage x x) := by
  rw [pointImage_induced_eq_orbit, isBiInvariant_induced_iff]
  exact fun g _ ha ↦ MulAction.mem_orbit_of_mem_orbit g ha

/-- The binary orbit `(induced G X).orbit x` coincides with the unary orbit `MulAction.orbit G x`.
-/
theorem orbit_induced_eq (x : X) : (induced G X).orbit x = MulAction.orbit G x :=
  (((induced G X).orbit_subset_of_isBiInvariant (isBiInvariant_pointImage_induced x)
    ((induced G X).mem_pointImage_self x)).antisymm
    ((induced G X).pointImage_subset_orbit x)).trans (pointImage_induced_eq_orbit x)

/-- Every binary orbit of `induced G X` is finitely generated at stage `1`. -/
theorem isFinitelyGeneratedOrbit_induced (x : X) :
    (induced G X).IsFinitelyGeneratedOrbit x :=
  isFinitelyGeneratedOrbit_iff.mpr
    ⟨1, le_rfl, by rw [orbitStage_one, orbit_induced_eq, pointImage_induced_eq_orbit]⟩

end Induced

/-! ### Commutator Characterization and Effective Obstruction -/

section Distributivity

open scoped commutatorElement

/-- For a left group action `MulAction G X`, the induced binary action `induced G X` is
distributive if and only if the commutator subgroup `_root_.commutator G` is contained in the
action kernel `(MulAction.toPermHom G X).ker`. -/
theorem isDistributive_induced_iff_commutator_le_ker {G X : Type*} [Group G] [MulAction G X] :
    (induced G X).IsDistributive ↔ _root_.commutator G ≤ (MulAction.toPermHom G X).ker := by
  rw [isDistributive_iff, _root_.commutator_def, Subgroup.commutator_le]
  simp only [Subgroup.mem_top, forall_const]
  constructor
  · intro h g₁ g₂
    rw [MonoidHom.mem_ker, Equiv.Perm.ext_iff]
    intro y
    rw [MulAction.toPermHom_apply, MulAction.toPerm_apply, Equiv.Perm.one_apply,
      commutatorElement_def]
    calc
      (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) • y
        = g₁ • (g₂ • (g₁⁻¹ • (g₂⁻¹ • y))) := by simp only [mul_smul]
      _ = g₁ • (g₂ • (g₂⁻¹ • (g₁⁻¹ • y))) := by
        have hcomm : g₁⁻¹ • (g₂⁻¹ • y) = g₂⁻¹ • (g₁⁻¹ • y) := h g₁⁻¹ g₂⁻¹ y y y
        rw [hcomm]
      _ = y := by simp only [smul_inv_smul]
  · intro h g₁ g₂ x x' x''
    have hker : ⁅g₁, g₂⁆ ∈ (MulAction.toPermHom G X).ker := h g₁ g₂
    rw [MonoidHom.mem_ker, Equiv.Perm.ext_iff] at hker
    have hfix : ⁅g₁, g₂⁆ • (g₂ • (g₁ • x'')) = g₂ • (g₁ • x'') := by
      simpa only [MulAction.toPermHom_apply, MulAction.toPerm_apply, Equiv.Perm.one_apply] using
        hker (g₂ • (g₁ • x''))
    calc
      (induced G X).act g₁ ((induced G X).act g₂ x x') ((induced G X).act g₂ x x'')
        = (g₁ * g₂) • x'' := by simp only [induced_act, mul_smul]
      _ = (⁅g₁, g₂⁆ * (g₂ * g₁)) • x'' := by
        simp only [commutatorElement_def, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
      _ = ⁅g₁, g₂⁆ • (g₂ • (g₁ • x'')) := by simp only [mul_smul]
      _ = (induced G X).act g₂ x ((induced G X).act g₁ x' x'') := by
        simpa only [induced_act] using hfix

/-- For a faithful left group action `MulAction G X`, the induced binary action `induced G X` is
distributive if and only if `G` is commutative (`IsMulCommutative G`). -/
theorem isDistributive_induced_iff_isMulCommutative {G X : Type*} [Group G] [MulAction G X]
    [FaithfulSMul G X] :
    (induced G X).IsDistributive ↔ IsMulCommutative G := by
  rw [isDistributive_induced_iff_commutator_le_ker, MulAction.ker_toPermHom_eq_bot, le_bot_iff,
    commutator_eq_bot_iff]

/-- Any non-commutative group acting faithfully on `X` yields an induced binary action whose
single-step images `(induced G X).pointImage x x` are all bi-invariant while distributivity
fails. -/
theorem isBiInvariant_pointImage_and_not_isDistributive_of_not_isMulCommutative
    {G X : Type*} [Group G] [MulAction G X] [FaithfulSMul G X] (hnc : ¬ IsMulCommutative G) :
    (∀ x : X, (induced G X).IsBiInvariant ((induced G X).pointImage x x)) ∧
      ¬ (induced G X).IsDistributive :=
  ⟨fun x ↦ isBiInvariant_pointImage_induced x,
    fun hd ↦ hnc (isDistributive_induced_iff_isMulCommutative.mp hd)⟩

private theorem induced_permFinThree_witness :
    (let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥;
      ContinuousSMul (Equiv.Perm (Fin 3)) (Fin 3) ∧
        (induced (Equiv.Perm (Fin 3)) (Fin 3)).IsContinuous) ∧
      FaithfulSMul (Equiv.Perm (Fin 3)) (Fin 3) ∧
      (∀ x : Fin 3,
        (induced (Equiv.Perm (Fin 3)) (Fin 3)).IsBiInvariant
          ((induced (Equiv.Perm (Fin 3)) (Fin 3)).pointImage x x)) ∧
      ¬ (induced (Equiv.Perm (Fin 3)) (Fin 3)).IsDistributive := by
  have hnc : ¬ IsMulCommutative (Equiv.Perm (Fin 3)) := by
    intro hcomm
    let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    have hmul : a * b = b * a := hcomm.is_comm.comm a b
    have h0 : (a * b) 0 = (b * a) 0 := DFunLike.congr_fun hmul 0
    have hne : (a * b) 0 ≠ (b * a) 0 := by decide
    exact hne h0
  obtain ⟨hbi, hnd⟩ := isBiInvariant_pointImage_and_not_isDistributive_of_not_isMulCommutative
    (X := Fin 3) hnc
  refine ⟨?_, inferInstance, hbi, hnd⟩
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  have hd : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  have hcs : ContinuousSMul (Equiv.Perm (Fin 3)) (Fin 3) := ⟨continuous_of_discreteTopology⟩
  exact ⟨hcs, isContinuous_induced⟩

end Distributivity

end BinaryMulAction

end PaperLib
