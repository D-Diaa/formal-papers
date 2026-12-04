module

public import PaperLib.Topology.Covering.Semicovering.Basic
public import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
public import TauCeti.Topology.PathSpace.Loop
import PaperLib.Topology.Path.Space.Conjugation
import Mathlib.Analysis.Convex.Contractible
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.Group.Defs

/-!
# Semicovering Monodromy and the Quasitopological Fundamental Group

This module develops the monodromy theory of semicovering maps and the quasitopological
fundamental group under standard Lean axioms.

## Main declarations

- `PaperLib.Topology.IsSemicoveringMap.liftBasedPath`,
  `PaperLib.Topology.IsSemicoveringMap.pathTransport`,
  `PaperLib.Topology.IsSemicoveringMap.liftPath`,
  `PaperLib.Topology.IsSemicoveringMap.pathTransportEquiv`: parallel transport of fibers along
  paths in the base, homotopy invariance, functoriality, and fiber equinumerosity across path
  components.
- `PaperLib.Topology.IsSemicoveringMap.monodromySMul`,
  `PaperLib.Topology.IsSemicoveringMap.fundamentalGroupMulAction`,
  `PaperLib.Topology.IsSemicoveringMap.fundamentalGroupMap_injective`,
  `PaperLib.Topology.IsSemicoveringMap.fundamentalGroupMapOfEq_injective`,
  `PaperLib.Topology.IsSemicoveringMap.stabilizer_fundamentalGroupMulAction_eq_range`,
  `PaperLib.Topology.IsSemicoveringMap.isPretransitive_fundamentalGroupMulAction`,
  `PaperLib.Topology.IsSemicoveringMap.quotientRangeEquivFiber`,
  `PaperLib.Topology.IsSemicoveringMap.natCard_fiber_eq_index`,
  `PaperLib.Topology.IsSemicoveringMap.finite_fiber_iff_finiteIndex`: left monodromy action of
  the fundamental group, injectivity of `p_*`, stabilizer recovery, orbit-stabilizer bijection,
  and sheet-index identity for semicovering maps.
- `PaperLib.Topology.QuasitopologicalFundamentalGroup`: the fundamental group equipped with the
  quotient topology coinduced from the compact-open based loop space, with continuous inversion,
  continuous left and right translations, conjugation homeomorphisms, functorial continuous
  homomorphisms, and openness and closedness of semicovering subgroups `p_*(π₁(E, e₀))`.
-/

public section

open Filter Function Set
open scoped Cardinal ContinuousMap Topology unitInterval

namespace PaperLib

namespace Topology

/-! ### Part 1: Path Parallel Transport and Fiber Equinumerosity -/

namespace IsSemicoveringMap

section
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- The unique based-path lift `BasedPath (e : E)` of a path `γ : Path x₀ x₁` starting at
`e : p ⁻¹' {x₀}` through a semicovering map `p : E → X`. -/
noncomputable def liftBasedPath (hp : IsSemicoveringMap p) {x₀ x₁ : X} (γ : Path x₀ x₁)
    (e : p ⁻¹' {x₀}) : BasedPath (e : E) :=
  (hp.basedPathHomeomorph (e : E)).symm (BasedPath.ofPath (γ.cast e.2 rfl))

theorem proj_liftBasedPath_apply (hp : IsSemicoveringMap p) {x₀ x₁ : X}
    (γ : Path x₀ x₁) (e : p ⁻¹' {x₀}) (t : I) :
    p (hp.liftBasedPath γ e t) = γ t := by
  exact (hp.proj_basedPathHomeomorph_symm_apply (e : E)
    (BasedPath.ofPath (γ.cast e.2 rfl)) t).trans (Path.cast_coe γ e.2 rfl ▸ rfl)

theorem liftBasedPath_zero (hp : IsSemicoveringMap p) {x₀ x₁ : X} (γ : Path x₀ x₁)
    (e : p ⁻¹' {x₀}) : hp.liftBasedPath γ e 0 = (e : E) :=
  (hp.liftBasedPath γ e).source

theorem proj_liftBasedPath_one (hp : IsSemicoveringMap p) {x₀ x₁ : X}
    (γ : Path x₀ x₁) (e : p ⁻¹' {x₀}) :
    p (hp.liftBasedPath γ e 1) = x₁ :=
  (hp.proj_liftBasedPath_apply γ e 1).trans γ.target

/-- Parallel transport along `γ : Path x₀ x₁` sending `e : p ⁻¹' {x₀}` to the terminal point in
`p ⁻¹' {x₁}` of the unique lift of `γ` starting at `e`. -/
noncomputable def pathTransport (hp : IsSemicoveringMap p) {x₀ x₁ : X} (γ : Path x₀ x₁)
    (e : p ⁻¹' {x₀}) : p ⁻¹' {x₁} :=
  ⟨hp.liftBasedPath γ e 1, hp.proj_liftBasedPath_one γ e⟩

theorem coe_pathTransport_apply (hp : IsSemicoveringMap p) {x₀ x₁ : X} (γ : Path x₀ x₁)
    (e : p ⁻¹' {x₀}) :
    (hp.pathTransport γ e : E) = hp.liftBasedPath γ e 1 := by rfl

/-- The lifted path `Path (e : E) (hp.pathTransport γ e)` associated to `γ : Path x₀ x₁`. -/
noncomputable def liftPath (hp : IsSemicoveringMap p) {x₀ x₁ : X} (γ : Path x₀ x₁)
    (e : p ⁻¹' {x₀}) : Path (e : E) (hp.pathTransport γ e) where
  toContinuousMap := (hp.liftBasedPath γ e).1
  source' := hp.liftBasedPath_zero γ e
  target' := rfl

@[simp, grind =] theorem liftPath_apply (hp : IsSemicoveringMap p) {x₀ x₁ : X} (γ : Path x₀ x₁)
    (e : p ⁻¹' {x₀}) (t : I) :
    hp.liftPath γ e t = hp.liftBasedPath γ e t := by rfl

theorem proj_liftPath_apply (hp : IsSemicoveringMap p) {x₀ x₁ : X}
    (γ : Path x₀ x₁) (e : p ⁻¹' {x₀}) (t : I) :
    p (hp.liftPath γ e t) = γ t :=
  hp.proj_liftBasedPath_apply γ e t

/-- Any continuous path `Γ : C(I, E)` lifting `γ` from `e` coincides with `hp.liftPath γ e`, and
its terminal point `Γ 1` equals `hp.pathTransport γ e`. -/
theorem eq_liftPath_iff (hp : IsSemicoveringMap p) {x₀ x₁ : X} (γ : Path x₀ x₁)
    (e : p ⁻¹' {x₀}) (Γ : C(I, E)) :
    Γ = (hp.liftPath γ e).toContinuousMap ↔ p ∘ Γ = γ ∧ Γ 0 = e := by
  constructor
  · rintro rfl
    exact ⟨funext fun t ↦ hp.proj_liftPath_apply γ e t, hp.liftBasedPath_zero γ e⟩
  · rintro ⟨hpΓ, hΓ0⟩
    exact hasUniquePathLiftingProperty_iff.mp hp.hasUniquePathLiftingProperty
      (hpΓ.trans (funext fun t ↦ (hp.proj_liftPath_apply γ e t).symm))
      (hΓ0.trans (hp.liftBasedPath_zero γ e).symm)

/-- If a continuous path `Γ : Path e₁ e₂` projects along `p` to `γ` (after casting endpoints),
then parallel transport along `γ` carries `⟨e₁, h₁⟩` to `⟨e₂, h₂⟩`. -/
private theorem pathTransport_eq_of_comp (hp : IsSemicoveringMap p) {x₀ x₁ : X} (γ : Path x₀ x₁)
    {e₀ : p ⁻¹' {x₀}} {e₁ : p ⁻¹' {x₁}} (Γ : Path (e₀ : E) (e₁ : E))
    (hΓ : ∀ t : I, p (Γ t) = γ t) : hp.pathTransport γ e₀ = e₁ := by
  have heq : Γ.toContinuousMap = (hp.liftPath γ e₀).toContinuousMap :=
    (hp.eq_liftPath_iff γ e₀ Γ.toContinuousMap).mpr ⟨funext hΓ, Γ.source⟩
  exact Subtype.ext ((congrArg (fun f : C(I, E) ↦ f 1) heq).symm.trans Γ.target)

/-- Parallel transport along a path depends only on its homotopy class relative to `{0, 1}`. -/
theorem pathTransport_eq_of_homotopic (hp : IsSemicoveringMap p) {x₀ x₁ : X}
    {γ₀ γ₁ : Path x₀ x₁} (hH : γ₀.Homotopic γ₁) :
    hp.pathTransport γ₀ = hp.pathTransport γ₁ := by
  ext e : 1
  obtain ⟨H⟩ := hH
  let ψ : BasedHomotopy (p (e : E)) :=
    BasedHomotopy.mk H.toContinuousMap (fun s ↦ (H.source s).trans e.2.symm)
      (fun s ↦ (H.target s).trans (H.target 0).symm)
  let φ : BasedHomotopy (e : E) := (hp.basedHomotopyHomeomorph (e : E)).symm ψ
  have h0 : (⟨fun t : I ↦ φ (0, t), φ.1.continuous.comp (.prodMk_right 0)⟩ : C(I, E)) =
      (hp.liftPath γ₀ e).toContinuousMap :=
    (hp.eq_liftPath_iff γ₀ e _).mpr
      ⟨funext fun t ↦ (hp.proj_basedHomotopyHomeomorph_symm_apply (e : E) ψ (0, t)).trans
        (H.apply_zero t), φ.apply_zero_right 0⟩
  have h1 : (⟨fun t : I ↦ φ (1, t), φ.1.continuous.comp (.prodMk_right 1)⟩ : C(I, E)) =
      (hp.liftPath γ₁ e).toContinuousMap :=
    (hp.eq_liftPath_iff γ₁ e _).mpr
      ⟨funext fun t ↦ (hp.proj_basedHomotopyHomeomorph_symm_apply (e : E) ψ (1, t)).trans
        (H.apply_one t), φ.apply_zero_right 1⟩
  have he0 : hp.pathTransport γ₀ e = (⟨φ (0, 1), by
      have h01 : φ (0, 1) = (hp.liftPath γ₀ e).toContinuousMap 1 :=
        congrArg (fun f : C(I, E) ↦ f 1) h0
      rw [h01]; exact hp.proj_liftBasedPath_one γ₀ e⟩ : p ⁻¹' {x₁}) :=
    Subtype.ext (congrArg (fun f : C(I, E) ↦ f 1) h0).symm
  have he1 : hp.pathTransport γ₁ e = (⟨φ (1, 1), by
      have h11 : φ (1, 1) = (hp.liftPath γ₁ e).toContinuousMap 1 :=
        congrArg (fun f : C(I, E) ↦ f 1) h1
      rw [h11]; exact hp.proj_liftBasedPath_one γ₁ e⟩ : p ⁻¹' {x₁}) :=
    Subtype.ext (congrArg (fun f : C(I, E) ↦ f 1) h1).symm
  exact Subtype.ext ((congrArg Subtype.val he0).trans
    ((φ.apply_one_right 1).symm.trans (congrArg Subtype.val he1).symm))

/-- Parallel transport along the constant path `Path.refl x₀` is the identity on `p ⁻¹' {x₀}`. -/
@[simp] theorem pathTransport_refl (hp : IsSemicoveringMap p) (x₀ : X) (e : p ⁻¹' {x₀}) :
    hp.pathTransport (Path.refl x₀) e = e :=
  hp.pathTransport_eq_of_comp (Path.refl x₀) (Path.refl (e : E)) fun _ ↦ e.2

/-- Parallel transport is covariant with respect to path concatenation. -/
@[simp] theorem pathTransport_trans (hp : IsSemicoveringMap p) {x₀ x₁ x₂ : X}
    (α : Path x₀ x₁) (β : Path x₁ x₂) (e : p ⁻¹' {x₀}) :
    hp.pathTransport (α.trans β) e = hp.pathTransport β (hp.pathTransport α e) := by
  refine hp.pathTransport_eq_of_comp (α.trans β)
    ((hp.liftPath α e).trans (hp.liftPath β (hp.pathTransport α e))) fun t ↦ ?_
  simp only [Path.trans_apply, liftPath_apply]
  split_ifs with ht
  · exact hp.proj_liftBasedPath_apply α e ⟨2 * (t : ℝ), _⟩
  · exact hp.proj_liftBasedPath_apply β (hp.pathTransport α e) ⟨2 * (t : ℝ) - 1, _⟩

/-- Parallel transport along a path `γ : Path x₀ x₁` as a bijection `p ⁻¹' {x₀} ≃ p ⁻¹' {x₁}`
with inverse given by transport along `γ.symm`. -/
noncomputable def pathTransportEquiv (hp : IsSemicoveringMap p) {x₀ x₁ : X} (γ : Path x₀ x₁) :
    p ⁻¹' {x₀} ≃ p ⁻¹' {x₁} where
  toFun := hp.pathTransport γ
  invFun := hp.pathTransport γ.symm
  left_inv e := by
    rw [← hp.pathTransport_trans γ γ.symm e,
      hp.pathTransport_eq_of_homotopic (Path.Homotopic.trans_symm γ), hp.pathTransport_refl]
  right_inv e := by
    rw [← hp.pathTransport_trans γ.symm γ e,
      hp.pathTransport_eq_of_homotopic (Path.Homotopic.symm_trans γ), hp.pathTransport_refl]

@[simp, grind =] theorem pathTransportEquiv_apply (hp : IsSemicoveringMap p) {x₀ x₁ : X}
    (γ : Path x₀ x₁) (e : p ⁻¹' {x₀}) :
    hp.pathTransportEquiv γ e = hp.pathTransport γ e := by rfl

@[simp, grind =] theorem pathTransportEquiv_symm_apply (hp : IsSemicoveringMap p) {x₀ x₁ : X}
    (γ : Path x₀ x₁) (e : p ⁻¹' {x₁}) :
    (hp.pathTransportEquiv γ).symm e = hp.pathTransport γ.symm e := by rfl

/-- Fibers of a semicovering map over joined points have the same cardinality. -/
theorem cardinalMk_fiber_eq_of_joined (hp : IsSemicoveringMap p) {x₀ x₁ : X}
    (h : Joined x₀ x₁) : #(p ⁻¹' {x₀}) = #(p ⁻¹' {x₁}) :=
  (hp.pathTransportEquiv h.somePath).cardinal_eq

/-- All fibers of a semicovering map over a path-connected base have the same cardinality. -/
theorem cardinalMk_fiber_eq [PathConnectedSpace X] (hp : IsSemicoveringMap p) (x₀ x₁ : X) :
    #(p ⁻¹' {x₀}) = #(p ⁻¹' {x₁}) :=
  hp.cardinalMk_fiber_eq_of_joined (PathConnectedSpace.joined x₀ x₁)

/-- Fibers of a semicovering map over joined points have the same `Nat.card`. -/
theorem natCard_fiber_eq_of_joined (hp : IsSemicoveringMap p) {x₀ x₁ : X} (h : Joined x₀ x₁) :
    Nat.card (p ⁻¹' {x₀}) = Nat.card (p ⁻¹' {x₁}) :=
  Nat.card_congr (hp.pathTransportEquiv h.somePath)

/-- All fibers of a semicovering map over a path-connected base have the same `Nat.card`. -/
theorem natCard_fiber_eq [PathConnectedSpace X] (hp : IsSemicoveringMap p) (x₀ x₁ : X) :
    Nat.card (p ⁻¹' {x₀}) = Nat.card (p ⁻¹' {x₁}) :=
  hp.natCard_fiber_eq_of_joined (PathConnectedSpace.joined x₀ x₁)

/-- Finiteness of fibers of a semicovering map is invariant along paths in the base. -/
theorem finite_fiber_iff_of_joined (hp : IsSemicoveringMap p) {x₀ x₁ : X} (h : Joined x₀ x₁) :
    (p ⁻¹' {x₀}).Finite ↔ (p ⁻¹' {x₁}).Finite :=
  Equiv.finite_iff (hp.pathTransportEquiv h.somePath)

end
/-! ### Part 2: Monodromy Action, Injectivity of `p_*`, Stabilizer & Sheet-Index Bijection -/

section
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- Left monodromy scalar multiplication of `FundamentalGroup X x₀` on the fiber `p ⁻¹' {x₀}`.
Because Mathlib defines `(g₁ * g₂).asHom = g₂.asHom.trans g₁.asHom`, lifting a representative of
`g.toPath` directly gives a left action `(g₁ * g₂) • e = g₁ • (g₂ • e)`. -/
noncomputable def monodromySMul (hp : IsSemicoveringMap p) {x₀ : X}
    (g : FundamentalGroup X x₀) (e : p ⁻¹' {x₀}) : p ⁻¹' {x₀} :=
  g.toPath.lift (fun ω : Path x₀ x₀ ↦ hp.pathTransport ω e)
    fun _ _ h ↦ congrFun (hp.pathTransport_eq_of_homotopic h) e

@[simp, grind =] theorem monodromySMul_fromPath_mk (hp : IsSemicoveringMap p) {x₀ : X}
    (ω : Path x₀ x₀) (e : p ⁻¹' {x₀}) :
    hp.monodromySMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ω)) e =
      hp.pathTransport ω e := by rfl

private theorem monodromySMul_one (hp : IsSemicoveringMap p) {x₀ : X} (e : p ⁻¹' {x₀}) :
    hp.monodromySMul (1 : FundamentalGroup X x₀) e = e := by
  rw [FundamentalGroup.one_def, ← Path.Homotopic.Quotient.mk_refl,
    hp.monodromySMul_fromPath_mk, hp.pathTransport_refl]

private theorem monodromySMul_mul (hp : IsSemicoveringMap p) {x₀ : X}
    (g₁ g₂ : FundamentalGroup X x₀) (e : p ⁻¹' {x₀}) :
    hp.monodromySMul (g₁ * g₂) e = hp.monodromySMul g₁ (hp.monodromySMul g₂ e) := by
  rw [← FundamentalGroup.fromPath_mk_out g₁, ← FundamentalGroup.fromPath_mk_out g₂]
  set ω₁ : Path x₀ x₀ := Quotient.out (FundamentalGroup.toPath g₁)
  set ω₂ : Path x₀ x₀ := Quotient.out (FundamentalGroup.toPath g₂)
  have hmul : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ω₁) *
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ω₂) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (ω₂.trans ω₁)) := by
    rw [FundamentalGroup.mul_def, Path.Homotopic.Quotient.mk_trans]
  rw [hmul, hp.monodromySMul_fromPath_mk, hp.monodromySMul_fromPath_mk,
    hp.monodromySMul_fromPath_mk, hp.pathTransport_trans]

/-- Left monodromy action of `FundamentalGroup X x₀` on `p ⁻¹' {x₀}` for a semicovering map `p`.
Not registered as a global instance because `hp : IsSemicoveringMap p` cannot be synthesized from
the fiber type `p ⁻¹' {x₀}`. -/
@[instance_reducible] noncomputable def fundamentalGroupMulAction (hp : IsSemicoveringMap p)
    (x₀ : X) : MulAction (FundamentalGroup X x₀) (p ⁻¹' {x₀}) where
  smul := hp.monodromySMul
  one_smul := hp.monodromySMul_one
  mul_smul := hp.monodromySMul_mul

/-- Every semicovering map induces an injective homomorphism on fundamental groups. -/
theorem fundamentalGroupMap_injective (hp : IsSemicoveringMap p) (e₀ : E) :
    Function.Injective (FundamentalGroup.map ⟨p, hp.continuous⟩ e₀) := by
  intro g₀ g₁ hg
  rw [← FundamentalGroup.fromPath_mk_out g₀, ← FundamentalGroup.fromPath_mk_out g₁] at hg ⊢
  set γ₀ : Path e₀ e₀ := Quotient.out (FundamentalGroup.toPath g₀)
  set γ₁ : Path e₀ e₀ := Quotient.out (FundamentalGroup.toPath g₁)
  have hmap : ∀ γ : Path e₀ e₀,
      FundamentalGroup.map ⟨p, hp.continuous⟩ e₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map hp.continuous)) :=
    fun _ ↦ by simp only [← Path.Homotopic.Quotient.mk''_eq_mk]; rfl
  rw [hmap γ₀, hmap γ₁] at hg
  have hhom : (γ₀.map hp.continuous).Homotopic (γ₁.map hp.continuous) :=
    Quotient.exact (congrArg CategoryTheory.End.asHom hg)
  obtain ⟨H⟩ := hhom
  let ψ : BasedHomotopy (p e₀) := BasedHomotopy.mk H.toContinuousMap
    (fun s ↦ H.source s) (fun s ↦ (H.target s).trans (H.target 0).symm)
  let φ : BasedHomotopy e₀ := (hp.basedHomotopyHomeomorph e₀).symm ψ
  have hφ0 : ∀ t : I, φ (0, t) = γ₀ t := fun t ↦ by
    have heq : (⟨fun u : I ↦ φ (0, u), φ.1.continuous.comp (.prodMk_right 0)⟩ : C(I, E)) =
        γ₀.toContinuousMap :=
      hasUniquePathLiftingProperty_iff.mp hp.hasUniquePathLiftingProperty
        (funext fun u ↦ (hp.proj_basedHomotopyHomeomorph_symm_apply e₀ ψ (0, u)).trans
          (H.apply_zero u))
        ((φ.apply_zero_right 0).trans γ₀.source.symm)
    exact DFunLike.congr_fun heq t
  have hφ1 : ∀ t : I, φ (1, t) = γ₁ t := fun t ↦ by
    have heq : (⟨fun u : I ↦ φ (1, u), φ.1.continuous.comp (.prodMk_right 1)⟩ : C(I, E)) =
        γ₁.toContinuousMap :=
      hasUniquePathLiftingProperty_iff.mp hp.hasUniquePathLiftingProperty
        (funext fun u ↦ (hp.proj_basedHomotopyHomeomorph_symm_apply e₀ ψ (1, u)).trans
          (H.apply_one u))
        ((φ.apply_zero_right 1).trans γ₁.source.symm)
    exact DFunLike.congr_fun heq t
  have hφ_end : ∀ s : I, φ (s, 1) = e₀ := fun s ↦
    (φ.apply_one_right s).trans ((hφ0 1).trans γ₀.target)
  refine congrArg FundamentalGroup.fromPath (Quotient.sound ⟨{
    toContinuousMap := φ.toContinuousMap
    map_zero_left := hφ0
    map_one_left := hφ1
    prop' := fun s t ht ↦ by
      rcases ht with rfl | ht
      · exact (φ.apply_zero_right s).trans γ₀.source.symm
      · rw [Set.mem_singleton_iff.mp ht]; exact (hφ_end s).trans γ₀.target.symm }⟩)

/-- Basepoint-adjusted injectivity of `FundamentalGroup.mapOfEq` for a semicovering map. -/
theorem fundamentalGroupMapOfEq_injective (hp : IsSemicoveringMap p) {e₀ : E} {x₀ : X}
    (he₀ : p e₀ = x₀) :
    Function.Injective (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ he₀) :=
  (CategoryTheory.eqToIso (congrArg FundamentalGroupoid.mk he₀)).conj.injective.comp
    (hp.fundamentalGroupMap_injective e₀)

/-- Under the monodromy action of `π₁(X, x₀)`, a loop class fixes `e₀ : p ⁻¹' {x₀}` if and only
if it lies in the range of `p_* : π₁(E, e₀) → π₁(X, x₀)`. -/
theorem monodromySMul_eq_self_iff_mem_range (hp : IsSemicoveringMap p) {x₀ : X}
    (e₀ : p ⁻¹' {x₀}) (g : FundamentalGroup X x₀) :
    hp.monodromySMul g e₀ = e₀ ↔
      g ∈ (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e₀.2).range := by
  have he₀ : p (e₀ : E) = x₀ := e₀.2
  change hp.monodromySMul g e₀ = e₀ ↔
    g ∈ (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ he₀).range
  constructor
  · intro h
    rw [← FundamentalGroup.fromPath_mk_out g] at h ⊢
    set ω : Path x₀ x₀ := Quotient.out (FundamentalGroup.toPath g)
    rw [hp.monodromySMul_fromPath_mk] at h
    let Γ : Path (e₀ : E) (e₀ : E) := (hp.liftPath ω e₀).cast rfl (congrArg Subtype.val h.symm)
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Γ), ?_⟩
    rw [FundamentalGroup.mapOfEq_apply]
    refine CategoryTheory.End.ext (congrArg Path.Homotopic.Quotient.mk ?_)
    ext t
    exact hp.proj_liftPath_apply ω e₀ t
  · rintro ⟨δ, rfl⟩
    rw [← FundamentalGroup.fromPath_mk_out δ]
    set Γ : Path (e₀ : E) (e₀ : E) := Quotient.out (FundamentalGroup.toPath δ)
    have hmap : FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ he₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Γ)) =
        FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((Γ.map hp.continuous).cast he₀.symm he₀.symm)) := by
      rw [FundamentalGroup.mapOfEq_apply]
      rfl
    rw [hmap, hp.monodromySMul_fromPath_mk]
    exact hp.pathTransport_eq_of_comp ((Γ.map hp.continuous).cast he₀.symm he₀.symm) Γ
      fun _ ↦ rfl

/-- The stabilizer of `e₀ : p ⁻¹' {x₀}` under `hp.fundamentalGroupMulAction x₀` equals the image
of `p_* : π₁(E, e₀) → π₁(X, x₀)`. -/
@[simp] theorem stabilizer_fundamentalGroupMulAction_eq_range (hp : IsSemicoveringMap p) {x₀ : X}
    (e₀ : p ⁻¹' {x₀}) :
    let := hp.fundamentalGroupMulAction x₀
    MulAction.stabilizer (FundamentalGroup X x₀) e₀ =
      (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e₀.2).range := by
  let := hp.fundamentalGroupMulAction x₀
  ext g
  exact hp.monodromySMul_eq_self_iff_mem_range e₀ g

/-- If `e₀, e₁ : p ⁻¹' {x₀}` are joined by a path in `E`, monodromy sends `e₀` to `e₁`. -/
theorem exists_monodromySMul_eq_of_joined (hp : IsSemicoveringMap p) {x₀ : X}
    {e₀ e₁ : p ⁻¹' {x₀}} (h : Joined (e₀ : E) (e₁ : E)) :
    ∃ g : FundamentalGroup X x₀, hp.monodromySMul g e₀ = e₁ := by
  let ω : Path x₀ x₀ := (h.somePath.map hp.continuous).cast e₀.2.symm e₁.2.symm
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ω), ?_⟩
  rw [hp.monodromySMul_fromPath_mk]
  exact hp.pathTransport_eq_of_comp ω h.somePath fun _ ↦ rfl

/-- When `E` is path-connected, monodromy carries any `e₀ : p ⁻¹' {x₀}` to any `e₁ : p ⁻¹' {x₀}`.
-/
theorem exists_monodromySMul_eq [PathConnectedSpace E] (hp : IsSemicoveringMap p) {x₀ : X}
    (e₀ e₁ : p ⁻¹' {x₀}) :
    ∃ g : FundamentalGroup X x₀, hp.monodromySMul g e₀ = e₁ :=
  hp.exists_monodromySMul_eq_of_joined (PathConnectedSpace.joined (e₀ : E) (e₁ : E))

/-- When `E` is path-connected, the monodromy action of `π₁(X, x₀)` on `p ⁻¹' {x₀}` is
transitive. -/
theorem isPretransitive_fundamentalGroupMulAction [PathConnectedSpace E] (hp : IsSemicoveringMap p)
    (x₀ : X) :
    @MulAction.IsPretransitive (FundamentalGroup X x₀) (p ⁻¹' {x₀})
      (hp.fundamentalGroupMulAction x₀).toSMul := by
  let := hp.fundamentalGroupMulAction x₀
  exact ⟨fun e₀ e₁ ↦ hp.exists_monodromySMul_eq e₀ e₁⟩

/-- For a semicovering map with path-connected total space `E`, left cosets of `p_*(π₁(E, e₀))`
biject canonically with the fiber `p ⁻¹' {x₀}` via `g · p_*(π₁(E, e₀)) ↦ g • e₀`. -/
noncomputable def quotientRangeEquivFiber [PathConnectedSpace E] (hp : IsSemicoveringMap p)
    {x₀ : X} (e₀ : p ⁻¹' {x₀}) :
    (FundamentalGroup X x₀ ⧸ (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e₀.2).range) ≃
      p ⁻¹' {x₀} :=
  let := hp.fundamentalGroupMulAction x₀
  let := hp.isPretransitive_fundamentalGroupMulAction x₀
  ((Subgroup.quotientEquivOfEq (hp.stabilizer_fundamentalGroupMulAction_eq_range e₀)).symm.trans
    (MulAction.orbitEquivQuotientStabilizer (FundamentalGroup X x₀) e₀).symm).trans
    (Equiv.subtypeUnivEquiv fun e' ↦
      (MulAction.orbit_eq_univ (FundamentalGroup X x₀) e₀).symm ▸ Set.mem_univ e')

@[simp] theorem quotientRangeEquivFiber_apply_mk [PathConnectedSpace E]
    (hp : IsSemicoveringMap p) {x₀ : X} (e₀ : p ⁻¹' {x₀}) (g : FundamentalGroup X x₀) :
    hp.quotientRangeEquivFiber e₀ (QuotientGroup.mk g) = hp.monodromySMul g e₀ := by
  let := hp.fundamentalGroupMulAction x₀
  let := hp.isPretransitive_fundamentalGroupMulAction x₀
  simp only [quotientRangeEquivFiber, Equiv.trans_apply]
  have hq : (Subgroup.quotientEquivOfEq
      (hp.stabilizer_fundamentalGroupMulAction_eq_range e₀)).symm (QuotientGroup.mk g) =
      QuotientGroup.mk g := by
    rw [Equiv.symm_apply_eq]
    rfl
  rw [hq]
  exact MulAction.orbitEquivQuotientStabilizer_symm_apply (FundamentalGroup X x₀) e₀ g

/-- `quotientRangeEquivFiber e₀` is `π₁(X, x₀)`-equivariant with respect to left coset
multiplication and the monodromy action. -/
theorem quotientRangeEquivFiber_smul [PathConnectedSpace E] (hp : IsSemicoveringMap p)
    {x₀ : X} (e₀ : p ⁻¹' {x₀}) (g : FundamentalGroup X x₀)
    (q : FundamentalGroup X x₀ ⧸ (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e₀.2).range) :
    hp.quotientRangeEquivFiber e₀ (g • q) =
      hp.monodromySMul g (hp.quotientRangeEquivFiber e₀ q) := by
  induction q using QuotientGroup.induction_on with
  | H g' =>
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, hp.quotientRangeEquivFiber_apply_mk,
      hp.quotientRangeEquivFiber_apply_mk, hp.monodromySMul_mul]

/-- Sheet-index identity for a semicovering map with path-connected total space: the cardinality of
the fiber equals the subgroup index `[π₁(X, x₀) : p_*(π₁(E, e₀))]`. -/
theorem natCard_fiber_eq_index [PathConnectedSpace E] (hp : IsSemicoveringMap p)
    {x₀ : X} (e₀ : p ⁻¹' {x₀}) :
    Nat.card (p ⁻¹' {x₀}) =
      (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e₀.2).range.index := by
  rw [Subgroup.index_eq_card, Nat.card_congr (hp.quotientRangeEquivFiber e₀)]

/-- Over a path-connected total space, a fiber of a semicovering map is finite if and only if
`p_*(π₁(E, e₀))` has finite index in `π₁(X, x₀)`. -/
theorem finite_fiber_iff_finiteIndex [PathConnectedSpace E] (hp : IsSemicoveringMap p)
    {x₀ : X} (e₀ : p ⁻¹' {x₀}) :
    (p ⁻¹' {x₀}).Finite ↔
      (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e₀.2).range.FiniteIndex := by
  rw [← Set.finite_coe_iff, Equiv.finite_iff (hp.quotientRangeEquivFiber e₀).symm,
    Subgroup.finiteIndex_iff_finite_quotient]

end
end IsSemicoveringMap

/-! ### Part 3: The Quasitopological Fundamental Group and Open Semicovering Subgroups -/

/-- The quasitopological fundamental group `π₁^qtop(X, x₀)` (in the sense of Biss and Brazas):
the fundamental group `FundamentalGroup X x₀` equipped with the quotient topology coinduced from
the compact-open based loop space `Path x₀ x₀`. -/
structure QuasitopologicalFundamentalGroup (X : Type*) [TopologicalSpace X]
    (x₀ : X) : Type _ where
  /-- Coercion from `QuasitopologicalFundamentalGroup X x₀` to `FundamentalGroup X x₀`. -/
  toFundamentalGroup : FundamentalGroup X x₀

@[ext] theorem QuasitopologicalFundamentalGroup.ext {X : Type*} [TopologicalSpace X] {x₀ : X}
    {g₁ g₂ : QuasitopologicalFundamentalGroup X x₀}
    (h : g₁.toFundamentalGroup = g₂.toFundamentalGroup) : g₁ = g₂ := by
  cases g₁; cases g₂; congr

namespace QuasitopologicalFundamentalGroup

section
/-- Constructs an element of `QuasitopologicalFundamentalGroup X x₀` from `FundamentalGroup X x₀`.
-/
@[expose] def ofFundamentalGroup {X : Type*} [TopologicalSpace X] {x₀ : X}
    (g : FundamentalGroup X x₀) : QuasitopologicalFundamentalGroup X x₀ :=
  ⟨g⟩

@[simp] theorem toFundamentalGroup_ofFundamentalGroup {X : Type*} [TopologicalSpace X] {x₀ : X}
    (g : FundamentalGroup X x₀) :
    (ofFundamentalGroup g).toFundamentalGroup = g := by rfl

@[simp] theorem ofFundamentalGroup_toFundamentalGroup {X : Type*} [TopologicalSpace X] {x₀ : X}
    (g : QuasitopologicalFundamentalGroup X x₀) :
    ofFundamentalGroup g.toFundamentalGroup = g := by cases g; rfl

noncomputable instance instGroup {X : Type*} [TopologicalSpace X] {x₀ : X} :
    Group (QuasitopologicalFundamentalGroup X x₀) where
  mul g₁ g₂ := ⟨g₁.toFundamentalGroup * g₂.toFundamentalGroup⟩
  mul_assoc g₁ g₂ g₃ :=
    QuasitopologicalFundamentalGroup.ext
      (mul_assoc g₁.toFundamentalGroup g₂.toFundamentalGroup g₃.toFundamentalGroup)
  one := ⟨1⟩
  one_mul g := QuasitopologicalFundamentalGroup.ext (one_mul g.toFundamentalGroup)
  mul_one g := QuasitopologicalFundamentalGroup.ext (mul_one g.toFundamentalGroup)
  inv g := ⟨g.toFundamentalGroup⁻¹⟩
  inv_mul_cancel g := QuasitopologicalFundamentalGroup.ext (inv_mul_cancel g.toFundamentalGroup)

@[simp] theorem toFundamentalGroup_one {X : Type*} [TopologicalSpace X] {x₀ : X} :
    (1 : QuasitopologicalFundamentalGroup X x₀).toFundamentalGroup = 1 := by rfl

@[simp] theorem toFundamentalGroup_mul {X : Type*} [TopologicalSpace X] {x₀ : X}
    (g₁ g₂ : QuasitopologicalFundamentalGroup X x₀) :
    (g₁ * g₂).toFundamentalGroup = g₁.toFundamentalGroup * g₂.toFundamentalGroup := by rfl

@[simp] theorem toFundamentalGroup_inv {X : Type*} [TopologicalSpace X] {x₀ : X}
    (g : QuasitopologicalFundamentalGroup X x₀) :
    g⁻¹.toFundamentalGroup = g.toFundamentalGroup⁻¹ := by rfl

/-- The canonical group isomorphism
`QuasitopologicalFundamentalGroup X x₀ ≃* FundamentalGroup X x₀`. -/
noncomputable def mulEquivFundamentalGroup (X : Type*) [TopologicalSpace X] (x₀ : X) :
    QuasitopologicalFundamentalGroup X x₀ ≃* FundamentalGroup X x₀ where
  toFun := toFundamentalGroup
  invFun := ofFundamentalGroup
  left_inv := ofFundamentalGroup_toFundamentalGroup
  right_inv := toFundamentalGroup_ofFundamentalGroup
  map_mul' _ _ := rfl

@[simp] theorem mulEquivFundamentalGroup_apply {X : Type*} [TopologicalSpace X] {x₀ : X}
    (g : QuasitopologicalFundamentalGroup X x₀) :
    mulEquivFundamentalGroup X x₀ g = g.toFundamentalGroup := by rfl

@[simp] theorem mulEquivFundamentalGroup_symm_apply {X : Type*} [TopologicalSpace X] {x₀ : X}
    (g : FundamentalGroup X x₀) :
    (mulEquivFundamentalGroup X x₀).symm g = ofFundamentalGroup g := by rfl

/-- The canonical quotient projection `Path x₀ x₀ → QuasitopologicalFundamentalGroup X x₀`. -/
noncomputable def quotientMk (X : Type*) [TopologicalSpace X] (x₀ : X) (ω : Path x₀ x₀) :
    QuasitopologicalFundamentalGroup X x₀ :=
  ofFundamentalGroup (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ω))

theorem toFundamentalGroup_quotientMk {X : Type*} [TopologicalSpace X] {x₀ : X}
    (ω : Path x₀ x₀) :
    (quotientMk X x₀ ω).toFundamentalGroup =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ω) := by rfl

theorem surjective_quotientMk (X : Type*) [TopologicalSpace X] (x₀ : X) :
    Surjective (quotientMk X x₀) := by
  rintro ⟨g⟩
  refine ⟨Quotient.out (FundamentalGroup.toPath g), ?_⟩
  ext1
  exact FundamentalGroup.fromPath_mk_out g

@[simp] theorem quotientMk_refl (X : Type*) [TopologicalSpace X] (x₀ : X) :
    quotientMk X x₀ (Path.refl x₀) = 1 :=
  QuasitopologicalFundamentalGroup.ext FundamentalGroup.one_def.symm

@[simp] theorem quotientMk_symm {X : Type*} [TopologicalSpace X] {x₀ : X} (ω : Path x₀ x₀) :
    quotientMk X x₀ ω.symm = (quotientMk X x₀ ω)⁻¹ := by
  apply QuasitopologicalFundamentalGroup.ext
  rw [toFundamentalGroup_inv, FundamentalGroup.inv_def]
  rfl

@[simp] theorem quotientMk_trans {X : Type*} [TopologicalSpace X] {x₀ : X} (ω₁ ω₂ : Path x₀ x₀) :
    quotientMk X x₀ (ω₁.trans ω₂) = quotientMk X x₀ ω₂ * quotientMk X x₀ ω₁ := by
  apply QuasitopologicalFundamentalGroup.ext
  rw [toFundamentalGroup_mul, toFundamentalGroup_quotientMk, toFundamentalGroup_quotientMk,
    toFundamentalGroup_quotientMk, FundamentalGroup.mul_def]
  exact congrArg CategoryTheory.End.of (Path.Homotopic.Quotient.mk_trans ω₁ ω₂)

/-- Quotient topology on `QuasitopologicalFundamentalGroup X x₀` coinduced from the compact-open
based loop space `Path x₀ x₀`. -/
noncomputable instance instTopologicalSpace {X : Type*} [TopologicalSpace X] {x₀ : X} :
    TopologicalSpace (QuasitopologicalFundamentalGroup X x₀) :=
  TopologicalSpace.coinduced (quotientMk X x₀) inferInstance

theorem isQuotientMap_quotientMk (X : Type*) [TopologicalSpace X] (x₀ : X) :
    _root_.Topology.IsQuotientMap (quotientMk X x₀) :=
  ⟨⟨rfl⟩, surjective_quotientMk X x₀⟩

@[continuity, fun_prop] theorem continuous_quotientMk (X : Type*) [TopologicalSpace X] (x₀ : X) :
    Continuous (quotientMk X x₀) :=
  (isQuotientMap_quotientMk X x₀).continuous

theorem isOpen_iff_preimage_quotientMk {X : Type*} [TopologicalSpace X] {x₀ : X}
    (U : Set (QuasitopologicalFundamentalGroup X x₀)) :
    IsOpen U ↔ IsOpen (quotientMk X x₀ ⁻¹' U) :=
  (isQuotientMap_quotientMk X x₀).isCoinducing.isOpen_preimage.symm

theorem isClosed_iff_preimage_quotientMk {X : Type*} [TopologicalSpace X] {x₀ : X}
    (F : Set (QuasitopologicalFundamentalGroup X x₀)) :
    IsClosed F ↔ IsClosed (quotientMk X x₀ ⁻¹' F) :=
  (isQuotientMap_quotientMk X x₀).isCoinducing.isClosed_preimage.symm

end
section
/-- Group inversion is continuous in `QuasitopologicalFundamentalGroup X x₀`. -/
instance instContinuousInv {X : Type*} [TopologicalSpace X] {x₀ : X} :
    ContinuousInv (QuasitopologicalFundamentalGroup X x₀) where
  continuous_inv := by
    rw [(isQuotientMap_quotientMk X x₀).continuous_iff]
    have hcomp : (Inv.inv ∘ quotientMk X x₀ :
        Path x₀ x₀ → QuasitopologicalFundamentalGroup X x₀) =
        quotientMk X x₀ ∘ Path.symmHomeomorph := by
      ext ω
      simp [quotientMk_symm]
    rw [hcomp]
    exact (continuous_quotientMk X x₀).comp Path.symmHomeomorph.continuous

/-- Group inversion as a self-homeomorphism of `QuasitopologicalFundamentalGroup X x₀`. -/
noncomputable def invHomeomorph (X : Type*) [TopologicalSpace X] (x₀ : X) :
    QuasitopologicalFundamentalGroup X x₀ ≃ₜ QuasitopologicalFundamentalGroup X x₀ :=
  Homeomorph.inv (QuasitopologicalFundamentalGroup X x₀)

section
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x₀ : X} {y₀ : Y} {z₀ : Z}

@[simp] theorem invHomeomorph_apply (g : QuasitopologicalFundamentalGroup X x₀) :
    invHomeomorph X x₀ g = g⁻¹ := by rfl

/-- Left multiplication by a fixed element is continuous in
`QuasitopologicalFundamentalGroup X x₀`. -/
@[continuity, fun_prop] theorem continuous_mul_left (g : QuasitopologicalFundamentalGroup X x₀) :
    Continuous (fun h : QuasitopologicalFundamentalGroup X x₀ ↦ g * h) := by
  obtain ⟨α, rfl⟩ := surjective_quotientMk X x₀ g
  rw [(isQuotientMap_quotientMk X x₀).continuous_iff]
  have hcomp : ((fun h ↦ quotientMk X x₀ α * h) ∘ quotientMk X x₀ :
      Path x₀ x₀ → QuasitopologicalFundamentalGroup X x₀) =
      quotientMk X x₀ ∘ _root_.PaperLib.Path.append x₀ α := by
    ext ω
    simp [quotientMk_trans]
  rw [hcomp]
  exact (continuous_quotientMk X x₀).comp (_root_.PaperLib.Path.append x₀ α).continuous

/-- Right multiplication by a fixed element is continuous in
`QuasitopologicalFundamentalGroup X x₀`. -/
@[continuity, fun_prop] theorem continuous_mul_right (g : QuasitopologicalFundamentalGroup X x₀) :
    Continuous (fun h : QuasitopologicalFundamentalGroup X x₀ ↦ h * g) := by
  obtain ⟨α, rfl⟩ := surjective_quotientMk X x₀ g
  rw [(isQuotientMap_quotientMk X x₀).continuous_iff]
  have hcomp : ((fun h ↦ h * quotientMk X x₀ α) ∘ quotientMk X x₀ :
      Path x₀ x₀ → QuasitopologicalFundamentalGroup X x₀) =
      quotientMk X x₀ ∘ Path.prepend α x₀ := by
    ext ω
    simp [quotientMk_trans]
  rw [hcomp]
  exact (continuous_quotientMk X x₀).comp (Path.prepend α x₀).continuous

/-- Left translation `h ↦ g * h` as a self-homeomorphism of
`QuasitopologicalFundamentalGroup X x₀`. -/
noncomputable def mulLeftHomeomorph (g : QuasitopologicalFundamentalGroup X x₀) :
    QuasitopologicalFundamentalGroup X x₀ ≃ₜ QuasitopologicalFundamentalGroup X x₀ where
  toEquiv := Equiv.mulLeft g
  continuous_toFun := continuous_mul_left g
  continuous_invFun := continuous_mul_left g⁻¹

@[simp] theorem mulLeftHomeomorph_apply (g h : QuasitopologicalFundamentalGroup X x₀) :
    mulLeftHomeomorph g h = g * h := by rfl

@[simp] theorem mulLeftHomeomorph_symm_apply (g h : QuasitopologicalFundamentalGroup X x₀) :
    (mulLeftHomeomorph g).symm h = g⁻¹ * h := by rfl

/-- Right translation `h ↦ h * g` as a self-homeomorphism of
`QuasitopologicalFundamentalGroup X x₀`. -/
noncomputable def mulRightHomeomorph (g : QuasitopologicalFundamentalGroup X x₀) :
    QuasitopologicalFundamentalGroup X x₀ ≃ₜ QuasitopologicalFundamentalGroup X x₀ where
  toEquiv := Equiv.mulRight g
  continuous_toFun := continuous_mul_right g
  continuous_invFun := continuous_mul_right g⁻¹

@[simp] theorem mulRightHomeomorph_apply (g h : QuasitopologicalFundamentalGroup X x₀) :
    mulRightHomeomorph g h = h * g := by rfl

@[simp] theorem mulRightHomeomorph_symm_apply (g h : QuasitopologicalFundamentalGroup X x₀) :
    (mulRightHomeomorph g).symm h = h * g⁻¹ := by rfl

/-- Inner conjugation `h ↦ g * h * g⁻¹` as a self-homeomorphism of
`QuasitopologicalFundamentalGroup X x₀`. -/
noncomputable def conjHomeomorph (g : QuasitopologicalFundamentalGroup X x₀) :
    QuasitopologicalFundamentalGroup X x₀ ≃ₜ QuasitopologicalFundamentalGroup X x₀ :=
  (mulLeftHomeomorph g).trans (mulRightHomeomorph g⁻¹)

@[simp] theorem conjHomeomorph_apply (g h : QuasitopologicalFundamentalGroup X x₀) :
    conjHomeomorph g h = g * h * g⁻¹ := by rfl

@[simp] theorem conjHomeomorph_symm_apply (g h : QuasitopologicalFundamentalGroup X x₀) :
    (conjHomeomorph g).symm h = g⁻¹ * h * g := by
  change g⁻¹ * (h * g⁻¹⁻¹) = _
  rw [inv_inv, mul_assoc]

/-- Induced homomorphism on `QuasitopologicalFundamentalGroup` along a pointed continuous map
`f : C(Y, X)` with `hf : f y₀ = x₀`. -/
noncomputable def mapOfEq (f : C(Y, X)) {y₀ : Y} {x₀ : X} (hf : f y₀ = x₀) :
    QuasitopologicalFundamentalGroup Y y₀ →* QuasitopologicalFundamentalGroup X x₀ where
  toFun g := ofFundamentalGroup (FundamentalGroup.mapOfEq f hf g.toFundamentalGroup)
  map_one' := QuasitopologicalFundamentalGroup.ext (map_one _)
  map_mul' _ _ := QuasitopologicalFundamentalGroup.ext (map_mul _ _ _)

/-- Induced homomorphism on `QuasitopologicalFundamentalGroup` along `f : C(Y, X)`. -/
noncomputable def map (f : C(Y, X)) (y₀ : Y) :
    QuasitopologicalFundamentalGroup Y y₀ →* QuasitopologicalFundamentalGroup X (f y₀) :=
  mapOfEq f rfl

@[simp] theorem toFundamentalGroup_mapOfEq (f : C(Y, X)) {y₀ : Y} {x₀ : X} (hf : f y₀ = x₀)
    (g : QuasitopologicalFundamentalGroup Y y₀) :
    (mapOfEq f hf g).toFundamentalGroup = FundamentalGroup.mapOfEq f hf g.toFundamentalGroup := by
  rfl

@[simp] theorem toFundamentalGroup_map (f : C(Y, X)) (y₀ : Y)
    (g : QuasitopologicalFundamentalGroup Y y₀) :
    (map f y₀ g).toFundamentalGroup = FundamentalGroup.map f y₀ g.toFundamentalGroup := by
  have h1 : (map f y₀ g).toFundamentalGroup =
      FundamentalGroup.mapOfEq f rfl g.toFundamentalGroup := by rfl
  rw [h1, FundamentalGroup.mapOfEq_rfl]

theorem mapOfEq_quotientMk (f : C(Y, X)) {y₀ : Y} {x₀ : X} (hf : f y₀ = x₀)
    (ω : Path y₀ y₀) :
    mapOfEq f hf (quotientMk Y y₀ ω) = quotientMk X x₀ (f.loopMap hf ω) := by
  subst hf
  apply QuasitopologicalFundamentalGroup.ext
  rw [toFundamentalGroup_mapOfEq, toFundamentalGroup_quotientMk, toFundamentalGroup_quotientMk,
    FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  refine CategoryTheory.End.ext ?_
  have heq : ω.map f.continuous = f.loopMap rfl ω := by
    ext t
    rw [Path.map_coe, ContinuousMap.loopMap_apply]
    rfl
  rw [← Path.Homotopic.Quotient.mk_map, heq]

/-- Every continuous map induces a continuous homomorphism on quasitopological fundamental groups.
-/
@[continuity, fun_prop] theorem continuous_mapOfEq (f : C(Y, X)) {y₀ : Y} {x₀ : X}
    (hf : f y₀ = x₀) :
    Continuous (mapOfEq f hf) := by
  rw [(isQuotientMap_quotientMk Y y₀).continuous_iff]
  have hcomp : (⇑(mapOfEq f hf) ∘ quotientMk Y y₀ :
      Path y₀ y₀ → QuasitopologicalFundamentalGroup X x₀) =
      quotientMk X x₀ ∘ f.loopMap hf := by
    ext1 ω
    exact mapOfEq_quotientMk f hf ω
  rw [hcomp]
  exact (continuous_quotientMk X x₀).comp (f.loopMap hf).continuous

/-- Every continuous map induces a continuous homomorphism `QuasitopologicalFundamentalGroup.map`.
-/
@[continuity, fun_prop] theorem continuous_map (f : C(Y, X)) (y₀ : Y) :
    Continuous (map f y₀) :=
  continuous_mapOfEq f rfl

@[simp] theorem map_id (y₀ : Y) :
    map (ContinuousMap.id Y) y₀ = MonoidHom.id (QuasitopologicalFundamentalGroup Y y₀) := by
  ext1 g
  apply QuasitopologicalFundamentalGroup.ext
  rw [toFundamentalGroup_map, FundamentalGroup.map_id]
  rfl

theorem mapOfEq_comp (g : C(Y, Z)) (f : C(X, Y)) {x₀ : X} {y₀ : Y} {z₀ : Z}
    (hf : f x₀ = y₀) (hg : g y₀ = z₀) :
    mapOfEq (g.comp f) (by rw [ContinuousMap.comp_apply, hf, hg]) =
      (mapOfEq g hg).comp (mapOfEq f hf) := by
  ext1 a
  apply QuasitopologicalFundamentalGroup.ext
  exact (FundamentalGroup.mapOfEq_comp g f hf hg a.toFundamentalGroup).symm

theorem map_comp (g : C(Y, Z)) (f : C(X, Y)) (x₀ : X) :
    map (g.comp f) x₀ = (map g (f x₀)).comp (map f x₀) := by
  ext1 a
  apply QuasitopologicalFundamentalGroup.ext
  simp [toFundamentalGroup_map]

/-- Pointed homeomorphism `QuasitopologicalFundamentalGroup Y y₀ ≃ₜ ...` induced by `h : Y ≃ₜ X`.
-/
noncomputable def homeomorphOfEq (h : Y ≃ₜ X) {y₀ : Y} {x₀ : X} (hh : h y₀ = x₀) :
    QuasitopologicalFundamentalGroup Y y₀ ≃ₜ
      QuasitopologicalFundamentalGroup X x₀ where
  toFun := mapOfEq (h : C(Y, X)) hh
  invFun := mapOfEq (h.symm : C(X, Y)) (h.symm_apply_eq.mpr hh.symm)
  left_inv g := by
    ext1
    exact FundamentalGroup.mapOfEq_mapOfEq_of_comp_eq_id (h.symm : C(X, Y)) (h : C(Y, X))
      hh (h.symm_apply_eq.mpr hh.symm) (ContinuousMap.ext h.symm_apply_apply) g.toFundamentalGroup
  right_inv g := by
    ext1
    exact FundamentalGroup.mapOfEq_mapOfEq_of_comp_eq_id (h : C(Y, X)) (h.symm : C(X, Y))
      (h.symm_apply_eq.mpr hh.symm) hh (ContinuousMap.ext h.apply_symm_apply) g.toFundamentalGroup
  continuous_toFun := continuous_mapOfEq (h : C(Y, X)) hh
  continuous_invFun := continuous_mapOfEq (h.symm : C(X, Y)) (h.symm_apply_eq.mpr hh.symm)

/-- Homeomorphism of quasitopological fundamental groups induced by a homeomorphism `h : Y ≃ₜ X`.
-/
noncomputable def homeomorph (h : Y ≃ₜ X) (y₀ : Y) :
    QuasitopologicalFundamentalGroup Y y₀ ≃ₜ QuasitopologicalFundamentalGroup X (h y₀) :=
  homeomorphOfEq h rfl

end
end
section
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- **Brazas's open subgroup theorem**: for any semicovering map `p : E → X` and `e₀ : E` with
`he₀ : p e₀ = x₀`, the image subgroup `p_*(π₁(E, e₀))` is open in
`QuasitopologicalFundamentalGroup X x₀`. -/
theorem isOpen_range_mapOfEq (hp : IsSemicoveringMap p) {e₀ : E} {x₀ : X} (he₀ : p e₀ = x₀) :
    IsOpen ((mapOfEq ⟨p, hp.continuous⟩ he₀).range :
      Set (QuasitopologicalFundamentalGroup X x₀)) := by
  rw [isOpen_iff_preimage_quotientMk]
  obtain ⟨φ, hφe₀, hpφ⟩ := hp.isLocalHomeomorph e₀
  let liftEnd : Path x₀ x₀ → E := fun ω ↦
    (hp.basedPathHomeomorph e₀).symm (BasedPath.ofPath (ω.cast he₀ he₀)) 1
  have hcont_lift : Continuous liftEnd := by
    let castMap : Path x₀ x₀ → BasedPath (p e₀) := fun ω ↦
      BasedPath.ofPath (ω.cast he₀ he₀)
    have hcast : Continuous castMap := BasedPath.continuous_iff.mpr <| by
      have heval : Continuous (fun q : Path x₀ x₀ × I ↦ q.1 q.2) :=
        continuous_eval
      simpa [castMap] using heval
    have hev : Continuous (fun γ : BasedPath e₀ ↦ γ 1) :=
      continuous_eval_const (1 : I)
    exact hev.comp ((hp.basedPathHomeomorph e₀).symm.continuous.comp hcast)
  have hpre : quotientMk X x₀ ⁻¹' ((mapOfEq ⟨p, hp.continuous⟩ he₀).range :
      Set (QuasitopologicalFundamentalGroup X x₀)) = liftEnd ⁻¹' φ.source := by
    ext ω
    rw [Set.mem_preimage, Set.mem_preimage]
    have hmem : quotientMk X x₀ ω ∈
        ((mapOfEq ⟨p, hp.continuous⟩ he₀).range : Set (QuasitopologicalFundamentalGroup X x₀)) ↔
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ω)) ∈
          (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ he₀).range := by
      simp only [SetLike.mem_coe, MonoidHom.mem_range]
      constructor
      · rintro ⟨⟨g⟩, hg⟩
        exact ⟨g, by simpa [toFundamentalGroup_quotientMk] using congrArg toFundamentalGroup hg⟩
      · rintro ⟨g, hg⟩
        exact ⟨ofFundamentalGroup g, by ext1; exact hg⟩
    rw [hmem, ← hp.monodromySMul_eq_self_iff_mem_range ⟨e₀, he₀⟩,
      hp.monodromySMul_fromPath_mk, Subtype.ext_iff, IsSemicoveringMap.coe_pathTransport_apply]
    have hlift_eq : hp.liftBasedPath ω ⟨e₀, he₀⟩ 1 = liftEnd ω := rfl
    rw [hlift_eq]
    constructor
    · intro h
      rwa [h]
    · intro hW
      have hp_eq : p (liftEnd ω) = p e₀ := by
        have h' := hp.proj_basedPathHomeomorph_symm_apply e₀
          (BasedPath.ofPath (ω.cast he₀ he₀)) 1
        simpa [liftEnd, he₀] using h'
      have hφ_eq : φ (liftEnd ω) = φ e₀ := by
        have h1 : p = (φ : E → X) := hpφ
        simpa [h1] using hp_eq
      exact φ.injOn hW hφe₀ hφ_eq
  rw [hpre]
  exact φ.open_source.preimage hcont_lift

/-- **Brazas's open subgroup theorem** at the basepoint `p e₀`. -/
theorem isOpen_range_map (hp : IsSemicoveringMap p) (e₀ : E) :
    IsOpen ((map ⟨p, hp.continuous⟩ e₀).range :
      Set (QuasitopologicalFundamentalGroup X (p e₀))) :=
  isOpen_range_mapOfEq hp rfl

/-- For any semicovering map `p : E → X`, the image subgroup `p_*(π₁(E, e₀))` is closed (hence
clopen) in `QuasitopologicalFundamentalGroup X x₀`. -/
theorem isClosed_range_mapOfEq (hp : IsSemicoveringMap p) {e₀ : E} {x₀ : X} (he₀ : p e₀ = x₀) :
    IsClosed ((mapOfEq ⟨p, hp.continuous⟩ he₀).range :
      Set (QuasitopologicalFundamentalGroup X x₀)) := by
  let H := (mapOfEq ⟨p, hp.continuous⟩ he₀).range
  change IsClosed (H : Set (QuasitopologicalFundamentalGroup X x₀))
  rw [← isOpen_compl_iff]
  have hcompl : (H : Set (QuasitopologicalFundamentalGroup X x₀))ᶜ =
      ⋃ g ∈ (H : Set (QuasitopologicalFundamentalGroup X x₀))ᶜ,
        (fun h ↦ g * h) '' (H : Set (QuasitopologicalFundamentalGroup X x₀)) := by
    ext x
    simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_iUnion, Set.mem_image, exists_prop]
    constructor
    · intro hx
      exact ⟨x, hx, 1, H.one_mem, mul_one x⟩
    · rintro ⟨g, hg, h, hh, rfl⟩ hmul
      exact hg ((mul_mem_cancel_right hh).mp hmul)
  rw [hcompl]
  exact isOpen_biUnion fun g _ ↦
    (mulLeftHomeomorph g).isOpenMap _ (isOpen_range_mapOfEq hp he₀)

/-- For any semicovering map `p : E → X`, `p_*(π₁(E, e₀))` is closed (hence clopen) in
`QuasitopologicalFundamentalGroup X (p e₀)`. -/
theorem isClosed_range_map (hp : IsSemicoveringMap p) (e₀ : E) :
    IsClosed ((map ⟨p, hp.continuous⟩ e₀).range :
      Set (QuasitopologicalFundamentalGroup X (p e₀))) :=
  isClosed_range_mapOfEq hp rfl

end
/-! ### Part 4: Concrete Witnesses on `ℝ` -/

section
/-- The quasitopological fundamental group `QuasitopologicalFundamentalGroup ℝ 0` is a
subsingleton. -/
theorem subsingleton_real : Subsingleton (QuasitopologicalFundamentalGroup ℝ 0) := by
  have hcu : ContractibleSpace (Set.univ : Set ℝ) :=
    Convex.contractibleSpace convex_univ Set.univ_nonempty
  have hc : ContractibleSpace ℝ := (Homeomorph.Set.univ ℝ).symm.contractibleSpace
  exact (mulEquivFundamentalGroup ℝ 0).injective.subsingleton

/-- The range of `(id : ℝ → ℝ)` on `QuasitopologicalFundamentalGroup ℝ 0` is open. -/
theorem isOpen_range_map_id_real :
    IsOpen ((mapOfEq (ContinuousMap.id ℝ) (rfl : (0 : ℝ) = 0)).range :
      Set (QuasitopologicalFundamentalGroup ℝ 0)) :=
  isOpen_range_mapOfEq isSemicoveringMap_id_real rfl

/-- The identity singleton `{1}` is open in `QuasitopologicalFundamentalGroup ℝ 0`. -/
theorem isOpen_singleton_one_real :
    IsOpen ({1} : Set (QuasitopologicalFundamentalGroup ℝ 0)) := by
  have h1 : ({1} : Set (QuasitopologicalFundamentalGroup ℝ 0)) =
      (mapOfEq (ContinuousMap.id ℝ) (rfl : (0 : ℝ) = 0)).range := by
    ext g
    have := subsingleton_real
    rw [Set.mem_singleton_iff, SetLike.mem_coe, MonoidHom.mem_range]
    exact ⟨fun _ ↦ ⟨1, Subsingleton.elim _ _⟩, fun _ ↦ Subsingleton.elim g 1⟩
  rw [h1]
  exact isOpen_range_map_id_real

end
end QuasitopologicalFundamentalGroup

end Topology

end PaperLib
