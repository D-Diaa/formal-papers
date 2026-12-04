/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.PointedHomotopySet
public import PaperLib.AlgebraicTopology.Homotopy.SimpleSpace.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Topology.Homotopy.HSpaces
public import TauCeti.Topology.WedgeSum

import PaperLib.AlgebraicTopology.Homotopy.SimpleSpace.FreeHomotopy
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.FundamentalGroup.WedgeSum
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected

/-!
# Nilpotent Group Actions and Nilpotent Topological Spaces

A group `G` acting by group automorphisms `φ : G →* MulAut M` on a group `M` induces a descending
action lower central series `Γ_n(φ) ≤ M` given recursively by `Γ_0(φ) = M` and
`Γ_{n + 1}(φ) = ⟨φ(g)(x) · x⁻¹ | g ∈ G, x ∈ Γ_n(φ)⟩`. Following Bousfield–Kan and
Hilton–Mislin–Roitberg, the action `φ` is *nilpotent* (`PaperLib.Group.IsNilpotentAction φ`) when
`Γ_n(φ) = ⊥` for some `n : ℕ` (equivalently, when `M` admits a finite `G`-invariant central
filtration `M = M_0 ≥ M_1 ≥ ⋯ ≥ M_k = ⊥` with trivial `G`-action on each quotient). A pointed
topological space `(X, x₀)` is *nilpotent* (`PaperLib.TopologicalSpace.IsNilpotentSpace X x₀`)
when `FundamentalGroup X x₀` is a nilpotent group (`Group.IsNilpotent`) and the monodromy action
`TauCeti.fundamentalGroupMulAut (Fin (n + 1)) x₀` of `π₁(X, x₀)` on `π_{n + 1}(X, x₀)` is a
nilpotent action for every `n : ℕ`.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Group.actionLowerCentral`, `PaperLib.Group.IsNilpotentAction`: the action lower
  central series and nilpotency predicate for an automorphism action `φ : G →* MulAut M`.
- `PaperLib.TopologicalSpace.IsNilpotentSpace`: nilpotent topological space predicate at a
  basepoint `x₀`.
- `PaperLib.Group.unitsIntInvAction`: the inversion action of `ℤˣ` on `Multiplicative ℤ`.

## Main results

- `PaperLib.Group.actionLowerCentral_antitone`, `PaperLib.Group.actionLowerCentral_invariant`,
  `PaperLib.Group.actionLowerCentral_conj`, `PaperLib.Group.isNilpotentAction_conj_iff`,
  `PaperLib.Group.IsNilpotent.isNilpotentAction_conj`,
  `PaperLib.Group.isNilpotentAction_iff_exists_series`,
  `PaperLib.Group.isNilpotentAction_toMulAut_iff_exists_series`,
  `PaperLib.Group.isNilpotentAction_of_trivial`, `PaperLib.Group.isNilpotentAction_of_subsingleton`,
  `PaperLib.Group.isNilpotentAction_congr`,
  `PaperLib.Group.isNilpotent_and_isNilpotentAction_of_semidirectProduct`,
  `PaperLib.Group.isNilpotent_semidirectProduct_iff`: core API for nilpotent group actions,
  conjugation and `Subgroup.lowerCentralSeries` bridge, finite `G`-invariant central series
  characterization, equivariant transfer, and semidirect product characterization.
- `PaperLib.TopologicalSpace.fundamentalGroupMulAut_eq_toMulAut`: identification of
  `TauCeti.fundamentalGroupMulAut` with `MulDistribMulAction.toMulAut`.
- `PaperLib.TopologicalSpace.isNilpotentSpace_def`,
  `PaperLib.TopologicalSpace.isNilpotentSpace_iff`,
  `PaperLib.TopologicalSpace.IsNilpotentSpace.isNilpotent_fundamentalGroup`,
  `PaperLib.TopologicalSpace.IsNilpotentSpace.isNilpotentAction`,
  `PaperLib.TopologicalSpace.isNilpotent_fundamentalGroup_iff_isNilpotentAction_piOne`,
  `PaperLib.TopologicalSpace.isNilpotentSpace_iff_forall_succ`,
  `PaperLib.TopologicalSpace.isNilpotentSpace_iff_forall_neZero`,
  `PaperLib.TopologicalSpace.IsNilpotentSpace.isNilpotentAction_of_fintype`,
  `PaperLib.TopologicalSpace.isNilpotentSpace_iff_forall_fintype`,
  `PaperLib.TopologicalSpace.isNilpotentSpace_iff_forall_mulDistribMulAction`: dimension-indexing
  and action characterizations of nilpotent spaces.
- `PaperLib.TopologicalSpace.IsHomotopySimple.isNilpotentSpace`,
  `PaperLib.TopologicalSpace.isNilpotentSpace_of_subsingleton_fundamentalGroup`,
  `PaperLib.TopologicalSpace.isNilpotentSpace_of_simplyConnectedSpace`,
  `PaperLib.HSpace.isNilpotentSpace`, `PaperLib.IsTopologicalGroup.isNilpotentSpace`,
  `PaperLib.IsTopologicalAddGroup.isNilpotentSpace`: structural criteria showing every
  homotopy-simple space, simply connected space, path-connected H-space, and topological group is
  nilpotent.
- `PaperLib.Joined.isNilpotentSpace_iff`,
  `PaperLib.ContinuousMap.IsWeakHomotopyEquivalence.isNilpotentSpace_iff`,
  `PaperLib.Homeomorph.isNilpotentSpace_iff`,
  `PaperLib.ContinuousMap.HomotopyEquiv.isNilpotentSpace_iff`,
  `PaperLib.PointedHomotopyEquiv.isNilpotentSpace_iff`,
  `PaperLib.TopologicalSpace.isNilpotentSpace_iff_of_pointedHomotopyEquiv`: invariance of
  nilpotency under basepoint change along paths, weak homotopy equivalences, homeomorphisms,
  homotopy equivalences, and pointed homotopy equivalences.
- `PaperLib.TopologicalSpace.isNilpotentSpace_real`,
  `PaperLib.TopologicalSpace.isNilpotentSpace_circle`,
  `PaperLib.Group.not_isNilpotentAction_unitsInt_inv`,
  `PaperLib.TopologicalSpace.not_isNilpotentSpace_wedgeSum_circle_fin_two`: `[Nontrivial]` positive
  and negative separation witnesses.

## References

- A. K. Bousfield and D. M. Kan, *Homotopy Limits, Completions and Localizations*, Lecture Notes in
  Mathematics 304, Springer-Verlag, Berlin, 1972, doi:10.1007/978-3-540-38117-4.
- E. Dror, *A generalization of the Whitehead theorem*, Symposium on Algebraic Topology, Lecture
  Notes in Mathematics 249, Springer-Verlag, Berlin, 1971, doi:10.1007/bfb0060891.
- P. Hilton, G. Mislin, and J. Roitberg, *Localization of Nilpotent Groups and Spaces*,
  North-Holland Mathematics Studies 15, North-Holland, 1975, doi:10.1016/s0304-0208(08)x7144-0.
- J. P. May and K. Ponto, *More Concise Algebraic Topology*, University of Chicago Press, 2011,
  doi:10.7208/chicago/9780226511795.001.0001.
-/

public section

open scoped Topology Topology.Homotopy ContinuousMap

namespace PaperLib

/-! ### Nilpotent Group Actions -/

namespace Group

section ActionLowerCentral

variable {G M : Type*} [Group G] [Group M]

/-- The action lower central series `Γ_n(φ) ≤ M` of a group action by automorphisms
`φ : G →* MulAut M`, defined recursively by `Γ_0(φ) = ⊤` and
`Γ_{n + 1}(φ) = Subgroup.closure {φ g x * x⁻¹ | g : G, x ∈ Γ_n(φ)}`. -/
@[expose] def actionLowerCentral (φ : G →* MulAut M) : ℕ → Subgroup M
  | 0 => ⊤
  | n + 1 => Subgroup.closure {y : M | ∃ g : G, ∃ x ∈ actionLowerCentral φ n, φ g x * x⁻¹ = y}

/-- Base step of `Group.actionLowerCentral`. -/
@[simp, grind =]
theorem actionLowerCentral_zero (φ : G →* MulAut M) :
    actionLowerCentral φ 0 = ⊤ :=
  rfl

/-- Recursive step of `Group.actionLowerCentral`. -/
@[simp, grind =]
theorem actionLowerCentral_succ (φ : G →* MulAut M) (n : ℕ) :
    actionLowerCentral φ (n + 1) =
      Subgroup.closure {y : M | ∃ g : G, ∃ x ∈ actionLowerCentral φ n, φ g x * x⁻¹ = y} :=
  rfl

/-- Every displacement `φ g x * x⁻¹` with `x ∈ actionLowerCentral φ n` lies in
`actionLowerCentral φ (n + 1)`. -/
theorem mul_inv_mem_actionLowerCentral_succ (φ : G →* MulAut M) {n : ℕ} (g : G) {x : M}
    (hx : x ∈ actionLowerCentral φ n) :
    φ g x * x⁻¹ ∈ actionLowerCentral φ (n + 1) :=
  Subgroup.subset_closure ⟨g, x, hx, rfl⟩

/-- Every term of `actionLowerCentral φ` is `G`-invariant. -/
theorem actionLowerCentral_invariant (φ : G →* MulAut M) (n : ℕ) (g : G) {x : M}
    (hx : x ∈ actionLowerCentral φ n) :
    φ g x ∈ actionLowerCentral φ n := by
  induction n generalizing x g with
  | zero => exact Subgroup.mem_top _
  | succ n ih =>
    rw [actionLowerCentral_succ] at hx ⊢
    refine Subgroup.closure_induction (p := fun y _ ↦ φ g y ∈ actionLowerCentral φ (n + 1))
      (fun y hy ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_mul]; exact Subgroup.mul_mem _ ha hb)
      (fun a _ ha ↦ by rw [map_inv]; exact Subgroup.inv_mem _ ha) hx
    obtain ⟨h, z, hz, rfl⟩ := hy
    have hrewrite : φ g (φ h z * z⁻¹) =
        φ (g * h * g⁻¹) (φ g z) * (φ g z)⁻¹ := by
      simp [map_mul, map_inv]
    rw [hrewrite]
    exact mul_inv_mem_actionLowerCentral_succ φ (g * h * g⁻¹) (ih g hz)

/-- The action lower central series `actionLowerCentral φ` is antitone. -/
theorem actionLowerCentral_antitone (φ : G →* MulAut M) :
    Antitone (actionLowerCentral φ) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [actionLowerCentral_succ, Subgroup.closure_le]
  rintro y ⟨g, x, hx, rfl⟩
  exact Subgroup.mul_mem _ (actionLowerCentral_invariant φ n g hx) (Subgroup.inv_mem _ hx)

/-- A group action by automorphisms `φ : G →* MulAut M` is nilpotent if its action lower central
series reaches the trivial subgroup `⊥` in finitely many steps. -/
@[expose] def IsNilpotentAction (φ : G →* MulAut M) : Prop :=
  ∃ n : ℕ, actionLowerCentral φ n = ⊥

/-- Explicit definitional unfolding of `Group.IsNilpotentAction`. -/
theorem isNilpotentAction_def (φ : G →* MulAut M) :
    IsNilpotentAction φ = ∃ n : ℕ, actionLowerCentral φ n = ⊥ :=
  rfl

/-- Characterization of `Group.IsNilpotentAction` via the action lower central series. -/
@[grind =]
theorem isNilpotentAction_iff (φ : G →* MulAut M) :
    IsNilpotentAction φ ↔ ∃ n : ℕ, actionLowerCentral φ n = ⊥ :=
  Iff.rfl

/-- An automorphism action `φ : G →* MulAut M` is nilpotent if and only if there exists a finite
descending `G`-invariant central series `⊤ = H 0 ≥ H 1 ≥ ⋯ ≥ H k = ⊥` such that
`φ g x * x⁻¹ ∈ H (i + 1)` for every `g : G` and `x ∈ H i`. -/
theorem isNilpotentAction_iff_exists_series (φ : G →* MulAut M) :
    IsNilpotentAction φ ↔
      ∃ (k : ℕ) (H : ℕ → Subgroup M),
        H 0 = ⊤ ∧ H k = ⊥ ∧ Antitone H ∧
        (∀ i g, ∀ x ∈ H i, φ g x ∈ H i) ∧
        (∀ i g, ∀ x ∈ H i, φ g x * x⁻¹ ∈ H (i + 1)) := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, actionLowerCentral φ, rfl, hk, actionLowerCentral_antitone φ,
      fun i g _ hx ↦ actionLowerCentral_invariant φ i g hx,
      fun _ g _ hx ↦ mul_inv_mem_actionLowerCentral_succ φ g hx⟩
  · rintro ⟨k, H, h0, hk, _, _, hstep⟩
    have hle : ∀ i, actionLowerCentral φ i ≤ H i := by
      intro i
      induction i with
      | zero => rw [actionLowerCentral_zero, h0]
      | succ i ih =>
        rw [actionLowerCentral_succ, Subgroup.closure_le]
        rintro _ ⟨g, x, hx, rfl⟩
        exact hstep i g x (ih hx)
    exact ⟨k, le_bot_iff.1 (hk ▸ hle k)⟩

/-- The trivial automorphism action `φ = 1` is nilpotent (of class at most `1`). -/
theorem isNilpotentAction_of_trivial {φ : G →* MulAut M} (hφ : φ = 1) :
    IsNilpotentAction φ := by
  refine ⟨1, le_bot_iff.1 ?_⟩
  rw [actionLowerCentral_succ, Subgroup.closure_le]
  rintro _ ⟨_, _, -, rfl⟩
  simp [hφ]

/-- Any automorphism action on a subsingleton group `M` is nilpotent. -/
theorem isNilpotentAction_of_subsingleton (φ : G →* MulAut M) [Subsingleton M] :
    IsNilpotentAction φ :=
  ⟨0, Subsingleton.elim _ _⟩

/-- Any automorphism action of a subsingleton group `G` is nilpotent. -/
theorem isNilpotentAction_of_subsingleton_domain (φ : G →* MulAut M) [Subsingleton G] :
    IsNilpotentAction φ := by
  apply isNilpotentAction_of_trivial
  ext g x
  rw [Subsingleton.elim g 1]
  simp

end ActionLowerCentral

section ConjugationAndMulDistrib

/-- For the conjugation action `MulAut.conj : G →* MulAut G`, the action lower central series
coincides with `Subgroup.lowerCentralSeries (⊤ : Subgroup G)`. -/
theorem actionLowerCentral_conj (G : Type*) [Group G] (n : ℕ) :
    actionLowerCentral (MulAut.conj : G →* MulAut G) n =
      (⊤ : Subgroup G).lowerCentralSeries n := by
  induction n with
  | zero => rw [actionLowerCentral_zero, Subgroup.lowerCentralSeries_zero]
  | succ n ih =>
    rw [actionLowerCentral_succ, ih, Subgroup.lowerCentralSeries_succ,
      Subgroup.commutator_comm, Subgroup.commutator_def]
    congr 1
    ext y
    constructor
    · rintro ⟨g, x, hx, rfl⟩
      exact ⟨g, Subgroup.mem_top g, x, hx, rfl⟩
    · rintro ⟨g, -, x, hx, rfl⟩
      exact ⟨g, x, hx, rfl⟩

/-- The conjugation action `MulAut.conj : G →* MulAut G` is nilpotent if and only if `G` is a
nilpotent group. -/
theorem isNilpotentAction_conj_iff (G : Type*) [Group G] :
    IsNilpotentAction (MulAut.conj : G →* MulAut G) ↔ Group.IsNilpotent G := by
  rw [isNilpotentAction_iff, Subgroup.nilpotent_iff_lowerCentralSeries]
  exact exists_congr fun n ↦ by rw [actionLowerCentral_conj]

/-- Every nilpotent group has nilpotent conjugation action on itself. -/
theorem IsNilpotent.isNilpotentAction_conj {G : Type*} [Group G] [Group.IsNilpotent G] :
    IsNilpotentAction (MulAut.conj : G →* MulAut G) :=
  (isNilpotentAction_conj_iff G).2 ‹_›

/-- A distributive multiplicative group action `[MulDistribMulAction G M]` has nilpotent
automorphism representation `MulDistribMulAction.toMulAut G M` if and only if `M` admits a
finite `G`-invariant central series `⊤ = H 0 ≥ H 1 ≥ ⋯ ≥ H k = ⊥` with `g • x * x⁻¹ ∈ H (i + 1)`
for all `g : G` and `x ∈ H i`. -/
theorem isNilpotentAction_toMulAut_iff_exists_series (G M : Type*) [Group G] [Group M]
    [MulDistribMulAction G M] :
    IsNilpotentAction (MulDistribMulAction.toMulAut G M) ↔
      ∃ (k : ℕ) (H : ℕ → Subgroup M),
        H 0 = ⊤ ∧ H k = ⊥ ∧ Antitone H ∧
        (∀ i (g : G), ∀ x ∈ H i, g • x ∈ H i) ∧
        (∀ i (g : G), ∀ x ∈ H i, g • x * x⁻¹ ∈ H (i + 1)) :=
  isNilpotentAction_iff_exists_series (MulDistribMulAction.toMulAut G M)

end ConjugationAndMulDistrib

section ActionTransfer

variable {G₁ G₂ M₁ M₂ : Type*} [Group G₁] [Group G₂] [Group M₁] [Group M₂]

/-- Mapping the action lower central series along equivariant group isomorphisms `eG : G₁ ≃* G₂`
and `eM : M₁ ≃* M₂`. -/
theorem map_actionLowerCentral_of_equiv {φ₁ : G₁ →* MulAut M₁} {φ₂ : G₂ →* MulAut M₂}
    (eG : G₁ ≃* G₂) (eM : M₁ ≃* M₂)
    (heq : ∀ (g : G₁) (x : M₁), eM (φ₁ g x) = φ₂ (eG g) (eM x)) (n : ℕ) :
    (actionLowerCentral φ₁ n).map eM.toMonoidHom = actionLowerCentral φ₂ n := by
  induction n with
  | zero =>
    rw [actionLowerCentral_zero, actionLowerCentral_zero]
    exact Subgroup.map_top_of_surjective _ eM.surjective
  | succ n ih =>
    rw [actionLowerCentral_succ, actionLowerCentral_succ, MonoidHom.map_closure]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨g, x, hx, rfl⟩, rfl⟩
      refine ⟨eG g, eM x, ?_, ?_⟩
      · rw [← ih]
        exact Subgroup.mem_map_of_mem _ hx
      · simp [heq]
    · rintro ⟨g₂, x₂, hx₂, rfl⟩
      rw [← ih] at hx₂
      obtain ⟨x₁, hx₁, rfl⟩ := hx₂
      refine ⟨φ₁ (eG.symm g₂) x₁ * x₁⁻¹, ⟨eG.symm g₂, x₁, hx₁, rfl⟩, ?_⟩
      simp [heq]

/-- Transfer of `Group.IsNilpotentAction` across equivariant group equivalences `G₁ ≃* G₂` and
`M₁ ≃* M₂`. -/
theorem isNilpotentAction_congr {φ₁ : G₁ →* MulAut M₁} {φ₂ : G₂ →* MulAut M₂}
    (eG : G₁ ≃* G₂) (eM : M₁ ≃* M₂)
    (heq : ∀ (g : G₁) (x : M₁), eM (φ₁ g x) = φ₂ (eG g) (eM x)) :
    IsNilpotentAction φ₁ ↔ IsNilpotentAction φ₂ := by
  rw [isNilpotentAction_iff, isNilpotentAction_iff]
  refine exists_congr fun n ↦ ?_
  rw [← map_actionLowerCentral_of_equiv eG eM heq n,
    Subgroup.map_eq_bot_iff_of_injective _ eM.injective]

end ActionTransfer

section Semidirect

/-- If a semidirect product `M ⋊[φ] G` is a nilpotent group, then `G` is a nilpotent group and
the defining action `φ : G →* MulAut M` is nilpotent. -/
theorem isNilpotent_and_isNilpotentAction_of_semidirectProduct {G M : Type*} [Group G] [Group M]
    {φ : G →* MulAut M} (h : Group.IsNilpotent (M ⋊[φ] G)) :
    Group.IsNilpotent G ∧ IsNilpotentAction φ := by
  refine ⟨Group.nilpotent_of_surjective (SemidirectProduct.rightHom : M ⋊[φ] G →* G)
      fun g ↦ ⟨SemidirectProduct.inr g, by simp⟩, ?_⟩
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 h
  have hmem : ∀ k : ℕ, ∀ x ∈ actionLowerCentral φ k,
      (SemidirectProduct.inl x : M ⋊[φ] G) ∈
        (⊤ : Subgroup (M ⋊[φ] G)).lowerCentralSeries k := by
    intro k
    induction k with
    | zero => exact fun x _ ↦ Subgroup.mem_top _
    | succ k ih =>
      intro x hx
      rw [actionLowerCentral_succ] at hx
      refine Subgroup.closure_induction
        (p := fun y _ ↦ (SemidirectProduct.inl y : M ⋊[φ] G) ∈
          (⊤ : Subgroup (M ⋊[φ] G)).lowerCentralSeries (k + 1))
        (fun y hy ↦ ?_) (by simp)
        (fun a b _ _ ha hb ↦ by rw [map_mul]; exact Subgroup.mul_mem _ ha hb)
        (fun a _ ha ↦ by rw [map_inv]; exact Subgroup.inv_mem _ ha) hx
      obtain ⟨g, z, hz, rfl⟩ := hy
      open scoped commutatorElement in
      have hcomm : (SemidirectProduct.inr g : M ⋊[φ] G) * SemidirectProduct.inl z *
          SemidirectProduct.inr g⁻¹ * (SemidirectProduct.inl z)⁻¹ =
          ⁅(SemidirectProduct.inr g : M ⋊[φ] G), SemidirectProduct.inl z⁆ := by
        rw [commutatorElement_def, map_inv]
      open scoped commutatorElement in
      rw [map_mul, map_inv, SemidirectProduct.inl_aut, hcomm, Subgroup.lowerCentralSeries_succ,
        Subgroup.commutator_comm]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (ih z hz)
  refine ⟨n, eq_bot_iff.2 fun x hx ↦
    Subgroup.mem_bot.2 (SemidirectProduct.inl_injective (φ := φ) ?_)⟩
  have hbot := hmem n x hx
  rwa [hn, Subgroup.mem_bot] at hbot

private def quotientAction {G M : Type*} [Group G] [CommGroup M] (φ : G →* MulAut M)
    (N : Subgroup M) (hN : ∀ g : G, N ≤ Subgroup.comap (φ g).toMonoidHom N) :
    G →* MulAut (M ⧸ N) where
  toFun g :=
    { toFun := QuotientGroup.map N N (φ g).toMonoidHom (hN g)
      invFun := QuotientGroup.map N N (φ g⁻¹).toMonoidHom (hN g⁻¹)
      left_inv := fun q ↦ by
        induction q using QuotientGroup.induction_on with
        | H x =>
          change QuotientGroup.mk' N ((φ g⁻¹) ((φ g) x)) = QuotientGroup.mk' N x
          simp
      right_inv := fun q ↦ by
        induction q using QuotientGroup.induction_on with
        | H x =>
          change QuotientGroup.mk' N ((φ g) ((φ g⁻¹) x)) = QuotientGroup.mk' N x
          simp
      map_mul' := fun q₁ q₂ ↦ map_mul _ q₁ q₂ }
  map_one' := MulEquiv.ext fun q ↦ by
    induction q using QuotientGroup.induction_on with
    | H x =>
      change QuotientGroup.mk' N ((φ 1) x) = QuotientGroup.mk' N x
      simp
  map_mul' g₁ g₂ := MulEquiv.ext fun q ↦ by
    induction q using QuotientGroup.induction_on with
    | H x =>
      change QuotientGroup.mk' N ((φ (g₁ * g₂)) x) = QuotientGroup.mk' N (φ g₁ (φ g₂ x))
      simp

private theorem quotientAction_mk {G M : Type*} [Group G] [CommGroup M] (φ : G →* MulAut M)
    (N : Subgroup M) (hN : ∀ g : G, N ≤ Subgroup.comap (φ g).toMonoidHom N) (g : G) (x : M) :
    quotientAction φ N hN g (QuotientGroup.mk' N x) = QuotientGroup.mk' N (φ g x) :=
  rfl

private theorem actionLowerCentral_quotientAction_le {G M : Type*} [Group G] [CommGroup M]
    (φ : G →* MulAut M) (N : Subgroup M)
    (hN : ∀ g : G, N ≤ Subgroup.comap (φ g).toMonoidHom N) (j : ℕ) :
    actionLowerCentral (quotientAction φ N hN) j ≤
      (actionLowerCentral φ j).map (QuotientGroup.mk' N) := by
  induction j with
  | zero =>
    rintro q -
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
    exact ⟨x, Subgroup.mem_top x, rfl⟩
  | succ j ih =>
    rw [actionLowerCentral_succ, Subgroup.closure_le]
    rintro _ ⟨g, z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := ih hz
    refine ⟨φ g x * x⁻¹, mul_inv_mem_actionLowerCentral_succ φ g hx, ?_⟩
    rw [map_mul, map_inv, quotientAction_mk]

private theorem isNilpotent_semidirectProduct_of_actionLowerCentral_eq_bot
    {G : Type*} [Group G] [Group.IsNilpotent G] :
    ∀ (k : ℕ) {M : Type*} [CommGroup M] (φ : G →* MulAut M),
      actionLowerCentral φ k = ⊥ → Group.IsNilpotent (M ⋊[φ] G)
  | 0, M, _, _, h0 => by
    have hsub : Subsingleton M := by
      refine ⟨fun a b ↦ ?_⟩
      have ha : a ∈ (⊥ : Subgroup M) := h0 ▸ Subgroup.mem_top a
      have hb : b ∈ (⊥ : Subgroup M) := h0 ▸ Subgroup.mem_top b
      rw [Subgroup.mem_bot] at ha hb
      rw [ha, hb]
    refine Subgroup.isNilpotent_of_ker_le_center SemidirectProduct.rightHom fun z hz ↦ ?_
    rw [MonoidHom.mem_ker, SemidirectProduct.rightHom_eq_right] at hz
    have hz1 : z = 1 := by
      ext
      · exact Subsingleton.elim _ _
      · exact hz
    rw [hz1]
    exact Subgroup.one_mem _
  | k + 1, M, _, φ, hk1 => by
    let N : Subgroup M := actionLowerCentral φ k
    have hN : ∀ g : G, N ≤ Subgroup.comap (φ g).toMonoidHom N :=
      fun g _ hx ↦ actionLowerCentral_invariant φ k g hx
    let ψ : G →* MulAut (M ⧸ N) := quotientAction φ N hN
    have hψ_bot : actionLowerCentral ψ k = ⊥ := by
      have hle := actionLowerCentral_quotientAction_le φ N hN k
      have hker : N.map (QuotientGroup.mk' N) = ⊥ := by
        rw [eq_bot_iff]
        rintro _ ⟨x, hx, rfl⟩
        rw [Subgroup.mem_bot]
        exact (QuotientGroup.eq_one_iff x).2 hx
      exact le_bot_iff.1 (hker ▸ hle)
    have : Group.IsNilpotent ((M ⧸ N) ⋊[ψ] G) :=
      isNilpotent_semidirectProduct_of_actionLowerCentral_eq_bot k ψ hψ_bot
    let f : M ⋊[φ] G →* (M ⧸ N) ⋊[ψ] G :=
      SemidirectProduct.map (QuotientGroup.mk' N) (MonoidHom.id G) fun g ↦
        MonoidHom.ext fun x ↦ (quotientAction_mk φ N hN g x).symm
    refine Subgroup.isNilpotent_of_ker_le_center f fun z hz ↦ ?_
    rw [MonoidHom.mem_ker] at hz
    have hleft : z.left ∈ N := by
      have hl := congrArg SemidirectProduct.left hz
      simpa [f, QuotientGroup.eq_one_iff] using hl
    have hright : z.right = 1 := by
      have hr := congrArg SemidirectProduct.right hz
      simpa [f] using hr
    rw [Subgroup.mem_center_iff]
    intro y
    ext
    · simp only [SemidirectProduct.mul_left, hright, map_one, MulAut.one_apply]
      have hfix : φ y.right z.left = z.left := by
        have hstep := mul_inv_mem_actionLowerCentral_succ φ y.right hleft
        rw [hk1, Subgroup.mem_bot, mul_inv_eq_one] at hstep
        exact hstep
      rw [hfix, mul_comm]
    · simp [hright]

/-- For a commutative normal subgroup `M`, the semidirect product `M ⋊[φ] G` is nilpotent if and
only if `G` is nilpotent and the action `φ : G →* MulAut M` is nilpotent. -/
theorem isNilpotent_semidirectProduct_iff {G M : Type*} [Group G] [CommGroup M]
    (φ : G →* MulAut M) :
    Group.IsNilpotent (M ⋊[φ] G) ↔ Group.IsNilpotent G ∧ IsNilpotentAction φ := by
  refine ⟨isNilpotent_and_isNilpotentAction_of_semidirectProduct, ?_⟩
  rintro ⟨hG, k, hk⟩
  exact isNilpotent_semidirectProduct_of_actionLowerCentral_eq_bot k φ hk

end Semidirect

end Group

/-! ### Nilpotent Topological Spaces -/

section ReindexHelpers

variable {M N X : Type*} [TopologicalSpace X] {x y : X}

private noncomputable def genLoopCongrHomotopyAlong (e : M ≃ N) {γ : Path x y}
    {f : Ω^ M X x} {g : Ω^ M X y} (h : TauCeti.GenLoop.HomotopyAlong γ f g) :
    TauCeti.GenLoop.HomotopyAlong γ (GenLoop.congr x e f) (GenLoop.congr y e g) where
  toContinuousMap := ⟨fun tz ↦ h (tz.1, fun m ↦ tz.2 (e m)),
    h.toHomotopy.continuous.comp (continuous_fst.prodMk
      (continuous_pi fun m ↦ (continuous_apply (e m)).comp continuous_snd))⟩
  map_zero_left z := h.map_zero_left fun m ↦ z (e m)
  map_one_left z := h.map_one_left fun m ↦ z (e m)
  map_boundary t z hz := by
    obtain ⟨n, hn⟩ := hz
    exact h.map_boundary t (fun m ↦ z (e m)) ⟨e.symm n, by simpa using hn⟩

private theorem congrEquiv_homotopyGroupTransport [Fintype M] [Fintype N]
    (e : M ≃ N) (γ : Path x y) (a : HomotopyGroup M X x) :
    HomotopyGroup.congrEquiv e (TauCeti.homotopyGroupTransport γ a) =
      TauCeti.homotopyGroupTransport γ (HomotopyGroup.congrEquiv e a) := by
  induction a using Quotient.inductionOn with
  | h f =>
    rw [TauCeti.homotopyGroupTransport_mk, HomotopyGroup.congrEquiv_mk,
      HomotopyGroup.congrEquiv_mk, TauCeti.homotopyGroupTransport_mk]
    exact Quotient.sound
      (genLoopCongrHomotopyAlong e (TauCeti.GenLoop.collarHomotopyAlong γ f)).homotopic_transport

private theorem congrEquiv_smul [Fintype M] [Fintype N]
    (e : M ≃ N) (γ : FundamentalGroup X x) (a : HomotopyGroup M X x) :
    HomotopyGroup.congrEquiv e (γ • a) = γ • HomotopyGroup.congrEquiv e a := by
  obtain ⟨q⟩ := γ
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  have hpM : (CategoryTheory.End.of (Path.Homotopic.Quotient.mk p) : FundamentalGroup X x) • a =
      TauCeti.homotopyGroupTransport p a :=
    TauCeti.fundamentalGroup_smul_mk p a
  have hpN : (CategoryTheory.End.of (Path.Homotopic.Quotient.mk p) : FundamentalGroup X x) •
      HomotopyGroup.congrEquiv e a =
      TauCeti.homotopyGroupTransport p (HomotopyGroup.congrEquiv e a) :=
    TauCeti.fundamentalGroup_smul_mk p (HomotopyGroup.congrEquiv e a)
  rw [hpM, hpN, congrEquiv_homotopyGroupTransport]

end ReindexHelpers

namespace TopologicalSpace

/-- A topological space `X` is nilpotent at a basepoint `x₀ : X` if `FundamentalGroup X x₀` is a
nilpotent group and the monodromy action `TauCeti.fundamentalGroupMulAut (Fin (n + 1)) x₀` of
`π₁(X, x₀)` on every positive-dimensional homotopy group `π_{n + 1}(X, x₀)` is a nilpotent
action. -/
@[expose] def IsNilpotentSpace (X : Type*) [TopologicalSpace X] (x₀ : X) : Prop :=
  Group.IsNilpotent (FundamentalGroup X x₀) ∧
    ∀ n : ℕ, Group.IsNilpotentAction (TauCeti.fundamentalGroupMulAut (Fin (n + 1)) x₀)

/-- The monodromy automorphism homomorphism `TauCeti.fundamentalGroupMulAut N x₀` coincides with
`MulDistribMulAction.toMulAut` for the canonical `MulDistribMulAction` of `FundamentalGroup X x₀`
on `HomotopyGroup N X x₀`. -/
theorem fundamentalGroupMulAut_eq_toMulAut {X : Type*} [TopologicalSpace X] (N : Type*)
    [Fintype N] [Nonempty N] [DecidableEq N] (x₀ : X) :
    TauCeti.fundamentalGroupMulAut N x₀ =
      MulDistribMulAction.toMulAut (FundamentalGroup X x₀) (HomotopyGroup N X x₀) := by
  ext γ a
  rw [TauCeti.fundamentalGroupMulAut_apply]
  rfl

section NilpotentSpaceDef

variable {X : Type*} [TopologicalSpace X]

/-- Explicit definitional unfolding of `TopologicalSpace.IsNilpotentSpace`. -/
theorem isNilpotentSpace_def (x₀ : X) :
    IsNilpotentSpace X x₀ =
      (Group.IsNilpotent (FundamentalGroup X x₀) ∧
        ∀ n : ℕ, Group.IsNilpotentAction (TauCeti.fundamentalGroupMulAut (Fin (n + 1)) x₀)) :=
  rfl

/-- Componentwise characterization of `TopologicalSpace.IsNilpotentSpace`. -/
@[grind =]
theorem isNilpotentSpace_iff {x₀ : X} :
    IsNilpotentSpace X x₀ ↔
      Group.IsNilpotent (FundamentalGroup X x₀) ∧
        ∀ n : ℕ, Group.IsNilpotentAction (TauCeti.fundamentalGroupMulAut (Fin (n + 1)) x₀) :=
  Iff.rfl

/-- The fundamental group of a nilpotent space at `x₀` is a nilpotent group. -/
theorem IsNilpotentSpace.isNilpotent_fundamentalGroup {x₀ : X} (h : IsNilpotentSpace X x₀) :
    Group.IsNilpotent (FundamentalGroup X x₀) :=
  h.1

/-- On a nilpotent space at `x₀`, `π₁(X, x₀)` acts nilpotently on `π_{n + 1}(X, x₀)` for every
`n : ℕ`. -/
theorem IsNilpotentSpace.isNilpotentAction {x₀ : X} (h : IsNilpotentSpace X x₀) (n : ℕ) :
    Group.IsNilpotentAction (TauCeti.fundamentalGroupMulAut (Fin (n + 1)) x₀) :=
  h.2 n

/-- `FundamentalGroup X x₀` is a nilpotent group if and only if its monodromy action
`TauCeti.fundamentalGroupMulAut (Fin 1) x₀` on `π_ 1 X x₀` is nilpotent. -/
theorem isNilpotent_fundamentalGroup_iff_isNilpotentAction_piOne (x₀ : X) :
    Group.IsNilpotent (FundamentalGroup X x₀) ↔
      Group.IsNilpotentAction (TauCeti.fundamentalGroupMulAut (Fin 1) x₀) := by
  let e : π_ 1 X x₀ ≃* FundamentalGroup X x₀ := HomotopyGroup.pi1MulEquivFundamentalGroup
  have hcongr : Group.IsNilpotentAction (TauCeti.fundamentalGroupMulAut (Fin 1) x₀) ↔
      Group.IsNilpotentAction
        (MulAut.conj : FundamentalGroup X x₀ →* MulAut (FundamentalGroup X x₀)) :=
    Group.isNilpotentAction_congr (MulEquiv.refl (FundamentalGroup X x₀)) e fun γ a ↦ by
      have h1 := DFunLike.congr_fun (TauCeti.congr_fundamentalGroupMulAut_piOne x₀) γ
      have h2 := DFunLike.congr_fun h1 (e a)
      dsimp only [e] at h2 ⊢
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.congr_apply,
        MulEquiv.trans_apply, MulEquiv.symm_apply_apply, MulEquiv.refl_apply] using h2
  exact (Group.isNilpotentAction_conj_iff (FundamentalGroup X x₀)).symm.trans hcongr.symm

/-- A space `X` is nilpotent at `x₀` if and only if the monodromy action
`TauCeti.fundamentalGroupMulAut (Fin (n + 1)) x₀` is nilpotent for every `n : ℕ`. -/
theorem isNilpotentSpace_iff_forall_succ (x₀ : X) :
    IsNilpotentSpace X x₀ ↔
      ∀ n : ℕ, Group.IsNilpotentAction (TauCeti.fundamentalGroupMulAut (Fin (n + 1)) x₀) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨(isNilpotent_fundamentalGroup_iff_isNilpotentAction_piOne x₀).2 (h 0), h⟩⟩

/-- A space `X` is nilpotent at `x₀` if and only if the monodromy action
`TauCeti.fundamentalGroupMulAut (Fin n) x₀` is nilpotent for every nonzero dimension `n : ℕ`. -/
theorem isNilpotentSpace_iff_forall_neZero (x₀ : X) :
    IsNilpotentSpace X x₀ ↔
      ∀ (n : ℕ) [NeZero n],
        Group.IsNilpotentAction (TauCeti.fundamentalGroupMulAut (Fin n) x₀) := by
  rw [isNilpotentSpace_iff_forall_succ]
  refine ⟨fun h n _ ↦ ?_, fun h n ↦ h (n + 1)⟩
  rcases n with _ | n
  · exact absurd rfl (NeZero.ne 0)
  · exact h n

/-- On a nilpotent space at `x₀`, the monodromy action `TauCeti.fundamentalGroupMulAut N x₀` is
nilpotent for every nonempty finite index type `N`. -/
theorem IsNilpotentSpace.isNilpotentAction_of_fintype {x₀ : X} (h : IsNilpotentSpace X x₀)
    (N : Type*) [Fintype N] [Nonempty N] [DecidableEq N] :
    Group.IsNilpotentAction (TauCeti.fundamentalGroupMulAut N x₀) := by
  have : NeZero (Fintype.card N) := ⟨Fintype.card_ne_zero⟩
  let e : Fin (Fintype.card N) ≃ N := (Fintype.equivFin N).symm
  refine (Group.isNilpotentAction_congr (MulEquiv.refl (FundamentalGroup X x₀))
    (HomotopyGroup.congrMulEquiv e) fun γ a ↦ ?_).1
    ((isNilpotentSpace_iff_forall_neZero x₀).1 h (Fintype.card N))
  rw [TauCeti.fundamentalGroupMulAut_apply, TauCeti.fundamentalGroupMulAut_apply,
    HomotopyGroup.congrMulEquiv_apply, HomotopyGroup.congrMulEquiv_apply]
  exact congrEquiv_smul e γ a

universe v in
/-- A space `X` is nilpotent at `x₀` if and only if the monodromy action
`TauCeti.fundamentalGroupMulAut N x₀` is nilpotent for every nonempty finite type `N : Type v`. -/
theorem isNilpotentSpace_iff_forall_fintype (x₀ : X) :
    IsNilpotentSpace X x₀ ↔
      ∀ (N : Type v) [Fintype N] [Nonempty N] [DecidableEq N],
        Group.IsNilpotentAction (TauCeti.fundamentalGroupMulAut N x₀) := by
  refine ⟨fun h N _ _ _ ↦ h.isNilpotentAction_of_fintype N, fun h ↦
    (isNilpotentSpace_iff_forall_succ x₀).2 fun n ↦ ?_⟩
  let e : ULift.{v} (Fin (n + 1)) ≃ Fin (n + 1) := Equiv.ulift
  refine (Group.isNilpotentAction_congr (MulEquiv.refl (FundamentalGroup X x₀))
    (HomotopyGroup.congrMulEquiv e) fun γ a ↦ ?_).1 (h (ULift.{v} (Fin (n + 1))))
  rw [TauCeti.fundamentalGroupMulAut_apply, TauCeti.fundamentalGroupMulAut_apply,
    HomotopyGroup.congrMulEquiv_apply, HomotopyGroup.congrMulEquiv_apply]
  exact congrEquiv_smul e γ a

/-- A space `X` is nilpotent at `x₀` if and only if the canonical `MulDistribMulAction` of
`FundamentalGroup X x₀` on `π_ (n + 1) X x₀` is nilpotent for every `n : ℕ`. -/
theorem isNilpotentSpace_iff_forall_mulDistribMulAction (x₀ : X) :
    IsNilpotentSpace X x₀ ↔
      ∀ n : ℕ, Group.IsNilpotentAction
        (MulDistribMulAction.toMulAut (FundamentalGroup X x₀) (π_ (n + 1) X x₀)) := by
  rw [isNilpotentSpace_iff_forall_succ]
  exact forall_congr' fun n ↦ by rw [fundamentalGroupMulAut_eq_toMulAut]

end NilpotentSpaceDef

/-! ### Structural Criteria for Nilpotent Spaces -/

section Structural

variable {X : Type*} [TopologicalSpace X]

/-- Every homotopy-simple space is nilpotent at every basepoint `x₀ : X`. -/
theorem IsHomotopySimple.isNilpotentSpace (h : _root_.TopologicalSpace.IsHomotopySimple X)
    (x₀ : X) :
    IsNilpotentSpace X x₀ := by
  rw [isNilpotentSpace_iff]
  refine ⟨?_, fun n ↦ Group.isNilpotentAction_of_trivial ?_⟩
  · let _ : CommGroup (FundamentalGroup X x₀) :=
      _root_.TopologicalSpace.commGroupFundamentalGroupOfIsNSimpleAtOne (h 1 x₀)
    infer_instance
  · exact _root_.TopologicalSpace.isNSimpleAt_iff_fundamentalGroupMulAut_eq_one.1 (h (n + 1) x₀)

/-- Any space with subsingleton fundamental group at `x₀` is nilpotent at `x₀`. -/
theorem isNilpotentSpace_of_subsingleton_fundamentalGroup {x₀ : X}
    [Subsingleton (FundamentalGroup X x₀)] :
    IsNilpotentSpace X x₀ :=
  ⟨inferInstance, fun _ ↦ Group.isNilpotentAction_of_subsingleton_domain _⟩

/-- Every simply connected space is nilpotent at every basepoint `x₀ : X`. -/
theorem isNilpotentSpace_of_simplyConnectedSpace [SimplyConnectedSpace X] (x₀ : X) :
    IsNilpotentSpace X x₀ :=
  isNilpotentSpace_of_subsingleton_fundamentalGroup

end Structural

end TopologicalSpace

/-- Every path-connected topological H-space is nilpotent at every basepoint. -/
theorem HSpace.isNilpotentSpace {X : Type*} [TopologicalSpace X] [HSpace X]
    [PathConnectedSpace X] (x₀ : X) :
    TopologicalSpace.IsNilpotentSpace X x₀ :=
  TopologicalSpace.IsHomotopySimple.isNilpotentSpace HSpace.isHomotopySimple x₀

/-- Every topological group is nilpotent at every basepoint. -/
@[to_additive IsTopologicalAddGroup.isNilpotentSpace
  /-- Every topological additive group is nilpotent at every basepoint. -/]
theorem IsTopologicalGroup.isNilpotentSpace {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] (g : G) :
    TopologicalSpace.IsNilpotentSpace G g :=
  TopologicalSpace.IsHomotopySimple.isNilpotentSpace IsTopologicalGroup.isHomotopySimple g

/-! ### Basepoint-Change and Homotopy Invariance -/

section Invariance

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem homotopyGroupMulEquivOfPath_smul {n : ℕ} {x₀ x₁ : X} (p : Path x₀ x₁)
    (γ : FundamentalGroup X x₀) (a : π_ (n + 1) X x₀) :
    TauCeti.homotopyGroupMulEquivOfPath p (γ • a) =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath p γ) •
        TauCeti.homotopyGroupMulEquivOfPath p a := by
  obtain ⟨q⟩ := γ
  obtain ⟨ℓ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  have hact : (FundamentalGroup.fundamentalGroupMulEquivOfPath p
      (FundamentalGroup.fromPath (.mk ℓ))) =
      FundamentalGroup.fromPath (.mk (p.symm.trans (ℓ.trans p))) := by
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
    simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
  rw [hact, TauCeti.homotopyGroupMulEquivOfPath_apply, TauCeti.homotopyGroupMulEquivOfPath_apply,
    TauCeti.fundamentalGroup_smul_mk, TauCeti.fundamentalGroup_smul_mk,
    TauCeti.homotopyGroupTransport_trans, TauCeti.homotopyGroupTransport_trans,
    Function.comp_apply, Function.comp_apply]
  have hcancel : TauCeti.homotopyGroupTransport (N := Fin (n + 1)) p.symm
      (TauCeti.homotopyGroupTransport p a) = a := by
    have := congrFun (TauCeti.homotopyGroupTransport_trans (N := Fin (n + 1)) p p.symm) a
    rw [TauCeti.homotopyGroupTransport_congr (Path.Homotopic.trans_symm p),
      TauCeti.homotopyGroupTransport_refl, id_eq] at this
    exact this.symm
  rw [hcancel]

/-- Basepoint change along a path `Joined x₀ x₁` preserves and reflects `IsNilpotentSpace`. -/
theorem Joined.isNilpotentSpace_iff {x₀ x₁ : X} (h : Joined x₀ x₁) :
    TopologicalSpace.IsNilpotentSpace X x₀ ↔ TopologicalSpace.IsNilpotentSpace X x₁ := by
  obtain ⟨p⟩ := h
  rw [TopologicalSpace.isNilpotentSpace_iff, TopologicalSpace.isNilpotentSpace_iff]
  refine and_congr (Group.isNilpotent_congr (FundamentalGroup.fundamentalGroupMulEquivOfPath p))
    (forall_congr' fun n ↦ ?_)
  exact Group.isNilpotentAction_congr (FundamentalGroup.fundamentalGroupMulEquivOfPath p)
    (TauCeti.homotopyGroupMulEquivOfPath p) fun γ a ↦ by
      rw [TauCeti.fundamentalGroupMulAut_apply, TauCeti.fundamentalGroupMulAut_apply]
      exact homotopyGroupMulEquivOfPath_smul p γ a

/-- Weak homotopy equivalences preserve and reflect `IsNilpotentSpace` at corresponding
basepoints. -/
theorem ContinuousMap.IsWeakHomotopyEquivalence.isNilpotentSpace_iff {f : C(X, Y)}
    (hf : f.IsWeakHomotopyEquivalence) (x₀ : X) :
    TopologicalSpace.IsNilpotentSpace X x₀ ↔ TopologicalSpace.IsNilpotentSpace Y (f x₀) := by
  have hbij_pi1 : Function.Bijective (FundamentalGroup.map f x₀) := by
    simpa using hf.mapOfEq_bijective (x := x₀) (y := f x₀) rfl
  let e1 : FundamentalGroup X x₀ ≃* FundamentalGroup Y (f x₀) :=
    MulEquiv.ofBijective (FundamentalGroup.map f x₀) hbij_pi1
  rw [TopologicalSpace.isNilpotentSpace_iff, TopologicalSpace.isNilpotentSpace_iff]
  refine and_congr (Group.isNilpotent_congr e1) (forall_congr' fun n ↦ ?_)
  let en : π_ (n + 1) X x₀ ≃* π_ (n + 1) Y (f x₀) :=
    MulEquiv.ofBijective (HomotopyGroup.mapHom f rfl) (hf.map_bijective (Fin (n + 1)) x₀)
  exact Group.isNilpotentAction_congr e1 en fun γ a ↦ by
    rw [TauCeti.fundamentalGroupMulAut_apply, TauCeti.fundamentalGroupMulAut_apply]
    exact TauCeti.map_fundamentalGroup_smul f γ a

/-- Homeomorphisms preserve and reflect `IsNilpotentSpace` at corresponding basepoints. -/
theorem Homeomorph.isNilpotentSpace_iff (e : X ≃ₜ Y) (x₀ : X) :
    TopologicalSpace.IsNilpotentSpace X x₀ ↔ TopologicalSpace.IsNilpotentSpace Y (e x₀) :=
  ContinuousMap.IsWeakHomotopyEquivalence.isNilpotentSpace_iff
    e.toHomotopyEquiv.isWeakHomotopyEquivalence x₀

/-- Homotopy equivalences preserve and reflect `IsNilpotentSpace` at corresponding basepoints. -/
theorem ContinuousMap.HomotopyEquiv.isNilpotentSpace_iff (e : X ≃ₕ Y) (x₀ : X) :
    TopologicalSpace.IsNilpotentSpace X x₀ ↔ TopologicalSpace.IsNilpotentSpace Y (e x₀) :=
  ContinuousMap.IsWeakHomotopyEquivalence.isNilpotentSpace_iff e.isWeakHomotopyEquivalence x₀

/-- Pointed homotopy equivalences preserve and reflect `IsNilpotentSpace`. -/
theorem PointedHomotopyEquiv.isNilpotentSpace_iff {x₀ : X} {y₀ : Y}
    (e : TauCeti.PointedHomotopyEquiv X x₀ Y y₀) :
    TopologicalSpace.IsNilpotentSpace X x₀ ↔ TopologicalSpace.IsNilpotentSpace Y y₀ := by
  let hEq : X ≃ₕ Y :=
    { toFun := e.toFun
      invFun := e.invFun
      left_inv := e.left_inv.map fun H ↦ H.toHomotopy
      right_inv := e.right_inv.map fun H ↦ H.toHomotopy }
  have hiff := ContinuousMap.IsWeakHomotopyEquivalence.isNilpotentSpace_iff
    hEq.isWeakHomotopyEquivalence x₀
  simpa only [hEq, e.map_basepoint_toFun] using hiff

/-- Pointed homotopy equivalences preserve and reflect `TopologicalSpace.IsNilpotentSpace`. -/
theorem TopologicalSpace.isNilpotentSpace_iff_of_pointedHomotopyEquiv {x₀ : X} {y₀ : Y}
    (e : TauCeti.PointedHomotopyEquiv X x₀ Y y₀) :
    TopologicalSpace.IsNilpotentSpace X x₀ ↔ TopologicalSpace.IsNilpotentSpace Y y₀ :=
  PointedHomotopyEquiv.isNilpotentSpace_iff e

end Invariance

/-! ### `[Nontrivial]` Positive and Negative Separation Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: `ℝ` is nilpotent at `0` (in fact simply connected). -/
theorem TopologicalSpace.isNilpotentSpace_real :
    Nontrivial ℝ ∧ TopologicalSpace.IsNilpotentSpace ℝ 0 :=
  ⟨inferInstance, IsTopologicalAddGroup.isNilpotentSpace (0 : ℝ)⟩

/-- Positive `[Nontrivial]` non-simply-connected witness: `Circle` is nilpotent at `1` while not
simply connected. -/
theorem TopologicalSpace.isNilpotentSpace_circle :
    Nontrivial Circle ∧ TopologicalSpace.IsNilpotentSpace Circle 1 ∧
      ¬ SimplyConnectedSpace Circle :=
  ⟨⟨1, -1, (Circle.neg_ne_self 1).symm⟩, IsTopologicalGroup.isNilpotentSpace (1 : Circle),
    Circle.not_simplyConnectedSpace⟩

/-- The inversion automorphism action of `ℤˣ` on `Multiplicative ℤ`: `+1` acts as the identity and
`-1` acts by inversion. -/
@[expose] def Group.unitsIntInvAction : ℤˣ →* MulAut (Multiplicative ℤ) where
  toFun u :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((u : ℤ) * Multiplicative.toAdd x)
      invFun := fun x ↦ Multiplicative.ofAdd ((u : ℤ) * Multiplicative.toAdd x)
      left_inv := fun x ↦ by
        rcases Int.units_eq_one_or u with rfl | rfl <;> simp
      right_inv := fun x ↦ by
        rcases Int.units_eq_one_or u with rfl | rfl <;> simp
      map_mul' := fun x y ↦ by
        simp [mul_add] }
  map_one' := by
    ext x
    simp
  map_mul' u v := by
    ext x
    simp [mul_assoc]

/-- Evaluation of `Group.unitsIntInvAction` on a unit `u : ℤˣ` and `x : Multiplicative ℤ`. -/
@[simp, grind =]
theorem Group.unitsIntInvAction_apply (u : ℤˣ) (x : Multiplicative ℤ) :
    Group.unitsIntInvAction u x = Multiplicative.ofAdd ((u : ℤ) * Multiplicative.toAdd x) :=
  rfl

/-- Negative `[Nontrivial]` witness for group actions: the inversion action of `ℤˣ` on
`Multiplicative ℤ` is not nilpotent because `actionLowerCentral` contains `(-2)^n` at step `n`. -/
theorem Group.not_isNilpotentAction_unitsInt_inv :
    Nontrivial (Multiplicative ℤ) ∧ ¬ Group.IsNilpotentAction Group.unitsIntInvAction := by
  refine ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1,
      fun h ↦ zero_ne_one (Multiplicative.ofAdd.injective h)⟩, ?_⟩
  rintro ⟨n, hn⟩
  have hmem : ∀ k : ℕ, Multiplicative.ofAdd ((-2 : ℤ) ^ k) ∈
      Group.actionLowerCentral Group.unitsIntInvAction k := by
    intro k
    induction k with
    | zero => exact Subgroup.mem_top _
    | succ k ih =>
      have hstep := Group.mul_inv_mem_actionLowerCentral_succ Group.unitsIntInvAction
        (-1 : ℤˣ) ih
      have heq : Group.unitsIntInvAction (-1 : ℤˣ) (Multiplicative.ofAdd ((-2 : ℤ) ^ k)) *
          (Multiplicative.ofAdd ((-2 : ℤ) ^ k))⁻¹ =
          Multiplicative.ofAdd ((-2 : ℤ) ^ (k + 1)) := by
        rw [Group.unitsIntInvAction_apply, Units.val_neg, Units.val_one, toAdd_ofAdd, ← ofAdd_neg,
          ← ofAdd_add]
        congr 1
        ring
      rwa [heq] at hstep
  have hbot := hmem n
  rw [hn, Subgroup.mem_bot] at hbot
  have hzero : (-2 : ℤ) ^ n = 0 := by
    simpa using congrArg Multiplicative.toAdd hbot
  exact pow_ne_zero n (by norm_num : (-2 : ℤ) ≠ 0) hzero

private theorem not_isNilpotent_freeGroup_fin_two : ¬ Group.IsNilpotent (FreeGroup (Fin 2)) := by
  intro hnil
  let φ : Fin 2 → Equiv.Perm (Fin 3) :=
    fun i ↦ if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2
  have hsurj : Function.Surjective (FreeGroup.lift φ) := by
    intro σ
    change σ ∈ (FreeGroup.lift φ).range
    have h01 : Equiv.swap (0 : Fin 3) 1 ∈ (FreeGroup.lift φ).range :=
      ⟨FreeGroup.of 0, by simp [φ]⟩
    have h12 : Equiv.swap (1 : Fin 3) 2 ∈ (FreeGroup.lift φ).range :=
      ⟨FreeGroup.of 1, by simp [φ]⟩
    have hmem_all : ∀ π : Equiv.Perm (Fin 3),
        π = 1 ∨ π = Equiv.swap 0 1 ∨ π = Equiv.swap 1 2 ∨
        π = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 ∨
        π = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ π = Equiv.swap 1 2 * Equiv.swap 0 1 := by
      decide
    rcases hmem_all σ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact h01
    · exact h12
    · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h01 h12) h01
    · exact Subgroup.mul_mem _ h01 h12
    · exact Subgroup.mul_mem _ h12 h01
  have hnilS3 : Group.IsNilpotent (Equiv.Perm (Fin 3)) :=
    Group.nilpotent_of_surjective (FreeGroup.lift φ) hsurj
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 hnilS3
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hc_mem : ∀ k : ℕ, c ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup (Equiv.Perm (Fin 3))) k := by
    intro k
    induction k with
    | zero => exact Subgroup.mem_top _
    | succ k ih =>
      have hmem : c * a * c⁻¹ * a⁻¹ ∈
          Subgroup.lowerCentralSeries (⊤ : Subgroup (Equiv.Perm (Fin 3))) (k + 1) := by
        rw [Subgroup.lowerCentralSeries_succ]
        simpa only [commutatorElement_def] using
          Subgroup.commutator_mem_commutator ih (Subgroup.mem_top a)
      have hcomm : c * a * c⁻¹ * a⁻¹ = c⁻¹ := by decide
      rw [hcomm] at hmem
      exact inv_inv c ▸ Subgroup.inv_mem _ hmem
  have hc_bot := hc_mem n
  rw [hn, Subgroup.mem_bot] at hc_bot
  exact (by decide : c ≠ 1) hc_bot

/-- Negative `[Nontrivial]` witness for topological spaces: the figure-eight wedge sum
`S¹ ∨ S¹` is not nilpotent at its wedge basepoint because its fundamental group `FreeGroup (Fin 2)`
surjects onto the non-nilpotent group `Equiv.Perm (Fin 3)`. -/
theorem TopologicalSpace.not_isNilpotentSpace_wedgeSum_circle_fin_two :
    Nontrivial (TauCeti.WedgeSum fun _ : Fin 2 ↦ (1 : Circle)) ∧
      ¬ TopologicalSpace.IsNilpotentSpace
        (TauCeti.WedgeSum fun _ : Fin 2 ↦ (1 : Circle)) (TauCeti.WedgeSum.base _) := by
  refine ⟨TauCeti.nontrivial_wedgeSum_circle_fin_two, fun hnil ↦ ?_⟩
  have hfg : Group.IsNilpotent (FreeGroup (Fin 2)) :=
    (Group.isNilpotent_congr (TauCeti.WedgeSum.circleFundamentalGroupMulEquiv (Fin 2))).1
      hnil.isNilpotent_fundamentalGroup
  exact not_isNilpotent_freeGroup_fin_two hfg

end Witnesses

end PaperLib
