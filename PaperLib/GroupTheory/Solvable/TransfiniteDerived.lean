/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Nilpotent.TransfiniteCentral
public import Mathlib.GroupTheory.IsPerfect

import Mathlib.SetTheory.Ordinal.FixedPointApproximants

/-!
# Transfinite Derived Series, the Perfect Core, and Transfinitely Solvable Groups

This module develops the `Ordinal`-indexed transfinite derived series `Subgroup.transfiniteDerived`
of a subgroup (and of a group via `⊤`), compares it termwise with the transfinite lower central
series `Subgroup.transfiniteLowerCentral`, constructs the perfect core `Group.perfectCore` as the
join of all perfect subgroups and identifies it as the terminal stabilization limit of the
transfinite derived series, defines transfinitely solvable (hypoabelian) groups
`Group.IsTransfinitelySolvable`, and establishes concrete nontrivial examples separating
solvability, transfinite nilpotence, and transfinite solvability. All definitions and results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Subgroup.transfiniteDerived`: the `Ordinal`-indexed transfinite derived series `δ_α(H)` of a
  subgroup `H ≤ G`.
* `Group.perfectCore`: the perfect core (unique largest perfect subgroup) of a group `G`.
* `Group.IsTransfinitelySolvable`: typeclass for transfinitely solvable (hypoabelian, Kurosh $SI^*$)
  groups.

## Main results

* `Subgroup.transfiniteDerived_zero`, `Subgroup.transfiniteDerived_add_one`,
  `Subgroup.transfiniteDerived_succ`, `Subgroup.transfiniteDerived_limit`,
  `Subgroup.transfiniteDerived_natCast`, `Subgroup.top_transfiniteDerived_natCast`,
  `Subgroup.transfiniteDerived_omega0`, `Subgroup.top_transfiniteDerived_omega0`: ordinal
  recursion, finite-ordinal identification with `Subgroup.derivedSeries`, and `ω₀`-limit formulas.
* `Subgroup.transfiniteDerived_normal`, `Subgroup.transfiniteDerived_characteristic`,
  `Subgroup.transfiniteDerived_antitone`, `Subgroup.transfiniteDerived_mono`,
  `Subgroup.map_transfiniteDerived_le`, `Subgroup.map_transfiniteDerived_mulEquiv`,
  `Subgroup.comap_transfiniteDerived_mulEquiv`,
  `Subgroup.transfiniteDerived_eq_of_le_of_add_one_eq`,
  `Subgroup.transfiniteDerived_le_transfiniteLowerCentral`: normality, characteristicity,
  monotonicity, functoriality, successor stabilization, and comparison with the transfinite lower
  central series.
* `Group.le_perfectCore_of_isPerfect`, `Group.instIsPerfectPerfectCore`,
  `Group.map_perfectCore_le`, `MulEquiv.map_perfectCore`, `Group.instCharacteristicPerfectCore`,
  `Group.instNormalPerfectCore`, `Group.exists_ordinal_transfiniteDerived_eq_perfectCore`,
  `Group.exists_nat_derivedSeries_eq_perfectCore`, `Group.perfectCore_quotient_perfectCore_eq_bot`,
  `Group.isSolvable_quotient_perfectCore`: universal property, stabilization of the transfinite
  derived series at `Group.perfectCore`, and quotient idempotence.
* `Group.isTransfinitelySolvable_iff`, `Group.isTransfinitelySolvable_iff_perfectCore_eq_bot`,
  `Group.isTransfinitelySolvable_iff_forall_isPerfect_subsingleton`,
  `Group.isTransfinitelySolvable_congr`, `Group.isTransfinitelySolvable_of_isSolvable`,
  `Group.isTransfinitelySolvable_of_isTransfinitelyNilpotent`,
  `Group.isTransfinitelySolvable_iff_isSolvable_of_finite`,
  `Subgroup.isTransfinitelySolvable_of_isTransfinitelySolvable`,
  `Group.isTransfinitelySolvable_quotient_perfectCore`,
  `Group.perfectCore_le_ker_of_isTransfinitelySolvable`: characterizations, hierarchy bridges,
  and permanence of `Group.IsTransfinitelySolvable`.
* `FreeGroup.transfiniteDerived_omega0`,
  `FreeGroup.isTransfinitelySolvable_finTwo_and_not_isSolvable`,
  `Equiv.Perm.isTransfinitelySolvable_and_not_isTransfinitelyNilpotent_fin_three`,
  `AlternatingGroup.perfectCore_finFive`, `AlternatingGroup.not_isTransfinitelySolvable_finFive`:
  concrete nontrivial separating examples.

## References

* A. G. Kurosh, *The Theory of Groups*, Vol. II, Chelsea Publishing Co., New York, 1956.
* J. C. Lennox and D. J. S. Robinson, *The Theory of Infinite Soluble Groups*, Oxford University
  Press, 2004, ISBN `9780198507284`, `doi:10.1093/acprof:oso/9780198507284.001.0001`.
* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Springer, 1996,
  ISBN `9781461264439`, `doi:10.1007/978-1-4419-8594-1`.

## Tags

transfinite derived series, perfect core, transfinitely solvable, hypoabelian
-/

public section

open scoped commutatorElement

namespace Subgroup

section TransfiniteDerived

universe u

variable {G : Type u} [Group G] (H : Subgroup G)

/-- The **transfinite derived series** of a subgroup `H : Subgroup G`, indexed by ordinals:
* `δ₀(H) = H`,
* `δ_{α + 1}(H) = ⁅δ_α(H), δ_α(H)⁆`,
* `δ_λ(H) = ⨅ β < λ, δ_β(H)` for limit ordinals `λ`.

On finite ordinals `(n : ℕ)`, `(⊤ : Subgroup G).transfiniteDerived n` agrees with Mathlib's
`Subgroup.derivedSeries G n`, and `H.transfiniteDerived n` agrees with
`(Subgroup.derivedSeries H n).map H.subtype`. -/
@[expose]
noncomputable def transfiniteDerived (H : Subgroup G) (α : Ordinal.{u}) : Subgroup G :=
  Ordinal.limitRecOn α H (fun _ S ↦ ⁅S, S⁆)
    (fun α _ f ↦ ⨅ β : {β : Ordinal.{u} // β < α}, f β.1 β.2)

/-- Definitional unfolding of `Subgroup.transfiniteDerived`. -/
theorem transfiniteDerived_def (H : Subgroup G) (α : Ordinal.{u}) :
    H.transfiniteDerived α =
      Ordinal.limitRecOn α H (fun _ S ↦ ⁅S, S⁆)
        (fun α _ f ↦ ⨅ β : {β : Ordinal.{u} // β < α}, f β.1 β.2) := rfl

/-- Zero-ordinal base case for `Subgroup.transfiniteDerived`. -/
@[simp, grind =]
theorem transfiniteDerived_zero : H.transfiniteDerived 0 = H :=
  Ordinal.limitRecOn_zero _ _ _

/-- Successor-ordinal step (`α + 1`) for `Subgroup.transfiniteDerived`. -/
@[simp, grind =]
theorem transfiniteDerived_add_one (α : Ordinal.{u}) :
    H.transfiniteDerived (α + 1) = ⁅H.transfiniteDerived α, H.transfiniteDerived α⁆ :=
  Ordinal.limitRecOn_add_one _ _ _ _

/-- Successor-ordinal recursion formula for `Subgroup.transfiniteDerived`. -/
theorem transfiniteDerived_succ (α : Ordinal.{u}) :
    H.transfiniteDerived (Order.succ α) = ⁅H.transfiniteDerived α, H.transfiniteDerived α⁆ := by
  rw [Order.succ_eq_add_one, transfiniteDerived_add_one]

/-- Limit-ordinal recursion formula for `Subgroup.transfiniteDerived`. -/
theorem transfiniteDerived_limit {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) :
    H.transfiniteDerived α =
      ⨅ β : {β : Ordinal.{u} // β < α}, H.transfiniteDerived β.1 :=
  Ordinal.limitRecOn_limit _ _ _ _ hα

/-- On finite ordinals `n : ℕ`, `H.transfiniteDerived n` coincides with the image in `G` of
`Subgroup.derivedSeries H n`. -/
@[simp, grind =]
theorem transfiniteDerived_natCast (n : ℕ) :
    H.transfiniteDerived (n : Ordinal.{u}) = (Subgroup.derivedSeries H n).map H.subtype := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, transfiniteDerived_zero, Subgroup.derivedSeries_zero, Subgroup.map_top,
      Subgroup.range_subtype]
  | succ n ih =>
    rw [Nat.cast_succ, transfiniteDerived_add_one, Subgroup.derivedSeries_succ,
      Subgroup.map_commutator, ih]

variable (G) in
/-- On finite ordinals `n : ℕ`, `(⊤ : Subgroup G).transfiniteDerived n` coincides with
`Subgroup.derivedSeries G n`. -/
@[simp high, grind =]
theorem top_transfiniteDerived_natCast (n : ℕ) :
    (⊤ : Subgroup G).transfiniteDerived (n : Ordinal.{u}) = Subgroup.derivedSeries G n := by
  induction n with
  | zero => rw [Nat.cast_zero, transfiniteDerived_zero, Subgroup.derivedSeries_zero]
  | succ n ih => rw [Nat.cast_succ, transfiniteDerived_add_one, Subgroup.derivedSeries_succ, ih]

private lemma iInf_lt_omega0 (f : Ordinal.{u} → Subgroup G) :
    (⨅ β : {β : Ordinal.{u} // β < Ordinal.omega0}, f β.1) = ⨅ n : ℕ, f (n : Ordinal.{u}) := by
  refine le_antisymm (le_iInf fun n ↦ ?_) (le_iInf fun ⟨β, hβ⟩ ↦ ?_)
  · exact iInf_le (fun β : {β : Ordinal.{u} // β < Ordinal.omega0} ↦ f β.1)
      ⟨(n : Ordinal.{u}), Ordinal.natCast_lt_omega0 n⟩
  · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ
    exact iInf_le _ n

/-- At the first infinite ordinal `ω₀`,
`H.transfiniteDerived ω₀ = ⨅ n : ℕ, (Subgroup.derivedSeries H n).map H.subtype`. -/
theorem transfiniteDerived_omega0 :
    H.transfiniteDerived Ordinal.omega0 =
      ⨅ n : ℕ, (Subgroup.derivedSeries H n).map H.subtype := by
  rw [H.transfiniteDerived_limit Ordinal.isSuccLimit_omega0, iInf_lt_omega0]
  simp_rw [transfiniteDerived_natCast]

variable (G) in
/-- At the first infinite ordinal `ω₀`,
`(⊤ : Subgroup G).transfiniteDerived ω₀ = ⨅ n : ℕ, Subgroup.derivedSeries G n`. -/
theorem top_transfiniteDerived_omega0 :
    (⊤ : Subgroup G).transfiniteDerived Ordinal.omega0 = ⨅ n : ℕ, Subgroup.derivedSeries G n := by
  rw [(⊤ : Subgroup G).transfiniteDerived_limit Ordinal.isSuccLimit_omega0, iInf_lt_omega0]
  simp_rw [top_transfiniteDerived_natCast]

/-- Normality is preserved along the transfinite derived series. -/
instance transfiniteDerived_normal [H.Normal] (α : Ordinal.{u}) :
    (H.transfiniteDerived α).Normal := by
  refine Ordinal.limitRecOn α (motive := fun α ↦ (H.transfiniteDerived α).Normal) ?_ ?_ ?_
  · rw [transfiniteDerived_zero]; infer_instance
  · intro α ih; rw [transfiniteDerived_add_one]; exact Subgroup.commutator_normal _ _
  · intro α hα ih
    rw [transfiniteDerived_limit H hα]
    exact Subgroup.normal_iInf_normal fun ⟨β, hβ⟩ ↦ ih β hβ

/-- Characteristicity is preserved along the transfinite derived series. -/
instance transfiniteDerived_characteristic [H.Characteristic] (α : Ordinal.{u}) :
    (H.transfiniteDerived α).Characteristic := by
  refine Ordinal.limitRecOn α (motive := fun α ↦ (H.transfiniteDerived α).Characteristic)
    ?_ ?_ ?_
  · rw [transfiniteDerived_zero]; infer_instance
  · intro α ih; rw [transfiniteDerived_add_one]; exact Subgroup.commutator_characteristic _ _
  · intro α hα ih
    rw [transfiniteDerived_limit H hα]
    exact @Subgroup.characteristic_iInf _ _ _ _ fun ⟨β, hβ⟩ ↦ ih β hβ

/-- The transfinite derived series is antitone in the ordinal index. -/
theorem transfiniteDerived_antitone : Antitone H.transfiniteDerived := by
  intro α β hαβ
  induction β using WellFoundedLT.induction generalizing α with
  | ind β ih =>
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · exact le_rfl
    · refine Ordinal.limitRecOn β
        (motive := fun β ↦
          (∀ γ < β, ∀ δ ≤ γ, H.transfiniteDerived γ ≤ H.transfiniteDerived δ) →
          α < β → H.transfiniteDerived β ≤ H.transfiniteDerived α) ?_ ?_ ?_ ih hlt
      · intro _ h0; exact (not_lt_bot h0).elim
      · intro γ _ ih' hαγ
        rw [transfiniteDerived_add_one]
        exact (H.transfiniteDerived γ).commutator_le_self.trans
          (ih' γ (Order.lt_succ γ) α (Order.lt_add_one_iff.mp hαγ))
      · intro o ho _ _ hαo
        rw [transfiniteDerived_limit H ho]
        exact iInf_le (fun β : {β : Ordinal.{u} // β < o} ↦ H.transfiniteDerived β.1) ⟨α, hαo⟩

/-- Monotonicity of `Subgroup.transfiniteDerived` in the subgroup argument `H`. -/
theorem transfiniteDerived_mono {H₁ H₂ : Subgroup G} (h : H₁ ≤ H₂) (α : Ordinal.{u}) :
    H₁.transfiniteDerived α ≤ H₂.transfiniteDerived α := by
  refine Ordinal.limitRecOn α
    (motive := fun α ↦ H₁.transfiniteDerived α ≤ H₂.transfiniteDerived α) ?_ ?_ ?_
  · rw [transfiniteDerived_zero, transfiniteDerived_zero]; exact h
  · intro α ih
    rw [transfiniteDerived_add_one, transfiniteDerived_add_one]; exact commutator_mono ih ih
  · intro o ho ih
    rw [transfiniteDerived_limit H₁ ho, transfiniteDerived_limit H₂ ho]
    exact iInf_mono fun ⟨β, hβ⟩ ↦ ih β hβ

/-- Group homomorphisms carry `H.transfiniteDerived α` into `(H.map φ).transfiniteDerived α`
for matching-universe groups. -/
theorem map_transfiniteDerived_le {K : Type u} [Group K] (φ : G →* K) (α : Ordinal.{u}) :
    (H.transfiniteDerived α).map φ ≤ (H.map φ).transfiniteDerived α := by
  refine Ordinal.limitRecOn α
    (motive := fun α ↦ (H.transfiniteDerived α).map φ ≤ (H.map φ).transfiniteDerived α) ?_ ?_ ?_
  · rw [transfiniteDerived_zero, transfiniteDerived_zero]
  · intro α ih
    rw [transfiniteDerived_add_one, transfiniteDerived_add_one, Subgroup.map_commutator]
    exact commutator_mono ih ih
  · intro o ho ih
    rw [transfiniteDerived_limit H ho, transfiniteDerived_limit (H.map φ) ho]
    exact le_iInf fun ⟨β, hβ⟩ ↦ (Subgroup.map_mono (iInf_le
      (fun x : {x : Ordinal.{u} // x < o} ↦ H.transfiniteDerived x.1) ⟨β, hβ⟩)).trans (ih β hβ)

/-- Group isomorphisms preserve the transfinite derived series. -/
theorem map_transfiniteDerived_mulEquiv {K : Type u} [Group K] (e : G ≃* K) (α : Ordinal.{u}) :
    (H.transfiniteDerived α).map e.toMonoidHom =
      (H.map e.toMonoidHom).transfiniteDerived α := by
  refine le_antisymm (H.map_transfiniteDerived_le e.toMonoidHom α) fun y hy ↦ ?_
  have hback := (H.map e.toMonoidHom).map_transfiniteDerived_le e.symm.toMonoidHom α
  have hid : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G := by ext x; simp
  rw [Subgroup.map_map, hid, Subgroup.map_id] at hback
  exact ⟨e.symm y, hback ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩

/-- Preimage under a group isomorphism preserves the transfinite derived series. -/
theorem comap_transfiniteDerived_mulEquiv {K : Type u} [Group K] (e : G ≃* K)
    (L : Subgroup K) (α : Ordinal.{u}) :
    (L.transfiniteDerived α).comap e.toMonoidHom =
      (L.comap e.toMonoidHom).transfiniteDerived α := by
  have heq : L = (L.comap e.toMonoidHom).map e.toMonoidHom := by
    ext x
    refine ⟨fun hx ↦ ⟨e.symm x, ?_, e.apply_symm_apply x⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
    change e (e.symm x) ∈ L; rwa [e.apply_symm_apply]
  conv_lhs => rw [heq, ← map_transfiniteDerived_mulEquiv (L.comap e.toMonoidHom) e α]
  ext x; simp

/-- Once the transfinite derived series stabilizes at a successor step `α + 1`, it remains
constant for all ordinals `β ≥ α`. -/
theorem transfiniteDerived_eq_of_le_of_add_one_eq {α β : Ordinal.{u}}
    (hstab : H.transfiniteDerived (α + 1) = H.transfiniteDerived α)
    (hαβ : α ≤ β) : H.transfiniteDerived β = H.transfiniteDerived α := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · rfl
    · refine Ordinal.limitRecOn β
        (motive := fun β ↦ (∀ γ < β, α ≤ γ → H.transfiniteDerived γ =
          H.transfiniteDerived α) → α < β →
          H.transfiniteDerived β = H.transfiniteDerived α) ?_ ?_ ?_ ih hlt
      · intro _ h0; exact (not_lt_bot h0).elim
      · intro γ _ ih' hαγ
        rw [transfiniteDerived_add_one, ih' γ (Order.lt_succ γ) (Order.lt_add_one_iff.mp hαγ),
          ← transfiniteDerived_add_one, hstab]
      · intro o ho _ ih' hαo
        rw [transfiniteDerived_limit H ho]
        refine le_antisymm
          (iInf_le (fun x : {x : Ordinal.{u} // x < o} ↦ H.transfiniteDerived x.1) ⟨α, hαo⟩)
          (le_iInf fun ⟨γ, hγ⟩ ↦ ?_)
        rcases le_or_gt α γ with hαγ | hγα
        · rw [ih' γ hγ hαγ]
        · exact H.transfiniteDerived_antitone hγα.le

/-- Every term of the transfinite derived series is contained in the corresponding term of the
transfinite lower central series. -/
theorem transfiniteDerived_le_transfiniteLowerCentral (α : Ordinal.{u}) :
    H.transfiniteDerived α ≤ H.transfiniteLowerCentral α := by
  refine Ordinal.limitRecOn α
    (motive := fun α ↦ H.transfiniteDerived α ≤ H.transfiniteLowerCentral α) ?_ ?_ ?_
  · rw [transfiniteDerived_zero, transfiniteLowerCentral_zero]
  · intro α ih
    rw [transfiniteDerived_add_one, transfiniteLowerCentral_add_one]
    exact commutator_mono ih
      ((H.transfiniteDerived_antitone (bot_le : (0 : Ordinal.{u}) ≤ α)).trans
        H.transfiniteDerived_zero.le)
  · intro o ho ih
    rw [transfiniteDerived_limit H ho, transfiniteLowerCentral_limit H ho]
    exact iInf_mono fun ⟨β, hβ⟩ ↦ ih β hβ

end TransfiniteDerived

end Subgroup

/-! ### The Perfect Core and Transfinite Stabilization -/

namespace Group

section PerfectCore

universe u

/-- The **perfect core** (or maximal perfect subgroup) of a group `G`, defined as the supremum
(subgroup join) of all perfect subgroups of `G`. -/
@[expose]
def perfectCore (G : Type u) [Group G] : Subgroup G :=
  sSup {P : Subgroup G | IsPerfect P}

/-- Definitional unfolding of `Group.perfectCore`. -/
theorem perfectCore_def (G : Type u) [Group G] :
    perfectCore G = sSup {P : Subgroup G | IsPerfect P} := rfl

/-- Every perfect subgroup `P` of `G` is contained in `Group.perfectCore G`. -/
theorem le_perfectCore_of_isPerfect {G : Type u} [Group G] (P : Subgroup G) [hP : IsPerfect P] :
    P ≤ perfectCore G :=
  le_sSup hP

/-- The perfect core `Group.perfectCore G` is itself a perfect group, and hence the unique largest
perfect subgroup of `G`. -/
instance instIsPerfectPerfectCore (G : Type u) [Group G] : IsPerfect (perfectCore G) := by
  rw [Subgroup.isPerfect_iff]
  refine le_antisymm (perfectCore G).commutator_le_self ?_
  rw [perfectCore_def]
  refine sSup_le fun P hP ↦ ?_
  have : IsPerfect P := hP
  exact P.commutator_eq_self.symm.le.trans
    (Subgroup.commutator_mono (le_perfectCore_of_isPerfect P) (le_perfectCore_of_isPerfect P))

/-- Functoriality of `Group.perfectCore`: any group homomorphism `φ : G →* K` carries
`Group.perfectCore G` into `Group.perfectCore K`. -/
theorem map_perfectCore_le {G K : Type*} [Group G] [Group K] (φ : G →* K) :
    (perfectCore G).map φ ≤ perfectCore K := by
  have : IsPerfect ((perfectCore G).map φ) := IsPerfect.map φ
  exact le_perfectCore_of_isPerfect ((perfectCore G).map φ)

end PerfectCore
end Group

namespace MulEquiv

/-- Group isomorphisms map the perfect core onto the perfect core. -/
@[simp, grind =]
theorem map_perfectCore {G K : Type*} [Group G] [Group K] (e : G ≃* K) :
    (Group.perfectCore G).map (e : G →* K) = Group.perfectCore K :=
  le_antisymm (Group.map_perfectCore_le (e : G →* K)) fun y hy ↦
    ⟨e.symm y, Group.map_perfectCore_le (e.symm : K →* G) ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩

end MulEquiv

namespace Group
section PerfectCore

universe u

/-- The perfect core `Group.perfectCore G` is a characteristic subgroup of `G`. -/
instance instCharacteristicPerfectCore (G : Type u) [Group G] :
    (perfectCore G).Characteristic where
  fixed ϕ := by
    ext x
    conv_lhs => rw [Subgroup.mem_comap, ← MulEquiv.map_perfectCore ϕ]
    exact ⟨by rintro ⟨y, hy, hyx⟩; exact ϕ.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- The perfect core `Group.perfectCore G` is a normal subgroup of `G`. -/
instance instNormalPerfectCore (G : Type u) [Group G] : (perfectCore G).Normal :=
  (perfectCore G).normal_of_characteristic

/-- Every perfect subgroup `P` of `G` is contained in every term of the transfinite derived series
of `G`. -/
theorem le_transfiniteDerived_of_isPerfect {G : Type u} [Group G] (P : Subgroup G)
    [IsPerfect P] (α : Ordinal.{u}) : P ≤ (⊤ : Subgroup G).transfiniteDerived α := by
  refine Ordinal.limitRecOn α
    (motive := fun α ↦ P ≤ (⊤ : Subgroup G).transfiniteDerived α) ?_ ?_ ?_
  · rw [Subgroup.transfiniteDerived_zero]; exact le_top
  · intro α ih
    rw [Subgroup.transfiniteDerived_add_one]
    exact P.commutator_eq_self.symm.le.trans (Subgroup.commutator_mono ih ih)
  · intro o ho ih
    rw [(⊤ : Subgroup G).transfiniteDerived_limit ho]; exact le_iInf fun ⟨β, hβ⟩ ↦ ih β hβ

/-- The perfect core `Group.perfectCore G` is contained in every term of the transfinite derived
series of `G`. -/
theorem perfectCore_le_transfiniteDerived (G : Type u) [Group G] (α : Ordinal.{u}) :
    perfectCore G ≤ (⊤ : Subgroup G).transfiniteDerived α :=
  le_transfiniteDerived_of_isPerfect (perfectCore G) α

/-- The transfinite derived series of any group `G : Type u` stabilizes at `Group.perfectCore G`
at some ordinal `α : Ordinal.{u}`. -/
theorem exists_ordinal_transfiniteDerived_eq_perfectCore (G : Type u) [Group G] :
    ∃ α : Ordinal.{u}, (⊤ : Subgroup G).transfiniteDerived α = perfectCore G := by
  -- Step 1: Hartogs / limitation-of-size forbids injecting ordinals into `Subgroup G`.
  have hninj := Cardinal.not_injective_limitation_set (⊤ : Subgroup G).transfiniteDerived
  rw [Set.injOn_iff_injective, Function.not_injective_iff] at hninj
  obtain ⟨⟨α, _⟩, ⟨β, _⟩, heq, hne⟩ := hninj
  -- Step 2: Any collision `γ < δ` traps `δ_{γ+1}(G) = δ_γ(G)`, making `δ_γ(G)` perfect.
  have hstab : ∀ {γ δ : Ordinal.{u}}, γ < δ →
      (⊤ : Subgroup G).transfiniteDerived γ = (⊤ : Subgroup G).transfiniteDerived δ →
      (⊤ : Subgroup G).transfiniteDerived γ = perfectCore G := fun {γ δ} hlt hγδ ↦ by
    have hcomm : ⁅(⊤ : Subgroup G).transfiniteDerived γ,
        (⊤ : Subgroup G).transfiniteDerived γ⁆ = (⊤ : Subgroup G).transfiniteDerived γ := by
      rw [← Subgroup.transfiniteDerived_add_one]
      have hsucc : γ ≤ γ + 1 := (Order.succ_eq_add_one γ ▸ Order.lt_succ γ).le
      refine le_antisymm ((⊤ : Subgroup G).transfiniteDerived_antitone hsucc) ?_
      rw [hγδ]; exact (⊤ : Subgroup G).transfiniteDerived_antitone (Order.add_one_le_of_lt hlt)
    have : IsPerfect ((⊤ : Subgroup G).transfiniteDerived γ) := Subgroup.isPerfect_iff.mpr hcomm
    exact le_antisymm (le_perfectCore_of_isPerfect _) (perfectCore_le_transfiniteDerived G γ)
  rcases lt_or_gt_of_ne (fun h : α = β ↦ hne (Subtype.ext h)) with hlt | hlt
  · exact ⟨α, hstab hlt heq⟩
  · exact ⟨β, hstab hlt heq.symm⟩

/-- For a finite group `G`, the natural-number derived series `Subgroup.derivedSeries G` reaches
`Group.perfectCore G` in finitely many steps. -/
theorem exists_nat_derivedSeries_eq_perfectCore (G : Type u) [Group G] [Finite G] :
    ∃ n : ℕ, Subgroup.derivedSeries G n = perfectCore G := by
  obtain ⟨m, n, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (Subgroup.derivedSeries G)
  have hstab : ∀ {i j : ℕ}, i < j →
      Subgroup.derivedSeries G i = Subgroup.derivedSeries G j →
      Subgroup.derivedSeries G i = perfectCore G := fun {i j} hij hij_eq ↦ by
    have hcomm : ⁅Subgroup.derivedSeries G i, Subgroup.derivedSeries G i⁆ =
        Subgroup.derivedSeries G i := by
      rw [← Subgroup.derivedSeries_succ]
      refine le_antisymm (Subgroup.derivedSeries_antitone G (Nat.le_succ i)) ?_
      rw [hij_eq]; exact Subgroup.derivedSeries_antitone G (Nat.succ_le_of_lt hij)
    have : IsPerfect (Subgroup.derivedSeries G i) := Subgroup.isPerfect_iff.mpr hcomm
    refine le_antisymm (le_perfectCore_of_isPerfect _) ?_
    rw [← Subgroup.top_transfiniteDerived_natCast G i]
    exact perfectCore_le_transfiniteDerived G i
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨m, hstab hlt heq⟩
  · exact ⟨n, hstab hlt heq.symm⟩

/-- Quotienting a group `G` by its perfect core kills all nontrivial perfect subgroups:
`Group.perfectCore (G ⧸ Group.perfectCore G) = ⊥`. -/
@[simp]
theorem perfectCore_quotient_perfectCore_eq_bot (G : Type u) [Group G] :
    perfectCore (G ⧸ perfectCore G) = ⊥ := by
  rw [eq_bot_iff, perfectCore_def (G ⧸ perfectCore G)]
  refine sSup_le fun Pbar hPbar ↦ ?_
  have : IsPerfect Pbar := hPbar
  let π := QuotientGroup.mk' (perfectCore G)
  let K : Subgroup G := Pbar.comap π
  -- Step 1: `perfectCore G ≤ K` and perfection of `perfectCore G` place `perfectCore G ≤ ⁅K, K⁆`.
  have hMK : perfectCore G ≤ K := fun m hm ↦ by
    change π m ∈ Pbar
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff m).mpr hm]; exact Pbar.one_mem
  have hM_le_comm : perfectCore G ≤ ⁅K, K⁆ :=
    (perfectCore G).commutator_eq_self.symm.le.trans (Subgroup.commutator_mono hMK hMK)
  -- Step 2: Surjectivity of `π` gives `⁅K, K⁆.map π = Pbar`, so `K = ⁅K, K⁆` is perfect.
  have hmapK : K.map π = Pbar :=
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective (perfectCore G)) Pbar
  have hmap_comm : ⁅K, K⁆.map π = Pbar := by
    rw [Subgroup.map_commutator, hmapK, Pbar.commutator_eq_self]
  have : IsPerfect K := Subgroup.isPerfect_iff.mpr <| le_antisymm K.commutator_le_self fun x hx ↦ by
    obtain ⟨y, hy, hyx⟩ : π x ∈ ⁅K, K⁆.map π := hmap_comm.symm ▸ hx
    simpa [mul_inv_cancel_left] using ⁅K, K⁆.mul_mem hy (hM_le_comm (QuotientGroup.eq.mp hyx))
  -- Step 3: Maximality of `perfectCore G` forces `K ≤ perfectCore G`, hence `Pbar = K.map π ≤ ⊥`.
  have hKM : K ≤ perfectCore G := le_perfectCore_of_isPerfect K
  rw [← hmapK, Subgroup.map_le_iff_le_comap]
  intro x hx
  rw [Subgroup.mem_comap, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact hKM hx

/-- For a finite group `G`, the quotient `G ⧸ Group.perfectCore G` is solvable. -/
instance isSolvable_quotient_perfectCore (G : Type u) [Group G] [Finite G] :
    IsSolvable (G ⧸ perfectCore G) := by
  obtain ⟨n, hn⟩ := exists_nat_derivedSeries_eq_perfectCore G
  refine ⟨⟨n, ?_⟩⟩
  rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective (perfectCore G)) n, hn,
    Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']

end PerfectCore

/-! ### Transfinitely Solvable (Hypoabelian) Groups -/

section TransfinitelySolvable

universe u

/-- A group `G` is **transfinitely solvable** (or *hypoabelian*, an $SI^*$-group in Kurosh's
classification) when its `Ordinal`-indexed transfinite derived series reaches `⊥`. -/
class IsTransfinitelySolvable (G : Type u) [Group G] : Prop where
  /-- Some ordinal term of the transfinite derived series of `⊤ : Subgroup G` is trivial. -/
  transfinitely_solvable :
    ∃ α : Ordinal.{u}, (⊤ : Subgroup G).transfiniteDerived α = ⊥

/-- Equational characterization of `Group.IsTransfinitelySolvable`. -/
theorem isTransfinitelySolvable_iff (G : Type u) [Group G] :
    IsTransfinitelySolvable G ↔
      ∃ α : Ordinal.{u}, (⊤ : Subgroup G).transfiniteDerived α = ⊥ :=
  ⟨fun h ↦ h.transfinitely_solvable, fun h ↦ ⟨h⟩⟩

/-- A group `G` is transfinitely solvable if and only if its perfect core is trivial. -/
@[simp, grind =]
theorem isTransfinitelySolvable_iff_perfectCore_eq_bot (G : Type u) [Group G] :
    IsTransfinitelySolvable G ↔ perfectCore G = ⊥ := by
  rw [isTransfinitelySolvable_iff]
  refine ⟨fun ⟨α, hα⟩ ↦ le_bot_iff.mp ((perfectCore_le_transfiniteDerived G α).trans hα.le),
    fun hbot ↦ ?_⟩
  obtain ⟨α, hα⟩ := exists_ordinal_transfiniteDerived_eq_perfectCore G
  exact ⟨α, hα.trans hbot⟩

/-- A group `G` is transfinitely solvable if and only if every perfect subgroup of `G` is
trivial (`Subsingleton`). -/
theorem isTransfinitelySolvable_iff_forall_isPerfect_subsingleton (G : Type u) [Group G] :
    IsTransfinitelySolvable G ↔ ∀ (P : Subgroup G) [IsPerfect P], Subsingleton P := by
  rw [isTransfinitelySolvable_iff_perfectCore_eq_bot]
  refine ⟨fun hbot P _ ↦ ?_, fun hall ↦ ?_⟩
  · rw [le_bot_iff.mp ((le_perfectCore_of_isPerfect P).trans hbot.le)]; infer_instance
  · have : Subsingleton (perfectCore G) := hall (perfectCore G)
    rw [Subgroup.eq_bot_iff_forall]
    exact fun x hx ↦ congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : perfectCore G) 1)

/-- Transfinite solvability is invariant under group isomorphism (even across distinct
universes). -/
theorem isTransfinitelySolvable_congr {G K : Type*} [Group G] [Group K] (e : G ≃* K) :
    IsTransfinitelySolvable G ↔ IsTransfinitelySolvable K := by
  rw [isTransfinitelySolvable_iff_perfectCore_eq_bot,
    isTransfinitelySolvable_iff_perfectCore_eq_bot, ← MulEquiv.map_perfectCore e,
    Subgroup.map_eq_bot_iff_of_injective _ e.injective]

/-- Every solvable group is transfinitely solvable (at a finite ordinal). -/
instance (priority := 100) isTransfinitelySolvable_of_isSolvable (G : Type u) [Group G]
    [hG : IsSolvable G] : IsTransfinitelySolvable G := by
  obtain ⟨n, hn⟩ := (isSolvable_def G).mp hG
  exact ⟨⟨(n : Ordinal.{u}), (Subgroup.top_transfiniteDerived_natCast G n).trans hn⟩⟩

/-- Every transfinitely nilpotent group is transfinitely solvable (by termwise comparison with the
transfinite lower central series). -/
instance (priority := 100) isTransfinitelySolvable_of_isTransfinitelyNilpotent (G : Type u)
    [Group G] [hG : IsTransfinitelyNilpotent G] : IsTransfinitelySolvable G := by
  obtain ⟨α, hα⟩ := hG.transfinitely_nilpotent
  exact ⟨⟨α, le_bot_iff.mp
    (((⊤ : Subgroup G).transfiniteDerived_le_transfiniteLowerCentral α).trans hα.le)⟩⟩

/-- For a finite group `G`, transfinite solvability is equivalent to ordinary solvability. -/
theorem isTransfinitelySolvable_iff_isSolvable_of_finite (G : Type u) [Group G] [Finite G] :
    IsTransfinitelySolvable G ↔ IsSolvable G := by
  refine ⟨fun hG ↦ ?_, fun _ ↦ inferInstance⟩
  rw [isTransfinitelySolvable_iff_perfectCore_eq_bot] at hG
  obtain ⟨n, hn⟩ := exists_nat_derivedSeries_eq_perfectCore G
  exact ⟨⟨n, hn.trans hG⟩⟩

end TransfinitelySolvable
end Group

namespace Subgroup

universe u

/-- Every subgroup of a transfinitely solvable group is transfinitely solvable. -/
instance isTransfinitelySolvable_of_isTransfinitelySolvable
    {G : Type u} [Group G] [hG : Group.IsTransfinitelySolvable G] (K : Subgroup G) :
    Group.IsTransfinitelySolvable K := by
  rw [Group.isTransfinitelySolvable_iff_perfectCore_eq_bot] at hG ⊢
  have hle : (Group.perfectCore K).map K.subtype ≤ Group.perfectCore G :=
    Group.map_perfectCore_le K.subtype
  rwa [hG, le_bot_iff, Subgroup.map_eq_bot_iff_of_injective _ K.subtype_injective] at hle

end Subgroup

namespace Group
section TransfinitelySolvable

universe u

/-- Quotienting any group `G` by its perfect core produces a transfinitely solvable group. -/
instance isTransfinitelySolvable_quotient_perfectCore (G : Type u) [Group G] :
    IsTransfinitelySolvable (G ⧸ perfectCore G) :=
  (isTransfinitelySolvable_iff_perfectCore_eq_bot _).mpr (perfectCore_quotient_perfectCore_eq_bot G)

/-- Every homomorphism from `G` into a transfinitely solvable group `Q` vanishes on
`Group.perfectCore G`. -/
theorem perfectCore_le_ker_of_isTransfinitelySolvable {G Q : Type*} [Group G] [Group Q]
    [hQ : IsTransfinitelySolvable Q] (φ : G →* Q) : perfectCore G ≤ φ.ker := by
  rw [isTransfinitelySolvable_iff_perfectCore_eq_bot] at hQ
  rw [← Subgroup.map_eq_bot_iff]
  exact le_bot_iff.mp ((map_perfectCore_le φ).trans hQ.le)

end TransfinitelySolvable

end Group

/-! ### Concrete Separating Examples -/

section Witnesses

/-- For any alphabet `X`, the `ω₀`-th term of the transfinite derived series of `FreeGroup X` is
trivial. -/
@[simp]
theorem FreeGroup.transfiniteDerived_omega0 (X : Type*) :
    (⊤ : Subgroup (FreeGroup X)).transfiniteDerived Ordinal.omega0 = ⊥ :=
  le_bot_iff.mp (((⊤ : Subgroup (FreeGroup X)).transfiniteDerived_le_transfiniteLowerCentral
    Ordinal.omega0).trans (FreeGroup.transfiniteLowerCentral_omega0 X).le)

/-- The free group `FreeGroup (Fin 2)` is transfinitely solvable yet not solvable. -/
theorem FreeGroup.isTransfinitelySolvable_finTwo_and_not_isSolvable :
    Group.IsTransfinitelySolvable (FreeGroup (Fin 2)) ∧
      ¬ Group.IsSolvable (FreeGroup (Fin 2)) := by
  refine ⟨inferInstance, fun _ ↦ ?_⟩
  -- Step 1: Surject `FreeGroup (Fin 2)` onto `Equiv.Perm (Fin 5)` using a 5-cycle and `(0 1)`.
  let a : Equiv.Perm (Fin 5) := finRotate 5
  let b : Equiv.Perm (Fin 5) := Equiv.swap 0 1
  let φ : FreeGroup (Fin 2) →* Equiv.Perm (Fin 5) := FreeGroup.lift ![a, b]
  have ha : a ∈ φ.range := ⟨FreeGroup.of 0, by simp [φ]⟩
  have hb : b ∈ φ.range := ⟨FreeGroup.of 1, by simp [φ]⟩
  have heq : ∀ i : Fin 4, Equiv.swap i.castSucc i.succ = a ^ (i : ℕ) * b * (a ^ (i : ℕ))⁻¹ := by
    decide
  have hsurj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff]
    have hm : Submonoid.closure
        (Set.range fun i : Fin 4 ↦ Equiv.swap i.castSucc i.succ) ≤ φ.range.toSubmonoid := by
      rw [Submonoid.closure_le]; rintro _ ⟨i, rfl⟩
      change Equiv.swap i.castSucc i.succ ∈ φ.range; rw [heq i]
      exact φ.range.mul_mem (φ.range.mul_mem (φ.range.pow_mem ha i) hb)
        (φ.range.inv_mem (φ.range.pow_mem ha i))
    rw [Equiv.Perm.mclosure_swap_castSucc_succ 4] at hm; exact fun _ _ ↦ hm trivial
  -- Step 2: `Equiv.Perm (Fin 5)` is non-solvable, contradicting solvability of `FreeGroup (Fin 2)`.
  exact Equiv.Perm.not_isSolvable_fin_5 (Group.isSolvable_of_surjective hsurj)

/-- The symmetric group `Equiv.Perm (Fin 3)` is transfinitely solvable (indeed solvable) yet not
transfinitely nilpotent. -/
theorem Equiv.Perm.isTransfinitelySolvable_and_not_isTransfinitelyNilpotent_fin_three :
    Group.IsTransfinitelySolvable (Equiv.Perm (Fin 3)) ∧
      ¬ Group.IsTransfinitelyNilpotent (Equiv.Perm (Fin 3)) := by
  -- Step 1: `S₃` is an extension of `ZMod 2` by the abelian subgroup `A₃`, hence solvable.
  have : IsMulCommutative (alternatingGroup (Fin 3)) :=
    (alternatingGroup.isMulCommutative_iff_card_le_three (α := Fin 3)).mpr (by simp)
  have : Group.IsSolvable (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) :=
    Group.isSolvable_of_isSolvable_injective (QuotientGroup.kerLift_injective Equiv.Perm.sign)
  have : Group.IsSolvable (Equiv.Perm (Fin 3)) :=
    Group.isSolvable_of_subgroup_quotient (alternatingGroup (Fin 3))
  refine ⟨inferInstance, fun htn ↦ ?_⟩
  -- Step 2: The 3-cycle `c = (0 1 2) ≠ 1` satisfies `⁅c⁻¹, s⁆ = c` and persists at every ordinal.
  obtain ⟨α, hα⟩ := htn.transfinitely_nilpotent
  let c : Equiv.Perm (Fin 3) := finRotate 3
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hc_comm : ⁅c⁻¹, s⁆ = c := by decide
  have hc_ne : c ≠ 1 := by decide
  have hc_mem : ∀ β : Ordinal.{0},
      c ∈ (⊤ : Subgroup (Equiv.Perm (Fin 3))).transfiniteLowerCentral β := fun β ↦ by
    refine Ordinal.limitRecOn β
      (motive := fun β ↦ c ∈ (⊤ : Subgroup (Equiv.Perm (Fin 3))).transfiniteLowerCentral β)
      (by rw [Subgroup.transfiniteLowerCentral_zero]; exact Subgroup.mem_top c) (fun γ ih ↦ ?_)
      fun o ho ih ↦ ?_
    · rw [Subgroup.transfiniteLowerCentral_add_one, ← hc_comm]
      exact Subgroup.commutator_mem_commutator (Subgroup.inv_mem _ ih) (Subgroup.mem_top s)
    · rw [(⊤ : Subgroup (Equiv.Perm (Fin 3))).transfiniteLowerCentral_limit ho]
      exact Subgroup.mem_iInf.mpr fun ⟨γ, hγ⟩ ↦ ih γ hγ
  have hc_bot := hc_mem α; rw [hα, Subgroup.mem_bot] at hc_bot; exact hc_ne hc_bot

/-- The alternating group `alternatingGroup (Fin 5)` equals its own perfect core. -/
@[simp, grind =]
theorem AlternatingGroup.perfectCore_finFive :
    Group.perfectCore (alternatingGroup (Fin 5)) = ⊤ := by
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  have hcomm_ne_bot : commutator (alternatingGroup (Fin 5)) ≠ ⊥ := fun hbot ↦ by
    rw [commutator_def, Subgroup.commutator_self_eq_bot_iff] at hbot
    have hcomm : IsMulCommutative (alternatingGroup (Fin 5)) :=
      ⟨⟨fun a b ↦ congrArg Subtype.val (hbot.is_comm.comm ⟨a, trivial⟩ ⟨b, trivial⟩)⟩⟩
    have hcard := (alternatingGroup.isMulCommutative_iff_card_le_three (α := Fin 5)).mp hcomm
    simp at hcard
  have : Group.IsPerfect (alternatingGroup (Fin 5)) :=
    ⟨(Subgroup.Normal.eq_bot_or_eq_top (commutator (alternatingGroup (Fin 5)))).resolve_left
      hcomm_ne_bot⟩
  exact eq_top_iff.mpr (Group.le_perfectCore_of_isPerfect (⊤ : Subgroup (alternatingGroup (Fin 5))))

/-- The simple alternating group `alternatingGroup (Fin 5)` is not transfinitely solvable. -/
theorem AlternatingGroup.not_isTransfinitelySolvable_finFive :
    ¬ Group.IsTransfinitelySolvable (alternatingGroup (Fin 5)) := by
  rw [Group.isTransfinitelySolvable_iff_perfectCore_eq_bot, AlternatingGroup.perfectCore_finFive]
  exact top_ne_bot

end Witnesses
