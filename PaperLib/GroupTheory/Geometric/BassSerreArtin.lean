/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Coxeter.DihedralArtin
public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import PaperLib.GroupTheory.GroupAction.PropertyFW.Basic
public import Mathlib.GroupTheory.HNNExtension
public import Mathlib.GroupTheory.PushoutI

import PaperLib.GroupTheory.BassSerre.LoopSplitting
import PaperLib.GroupTheory.BassSerre.SegmentSplitting
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Bass–Serre Splittings, Baumslag–Solitar Distortion, and Artin–Tits Visual Decompositions

This module develops two pillars of geometric group theory under standard Lean axioms:
1. **Serre's Property $(\mathrm{FA})$ obstructions and Bass–Serre distortion**: triviality of
   homomorphisms `G →* Multiplicative ℤ`, finiteness of `Group.Abelianization G` when
   `[Group.FG G]`, failure of Property $(\mathrm{FA})$ on nontrivial amalgamated free products
   `Monoid.PushoutI φ`, exhausting strictly increasing chains `⨆ n : ℕ, H n = ⊤` via
   `PaperLib.Subgroup.cosetRayGTree`, and HNN extensions, plus
   `PaperLib.HNNExtension.BSOneTwo` witnessing exponential cyclic subgroup distortion.
2. **Artin–Tits infinite-order generators and visual amalgamated splittings**: total and
   odd-label-closed subset exponent homomorphisms into `Multiplicative ℤ` and canonical visual
   pushout decompositions `PaperLib.CoxeterMatrix.artinVisualPushoutEquiv` and
   `PaperLib.CoxeterMatrix.visualGroupPushoutEquiv` over $J_0 = J_1 \cap J_2$.

Culler–Vogtmann Outer space $\mathcal{CV}_n$ and the $(3n - 4)$ cell bound are developed in the
sibling module `PaperLib.GroupTheory.GeometricHyperbolic.OuterSpace`.

## Main definitions

* `PaperLib.Subgroup.cosetRayStep`, `PaperLib.Subgroup.cosetRaySerreGraph`,
  `PaperLib.Subgroup.cosetRayGTree`: directed coset ray graph and $G$-tree associated to a
  monotone exhausting chain of subgroups `H : ℕ → Subgroup G`.
* `PaperLib.HNNExtension.bsOneTwoAssocEquiv`, `PaperLib.HNNExtension.BSOneTwo`,
  `PaperLib.HNNExtension.BSOneTwo.a`, `PaperLib.HNNExtension.BSOneTwo.t`: the Baumslag–Solitar
  group $\mathrm{BS}(1, 2) = \langle a, t \mid t a t^{-1} = a^2 \rangle$ as an HNN extension of
  `Multiplicative ℤ`.
* `PaperLib.CoxeterMatrix.artinOddSubsetExponentHom`,
  `PaperLib.CoxeterMatrix.artinTotalExponentHom`: odd-label-closed subset and total exponent-sum
  homomorphisms `TauCeti.ArtinGroup M →* Multiplicative ℤ`.
* `PaperLib.CoxeterMatrix.artinRestrictHom`, `PaperLib.CoxeterMatrix.artinRestrictToAmbient`,
  `PaperLib.CoxeterMatrix.artinVisualPushoutEquiv`: parabolic restriction homomorphisms and
  visual amalgamated free product decomposition of Artin–Tits groups.
* `PaperLib.CoxeterMatrix.restrictGroupHom`, `PaperLib.CoxeterMatrix.restrictToAmbientGroup`,
  `PaperLib.CoxeterMatrix.visualGroupPushoutEquiv`: parabolic restriction homomorphisms and
  visual amalgamated free product decomposition of Coxeter groups.

## Main results

* `PaperLib.Group.HasPropertyFA.monoidHom_multiplicative_int_eq_one`,
  `PaperLib.Group.HasPropertyFA.addMonoidHom_int_eq_zero`,
  `PaperLib.Group.HasPropertyFA.finite_abelianization`: every homomorphism from a group with
  Property $(\mathrm{FA})$ to $\mathbb{Z}$ is trivial, and finitely generated $(\mathrm{FA})$
  groups have finite abelianization.
* `PaperLib.Monoid.PushoutI.not_hasPropertyFA`,
  `PaperLib.Group.HasPropertyFA.not_nonempty_mulEquiv_pushoutI`,
  `PaperLib.Group.not_hasPropertyFA_of_monotone_iSup_eq_top`,
  `PaperLib.Group.not_hasPropertyFA_of_strictMono_iSup_eq_top`: nontrivial amalgamated free
  products and unions of monotone chains of proper subgroups fail Property $(\mathrm{FA})$.
* `PaperLib.HNNExtension.t_zpow_eq_one_iff`, `PaperLib.HNNExtension.orderOf_t`,
  `PaperLib.HNNExtension.not_hasPropertyFA`: the stable letter of any HNN extension has infinite
  order, and no HNN extension satisfies Property $(\mathrm{FA})$.
* `PaperLib.HNNExtension.BSOneTwo.conj_t_pow_a`, `PaperLib.HNNExtension.BSOneTwo.orderOf_a`,
  `PaperLib.HNNExtension.BSOneTwo.wordLength_a_pow_two_pow_le`,
  `PaperLib.HNNExtension.BSOneTwo.wordLength_singleton_a_pow_two_pow`: exponential distortion of
  $\langle a \rangle$ inside $\mathrm{BS}(1, 2)$.
* `PaperLib.CoxeterMatrix.artinOddSubsetExponentHom_surjective`,
  `PaperLib.CoxeterMatrix.artinTotalExponentHom_surjective`,
  `PaperLib.CoxeterMatrix.artinGroup_orderOf_gen`: surjectivity of odd-label-closed and total
  exponent homomorphisms onto `Multiplicative ℤ`, and infinite order of every Artin generator.

## References

* J.-P. Serre, *Trees*, Springer-Verlag, Berlin, 1980, `doi:10.1007/978-3-642-61856-7`,
  ISBN 978-3-642-61858-1.
* G. Baumslag and D. Solitar, *Some two-generator one-relator non-Hopfian groups*, Bull. Amer.
  Math. Soc. **68** (1962), no. 3, 199–201, `doi:10.1090/s0002-9904-1962-10745-9`.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Classics in Mathematics,
  Springer-Verlag, Berlin, 2001, `doi:10.1007/978-3-642-61896-3`, ISBN 978-3-540-41158-1.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge Studies in Advanced
  Mathematics **29**, Cambridge University Press, 1990, `doi:10.1017/cbo9780511623646`,
  ISBN 978-0-521-37510-8.
* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Graduate Texts in Mathematics
  **231**, Springer-Verlag, New York, 2005, ISBN 3-540-44238-3.
* M. W. Davis, *The Geometry and Topology of Coxeter Groups*, Springer Monographs in Mathematics,
  Springer Nature Switzerland, 2025, `doi:10.1007/978-3-031-91303-7`, ISBN 978-3-031-91302-0.
-/

public section

universe u v w x

/-! ### 1. Serre's Property $(\mathrm{FA})$ Obstructions and Bass–Serre Distortion -/

section SerrePropertyFAObstructions

namespace PaperLib.Group.HasPropertyFA

/-- Every homomorphism `ψ : G →* Multiplicative ℤ` from a group `G` with Serre's Property
$(\mathrm{FA})$ is trivial. -/
theorem monoidHom_multiplicative_int_eq_one {G : Type w} [Group G]
    (hFA : Group.HasPropertyFA.{u, v} G) (ψ : G →* Multiplicative ℤ) : ψ = 1 := by
  ext g; by_contra hg
  have hFA_rng : Group.HasPropertyFA.{u, v} ψ.range :=
    hFA.of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  let S : AddSubgroup ℤ :=
    { carrier := {n : ℤ | Multiplicative.ofAdd n ∈ ψ.range}, zero_mem' := one_mem ψ.range
      add_mem' := fun {a b} ha hb ↦ by
        change Multiplicative.ofAdd (a + b) ∈ ψ.range; rw [ofAdd_add]; exact mul_mem ha hb
      neg_mem' := fun {a} ha ↦ by
        change Multiplicative.ofAdd (-a) ∈ ψ.range; rw [ofAdd_neg]; exact inv_mem ha }
  obtain ⟨m, hm⟩ := AddSubgroup.isAddCyclic S
  have hm0 : (m : ℤ) ≠ 0 := fun h0 ↦ by
    have hgS : (ψ g).toAdd ∈ S := by
      change Multiplicative.ofAdd (ψ g).toAdd ∈ ψ.range; rw [ofAdd_toAdd]; exact ⟨g, rfl⟩
    obtain ⟨k, hk⟩ := hm ⟨(ψ g).toAdd, hgS⟩
    have h1 : ψ g = 1 := by simpa [h0] using congrArg Subtype.val hk.symm
    exact hg h1
  let x₀ : ψ.range := ⟨Multiplicative.ofAdd (m : ℤ), m.2⟩
  let f : Multiplicative ℤ →* ψ.range := zpowersHom ψ.range x₀
  have hbij : Function.Bijective f := ⟨fun a b hab ↦ by
    have hz : x₀ ^ (a.toAdd - b.toAdd) = 1 := by rw [zpow_sub]; exact mul_inv_eq_one.mpr hab
    have hval : (a.toAdd - b.toAdd) * (m : ℤ) = 0 := by
      simpa [x₀, zsmul_eq_mul] using congrArg (fun y : ψ.range ↦ y.1.toAdd) hz
    exact Multiplicative.toAdd.injective (sub_eq_zero.mp ((mul_eq_zero.mp hval).resolve_right hm0)),
    fun y ↦ by
      have hyS : y.1.toAdd ∈ S := by
        change Multiplicative.ofAdd y.1.toAdd ∈ ψ.range; rw [ofAdd_toAdd]; exact y.2
      obtain ⟨k, hk⟩ := hm ⟨y.1.toAdd, hyS⟩
      refine ⟨Multiplicative.ofAdd k, Subtype.ext (Multiplicative.toAdd.injective ?_)⟩
      simpa [f, x₀, zsmul_eq_mul] using congrArg Subtype.val hk⟩
  exact Group.not_hasPropertyFA_multiplicative_int.{u, v}
    ((MulEquiv.ofBijective f hbij).hasPropertyFA_iff.mpr hFA_rng)

/-- Any group `G` with Property $(\mathrm{FA})$ admits only `0 : Additive G →+ ℤ`. -/
theorem addMonoidHom_int_eq_zero {G : Type w} [Group G]
    (hFA : Group.HasPropertyFA.{u, v} G) (ψ : Additive G →+ ℤ) : ψ = 0 := by
  let φ : G →* Multiplicative ℤ :=
    { toFun := fun g ↦ Multiplicative.ofAdd (ψ (Additive.ofMul g)), map_one' := by simp
      map_mul' := fun _ _ ↦ by rw [ofMul_mul, map_add, ofAdd_add] }
  have hφ := monoidHom_multiplicative_int_eq_one hFA φ
  exact AddMonoidHom.ext fun x ↦ by
    simpa [φ] using congrArg (fun f : G →* Multiplicative ℤ ↦ (f (Additive.toMul x)).toAdd) hφ

/-- Any finitely generated group `G` with Property $(\mathrm{FA})$ has finite
`Group.Abelianization G`. -/
theorem finite_abelianization {G : Type w} [Group G] [Group.FG G]
    (hFA : Group.HasPropertyFA.{u, v} G) : Finite (Group.Abelianization G) := by
  have hsurj : Function.Surjective (Group.Abelianization.of : G →* Group.Abelianization G) :=
    fun x ↦ Quotient.inductionOn' x fun g ↦ ⟨g, rfl⟩
  have : Group.FG (Group.Abelianization G) := Group.fg_of_surjective hsurj
  obtain ⟨ι, j, _, _, p, hp, e, ⟨equiv⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod (Group.Abelianization G)
  have : IsEmpty j := ⟨fun j₀ ↦ by
    let proj : ((j → Multiplicative ℤ) × ((i : ι) → Multiplicative (ZMod (p i ^ e i)))) →*
        Multiplicative ℤ :=
      (Pi.evalMonoidHom (fun _ : j ↦ Multiplicative ℤ) j₀).comp (MonoidHom.fst _ _)
    let ψ : G →* Multiplicative ℤ := proj.comp (equiv.toMonoidHom.comp Group.Abelianization.of)
    have hψ : ψ = 1 := monoidHom_multiplicative_int_eq_one hFA ψ
    classical
    obtain ⟨g, hg⟩ := hsurj (equiv.symm (Function.update 1 j₀ (Multiplicative.ofAdd 1), 1))
    have heval : ψ g = Multiplicative.ofAdd 1 := by simp [ψ, proj, hg]
    rw [hψ, MonoidHom.one_apply] at heval
    exact (by decide : Multiplicative.ofAdd (1 : ℤ) ≠ 1) heval.symm⟩
  have : ∀ i : ι, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  exact Finite.of_equiv _ equiv.toEquiv.symm

end PaperLib.Group.HasPropertyFA

namespace PaperLib.Monoid.PushoutI

/-- No nontrivial amalgamated free product `Monoid.PushoutI φ` satisfies `Group.HasPropertyFA`. -/
theorem not_hasPropertyFA {G : Bool → Type w} [∀ b, Group (G b)]
    {H : Type x} [Group H] {φ : ∀ b : Bool, H →* G b} (hφ : ∀ b : Bool, Function.Injective (φ b))
    (hfalse : (φ false).range ≠ ⊤) (htrue : (φ true).range ≠ ⊤) :
    ¬ Group.HasPropertyFA.{w, w} (Monoid.PushoutI φ) := fun hFA ↦ by
  let S := TauCeti.GraphOfGroups.segment (φ false) (φ true) (hφ false) (hφ true)
  let ψ := TauCeti.GraphOfGroups.segmentMaps (φ false) (φ true) (hφ false) (hφ true)
  let v₀ : TauCeti.SerreGraph.segment.V := false
  let v₁ : TauCeti.SerreGraph.segment.V := true
  let f : ∀ b : Bool, G b →* Monoid.PushoutI ψ
    | false =>
      { toFun := fun z ↦ Monoid.PushoutI.of (φ := ψ) v₀ (z : S.vertexGroup v₀)
        map_one' := map_one (Monoid.PushoutI.of (φ := ψ) v₀)
        map_mul' := map_mul (Monoid.PushoutI.of (φ := ψ) v₀) }
    | true =>
      { toFun := fun z ↦ Monoid.PushoutI.of (φ := ψ) v₁ (z : S.vertexGroup v₁)
        map_one' := map_one (Monoid.PushoutI.of (φ := ψ) v₁)
        map_mul' := map_mul (Monoid.PushoutI.of (φ := ψ) v₁) }
  let toSeg : Monoid.PushoutI φ →* Monoid.PushoutI ψ :=
    Monoid.PushoutI.lift f (Monoid.PushoutI.base ψ) fun b ↦ by
      cases b
      · refine MonoidHom.ext fun c ↦ ?_
        have hm : (φ false c : S.vertexGroup v₀) = ψ v₀ c := DFunLike.congr_fun
          (TauCeti.GraphOfGroups.segmentMaps_false (φ false) (φ true) (hφ false) (hφ true)).symm c
        exact (congrArg (Monoid.PushoutI.of (φ := ψ) v₀) hm).trans
          (Monoid.PushoutI.of_apply_eq_base ψ v₀ c)
      · refine MonoidHom.ext fun c ↦ ?_
        have hm : (φ true c : S.vertexGroup v₁) = ψ v₁ c := DFunLike.congr_fun
          (TauCeti.GraphOfGroups.segmentMaps_true (φ false) (φ true) (hφ false) (hφ true)).symm c
        exact (congrArg (Monoid.PushoutI.of (φ := ψ) v₁) hm).trans
          (Monoid.PushoutI.of_apply_eq_base ψ v₁ c)
  have hsurj : Function.Surjective toSeg := fun y ↦ by
    induction y using Monoid.PushoutI.induction_on with
    | of b z =>
      cases b
      · exact ⟨Monoid.PushoutI.of (φ := φ) false z, Monoid.PushoutI.lift_of (i := false) f _ _ z⟩
      · exact ⟨Monoid.PushoutI.of (φ := φ) true z, Monoid.PushoutI.lift_of (i := true) f _ _ z⟩
    | base c => exact ⟨Monoid.PushoutI.base φ c, Monoid.PushoutI.lift_base f _ _ c⟩
    | mul _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨x₁, rfl⟩; rcases ih₂ with ⟨x₂, rfl⟩; exact ⟨x₁ * x₂, map_mul toSeg x₁ x₂⟩
  obtain ⟨v, hv⟩ := (hFA.of_surjective toSeg hsurj)
    (Monoid.PushoutI.bassSerreGTree (φ false) (φ true) (hφ false) (hφ true))
  exact Monoid.PushoutI.not_isEllipticSubgroup_top_bassSerreGTree_of_ne_top
    (hf := hφ false) (hg := hφ true) hfalse htrue
    (TauCeti.GTree.isEllipticSubgroup_iff_forall.mpr ⟨v, fun g _ ↦ hv g⟩)

end PaperLib.Monoid.PushoutI

namespace PaperLib.Group.HasPropertyFA

/-- No group `G` with Property $(\mathrm{FA})$ is isomorphic to a nontrivial `Monoid.PushoutI φ`. -/
theorem not_nonempty_mulEquiv_pushoutI {G : Type*} [Group G]
    (hFA : Group.HasPropertyFA.{w, w} G) {F : Bool → Type w} [∀ b, Group (F b)]
    {C : Type x} [Group C] {φ : ∀ b : Bool, C →* F b} (hφ : ∀ b : Bool, Function.Injective (φ b))
    (hfalse : (φ false).range ≠ ⊤) (htrue : (φ true).range ≠ ⊤) :
    ¬ Nonempty (G ≃* Monoid.PushoutI φ) :=
  fun ⟨e⟩ ↦ PaperLib.Monoid.PushoutI.not_hasPropertyFA hφ hfalse htrue (e.hasPropertyFA_iff.mp hFA)

end PaperLib.Group.HasPropertyFA

namespace PaperLib.Subgroup
section CosetRayTree
variable {G : Type u} [Group G]

/-- Canonical coset transition map `G ⧸ H n → G ⧸ H m` for `n ≤ m` along `Monotone H`. -/
@[expose] def cosetRayStep (H : ℕ → Subgroup G) (hmono : Monotone H) {n m : ℕ} (hnm : n ≤ m) :
    G ⧸ H n → G ⧸ H m :=
  Quotient.lift (fun g : G ↦ (g : G ⧸ H m)) fun _ _ hab ↦
    QuotientGroup.eq.mpr (hmono hnm (QuotientGroup.leftRel_apply.mp hab))

@[simp, grind =]
theorem cosetRayStep_mk (H : ℕ → Subgroup G) (hmono : Monotone H) {n m : ℕ} (hnm : n ≤ m) (g : G) :
    cosetRayStep H hmono hnm (g : G ⧸ H n) = (g : G ⧸ H m) := rfl

@[simp]
theorem cosetRayStep_smul (H : ℕ → Subgroup G) (hmono : Monotone H) {n m : ℕ} (hnm : n ≤ m)
    (g : G) (x : G ⧸ H n) :
    cosetRayStep H hmono hnm (g • x) = g • cosetRayStep H hmono hnm x := by
  obtain ⟨_, rfl⟩ := QuotientGroup.mk_surjective x; rfl

/-- Explicit directed coset ray Serre graph on `Σ n : ℕ, G ⧸ H n`, joining `g H_n` to `g H_{n+1}`.
-/
@[expose] def cosetRaySerreGraph (H : ℕ → Subgroup G) (hmono : Monotone H) :
    TauCeti.SerreGraph.{u, u} where
  V := Σ n : ℕ, G ⧸ H n
  E := (Σ n : ℕ, G ⧸ H n) × Bool
  src e := cond e.2 e.1 ⟨e.1.1 + 1, cosetRayStep H hmono (Nat.le_succ e.1.1) e.1.2⟩
  rev e := (e.1, !e.2)
  rev_rev := by rintro ⟨_, (_ | _)⟩ <;> rfl
  rev_ne := by rintro ⟨_, (_ | _)⟩ h <;> cases h

private def isDirPath (H : ℕ → Subgroup G) (hmono : Monotone H) (dir : Bool)
    {a b : (cosetRaySerreGraph H hmono).V} (p : (cosetRaySerreGraph H hmono).Path a b) : Prop :=
  ∀ e ∈ TauCeti.SerreGraph.Path.darts (cosetRaySerreGraph H hmono) p, e.2 = dir

private theorem level_eq_of_isUpPath {H : ℕ → Subgroup G} {hmono : Monotone H}
    {a b : (cosetRaySerreGraph H hmono).V} {p : (cosetRaySerreGraph H hmono).Path a b}
    (hp : isDirPath H hmono true p) : b.1 = a.1 + p.length := by
  induction p with
  | nil => exact (Nat.add_zero a.1).symm
  | cons q e ih =>
    have hq := ih (fun f hf ↦ hp f (by simp [hf]))
    rw [Quiver.Path.length_cons]
    have he : e.1.2 = true := hp e.1 (by simp)
    rcases e with ⟨⟨v, (_ | _)⟩, hs, ht⟩; · cases he
    change (v : (cosetRaySerreGraph H hmono).V) = _ at hs
    change (⟨v.1 + 1, _⟩ : (cosetRaySerreGraph H hmono).V) = _ at ht
    subst hs ht; change v.1 + 1 = a.1 + (q.length + 1); omega

private theorem eq_of_isUpPath_same_length {H : ℕ → Subgroup G} {hmono : Monotone H}
    {a : (cosetRaySerreGraph H hmono).V} :
    ∀ {k : ℕ} {b₁ b₂ : (cosetRaySerreGraph H hmono).V}
      (p₁ : (cosetRaySerreGraph H hmono).Path a b₁) (p₂ : (cosetRaySerreGraph H hmono).Path a b₂),
      isDirPath H hmono true p₁ → isDirPath H hmono true p₂ → p₁.length = k → p₂.length = k →
        b₁ = b₂ ∧ HEq p₁ p₂
  | 0, _, _, p₁, p₂, _, _, hl₁, hl₂ => by
    obtain rfl := Quiver.Path.eq_of_length_zero p₁ hl₁
    obtain rfl := Quiver.Path.eq_of_length_zero p₂ hl₂
    rw [Quiver.Path.eq_nil_of_length_zero p₁ hl₁, Quiver.Path.eq_nil_of_length_zero p₂ hl₂]
    exact ⟨rfl, HEq.rfl⟩
  | k + 1, _, _, .cons p₁ e₁, .cons p₂ e₂, hp₁, hp₂, hl₁, hl₂ => by
    have he₁ : e₁.1.2 = true := hp₁ e₁.1 (by simp)
    have he₂ : e₂.1.2 = true := hp₂ e₂.1 (by simp)
    rcases eq_of_isUpPath_same_length p₁ p₂ (fun f hf ↦ hp₁ f (by simp [hf]))
      (fun f hf ↦ hp₂ f (by simp [hf])) (Nat.succ.inj hl₁) (Nat.succ.inj hl₂) with ⟨rfl, hp_eq⟩
    cases hp_eq
    rcases e₁ with ⟨⟨v₁, (_ | _)⟩, hs₁, ht₁⟩; · cases he₁
    rcases e₂ with ⟨⟨v₂, (_ | _)⟩, hs₂, ht₂⟩; · cases he₂
    change (v₁ : (cosetRaySerreGraph H hmono).V) = _ at hs₁
    change (v₂ : (cosetRaySerreGraph H hmono).V) = _ at hs₂
    change (⟨v₁.1 + 1, _⟩ : (cosetRaySerreGraph H hmono).V) = _ at ht₁
    change (⟨v₂.1 + 1, _⟩ : (cosetRaySerreGraph H hmono).V) = _ at ht₂
    subst hs₁; cases hs₂; subst ht₁; cases ht₂; exact ⟨rfl, HEq.rfl⟩

private theorem decompose_reduced_cosetRay {H : ℕ → Subgroup G} {hmono : Monotone H}
    {a b : (cosetRaySerreGraph H hmono).V} {p : (cosetRaySerreGraph H hmono).Path a b}
    (hp : TauCeti.SerreGraph.Path.IsReduced (cosetRaySerreGraph H hmono) p) :
    ∃ (c : (cosetRaySerreGraph H hmono).V) (q₁ : (cosetRaySerreGraph H hmono).Path a c)
      (q₂ : (cosetRaySerreGraph H hmono).Path c b),
      isDirPath H hmono true q₁ ∧ isDirPath H hmono false q₂ ∧ p = q₁.comp q₂ := by
  let Γ := cosetRaySerreGraph H hmono
  induction p with
  | nil => exact ⟨a, .nil, .nil, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, rfl⟩
  | @cons u w p₀ e ih =>
    obtain ⟨c, q₁, q₂, hq₁, hq₂, hp₀⟩ := ih (hp.of_cons Γ)
    rcases e with ⟨⟨v, (_ | _)⟩, hsrc, htgt⟩
    · refine ⟨c, q₁, q₂.cons ⟨(v, false), hsrc, htgt⟩, hq₁, fun d hd ↦ ?_, by rw [hp₀]; rfl⟩
      rcases List.mem_append.mp (by simpa using hd) with hd' | hd'
      · exact hq₂ d hd'
      · have hd_eq : d = ((v, false) : Γ.E) := List.mem_singleton.mp hd'; rw [hd_eq]
    · cases q₂ with
      | nil =>
        refine ⟨w, q₁.cons ⟨(v, true), hsrc, htgt⟩, .nil, fun d hd ↦ ?_,
          fun _ h ↦ by simp at h, by rw [hp₀]; rfl⟩
        rcases List.mem_append.mp (by simpa using hd) with hd' | hd'
        · exact hq₁ d hd'
        · have hd_eq : d = ((v, true) : Γ.E) := List.mem_singleton.mp hd'; rw [hd_eq]
      | cons q₂' f =>
        exfalso
        have hf_false : f.1.2 = false := hq₂ f.1 (by simp)
        have hcomp : p₀ = (q₁.comp q₂').cons f := by rw [hp₀]; rfl
        rw [hcomp] at hp
        have hne := ((TauCeti.SerreGraph.Path.isReduced_cons_cons Γ
          (q₁.comp q₂') f ⟨(v, true), hsrc, htgt⟩).mp hp).2
        rcases f with ⟨⟨vf, (_ | _)⟩, _, hft⟩
        · change (vf : Γ.V) = u at hft; change (v : Γ.V) = u at hsrc; subst hft hsrc; exact hne rfl
        · cases hf_false

private theorem nonempty_upPath (H : ℕ → Subgroup G) (hmono : Monotone H)
    {n m : ℕ} (hnm : n ≤ m) (g : G) :
    Nonempty ((cosetRaySerreGraph H hmono).Path ⟨n, (g : G ⧸ H n)⟩ ⟨m, (g : G ⧸ H m)⟩) := by
  induction hnm with
  | refl => exact ⟨.nil⟩
  | @step k _ ih => obtain ⟨p⟩ := ih; exact ⟨p.cons ⟨(⟨k, (g : G ⧸ H k)⟩, true), rfl, rfl⟩⟩

/-- When `H` is monotone and `⨆ n : ℕ, H n = ⊤`, `cosetRaySerreGraph H hmono` is a Serre tree. -/
theorem cosetRaySerreGraph_isTree {H : ℕ → Subgroup G} (hmono : Monotone H)
    (hunion : ⨆ n : ℕ, H n = ⊤) : (cosetRaySerreGraph H hmono).IsTree := by
  let Γ := cosetRaySerreGraph H hmono
  refine (Γ.isTree_iff).mpr ⟨(Γ.connected_iff).mpr ⟨⟨⟨0, (1 : G)⟩⟩, ?_⟩, ?_⟩
  · refine Γ.preconnected_of_forall_nonempty_path ⟨0, (1 : G)⟩ fun ⟨n, x⟩ ↦ ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨m, hm⟩ := (Subgroup.mem_iSup_of_directed hmono.directed_le).mp
      (hunion ▸ Subgroup.mem_top g)
    let N := max n m
    obtain ⟨p₀⟩ := nonempty_upPath H hmono (Nat.zero_le N) (1 : G)
    obtain ⟨p₁⟩ := nonempty_upPath H hmono (le_max_left n m) g
    have hgN : g⁻¹ * 1 ∈ H N := by rw [mul_one, inv_mem_iff]; exact hmono (le_max_right n m) hm
    have h1 : (⟨N, (g : G ⧸ H N)⟩ : Γ.V) = ⟨N, ((1 : G) : G ⧸ H N)⟩ :=
      congrArg (Sigma.mk N) (QuotientGroup.eq.mpr hgN)
    exact ⟨p₀.comp (h1 ▸ p₁).reverse⟩
  · refine (Γ.isAcyclic_iff).mpr fun u p hp ↦ ?_
    obtain ⟨c, q₁, q₂, hq₁, hq₂, hp_eq⟩ := decompose_reduced_cosetRay hp
    have hq₂r : isDirPath H hmono true q₂.reverse := fun d hd ↦ by
      rw [TauCeti.SerreGraph.Path.darts_reverse] at hd
      rcases List.mem_map.mp hd with ⟨e, he, rfl⟩
      have hef : e.2 = false := hq₂ e (List.mem_reverse.mp he)
      change (!e.2) = true; rw [hef]; rfl
    have hlen : q₁.length = q₂.reverse.length := by
      have := level_eq_of_isUpPath hq₁; have := level_eq_of_isUpPath hq₂r; omega
    obtain ⟨-, hq_heq⟩ := eq_of_isUpPath_same_length q₁ q₂.reverse hq₁ hq₂r rfl hlen.symm
    cases hq_heq
    let r : Γ.Path u c := q₂.reverse
    have hp_rr : p = r.comp r.reverse := by
      dsimp only [r]; rwa [Quiver.Path.reverse_reverse]
    rw [← TauCeti.SerreGraph.Path.reduce_eq_self_of_isReduced Γ p hp, hp_rr]
    exact TauCeti.SerreGraph.Path.reduce_comp_reverse Γ r

/-- Explicit `G`-tree structure on `PaperLib.Subgroup.cosetRaySerreGraph H hmono` when
`⨆ n : ℕ, H n = ⊤`. -/
@[expose] def cosetRayGTree {H : ℕ → Subgroup G} (hmono : Monotone H)
    (hunion : ⨆ n : ℕ, H n = ⊤) : TauCeti.GTree.{u, u} G where
  toSerreGraph := cosetRaySerreGraph H hmono
  isTree := cosetRaySerreGraph_isTree hmono hunion
  action :=
    { toFun := fun g ↦
        { equivV := ⟨fun v ↦ ⟨v.1, g • v.2⟩, fun v ↦ ⟨v.1, g⁻¹ • v.2⟩,
            fun v ↦ congrArg (Sigma.mk v.1) (inv_smul_smul g v.2),
            fun v ↦ congrArg (Sigma.mk v.1) (smul_inv_smul g v.2)⟩
          equivE := ⟨fun e ↦ (⟨e.1.1, g • e.1.2⟩, e.2), fun e ↦ (⟨e.1.1, g⁻¹ • e.1.2⟩, e.2),
            fun e ↦ Prod.ext (congrArg (Sigma.mk e.1.1) (inv_smul_smul g e.1.2)) rfl,
            fun e ↦ Prod.ext (congrArg (Sigma.mk e.1.1) (smul_inv_smul g e.1.2)) rfl⟩
          map_src := by
            rintro ⟨⟨n, x⟩, (_ | _)⟩
            · exact congrArg (Sigma.mk (n + 1)) (cosetRayStep_smul H hmono (Nat.le_succ n) g x)
            · rfl
          map_rev := fun _ ↦ rfl }
      map_one' := TauCeti.SerreGraph.Iso.ext (fun v ↦ congrArg (Sigma.mk v.1) (one_smul G v.2))
        (fun e ↦ Prod.ext (congrArg (Sigma.mk e.1.1) (one_smul G e.1.2)) rfl)
      map_mul' := fun g₁ g₂ ↦ TauCeti.SerreGraph.Iso.ext
        (fun v ↦ congrArg (Sigma.mk v.1) (mul_smul g₁ g₂ v.2))
        (fun e ↦ Prod.ext (congrArg (Sigma.mk e.1.1) (mul_smul g₁ g₂ e.1.2)) rfl) }
  action_smul_ne_rev _ e h := by rcases e with ⟨_, (_ | _)⟩ <;> cases congrArg Prod.snd h

/-- When every `H n` is proper, `G` fixes no vertex of `cosetRayGTree hmono hunion`. -/
theorem not_isEllipticSubgroup_top_cosetRayGTree_of_ne_top {H : ℕ → Subgroup G}
    (hmono : Monotone H) (hproper : ∀ n, H n ≠ ⊤) (hunion : ⨆ n : ℕ, H n = ⊤) :
    ¬ (cosetRayGTree hmono hunion).IsEllipticSubgroup ⊤ := fun hel ↦ by
  obtain ⟨⟨n, x⟩, hv⟩ := TauCeti.GTree.isEllipticSubgroup_iff_forall.mp hel
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective x
  refine hproper n (eq_top_iff.mpr fun y _ ↦ ?_)
  have hfix : (g₀ * y * g₀⁻¹) • (g₀ : G ⧸ H n) = (g₀ : G ⧸ H n) :=
    heq_iff_eq.mp (Sigma.mk.inj_iff.mp (hv (g₀ * y * g₀⁻¹) (Subgroup.mem_top _))).2
  simpa [mul_assoc] using QuotientGroup.eq.mp hfix

/-- Under `StrictMono H`, `G` fixes no vertex of `cosetRayGTree hH.monotone hunion`. -/
theorem not_isEllipticSubgroup_top_cosetRayGTree {H : ℕ → Subgroup G} (hH : StrictMono H)
    (hunion : ⨆ n : ℕ, H n = ⊤) :
    ¬ (cosetRayGTree hH.monotone hunion).IsEllipticSubgroup ⊤ :=
  not_isEllipticSubgroup_top_cosetRayGTree_of_ne_top hH.monotone
    (fun n ↦ (hH (Nat.lt_succ_self n)).ne_top) hunion

end CosetRayTree
end PaperLib.Subgroup

namespace PaperLib.Group

/-- Countable chain obstruction: no group `G` equal to `⨆ n : ℕ, H n` for a monotone chain of
proper subgroups `H` satisfies `Group.HasPropertyFA.{u, u}`. -/
theorem not_hasPropertyFA_of_monotone_iSup_eq_top {G : Type u} [Group G]
    {H : ℕ → Subgroup G} (hmono : Monotone H) (hproper : ∀ n, H n ≠ ⊤)
    (hunion : ⨆ n : ℕ, H n = ⊤) :
    ¬ Group.HasPropertyFA.{u, u} G := fun hFA ↦
  let ⟨v, hv⟩ := hFA (PaperLib.Subgroup.cosetRayGTree hmono hunion)
  PaperLib.Subgroup.not_isEllipticSubgroup_top_cosetRayGTree_of_ne_top hmono hproper hunion
    (TauCeti.GTree.isEllipticSubgroup_iff_forall.mpr ⟨v, fun g _ ↦ hv g⟩)

/-- Countable chain obstruction: no group `G` equal to `⨆ n : ℕ, H n` for `StrictMono H` satisfies
`Group.HasPropertyFA.{u, u}`. -/
theorem not_hasPropertyFA_of_strictMono_iSup_eq_top {G : Type u} [Group G]
    {H : ℕ → Subgroup G} (hH : StrictMono H) (hunion : ⨆ n : ℕ, H n = ⊤) :
    ¬ Group.HasPropertyFA.{u, u} G :=
  not_hasPropertyFA_of_monotone_iSup_eq_top hH.monotone
    (fun n ↦ (hH (Nat.lt_succ_self n)).ne_top) hunion

end PaperLib.Group

namespace PaperLib.HNNExtension
section StableLetterAndFA
variable {B : Type*} [Group B] {A₁ A₂ : Subgroup B} (φ : A₁ ≃* A₂)

/-- An integer power of the stable letter `HNNExtension.t` equals `1` if and only if the exponent
is `0`. -/
theorem t_zpow_eq_one_iff (k : ℤ) : (HNNExtension.t : HNNExtension B A₁ A₂ φ) ^ k = 1 ↔ k = 0 :=
  ⟨fun hk ↦ by
    simpa [map_zpow, HNNExtension.stableLetterExponentHom_t] using
      congrArg (fun x ↦ (HNNExtension.stableLetterExponentHom φ x).toAdd) hk,
   fun hk ↦ by rw [hk, zpow_zero]⟩

/-- The stable letter `HNNExtension.t` has infinite order (`orderOf t = 0`). -/
theorem orderOf_t : orderOf (HNNExtension.t : HNNExtension B A₁ A₂ φ) = 0 :=
  orderOf_eq_zero_iff'.mpr fun n hn hpow ↦
    hn.ne' (Int.ofNat.inj ((t_zpow_eq_one_iff φ n).mp (by simpa using hpow)))

/-- No HNN extension `HNNExtension B A₁ A₂ φ` satisfies Serre's Property $(\mathrm{FA})$. -/
theorem not_hasPropertyFA : ¬ Group.HasPropertyFA.{u, v} (HNNExtension B A₁ A₂ φ) := fun hFA ↦
  (by decide : Multiplicative.ofAdd (1 : ℤ) ≠ 1) <| DFunLike.congr_fun
    (PaperLib.Group.HasPropertyFA.monoidHom_multiplicative_int_eq_one
      (hFA.of_surjective (HNNExtension.stableLetterExponentHom φ)
        (HNNExtension.stableLetterExponentHom_surjective φ))
      (.id _))
    (.ofAdd 1)

end StableLetterAndFA

/-- Doubling isomorphism `(⊤ : Subgroup (Multiplicative ℤ)) ≃* zpowers (ofAdd 2)`. -/
def bsOneTwoAssocEquiv :
    (⊤ : Subgroup (Multiplicative ℤ)) ≃* Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)) where
  toFun x := ⟨Multiplicative.ofAdd (2 * x.1.toAdd), ⟨x.1.toAdd,
    Multiplicative.toAdd.injective (by simp [mul_comm])⟩⟩
  invFun y := ⟨Multiplicative.ofAdd (y.1.toAdd / 2), Subgroup.mem_top _⟩
  left_inv x := Subtype.ext <| Multiplicative.toAdd.injective <| by
    change (2 * x.1.toAdd) / 2 = x.1.toAdd; omega
  right_inv y := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp y.2
    apply Subtype.ext; apply Multiplicative.toAdd.injective
    have : y.1.toAdd = k * 2 := by
      simpa [zsmul_eq_mul] using (congrArg Multiplicative.toAdd hk).symm
    change 2 * (y.1.toAdd / 2) = y.1.toAdd; omega
  map_mul' x₁ x₂ := Subtype.ext <| Multiplicative.toAdd.injective <| by
    change 2 * (x₁.1.toAdd + x₂.1.toAdd) = 2 * x₁.1.toAdd + 2 * x₂.1.toAdd; ring

/-- Baumslag–Solitar group $\mathrm{BS}(1, 2) = \langle a, t \mid t a t^{-1} = a^2 \rangle$ as an
explicit HNN extension of `Multiplicative ℤ`. -/
abbrev BSOneTwo : Type :=
  HNNExtension (Multiplicative ℤ) ⊤ (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)))
    bsOneTwoAssocEquiv

namespace BSOneTwo

/-- Base generator $a$ of `PaperLib.HNNExtension.BSOneTwo`. -/
def a : BSOneTwo := HNNExtension.of (Multiplicative.ofAdd (1 : ℤ))

/-- Stable letter $t$ of `PaperLib.HNNExtension.BSOneTwo`. -/
def t : BSOneTwo := HNNExtension.t

/-- Defining Baumslag–Solitar relation `t * a * t⁻¹ = a ^ 2` in `BSOneTwo`. -/
theorem conj_t_a : t * a * t⁻¹ = a ^ 2 := by
  have h := (HNNExtension.equiv_eq_conj (φ := bsOneTwoAssocEquiv)
    ⟨Multiplicative.ofAdd (1 : ℤ), Subgroup.mem_top _⟩).symm
  have h2 : (bsOneTwoAssocEquiv ⟨Multiplicative.ofAdd (1 : ℤ), Subgroup.mem_top _⟩ :
      Multiplicative ℤ) = Multiplicative.ofAdd (1 : ℤ) ^ 2 := rfl
  rwa [h2, map_pow] at h

/-- Iterated conjugation `t ^ (k : ℤ) * a * t ^ (-(k : ℤ)) = a ^ (2 ^ k)` in `BSOneTwo`. -/
theorem conj_t_pow_a (k : ℕ) : t ^ (k : ℤ) * a * t ^ (-(k : ℤ)) = a ^ (2 ^ k) := by
  rw [zpow_neg, zpow_natCast]
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : ∀ m : ℕ, t * a ^ m * t⁻¹ = (t * a * t⁻¹) ^ m := fun m ↦ by
      induction m with | zero => simp | succ m ihm => rw [pow_succ, pow_succ, ← ihm]; group
    calc t ^ (k + 1) * a * (t ^ (k + 1))⁻¹ = t * (t ^ k * a * (t ^ k)⁻¹) * t⁻¹ := by
          rw [pow_succ']; group
      _ = (t * a * t⁻¹) ^ (2 ^ k) := by rw [ih, hpow]
      _ = a ^ (2 ^ (k + 1)) := by rw [conj_t_a, ← pow_mul, pow_succ']

/-- An integer power `a ^ m` in `BSOneTwo` equals `1` if and only if `m = 0`. -/
@[simp, grind =]
theorem a_zpow_eq_one_iff (m : ℤ) : a ^ m = 1 ↔ m = 0 :=
  ⟨fun hm ↦ by
    rw [a, ← map_zpow] at hm
    simpa using congrArg Multiplicative.toAdd (HNNExtension.of_injective (φ := bsOneTwoAssocEquiv)
      (hm.trans (map_one HNNExtension.of).symm)),
   fun hm ↦ by rw [hm, zpow_zero]⟩

/-- The base generator `BSOneTwo.a` has infinite order (`orderOf a = 0`). -/
@[simp]
theorem orderOf_a : orderOf a = 0 :=
  orderOf_eq_zero_iff'.mpr fun n hn hpow ↦
    hn.ne' (Int.ofNat.inj ((a_zpow_eq_one_iff n).mp (by simpa using hpow)))

/-- The generators `a` and `t` generate the whole Baumslag–Solitar group `BSOneTwo`. -/
@[simp]
theorem closure_a_t : Subgroup.closure ({a, t} : Set BSOneTwo) = ⊤ := by
  have hall : ∀ x : BSOneTwo, x ∈ Subgroup.closure ({a, t} : Set BSOneTwo) := fun x ↦ by
    induction x using HNNExtension.induction_on with
    | of g =>
      have hg : HNNExtension.of g = a ^ g.toAdd := by
        rw [a, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
      exact hg ▸ Subgroup.zpow_mem _ (Subgroup.subset_closure (Or.inl rfl)) g.toAdd
    | t => exact Subgroup.subset_closure (Or.inr rfl)
    | mul _ _ hx hy => exact mul_mem hx hy
    | inv _ hx => exact inv_mem hx
  exact eq_top_iff.mpr fun x _ ↦ hall x

private lemma wordLength_pow_le_of_mem {G : Type*} [Group G] {S : Set G} {x : G} (hx : x ∈ S) :
    ∀ m : ℕ, Group.wordLength S (x ^ m) ≤ m
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ]
    have hx1 := Group.wordLength_le_one_of_mem hx
    have ihm := wordLength_pow_le_of_mem hx m
    exact (Group.wordLength_mul_le_of_mem_closure
      (pow_mem (Subgroup.subset_closure hx) m) (Subgroup.subset_closure hx)).trans (by omega)

/-- Exponential distortion upper bound: `a ^ (2 ^ k)` has `{a, t}`-word length at most `2 * k + 1`.
-/
theorem wordLength_a_pow_two_pow_le (k : ℕ) :
    Group.wordLength ({a, t} : Set BSOneTwo) (a ^ (2 ^ k)) ≤ 2 * k + 1 := by
  rw [← conj_t_pow_a k, zpow_neg, zpow_natCast]
  have ha1 := Group.wordLength_le_one_of_mem (a := a) (A := ({a, t} : Set BSOneTwo)) (by simp)
  have h1 := Group.wordLength_mul_le_of_mem_closure (closure_a_t ▸ Subgroup.mem_top (t ^ k * a))
    (closure_a_t ▸ Subgroup.mem_top (t ^ k)⁻¹)
  have h2 := Group.wordLength_mul_le_of_mem_closure (closure_a_t ▸ Subgroup.mem_top (t ^ k))
    (closure_a_t ▸ Subgroup.mem_top a)
  have hk := wordLength_pow_le_of_mem (S := ({a, t} : Set BSOneTwo)) (x := t) (by simp) k
  rw [Group.wordLength_inv] at h1
  omega

/-- Exact subgroup word length: `Group.wordLength {a} (a ^ (2 ^ k)) = 2 ^ k`. -/
theorem wordLength_singleton_a_pow_two_pow (k : ℕ) :
    Group.wordLength ({a} : Set BSOneTwo) (a ^ (2 ^ k)) = 2 ^ k := by
  refine le_antisymm (wordLength_pow_le_of_mem (Set.mem_singleton a) (2 ^ k)) ?_
  have hcl : a ^ (2 ^ k) ∈ Subgroup.closure ({a} : Set BSOneTwo) :=
    pow_mem (Subgroup.subset_closure (Set.mem_singleton a)) (2 ^ k)
  obtain ⟨w, hw, hlen⟩ := Monoid.mem_pow_iff_exists_isWordOver.mp
    (Group.mem_symmUnit_pow_wordLength_of_mem_closure hcl)
  have hexp : ∀ l : List BSOneTwo, (∀ z ∈ l, z ∈ Group.symmUnit ({a} : Set BSOneTwo)) →
      ∃ m : ℤ, l.prod = a ^ m ∧ m.natAbs ≤ l.length := fun l hl ↦ by
    induction l with
    | nil => exact ⟨0, by simp, by simp⟩
    | cons z zs ih =>
      obtain ⟨m, hm, hm_le⟩ := ih fun u hu ↦ hl u (List.mem_cons_of_mem z hu)
      rcases Group.mem_symmUnit_iff.mp (hl z List.mem_cons_self) with rfl | hinv | rfl
      · exact ⟨1 + m, by rw [List.prod_cons, hm, zpow_add, zpow_one],
          by simp only [List.length_cons]; omega⟩
      · rw [Set.mem_singleton_iff] at hinv; obtain rfl : z = a⁻¹ := inv_eq_iff_eq_inv.mp hinv
        exact ⟨-1 + m, by rw [List.prod_cons, hm, zpow_add, zpow_neg_one],
          by simp only [List.length_cons]; omega⟩
      · exact ⟨m, by rw [List.prod_cons, one_mul, hm], by simp only [List.length_cons]; omega⟩
  obtain ⟨m, hm_prod, hm_le⟩ := hexp w hw.1
  have heq : a ^ (m - ((2 ^ k : ℕ) : ℤ)) = 1 := by
    rw [zpow_sub, ← hm_prod, hw.2, zpow_natCast, mul_inv_cancel]
  obtain rfl : m = ((2 ^ k : ℕ) : ℤ) := sub_eq_zero.mp ((a_zpow_eq_one_iff _).mp heq)
  simpa [hlen] using hm_le

end BSOneTwo
end PaperLib.HNNExtension
end SerrePropertyFAObstructions

/-! ### 2. Artin–Tits Infinite-Order Generators and Visual Amalgamated Splittings -/

section ArtinCoxeterSplittings
namespace PaperLib.CoxeterMatrix
open TauCeti

section ExponentHoms
variable {B : Type*} (M : CoxeterMatrix B)

private lemma alternatingWord_prod_comm {A : Type*} [CommMonoid A] (f : B → A) :
    ∀ (k : ℕ) (i j : B),
      ((CoxeterSystem.alternatingWord i j (2 * k)).map f).prod = (f i * f j) ^ k
  | 0, _, _ => by simp [CoxeterSystem.alternatingWord]
  | k + 1, i, j => by
    rw [Nat.mul_succ, CoxeterSystem.alternatingWord_succ, CoxeterSystem.alternatingWord_succ,
      List.concat_eq_append, List.concat_eq_append, List.map_append, List.map_append,
      List.prod_append, List.prod_append, alternatingWord_prod_comm f k i j,
      List.map_singleton, List.map_singleton, List.prod_singleton, List.prod_singleton, pow_succ]
    simp [mul_assoc]

/-- Odd-label-closed subset exponent homomorphism `ArtinGroup M →* Multiplicative ℤ`. -/
noncomputable def artinOddSubsetExponentHom (C : Set B)
    (hC : ∀ ⦃u v : B⦄, 3 ≤ M u v → Odd (M u v) → u ∈ C → v ∈ C) :
    ArtinGroup M →* Multiplicative ℤ :=
  ArtinGroup.lift M
    (fun u ↦ @ite _ (u ∈ C) (Classical.propDecidable _) (Multiplicative.ofAdd (1 : ℤ)) 1)
    (by
      intro i j
      let f : B → Multiplicative ℤ :=
        fun u ↦ @ite _ (u ∈ C) (Classical.propDecidable _) (Multiplicative.ofAdd (1 : ℤ)) 1
      change ((CoxeterSystem.braidWord M i j).map f).prod =
        ((CoxeterSystem.braidWord M j i).map f).prod
      rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, M.symmetric j i]
      rcases Nat.even_or_odd (M i j) with ⟨k, hk⟩ | hodd
      · rw [hk, ← two_mul, alternatingWord_prod_comm f k i j, alternatingWord_prod_comm f k j i,
          mul_comm (f i) (f j)]
      · by_cases hij : i = j
        · subst hij; rfl
        · have hne1 : M i j ≠ 1 := M.off_diagonal i j hij
          have h3 : 3 ≤ M i j := by rcases hodd with ⟨k, hk⟩; omega
          have hfeq : f i = f j := by
            have hiff : i ∈ C ↔ j ∈ C :=
              ⟨hC h3 hodd, hC (M.symmetric j i ▸ h3) (M.symmetric j i ▸ hodd)⟩
            by_cases hi : i ∈ C
            · have hj : j ∈ C := hiff.mp hi; dsimp only [f]; rw [ite_eq_left hi, ite_eq_left hj]
            · have hj : j ∉ C := fun hj ↦ hi (hiff.mpr hj)
              dsimp only [f]; rw [ite_eq_right hi, ite_eq_right hj]
          have hconst : ∀ (m : ℕ) (a b : B), f a = f b →
              (CoxeterSystem.alternatingWord a b m).map f = List.replicate m (f a) := by
            intro m; induction m with
            | zero => intro _ _ _; rfl
            | succ m ih =>
              intro a b hab; rw [CoxeterSystem.alternatingWord_succ, List.concat_eq_append,
                List.map_append, ih b a hab.symm, hab, List.replicate_succ', List.map_singleton]
          rw [hconst (M i j) i j hfeq, hconst (M i j) j i hfeq.symm, hfeq])

@[simp, grind =]
theorem artinOddSubsetExponentHom_gen_of_mem {C : Set B}
    (hC : ∀ ⦃u v : B⦄, 3 ≤ M u v → Odd (M u v) → u ∈ C → v ∈ C) {u : B} (hu : u ∈ C) :
    artinOddSubsetExponentHom M C hC (ArtinGroup.gen M u) = Multiplicative.ofAdd (1 : ℤ) := by
  rw [artinOddSubsetExponentHom, ArtinGroup.lift_gen, ite_eq_left hu]

@[simp, grind =]
theorem artinOddSubsetExponentHom_gen_of_notMem {C : Set B}
    (hC : ∀ ⦃u v : B⦄, 3 ≤ M u v → Odd (M u v) → u ∈ C → v ∈ C) {u : B} (hu : u ∉ C) :
    artinOddSubsetExponentHom M C hC (ArtinGroup.gen M u) = 1 := by
  rw [artinOddSubsetExponentHom, ArtinGroup.lift_gen, ite_eq_right hu]

/-- When `C` is nonempty, `artinOddSubsetExponentHom M C hC` is surjective onto
`Multiplicative ℤ`. -/
theorem artinOddSubsetExponentHom_surjective {C : Set B}
    (hC : ∀ ⦃u v : B⦄, 3 ≤ M u v → Odd (M u v) → u ∈ C → v ∈ C) (hCne : C.Nonempty) :
    Function.Surjective (artinOddSubsetExponentHom M C hC) := fun m ↦
  let ⟨u, hu⟩ := hCne
  ⟨ArtinGroup.gen M u ^ m.toAdd, by
    rw [map_zpow, artinOddSubsetExponentHom_gen_of_mem M hC hu, ← ofAdd_zsmul, smul_eq_mul,
      mul_one, ofAdd_toAdd]⟩

/-- Total exponent-sum homomorphism `ArtinGroup M →* Multiplicative ℤ`
(`ArtinGroup.gen M b ↦ ofAdd 1`). -/
@[expose] def artinTotalExponentHom : ArtinGroup M →* Multiplicative ℤ := ArtinGroup.exponentSum M

/-- Definitional equality `artinTotalExponentHom M = ArtinGroup.exponentSum M`. -/
theorem artinTotalExponentHom_def : artinTotalExponentHom M = ArtinGroup.exponentSum M := rfl

@[simp, grind =]
theorem artinTotalExponentHom_gen (b : B) :
    artinTotalExponentHom M (ArtinGroup.gen M b) = Multiplicative.ofAdd (1 : ℤ) :=
  ArtinGroup.exponentSum_gen M b

/-- When `B` is nonempty, `artinTotalExponentHom M` is surjective onto `Multiplicative ℤ`. -/
theorem artinTotalExponentHom_surjective [Nonempty B] :
    Function.Surjective (artinTotalExponentHom M) := by
  have huniv : artinOddSubsetExponentHom M Set.univ (fun _ _ _ _ _ ↦ Set.mem_univ _) =
      artinTotalExponentHom M := ArtinGroup.hom_ext M fun b ↦ by simp
  exact huniv ▸ artinOddSubsetExponentHom_surjective M _ Set.univ_nonempty

/-- Every standard generator `ArtinGroup.gen M b` has infinite order (`orderOf = 0`). -/
theorem artinGroup_orderOf_gen (b : B) : orderOf (ArtinGroup.gen M b) = 0 :=
  orderOf_eq_zero_iff'.mpr fun n hn hpow ↦ by
    have hz : (n : ℤ) = 0 := by
      simpa [map_zpow] using
        congrArg (fun x ↦ (artinTotalExponentHom M x).toAdd)
          (show ArtinGroup.gen M b ^ (n : ℤ) = 1 by simpa using hpow)
    exact hn.ne' (Int.ofNat.inj hz)

end ExponentHoms

section VisualPushout
variable {B : Type*} (M : CoxeterMatrix B)

private lemma map_alternatingWord_comp {α β γ : Type*} (f : β → γ) (g : α → β) :
    ∀ (n : ℕ) (a b : α),
      (CoxeterSystem.alternatingWord a b n).map (fun s ↦ f (g s)) =
        (CoxeterSystem.alternatingWord (g a) (g b) n).map f
  | 0, _, _ => rfl
  | n + 1, a, b => by
    simp [CoxeterSystem.alternatingWord_succ, map_alternatingWord_comp f g n b a]

/-- Functorial homomorphism `ArtinGroup (M.restrict S) →* ArtinGroup (M.restrict T)` for `S ⊆ T`.
-/
def artinRestrictHom {S T : Set B} (hST : S ⊆ T) :
    ArtinGroup (M.restrict S) →* ArtinGroup (M.restrict T) :=
  ArtinGroup.lift (M.restrict S)
    (fun s ↦ ArtinGroup.gen (M.restrict T) ⟨s.1, hST s.2⟩) fun a b ↦ by
      simpa only [CoxeterSystem.braidWord, CoxeterMatrix.restrict_apply,
        map_alternatingWord_comp (ArtinGroup.gen (M.restrict T))
          (fun s : S ↦ (⟨s.1, hST s.2⟩ : T))] using
        ArtinGroup.prod_map_gen_braidWord (M.restrict T) ⟨a.1, hST a.2⟩ ⟨b.1, hST b.2⟩

@[simp, grind =]
theorem artinRestrictHom_gen {S T : Set B} (hST : S ⊆ T) (s : S) :
    artinRestrictHom M hST (ArtinGroup.gen (M.restrict S) s) =
      ArtinGroup.gen (M.restrict T) ⟨s.1, hST s.2⟩ :=
  ArtinGroup.lift_gen (M.restrict S) _ _ s

/-- Canonical homomorphism `ArtinGroup (M.restrict S) →* ArtinGroup M`. -/
def artinRestrictToAmbient (S : Set B) : ArtinGroup (M.restrict S) →* ArtinGroup M :=
  ArtinGroup.lift (M.restrict S) (fun s ↦ ArtinGroup.gen M s.1) fun a b ↦ by
    simpa only [CoxeterSystem.braidWord, CoxeterMatrix.restrict_apply,
      map_alternatingWord_comp (ArtinGroup.gen M) (Subtype.val : S → B)] using
      ArtinGroup.prod_map_gen_braidWord M a.1 b.1

@[simp, grind =]
theorem artinRestrictToAmbient_gen (S : Set B) (s : S) :
    artinRestrictToAmbient M S (ArtinGroup.gen (M.restrict S) s) = ArtinGroup.gen M s.1 :=
  ArtinGroup.lift_gen (M.restrict S) _ _ s

/-- Factor family `Bool → Type _` for the visual pushout of `ArtinGroup M` along `(J₁, J₂)`. -/
abbrev artinVisualPushoutFamily (J₁ J₂ : Set B) : Bool → Type _ :=
  Bool.rec (ArtinGroup (M.restrict J₁)) (ArtinGroup (M.restrict J₂))

/-- Group instance on `PaperLib.CoxeterMatrix.artinVisualPushoutFamily`. -/
instance instGroupArtinVisualPushoutFamily (J₁ J₂ : Set B) (b : Bool) :
    Group (artinVisualPushoutFamily M J₁ J₂ b) := Bool.rec inferInstance inferInstance b

/-- Amalgamating homomorphisms from `ArtinGroup (M.restrict (J₁ ∩ J₂))`. -/
@[expose] def artinVisualPushoutMaps (J₁ J₂ : Set B) :
    ∀ b : Bool, ArtinGroup (M.restrict (J₁ ∩ J₂)) →* artinVisualPushoutFamily M J₁ J₂ b :=
  Bool.rec (artinRestrictHom M Set.inter_subset_left) (artinRestrictHom M Set.inter_subset_right)

/-- **Visual Amalgamated Product Decomposition of Artin–Tits Groups**: when `J₁ ∪ J₂ = Set.univ`
and `M s t = 0` (encoding $m_{s, t} = \infty$, i.e. no braid relation) for all `s ∈ J₁ \ J₂` and
`t ∈ J₂ \ J₁`, `ArtinGroup M` splits as the amalgamated free product over `J₁ ∩ J₂`. -/
noncomputable def artinVisualPushoutEquiv {J₁ J₂ : Set B} (huniv : J₁ ∪ J₂ = Set.univ)
    (hzero : ∀ s ∈ J₁ \ J₂, ∀ t ∈ J₂ \ J₁, M s t = 0) :
    ArtinGroup M ≃* Monoid.PushoutI (artinVisualPushoutMaps M J₁ J₂) :=
  let φ := artinVisualPushoutMaps M J₁ J₂
  let hmem₂ : ∀ {i : B}, i ∉ J₁ → i ∈ J₂ := fun {i} hi₁ ↦
    (Set.mem_union i J₁ J₂).mp (huniv ▸ Set.mem_univ i) |>.resolve_left hi₁
  let g : B → Monoid.PushoutI φ := fun i ↦
    @dite _ (i ∈ J₁) (Classical.propDecidable _)
      (fun hi₁ ↦ Monoid.PushoutI.of (φ := φ) false (ArtinGroup.gen (M.restrict J₁) ⟨i, hi₁⟩))
      (fun hi₁ ↦
        Monoid.PushoutI.of (φ := φ) true (ArtinGroup.gen (M.restrict J₂) ⟨i, hmem₂ hi₁⟩))
  let factorToAmbient : ∀ b : Bool, artinVisualPushoutFamily M J₁ J₂ b →* ArtinGroup M :=
    Bool.rec (artinRestrictToAmbient M J₁) (artinRestrictToAmbient M J₂)
  let toPushout : ArtinGroup M →* Monoid.PushoutI φ := ArtinGroup.lift M g (by
    have hg₁ : ∀ (i : B) (hi₁ : i ∈ J₁),
        g i = Monoid.PushoutI.of (φ := φ) false (ArtinGroup.gen (M.restrict J₁) ⟨i, hi₁⟩) :=
      fun _ hi₁ ↦ dite_eq_left hi₁
    have hg₂ : ∀ (i : B) (hi₂ : i ∈ J₂),
        g i = Monoid.PushoutI.of (φ := φ) true (ArtinGroup.gen (M.restrict J₂) ⟨i, hi₂⟩) :=
      fun i hi₂ ↦ by
        by_cases hi₁ : i ∈ J₁
        · rw [hg₁ i hi₁, ← artinRestrictHom_gen M Set.inter_subset_left ⟨i, ⟨hi₁, hi₂⟩⟩,
            ← artinRestrictHom_gen M Set.inter_subset_right ⟨i, ⟨hi₁, hi₂⟩⟩]
          exact (Monoid.PushoutI.of_apply_eq_base φ false _).trans
            (Monoid.PushoutI.of_apply_eq_base φ true _).symm
        · exact dite_eq_right hi₁
    have hsub : ∀ {S : Set B} (ι : ArtinGroup (M.restrict S) →* Monoid.PushoutI φ),
        (∀ (k : B) (hk : k ∈ S), g k = ι (ArtinGroup.gen (M.restrict S) ⟨k, hk⟩)) →
        ∀ {i j : B}, i ∈ S → j ∈ S →
        ((CoxeterSystem.braidWord M i j).map g).prod =
          ((CoxeterSystem.braidWord M j i).map g).prod := fun {S} ι hι {i j} hi hj ↦ by
      have hm : ∀ (n : ℕ) {a b : B} (ha : a ∈ S) (hb : b ∈ S),
          (CoxeterSystem.alternatingWord a b n).map g =
            (CoxeterSystem.alternatingWord (⟨a, ha⟩ : S) ⟨b, hb⟩ n).map
              (ι ∘ ArtinGroup.gen (M.restrict S)) := by
        intro n; induction n with
        | zero => intro _ _ _ _; rfl
        | succ n ih =>
          intro a b ha hb; simp [CoxeterSystem.alternatingWord_succ, ih hb ha, hι b hb]
      simp only [CoxeterSystem.braidWord, hm (M i j) hi hj, hm (M j i) hj hi]
      change ((CoxeterSystem.braidWord (M.restrict S) ⟨i, hi⟩ ⟨j, hj⟩).map _).prod =
        ((CoxeterSystem.braidWord (M.restrict S) ⟨j, hj⟩ ⟨i, hi⟩).map _).prod
      simp only [← List.map_map, ← map_list_prod,
        ArtinGroup.prod_map_gen_braidWord (M.restrict S) ⟨i, hi⟩ ⟨j, hj⟩]
    intro i j
    by_cases hi₁ : i ∈ J₁
    · by_cases hj₁ : j ∈ J₁
      · exact hsub (Monoid.PushoutI.of (φ := φ) false) hg₁ hi₁ hj₁
      · by_cases hi₂ : i ∈ J₂
        · exact hsub (Monoid.PushoutI.of (φ := φ) true) hg₂ hi₂ (hmem₂ hj₁)
        · simp [CoxeterSystem.braidWord, hzero i ⟨hi₁, hi₂⟩ j ⟨hmem₂ hj₁, hj₁⟩,
            M.symmetric j i, CoxeterSystem.alternatingWord]
    · by_cases hj₂ : j ∈ J₂
      · exact hsub (Monoid.PushoutI.of (φ := φ) true) hg₂ (hmem₂ hi₁) hj₂
      · have hj₁ : j ∈ J₁ := (Set.mem_union j J₁ J₂).mp (huniv ▸ Set.mem_univ j)
          |>.resolve_right hj₂
        simp [CoxeterSystem.braidWord, M.symmetric i j, hzero j ⟨hj₁, hj₂⟩ i ⟨hmem₂ hi₁, hi₁⟩,
          CoxeterSystem.alternatingWord])
  let fromPushout : Monoid.PushoutI φ →* ArtinGroup M :=
    Monoid.PushoutI.lift factorToAmbient (artinRestrictToAmbient M (J₁ ∩ J₂)) (by
      intro b; cases b <;> refine ArtinGroup.hom_ext _ fun s ↦ ?_ <;>
        (dsimp only [φ, artinVisualPushoutMaps, factorToAmbient]; simp))
  MonoidHom.toMulEquiv toPushout fromPushout
    (by
      refine ArtinGroup.hom_ext M fun i ↦ ?_
      by_cases hi₁ : i ∈ J₁
      · simp [toPushout, fromPushout, g, factorToAmbient, dite_eq_left hi₁]
      · simp [toPushout, fromPushout, g, factorToAmbient, dite_eq_right hi₁])
    (by
      have : Nonempty Bool := ⟨false⟩
      refine Monoid.PushoutI.hom_ext_nonempty fun b ↦ ?_
      cases b
      · refine ArtinGroup.hom_ext (M.restrict J₁) fun s ↦ ?_
        simp [toPushout, fromPushout, g, factorToAmbient]
      · refine ArtinGroup.hom_ext (M.restrict J₂) fun s ↦ ?_
        simp only [MonoidHom.comp_apply, fromPushout, toPushout, Monoid.PushoutI.lift_of,
          factorToAmbient, artinRestrictToAmbient_gen, ArtinGroup.lift_gen, MonoidHom.id_apply]
        by_cases hs₁ : s.1 ∈ J₁
        · simp only [g, dite_eq_left hs₁]
          rw [← artinRestrictHom_gen M Set.inter_subset_left ⟨s.1, ⟨hs₁, s.2⟩⟩,
            ← artinRestrictHom_gen M Set.inter_subset_right ⟨s.1, ⟨hs₁, s.2⟩⟩]
          exact (Monoid.PushoutI.of_apply_eq_base φ false _).trans
            (Monoid.PushoutI.of_apply_eq_base φ true _).symm
        · simp [g, dite_eq_right hs₁])

@[simp]
theorem artinVisualPushoutEquiv_gen_left {J₁ J₂ : Set B} (huniv : J₁ ∪ J₂ = Set.univ)
    (hzero : ∀ s ∈ J₁ \ J₂, ∀ t ∈ J₂ \ J₁, M s t = 0) {i : B} (hi₁ : i ∈ J₁) :
    artinVisualPushoutEquiv M huniv hzero (ArtinGroup.gen M i) =
      Monoid.PushoutI.of (φ := artinVisualPushoutMaps M J₁ J₂) false
        (ArtinGroup.gen (M.restrict J₁) ⟨i, hi₁⟩) := by
  change ArtinGroup.lift M _ _ (ArtinGroup.gen M i) = _
  rw [ArtinGroup.lift_gen, dite_eq_left hi₁]

@[simp]
theorem artinVisualPushoutEquiv_gen_right {J₁ J₂ : Set B} (huniv : J₁ ∪ J₂ = Set.univ)
    (hzero : ∀ s ∈ J₁ \ J₂, ∀ t ∈ J₂ \ J₁, M s t = 0) {i : B} (hi₂ : i ∈ J₂) :
    artinVisualPushoutEquiv M huniv hzero (ArtinGroup.gen M i) =
      Monoid.PushoutI.of (φ := artinVisualPushoutMaps M J₁ J₂) true
        (ArtinGroup.gen (M.restrict J₂) ⟨i, hi₂⟩) := by
  by_cases hi₁ : i ∈ J₁
  · rw [artinVisualPushoutEquiv_gen_left M huniv hzero hi₁,
      ← artinRestrictHom_gen M Set.inter_subset_left ⟨i, ⟨hi₁, hi₂⟩⟩,
      ← artinRestrictHom_gen M Set.inter_subset_right ⟨i, ⟨hi₁, hi₂⟩⟩]
    exact (Monoid.PushoutI.of_apply_eq_base (artinVisualPushoutMaps M J₁ J₂) false _).trans
      (Monoid.PushoutI.of_apply_eq_base (artinVisualPushoutMaps M J₁ J₂) true _).symm
  · change ArtinGroup.lift M _ _ (ArtinGroup.gen M i) = _
    rw [ArtinGroup.lift_gen, dite_eq_right hi₁]

/-- Inverse of `artinVisualPushoutEquiv M` on the left factor `ArtinGroup (M.restrict J₁)`. -/
theorem artinVisualPushoutEquiv_symm_of_false {J₁ J₂ : Set B} (huniv : J₁ ∪ J₂ = Set.univ)
    (hzero : ∀ s ∈ J₁ \ J₂, ∀ t ∈ J₂ \ J₁, M s t = 0) (x : ArtinGroup (M.restrict J₁)) :
    (artinVisualPushoutEquiv M huniv hzero).symm
      (Monoid.PushoutI.of (φ := artinVisualPushoutMaps M J₁ J₂) false x) =
      artinRestrictToAmbient M J₁ x := by
  refine (artinVisualPushoutEquiv M huniv hzero).symm_apply_eq.mpr ?_
  have heq :
      Monoid.PushoutI.of (φ := artinVisualPushoutMaps M J₁ J₂) false =
        (artinVisualPushoutEquiv M huniv hzero).toMonoidHom.comp (artinRestrictToAmbient M J₁) :=
    ArtinGroup.hom_ext (M.restrict J₁) fun s ↦ by
      simp [artinVisualPushoutEquiv_gen_left M huniv hzero s.2]
  exact DFunLike.congr_fun heq x

/-- Inverse of `artinVisualPushoutEquiv M` on the right factor `ArtinGroup (M.restrict J₂)`. -/
theorem artinVisualPushoutEquiv_symm_of_true {J₁ J₂ : Set B} (huniv : J₁ ∪ J₂ = Set.univ)
    (hzero : ∀ s ∈ J₁ \ J₂, ∀ t ∈ J₂ \ J₁, M s t = 0) (x : ArtinGroup (M.restrict J₂)) :
    (artinVisualPushoutEquiv M huniv hzero).symm
      (Monoid.PushoutI.of (φ := artinVisualPushoutMaps M J₁ J₂) true x) =
      artinRestrictToAmbient M J₂ x := by
  refine (artinVisualPushoutEquiv M huniv hzero).symm_apply_eq.mpr ?_
  have heq :
      Monoid.PushoutI.of (φ := artinVisualPushoutMaps M J₁ J₂) true =
        (artinVisualPushoutEquiv M huniv hzero).toMonoidHom.comp (artinRestrictToAmbient M J₂) :=
    ArtinGroup.hom_ext (M.restrict J₂) fun s ↦ by
      simp [artinVisualPushoutEquiv_gen_right M huniv hzero s.2]
  exact DFunLike.congr_fun heq x

end VisualPushout

section VisualGroupPushout
variable {B : Type*} (M : CoxeterMatrix B)

/-- Functorial Coxeter group homomorphism `(M.restrict S).Group →* (M.restrict T).Group`. -/
def restrictGroupHom {S T : Set B} (hST : S ⊆ T) :
    (M.restrict S).Group →* (M.restrict T).Group :=
  (M.restrict S).toCoxeterSystem.lift
    ⟨fun s ↦ (M.restrict T).simple ⟨s.1, hST s.2⟩, fun a b ↦ by
      simpa only [CoxeterMatrix.restrict_apply, CoxeterMatrix.toCoxeterSystem_simple] using
        (M.restrict T).toCoxeterSystem.simple_mul_simple_pow ⟨a.1, hST a.2⟩ ⟨b.1, hST b.2⟩⟩

@[simp, grind =]
theorem restrictGroupHom_simple {S T : Set B} (hST : S ⊆ T) (s : S) :
    restrictGroupHom M hST ((M.restrict S).simple s) = (M.restrict T).simple ⟨s.1, hST s.2⟩ :=
  (M.restrict S).toCoxeterSystem.lift_apply_simple _ s

/-- Canonical Coxeter group homomorphism `(M.restrict S).Group →* M.Group`. -/
def restrictToAmbientGroup (S : Set B) : (M.restrict S).Group →* M.Group :=
  (M.restrict S).toCoxeterSystem.lift
    ⟨fun s ↦ M.simple s.1, fun a b ↦ by
      simpa only [CoxeterMatrix.restrict_apply, CoxeterMatrix.toCoxeterSystem_simple] using
        M.toCoxeterSystem.simple_mul_simple_pow a.1 b.1⟩

@[simp, grind =]
theorem restrictToAmbientGroup_simple (S : Set B) (s : S) :
    restrictToAmbientGroup M S ((M.restrict S).simple s) = M.simple s.1 :=
  (M.restrict S).toCoxeterSystem.lift_apply_simple _ s

/-- Factor family `Bool → Type _` for the visual pushout of `M.Group` along `(J₁, J₂)`. -/
abbrev visualGroupPushoutFamily (J₁ J₂ : Set B) : Bool → Type _ :=
  Bool.rec (M.restrict J₁).Group (M.restrict J₂).Group

/-- Group instance on `PaperLib.CoxeterMatrix.visualGroupPushoutFamily`. -/
instance instGroupVisualGroupPushoutFamily (J₁ J₂ : Set B) (b : Bool) :
    Group (visualGroupPushoutFamily M J₁ J₂ b) := Bool.rec inferInstance inferInstance b

/-- Amalgamating homomorphisms from `(M.restrict (J₁ ∩ J₂)).Group`. -/
@[expose] def visualGroupPushoutMaps (J₁ J₂ : Set B) :
    ∀ b : Bool, (M.restrict (J₁ ∩ J₂)).Group →* visualGroupPushoutFamily M J₁ J₂ b :=
  Bool.rec (restrictGroupHom M Set.inter_subset_left) (restrictGroupHom M Set.inter_subset_right)

/-- **Visual Amalgamated Product Decomposition of Coxeter Groups**: when `J₁ ∪ J₂ = Set.univ`
and `M s t = 0` (encoding $m_{s, t} = \infty$, i.e. no Coxeter relation) for all `s ∈ J₁ \ J₂` and
`t ∈ J₂ \ J₁`, `M.Group` splits as the amalgamated free product over `J₁ ∩ J₂`. -/
noncomputable def visualGroupPushoutEquiv {J₁ J₂ : Set B} (huniv : J₁ ∪ J₂ = Set.univ)
    (hzero : ∀ s ∈ J₁ \ J₂, ∀ t ∈ J₂ \ J₁, M s t = 0) :
    M.Group ≃* Monoid.PushoutI (visualGroupPushoutMaps M J₁ J₂) :=
  let φ := visualGroupPushoutMaps M J₁ J₂
  let hmem₂ : ∀ {i : B}, i ∉ J₁ → i ∈ J₂ := fun {i} hi₁ ↦
    (Set.mem_union i J₁ J₂).mp (huniv ▸ Set.mem_univ i) |>.resolve_left hi₁
  let g : B → Monoid.PushoutI φ := fun i ↦
    @dite _ (i ∈ J₁) (Classical.propDecidable _)
      (fun hi₁ ↦ Monoid.PushoutI.of (φ := φ) false ((M.restrict J₁).simple ⟨i, hi₁⟩))
      (fun hi₁ ↦ Monoid.PushoutI.of (φ := φ) true ((M.restrict J₂).simple ⟨i, hmem₂ hi₁⟩))
  let factorToAmbient : ∀ b : Bool, visualGroupPushoutFamily M J₁ J₂ b →* M.Group :=
    Bool.rec (restrictToAmbientGroup M J₁) (restrictToAmbientGroup M J₂)
  let hg_lift : M.IsLiftable g := by
    have hg₁ : ∀ (i : B) (hi₁ : i ∈ J₁),
        g i = Monoid.PushoutI.of (φ := φ) false ((M.restrict J₁).simple ⟨i, hi₁⟩) :=
      fun _ hi₁ ↦ dite_eq_left hi₁
    have hg₂ : ∀ (i : B) (hi₂ : i ∈ J₂),
        g i = Monoid.PushoutI.of (φ := φ) true ((M.restrict J₂).simple ⟨i, hi₂⟩) :=
      fun i hi₂ ↦ by
        by_cases hi₁ : i ∈ J₁
        · rw [hg₁ i hi₁, ← restrictGroupHom_simple M Set.inter_subset_left ⟨i, ⟨hi₁, hi₂⟩⟩,
            ← restrictGroupHom_simple M Set.inter_subset_right ⟨i, ⟨hi₁, hi₂⟩⟩]
          exact (Monoid.PushoutI.of_apply_eq_base φ false _).trans
            (Monoid.PushoutI.of_apply_eq_base φ true _).symm
        · exact dite_eq_right hi₁
    intro i j
    by_cases hi₁ : i ∈ J₁
    · by_cases hj₁ : j ∈ J₁
      · rw [hg₁ i hi₁, hg₁ j hj₁, ← map_mul, ← map_pow]
        simpa only [CoxeterMatrix.toCoxeterSystem_simple, CoxeterMatrix.restrict_apply,
          map_one] using congrArg (Monoid.PushoutI.of (φ := φ) false)
          ((M.restrict J₁).toCoxeterSystem.simple_mul_simple_pow ⟨i, hi₁⟩ ⟨j, hj₁⟩)
      · by_cases hi₂ : i ∈ J₂
        · rw [hg₂ i hi₂, hg₂ j (hmem₂ hj₁), ← map_mul, ← map_pow]
          simpa only [CoxeterMatrix.toCoxeterSystem_simple, CoxeterMatrix.restrict_apply,
            map_one] using congrArg (Monoid.PushoutI.of (φ := φ) true)
            ((M.restrict J₂).toCoxeterSystem.simple_mul_simple_pow ⟨i, hi₂⟩ ⟨j, hmem₂ hj₁⟩)
        · rw [hzero i ⟨hi₁, hi₂⟩ j ⟨hmem₂ hj₁, hj₁⟩, pow_zero]
    · by_cases hj₂ : j ∈ J₂
      · rw [hg₂ i (hmem₂ hi₁), hg₂ j hj₂, ← map_mul, ← map_pow]
        simpa only [CoxeterMatrix.toCoxeterSystem_simple, CoxeterMatrix.restrict_apply,
          map_one] using congrArg (Monoid.PushoutI.of (φ := φ) true)
          ((M.restrict J₂).toCoxeterSystem.simple_mul_simple_pow ⟨i, hmem₂ hi₁⟩ ⟨j, hj₂⟩)
      · have hj₁ : j ∈ J₁ := (Set.mem_union j J₁ J₂).mp (huniv ▸ Set.mem_univ j)
          |>.resolve_right hj₂
        rw [M.symmetric i j, hzero j ⟨hj₁, hj₂⟩ i ⟨hmem₂ hi₁, hi₁⟩, pow_zero]
  let toPushout : M.Group →* Monoid.PushoutI φ := M.toCoxeterSystem.lift ⟨g, hg_lift⟩
  let fromPushout : Monoid.PushoutI φ →* M.Group :=
    Monoid.PushoutI.lift factorToAmbient (restrictToAmbientGroup M (J₁ ∩ J₂)) (by
      intro b; cases b <;> refine (M.restrict (J₁ ∩ J₂)).toCoxeterSystem.ext_simple fun s ↦ ?_ <;>
        (dsimp only [φ, visualGroupPushoutMaps, factorToAmbient]; simp))
  MonoidHom.toMulEquiv toPushout fromPushout
    (by
      refine M.toCoxeterSystem.ext_simple fun i ↦ ?_
      change fromPushout (toPushout (M.toCoxeterSystem.simple i)) = M.toCoxeterSystem.simple i
      dsimp only [toPushout]
      rw [CoxeterSystem.lift_apply_simple]
      by_cases hi₁ : i ∈ J₁
      · dsimp only [g, fromPushout, factorToAmbient]
        rw [dite_eq_left hi₁, Monoid.PushoutI.lift_of]
        exact restrictToAmbientGroup_simple M J₁ ⟨i, hi₁⟩
      · dsimp only [g, fromPushout, factorToAmbient]
        rw [dite_eq_right hi₁, Monoid.PushoutI.lift_of]
        exact restrictToAmbientGroup_simple M J₂ ⟨i, hmem₂ hi₁⟩)
    (by
      have : Nonempty Bool := ⟨false⟩
      refine Monoid.PushoutI.hom_ext_nonempty fun b ↦ ?_
      cases b
      · refine (M.restrict J₁).toCoxeterSystem.ext_simple fun s ↦ ?_
        change toPushout (fromPushout (Monoid.PushoutI.of false ((M.restrict J₁).simple s))) =
          Monoid.PushoutI.of false ((M.restrict J₁).simple s)
        dsimp only [fromPushout, factorToAmbient, toPushout]
        rw [Monoid.PushoutI.lift_of, restrictToAmbientGroup_simple, ← M.toCoxeterSystem_simple,
          CoxeterSystem.lift_apply_simple]
        dsimp only [g]; rw [dite_eq_left s.2]
      · refine (M.restrict J₂).toCoxeterSystem.ext_simple fun s ↦ ?_
        change toPushout (fromPushout (Monoid.PushoutI.of true ((M.restrict J₂).simple s))) =
          Monoid.PushoutI.of true ((M.restrict J₂).simple s)
        dsimp only [fromPushout, factorToAmbient, toPushout]
        rw [Monoid.PushoutI.lift_of, restrictToAmbientGroup_simple, ← M.toCoxeterSystem_simple,
          CoxeterSystem.lift_apply_simple]
        by_cases hs₁ : s.1 ∈ J₁
        · dsimp only [g]; rw [dite_eq_left hs₁,
            ← restrictGroupHom_simple M Set.inter_subset_left ⟨s.1, ⟨hs₁, s.2⟩⟩,
            ← restrictGroupHom_simple M Set.inter_subset_right ⟨s.1, ⟨hs₁, s.2⟩⟩]
          exact (Monoid.PushoutI.of_apply_eq_base φ false _).trans
            (Monoid.PushoutI.of_apply_eq_base φ true _).symm
        · dsimp only [g]; rw [dite_eq_right hs₁])

@[simp]
theorem visualGroupPushoutEquiv_simple_left {J₁ J₂ : Set B} (huniv : J₁ ∪ J₂ = Set.univ)
    (hzero : ∀ s ∈ J₁ \ J₂, ∀ t ∈ J₂ \ J₁, M s t = 0) {i : B} (hi₁ : i ∈ J₁) :
    visualGroupPushoutEquiv M huniv hzero (M.simple i) =
      Monoid.PushoutI.of (φ := visualGroupPushoutMaps M J₁ J₂) false
        ((M.restrict J₁).simple ⟨i, hi₁⟩) := by
  exact (M.toCoxeterSystem.lift_apply_simple _ i).trans (dite_eq_left hi₁)

@[simp]
theorem visualGroupPushoutEquiv_simple_right {J₁ J₂ : Set B} (huniv : J₁ ∪ J₂ = Set.univ)
    (hzero : ∀ s ∈ J₁ \ J₂, ∀ t ∈ J₂ \ J₁, M s t = 0) {i : B} (hi₂ : i ∈ J₂) :
    visualGroupPushoutEquiv M huniv hzero (M.simple i) =
      Monoid.PushoutI.of (φ := visualGroupPushoutMaps M J₁ J₂) true
        ((M.restrict J₂).simple ⟨i, hi₂⟩) := by
  by_cases hi₁ : i ∈ J₁
  · rw [visualGroupPushoutEquiv_simple_left M huniv hzero hi₁,
      ← restrictGroupHom_simple M Set.inter_subset_left ⟨i, ⟨hi₁, hi₂⟩⟩,
      ← restrictGroupHom_simple M Set.inter_subset_right ⟨i, ⟨hi₁, hi₂⟩⟩]
    exact (Monoid.PushoutI.of_apply_eq_base (visualGroupPushoutMaps M J₁ J₂) false _).trans
      (Monoid.PushoutI.of_apply_eq_base (visualGroupPushoutMaps M J₁ J₂) true _).symm
  · exact (M.toCoxeterSystem.lift_apply_simple _ i).trans (dite_eq_right hi₁)

/-- Inverse of `visualGroupPushoutEquiv M` on the left factor `(M.restrict J₁).Group`. -/
theorem visualGroupPushoutEquiv_symm_of_false {J₁ J₂ : Set B} (huniv : J₁ ∪ J₂ = Set.univ)
    (hzero : ∀ s ∈ J₁ \ J₂, ∀ t ∈ J₂ \ J₁, M s t = 0) (w : (M.restrict J₁).Group) :
    (visualGroupPushoutEquiv M huniv hzero).symm
      (Monoid.PushoutI.of (φ := visualGroupPushoutMaps M J₁ J₂) false w) =
      restrictToAmbientGroup M J₁ w := by
  refine (visualGroupPushoutEquiv M huniv hzero).symm_apply_eq.mpr ?_
  have heq :
      Monoid.PushoutI.of (φ := visualGroupPushoutMaps M J₁ J₂) false =
        (visualGroupPushoutEquiv M huniv hzero).toMonoidHom.comp (restrictToAmbientGroup M J₁) :=
    (M.restrict J₁).toCoxeterSystem.ext_simple fun s ↦ by
      simp [visualGroupPushoutEquiv_simple_left M huniv hzero s.2]
  exact DFunLike.congr_fun heq w

/-- Inverse of `visualGroupPushoutEquiv M` on the right factor `(M.restrict J₂).Group`. -/
theorem visualGroupPushoutEquiv_symm_of_true {J₁ J₂ : Set B} (huniv : J₁ ∪ J₂ = Set.univ)
    (hzero : ∀ s ∈ J₁ \ J₂, ∀ t ∈ J₂ \ J₁, M s t = 0) (w : (M.restrict J₂).Group) :
    (visualGroupPushoutEquiv M huniv hzero).symm
      (Monoid.PushoutI.of (φ := visualGroupPushoutMaps M J₁ J₂) true w) =
      restrictToAmbientGroup M J₂ w := by
  refine (visualGroupPushoutEquiv M huniv hzero).symm_apply_eq.mpr ?_
  have heq :
      Monoid.PushoutI.of (φ := visualGroupPushoutMaps M J₁ J₂) true =
        (visualGroupPushoutEquiv M huniv hzero).toMonoidHom.comp (restrictToAmbientGroup M J₂) :=
    (M.restrict J₂).toCoxeterSystem.ext_simple fun s ↦ by
      simp [visualGroupPushoutEquiv_simple_right M huniv hzero s.2]
  exact DFunLike.congr_fun heq w

end VisualGroupPushout
end PaperLib.CoxeterMatrix
end ArtinCoxeterSplittings

end
