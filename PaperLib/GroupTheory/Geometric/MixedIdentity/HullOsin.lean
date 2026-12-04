module

public import PaperLib.GroupTheory.Geometric.MixedIdentity.Defs
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import TauCeti.Algebra.GroupAction.FiniteSupportPerm

import Mathlib.GroupTheory.CoprodI

/-!
# Highly Transitive Actions and the Hull–Osin Mixed-Identity-Freeness Criterion

This module develops highly transitive group actions and proves the Hull–Osin criterion showing
that a group acting highly transitively on an infinite set with no nontrivial elements of finite
support is mixed-identity-free, proved under standard Lean axioms:

- **Highly transitive actions and groups** (`PaperLib.MulAction.IsHighlyTransitive`,
  `PaperLib.Group.IsHighlyTransitive`): an action `MulAction G α` is highly transitive if it is
  `n`-pretransitive (`MulAction.IsMultiplyPretransitive G α n`) for every `n : ℕ`. A group $G$ is
  highly transitive if it admits a faithful highly transitive action on $\mathbb{N}$. Both notions
  are invariant under equivariant bijections and group isomorphisms
  (`PaperLib.MulAction.isHighlyTransitive_congr`, `PaperLib.MulEquiv.isHighlyTransitive_iff`).
- **Hull–Osin MIF criterion**
  (`PaperLib.Group.isMixedIdentityFree_of_isHighlyTransitive_of_forall_infinite_compl_fixedBy`):
  if $G$ acts highly transitively on an infinite type $\alpha$ and every nonidentity element
  $g \in G$ moves infinitely many points of $\alpha$ (`(MulAction.fixedBy α g)ᶜ.Infinite`), then
  $G$ is mixed-identity-free (`PaperLib.Group.IsMixedIdentityFree G`). Ergonomic specializations
  cover actions via `MulAction.toPermHom`, subgroups `G : Subgroup (Equiv.Perm α)` with
  `G ⊓ Equiv.Perm.finitary α = ⊥`, and opposite-group subgroups
  `G : Subgroup (Equiv.Perm α)ᵐᵒᵖ`.
- **Positive and sharpness witnesses**: `Equiv.Perm α` acts highly transitively on `α`
  (`PaperLib.Equiv.Perm.instIsHighlyTransitive`), and both `Equiv.Perm ℕ` and
  `Equiv.Perm.finitary ℕ` are highly transitive groups
  (`PaperLib.Equiv.Perm.isHighlyTransitive_nat`,
  `PaperLib.Equiv.Perm.isHighlyTransitive_finitary_nat`), yet neither is mixed-identity-free
  (`PaperLib.Equiv.Perm.not_isMixedIdentityFree_of_nontrivial`,
  `PaperLib.Equiv.Perm.not_isMixedIdentityFree_finitary_nat`) because transpositions satisfy the
  mixed identity
  `⁅Monoid.Coprod.inl (Equiv.swap a b), PaperLib.Group.mixedIdentityGen⁆ ^ 24 = 1`.

## Main declarations

- `PaperLib.MulAction.IsHighlyTransitive`, `PaperLib.MulAction.isHighlyTransitive_def`,
  `PaperLib.MulAction.isHighlyTransitive_iff`,
  `PaperLib.MulAction.IsHighlyTransitive.to_isMultiplyPretransitive`,
  `PaperLib.MulAction.isHighlyTransitive_of_surjective`,
  `PaperLib.MulAction.isHighlyTransitive_congr`.
- `PaperLib.Group.IsHighlyTransitive`, `PaperLib.Group.isHighlyTransitive_def`,
  `PaperLib.Group.isHighlyTransitive_iff`, `PaperLib.Group.isHighlyTransitive_of_equiv_nat`,
  `PaperLib.MulEquiv.isHighlyTransitive_iff`.
- `PaperLib.Group.isMixedIdentityFree_of_isHighlyTransitive_of_forall_infinite_compl_fixedBy`,
  `PaperLib.Group.isMixedIdentityFree_of_isHighlyTransitive_of_toPermHom_disjoint`,
  `PaperLib.Group.isMixedIdentityFree_of_isHighlyTransitive_subgroup`,
  `PaperLib.Group.isMixedIdentityFree_of_isHighlyTransitive_mulOpposite`.
- `PaperLib.Equiv.Perm.instIsHighlyTransitive`, `PaperLib.Equiv.Perm.isHighlyTransitive_nat`,
  `PaperLib.Equiv.Perm.isHighlyTransitive_finitary_nat`,
  `PaperLib.Equiv.Perm.not_isMixedIdentityFree_of_nontrivial`,
  `PaperLib.Equiv.Perm.not_isMixedIdentityFree_finitary_nat`.

## References

* M. Hull and D. Osin, *Transitivity degrees of countable groups and acylindrical hyperbolicity*,
  Israel J. Math. 216 (2016), 307–353, doi:10.1007/s11856-016-1411-9.
* P. J. Cameron, *Oligomorphic Permutation Groups*, London Mathematical Society Lecture Note
  Series 152, Cambridge University Press, Cambridge, 1990, doi:10.1017/cbo9780511549809.
* H. Wielandt, *Finite Permutation Groups*, Academic Press, New York, 1964.
* B. Jacobson, *A mixed identity-free elementary amenable group*, Comm. Algebra 48 (2020),
  4951–4961, doi:10.1080/00927872.2020.1797073.
-/

public section

open scoped commutatorElement Monoid.Coprod Pointwise

namespace PaperLib

namespace MulAction

open _root_.MulAction

section HighlyTransitive

/-- A group action `MulAction G α` is *highly transitive* if it is `n`-pretransitive for every
natural number `n`. -/
class IsHighlyTransitive (G α : Type*) [_root_.Group G] [_root_.MulAction G α] : Prop where
  /-- A highly transitive action is `n`-pretransitive for every `n : ℕ`. -/
  isMultiplyPretransitive : ∀ n : ℕ, IsMultiplyPretransitive G α n

/-- Characterization of `PaperLib.MulAction.IsHighlyTransitive`. -/
@[grind =]
lemma isHighlyTransitive_iff {G α : Type*} [_root_.Group G] [_root_.MulAction G α] :
    IsHighlyTransitive G α ↔ ∀ n : ℕ, IsMultiplyPretransitive G α n :=
  ⟨fun h ↦ h.isMultiplyPretransitive, fun h ↦ ⟨h⟩⟩

/-- Equational unfolding of `PaperLib.MulAction.IsHighlyTransitive`. -/
lemma isHighlyTransitive_def {G α : Type*} [_root_.Group G] [_root_.MulAction G α] :
    IsHighlyTransitive G α = ∀ n : ℕ, IsMultiplyPretransitive G α n :=
  propext isHighlyTransitive_iff

/-- Every highly transitive action is `n`-pretransitive for each `n : ℕ`. -/
scoped instance IsHighlyTransitive.to_isMultiplyPretransitive {G α : Type*} [_root_.Group G]
    [_root_.MulAction G α] [h : IsHighlyTransitive G α] (n : ℕ) :
    IsMultiplyPretransitive G α n :=
  h.isMultiplyPretransitive n

/-- High transitivity descends along a surjective equivariant map. -/
theorem isHighlyTransitive_of_surjective {G₁ G₂ α₁ α₂ : Type*}
    [_root_.Group G₁] [_root_.Group G₂] [_root_.MulAction G₁ α₁] [_root_.MulAction G₂ α₂]
    {σ : G₁ → G₂} (f : α₁ →ₑ[σ] α₂) (hf : Function.Surjective f)
    [IsHighlyTransitive G₁ α₁] : IsHighlyTransitive G₂ α₂ :=
  ⟨fun n ↦ @IsPretransitive.of_embedding G₁ α₁ _ _ G₂ α₂ _ _ σ f (Fin n) hf
    (IsHighlyTransitive.to_isMultiplyPretransitive n)⟩

/-- High transitivity is invariant under equivariant bijections paired with group isomorphisms. -/
theorem isHighlyTransitive_congr {G₁ G₂ α₁ α₂ : Type*}
    [_root_.Group G₁] [_root_.Group G₂] [_root_.MulAction G₁ α₁] [_root_.MulAction G₂ α₂]
    (e : G₁ ≃* G₂) (f : α₁ ≃ α₂)
    (hf : ∀ (g : G₁) (x : α₁), f (g • x) = e g • f x) :
    IsHighlyTransitive G₁ α₁ ↔ IsHighlyTransitive G₂ α₂ := by
  let fHom : α₁ →ₑ[e] α₂ := ⟨f, hf⟩
  have hiff : ∀ n : ℕ,
      IsMultiplyPretransitive G₁ α₁ n ↔ IsMultiplyPretransitive G₂ α₂ n :=
    fun n ↦ IsPretransitive.of_embedding_congr (f := fHom) (n := Fin n) e.surjective f.bijective
  simp only [isHighlyTransitive_iff]
  exact ⟨fun h n ↦ (hiff n).mp (h n), fun h n ↦ (hiff n).mpr (h n)⟩

end HighlyTransitive

end MulAction

namespace Group

open _root_.Group

section HighlyTransitiveGroup

/-- A group $G$ is *highly transitive* if it admits a faithful, highly transitive action on
$\mathbb{N}$. -/
@[expose] def IsHighlyTransitive (G : Type*) [_root_.Group G] : Prop :=
  ∃ (_ : _root_.MulAction G ℕ), FaithfulSMul G ℕ ∧ PaperLib.MulAction.IsHighlyTransitive G ℕ

/-- Definitional unfolding of `PaperLib.Group.IsHighlyTransitive`. -/
lemma isHighlyTransitive_def (G : Type*) [_root_.Group G] :
    IsHighlyTransitive G =
      ∃ (_ : _root_.MulAction G ℕ), FaithfulSMul G ℕ ∧ PaperLib.MulAction.IsHighlyTransitive G ℕ :=
  rfl

/-- Characterization of `PaperLib.Group.IsHighlyTransitive`. -/
@[grind =]
lemma isHighlyTransitive_iff {G : Type*} [_root_.Group G] :
    IsHighlyTransitive G ↔
      ∃ (_ : _root_.MulAction G ℕ), FaithfulSMul G ℕ ∧ PaperLib.MulAction.IsHighlyTransitive G ℕ :=
  Iff.rfl

/-- Any group acting faithfully and highly transitively on a countable infinite type `α` equipped
with an equivalence `α ≃ ℕ` is highly transitive. -/
theorem isHighlyTransitive_of_equiv_nat {G α : Type*} [_root_.Group G] [_root_.MulAction G α]
    [FaithfulSMul G α] [PaperLib.MulAction.IsHighlyTransitive G α] (e : α ≃ ℕ) :
    IsHighlyTransitive G := by
  let act : _root_.MulAction G ℕ :=
    { smul := fun g n ↦ e (g • e.symm n)
      one_smul := fun n ↦ by change e ((1 : G) • e.symm n) = n; simp
      mul_smul := fun g h n ↦ by
        change e ((g * h) • e.symm n) = e (g • e.symm (e (h • e.symm n)))
        simp [mul_smul] }
  have hfaith : @FaithfulSMul G ℕ act.toSMul :=
    @FaithfulSMul.mk G ℕ act.toSMul fun {g h} hgh ↦
      eq_of_smul_eq_smul (α := α) fun x ↦ by
        have h' : e (g • e.symm (e x)) = e (h • e.symm (e x)) := hgh (e x)
        simpa using e.injective h'
  have hht : @PaperLib.MulAction.IsHighlyTransitive G ℕ _ act :=
    (@PaperLib.MulAction.isHighlyTransitive_congr G G α ℕ _ _ _ act
      (MulEquiv.refl G) e (fun g x ↦ by
        change e (g • x) = e (g • e.symm (e x))
        simp)).mp inferInstance
  exact ⟨act, hfaith, hht⟩

end HighlyTransitiveGroup

end Group

namespace MulEquiv

private lemma isHighlyTransitive_of_mulEquiv {A B : Type*} [_root_.Group A] [_root_.Group B]
    (e : A ≃* B) (hA : Group.IsHighlyTransitive A) : Group.IsHighlyTransitive B := by
  obtain ⟨actA, hfaithA, hhtA⟩ := hA
  let actB : _root_.MulAction B ℕ :=
    { smul := fun b n ↦ @HSMul.hSMul A ℕ ℕ (@instHSMul A ℕ actA.toSMul) (e.symm b) n
      one_smul := fun n ↦ by
        change @HSMul.hSMul A ℕ ℕ (@instHSMul A ℕ actA.toSMul) (e.symm 1) n = n
        rw [map_one]
        exact actA.one_smul n
      mul_smul := fun b₁ b₂ n ↦ by
        change @HSMul.hSMul A ℕ ℕ (@instHSMul A ℕ actA.toSMul) (e.symm (b₁ * b₂)) n =
          @HSMul.hSMul A ℕ ℕ (@instHSMul A ℕ actA.toSMul) (e.symm b₁)
            (@HSMul.hSMul A ℕ ℕ (@instHSMul A ℕ actA.toSMul) (e.symm b₂) n)
        rw [map_mul]
        exact actA.mul_smul (e.symm b₁) (e.symm b₂) n }
  have hfaithB : @FaithfulSMul B ℕ actB.toSMul :=
    @FaithfulSMul.mk B ℕ actB.toSMul fun {b₁ b₂} hb ↦
      e.symm.injective <|
        @eq_of_smul_eq_smul A ℕ actA.toSMul hfaithA (e.symm b₁) (e.symm b₂) hb
  have hhtB : @PaperLib.MulAction.IsHighlyTransitive B ℕ _ actB :=
    (@PaperLib.MulAction.isHighlyTransitive_congr A B ℕ ℕ _ _ actA actB e (Equiv.refl ℕ)
      fun a n ↦ by
        change @HSMul.hSMul A ℕ ℕ (@instHSMul A ℕ actA.toSMul) a n =
          @HSMul.hSMul A ℕ ℕ (@instHSMul A ℕ actA.toSMul) (e.symm (e a)) n
        rw [e.symm_apply_apply]).mp hhtA
  exact ⟨actB, hfaithB, hhtB⟩

/-- Being a highly transitive group is invariant under group isomorphism. -/
theorem isHighlyTransitive_iff {G H : Type*} [_root_.Group G] [_root_.Group H] (e : G ≃* H) :
    Group.IsHighlyTransitive G ↔ Group.IsHighlyTransitive H :=
  ⟨isHighlyTransitive_of_mulEquiv e, isHighlyTransitive_of_mulEquiv e.symm⟩

end MulEquiv

namespace Group

open _root_.Group
open _root_.MulAction

section HullOsin

universe u

private abbrev HullFactor (G : Type u) (b : Bool) : Type u :=
  bif b then G else ULift.{u} (Multiplicative ℤ)

private instance (priority := 10) instGroupHullFactor (G : Type u) [_root_.Group G] :
    ∀ b : Bool, _root_.Group (HullFactor G b)
  | true => ‹_root_.Group G›
  | false => (inferInstance : _root_.Group (ULift.{u} (Multiplicative ℤ)))

private instance (priority := 10) instDecidableEqHullFactor (G : Type u) [DecidableEq G] :
    ∀ b : Bool, DecidableEq (HullFactor G b)
  | true => ‹DecidableEq G›
  | false => (inferInstance : DecidableEq (ULift.{u} (Multiplicative ℤ)))

private def uliftMulEquiv (M : Type*) [Monoid M] : ULift.{u} M ≃* M where
  toEquiv := Equiv.ulift
  map_mul' _ _ := rfl

private def coprodEquivCoprodI (G : Type u) [_root_.Group G] :
    G ∗ Multiplicative ℤ ≃* Monoid.CoprodI (HullFactor G) :=
  MonoidHom.toMulEquiv
    (Monoid.Coprod.lift
      (Monoid.CoprodI.of (M := HullFactor G) (i := true))
      ((Monoid.CoprodI.of (M := HullFactor G) (i := false)).comp
        (uliftMulEquiv (Multiplicative ℤ)).symm.toMonoidHom))
    (Monoid.CoprodI.lift fun b ↦ match b with
      | true => Monoid.Coprod.inl
      | false => Monoid.Coprod.inr.comp (uliftMulEquiv (Multiplicative ℤ)).toMonoidHom)
    (Monoid.Coprod.hom_ext
      (by ext a; simp)
      (by ext; simp [uliftMulEquiv]))
    (Monoid.CoprodI.ext_hom _ _ fun b ↦ by
      cases b <;> ext x <;> simp [uliftMulEquiv])

private def evalFactor {G : Type u} [_root_.Group G] (g : G) : ∀ b : Bool, HullFactor G b →* G
  | true => MonoidHom.id G
  | false => (zpowersHom G g).comp (uliftMulEquiv (Multiplicative ℤ)).toMonoidHom

private lemma evalFactor_true {G : Type u} [_root_.Group G] (g : G) (a : G) :
    evalFactor g true a = a := rfl

private lemma evalFactor_false {G : Type u} [_root_.Group G] (g : G)
    (k : ULift.{u} (Multiplicative ℤ)) :
    evalFactor g false k = g ^ k.down.toAdd := rfl

private lemma lift_evalFactor_coprodEquivCoprodI {G : Type u} [_root_.Group G]
    (w : G ∗ Multiplicative ℤ) (g : G) :
    Monoid.CoprodI.lift (evalFactor g) (coprodEquivCoprodI G w) = mixedIdentityEval w g := by
  have h : (Monoid.CoprodI.lift (evalFactor g)).comp (coprodEquivCoprodI G).toMonoidHom =
      mixedIdentityEvalHom g := by
    apply Monoid.Coprod.hom_ext
    · ext a; simp [coprodEquivCoprodI, evalFactor_true]
    · ext; simp [coprodEquivCoprodI, evalFactor]
  exact DFunLike.congr_fun h w

private def evalFactorWord {G : Type u} [_root_.Group G]
    (M : List (Σ b : Bool, HullFactor G b)) (g : G) : G :=
  (M.reverse.map fun l ↦ evalFactor g l.1 l.2).prod

private lemma evalFactorWord_cons {G : Type u} [_root_.Group G]
    (l : Σ b : Bool, HullFactor G b) (M : List (Σ b : Bool, HullFactor G b)) (g : G) :
    evalFactorWord (l :: M) g = evalFactorWord M g * evalFactor g l.1 l.2 := by
  simp [evalFactorWord]

private lemma zpow_smul_eq_of_chain {G α : Type*} [_root_.Group G] [_root_.MulAction G α]
    (g : G) (Y : List α) (u v : α)
    (hchain : ∀ p ∈ (u :: Y).zip (Y ++ [v]), g • p.1 = p.2) :
    g ^ (Y.length + 1) • u = v := by
  induction Y generalizing u with
  | nil =>
    have h0 : g • u = v := hchain (u, v) (by simp)
    simpa using h0
  | cons y Y' ih =>
    have hhead : g • u = y := hchain (u, y) (by simp)
    have htail : g ^ (Y'.length + 1) • y = v :=
      ih y fun p hp ↦ hchain p (by simp [hp])
    calc
      g ^ ((y :: Y').length + 1) • u = g ^ (Y'.length + 1) • (g • u) := by
        simp [pow_succ, mul_smul]
      _ = v := by rw [hhead, htail]

private lemma exists_fresh_list {α : Type*} [Infinite α] :
    ∀ (n : ℕ) (S : Finset α),
      ∃ Y : List α, Y.length = n ∧ Y.Nodup ∧ ∀ y ∈ Y, y ∉ S
  | 0, _ => ⟨[], rfl, List.nodup_nil, by simp⟩
  | n + 1, S => by
    classical
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset S
    obtain ⟨Y, hlen, hnodup, hfresh⟩ := exists_fresh_list n (insert y S)
    refine ⟨y :: Y, by simp [hlen], List.nodup_cons.mpr ⟨?_, hnodup⟩, ?_⟩
    · intro hyY
      exact hfresh y hyY (Finset.mem_insert_self y S)
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hzY
      · exact hy
      · exact Finset.notMem_mono (Finset.subset_insert y S) (hfresh z hzY)

private lemma hullOsin_false_step_end {G : Type u} {α : Type*} [_root_.Group G]
    [_root_.MulAction G α] [Infinite α] (k : ULift.{u} (Multiplicative ℤ)) (hk : k ≠ 1)
    (u x₀ : α) (D R : List α)
    (hD : D.Nodup) (hR : R.Nodup) (hlen : D.length = R.length)
    (huD : u ∉ D) (huR : u ∉ R) :
    ∃ D' R' : List α, ∃ v : α, D'.Nodup ∧ R'.Nodup ∧ D'.length = R'.length ∧
      D.zip R ⊆ D'.zip R' ∧ v ≠ x₀ ∧
      ∀ g : G, (∀ p ∈ D'.zip R', g • p.1 = p.2) →
        evalFactor g false k • u = v := by
  classical
  let S : Finset α := D.toFinset ∪ R.toFinset ∪ {u, x₀}
  obtain ⟨v, hvS⟩ := Infinite.exists_notMem_finset S
  have hne_z : k.down.toAdd ≠ 0 := by
    intro h0
    apply hk
    ext
    exact toAdd_eq_zero.mp h0
  let m : ℕ := k.down.toAdd.natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr hne_z
  obtain ⟨Y, hYlen, hYnodup, hYfresh⟩ := exists_fresh_list (m - 1) (insert v S)
  have huS : u ∈ S := by simp [S]
  have hx₀S : x₀ ∈ S := by simp [S]
  have hv_ne_x₀ : v ≠ x₀ := fun h ↦ hvS (h ▸ hx₀S)
  have hvD : v ∉ D := fun h ↦ hvS (by simp [S, h])
  have hvR : v ∉ R := fun h ↦ hvS (by simp [S, h])
  have hvY : v ∉ Y := fun h ↦ hYfresh v h (Finset.mem_insert_self v S)
  have hY_S : ∀ y ∈ Y, y ∉ S := fun y hy ↦
    Finset.notMem_mono (Finset.subset_insert v S) (hYfresh y hy)
  rcases lt_or_gt_of_ne hne_z with hk_neg | hk_pos
  · let ΔD : List α := v :: Y
    let ΔR : List α := Y ++ [u]
    refine ⟨D ++ ΔD, R ++ ΔR, v, ?_, ?_, ?_, ?_, hv_ne_x₀, ?_⟩
    · refine hD.append (List.nodup_cons.mpr ⟨hvY, hYnodup⟩) fun x hxD hxΔ ↦ ?_
      rcases List.mem_cons.mp hxΔ with rfl | hxY
      · exact hvD hxD
      · exact hY_S x hxY (by simp [S, hxD])
    · refine hR.append (hYnodup.append (List.nodup_singleton u) (by
        simp only [List.disjoint_singleton]
        exact fun h ↦ hY_S u h huS)) fun x hxR hxΔ ↦ ?_
      rcases List.mem_append.mp hxΔ with hxY | hxU
      · exact hY_S x hxY (by simp [S, hxR])
      · exact huR ((List.mem_singleton.mp hxU) ▸ hxR)
    · simp [ΔD, ΔR, hlen]
    · intro p hp
      rw [List.zip_append hlen]
      exact List.mem_append_left _ hp
    · intro g hg
      have hsub : ∀ p ∈ ΔD.zip ΔR, g • p.1 = p.2 := fun p hp ↦
        hg p (by rw [List.zip_append hlen]; exact List.mem_append_right _ hp)
      have hpow : g ^ m • v = u := by
        simpa [m, Nat.sub_add_cancel hm_pos, hYlen] using zpow_smul_eq_of_chain g Y v u hsub
      have hkz : k.down.toAdd = -(m : ℤ) := by
        dsimp [m]
        omega
      rw [evalFactor_false, hkz, zpow_neg, zpow_natCast, inv_smul_eq_iff, hpow]
  · let ΔD : List α := u :: Y
    let ΔR : List α := Y ++ [v]
    refine ⟨D ++ ΔD, R ++ ΔR, v, ?_, ?_, ?_, ?_, hv_ne_x₀, ?_⟩
    · refine hD.append (List.nodup_cons.mpr ⟨fun huY ↦ hY_S u huY huS, hYnodup⟩)
        fun x hxD hxΔ ↦ ?_
      rcases List.mem_cons.mp hxΔ with rfl | hxY
      · exact huD hxD
      · exact hY_S x hxY (by simp [S, hxD])
    · refine hR.append (hYnodup.append (List.nodup_singleton v) (by
        simp only [List.disjoint_singleton]
        exact hvY)) fun x hxR hxΔ ↦ ?_
      rcases List.mem_append.mp hxΔ with hxY | hxV
      · exact hY_S x hxY (by simp [S, hxR])
      · exact hvR ((List.mem_singleton.mp hxV) ▸ hxR)
    · simp [ΔD, ΔR, hlen]
    · intro p hp
      rw [List.zip_append hlen]
      exact List.mem_append_left _ hp
    · intro g hg
      have hsub : ∀ p ∈ ΔD.zip ΔR, g • p.1 = p.2 := fun p hp ↦
        hg p (by rw [List.zip_append hlen]; exact List.mem_append_right _ hp)
      have hpow : g ^ m • u = v := by
        simpa [m, Nat.sub_add_cancel hm_pos, hYlen] using zpow_smul_eq_of_chain g Y u v hsub
      have hkz : k.down.toAdd = (m : ℤ) := by
        dsimp [m]
        omega
      rw [evalFactor_false, hkz, zpow_natCast, hpow]

private lemma hullOsin_false_true_step {G : Type u} {α : Type*} [_root_.Group G]
    [_root_.MulAction G α] [Infinite α]
    (hinf : ∀ g : G, g ≠ 1 → (_root_.MulAction.fixedBy α g)ᶜ.Infinite)
    (k : ULift.{u} (Multiplicative ℤ)) (hk : k ≠ 1) (a : G) (ha : a ≠ 1)
    (u x₀ : α) (D R : List α)
    (hD : D.Nodup) (hR : R.Nodup) (hlen : D.length = R.length)
    (huD : u ∉ D) (huR : u ∉ R) :
    ∃ D' R' : List α, ∃ w : α, D'.Nodup ∧ R'.Nodup ∧ D'.length = R'.length ∧
      D.zip R ⊆ D'.zip R' ∧ w ∉ D' ∧ w ∉ R' ∧ w ≠ x₀ ∧
      ∀ g : G, (∀ p ∈ D'.zip R', g • p.1 = p.2) →
        a • (evalFactor g false k • u) = w := by
  classical
  let S : Finset α := D.toFinset ∪ R.toFinset ∪ {u, x₀}
  let bad : Finset α := S ∪ S.image (a⁻¹ • ·)
  obtain ⟨v, hv⟩ := ((hinf a ha).sdiff bad.finite_toSet).nonempty
  rw [Set.mem_sdiff, Set.mem_compl_iff, _root_.MulAction.mem_fixedBy, Finset.mem_coe] at hv
  have hv_fix : a • v ≠ v := hv.1
  have hv_bad : v ∉ bad := hv.2
  have hvS : v ∉ S := fun h ↦ hv_bad (Finset.mem_union_left _ h)
  have haw_S : a • v ∉ S := fun h ↦ hv_bad (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨a • v, h, by simp⟩))
  have hne_z : k.down.toAdd ≠ 0 := by
    intro h0
    apply hk
    ext
    exact toAdd_eq_zero.mp h0
  let m : ℕ := k.down.toAdd.natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr hne_z
  obtain ⟨Y, hYlen, hYnodup, hYfresh⟩ :=
    exists_fresh_list (m - 1) (insert (a • v) (insert v S))
  have huS : u ∈ S := by simp [S]
  have hx₀S : x₀ ∈ S := by simp [S]
  have hvD : v ∉ D := fun h ↦ hvS (by simp [S, h])
  have hvR : v ∉ R := fun h ↦ hvS (by simp [S, h])
  have haw_ne_x₀ : a • v ≠ x₀ := fun h ↦ haw_S (h ▸ hx₀S)
  have haw_ne_u : a • v ≠ u := fun h ↦ haw_S (h ▸ huS)
  have haw_D : a • v ∉ D := fun h ↦ haw_S (by simp [S, h])
  have haw_R : a • v ∉ R := fun h ↦ haw_S (by simp [S, h])
  have hvY : v ∉ Y :=
    fun h ↦ hYfresh v h (Finset.mem_insert_of_mem (Finset.mem_insert_self v S))
  have haw_Y : a • v ∉ Y := fun h ↦ hYfresh (a • v) h (Finset.mem_insert_self (a • v) _)
  have hY_S : ∀ y ∈ Y, y ∉ S := fun y hy ↦
    Finset.notMem_mono (Finset.Subset.trans (Finset.subset_insert v S) (Finset.subset_insert _ _))
      (hYfresh y hy)
  rcases lt_or_gt_of_ne hne_z with hk_neg | hk_pos
  · let ΔD : List α := v :: Y
    let ΔR : List α := Y ++ [u]
    refine ⟨D ++ ΔD, R ++ ΔR, a • v, ?_, ?_, ?_, ?_, ?_, ?_, haw_ne_x₀, ?_⟩
    · refine hD.append (List.nodup_cons.mpr ⟨hvY, hYnodup⟩) fun x hxD hxΔ ↦ ?_
      rcases List.mem_cons.mp hxΔ with rfl | hxY
      · exact hvD hxD
      · exact hY_S x hxY (by simp [S, hxD])
    · refine hR.append (hYnodup.append (List.nodup_singleton u) (by
        simp only [List.disjoint_singleton]
        exact fun h ↦ hY_S u h huS)) fun x hxR hxΔ ↦ ?_
      rcases List.mem_append.mp hxΔ with hxY | hxU
      · exact hY_S x hxY (by simp [S, hxR])
      · exact huR ((List.mem_singleton.mp hxU) ▸ hxR)
    · simp [ΔD, ΔR, hlen]
    · intro p hp
      rw [List.zip_append hlen]
      exact List.mem_append_left _ hp
    · simp [ΔD, haw_D, hv_fix, haw_Y]
    · simp [ΔR, haw_R, haw_Y, haw_ne_u]
    · intro g hg
      have hsub : ∀ p ∈ ΔD.zip ΔR, g • p.1 = p.2 := fun p hp ↦
        hg p (by rw [List.zip_append hlen]; exact List.mem_append_right _ hp)
      have hpow : g ^ m • v = u := by
        simpa [m, Nat.sub_add_cancel hm_pos, hYlen] using zpow_smul_eq_of_chain g Y v u hsub
      have hkz : k.down.toAdd = -(m : ℤ) := by
        dsimp [m]
        omega
      rw [evalFactor_false, hkz, zpow_neg, zpow_natCast, inv_smul_eq_iff.mpr hpow.symm]
  · let ΔD : List α := u :: Y
    let ΔR : List α := Y ++ [v]
    refine ⟨D ++ ΔD, R ++ ΔR, a • v, ?_, ?_, ?_, ?_, ?_, ?_, haw_ne_x₀, ?_⟩
    · refine hD.append (List.nodup_cons.mpr ⟨fun huY ↦ hY_S u huY huS, hYnodup⟩)
        fun x hxD hxΔ ↦ ?_
      rcases List.mem_cons.mp hxΔ with rfl | hxY
      · exact huD hxD
      · exact hY_S x hxY (by simp [S, hxD])
    · refine hR.append (hYnodup.append (List.nodup_singleton v) (by
        simp only [List.disjoint_singleton]
        exact hvY)) fun x hxR hxΔ ↦ ?_
      rcases List.mem_append.mp hxΔ with hxY | hxV
      · exact hY_S x hxY (by simp [S, hxR])
      · exact hvR ((List.mem_singleton.mp hxV) ▸ hxR)
    · simp [ΔD, ΔR, hlen]
    · intro p hp
      rw [List.zip_append hlen]
      exact List.mem_append_left _ hp
    · simp [ΔD, haw_D, haw_ne_u, haw_Y]
    · simp [ΔR, haw_R, haw_Y, hv_fix]
    · intro g hg
      have hsub : ∀ p ∈ ΔD.zip ΔR, g • p.1 = p.2 := fun p hp ↦
        hg p (by rw [List.zip_append hlen]; exact List.mem_append_right _ hp)
      have hpow : g ^ m • u = v := by
        simpa [m, Nat.sub_add_cancel hm_pos, hYlen] using zpow_smul_eq_of_chain g Y u v hsub
      have hkz : k.down.toAdd = (m : ℤ) := by
        dsimp [m]
        omega
      rw [evalFactor_false, hkz, zpow_natCast, hpow]

private lemma hullOsin_induction {G : Type u} {α : Type*} [_root_.Group G] [_root_.MulAction G α]
    [Infinite α] (hinf : ∀ g : G, g ≠ 1 → (_root_.MulAction.fixedBy α g)ᶜ.Infinite) (x₀ : α) :
    ∀ n : ℕ, ∀ (M : List (Σ b : Bool, HullFactor G b)),
      M.length ≤ n → (hM_ne : M ≠ []) → (M.head hM_ne).1 = false →
      (∀ l ∈ M, l.2 ≠ 1) → (M.IsChain fun l l' ↦ l.1 ≠ l'.1) →
      ∀ (u : α) (D R : List α), D.Nodup → R.Nodup → D.length = R.length →
        u ∉ D → u ∉ R →
      ∃ D' R' : List α, ∃ v : α, D'.Nodup ∧ R'.Nodup ∧ D'.length = R'.length ∧
        D.zip R ⊆ D'.zip R' ∧ v ≠ x₀ ∧
        ∀ g : G, (∀ p ∈ D'.zip R', g • p.1 = p.2) →
          evalFactorWord M g • u = v
  | 0, M, hlenM, hM_ne, _, _, _, _, _, _, _, _, _, _, _ => by
    have : M = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlenM)
    exact absurd this hM_ne
  | n + 1, M, hlenM, hM_ne, hM_head, hM_one, hM_chain, u, D, R, hD, hR, hDRlen, huD, huR => by
    rcases M with _ | ⟨⟨b₁, x₁⟩, M₁⟩
    · exact absurd rfl hM_ne
    · simp only [List.head_cons] at hM_head
      subst b₁
      have hx₁ : (x₁ : ULift.{u} (Multiplicative ℤ)) ≠ 1 :=
        hM_one ⟨false, x₁⟩ List.mem_cons_self
      rcases M₁ with _ | ⟨⟨b₂, x₂⟩, M₂⟩
      · obtain ⟨D', R', v, hD', hR', hDRlen', hsub, hvx₀, hstep⟩ :=
          hullOsin_false_step_end x₁ hx₁ u x₀ D R hD hR hDRlen huD huR
        refine ⟨D', R', v, hD', hR', hDRlen', hsub, hvx₀, fun g hg ↦ ?_⟩
        simpa [evalFactorWord] using hstep g hg
      · have hb₂ : b₂ = true := by
          have hch := (List.isChain_cons_cons.mp hM_chain).1
          cases b₂ <;> simp_all
        subst hb₂
        have hx₂ : (x₂ : G) ≠ 1 :=
          hM_one ⟨true, x₂⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨D₁, R₁, w, hD₁, hR₁, hDRlen₁, hsub₁,
            hwD₁, hwR₁, hwx₀, hstep₁⟩ :=
          hullOsin_false_true_step hinf x₁ hx₁ x₂ hx₂ u x₀ D R
            hD hR hDRlen huD huR
        rcases M₂ with _ | ⟨l₃, M₃⟩
        · refine ⟨D₁, R₁, w, hD₁, hR₁, hDRlen₁, hsub₁, hwx₀, fun g hg ↦ ?_⟩
          rw [evalFactorWord_cons, evalFactorWord_cons, mul_assoc, mul_smul]
          have h0 : evalFactorWord [] g = 1 := rfl
          rw [h0, one_smul, mul_smul, evalFactor_true]
          exact hstep₁ g hg
        · have hl₃ : l₃.1 = false := by
            have hch := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hM_chain).2).1
            cases hl : l₃.1 <;> simp_all
          have hM₂_len : (l₃ :: M₃).length ≤ n := by
            simp only [List.length_cons] at hlenM ⊢
            omega
          have hM₂_one : ∀ l ∈ l₃ :: M₃, l.2 ≠ 1 := fun l hl ↦
            hM_one l (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl))
          have hM₂_chain : (l₃ :: M₃).IsChain fun l l' ↦ l.1 ≠ l'.1 :=
            (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hM_chain).2).2
          obtain ⟨D', R', v, hD', hR', hDRlen', hsub₂, hvx₀, hstep₂⟩ :=
            hullOsin_induction hinf x₀ n (l₃ :: M₃) hM₂_len (List.cons_ne_nil _ _) hl₃
              hM₂_one hM₂_chain w D₁ R₁ hD₁ hR₁ hDRlen₁ hwD₁ hwR₁
          refine ⟨D', R', v, hD', hR', hDRlen', fun p hp ↦ hsub₂ (hsub₁ hp), hvx₀,
            fun g hg ↦ ?_⟩
          rw [evalFactorWord_cons, evalFactorWord_cons, mul_assoc, mul_smul, mul_smul]
          have h2 : evalFactor g true x₂ • (evalFactor g false x₁ • u) = w := by
            rw [evalFactor_true]
            exact hstep₁ g fun p hp ↦ hg p (hsub₂ hp)
          rw [h2]
          exact hstep₂ g hg

private lemma exists_smul_zip_eq {G α : Type*} [_root_.Group G] [_root_.MulAction G α]
    [PaperLib.MulAction.IsHighlyTransitive G α] {D R : List α}
    (hD : D.Nodup) (hR : R.Nodup) (hDRlen : D.length = R.length) :
    ∃ g : G, ∀ p ∈ D.zip R, g • p.1 = p.2 := by
  let embD : Fin D.length ↪ α :=
    ⟨fun i ↦ D[i.1], fun i j hij ↦ Fin.ext ((hD.getElem_inj_iff).mp hij)⟩
  let embR : Fin D.length ↪ α :=
    ⟨fun i ↦ R[i.1], fun i j hij ↦ Fin.ext ((hR.getElem_inj_iff).mp
      (by simpa [hDRlen] using hij))⟩
  have : _root_.MulAction.IsMultiplyPretransitive G α D.length :=
    PaperLib.MulAction.IsHighlyTransitive.to_isMultiplyPretransitive D.length
  obtain ⟨g, hg⟩ := _root_.MulAction.exists_smul_eq G embD embR
  refine ⟨g, fun p hp ↦ ?_⟩
  obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hp
  have hiD : i < D.length := by
    rw [List.length_zip, ← hDRlen, min_self] at hi
    exact hi
  have hgi : g • D[i] = R[i] := by
    have h1 : (g • embD) ⟨i, hiD⟩ = embR ⟨i, hiD⟩ := by rw [hg]
    rw [smul_apply] at h1
    exact h1
  rw [← hpi, List.getElem_zip]
  exact hgi

/-- **Hull–Osin MIF criterion**: if a group $G$ acts highly transitively on an infinite set
$\alpha$ and every nonidentity element $g \in G$ has infinite support
(`(MulAction.fixedBy α g)ᶜ.Infinite`), then $G$ is mixed-identity-free
(`PaperLib.Group.IsMixedIdentityFree G`). -/
theorem isMixedIdentityFree_of_isHighlyTransitive_of_forall_infinite_compl_fixedBy
    {G : Type u} {α : Type*} [_root_.Group G] [_root_.MulAction G α] [Infinite α]
    [PaperLib.MulAction.IsHighlyTransitive G α]
    (hinf : ∀ g : G, g ≠ 1 → (_root_.MulAction.fixedBy α g)ᶜ.Infinite) :
    IsMixedIdentityFree G := by
  classical
  rw [isMixedIdentityFree_iff_forall_ne_one]
  intro w hw
  let cw : Monoid.CoprodI (HullFactor G) := coprodEquivCoprodI G w
  have hcw : cw ≠ 1 := by
    simpa [cw, map_eq_one_iff _ (coprodEquivCoprodI G).injective] using hw
  let rwWord := Monoid.CoprodI.Word.equiv cw
  have hrw_ne : rwWord.toList ≠ [] := by
    intro hnil
    apply hcw
    have h1 : rwWord = Monoid.CoprodI.Word.empty := Monoid.CoprodI.Word.ext hnil
    calc
      cw = (Monoid.CoprodI.Word.equiv (M := HullFactor G)).symm rwWord :=
        ((Monoid.CoprodI.Word.equiv).symm_apply_apply cw).symm
      _ = Monoid.CoprodI.Word.empty.prod := by rw [h1]; rfl
      _ = 1 := Monoid.CoprodI.Word.prod_empty
  have heval : ∀ g : G, mixedIdentityEval w g = evalFactorWord rwWord.toList.reverse g := by
    intro g
    rw [← lift_evalFactor_coprodEquivCoprodI, evalFactorWord, List.reverse_reverse]
    have hprod : cw = rwWord.prod := ((Monoid.CoprodI.Word.equiv).symm_apply_apply cw).symm
    change Monoid.CoprodI.lift (evalFactor g) cw = _
    rw [hprod, Monoid.CoprodI.Word.prod, map_list_prod, List.map_map]
    rfl
  set M : List (Σ b : Bool, HullFactor G b) := rwWord.toList.reverse
  have hM_ne : M ≠ [] := List.reverse_ne_nil_iff.mpr hrw_ne
  have hM_one : ∀ l ∈ M, l.2 ≠ 1 := fun l hl ↦
    rwWord.ne_one l (List.mem_reverse.mp hl)
  have hM_chain : M.IsChain fun l l' ↦ l.1 ≠ l'.1 :=
    List.isChain_reverse.mpr (rwWord.chain_ne.imp fun {_ _} h ↦ h.symm)
  obtain ⟨x₀⟩ := ‹Infinite α›.nonempty
  rcases hM : M with _ | ⟨⟨b₀, a₀⟩, M'⟩
  · exact absurd hM hM_ne
  · have hM_one' : ∀ l ∈ ⟨b₀, a₀⟩ :: M', l.2 ≠ 1 := by rwa [← hM]
    have hM_chain' : (⟨b₀, a₀⟩ :: M').IsChain fun l l' ↦ l.1 ≠ l'.1 := by rwa [← hM]
    have hM'_one : ∀ l ∈ M', l.2 ≠ 1 := fun l hl ↦ hM_one' l (List.mem_cons_of_mem _ hl)
    have hM'_chain : M'.IsChain fun l l' ↦ l.1 ≠ l'.1 := hM_chain'.tail
    cases b₀ with
    | true =>
      have ha₀ : (a₀ : G) ≠ 1 := hM_one' ⟨true, a₀⟩ List.mem_cons_self
      rcases hM' : M' with _ | ⟨l₁, M''⟩
      · refine ⟨1, ?_⟩
        rw [heval 1, hM, hM']
        simpa [evalFactorWord, evalFactor_true] using ha₀
      · have hl₁ : l₁.1 = false := by
          have hch := (List.isChain_cons_cons.mp (hM' ▸ hM_chain')).1
          cases hl : l₁.1 <;> simp_all
        have hM''_one : ∀ l ∈ l₁ :: M'', l.2 ≠ 1 := by rwa [← hM']
        have hM''_chain : (l₁ :: M'').IsChain fun l l' ↦ l.1 ≠ l'.1 := by rwa [← hM']
        obtain ⟨D, R, v, hD, hR, hDRlen, _, hvx₀, hmatch⟩ :=
          hullOsin_induction hinf x₀ (l₁ :: M'').length (l₁ :: M'') le_rfl
            (List.cons_ne_nil _ _) hl₁ hM''_one hM''_chain
            (evalFactor 1 true a₀ • x₀) [] [] List.nodup_nil List.nodup_nil rfl
            (by simp) (by simp)
        obtain ⟨g, hzip⟩ := exists_smul_zip_eq (G := G) hD hR hDRlen
        refine ⟨g, fun h1 ↦ hvx₀ ?_⟩
        have hact : mixedIdentityEval w g • x₀ = v := by
          rw [heval g, hM, hM', evalFactorWord_cons, mul_smul]
          have heq : evalFactor g true a₀ • x₀ = evalFactor 1 true a₀ • x₀ := rfl
          rw [heq]
          exact hmatch g hzip
        simpa [h1] using hact.symm
    | false =>
      have hhead : ((⟨false, a₀⟩ :: M').head (List.cons_ne_nil _ _)).1 = false := rfl
      obtain ⟨D, R, v, hD, hR, hDRlen, _, hvx₀, hmatch⟩ :=
        hullOsin_induction hinf x₀ (⟨false, a₀⟩ :: M').length
          (⟨false, a₀⟩ :: M') le_rfl (List.cons_ne_nil _ _) hhead hM_one' hM_chain'
          x₀ [] [] List.nodup_nil List.nodup_nil rfl (by simp) (by simp)
      obtain ⟨g, hzip⟩ := exists_smul_zip_eq (G := G) hD hR hDRlen
      refine ⟨g, fun h1 ↦ hvx₀ ?_⟩
      have hact : mixedIdentityEval w g • x₀ = v := by
        rw [heval g, hM]
        exact hmatch g hzip
      simpa [h1] using hact.symm

/-- Hull–Osin MIF criterion via `MulAction.toPermHom`: a group $G$ acting faithfully and highly
transitively on an infinite set $\alpha$ such that no nonidentity element acts as a finitary
permutation is mixed-identity-free. -/
theorem isMixedIdentityFree_of_isHighlyTransitive_of_toPermHom_disjoint
    {G α : Type*} [_root_.Group G] [_root_.MulAction G α] [Infinite α]
    [PaperLib.MulAction.IsHighlyTransitive G α] [FaithfulSMul G α]
    (hdisj : ∀ g : G, _root_.MulAction.toPermHom G α g ∈ _root_.Equiv.Perm.finitary α → g = 1) :
    IsMixedIdentityFree G := by
  refine isMixedIdentityFree_of_isHighlyTransitive_of_forall_infinite_compl_fixedBy
    (α := α) fun g hg hfin ↦ ?_
  have hmem : _root_.MulAction.toPermHom G α g ∈ _root_.Equiv.Perm.finitary α := by
    rw [_root_.Equiv.Perm.mem_finitary]
    have hfix : _root_.MulAction.fixedBy α (_root_.MulAction.toPermHom G α g) =
        _root_.MulAction.fixedBy α g := by
      ext x
      simp [_root_.MulAction.mem_fixedBy, _root_.Equiv.Perm.smul_def]
    rwa [hfix]
  have h1 : (_root_.MulAction.toPerm g : _root_.Equiv.Perm α) =
      _root_.MulAction.toPerm (1 : G) := by
    change _root_.MulAction.toPermHom G α g = _root_.MulAction.toPermHom G α 1
    rw [hdisj g hmem]
  exact hg (_root_.MulAction.toPerm_injective h1)

/-- Hull–Osin MIF criterion for permutation subgroups: a highly transitive subgroup
$G \le \mathrm{Sym}(\alpha)$ on an infinite set $\alpha$ meeting the finitary symmetric group
trivially ($G \sqcap \mathrm{FSym}(\alpha) = \bot$) is mixed-identity-free. -/
theorem isMixedIdentityFree_of_isHighlyTransitive_subgroup
    {α : Type*} [Infinite α] (G : Subgroup (_root_.Equiv.Perm α))
    [PaperLib.MulAction.IsHighlyTransitive G α] (hdisj : G ⊓ _root_.Equiv.Perm.finitary α = ⊥) :
    IsMixedIdentityFree G := by
  refine isMixedIdentityFree_of_isHighlyTransitive_of_toPermHom_disjoint (α := α) fun g hg ↦ ?_
  have hcoe : _root_.MulAction.toPermHom G α g = (g : _root_.Equiv.Perm α) := by
    ext x
    rfl
  have hmem : (g : _root_.Equiv.Perm α) ∈ G ⊓ _root_.Equiv.Perm.finitary α :=
    ⟨g.2, hcoe ▸ hg⟩
  rw [hdisj, Subgroup.mem_bot] at hmem
  exact Subtype.ext hmem

/-- Hull–Osin MIF criterion for subgroups of `(Equiv.Perm α)ᵐᵒᵖ`: if
`G : Subgroup (Equiv.Perm α)ᵐᵒᵖ` acts highly transitively on an infinite set `α` via
`g • x = (g : (Equiv.Perm α)ᵐᵒᵖ).unop⁻¹ x` and no nonidentity element lies in
`Equiv.Perm.finitary α`, then `G` is mixed-identity-free. -/
theorem isMixedIdentityFree_of_isHighlyTransitive_mulOpposite
    {α : Type*} [Infinite α] (G : Subgroup (_root_.Equiv.Perm α)ᵐᵒᵖ)
    [_root_.MulAction G α] [PaperLib.MulAction.IsHighlyTransitive G α]
    (hsmul : ∀ (g : G) (x : α), g • x = (g : (_root_.Equiv.Perm α)ᵐᵒᵖ).unop⁻¹ x)
    (hdisj : ∀ g : G, g ≠ 1 →
      (g : (_root_.Equiv.Perm α)ᵐᵒᵖ).unop ∉ _root_.Equiv.Perm.finitary α) :
    IsMixedIdentityFree G := by
  refine isMixedIdentityFree_of_isHighlyTransitive_of_forall_infinite_compl_fixedBy
    (α := α) fun g hg hfin ↦ ?_
  apply hdisj g hg
  rw [_root_.Equiv.Perm.mem_finitary]
  have hfix :
      _root_.MulAction.fixedBy α (g : (_root_.Equiv.Perm α)ᵐᵒᵖ).unop =
        _root_.MulAction.fixedBy α g := by
    ext x
    simp only [_root_.MulAction.mem_fixedBy, hsmul, _root_.Equiv.Perm.smul_def]
    constructor
    · intro hx
      have h1 := congrArg (⇑((g : (_root_.Equiv.Perm α)ᵐᵒᵖ).unop⁻¹)) hx
      simpa using h1.symm
    · intro hx
      have h1 := congrArg (⇑((g : (_root_.Equiv.Perm α)ᵐᵒᵖ).unop)) hx
      simpa using h1.symm
  rwa [hfix]

end HullOsin

end Group

namespace Equiv.Perm

open _root_.Equiv.Perm

section Witnesses

/-- The symmetric group `Equiv.Perm α` acts highly transitively on `α`. -/
instance instIsHighlyTransitive (α : Type*) :
    PaperLib.MulAction.IsHighlyTransitive (_root_.Equiv.Perm α) α :=
  ⟨fun n ↦ _root_.Equiv.Perm.isMultiplyPretransitive α n⟩

/-- The symmetric group `Equiv.Perm ℕ` is a highly transitive group. -/
theorem isHighlyTransitive_nat : Group.IsHighlyTransitive (_root_.Equiv.Perm ℕ) :=
  ⟨inferInstance, inferInstance, instIsHighlyTransitive ℕ⟩

/-- The finitary symmetric group `Equiv.Perm.finitary ℕ` is a highly transitive group. -/
theorem isHighlyTransitive_finitary_nat :
    Group.IsHighlyTransitive (_root_.Equiv.Perm.finitary ℕ) := by
  refine ⟨inferInstance, inferInstance, ⟨fun n ↦ ⟨fun x y ↦ ?_⟩⟩⟩
  obtain ⟨σ, hσfin, hσ⟩ := _root_.Equiv.Perm.exists_finite_compl_fixedBy_apply_eq x y
  refine ⟨⟨σ, _root_.Equiv.Perm.mem_finitary.mpr hσfin⟩, ?_⟩
  ext i
  exact hσ i

private def powNeWord {M : Bool → Type*} [∀ b, Monoid (M b)]
    (c : Monoid.CoprodI.NeWord M true false) : ℕ → Monoid.CoprodI.NeWord M true false
  | 0 => c
  | k + 1 => c.append (by decide) (powNeWord c k)

private lemma powNeWord_prod {M : Bool → Type*} [∀ b, Monoid (M b)]
    (c : Monoid.CoprodI.NeWord M true false) :
    ∀ k : ℕ, (powNeWord c k).prod = c.prod ^ (k + 1)
  | 0 => by simp [powNeWord]
  | k + 1 => by simp [powNeWord, powNeWord_prod c k, pow_succ']

private lemma pow_commutator_inl_mixedIdentityGen_ne_one {G : Type*} [_root_.Group G]
    {a : G} (ha : a ≠ 1) {n : ℕ} (hn : 0 < n) :
    ⁅Monoid.Coprod.inl (N := Multiplicative ℤ) a,
      Group.mixedIdentityGen (G := G)⁆ ^ n ≠ 1 := by
  classical
  let φ : G ∗ Multiplicative ℤ ≃* Monoid.CoprodI (Group.HullFactor G) :=
    Group.coprodEquivCoprodI G
  let x : Group.HullFactor G false := ⟨Multiplicative.ofAdd (1 : ℤ)⟩
  have hx : x ≠ (1 : Group.HullFactor G false) := by
    intro h
    have h1 : (1 : ℤ) = 0 := congrArg (fun z : ULift (Multiplicative ℤ) ↦ z.down.toAdd) h
    omega
  let a' : Group.HullFactor G true := a
  have ha' : a' ≠ (1 : Group.HullFactor G true) := ha
  have ha_inv : a'⁻¹ ≠ (1 : Group.HullFactor G true) := inv_ne_one.mpr ha'
  have hx_inv : x⁻¹ ≠ (1 : Group.HullFactor G false) := inv_ne_one.mpr hx
  let c : Monoid.CoprodI.NeWord (Group.HullFactor G) true false :=
    (((Monoid.CoprodI.NeWord.singleton (M := Group.HullFactor G) a' ha').append (by decide)
      (Monoid.CoprodI.NeWord.singleton (M := Group.HullFactor G) x hx)).append (by decide)
      (Monoid.CoprodI.NeWord.singleton (M := Group.HullFactor G) a'⁻¹ ha_inv)).append (by decide)
      (Monoid.CoprodI.NeWord.singleton (M := Group.HullFactor G) x⁻¹ hx_inv)
  have hc_prod : c.prod =
      φ ⁅Monoid.Coprod.inl (N := Multiplicative ℤ) a, Group.mixedIdentityGen (G := G)⁆ := by
    simp [c, a', φ, Group.coprodEquivCoprodI, Group.mixedIdentityGen_def,
      commutatorElement_def, mul_assoc]
    rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  intro h1
  have hprod1 : (powNeWord c k).prod = 1 := by
    rw [powNeWord_prod, hc_prod, ← map_pow φ _ (k + 1), h1, map_one]
  have hword : (Monoid.CoprodI.Word.equiv (M := Group.HullFactor G)) (powNeWord c k).prod =
      (powNeWord c k).toWord :=
    (Monoid.CoprodI.Word.equiv (M := Group.HullFactor G)).apply_symm_apply (powNeWord c k).toWord
  rw [hprod1] at hword
  have hnil : (powNeWord c k).toWord.toList = [] := by
    rw [← hword]
    rfl
  exact (powNeWord c k).toList_ne_nil hnil

private lemma commutator_swap_pow_twentyfour_eq_one {α : Type*} [DecidableEq α]
    (a b : α) (x : _root_.Equiv.Perm α) :
    ⁅_root_.Equiv.swap a b, x⁆ ^ 24 = 1 := by
  let c : _root_.Equiv.Perm α := ⁅_root_.Equiv.swap a b, x⁆
  let S : Finset α := {a, b, x a, x b}
  have hc_out : ∀ y : α, y ∉ S → c y = y := by
    intro y hy
    have hya : y ≠ a := fun h ↦ hy (by simp [S, h])
    have hyb : y ≠ b := fun h ↦ hy (by simp [S, h])
    have hyxa : y ≠ x a := fun h ↦ hy (by simp [S, h])
    have hyxb : y ≠ x b := fun h ↦ hy (by simp [S, h])
    have hxinv_a : x⁻¹ y ≠ a := fun h ↦ hyxa (by simpa using congrArg x h)
    have hxinv_b : x⁻¹ y ≠ b := fun h ↦ hyxb (by simpa using congrArg x h)
    have hx_inv : x (x⁻¹ y) = y := by
      rw [← _root_.Equiv.Perm.mul_apply, mul_inv_cancel, _root_.Equiv.Perm.one_apply]
    simp only [c, commutatorElement_def, _root_.Equiv.swap_inv, _root_.Equiv.Perm.mul_apply]
    rw [_root_.Equiv.swap_apply_of_ne_of_ne hxinv_a hxinv_b, hx_inv,
      _root_.Equiv.swap_apply_of_ne_of_ne hya hyb]
  have hc_inv : ∀ y : α, c y ∈ S ↔ y ∈ S := by
    intro y
    refine ⟨fun hcy ↦ ?_, fun hy ↦ ?_⟩
    · by_contra hy
      exact hy (hc_out y hy ▸ hcy)
    · by_contra hcy
      have hcyy : c y = y := c.injective (hc_out (c y) hcy)
      rw [hcyy] at hcy
      exact hcy hy
  let cSub : _root_.Equiv.Perm ↥S := c.subtypePerm hc_inv
  have hcardS : S.card ≤ 4 := by
    refine le_trans (Finset.card_insert_le _ _) ?_
    refine le_trans (Nat.succ_le_succ (Finset.card_insert_le _ _)) ?_
    refine le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Finset.card_insert_le _ _))) ?_
    simp
  have hdvd : Nat.card (_root_.Equiv.Perm ↥S) ∣ 24 := by
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Nat.factorial_dvd_factorial hcardS
  have hcSub_pow : cSub ^ 24 = 1 := by
    obtain ⟨m, hm⟩ := hdvd
    rw [hm, pow_mul, pow_card_eq_one', one_pow]
  ext y
  by_cases hy : y ∈ S
  · have hy24 : (cSub ^ 24) ⟨y, hy⟩ = ⟨y, hy⟩ := by rw [hcSub_pow, one_apply]
    have hpow : ∀ n : ℕ, ((cSub ^ n) ⟨y, hy⟩ : α) = (c ^ n) y := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', pow_succ', _root_.Equiv.Perm.mul_apply,
          _root_.Equiv.Perm.mul_apply, ← ih]
        rfl
    simpa [c, hpow 24] using congrArg Subtype.val hy24
  · exact _root_.Equiv.Perm.pow_apply_eq_self_of_apply_eq_self (hc_out y hy) 24

/-- No symmetric group on a nontrivial type is mixed-identity-free, as any transposition
`Equiv.swap a b` satisfies the nontrivial mixed identity
`⁅Monoid.Coprod.inl (Equiv.swap a b), PaperLib.Group.mixedIdentityGen⁆ ^ 24 = 1`. -/
theorem not_isMixedIdentityFree_of_nontrivial {α : Type*} [Nontrivial α] :
    ¬ Group.IsMixedIdentityFree (_root_.Equiv.Perm α) := by
  classical
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hτ : _root_.Equiv.swap a b ≠ 1 :=
    fun h1 ↦ hab (by simpa using (DFunLike.congr_fun h1 a).symm)
  refine h.not_isMixedIdentity
    (⁅Monoid.Coprod.inl (_root_.Equiv.swap a b), Group.mixedIdentityGen⁆ ^ 24)
    ⟨pow_commutator_inl_mixedIdentityGen_ne_one hτ (by decide), fun x ↦ ?_⟩
  rw [Group.mixedIdentityEval_pow, Group.mixedIdentityEval_commutator,
    Group.mixedIdentityEval_inl, Group.mixedIdentityEval_gen,
    commutator_swap_pow_twentyfour_eq_one]

/-- Sharpness negative witness for the Hull–Osin criterion: `Equiv.Perm.finitary ℕ` acts
faithfully and highly transitively on `ℕ`
(see `PaperLib.Equiv.Perm.isHighlyTransitive_finitary_nat`), yet fails
`PaperLib.Group.IsMixedIdentityFree` because it contains transpositions. -/
theorem not_isMixedIdentityFree_finitary_nat :
    ¬ Group.IsMixedIdentityFree (_root_.Equiv.Perm.finitary ℕ) := by
  intro h
  have hswap_mem : _root_.Equiv.swap (0 : ℕ) 1 ∈ _root_.Equiv.Perm.finitary ℕ := by
    rw [_root_.Equiv.Perm.mem_finitary]
    refine ((Set.finite_singleton 0).union (Set.finite_singleton 1)).subset fun n hn ↦ ?_
    simp only [Set.mem_compl_iff, _root_.MulAction.mem_fixedBy, Set.mem_union,
      Set.mem_singleton_iff] at hn ⊢
    by_contra h01
    push Not at h01
    exact hn (_root_.Equiv.swap_apply_of_ne_of_ne h01.1 h01.2)
  let τ : _root_.Equiv.Perm.finitary ℕ := ⟨_root_.Equiv.swap 0 1, hswap_mem⟩
  have hτ : τ ≠ 1 := by
    intro h1
    exact (by decide : (0 : ℕ) ≠ 1)
      (by simpa [τ] using (DFunLike.congr_fun (congrArg Subtype.val h1) 0).symm)
  refine h.not_isMixedIdentity
    (⁅Monoid.Coprod.inl (N := Multiplicative ℤ) τ,
      Group.mixedIdentityGen (G := _root_.Equiv.Perm.finitary ℕ)⁆ ^ 24)
    ⟨pow_commutator_inl_mixedIdentityGen_ne_one hτ (by decide), fun x ↦ ?_⟩
  apply Subtype.ext
  rw [Group.mixedIdentityEval_pow, Group.mixedIdentityEval_commutator,
    Group.mixedIdentityEval_inl, Group.mixedIdentityEval_gen]
  simpa [τ, commutatorElement_def] using
    commutator_swap_pow_twentyfour_eq_one 0 1 (x : _root_.Equiv.Perm ℕ)

end Witnesses

end Equiv.Perm

end PaperLib
