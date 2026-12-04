/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.FreeAbelianGroup.DiscretelyNormedAbelian
public import Mathlib.Algebra.FreeAbelianGroup.Finsupp

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Denumerable
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Pontryagin's Criterion, the Prüfer--Kaplansky Splitting Lemma, and the Baer--Specker Group

This module develops the classical structure theory of countable and uncountable torsion-free
abelian groups unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), using canonical `Mathlib` carriers (`AddCommGroup`, `AddSubgroup`,
`FreeAbelianGroup`, `Module.Free ℤ`, `IsAddTorsionFree`, and `AddGroup.FG`).

## Main definitions

* `PaperLib.GroupTheory.FreeAbelianGroup.IsPureSubgroup`: purity of an additive subgroup `H ≤ A`.
* `PaperLib.GroupTheory.FreeAbelianGroup.pureClosure`: the pure closure of `S ≤ A`.
* `PaperLib.GroupTheory.FreeAbelianGroup.IsFiniteRankSubgroup`: finite-rank subgroups of `A`.
* `PaperLib.GroupTheory.FreeAbelianGroup.IsFreeAbelian`: freeness as a `ℤ`-module
  (`Module.Free ℤ A`).
* `PaperLib.GroupTheory.FreeAbelianGroup.slenderDualEquivFinsupp`,
  `PaperLib.GroupTheory.FreeAbelianGroup.slenderDualEquivFreeAbelianGroup`: canonical duality
  isomorphisms `((ℕ → ℤ) →+ ℤ) ≃+ (ℕ →₀ ℤ)` and `((ℕ → ℤ) →+ ℤ) ≃+ FreeAbelianGroup ℕ`.

## Main results

* `PaperLib.GroupTheory.FreeAbelianGroup.pureSubgroup_fgQuotient_directSummand`: the
  Prüfer--Kaplansky splitting lemma; a pure subgroup of a torsion-free abelian group with
  finitely generated quotient is a direct summand.
* `PaperLib.GroupTheory.FreeAbelianGroup.pontryagin_countableSubgroupFree_iff`: Pontryagin's
  criterion characterizing when a countable torsion-free abelian group is free abelian.
* `PaperLib.GroupTheory.FreeAbelianGroup.baerSpeckerGroup_notFreeAbelian`: Baer's theorem that
  the Baer--Specker group `ℕ → ℤ` is not free abelian.
* `PaperLib.GroupTheory.FreeAbelianGroup.specker_slenderDual_zNatHom_freeCountable`: Specker's
  theorem that every homomorphism `(ℕ → ℤ) →+ ℤ` has finite coordinate support, so
  `((ℕ → ℤ) →+ ℤ) ≃+ (ℕ →₀ ℤ)` and `((ℕ → ℤ) →+ ℤ) ≃+ FreeAbelianGroup ℕ`.

## References

* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics, Springer
  New York, NY, Ch. I, §7 and Ch. III, §7, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [P. M. Cohn, *Basic algebra. Groups, rings and fields*][cohn_2003] (2003), London: Springer, Ch.
  3–4, ISBN 1-85233-587-4, Zbl 1003.00001.
* L. Fuchs, *Infinite Abelian Groups, Vol. I*, Pure and Applied Mathematics **36**, Academic
  Press, New York, 1970, Ch. III–V (§§19, 26, 28).
* L. Fuchs, *Infinite Abelian Groups, Vol. II*, Pure and Applied Mathematics **36-II**, Academic
  Press, New York, 1973, Ch. XIII, §94.
* L. Pontryagin, *The theory of topological commutative groups*, Ann. of Math. **35** (1934),
  no. 2, 361–388, Appendix.
* R. Baer, *Abelian groups without elements of finite order*, Duke Math. J. **3** (1937), no. 1,
  68–122.
* E. Specker, *Additive Gruppen von Folgen ganzer Zahlen*, Portugal. Math. **9** (1950),
  131–140.

## Tags

abelian group, pure subgroup, pure closure, finite rank, Pontryagin criterion, Baer-Specker group,
Specker theorem
-/

universe u

public section

namespace PaperLib.GroupTheory.FreeAbelianGroup

private lemma eq_of_nsmul_eq {M : Type*} [AddCommGroup M] [IsAddTorsionFree M]
    {n : ℕ} (hn : n ≠ 0) {a b : M} (heq : n • a = n • b) : a = b :=
  have := IsAddTorsionFree.hasUniqueDiv (M := M)
  nsmul_right_injective hn heq

private lemma eq_zero_of_nsmul_eq_zero {M : Type*} [AddCommGroup M] [IsAddTorsionFree M]
    {n : ℕ} (hn : n ≠ 0) {a : M} (ha : n • a = 0) : a = 0 :=
  eq_of_nsmul_eq hn (by simpa using ha)

private lemma isAddTorsionFree_addSubgroup {M : Type*} [AddCommGroup M] [IsAddTorsionFree M]
    (H : AddSubgroup M) : IsAddTorsionFree ↥H :=
  ⟨fun _ hn _ _ _ heq ↦ Subtype.ext (eq_of_nsmul_eq hn (congrArg Subtype.val heq))⟩

private lemma isAddTorsionFree_submodule {M : Type*} [AddCommGroup M] [IsAddTorsionFree M]
    (N : Submodule ℤ M) : IsAddTorsionFree ↥N :=
  ⟨fun _ hn _ _ _ heq ↦ Subtype.ext (eq_of_nsmul_eq hn (congrArg Subtype.val heq))⟩

section PureSubgroup

variable {A : Type*} [AddCommGroup A]

/-- An additive subgroup `H ≤ A` is *pure* if whenever `n • x ∈ H` for `n ≠ 0`, there exists
`h ∈ H` such that `n • h = n • x`. -/
def IsPureSubgroup (H : AddSubgroup A) : Prop :=
  ∀ (n : ℕ) (x : A), n ≠ 0 → n • x ∈ H → ∃ h ∈ H, n • h = n • x

/-- Definitional characterization of `IsPureSubgroup`. -/
theorem isPureSubgroup_def (H : AddSubgroup A) :
    IsPureSubgroup H ↔ ∀ (n : ℕ) (x : A), n ≠ 0 → n • x ∈ H → ∃ h ∈ H, n • h = n • x :=
  Iff.rfl

/-- Integer-scalar characterization of purity for additive subgroups. -/
theorem isPureSubgroup_iff_int (H : AddSubgroup A) :
    IsPureSubgroup H ↔ ∀ (n : ℤ) (x : A), n ≠ 0 → n • x ∈ H → ∃ h ∈ H, n • h = n • x := by
  constructor
  · intro hH n x hn hnx
    have hna : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
    rcases Int.natAbs_eq n with hpos | _
    · rcases hH n.natAbs x hna (by rwa [← natCast_zsmul, ← hpos]) with ⟨h, hh, heq⟩
      exact ⟨h, hh, by simpa [← natCast_zsmul, ← hpos] using heq⟩
    · have hneg_n : (-n) = (n.natAbs : ℤ) := by omega
      rcases hH n.natAbs x hna (by rw [← natCast_zsmul, ← hneg_n, neg_zsmul]; exact H.neg_mem hnx)
        with ⟨h, hh, heq⟩
      have heq' : (-n) • h = (-n) • x := by simpa [← natCast_zsmul, ← hneg_n] using heq
      rw [neg_zsmul, neg_zsmul, neg_inj] at heq'
      exact ⟨h, hh, heq'⟩
  · intro hH n x hn hnx
    rcases hH (n : ℤ) x (Int.natCast_ne_zero.mpr hn) (by rwa [natCast_zsmul]) with ⟨h, hh, heq⟩
    exact ⟨h, hh, by simpa [natCast_zsmul] using heq⟩

/-- In a torsion-free abelian group, purity simplifies to `n • x ∈ H → x ∈ H` for `n ≠ 0`. -/
theorem isPureSubgroup_iff_mem_of_isAddTorsionFree [IsAddTorsionFree A] (H : AddSubgroup A) :
    IsPureSubgroup H ↔ ∀ (n : ℕ) (x : A), n ≠ 0 → n • x ∈ H → x ∈ H :=
  ⟨fun hH n x hn hnx ↦ let ⟨_, hh, heq⟩ := hH n x hn hnx; eq_of_nsmul_eq hn heq ▸ hh,
   fun hH n x hn hnx ↦ ⟨x, hH n x hn hnx, rfl⟩⟩

/-- The trivial subgroup `⊥` is always pure. -/
@[simp]
theorem isPureSubgroup_bot : IsPureSubgroup (⊥ : AddSubgroup A) := fun _ _ _ hnx ↦
  ⟨0, AddSubgroup.zero_mem _, by simpa using (AddSubgroup.mem_bot.mp hnx).symm⟩

/-- The full subgroup `⊤` is always pure. -/
@[simp]
theorem isPureSubgroup_top : IsPureSubgroup (⊤ : AddSubgroup A) := fun _ x _ _ ↦ ⟨x, trivial, rfl⟩

/-- If `A ⧸ H` is torsion-free, then `H` is a pure subgroup of `A`. -/
theorem isPureSubgroup_of_isAddTorsionFree_quotient (H : AddSubgroup A)
    [IsAddTorsionFree (A ⧸ H)] : IsPureSubgroup H := fun n x hn hnx ↦ by
  have hq : n • (QuotientAddGroup.mk x : A ⧸ H) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact hnx
  exact ⟨x, (QuotientAddGroup.eq_zero_iff x).mp (eq_zero_of_nsmul_eq_zero hn hq), rfl⟩

/-- If `A` is torsion-free and `H ≤ A` is pure, then `A ⧸ H` is torsion-free. -/
theorem isAddTorsionFree_quotient_of_isPureSubgroup [IsAddTorsionFree A] {H : AddSubgroup A}
    (hH : IsPureSubgroup H) : IsAddTorsionFree (A ⧸ H) := by
  refine ⟨fun n hn q₁ q₂ _ heq ↦ ?_⟩
  induction q₁ using QuotientAddGroup.induction_on with | H x =>
  induction q₂ using QuotientAddGroup.induction_on with | H y =>
  have hdiff : n • (x - y) ∈ H := by
    rw [nsmul_sub, ← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub,
      QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_nsmul]
    exact sub_eq_zero.mpr heq
  have hmem := (isPureSubgroup_iff_mem_of_isAddTorsionFree H).mp hH n (x - y) hn hdiff
  exact QuotientAddGroup.eq.mpr (by simpa [neg_add_eq_sub] using H.neg_mem hmem)

/-- For a torsion-free abelian group `A`, `H ≤ A` is pure if and only if `A ⧸ H` is
torsion-free. -/
theorem isPureSubgroup_iff_isAddTorsionFree_quotient [IsAddTorsionFree A] (H : AddSubgroup A) :
    IsPureSubgroup H ↔ IsAddTorsionFree (A ⧸ H) :=
  ⟨fun hH ↦ isAddTorsionFree_quotient_of_isPureSubgroup hH,
   fun _ ↦ isPureSubgroup_of_isAddTorsionFree_quotient H⟩

/-- Every direct summand of an abelian group is pure. -/
theorem isPureSubgroup_of_isCompl {H K : AddSubgroup A}
    (hHK : IsCompl H K) : IsPureSubgroup H := by
  intro n x _ hnx
  rcases AddSubgroup.mem_sup.mp (hHK.sup_eq_top ▸ trivial : x ∈ H ⊔ K) with ⟨a, ha, b, hb, hab⟩
  have hnb : n • b ∈ H ⊓ K := ⟨by
    have h2 : n • b = n • x - n • a := eq_sub_of_add_eq' (by rw [← nsmul_add, hab])
    exact h2 ▸ H.sub_mem hnx (H.nsmul_mem ha n), K.nsmul_mem hb n⟩
  rw [hHK.inf_eq_bot, AddSubgroup.mem_bot] at hnb
  refine ⟨a, ha, ?_⟩
  rw [← hab, nsmul_add, hnb, add_zero]

end PureSubgroup

section PureClosure

variable {A : Type*} [AddCommGroup A]

/-- The pure closure of an additive subgroup `S ≤ A`, consisting of all `x ∈ A` such that
`n • x ∈ S` for some positive natural number `n`. When `A` is torsion-free, this is the
smallest pure subgroup of `A` containing `S`. -/
def pureClosure (S : AddSubgroup A) : AddSubgroup A :=
  (PaperLib.AddCommGroup.pureClosure S.toIntSubmodule).toAddSubgroup

/-- `pureClosure S` coincides with `PaperLib.AddCommGroup.pureClosure S.toIntSubmodule`. -/
theorem pureClosure_eq_addCommGroup_pureClosure (S : AddSubgroup A) :
    pureClosure S = (PaperLib.AddCommGroup.pureClosure S.toIntSubmodule).toAddSubgroup := by rfl

/-- Membership characterization for `pureClosure`. -/
theorem mem_pureClosure {S : AddSubgroup A} {x : A} :
    x ∈ pureClosure S ↔ ∃ n : ℕ, 0 < n ∧ n • x ∈ S := by
  rw [pureClosure, Submodule.mem_toAddSubgroup, PaperLib.AddCommGroup.mem_pureClosure_iff]
  rfl

/-- Definitional carrier characterization of `pureClosure`. -/
theorem pureClosure_def (S : AddSubgroup A) :
    (pureClosure S : Set A) = {x : A | ∃ n : ℕ, 0 < n ∧ n • x ∈ S} :=
  Set.ext fun _ ↦ mem_pureClosure

/-- Integer-scalar membership characterization for `pureClosure`. -/
theorem mem_pureClosure_iff_int {S : AddSubgroup A} {x : A} :
    x ∈ pureClosure S ↔ ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ S := by
  rw [mem_pureClosure]
  constructor
  · rintro ⟨n, hn, hnx⟩
    exact ⟨n, Int.natCast_ne_zero.mpr hn.ne', by simpa [natCast_zsmul] using hnx⟩
  · rintro ⟨n, hn, hnx⟩
    rcases Int.natAbs_eq n with hpos | _
    · exact ⟨n.natAbs, Int.natAbs_pos.mpr hn, by rwa [← natCast_zsmul, ← hpos]⟩
    · have hneg_n : (-n) = (n.natAbs : ℤ) := by omega
      exact ⟨n.natAbs, Int.natAbs_pos.mpr hn, by
        rw [← natCast_zsmul, ← hneg_n, neg_zsmul]
        exact S.neg_mem hnx⟩

/-- Every subgroup `S ≤ A` is contained in its pure closure. -/
theorem subset_pureClosure (S : AddSubgroup A) : S ≤ pureClosure S :=
  PaperLib.AddCommGroup.le_pureClosure S.toIntSubmodule

/-- The pure closure of any subgroup is pure. -/
@[simp]
theorem isPureSubgroup_pureClosure (S : AddSubgroup A) : IsPureSubgroup (pureClosure S) := by
  intro n x hn hnx
  rcases mem_pureClosure.mp hnx with ⟨m, hm, hmx⟩
  exact ⟨x, mem_pureClosure.mpr ⟨m * n, Nat.mul_pos hm (Nat.pos_of_ne_zero hn),
    by rwa [mul_comm m n, mul_nsmul]⟩, rfl⟩

/-- `pureClosure` is monotone with respect to subgroup inclusion. -/
@[gcongr]
theorem pureClosure_mono {S T : AddSubgroup A} (hST : S ≤ T) :
    pureClosure S ≤ pureClosure T :=
  PaperLib.AddCommGroup.pureClosure_mono hST

/-- In a torsion-free abelian group, `pureClosure S` is the least pure subgroup containing `S`. -/
theorem pureClosure_le_of_isPureSubgroup [IsAddTorsionFree A] {S P : AddSubgroup A}
    (hSP : S ≤ P) (hP : IsPureSubgroup P) : pureClosure S ≤ P := by
  intro x hx
  rcases mem_pureClosure.mp hx with ⟨n, hn, hnx⟩
  exact (isPureSubgroup_iff_mem_of_isAddTorsionFree P).mp hP n x hn.ne' (hSP hnx)

/-- `pureClosure` is idempotent. -/
@[simp, grind =]
theorem pureClosure_idem (S : AddSubgroup A) :
    pureClosure (pureClosure S) = pureClosure S := by
  have heq :
      ((PaperLib.AddCommGroup.pureClosure S.toIntSubmodule).toAddSubgroup).toIntSubmodule =
      PaperLib.AddCommGroup.pureClosure S.toIntSubmodule := by ext; rfl
  rw [pureClosure, pureClosure, heq, PaperLib.AddCommGroup.pureClosure_idempotent]

/-- In a torsion-free abelian group, `pureClosure P = P` if and only if `P` is pure. -/
@[simp]
theorem pureClosure_eq_self_iff [IsAddTorsionFree A] (P : AddSubgroup A) :
    pureClosure P = P ↔ IsPureSubgroup P :=
  ⟨fun h ↦ h ▸ isPureSubgroup_pureClosure P,
   fun hP ↦ le_antisymm (pureClosure_le_of_isPureSubgroup le_rfl hP) (subset_pureClosure P)⟩

/-- The pure closure of `⊤` is `⊤`. -/
@[simp]
theorem pureClosure_top : pureClosure (⊤ : AddSubgroup A) = ⊤ :=
  top_le_iff.mp (subset_pureClosure ⊤)

/-- In a torsion-free abelian group, the pure closure of `⊥` is `⊥`. -/
@[simp]
theorem pureClosure_bot [IsAddTorsionFree A] : pureClosure (⊥ : AddSubgroup A) = ⊥ :=
  (pureClosure_eq_self_iff ⊥).mpr isPureSubgroup_bot

end PureClosure

section FiniteRankSubgroup

variable {A : Type*} [AddCommGroup A]

/-- A subgroup `H ≤ A` has *finite rank* if it is contained in the pure closure of a finitely
generated subgroup of `A`. In an arbitrary abelian group this captures finite torsion-free rank,
which agrees with classical finite rank when `A` is torsion-free. -/
def IsFiniteRankSubgroup (H : AddSubgroup A) : Prop :=
  ∃ F : Finset A, H ≤ pureClosure (AddSubgroup.closure (F : Set A))

/-- Definitional characterization of `IsFiniteRankSubgroup`. -/
theorem isFiniteRankSubgroup_def (H : AddSubgroup A) :
    IsFiniteRankSubgroup H ↔ ∃ F : Finset A, H ≤ pureClosure (AddSubgroup.closure (F : Set A)) :=
  Iff.rfl

/-- Finite-rank subgroups are downward closed under subgroup inclusion. -/
theorem isFiniteRankSubgroup_mono {H₁ H₂ : AddSubgroup A} (h : H₁ ≤ H₂)
    (h₂ : IsFiniteRankSubgroup H₂) : IsFiniteRankSubgroup H₁ := by
  rcases h₂ with ⟨F, hF⟩
  exact ⟨F, h.trans hF⟩

/-- The trivial subgroup has finite rank. -/
@[simp]
theorem isFiniteRankSubgroup_bot : IsFiniteRankSubgroup (⊥ : AddSubgroup A) :=
  ⟨∅, bot_le⟩

/-- Every finitely generated subgroup has finite rank. -/
theorem isFiniteRankSubgroup_of_fg {H : AddSubgroup A} [AddGroup.FG H] :
    IsFiniteRankSubgroup H := by
  rcases AddGroup.fg_iff.mp ‹AddGroup.FG H› with ⟨S, hS, hfin⟩
  refine ⟨(hfin.image Subtype.val).toFinset, fun x hx ↦ subset_pureClosure _ ?_⟩
  have hx' : (⟨x, hx⟩ : H) ∈ AddSubgroup.closure S := hS ▸ trivial
  simpa [← AddSubgroup.coe_subtype, ← AddMonoidHom.map_closure] using
    (⟨⟨x, hx⟩, hx', rfl⟩ : x ∈ (AddSubgroup.closure S).map H.subtype)

/-- The pure closure of a finitely generated subgroup has finite rank. -/
theorem isFiniteRankSubgroup_pureClosure_closure (F : Finset A) :
    IsFiniteRankSubgroup (pureClosure (AddSubgroup.closure (F : Set A))) :=
  ⟨F, le_rfl⟩

/-- The supremum of two finite-rank subgroups has finite rank. -/
theorem isFiniteRankSubgroup_sup {H₁ H₂ : AddSubgroup A} (h₁ : IsFiniteRankSubgroup H₁)
    (h₂ : IsFiniteRankSubgroup H₂) : IsFiniteRankSubgroup (H₁ ⊔ H₂) := by
  classical
  rcases h₁ with ⟨F₁, hF₁⟩
  rcases h₂ with ⟨F₂, hF₂⟩
  exact ⟨F₁ ∪ F₂, sup_le (hF₁.trans (pureClosure_mono (AddSubgroup.closure_mono (by simp))))
    (hF₂.trans (pureClosure_mono (AddSubgroup.closure_mono (by simp))))⟩

/-- The image of a finite-rank subgroup under an additive homomorphism has finite rank. -/
theorem isFiniteRankSubgroup_map {B : Type*} [AddCommGroup B] (f : A →+ B)
    {H : AddSubgroup A} (hH : IsFiniteRankSubgroup H) :
    IsFiniteRankSubgroup (H.map f) := by
  classical
  rcases hH with ⟨F, hF⟩
  refine ⟨F.image f, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  rcases mem_pureClosure.mp (hF hx) with ⟨n, hn, hnx⟩
  refine mem_pureClosure.mpr ⟨n, hn, ?_⟩
  rw [← map_nsmul, Finset.coe_image, ← AddMonoidHom.map_closure]
  exact ⟨n • x, hnx, rfl⟩

/-- In a torsion-free abelian group, every finite-rank subgroup is countable. -/
theorem countable_of_isFiniteRankSubgroup [IsAddTorsionFree A] {H : AddSubgroup A}
    (hH : IsFiniteRankSubgroup H) : Countable ↥H := by
  classical
  rcases hH with ⟨F, hF⟩
  let g : (F → ℤ) →+ A :=
    { toFun := fun c ↦ ∑ y ∈ F.attach, c y • y.1
      map_zero' := by simp
      map_add' := fun c₁ c₂ ↦ by simp [add_zsmul, Finset.sum_add_distrib] }
  have hrange : ∀ z ∈ AddSubgroup.closure (F : Set A), ∃ c : F → ℤ, g c = z := fun z hz ↦ by
    induction hz using AddSubgroup.closure_induction with
    | mem y hy =>
      refine ⟨Pi.single ⟨y, hy⟩ 1, ?_⟩
      simp only [g, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [Finset.sum_eq_single ⟨y, hy⟩ (fun w _ hw ↦ by simp [hw]) (by simp)]
      simp
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨c₁, rfl⟩
      rcases ih₂ with ⟨c₂, rfl⟩
      exact ⟨c₁ + c₂, g.map_add c₁ c₂⟩
    | neg _ _ ih => rcases ih with ⟨c, rfl⟩; exact ⟨-c, g.map_neg c⟩
  have hwitness : ∀ x : ↥H, ∃ p : {n : ℕ // 0 < n} × (F → ℤ), p.1.1 • (x : A) = g p.2 := fun x ↦ by
    rcases mem_pureClosure.mp (hF x.2) with ⟨n, hn, hnx⟩
    rcases hrange (n • (x : A)) hnx with ⟨c, hc⟩
    exact ⟨⟨⟨n, hn⟩, c⟩, hc.symm⟩
  let enc : ↥H → {n : ℕ // 0 < n} × (F → ℤ) := fun x ↦ Classical.choose (hwitness x)
  refine Function.Injective.countable (f := enc) fun x₁ x₂ h ↦ ?_
  have h₁ : (enc x₁).1.1 • (x₁ : A) = g (enc x₁).2 := Classical.choose_spec (hwitness x₁)
  have h₂ : (enc x₂).1.1 • (x₂ : A) = g (enc x₂).2 := Classical.choose_spec (hwitness x₂)
  rw [h] at h₁
  exact Subtype.ext (eq_of_nsmul_eq (enc x₂).1.2.ne' (by rw [h₁, ← h₂]))

private lemma exists_pos_nat_mul_rat_eq_int {ι : Type*} (s : Finset ι) (g : ι → ℚ) :
    ∃ (D : ℕ) (c : ι → ℤ), 0 < D ∧ ∀ i ∈ s, ((c i : ℤ) : ℚ) = (D : ℚ) * g i := by
  let D : ℕ := ∏ i ∈ s, (g i).den
  have hD_pos : 0 < D := Nat.succ_le_iff.mp (Finset.one_le_prod (fun i _ ↦ (g i).pos))
  refine ⟨D, fun i ↦ ((D / (g i).den : ℕ) : ℤ) * (g i).num, hD_pos, fun i hi ↦ ?_⟩
  have hdvd : (g i).den ∣ D := Finset.dvd_prod_of_mem (fun j ↦ (g j).den) hi
  have hmul_div : ((D / (g i).den : ℕ) : ℚ) * ((g i).den : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  simp only [Int.cast_mul, Int.cast_natCast]
  calc
    ((D / (g i).den : ℕ) : ℚ) * ((g i).num : ℚ)
        = ((D / (g i).den : ℕ) : ℚ) * (g i * ((g i).den : ℚ)) := by rw [Rat.mul_den_eq_num]
    _ = (((D / (g i).den : ℕ) : ℚ) * ((g i).den : ℚ)) * g i := by ring
    _ = (D : ℚ) * g i := by rw [hmul_div]

private lemma sum_zsmul_eq_natCast_smul_sum {ι V : Type*} [AddCommGroup V] [Module ℚ V]
    (s : Finset ι) {D : ℕ} {c : ι → ℤ} {g : ι → ℚ}
    (hc_eq : ∀ i ∈ s, ((c i : ℤ) : ℚ) = (D : ℚ) * g i) (v : ι → V) :
    ∑ i ∈ s, (c i : ℤ) • v i = (D : ℚ) • ∑ i ∈ s, g i • v i := by
  calc
    ∑ i ∈ s, (c i : ℤ) • v i
        = ∑ i ∈ s, ((D : ℚ) * g i) • v i := Finset.sum_congr rfl fun i hi ↦ by
            rw [← Int.cast_smul_eq_zsmul (R := ℚ), hc_eq i hi]
    _ = (D : ℚ) • ∑ i ∈ s, g i • v i := by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ mul_smul _ _ _

/-- A subgroup of a torsion-free abelian group has finite rank if and only if it admits an
injective additive homomorphism into `Fin n → ℚ` for some `n : ℕ`. -/
theorem isFiniteRankSubgroup_iff_exists_injective_rat [IsAddTorsionFree A] (H : AddSubgroup A) :
    IsFiniteRankSubgroup H ↔ ∃ (n : ℕ) (f : ↥H →+ (Fin n → ℚ)), Function.Injective f := by
  classical
  constructor
  · -- Step 1: pick a finite `ℤ`-basis `b` of `N = ⟨F⟩` and record denominator compatibility
    rintro ⟨F, hF⟩
    let N : Submodule ℤ A := (AddSubgroup.closure (F : Set A)).toIntSubmodule
    have hFG : N.FG := by
      dsimp only [N]
      rw [AddSubgroup.toIntSubmodule_closure]
      exact Submodule.fg_span (Finset.finite_toSet F)
    have : Module.Finite ℤ ↥N := Module.Finite.iff_fg.mpr hFG
    have : IsAddTorsionFree ↥N := isAddTorsionFree_submodule N
    have : Module.IsTorsionFree ℤ ↥N :=
      Module.isTorsionFree_int_iff_hasUniqueDiv.mpr IsAddTorsionFree.hasUniqueDiv
    obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := ↥N)
    let kOf : ↥H → ℕ := fun x ↦ Classical.choose (mem_pureClosure.mp (hF x.2))
    have hkOf_pos : ∀ x : ↥H, 0 < kOf x :=
      fun x ↦ (Classical.choose_spec (mem_pureClosure.mp (hF x.2))).1
    have hkOf_mem : ∀ x : ↥H, kOf x • (x : A) ∈ N :=
      fun x ↦ (Classical.choose_spec (mem_pureClosure.mp (hF x.2))).2
    let elemOf : ↥H → ↥N := fun x ↦ ⟨kOf x • (x : A), hkOf_mem x⟩
    have hcompat : ∀ (x : ↥H) (k : ℕ), 0 < k → ∀ (hmem : k • (x : A) ∈ N) (i : Fin n),
        ((b.coord i (elemOf x) : ℤ) : ℚ) / (kOf x : ℚ) =
          ((b.coord i ⟨k • (x : A), hmem⟩ : ℤ) : ℚ) / (k : ℚ) := by
      intro x k hk hmem i
      have hN_eq' : (k : ℤ) • elemOf x = (kOf x : ℤ) • (⟨k • (x : A), hmem⟩ : ↥N) := by
        apply Subtype.ext
        change (k : ℤ) • (kOf x • (x : A)) = (kOf x : ℤ) • (k • (x : A))
        rw [natCast_zsmul, natCast_zsmul, ← mul_nsmul, ← mul_nsmul, mul_comm (kOf x) k]
      have hcoord := congrArg (b.coord i) hN_eq'
      simp only [map_zsmul, zsmul_eq_mul] at hcoord
      have hq : ((k : ℤ) : ℚ) * (b.coord i (elemOf x) : ℚ) =
          ((kOf x : ℤ) : ℚ) * (b.coord i ⟨k • (x : A), hmem⟩ : ℚ) := by exact_mod_cast hcoord
      rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (hkOf_pos x).ne') (Nat.cast_ne_zero.mpr hk.ne')]
      simp only [Int.cast_natCast] at hq
      linarith
    -- Step 2: construct `f : H →+ (Fin n → ℚ)` and prove injectivity
    let f : ↥H →+ (Fin n → ℚ) :=
      { toFun := fun x i ↦ ((b.coord i (elemOf x) : ℤ) : ℚ) / (kOf x : ℚ)
        map_zero' := by
          ext i
          have h0 : (1 : ℕ) • ((0 : ↥H) : A) ∈ N := by simp
          rw [hcompat 0 1 Nat.one_pos h0 i,
            show (⟨(1 : ℕ) • ((0 : ↥H) : A), h0⟩ : ↥N) = 0 from Subtype.ext (by simp), map_zero]
          simp
        map_add' := fun x y ↦ by
          ext i
          have hkxy : 0 < kOf x * kOf y := Nat.mul_pos (hkOf_pos x) (hkOf_pos y)
          have hsum_eq : (kOf x * kOf y) • ((x + y : ↥H) : A) =
              (kOf y : ℤ) • (kOf x • (x : A)) + (kOf x : ℤ) • (kOf y • (y : A)) := by
            rw [AddSubgroup.coe_add, nsmul_add, natCast_zsmul, natCast_zsmul,
              ← mul_nsmul, ← mul_nsmul, mul_comm (kOf y) (kOf x)]
          have hmem_xy : (kOf x * kOf y) • ((x + y : ↥H) : A) ∈ N := hsum_eq ▸
            N.add_mem (N.smul_mem (kOf y : ℤ) (hkOf_mem x)) (N.smul_mem (kOf x : ℤ) (hkOf_mem y))
          rw [hcompat (x + y) (kOf x * kOf y) hkxy hmem_xy i]
          have hdecomp : (⟨(kOf x * kOf y) • ((x + y : ↥H) : A), hmem_xy⟩ : ↥N) =
              (kOf y : ℤ) • elemOf x + (kOf x : ℤ) • elemOf y := Subtype.ext hsum_eq
          rw [hdecomp, map_add, map_zsmul, map_zsmul]
          simp only [zsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
          rw [Pi.add_apply]
          have hx0 : (kOf x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hkOf_pos x).ne'
          have hy0 : (kOf y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hkOf_pos y).ne'
          field_simp [hx0, hy0] }
    refine ⟨n, f, fun x y hxy ↦ ?_⟩
    have hkm_pos : 0 < kOf x * kOf y := Nat.mul_pos (hkOf_pos x) (hkOf_pos y)
    have hx_mem : (kOf x * kOf y) • (x : A) ∈ N := by
      rw [mul_nsmul, ← natCast_zsmul]
      exact N.smul_mem (kOf y : ℤ) (hkOf_mem x)
    have hy_mem : (kOf x * kOf y) • (y : A) ∈ N := by
      rw [mul_comm, mul_nsmul, ← natCast_zsmul]
      exact N.smul_mem (kOf x : ℤ) (hkOf_mem y)
    have helem_eq : (⟨(kOf x * kOf y) • (x : A), hx_mem⟩ : ↥N) =
        ⟨(kOf x * kOf y) • (y : A), hy_mem⟩ := b.ext_elem fun i ↦ by
      have hi : ((b.coord i (elemOf x) : ℤ) : ℚ) / (kOf x : ℚ) =
          ((b.coord i (elemOf y) : ℤ) : ℚ) / (kOf y : ℚ) := congrFun hxy i
      have hdiv : ((b.coord i ⟨(kOf x * kOf y) • (x : A), hx_mem⟩ : ℤ) : ℚ) /
            ((kOf x * kOf y : ℕ) : ℚ) =
          ((b.coord i ⟨(kOf x * kOf y) • (y : A), hy_mem⟩ : ℤ) : ℚ) /
            ((kOf x * kOf y : ℕ) : ℚ) := by
        rw [← hcompat x (kOf x * kOf y) hkm_pos hx_mem i,
          ← hcompat y (kOf x * kOf y) hkm_pos hy_mem i, hi]
      have hkm0 : ((kOf x * kOf y : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hkm_pos.ne'
      exact Int.cast_injective (mul_right_cancel₀ hkm0 ((div_eq_div_iff hkm0 hkm0).mp hdiv))
    exact Subtype.ext (eq_of_nsmul_eq hkm_pos.ne' (congrArg Subtype.val helem_eq))
  · -- Step 3: take a finite `ℚ`-spanning subset `T₀` of `Set.range f` inside `ℚ^n`
    rintro ⟨n, f, hf⟩
    let S : Set (Fin n → ℚ) := Set.range (fun x : ↥H ↦ f x)
    let V : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ S
    rcases Submodule.fg_def.mp (IsNoetherian.noetherian V) with ⟨B, hBfin, hBspan⟩
    have hBsub : ∀ v ∈ B, ∃ c : (Fin n → ℚ) →₀ ℚ,
        (c.support : Set (Fin n → ℚ)) ⊆ S ∧ (c.sum fun w r ↦ r • w) = v := fun v hv ↦
      Submodule.mem_span_set.mp (show v ∈ V from hBspan ▸ Submodule.subset_span hv)
    let T₀ : Finset (Fin n → ℚ) := hBfin.toFinset.attach.biUnion
      (fun v ↦ (Classical.choose (hBsub v.1 (hBfin.mem_toFinset.mp v.2))).support)
    have hT₀_sub : (T₀ : Set (Fin n → ℚ)) ⊆ S := fun t ht ↦ by
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp ht) with ⟨v, _, htv⟩
      exact (Classical.choose_spec (hBsub v.1 (hBfin.mem_toFinset.mp v.2))).1
        (Finset.mem_coe.mpr htv)
    have hV_le_T₀ : V ≤ Submodule.span ℚ (T₀ : Set (Fin n → ℚ)) := by
      rw [← hBspan, Submodule.span_le]
      intro v hv
      rw [← (Classical.choose_spec (hBsub v hv)).2]
      exact Submodule.sum_mem _ (fun _ hw ↦ Submodule.smul_mem _ _ (Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨⟨v, hBfin.mem_toFinset.mpr hv⟩, Finset.mem_attach _ _, hw⟩))))
    -- Step 4: pull back `T₀` to `H` and clear rational denominators via `D > 0`
    let pre : (Fin n → ℚ) → ↥H := fun t ↦ if ht : t ∈ S then Classical.choose ht else 0
    have hpre_eq : ∀ {t : Fin n → ℚ}, t ∈ S → f (pre t) = t := fun ht ↦ by
      simp only [pre, ht, ↓reduceDIte]
      exact Classical.choose_spec ht
    refine ⟨T₀.image (fun t ↦ (pre t : A)), fun x hx ↦ ?_⟩
    rcases Submodule.mem_span_set.mp (hV_le_T₀ (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)) with
      ⟨q, hq_sub, hq_sum⟩
    rcases exists_pos_nat_mul_rat_eq_int q.support q with ⟨D, c, hD_pos, hc_eq⟩
    let y : ↥H := ∑ t ∈ q.support, c t • pre t
    have hy_mem : (y : A) ∈
        AddSubgroup.closure ((T₀.image (fun t ↦ (pre t : A)) : Finset A) : Set A) := by
      have hcoe : (y : A) = ∑ t ∈ q.support, c t • (pre t : A) := by
        change H.subtype (∑ t ∈ q.support, c t • pre t) = _
        simp [map_sum, map_zsmul]
      rw [hcoe]
      exact AddSubgroup.sum_mem _ (fun t ht ↦ AddSubgroup.zsmul_mem _
        (AddSubgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (hq_sub ht)))) _)
    have hfy : f y = f (D • ⟨x, hx⟩) := by
      calc
        f y = ∑ t ∈ q.support, (c t : ℤ) • t := by
              simp only [y, map_sum, map_zsmul]
              exact Finset.sum_congr rfl fun t ht ↦ by rw [hpre_eq (hT₀_sub (hq_sub ht))]
        _ = (D : ℚ) • ∑ t ∈ q.support, q t • t :=
              sum_zsmul_eq_natCast_smul_sum q.support hc_eq id
        _ = (D : ℚ) • f ⟨x, hx⟩ := congrArg ((D : ℚ) • ·) hq_sum
        _ = f (D • ⟨x, hx⟩) := by rw [map_nsmul, Nat.cast_smul_eq_nsmul]
    have hval : D • x = (y : A) := by simpa using (congrArg Subtype.val (hf hfy)).symm
    exact mem_pureClosure.mpr ⟨D, hD_pos, hval ▸ hy_mem⟩

end FiniteRankSubgroup

section FreeAbelian

/-- An additive abelian group `A` is *free abelian* if it is a free `ℤ`-module
(`Module.Free ℤ A`). -/
def IsFreeAbelian (A : Type*) [AddCommGroup A] : Prop :=
  Module.Free ℤ A

/-- Definitional characterization of `IsFreeAbelian`. -/
theorem isFreeAbelian_def (A : Type*) [AddCommGroup A] :
    IsFreeAbelian A ↔ Module.Free ℤ A :=
  Iff.rfl

/-- An abelian group admitting a `ℤ`-basis is free abelian. -/
theorem isFreeAbelian_of_basis {A : Type*} [AddCommGroup A] {ι : Type*}
    (b : Module.Basis ι ℤ A) : IsFreeAbelian A :=
  Module.Free.of_basis b

/-- Being free abelian is preserved under additive group isomorphisms. -/
theorem isFreeAbelian_of_addEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hA : IsFreeAbelian A) (e : A ≃+ B) : IsFreeAbelian B :=
  have : Module.Free ℤ A := hA
  Module.Free.of_equiv e.toIntLinearEquiv

/-- Additive group isomorphisms preserve and reflect `IsFreeAbelian`. -/
theorem isFreeAbelian_iff_of_addEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) : IsFreeAbelian A ↔ IsFreeAbelian B :=
  ⟨fun hA ↦ isFreeAbelian_of_addEquiv hA e, fun hB ↦ isFreeAbelian_of_addEquiv hB e.symm⟩

/-- Every `FreeAbelianGroup ι` is free abelian. -/
@[simp]
theorem isFreeAbelian_freeAbelianGroup (ι : Type*) : IsFreeAbelian (FreeAbelianGroup ι) :=
  (isFreeAbelian_def _).mpr inferInstance

/-- `ℤ` is free abelian. -/
@[simp]
theorem isFreeAbelian_int : IsFreeAbelian ℤ :=
  Module.Free.self ℤ

/-- Any subsingleton abelian group is free abelian. -/
@[simp]
theorem isFreeAbelian_of_subsingleton (A : Type*) [AddCommGroup A] [Subsingleton A] :
    IsFreeAbelian A :=
  Module.Free.of_subsingleton ℤ A

/-- Finitely supported integer-valued functions `ι →₀ ℤ` form a free abelian group. -/
@[simp]
theorem isFreeAbelian_finsupp (ι : Type*) : IsFreeAbelian (ι →₀ ℤ) :=
  (isFreeAbelian_def _).mpr inferInstance

/-- The product of two free abelian groups is free abelian. -/
theorem isFreeAbelian_prod {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hA : IsFreeAbelian A) (hB : IsFreeAbelian B) : IsFreeAbelian (A × B) :=
  have : Module.Free ℤ A := hA
  have : Module.Free ℤ B := hB
  (isFreeAbelian_def _).mpr inferInstance

/-- Every free abelian group is torsion-free. -/
theorem isAddTorsionFree_of_isFreeAbelian {A : Type*} [AddCommGroup A]
    (hA : IsFreeAbelian A) : IsAddTorsionFree A :=
  have : Module.Free ℤ A := hA
  have : HasUniqueDiv A := HasUniqueDiv.of_isTorsionFree ℤ A
  inferInstance

/-- Universe-polymorphic characterization of free abelian groups via isomorphism to
`FreeAbelianGroup ι`. -/
theorem isFreeAbelian_iff_exists_addEquiv_freeAbelianGroup {A : Type u} [AddCommGroup A] :
    IsFreeAbelian A ↔ ∃ ι : Type u, Nonempty (A ≃+ FreeAbelianGroup ι) := by
  constructor
  · intro hA
    have : Module.Free ℤ A := hA
    exact ⟨Module.Free.ChooseBasisIndex ℤ A,
      ⟨(Module.Free.chooseBasis ℤ A).repr.toAddEquiv.trans
        (FreeAbelianGroup.equivFinsupp (X := _)).symm⟩⟩
  · rintro ⟨ι, ⟨e⟩⟩
    exact (isFreeAbelian_iff_of_addEquiv e).mpr (isFreeAbelian_freeAbelianGroup ι)

end FreeAbelian

section PrueferKaplansky

variable {A : Type*} [AddCommGroup A]

/-- Direct form of the Prüfer--Kaplansky splitting theorem: if `A ⧸ H` is torsion-free and
finitely generated, then `A ⧸ H` is free abelian, `QuotientAddGroup.mk' H` admits an additive
section, `H` admits a finitely generated free abelian complement `K`, and `A ≃+ H × (A ⧸ H)`. -/
theorem torsionFree_fgQuotient_directSummand (H : AddSubgroup A)
    [IsAddTorsionFree (A ⧸ H)] [AddGroup.FG (A ⧸ H)] :
    IsFreeAbelian (A ⧸ H) ∧
      (∃ s : (A ⧸ H) →+ A,
        (QuotientAddGroup.mk' H).comp s = AddMonoidHom.id (A ⧸ H)) ∧
      (∃ K : AddSubgroup A, IsCompl H K ∧ AddGroup.FG K ∧ IsFreeAbelian K) ∧
      Nonempty (A ≃+ ↥H × (A ⧸ H)) := by
  -- Step 1: deduce freeness of `A ⧸ H` and lift a `ℤ`-basis to define an additive section `s`
  have : Module.Finite ℤ (A ⧸ H) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have : Module.IsTorsionFree ℤ (A ⧸ H) :=
    Module.isTorsionFree_int_iff_hasUniqueDiv.mpr IsAddTorsionFree.hasUniqueDiv
  have hQfree : IsFreeAbelian (A ⧸ H) := Module.free_of_finite_type_torsion_free'
  have : Module.Free ℤ (A ⧸ H) := hQfree
  let b := Module.Free.chooseBasis ℤ (A ⧸ H)
  let sLin : (A ⧸ H) →ₗ[ℤ] A :=
    b.constr ℤ fun i ↦ Classical.choose (QuotientAddGroup.mk'_surjective H (b i))
  let s : (A ⧸ H) →+ A := sLin.toAddMonoidHom
  have hsec : (QuotientAddGroup.mk' H).comp s = AddMonoidHom.id (A ⧸ H) := by
    have hlin : (QuotientAddGroup.mk' H).toIntLinearMap.comp sLin = LinearMap.id := b.ext fun i ↦ by
      simp only [LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap, sLin,
        Module.Basis.constr_basis, LinearMap.id_apply]
      exact Classical.choose_spec (QuotientAddGroup.mk'_surjective H (b i))
    ext q
    exact LinearMap.congr_fun hlin q
  have hsec_apply : ∀ q : A ⧸ H, QuotientAddGroup.mk' H (s q) = q :=
    fun q ↦ DFunLike.congr_fun hsec q
  -- Step 2: prove `K = s.range` is a finitely generated free abelian complement to `H`
  let K : AddSubgroup A := s.range
  have hcompl : IsCompl H K := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨eq_bot_iff.mpr ?_, eq_top_iff.mpr ?_⟩
    · rintro x ⟨hxH, q, rfl⟩
      have hq0 : q = 0 := by
        rw [← hsec_apply q]
        exact (QuotientAddGroup.eq_zero_iff (s q)).mpr hxH
      simp [hq0]
    · intro x _
      have hxsub : x - s (QuotientAddGroup.mk' H x) ∈ H := by
        rw [← QuotientAddGroup.eq_zero_iff]
        change QuotientAddGroup.mk' H (x - s (QuotientAddGroup.mk' H x)) = 0
        rw [map_sub, hsec_apply, sub_self]
      rw [← sub_add_cancel x (s (QuotientAddGroup.mk' H x))]
      exact AddSubgroup.add_mem_sup hxsub (AddMonoidHom.mem_range.mpr ⟨_, rfl⟩)
  have hs_inj : Function.Injective s := fun q₁ q₂ hq ↦ by
    simpa [hsec_apply] using congrArg (QuotientAddGroup.mk' H) hq
  let eK : (A ⧸ H) ≃+ ↥K := AddEquiv.ofBijective s.rangeRestrict
    ⟨fun _ _ h ↦ hs_inj (congrArg Subtype.val h), fun ⟨_, q, hq⟩ ↦ ⟨q, Subtype.ext hq⟩⟩
  have hK_fg : AddGroup.FG ↥K := Module.Finite.iff_addGroup_fg.mp
    (Module.Finite.of_surjective eK.toAddMonoidHom.toIntLinearMap eK.surjective)
  -- Step 3: assemble the product splitting equivalence `A ≃+ H × (A ⧸ H)`
  let eProd : A ≃+ ↥H × (A ⧸ H) :=
    { toFun := fun x ↦ (⟨x - s (QuotientAddGroup.mk' H x), by
        rw [← QuotientAddGroup.eq_zero_iff]
        change QuotientAddGroup.mk' H (x - s (QuotientAddGroup.mk' H x)) = 0
        rw [map_sub, hsec_apply, sub_self]⟩, QuotientAddGroup.mk' H x)
      invFun := fun p ↦ (p.1 : A) + s p.2
      left_inv := fun x ↦ by simp
      right_inv := fun ⟨h, q⟩ ↦ by
        have hmh : QuotientAddGroup.mk' H (h : A) = 0 :=
          (QuotientAddGroup.eq_zero_iff (h : A)).mpr h.2
        ext <;> simp [map_add, hmh, hsec_apply]
      map_add' := fun _ _ ↦ by
        ext
        · simp [map_add]; abel
        · simp [map_add] }
  exact ⟨hQfree, ⟨s, hsec⟩, ⟨K, hcompl, hK_fg, (isFreeAbelian_iff_of_addEquiv eK).mp hQfree⟩,
    ⟨eProd⟩⟩

/-- **Prüfer--Kaplansky splitting lemma**: if `A` is torsion-free and `H ≤ A` is a pure
subgroup with finitely generated quotient `A ⧸ H`, then `A ⧸ H` is free abelian, `A ⧸ H` splits
into `A`, `H` has a finitely generated free abelian complement in `A`, and `A ≃+ ↥H × (A ⧸ H)`. -/
theorem pureSubgroup_fgQuotient_directSummand [IsAddTorsionFree A] {H : AddSubgroup A}
    (hH : IsPureSubgroup H) [AddGroup.FG (A ⧸ H)] :
    IsFreeAbelian (A ⧸ H) ∧
      (∃ s : (A ⧸ H) →+ A,
        (QuotientAddGroup.mk' H).comp s = AddMonoidHom.id (A ⧸ H)) ∧
      (∃ K : AddSubgroup A, IsCompl H K ∧ AddGroup.FG K ∧ IsFreeAbelian K) ∧
      Nonempty (A ≃+ ↥H × (A ⧸ H)) := by
  have : IsAddTorsionFree (A ⧸ H) := isAddTorsionFree_quotient_of_isPureSubgroup hH
  exact torsionFree_fgQuotient_directSummand H

end PrueferKaplansky

section Pontryagin

/-- A free abelian subgroup of finite rank in a torsion-free abelian group is finitely
generated. -/
theorem addGroup_fg_of_isFreeAbelian_of_isFiniteRankSubgroup {A : Type*} [AddCommGroup A]
    [IsAddTorsionFree A] {H : AddSubgroup A} (hRank : IsFiniteRankSubgroup H)
    (hFree : IsFreeAbelian ↥H) : AddGroup.FG ↥H := by
  classical
  rcases (isFiniteRankSubgroup_iff_exists_injective_rat H).mp hRank with ⟨n, f, hf⟩
  have : Module.Free ℤ ↥H := hFree
  let b := Module.Free.chooseBasis ℤ ↥H
  let v : Module.Free.ChooseBasisIndex ℤ ↥H → (Fin n → ℚ) := fun k ↦ f (b k)
  have hv_indep : LinearIndependent ℚ v := by
    rw [linearIndependent_iff']
    intro s g hg k hk
    rcases exists_pos_nat_mul_rat_eq_int s g with ⟨D, c, hD_pos, hc_eq⟩
    have hsum0 : f (∑ i ∈ s, c i • b i) = 0 := by
      rw [map_sum]
      calc
        ∑ i ∈ s, f (c i • b i) = ∑ i ∈ s, (c i : ℤ) • v i :=
            Finset.sum_congr rfl fun i _ ↦ map_zsmul f _ _
        _ = (D : ℚ) • ∑ i ∈ s, g i • v i :=
            sum_zsmul_eq_natCast_smul_sum s hc_eq v
        _ = 0 := by rw [hg, smul_zero]
    have hci0 : c k = 0 := linearIndependent_iff'.mp b.linearIndependent s c
      (hf (by simpa using hsum0)) k hk
    exact (mul_eq_zero.mp (by rw [← hc_eq k hk, hci0, Int.cast_zero])).resolve_left
      (Nat.cast_ne_zero.mpr hD_pos.ne')
  have hfin_idx : Finite (Module.Free.ChooseBasisIndex ℤ ↥H) := hv_indep.finite
  rw [← Module.Finite.iff_addGroup_fg]
  have : Module.Finite ℤ (Module.Free.ChooseBasisIndex ℤ ↥H → ℤ) := Module.Finite.pi
  let e := (Finsupp.linearEquivFunOnFinite ℤ ℤ (Module.Free.ChooseBasisIndex ℤ ↥H)).symm.trans
    b.repr.symm
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

/-- Every finite-rank subgroup of a free abelian group is finitely generated and free abelian. -/
theorem fg_and_isFreeAbelian_of_isFiniteRankSubgroup {A : Type*} [AddCommGroup A]
    (hA : IsFreeAbelian A) {H : AddSubgroup A} (hH : IsFiniteRankSubgroup H) :
    AddGroup.FG ↥H ∧ IsFreeAbelian ↥H := by
  classical
  -- Step 1: trap the witness finset `F` inside a finitely generated coordinate span `M`
  have : IsAddTorsionFree A := isAddTorsionFree_of_isFreeAbelian hA
  have : Module.Free ℤ A := hA
  rcases hH with ⟨F, hF⟩
  let b := Module.Free.chooseBasis ℤ A
  let S : Finset (Module.Free.ChooseBasisIndex ℤ A) := F.biUnion (fun x ↦ (b.repr x).support)
  let M : Submodule ℤ A := Submodule.span ℤ (b '' (S : Set (Module.Free.ChooseBasisIndex ℤ A)))
  have hF_sub_M : AddSubgroup.closure (F : Set A) ≤ M.toAddSubgroup := by
    rw [AddSubgroup.closure_le]
    intro x hx
    exact b.mem_span_image.mpr (fun i hi ↦ Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨x, hx, hi⟩))
  -- Step 2: show `M` is pure so `H ≤ pureClosure ⟨F⟩ ≤ M`
  have hM_pure : IsPureSubgroup M.toAddSubgroup := by
    rw [isPureSubgroup_iff_mem_of_isAddTorsionFree]
    intro n y hn hny
    rw [Submodule.mem_toAddSubgroup, b.mem_span_image]
    intro i hi
    apply b.mem_span_image.mp hny
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hi ⊢
    rw [← natCast_zsmul, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero (Int.natCast_ne_zero.mpr hn) hi
  have hH_le_M : H.toIntSubmodule ≤ Submodule.span ℤ (Set.range (fun s : S ↦ b s.1)) := by
    have hle : H.toIntSubmodule ≤ M := by
      rw [← Submodule.toAddSubgroup_le, AddSubgroup.toIntSubmodule_toAddSubgroup]
      exact hF.trans (pureClosure_le_of_isPureSubgroup hF_sub_M hM_pure)
    have hMeq : M = Submodule.span ℤ (Set.range (fun s : S ↦ b s.1)) := by
      dsimp only [M]
      congr 1
      ext x
      simp
    exact hMeq ▸ hle
  -- Step 3: deduce freeness of `H` over the PID `ℤ` and finite generation via finite rank
  have hbS : LinearIndependent ℤ (fun s : S ↦ b s.1) :=
    b.linearIndependent.comp Subtype.val Subtype.coe_injective
  obtain ⟨_, bH⟩ := Submodule.basisOfPidOfLESpan hbS hH_le_M
  have hFreeH : IsFreeAbelian ↥H :=
    isFreeAbelian_of_addEquiv (isFreeAbelian_of_basis bH) (AddEquiv.refl _)
  exact ⟨addGroup_fg_of_isFreeAbelian_of_isFiniteRankSubgroup ⟨F, hF⟩ hFreeH, hFreeH⟩

/-- **Pontryagin's criterion**: a countable torsion-free abelian group `A` is free abelian if and
only if every finite-rank subgroup of `A` is free abelian. -/
theorem pontryagin_countableSubgroupFree_iff {A : Type*} [AddCommGroup A] [Countable A]
    [IsAddTorsionFree A] :
    IsFreeAbelian A ↔ ∀ H : AddSubgroup A, IsFiniteRankSubgroup H → IsFreeAbelian ↥H := by
  classical
  constructor
  · intro hA H hH
    exact (fg_and_isFreeAbelian_of_isFiniteRankSubgroup hA hH).2
  · intro hAll
    have : Module.IsTorsionFree ℤ A :=
      Module.isTorsionFree_int_iff_hasUniqueDiv.mpr IsAddTorsionFree.hasUniqueDiv
    refine PaperLib.AddCommGroup.module_free_of_countable_of_fg_pureClosure fun M hM ↦ ?_
    rcases hM with ⟨F, hF⟩
    have hM_le : M.toAddSubgroup ≤ AddSubgroup.closure (F : Set A) := by
      rw [← hF]
      intro x hx
      exact Submodule.span_induction (fun _ hy ↦ AddSubgroup.subset_closure hy)
        (AddSubgroup.zero_mem _) (fun _ _ _ _ ha hb ↦ AddSubgroup.add_mem _ ha hb)
        (fun n _ _ ha ↦ AddSubgroup.zsmul_mem _ ha n) hx
    have hle : (PaperLib.AddCommGroup.pureClosure M).toAddSubgroup ≤
        pureClosure (AddSubgroup.closure (F : Set A)) := by
      have heq :
          (PaperLib.AddCommGroup.pureClosure M).toAddSubgroup = pureClosure M.toAddSubgroup := by
        rw [pureClosure_eq_addCommGroup_pureClosure]
        rfl
      rw [heq]
      exact pureClosure_mono hM_le
    have hRank : IsFiniteRankSubgroup (PaperLib.AddCommGroup.pureClosure M).toAddSubgroup :=
      ⟨F, hle⟩
    have hFG : AddGroup.FG ↥(PaperLib.AddCommGroup.pureClosure M).toAddSubgroup :=
      addGroup_fg_of_isFreeAbelian_of_isFiniteRankSubgroup hRank (hAll _ hRank)
    rcases AddGroup.fg_iff.mp hFG with ⟨S, hS, hSfin⟩
    have hspan : Submodule.span ℤ (Subtype.val '' S) = PaperLib.AddCommGroup.pureClosure M := by
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]
        rintro x ⟨y, _, rfl⟩
        exact y.2
      · intro x hx
        have hmem : ∀ z : ↥(PaperLib.AddCommGroup.pureClosure M).toAddSubgroup,
            z ∈ AddSubgroup.closure S → (z : A) ∈ Submodule.span ℤ (Subtype.val '' S) := by
          intro z hz
          induction hz using AddSubgroup.closure_induction with
          | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
          | zero => exact Submodule.zero_mem _
          | add _ _ _ _ iha ihb => exact Submodule.add_mem _ iha ihb
          | neg _ _ iha => exact Submodule.neg_mem _ iha
        exact hmem ⟨x, hx⟩ (hS ▸ trivial)
    exact hspan ▸ Submodule.fg_span (hSfin.image Subtype.val)

/-- Every subgroup of a countable free abelian group is free abelian. -/
theorem isFreeAbelian_subgroup_of_countable {A : Type*} [AddCommGroup A] [Countable A]
    (hA : IsFreeAbelian A) (H : AddSubgroup A) : IsFreeAbelian ↥H := by
  have : IsAddTorsionFree A := isAddTorsionFree_of_isFreeAbelian hA
  have : IsAddTorsionFree ↥H := isAddTorsionFree_addSubgroup H
  rw [pontryagin_countableSubgroupFree_iff]
  intro K hK
  have hFreeImg : IsFreeAbelian ↥(K.map H.subtype) :=
    (fg_and_isFreeAbelian_of_isFiniteRankSubgroup hA (isFiniteRankSubgroup_map H.subtype hK)).2
  let φ : ↥K →+ ↥(K.map H.subtype) :=
    { toFun := fun x ↦ ⟨(x : A), ⟨x.1, x.2, rfl⟩⟩
      map_zero' := by ext; rfl
      map_add' := fun _ _ ↦ by ext; rfl }
  have hφ_bij : Function.Bijective φ :=
    ⟨fun x₁ x₂ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : ↥(K.map H.subtype) ↦ (z : A)) h)),
     fun ⟨_, x, hx, hxz⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxz⟩⟩
  exact isFreeAbelian_of_addEquiv hFreeImg (AddEquiv.ofBijective φ hφ_bij).symm

/-- A countable abelian group `A` is free abelian if and only if every one of its
subgroups is free abelian. -/
theorem isFreeAbelian_iff_forall_subgroup_isFreeAbelian {A : Type*} [AddCommGroup A] [Countable A] :
    IsFreeAbelian A ↔ ∀ H : AddSubgroup A, IsFreeAbelian ↥H :=
  ⟨fun hA H ↦ isFreeAbelian_subgroup_of_countable hA H, fun h ↦
    isFreeAbelian_of_addEquiv (h ⊤) AddSubgroup.topEquiv⟩

end Pontryagin

section BaerSpecker

/-- The Baer--Specker group `ℕ → ℤ` is not a free `ℤ`-module. -/
theorem baerSpeckerGroup_not_moduleFree : ¬ Module.Free ℤ (ℕ → ℤ) := by
  classical
  -- Step 1: assume a `ℤ`-basis `b` and isolate the countable span `M` of finitely supported
  -- sequences
  intro hFree
  let b := Module.Free.chooseBasis ℤ (ℕ → ℤ)
  let ι := Module.Free.ChooseBasisIndex ℤ (ℕ → ℤ)
  let J : Set ι := ⋃ s : (ℕ →₀ ℤ), ((b.repr (s : ℕ → ℤ)).support : Set ι)
  have hJ_count : J.Countable :=
    Set.countable_iUnion (fun s ↦ (b.repr (s : ℕ → ℤ)).support.countable_toSet)
  let M : Submodule ℤ (ℕ → ℤ) := Submodule.span ℤ (b '' J)
  have hFinsupp_mem : ∀ s : ℕ →₀ ℤ, (s : ℕ → ℤ) ∈ M := fun s ↦
    b.mem_span_image.mpr (fun i hi ↦ Set.mem_iUnion.mpr ⟨s, hi⟩)
  -- Step 2: deduce countability of `M` and enumerate it via `m : ℕ → M`
  have : Countable ↥J := hJ_count.to_subtype
  let mapJ : (↥J →₀ ℤ) → (ℕ → ℤ) := Finsupp.linearCombination ℤ (fun j : ↥J ↦ b j.1)
  have hrange_mapJ : Set.range mapJ = (M : Set (ℕ → ℤ)) := by
    ext x
    constructor
    · rintro ⟨f, rfl⟩
      change Finsupp.linearCombination ℤ (fun j : ↥J ↦ b j.1) f ∈ M
      rw [Finsupp.linearCombination_apply]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, j.2,
        rfl⟩)
    · intro hx
      rw [SetLike.mem_coe, show M = Submodule.span ℤ (b '' J) from rfl,
        Submodule.mem_span_image_iff_exists_fun] at hx
      rcases hx with ⟨t, ht_sub, c, hc⟩
      refine ⟨∑ i : t, Finsupp.single ⟨i.1, ht_sub i.2⟩ (c i), ?_⟩
      change Finsupp.linearCombination ℤ (fun j : ↥J ↦ b j.1) _ = x
      simp only [map_sum, Finsupp.linearCombination_single]
      exact hc
  have hM_count : (M : Set (ℕ → ℤ)).Countable := hrange_mapJ ▸ Set.countable_range mapJ
  have : Countable ↥M := hM_count.to_subtype
  obtain ⟨m, hm_surj⟩ := exists_surjective_nat ↥M
  -- Step 3: diagonalize outside `M` using factorial multiples
  let x : ℕ → ℤ := fun n ↦
    (Nat.factorial (n + 1) : ℤ) * (if (m n : ℕ → ℤ) n = (Nat.factorial (n + 1) : ℤ) then 2 else 1)
  have hx_not_mem : x ∉ M := fun hxM ↦ by
    rcases hm_surj ⟨x, hxM⟩ with ⟨n, hn⟩
    have hval : (m n : ℕ → ℤ) n = x n := congrFun (congrArg Subtype.val hn) n
    dsimp only [x] at hval
    have : (0 : ℤ) < (Nat.factorial (n + 1) : ℤ) := Int.natCast_pos.mpr (Nat.factorial_pos _)
    split_ifs at hval with heq
    · rw [heq] at hval; linarith
    · rw [mul_one] at hval; exact heq hval
  -- Step 4: show `x` is congruent modulo `k` to a truncated sequence in `M` for every `k ≥ 1`
  have hx_div : ∀ k : ℕ, 1 ≤ k → ∃ s ∈ M, ∃ y : ℕ → ℤ, x = s + (k : ℤ) • y := by
    intro k hk
    let s₀ : ℕ →₀ ℤ := Finsupp.onFinset (Finset.range k) (fun n ↦ if n < k then x n else 0)
      (fun n hn ↦ Finset.mem_range.mpr (by by_contra hle; simp [hle] at hn))
    let y : ℕ → ℤ := fun n ↦ if n < k then 0 else
      ((Nat.factorial (n + 1) / k : ℕ) : ℤ) *
        (if (m n : ℕ → ℤ) n = (Nat.factorial (n + 1) : ℤ) then 2 else 1)
    refine ⟨(s₀ : ℕ → ℤ), hFinsupp_mem s₀, y, ?_⟩
    ext n
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, s₀, Finsupp.onFinset_apply]
    by_cases hn : n < k
    · simp [y, hn]
    · have hfac : (k : ℤ) * ((Nat.factorial (n + 1) / k : ℕ) : ℤ) =
          (Nat.factorial (n + 1) : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_factorial hk
          (Nat.le_succ_of_le (Nat.le_of_not_lt hn)))
      simp only [hn, ↓reduceIte, zero_add, y, x]
      rw [← mul_assoc, hfac]
  -- Step 5: force all coordinates outside `J` to vanish, contradicting `x ∉ M`
  have hx_mem : x ∈ M := by
    rw [show M = Submodule.span ℤ (b '' J) from rfl, b.mem_span_image]
    intro i hi
    by_contra hiJ
    have hi0 : b.repr x i ≠ 0 := Finsupp.mem_support_iff.mp hi
    let k : ℕ := (b.repr x i).natAbs + 1
    rcases hx_div k (Nat.le_add_left 1 _) with ⟨s, hsM, y, hxy⟩
    have hsi : b.repr s i = 0 := by
      by_contra hne
      exact hiJ (b.mem_span_image.mp hsM (Finsupp.mem_support_iff.mpr hne))
    have hdvd : (k : ℤ) ∣ b.repr x i := ⟨b.repr y i, by
      rw [hxy, map_add, map_zsmul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        hsi, zero_add, smul_eq_mul]⟩
    have hle : k ≤ (b.repr x i).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hi0) (Int.ofNat_dvd_left.mp hdvd)
    omega
  exact hx_not_mem hx_mem

/-- The Baer--Specker group `ℕ → ℤ` is not free abelian. -/
theorem baerSpeckerGroup_notFreeAbelian : ¬ IsFreeAbelian (ℕ → ℤ) :=
  baerSpeckerGroup_not_moduleFree

/-- The Baer--Specker group `ℕ → ℤ` is not isomorphic to `FreeAbelianGroup ι` for any `ι`. -/
theorem baerSpeckerGroup_not_exists_addEquiv_freeAbelianGroup :
    ¬ ∃ ι : Type u, Nonempty ((ℕ → ℤ) ≃+ FreeAbelianGroup ι) := by
  rintro ⟨ι, ⟨e⟩⟩
  exact baerSpeckerGroup_notFreeAbelian
    ((isFreeAbelian_iff_of_addEquiv e).mpr (isFreeAbelian_freeAbelianGroup ι))

end BaerSpecker

section SpeckerSlenderDual

private def speckerScale (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => speckerScale w k * (w k + 1)

private lemma speckerScale_pos (w : ℕ → ℕ) : ∀ k, 0 < speckerScale w k
  | 0 => Nat.one_pos
  | k + 1 => Nat.mul_pos (speckerScale_pos w k) (Nat.succ_pos _)

private lemma speckerScale_dvd_succ (w : ℕ → ℕ) {k j : ℕ} (hkj : k < j) :
    speckerScale w (k + 1) ∣ speckerScale w j := by
  induction j with
  | zero => exact False.elim (Nat.not_lt_zero k hkj)
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkj with hlt | rfl
    · exact dvd_mul_of_dvd_left (ih hlt) _
    · exact dvd_rfl

/-- **Specker's slenderness lemma**: every additive homomorphism `(ℕ → ℤ) →+ ℤ` vanishes on all
sequences supported at indices `≥ N` for some finite threshold `N : ℕ`. -/
theorem specker_hom_finiteSupport (φ : (ℕ → ℤ) →+ ℤ) :
    ∃ N : ℕ, ∀ f : ℕ → ℤ, (∀ n < N, f n = 0) → φ f = 0 := by
  classical
  -- Step 1: assume counterexample tails `g k` with `φ (g k) ≠ 0` and form super-growing sums `F s`
  by_contra hnone
  push Not at hnone
  let g : ℕ → (ℕ → ℤ) := fun k ↦ Classical.choose (hnone k)
  have hg_zero : ∀ k n, n < k → g k n = 0 := fun k ↦ (Classical.choose_spec (hnone k)).1
  have hg_ne : ∀ k, φ (g k) ≠ 0 := fun k ↦ (Classical.choose_spec (hnone k)).2
  let w : ℕ → ℕ := fun k ↦ (φ (g k)).natAbs
  let c : ℕ → ℕ := speckerScale w
  let F : Set ℕ → (ℕ → ℤ) :=
    fun s n ↦ ∑ k ∈ Finset.range (n + 1), if k ∈ s then (c k : ℤ) * g k n else 0
  -- Step 2: by Cantor's theorem on `Set ℕ → ℤ`, find `s₁, s₂` with `φ (F s₁) = φ (F s₂)`
  -- and least distinguishing index `k₀`
  have hnot_inj : ¬ Function.Injective (fun s : Set ℕ ↦ φ (F s)) := fun hinj ↦ by
    obtain ⟨e, he⟩ := Countable.exists_injective_nat ℤ
    exact Function.cantor_injective (e ∘ (fun s : Set ℕ ↦ φ (F s))) (he.comp hinj)
  rw [Function.not_injective_iff] at hnot_inj
  rcases hnot_inj with ⟨s₁', s₂', hφ_eq', hs_ne'⟩
  have hdiff' : ∃ k : ℕ, (k ∈ s₁' ↔ k ∉ s₂') := by
    by_contra hsame
    push Not at hsame
    apply hs_ne'
    ext k
    rcases hsame k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto
  let k₀ : ℕ := Nat.find hdiff'
  have hk₀_spec : k₀ ∈ s₁' ↔ k₀ ∉ s₂' := Nat.find_spec hdiff'
  have hk₀_min : ∀ j < k₀, (j ∈ s₁' ↔ j ∈ s₂') := fun j hj ↦ by
    have := Nat.find_min hdiff' hj
    tauto
  have hsymm : ∃ s₁ s₂ : Set ℕ, φ (F s₁) = φ (F s₂) ∧ k₀ ∈ s₁ ∧ k₀ ∉ s₂ ∧
      ∀ j < k₀, (j ∈ s₁ ↔ j ∈ s₂) := by
    by_cases hk1 : k₀ ∈ s₁'
    · exact ⟨s₁', s₂', hφ_eq', hk1, hk₀_spec.mp hk1, hk₀_min⟩
    · exact ⟨s₂', s₁', hφ_eq'.symm, by tauto, hk1, fun j hj ↦ (hk₀_min j hj).symm⟩
  rcases hsymm with ⟨s₁, s₂, hφ_eq, hk1, hk2, hk_min⟩
  -- Step 3: decompose `F s₁ - F s₂ = c k₀ • g k₀ + c (k₀ + 1) • T`
  let d : ℕ → ℕ := fun j ↦ c j / c (k₀ + 1)
  have hd_mul : ∀ j, k₀ < j → c (k₀ + 1) * d j = c j :=
    fun j hj ↦ Nat.mul_div_cancel' (speckerScale_dvd_succ w hj)
  let T : ℕ → ℤ := fun n ↦ ∑ j ∈ Finset.range (n + 1),
    if k₀ < j then (d j : ℤ) * ((if j ∈ s₁ then g j n else 0) - (if j ∈ s₂ then g j n else 0))
    else 0
  have hF_decomp : F s₁ - F s₂ = (c k₀ : ℤ) • g k₀ + (c (k₀ + 1) : ℤ) • T := by
    ext n
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, F, T]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        (if j ∈ s₁ then (c j : ℤ) * g j n else 0) -
          (if j ∈ s₂ then (c j : ℤ) * g j n else 0) =
        (if j = k₀ then (c k₀ : ℤ) * g k₀ n else 0) + (c (k₀ + 1) : ℤ) *
          (if k₀ < j then (d j : ℤ) *
            ((if j ∈ s₁ then g j n else 0) - (if j ∈ s₂ then g j n else 0)) else 0) := by
      intro j _
      rcases lt_trichotomy j k₀ with hlt | rfl | hgt
      · simp [hlt.ne, hlt.not_gt, hk_min j hlt]
      · simp [hk1, hk2]
      · have hmul : (c (k₀ + 1) : ℤ) * (d j : ℤ) = (c j : ℤ) := by exact_mod_cast hd_mul j hgt
        simp only [hgt.ne', ↓reduceIte, zero_add, hgt]
        split_ifs <;> simp [← mul_assoc, hmul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    by_cases hkn : k₀ ∈ Finset.range (n + 1)
    · rw [Finset.sum_eq_single k₀]
      · simp
      · intro j _ hjk; simp [hjk]
      · intro hk_abs; exact False.elim (hk_abs hkn)
    · have hnk : n < k₀ := by rw [Finset.mem_range] at hkn; omega
      rw [Finset.sum_eq_zero]
      · rw [hg_zero k₀ n hnk, mul_zero]
      · intro j hj; simp [show j ≠ k₀ from fun h ↦ hkn (h ▸ hj)]
  -- Step 4: apply `φ` and derive `w k₀ = (w k₀ + 1) * |φ T|`, contradiction
  have hφ_diff : φ (F s₁ - F s₂) = 0 := by rw [map_sub, hφ_eq, sub_self]
  rw [hF_decomp, map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul,
    Int.cast_id, Int.cast_id] at hφ_diff
  have hck_eq : (c (k₀ + 1) : ℤ) = (c k₀ : ℤ) * ((w k₀ : ℤ) + 1) := by simp [c, speckerScale]
  have hfactor : (c k₀ : ℤ) * (φ (g k₀) + ((w k₀ : ℤ) + 1) * φ T) = 0 := by
    rw [← hφ_diff, hck_eq]; ring
  have hsum0 := (mul_eq_zero.mp hfactor).resolve_left
    (Int.natCast_ne_zero.mpr (speckerScale_pos w k₀).ne')
  have habs := congrArg Int.natAbs (eq_neg_of_add_eq_zero_left hsum0)
  rw [Int.natAbs_neg, Int.natAbs_mul, ← Nat.cast_succ, Int.natAbs_natCast] at habs
  have hT_pos : 0 < (φ T).natAbs := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at habs
    exact hg_ne k₀ (Int.natAbs_eq_zero.mp habs)
  have hlt : w k₀ < (w k₀ + 1) * (φ T).natAbs :=
    lt_of_lt_of_le (Nat.lt_succ_self _)
      (by simpa [one_mul] using Nat.mul_le_mul_left (w k₀ + 1) hT_pos)
  change w k₀ = (w k₀ + 1) * (φ T).natAbs at habs
  exact hlt.ne habs

/-- Every homomorphism `φ : (ℕ → ℤ) →+ ℤ` evaluates on `f : ℕ → ℤ` as a finite coordinate sum
`∑ n ∈ Finset.range N, f n * φ (Pi.single n 1)`. -/
theorem specker_hom_eq_sum_single (φ : (ℕ → ℤ) →+ ℤ) :
    ∃ N : ℕ, (∀ f : ℕ → ℤ, (∀ n < N, f n = 0) → φ f = 0) ∧
      ∀ f : ℕ → ℤ, φ f = ∑ n ∈ Finset.range N, f n * φ (Pi.single n 1) := by
  classical
  obtain ⟨N, hN⟩ := specker_hom_finiteSupport φ
  refine ⟨N, hN, fun f ↦ ?_⟩
  let tail : ℕ → ℤ := f - ∑ n ∈ Finset.range N, f n • Pi.single n (1 : ℤ)
  have htail : ∀ m < N, tail m = 0 := fun m hm ↦ by
    simp only [tail, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single m (fun n _ hnm ↦ by simp [hnm.symm])
      (fun hm_abs ↦ False.elim (hm_abs (Finset.mem_range.mpr hm)))]
    simp
  have hφ_eq : φ f = φ (∑ n ∈ Finset.range N, f n • Pi.single n (1 : ℤ)) :=
    sub_eq_zero.mp (by simpa [tail, map_sub] using hN tail htail)
  rw [hφ_eq, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [map_zsmul, zsmul_eq_mul, Int.cast_id]

private noncomputable def slenderDualToFinsupp (φ : (ℕ → ℤ) →+ ℤ) : ℕ →₀ ℤ :=
  let N := Classical.choose (specker_hom_finiteSupport φ)
  Finsupp.onFinset (Finset.range N) (fun n ↦ φ (Pi.single n 1)) fun n hn ↦
    Finset.mem_range.mpr (Nat.lt_of_not_ge fun hge ↦ hn
      ((Classical.choose_spec (specker_hom_finiteSupport φ)) (Pi.single n 1) fun m hm ↦ by
        simp [Nat.ne_of_lt (lt_of_lt_of_le hm hge)]))

/-- Explicit additive equivalence `((ℕ → ℤ) →+ ℤ) ≃+ (ℕ →₀ ℤ)` sending `φ` to the finitely
supported sequence `n ↦ φ (Pi.single n 1)`. -/
noncomputable def slenderDualEquivFinsupp : ((ℕ → ℤ) →+ ℤ) ≃+ (ℕ →₀ ℤ) where
  toFun := slenderDualToFinsupp
  invFun c :=
    { toFun := fun f ↦ ∑ n ∈ c.support, c n * f n
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib] }
  left_inv φ := by
    classical
    ext f
    rcases specker_hom_eq_sum_single φ with ⟨N, hN_zero, hN_sum⟩
    have hsupp_sub : (slenderDualToFinsupp φ).support ⊆ Finset.range N := fun n hn ↦ by
      rw [Finsupp.mem_support_iff, slenderDualToFinsupp, Finsupp.onFinset_apply] at hn
      exact Finset.mem_range.mpr (Nat.lt_of_not_ge fun hge ↦ hn
        (hN_zero (Pi.single n 1) fun m hm ↦ by simp [Nat.ne_of_lt (lt_of_lt_of_le hm hge)]))
    change ∑ n ∈ (slenderDualToFinsupp φ).support, slenderDualToFinsupp φ n * f n = φ f
    rw [Finset.sum_subset hsupp_sub]
    · rw [hN_sum f]
      exact Finset.sum_congr rfl fun n _ ↦ by
        simp only [slenderDualToFinsupp, Finsupp.onFinset_apply, mul_comm]
    · intro n _ hnsupp
      rw [Finsupp.notMem_support_iff.mp hnsupp, zero_mul]
  right_inv c := by
    classical
    ext k
    change (∑ n ∈ c.support, c n * (Pi.single k (1 : ℤ) : ℕ → ℤ) n) = c k
    by_cases hk : k ∈ c.support
    · rw [Finset.sum_eq_single k (fun n _ hnk ↦ by simp [hnk]) (fun h ↦ False.elim (h hk))]
      simp
    · rw [Finsupp.notMem_support_iff.mp hk, Finset.sum_eq_zero fun n hn ↦ by
        simp [show n ≠ k from fun h ↦ hk (h ▸ hn)]]
  map_add' φ ψ := by
    ext k
    simp [slenderDualToFinsupp, Finsupp.onFinset_apply]

/-- Coordinate evaluation of `slenderDualEquivFinsupp`. -/
@[simp, grind =]
theorem slenderDualEquivFinsupp_apply (φ : (ℕ → ℤ) →+ ℤ) (n : ℕ) :
    slenderDualEquivFinsupp φ n = φ (Pi.single n 1) := by
  simp [slenderDualEquivFinsupp, slenderDualToFinsupp, Finsupp.onFinset_apply]

/-- Evaluation of the inverse of `slenderDualEquivFinsupp`. -/
@[simp, grind =]
theorem slenderDualEquivFinsupp_symm_apply (c : ℕ →₀ ℤ) (f : ℕ → ℤ) :
    slenderDualEquivFinsupp.symm c f = ∑ n ∈ c.support, c n * f n := by
  simp [slenderDualEquivFinsupp]

/-- Explicit additive equivalence `((ℕ → ℤ) →+ ℤ) ≃+ FreeAbelianGroup ℕ`. -/
noncomputable def slenderDualEquivFreeAbelianGroup :
    ((ℕ → ℤ) →+ ℤ) ≃+ FreeAbelianGroup ℕ :=
  slenderDualEquivFinsupp.trans (FreeAbelianGroup.equivFinsupp (X := ℕ)).symm

/-- Evaluation of `slenderDualEquivFreeAbelianGroup` in terms of `slenderDualEquivFinsupp`. -/
theorem slenderDualEquivFreeAbelianGroup_apply (φ : (ℕ → ℤ) →+ ℤ) :
    slenderDualEquivFreeAbelianGroup φ =
      (FreeAbelianGroup.equivFinsupp (X := ℕ)).symm (slenderDualEquivFinsupp φ) := by rfl

/-- Evaluation of the inverse of `slenderDualEquivFreeAbelianGroup` on sequences. -/
@[simp, grind =]
theorem slenderDualEquivFreeAbelianGroup_symm_apply (x : FreeAbelianGroup ℕ) (f : ℕ → ℤ) :
    slenderDualEquivFreeAbelianGroup.symm x f =
      ∑ n ∈ (FreeAbelianGroup.equivFinsupp (X := ℕ) x).support,
        (FreeAbelianGroup.equivFinsupp (X := ℕ) x) n * f n := by
  simp [slenderDualEquivFreeAbelianGroup]

/-- The inverse of `slenderDualEquivFreeAbelianGroup` maps basis element `of n` to evaluation at
coordinate `n`. -/
@[simp, grind =]
theorem slenderDualEquivFreeAbelianGroup_symm_of (n : ℕ) :
    slenderDualEquivFreeAbelianGroup.symm (FreeAbelianGroup.of n) =
      Pi.evalAddMonoidHom (fun _ : ℕ ↦ ℤ) n := by
  ext f
  simp

/-- Free-abelian dual of the Baer--Specker group: `(ℕ → ℤ) →+ ℤ` is free abelian of countably
infinite rank. -/
theorem isFreeAbelian_slenderDual : IsFreeAbelian ((ℕ → ℤ) →+ ℤ) :=
  (isFreeAbelian_iff_of_addEquiv slenderDualEquivFreeAbelianGroup).mpr
    (isFreeAbelian_freeAbelianGroup ℕ)

/-- **Specker's theorem**: every additive homomorphism `(ℕ → ℤ) →+ ℤ` depends on finitely many
coordinates and is a finite linear combination of coordinate evaluations; consequently
`((ℕ → ℤ) →+ ℤ) ≃+ (ℕ →₀ ℤ)` and `((ℕ → ℤ) →+ ℤ) ≃+ FreeAbelianGroup ℕ`. -/
theorem specker_slenderDual_zNatHom_freeCountable :
    (∀ φ : (ℕ → ℤ) →+ ℤ,
      ∃ N : ℕ, (∀ f : ℕ → ℤ, (∀ n < N, f n = 0) → φ f = 0) ∧
        ∀ f : ℕ → ℤ, φ f = ∑ n ∈ Finset.range N, f n * φ (Pi.single n 1)) ∧
      Nonempty (((ℕ → ℤ) →+ ℤ) ≃+ (ℕ →₀ ℤ)) ∧
      Nonempty (((ℕ → ℤ) →+ ℤ) ≃+ FreeAbelianGroup ℕ) :=
  ⟨specker_hom_eq_sum_single, ⟨slenderDualEquivFinsupp⟩, ⟨slenderDualEquivFreeAbelianGroup⟩⟩

end SpeckerSlenderDual

section SharpnessWitnesses

private lemma rat_isFiniteRankSubgroup_top : IsFiniteRankSubgroup (⊤ : AddSubgroup ℚ) := by
  refine ⟨{1}, fun q _ ↦ mem_pureClosure.mpr ⟨q.den, q.pos, ?_⟩⟩
  have hmem : q.num • (1 : ℚ) ∈ AddSubgroup.closure ({1} : Set ℚ) :=
    AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_singleton 1)) _
  have heq : (q.den : ℕ) • q = q.num • (1 : ℚ) := by
    rw [nsmul_eq_mul, zsmul_eq_mul, mul_one, mul_comm]
    exact Rat.mul_den_eq_num q
  simpa [heq] using hmem

/-- Sharpness witness for Pontryagin's criterion: `ℚ` is countable and torsion-free, has finite
rank (`IsFiniteRankSubgroup ⊤`), has every finitely generated subgroup free abelian, yet `ℚ`
itself is not free abelian. -/
theorem rat_sharpness_pontryagin :
    Countable ℚ ∧ IsAddTorsionFree ℚ ∧ IsFiniteRankSubgroup (⊤ : AddSubgroup ℚ) ∧
      (∀ H : AddSubgroup ℚ, AddGroup.FG ↥H → IsFreeAbelian ↥H) ∧ ¬ IsFreeAbelian ℚ := by
  refine ⟨inferInstance, inferInstance, rat_isFiniteRankSubgroup_top, ?_,
    PaperLib.AddCommGroup.not_module_free_rat⟩
  intro H hFG_H
  have : Module.Finite ℤ ↥H := Module.Finite.iff_addGroup_fg.mpr hFG_H
  have : IsAddTorsionFree ↥H := isAddTorsionFree_addSubgroup H
  have : Module.IsTorsionFree ℤ ↥H :=
    Module.isTorsionFree_int_iff_hasUniqueDiv.mpr IsAddTorsionFree.hasUniqueDiv
  exact Module.free_of_finite_type_torsion_free'

/-- Sharpness witness for the Prüfer--Kaplansky splitting lemma: `2ℤ ≤ ℤ` has finitely generated
quotient `ℤ ⧸ 2ℤ`, yet it is neither pure nor a direct summand of `ℤ`. -/
theorem twoZ_sharpness_directSummand :
    AddGroup.FG (ℤ ⧸ AddSubgroup.zmultiples (2 : ℤ)) ∧
      ¬ IsPureSubgroup (AddSubgroup.zmultiples (2 : ℤ)) ∧
      ¬ ∃ K : AddSubgroup ℤ, IsCompl (AddSubgroup.zmultiples (2 : ℤ)) K := by
  let H : AddSubgroup ℤ := AddSubgroup.zmultiples (2 : ℤ)
  have hFG : AddGroup.FG (ℤ ⧸ H) := by
    rw [← Module.Finite.iff_addGroup_fg]
    have : Module.Finite ℤ ℤ := Module.Finite.self ℤ
    exact Module.Finite.of_surjective (QuotientAddGroup.mk' H).toIntLinearMap
      (QuotientAddGroup.mk'_surjective H)
  have hNotPure : ¬ IsPureSubgroup H := fun hPure ↦ by
    have h1 : (1 : ℤ) ∈ H := (isPureSubgroup_iff_mem_of_isAddTorsionFree H).mp hPure 2 1
      (by norm_num) (by rw [Int.mem_zmultiples_iff]; norm_num)
    rw [Int.mem_zmultiples_iff] at h1
    norm_num at h1
  exact ⟨hFG, hNotPure, fun ⟨_, hHK⟩ ↦ hNotPure (isPureSubgroup_of_isCompl hHK)⟩

-- Non-vacuity contrast: `FreeAbelianGroup ℕ` is free abelian whereas `ℕ → ℤ` is not, and
-- `slenderDualEquivFinsupp` sends coordinate evaluation `eval 0` to `Finsupp.single 0 1`.
example :
    IsFreeAbelian (FreeAbelianGroup ℕ) ∧ ¬ IsFreeAbelian (ℕ → ℤ) ∧
      (Pi.evalAddMonoidHom (fun _ : ℕ ↦ ℤ) 0) (Pi.single 0 (1 : ℤ)) = 1 ∧
      slenderDualEquivFinsupp (Pi.evalAddMonoidHom (fun _ : ℕ ↦ ℤ) 0) = Finsupp.single 0 1 := by
  refine ⟨isFreeAbelian_freeAbelianGroup ℕ, baerSpeckerGroup_notFreeAbelian, by simp, ?_⟩
  ext n
  rw [slenderDualEquivFinsupp_apply]
  by_cases hn : n = 0 <;> simp [hn]

end SharpnessWitnesses

end PaperLib.GroupTheory.FreeAbelianGroup

end

