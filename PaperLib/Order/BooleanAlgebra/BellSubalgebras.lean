module

public import PaperLib.Order.BooleanAlgebra.Quotient
public import PaperLib.Order.BooleanAlgebra.SigmaLinked
public import PaperLib.SetTheory.Cardinal.IdealSaturation

import PaperLib.Meta.Megatheorem
import Mathlib.Data.Nat.Pairing

/-!
# Bell's $\sigma$-$n$-Linked Boolean Subalgebras of $\mathcal{P}(\mathbb{N})/\mathrm{fin}$

This module establishes Murray Bell's (1983) separating hierarchy of Boolean subalgebras of
$\mathcal{P}(\mathbb{N})/\mathrm{fin}$ (`(Order.Ideal.finiteIdeal ℕ).BooleanQuotient`): for
every `n ≥ 2`, we prove under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
that `(finiteIdeal ℕ).BooleanQuotient` contains a Boolean subalgebra that is $\sigma$-$n$-linked
(`BooleanAlgebra.IsSigmaLinked n`) yet fails to be $\sigma$-$(n + 1)$-linked, using an explicit
finite-layer tree-avoidance construction and direct prefix diagonalization on `ℕ → Fin (n + 1)`.
The module also records Bell's companion `megatheorem` separating the countable chain condition
(`Order.PataraiaAntimatroidSikorski.IsBooleanCCC`) from $\sigma$-$2$-linkedness, derives the
combined sequence and nontriviality corollaries, and establishes positive, negative, and
finiteness-sharpness witnesses under standard Lean axioms.

## Main declarations

* `Order.Ideal.bell_1983_exists_ccc_not_isSigmaLinked_two`: Bell's (1983) `megatheorem` constructing
  a `ccc` Boolean subalgebra of `(finiteIdeal ℕ).BooleanQuotient` that is not $\sigma$-$2$-linked.
* `Order.Ideal.bell_1983_exists_isSigmaLinked_not_succ`: standard Lean axioms proof of Bell's
  (1983) hierarchy theorem constructing, for every `n ≥ 2`, a $\sigma$-$n$-linked Boolean
  subalgebra of `(finiteIdeal ℕ).BooleanQuotient` that is not $\sigma$-$(n + 1)$-linked.
* `Order.Ideal.bell_1983_subalgebra_sequence`: `@[megatheorem_corollary]` packaging the full
  sequence of separating subalgebras.
* `Order.Ideal.bell_1983_exists_ccc_and_isSigmaLinked_not_succ`: standard Lean axioms corollary
  showing the `n ≥ 2` separating subalgebras are nontrivial, infinite, and satisfy `IsBooleanCCC`.
* `Order.Ideal.exists_nontrivial_isSigmaLinked_booleanSubalgebra_finiteIdeal_nat`: unmarked standard
  Lean axioms witness of a nontrivial Boolean subalgebra of `(finiteIdeal ℕ).BooleanQuotient`
  (order-isomorphic to `Set ℕ`) that is $\sigma$-$n$-linked for every `n : ℕ`.
* `Order.Ideal.not_isBooleanCCC_finiteIdeal_booleanQuotient_nat`,
  `Order.Ideal.not_isSigmaLinked_two_finiteIdeal_booleanQuotient_nat`, and
  `Order.Ideal.isSigmaLinked_one_finiteIdeal_booleanQuotient_nat`: unmarked standard Lean axioms
  witnesses showing the ambient quotient `(finiteIdeal ℕ).BooleanQuotient` is $\sigma$-$1$-linked
  yet fails `ccc` and $\sigma$-$2$-linkedness.
* `Order.Ideal.isSigmaLinked_finiteIdeal_booleanQuotient_fin_two`: unmarked standard Lean axioms
  sharpness witness showing `(finiteIdeal (Fin 2)).BooleanQuotient` collapses to a subsingleton
  and is $\sigma$-$n$-linked for every `n : ℕ`.

## References

* Murray Bell, *Two Boolean algebras with extreme cellular and compactness properties*,
  Canad. J. Math. 35 (1983), no. 5, 824–838 (`MR0735899`, `doi:10.4153/CJM-1983-047-7`).
* Sabine Koppelberg, *Handbook of Boolean Algebras*, Vol. 1, North-Holland, Amsterdam (1989).
-/

public section

namespace Order.Ideal

/-! ### 1. Murray Bell's (1983) CCC Non-$\sigma$-$2$-Linked Subalgebra (`megatheorem`) -/

/-- **Bell's (1983) CCC Non-$\sigma$-$2$-Linked Subalgebra Theorem**: there exists a Boolean
subalgebra `B` of `(finiteIdeal ℕ).BooleanQuotient` satisfying the countable chain condition
(`Order.PataraiaAntimatroidSikorski.IsBooleanCCC B`) that is not $\sigma$-$2$-linked
(`¬ BooleanAlgebra.IsSigmaLinked 2 B`).

Citation: Murray Bell (1983), *Two Boolean algebras with extreme cellular and compactness
properties*, Canad. J. Math. 35 (1983), no. 5, 824–838 (`MR0735899`,
`doi:10.4153/CJM-1983-047-7`). -/
megatheorem bell_1983_exists_ccc_not_isSigmaLinked_two :
    ∃ B : BooleanSubalgebra (finiteIdeal ℕ).BooleanQuotient,
      Order.PataraiaAntimatroidSikorski.IsBooleanCCC B ∧ ¬ BooleanAlgebra.IsSigmaLinked 2 B

/-! ### 2. Bell's (1983) $\sigma$-$n$-Linked Hierarchy Theorem (Standard Lean Axioms) -/

private abbrev TreeBranch (n : ℕ) : Type := ℕ → Fin (n + 1)

private def treeRestrict {n : ℕ} (m : ℕ) (f : TreeBranch n) : Fin m → Fin (n + 1) :=
  fun i ↦ f i.1

private def treeTrunc {n m k : ℕ} (hmk : m ≤ k) (u : Fin k → Fin (n + 1)) :
    Fin m → Fin (n + 1) :=
  fun i ↦ u ⟨i.1, lt_of_lt_of_le i.2 hmk⟩

private lemma treeTrunc_treeRestrict {n m k : ℕ} (hmk : m ≤ k) (f : TreeBranch n) :
    treeTrunc hmk (treeRestrict k f) = treeRestrict m f := rfl

private def IsTreeAvoiding (n : ℕ) (P : Finset (TreeBranch n)) : Prop :=
  ∀ (m : ℕ) (s : Fin m → Fin (n + 1)),
    ∃ j : Fin (n + 1), ∀ f ∈ P, treeRestrict m f = s → f m ≠ j

private lemma isTreeAvoiding_singleton {n : ℕ} (hn : 1 ≤ n) (f : TreeBranch n) :
    IsTreeAvoiding n {f} := by
  intro m _
  by_cases h0 : f m = ⟨0, Nat.succ_pos n⟩
  · refine ⟨⟨1, by omega⟩, fun g hg _ hEq ↦ ?_⟩
    rw [Finset.mem_singleton.mp hg, h0] at hEq
    exact absurd (congrArg Fin.val hEq) (by norm_num)
  · refine ⟨⟨0, Nat.succ_pos n⟩, fun g hg _ hEq ↦ ?_⟩
    rw [Finset.mem_singleton.mp hg] at hEq
    exact h0 hEq

private def BellLayer (n k : ℕ) : Type :=
  { S : Finset (Fin k → Fin (n + 1)) //
    ∀ (m : ℕ) (hmk : m < k) (s : Fin m → Fin (n + 1)),
      ∃ j : Fin (n + 1), ∀ u ∈ S, treeTrunc hmk.le u = s → u ⟨m, hmk⟩ ≠ j }

private instance instFiniteBellLayer (n k : ℕ) : Finite (BellLayer n k) :=
  Subtype.finite

private def bellLayerEmpty (n k : ℕ) : BellLayer n k :=
  ⟨∅, fun _ _ _ ↦ ⟨⟨0, Nat.succ_pos n⟩, fun _ hu ↦ False.elim (Finset.notMem_empty _ hu)⟩⟩

private abbrev BellBase (n : ℕ) : Type := Σ k : ℕ, BellLayer n k

private instance instCountableBellBase (n : ℕ) : Countable (BellBase n) :=
  inferInstance

private instance instInfiniteBellBase (n : ℕ) : Infinite (BellBase n) :=
  Infinite.of_injective (fun k : ℕ ↦ (⟨k, bellLayerEmpty n k⟩ : BellBase n))
    fun _ _ h ↦ congrArg Sigma.fst h

private def bellGenSet (n : ℕ) (f : TreeBranch n) : Set (BellBase n) :=
  { x : BellBase n | treeRestrict x.1 f ∈ x.2.1 }

private def bellGen (n : ℕ) (f : TreeBranch n) : (finiteIdeal (BellBase n)).BooleanQuotient :=
  (finiteIdeal (BellBase n)).mkBooleanQuotient (bellGenSet n f)

private def bellSubalgebra (n : ℕ) :
    BooleanSubalgebra (finiteIdeal (BellBase n)).BooleanQuotient :=
  BooleanSubalgebra.closure (Set.range (bellGen n))

private def elemConj {α ι : Type*} [BooleanAlgebra α] (a : ι → α)
    (P Q : Finset ι) : α :=
  (P.inf a) ⊓ (Q.inf fun g ↦ (a g)ᶜ)

private lemma elemConj_inf {α ι : Type*} [BooleanAlgebra α] [DecidableEq ι] (a : ι → α)
    (P₁ Q₁ P₂ Q₂ : Finset ι) :
    elemConj a P₁ Q₁ ⊓ elemConj a P₂ Q₂ = elemConj a (P₁ ∪ P₂) (Q₁ ∪ Q₂) := by
  simp only [elemConj, Finset.inf_union]
  exact inf_inf_inf_comm _ _ _ _

private lemma elemConj_anti {α ι : Type*} [BooleanAlgebra α] (a : ι → α)
    {P₁ P₂ Q₁ Q₂ : Finset ι} (hP : P₁ ⊆ P₂) (hQ : Q₁ ⊆ Q₂) :
    elemConj a P₂ Q₂ ≤ elemConj a P₁ Q₁ :=
  inf_le_inf (Finset.inf_mono hP) (Finset.inf_mono hQ)

private lemma elemConj_mem_closure {α ι : Type*} [BooleanAlgebra α] (a : ι → α)
    (P Q : Finset ι) :
    elemConj a P Q ∈ BooleanSubalgebra.closure (Set.range a) := by
  classical
  have hP : P.inf a ∈ BooleanSubalgebra.closure (Set.range a) := by
    induction P using Finset.induction_on with
    | empty =>
      simp
    | insert x s _ ih =>
      rw [Finset.inf_insert]
      exact (BooleanSubalgebra.closure (Set.range a)).inf_mem
        (BooleanSubalgebra.subset_closure ⟨x, rfl⟩) ih
  have hQ : (Q.inf fun g ↦ (a g)ᶜ) ∈ BooleanSubalgebra.closure (Set.range a) := by
    induction Q using Finset.induction_on with
    | empty =>
      simp
    | insert x s _ ih =>
      rw [Finset.inf_insert]
      exact (BooleanSubalgebra.closure (Set.range a)).inf_mem
        ((BooleanSubalgebra.closure (Set.range a)).compl_mem
          (BooleanSubalgebra.subset_closure ⟨x, rfl⟩)) ih
  exact (BooleanSubalgebra.closure (Set.range a)).inf_mem hP hQ

private lemma exists_elemConj_le_of_mem_closure {α ι : Type*} [BooleanAlgebra α] (a : ι → α)
    {b : α} (hb : b ∈ BooleanSubalgebra.closure (Set.range a)) (hne : b ≠ ⊥) :
    ∃ P Q : Finset ι, elemConj a P Q ≠ ⊥ ∧ elemConj a P Q ≤ b := by
  classical
  let D : Set α := { x : α | ∃ ℱ : Finset (Finset ι × Finset ι),
    x = ℱ.sup fun pq ↦ elemConj a pq.1 pq.2 }
  have hbot : (⊥ : α) ∈ D := ⟨∅, by simp⟩
  have htop : (⊤ : α) ∈ D := ⟨{(∅, ∅)}, by simp [elemConj]⟩
  have hsup : ∀ {x y : α}, x ∈ D → y ∈ D → x ⊔ y ∈ D := by
    rintro x y ⟨ℱ₁, rfl⟩ ⟨ℱ₂, rfl⟩
    exact ⟨ℱ₁ ∪ ℱ₂, by rw [Finset.sup_union]⟩
  have hinf_elem : ∀ (u : Finset ι × Finset ι) (ℱ₂ : Finset (Finset ι × Finset ι)),
      elemConj a u.1 u.2 ⊓ (ℱ₂.sup fun pq ↦ elemConj a pq.1 pq.2) ∈ D := by
    intro u ℱ₂
    induction ℱ₂ using Finset.induction_on with
    | empty =>
      simpa using hbot
    | insert v t _ ih =>
      rw [Finset.sup_insert, inf_sup_left]
      exact hsup ⟨{(u.1 ∪ v.1, u.2 ∪ v.2)}, by simpa using elemConj_inf a u.1 u.2 v.1 v.2⟩ ih
  have hinf : ∀ {x y : α}, x ∈ D → y ∈ D → x ⊓ y ∈ D := by
    rintro x y ⟨ℱ₁, rfl⟩ ⟨ℱ₂, rfl⟩
    induction ℱ₁ using Finset.induction_on with
    | empty =>
      simpa using hbot
    | insert u s _ ih =>
      rw [Finset.sup_insert, inf_sup_right]
      exact hsup (hinf_elem u ℱ₂) ih
  have hcompl_elem : ∀ P Q : Finset ι, (elemConj a P Q)ᶜ ∈ D := by
    intro P Q
    have hP : (P.inf a)ᶜ ∈ D := by
      induction P using Finset.induction_on with
      | empty => simpa using hbot
      | insert x s _ ih =>
        rw [Finset.inf_insert, compl_inf]
        exact hsup ⟨{(∅, {x})}, by simp [elemConj]⟩ ih
    have hQ : (Q.inf fun g ↦ (a g)ᶜ)ᶜ ∈ D := by
      induction Q using Finset.induction_on with
      | empty => simpa using hbot
      | insert x s _ ih =>
        rw [Finset.inf_insert, compl_inf, compl_compl]
        exact hsup ⟨{({x}, ∅)}, by simp [elemConj]⟩ ih
    rw [elemConj, compl_inf]
    exact hsup hP hQ
  have hcompl : ∀ {x : α}, x ∈ D → xᶜ ∈ D := by
    rintro x ⟨ℱ, rfl⟩
    induction ℱ using Finset.induction_on with
    | empty => simpa using htop
    | insert u s _ ih =>
      rw [Finset.sup_insert, compl_sup]
      exact hinf (hcompl_elem u.1 u.2) ih
  let S : BooleanSubalgebra α :=
    { carrier := D
      supClosed' := fun _ hx _ hy ↦ hsup hx hy
      infClosed' := fun _ hx _ hy ↦ hinf hx hy
      bot_mem' := hbot
      compl_mem' := hcompl }
  have hle : BooleanSubalgebra.closure (Set.range a) ≤ S := by
    rw [BooleanSubalgebra.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨{({i}, ∅)}, by simp [elemConj]⟩
  obtain ⟨ℱ, hℱ⟩ := hle hb
  by_contra hnone
  push Not at hnone
  apply hne
  rw [hℱ]
  refine le_bot_iff.mp (Finset.sup_le fun pq hpq ↦ ?_)
  have hle_b : elemConj a pq.1 pq.2 ≤ b := by
    rw [hℱ]
    exact Finset.le_sup (f := fun pq : Finset ι × Finset ι ↦ elemConj a pq.1 pq.2) hpq
  by_cases hzero : elemConj a pq.1 pq.2 = ⊥
  · exact hzero.le
  · exact absurd hle_b (hnone pq.1 pq.2 hzero)

private def bellElemSet (n : ℕ) (P Q : Finset (TreeBranch n)) : Set (BellBase n) :=
  (⋂ f ∈ P, bellGenSet n f) ∩ (⋂ g ∈ Q, (bellGenSet n g)ᶜ)

private lemma mkBooleanQuotient_bellElemSet (n : ℕ) (P Q : Finset (TreeBranch n)) :
    (finiteIdeal (BellBase n)).mkBooleanQuotient (bellElemSet n P Q) =
      elemConj (bellGen n) P Q := by
  classical
  let q := (finiteIdeal (BellBase n)).mkBooleanQuotient
  have hP : q (⋂ f ∈ P, bellGenSet n f) = P.inf (bellGen n) := by
    induction P using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, Finset.inf_empty]
      exact map_top q
    | insert f s _ ih =>
      rw [Finset.inf_insert, ← ih]
      have hset : (⋂ h ∈ insert f s, bellGenSet n h) =
          bellGenSet n f ∩ ⋂ h ∈ s, bellGenSet n h := by
        ext x
        simp
      rw [hset]
      exact map_inf q _ _
  have hQ : q (⋂ g ∈ Q, (bellGenSet n g)ᶜ) = Q.inf fun g ↦ (bellGen n g)ᶜ := by
    induction Q using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, Finset.inf_empty]
      exact map_top q
    | insert g s _ ih =>
      rw [Finset.inf_insert, ← ih]
      have hset : (⋂ h ∈ insert g s, (bellGenSet n h)ᶜ) =
          (bellGenSet n g)ᶜ ∩ ⋂ h ∈ s, (bellGenSet n h)ᶜ := by
        ext x
        simp
      rw [hset]
      have hcompl : q (bellGenSet n g)ᶜ = (bellGen n g)ᶜ :=
        map_compl' q (bellGenSet n g)
      rw [← hcompl]
      exact map_inf q _ _
  rw [bellElemSet, map_inf q, hP, hQ, elemConj]

private lemma exists_separating_level {n : ℕ} (R : Finset (TreeBranch n)) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → Set.InjOn (treeRestrict k) (R : Set (TreeBranch n)) := by
  classical
  let sep : TreeBranch n × TreeBranch n → ℕ := fun p ↦
    if h : p.1 ≠ p.2 then Classical.choose (Function.ne_iff.mp h) else 0
  refine ⟨(R ×ˢ R).sup sep + 1, fun k hk f hf g hg hfg ↦ ?_⟩
  by_contra hne
  have hmem : (f, g) ∈ R ×ˢ R := Finset.mem_product.mpr ⟨hf, hg⟩
  have hlt : sep (f, g) < k :=
    lt_of_le_of_lt (Finset.le_sup (f := sep) hmem) (Nat.lt_of_succ_le hk)
  have hsep : sep (f, g) = Classical.choose (Function.ne_iff.mp hne) := by
    simp [sep, hne]
  have hspec : f (sep (f, g)) ≠ g (sep (f, g)) := by
    rw [hsep]
    exact Classical.choose_spec (Function.ne_iff.mp hne)
  have heval := congrFun hfg ⟨sep (f, g), hlt⟩
  exact hspec heval

private lemma elemConj_bellGen_ne_bot_iff {n : ℕ} (P Q : Finset (TreeBranch n)) :
    elemConj (bellGen n) P Q ≠ ⊥ ↔ Disjoint P Q ∧ IsTreeAvoiding n P := by
  classical
  rw [← mkBooleanQuotient_bellElemSet, ne_eq, mkBooleanQuotient_eq_bot_iff, mem_finiteIdeal_iff]
  constructor
  · intro hinf
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro h hP hQ
      apply hinf
      have hempty : bellElemSet n P Q = ∅ := by
        ext x
        simp only [bellElemSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩
        exact h2 h hQ (h1 h hP)
      rw [hempty]
      exact Set.finite_empty
    · by_contra hnot
      simp only [IsTreeAvoiding, not_forall, not_exists, not_not] at hnot
      obtain ⟨m, s, hall⟩ := hnot
      have hsub : bellElemSet n P Q ⊆ ⋃ k ∈ Finset.range (m + 1),
          Set.range (fun S : BellLayer n k ↦ (⟨k, S⟩ : BellBase n)) := by
        rintro ⟨k, S⟩ hx
        have hkm : k ≤ m := by
          by_contra hlt
          have hmk : m < k := Nat.lt_of_not_le hlt
          obtain ⟨j, hj⟩ := S.2 m hmk s
          obtain ⟨f, hfP, hfrest, hfm⟩ := hall j
          have hfu : treeRestrict k f ∈ S.1 := (Set.mem_iInter₂.mp hx.1 f hfP)
          exact hj (treeRestrict k f) hfu hfrest hfm
        exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm)) ⟨S, rfl⟩
      have hfin : (⋃ k ∈ Finset.range (m + 1),
          Set.range (fun S : BellLayer n k ↦ (⟨k, S⟩ : BellBase n))).Finite :=
        (Finset.finite_toSet _).biUnion fun k _ ↦ Set.finite_range _
      exact hinf (hfin.subset hsub)
  · rintro ⟨hdisj, havoid⟩
    obtain ⟨k₀, hk₀⟩ := exists_separating_level (P ∪ Q)
    have hlayer : ∀ k : ℕ, ∃ S : BellLayer n k, S.1 = P.image (treeRestrict k) := by
      intro k
      refine ⟨⟨P.image (treeRestrict k), fun m hmk s ↦ ?_⟩, rfl⟩
      obtain ⟨j, hj⟩ := havoid m s
      refine ⟨j, fun u hu htrunc ↦ ?_⟩
      obtain ⟨f, hfP, rfl⟩ := Finset.mem_image.mp hu
      exact hj f hfP htrunc
    let witness : ℕ → BellBase n := fun t ↦ ⟨k₀ + t, Classical.choose (hlayer (k₀ + t))⟩
    have hinj : Function.Injective witness := fun t₁ t₂ h ↦ by
      have hf : k₀ + t₁ = k₀ + t₂ := congrArg Sigma.fst h
      omega
    have hsub : Set.range witness ⊆ bellElemSet n P Q := by
      rintro _ ⟨t, rfl⟩
      have hspec : (Classical.choose (hlayer (k₀ + t))).1 = P.image (treeRestrict (k₀ + t)) :=
        Classical.choose_spec (hlayer (k₀ + t))
      refine ⟨Set.mem_iInter₂.mpr fun f hfP ↦ ?_, Set.mem_iInter₂.mpr fun g hgQ ↦ ?_⟩
      · change treeRestrict (k₀ + t) f ∈ (Classical.choose (hlayer (k₀ + t))).1
        rw [hspec]
        exact Finset.mem_image_of_mem _ hfP
      · change treeRestrict (k₀ + t) g ∉ (Classical.choose (hlayer (k₀ + t))).1
        rw [hspec, Finset.mem_image]
        rintro ⟨f, hfP, heq⟩
        have hfg : f = g := hk₀ (k₀ + t) (Nat.le_add_right k₀ t)
          (Finset.mem_coe.mpr (Finset.mem_union_left Q hfP))
          (Finset.mem_coe.mpr (Finset.mem_union_right P hgQ)) heq
        exact Finset.disjoint_left.mp hdisj hfP (hfg ▸ hgQ)
    intro hfin
    exact Set.infinite_range_of_injective hinj (hfin.subset hsub)

private abbrev BellCode (n : ℕ) : Type :=
  Σ N : ℕ, Finset (Fin N → Fin (n + 1)) × Finset (Fin N → Fin (n + 1))

private instance instCountableBellCode (n : ℕ) : Countable (BellCode n) :=
  inferInstance

private instance instNonemptyBellCode (n : ℕ) : Nonempty (BellCode n) :=
  ⟨⟨0, (∅, ∅)⟩⟩

private lemma isSigmaLinked_bellSubalgebra (n : ℕ) :
    BooleanAlgebra.IsSigmaLinked n (bellSubalgebra n) := by
  classical
  obtain ⟨enum, henum⟩ := exists_surjective_nat (BellCode n)
  let Lcode : BellCode n → Set (bellSubalgebra n) := fun ⟨N, Tpos, Tneg⟩ ↦
    { b : bellSubalgebra n |
      ∃ P Q : Finset (TreeBranch n),
        elemConj (bellGen n) P Q ≤ b.1 ∧
        Set.InjOn (treeRestrict N) ((P ∪ Q : Finset (TreeBranch n)) : Set (TreeBranch n)) ∧
        P.image (treeRestrict N) = Tpos ∧
        Q.image (treeRestrict N) = Tneg ∧
        Disjoint Tpos Tneg ∧
        IsTreeAvoiding n P }
  refine ⟨fun k ↦ Lcode (enum k), ?_, fun k ↦ ?_⟩
  · intro b hb
    have hb_ne : b.1 ≠ ⊥ := fun h ↦ hb (Subtype.ext h)
    obtain ⟨P, Q, hne, hle⟩ := exists_elemConj_le_of_mem_closure (bellGen n) b.2 hb_ne
    obtain ⟨hdisjPQ, havoidP⟩ := (elemConj_bellGen_ne_bot_iff P Q).mp hne
    obtain ⟨N, hN⟩ := exists_separating_level (P ∪ Q)
    have hinjN : Set.InjOn (treeRestrict N)
        ((P ∪ Q : Finset (TreeBranch n)) : Set (TreeBranch n)) := hN N le_rfl
    let Tpos := P.image (treeRestrict N)
    let Tneg := Q.image (treeRestrict N)
    have hdisjT : Disjoint Tpos Tneg := by
      rw [Finset.disjoint_left]
      intro u huP huQ
      obtain ⟨f, hfP, rfl⟩ := Finset.mem_image.mp huP
      obtain ⟨g, hgQ, hfg⟩ := Finset.mem_image.mp huQ
      have heq : f = g := hinjN (Finset.mem_coe.mpr (Finset.mem_union_left Q hfP))
        (Finset.mem_coe.mpr (Finset.mem_union_right P hgQ)) hfg.symm
      exact Finset.disjoint_left.mp hdisjPQ hfP (heq ▸ hgQ)
    obtain ⟨k, hk⟩ := henum ⟨N, (Tpos, Tneg)⟩
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    rw [hk]
    exact ⟨P, Q, hle, hinjN, rfl, rfl, hdisjT, havoidP⟩
  · rcases hcode : enum k with ⟨N, Tpos, Tneg⟩
    intro ℱ hℱL hℱne hℱcard
    have hwit : ∀ b : bellSubalgebra n, b ∈ ℱ →
        ∃ P Q : Finset (TreeBranch n),
          elemConj (bellGen n) P Q ≤ b.1 ∧
          Set.InjOn (treeRestrict N) ((P ∪ Q : Finset (TreeBranch n)) : Set (TreeBranch n)) ∧
          P.image (treeRestrict N) = Tpos ∧
          Q.image (treeRestrict N) = Tneg ∧
          Disjoint Tpos Tneg ∧
          IsTreeAvoiding n P := fun b hb ↦ by
      have hmem := hℱL hb
      dsimp only at hmem
      rw [hcode] at hmem
      exact hmem
    let Pof : bellSubalgebra n → Finset (TreeBranch n) := fun b ↦
      if h : b ∈ ℱ then Classical.choose (hwit b h) else ∅
    let Qof : bellSubalgebra n → Finset (TreeBranch n) := fun b ↦
      if h : b ∈ ℱ then Classical.choose (Classical.choose_spec (hwit b h)) else ∅
    have hspec : ∀ b (hb : b ∈ ℱ),
        elemConj (bellGen n) (Pof b) (Qof b) ≤ b.1 ∧
        Set.InjOn (treeRestrict N) ((Pof b ∪ Qof b : Finset (TreeBranch n)) : Set (TreeBranch n)) ∧
        (Pof b).image (treeRestrict N) = Tpos ∧
        (Qof b).image (treeRestrict N) = Tneg ∧
        Disjoint Tpos Tneg ∧
        IsTreeAvoiding n (Pof b) := fun b hb ↦ by
      simp only [Pof, Qof, hb, ↓reduceDIte]
      exact Classical.choose_spec (Classical.choose_spec (hwit b hb))
    let Pstar : Finset (TreeBranch n) := ℱ.biUnion Pof
    let Qstar : Finset (TreeBranch n) := ℱ.biUnion Qof
    have hdisjStar : Disjoint Pstar Qstar := by
      rw [Finset.disjoint_left]
      intro f hfP hfQ
      obtain ⟨b₁, hb₁, hfP₁⟩ := Finset.mem_biUnion.mp hfP
      obtain ⟨b₂, hb₂, hfQ₂⟩ := Finset.mem_biUnion.mp hfQ
      have h1 := hspec b₁ hb₁
      have h2 := hspec b₂ hb₂
      have huP : treeRestrict N f ∈ Tpos := by
        rw [← h1.2.2.1]
        exact Finset.mem_image_of_mem _ hfP₁
      have huQ : treeRestrict N f ∈ Tneg := by
        rw [← h2.2.2.2.1]
        exact Finset.mem_image_of_mem _ hfQ₂
      exact Finset.disjoint_left.mp h1.2.2.2.2.1 huP huQ
    have havoidStar : IsTreeAvoiding n Pstar := by
      intro m s
      rcases lt_or_ge m N with hmN | hNm
      · obtain ⟨b₀, hb₀⟩ := hℱne
        have h0 := hspec b₀ hb₀
        obtain ⟨j, hj⟩ := h0.2.2.2.2.2 m s
        refine ⟨j, fun f hfP hfs ↦ ?_⟩
        obtain ⟨b, hb, hfPb⟩ := Finset.mem_biUnion.mp hfP
        have hfb := hspec b hb
        have hu : treeRestrict N f ∈ (Pof b₀).image (treeRestrict N) := by
          rw [h0.2.2.1, ← hfb.2.2.1]
          exact Finset.mem_image_of_mem _ hfPb
        obtain ⟨f₀, hf₀P, hf₀eq⟩ := Finset.mem_image.mp hu
        have hf₀rest : treeRestrict m f₀ = s := by
          rw [← hfs, ← treeTrunc_treeRestrict hmN.le f₀, ← treeTrunc_treeRestrict hmN.le f, hf₀eq]
        have hf₀m : f₀ m = f m := congrFun hf₀eq ⟨m, hmN⟩
        exact hf₀m ▸ hj f₀ hf₀P hf₀rest
      · let hit : Finset (TreeBranch n) := Pstar.filter fun f ↦ treeRestrict m f = s
        let vals : Finset (Fin (n + 1)) := hit.image fun f ↦ f m
        have hcard_each : ∀ b ∈ ℱ,
            ((Pof b).filter fun f ↦ treeRestrict m f = s).card ≤ 1 := by
          intro b hb
          refine Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ ↦ ?_
          rw [Finset.mem_filter] at hf₁ hf₂
          have hN12 : treeRestrict N f₁ = treeRestrict N f₂ := by
            rw [← treeTrunc_treeRestrict hNm f₁, ← treeTrunc_treeRestrict hNm f₂, hf₁.2, hf₂.2]
          exact (hspec b hb).2.1
            (Finset.mem_coe.mpr (Finset.mem_union_left _ hf₁.1))
            (Finset.mem_coe.mpr (Finset.mem_union_left _ hf₂.1)) hN12
        have hhit_sub : hit ⊆ ℱ.biUnion fun b ↦ (Pof b).filter fun f ↦ treeRestrict m f = s := by
          intro f hf
          rw [Finset.mem_filter] at hf
          obtain ⟨b, hb, hfb⟩ := Finset.mem_biUnion.mp hf.1
          exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr ⟨hfb, hf.2⟩⟩
        have hvals_lt : vals.card < Fintype.card (Fin (n + 1)) := by
          calc vals.card
            _ ≤ hit.card := Finset.card_image_le
            _ ≤ (ℱ.biUnion fun b ↦ (Pof b).filter fun f ↦ treeRestrict m f = s).card :=
                Finset.card_le_card hhit_sub
            _ ≤ ∑ b ∈ ℱ, ((Pof b).filter fun f ↦ treeRestrict m f = s).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _b ∈ ℱ, 1 := Finset.sum_le_sum hcard_each
            _ = ℱ.card := by simp
            _ ≤ n := hℱcard
            _ < n + 1 := Nat.lt_succ_self n
            _ = Fintype.card (Fin (n + 1)) := (Fintype.card_fin (n + 1)).symm
        have hne_univ : vals ≠ Finset.univ := fun h ↦ by
          rw [h, Finset.card_univ] at hvals_lt
          exact lt_irrefl _ hvals_lt
        have hssub : vals ⊂ Finset.univ :=
          ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne_univ⟩
        obtain ⟨j, _, hjnot⟩ := Finset.exists_of_ssubset hssub
        refine ⟨j, fun f hfP hfs hfm ↦ hjnot ?_⟩
        exact Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hfP, hfs⟩, hfm⟩
    have hstar_ne : elemConj (bellGen n) Pstar Qstar ≠ ⊥ :=
      (elemConj_bellGen_ne_bot_iff Pstar Qstar).mpr ⟨hdisjStar, havoidStar⟩
    let cstar : bellSubalgebra n :=
      ⟨elemConj (bellGen n) Pstar Qstar, elemConj_mem_closure (bellGen n) Pstar Qstar⟩
    have hcstar_le : cstar ≤ ℱ.inf id := by
      refine Finset.le_inf fun b hb ↦ ?_
      change elemConj (bellGen n) Pstar Qstar ≤ b.1
      exact (elemConj_anti (bellGen n)
        (Finset.subset_biUnion_of_mem Pof hb) (Finset.subset_biUnion_of_mem Qof hb)).trans
        (hspec b hb).1
    intro hbot
    rw [hbot] at hcstar_le
    exact hstar_ne (congrArg Subtype.val (le_bot_iff.mp hcstar_le))

private lemma exists_full_split_of_cover {n : ℕ} (C : ℕ → Set (TreeBranch n))
    (hcov : ∀ f : TreeBranch n, ∃ r : ℕ, f ∈ C r) :
    ∃ (r m : ℕ) (s : Fin m → Fin (n + 1)),
      ∀ j : Fin (n + 1), ∃ f ∈ C r, treeRestrict m f = s ∧ f m = j := by
  classical
  by_contra hnone
  push Not at hnone
  let avoid : ∀ (r m : ℕ), (Fin m → Fin (n + 1)) → Fin (n + 1) :=
    fun r m s ↦ Classical.choose (hnone r m s)
  have havoid_spec : ∀ (r m : ℕ) (s : Fin m → Fin (n + 1)) (f : TreeBranch n),
      f ∈ C r → treeRestrict m f = s → f m ≠ avoid r m s :=
    fun r m s ↦ Classical.choose_spec (hnone r m s)
  let pref : ∀ m : ℕ, Fin m → Fin (n + 1) :=
    Nat.rec Fin.elim0 fun m s i ↦
      if h : i.1 < m then s ⟨i.1, h⟩ else avoid m m s
  let f : TreeBranch n := fun m ↦ avoid m m (pref m)
  have hpref : ∀ m : ℕ, treeRestrict m f = pref m := by
    intro m
    induction m with
    | zero =>
      funext i
      exact Fin.elim0 i
    | succ m ih =>
      funext i
      change f i.1 = if h : i.1 < m then pref m ⟨i.1, h⟩ else avoid m m (pref m)
      split_ifs with h
      · exact congrFun ih ⟨i.1, h⟩
      · have heq : i.1 = m := by omega
        rw [heq]
  obtain ⟨r, hr⟩ := hcov f
  exact havoid_spec r r (pref r) f hr (hpref r) rfl

private lemma not_isSigmaLinked_succ_bellSubalgebra {n : ℕ} (hn : 1 ≤ n) :
    ¬ BooleanAlgebra.IsSigmaLinked (n + 1) (bellSubalgebra n) := by
  classical
  rintro ⟨M, hcov, hlinked⟩
  let genElem : TreeBranch n → bellSubalgebra n := fun f ↦
    ⟨bellGen n f, BooleanSubalgebra.subset_closure ⟨f, rfl⟩⟩
  let C : ℕ → Set (TreeBranch n) := fun r ↦ { f : TreeBranch n | genElem f ∈ M r }
  have hCcov : ∀ f : TreeBranch n, ∃ r : ℕ, f ∈ C r := by
    intro f
    have hne : bellGen n f ≠ ⊥ := by
      have hc := (elemConj_bellGen_ne_bot_iff {f} ∅).mpr
        ⟨Finset.disjoint_empty_right {f}, isTreeAvoiding_singleton hn f⟩
      simpa [elemConj] using hc
    have hgen_ne : genElem f ≠ ⊥ := fun h ↦ hne (congrArg Subtype.val h)
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hcov hgen_ne)
    exact ⟨r, hr⟩
  obtain ⟨r, m, s, hsplit⟩ := exists_full_split_of_cover C hCcov
  let branch : Fin (n + 1) → TreeBranch n := fun j ↦ Classical.choose (hsplit j)
  have hbranch : ∀ j : Fin (n + 1),
      branch j ∈ C r ∧ treeRestrict m (branch j) = s ∧ branch j m = j :=
    fun j ↦ Classical.choose_spec (hsplit j)
  let ℱ : Finset (bellSubalgebra n) := Finset.univ.image fun j : Fin (n + 1) ↦ genElem (branch j)
  have hℱsub : (ℱ : Set (bellSubalgebra n)) ⊆ M r := by
    intro b hb
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    exact (hbranch j).1
  have hℱne : ℱ.Nonempty := ⟨genElem (branch ⟨0, Nat.succ_pos n⟩),
    Finset.mem_image.mpr ⟨⟨0, Nat.succ_pos n⟩, Finset.mem_univ _, rfl⟩⟩
  have hℱcard : ℱ.card ≤ n + 1 :=
    Finset.card_image_le.trans (by simp)
  have hinf_ne : ℱ.inf id ≠ ⊥ := hlinked r ℱ hℱsub hℱne hℱcard
  let P : Finset (TreeBranch n) := Finset.univ.image branch
  have hnot_avoid : ¬ IsTreeAvoiding n P := by
    intro hav
    obtain ⟨j, hj⟩ := hav m s
    exact hj (branch j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      (hbranch j).2.1 (hbranch j).2.2
  have hconj_bot : elemConj (bellGen n) P ∅ = ⊥ := by
    by_contra hne
    exact hnot_avoid ((elemConj_bellGen_ne_bot_iff P ∅).mp hne).2
  have hval_le : (ℱ.inf id).1 ≤ elemConj (bellGen n) P ∅ := by
    simp only [elemConj, Finset.inf_empty, inf_top_eq]
    refine Finset.le_inf fun f hfP ↦ ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hfP
    have hmem : genElem (branch j) ∈ ℱ :=
      Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    exact Finset.inf_le (f := id) hmem
  rw [hconj_bot] at hval_le
  exact hinf_ne (Subtype.ext (le_bot_iff.mp hval_le))

private noncomputable def finiteIdealBooleanQuotientOrderIso {α β : Type*} (e : α ≃ β) :
    (finiteIdeal α).BooleanQuotient ≃o (finiteIdeal β).BooleanQuotient := by
  let fwdSet : BoundedLatticeHom (Set α) (Set β) :=
    { toFun := fun s ↦ e '' s
      map_sup' := fun s t ↦ Set.image_union e s t
      map_inf' := fun s t ↦ Set.image_inter e.injective
      map_top' := by simp [Set.top_eq_univ]
      map_bot' := Set.image_empty e }
  let bwdSet : BoundedLatticeHom (Set β) (Set α) :=
    { toFun := fun t ↦ e.symm '' t
      map_sup' := fun s t ↦ Set.image_union e.symm s t
      map_inf' := fun s t ↦ Set.image_inter e.symm.injective
      map_top' := by simp [Set.top_eq_univ]
      map_bot' := Set.image_empty e.symm }
  let fwd : BoundedLatticeHom (finiteIdeal α).BooleanQuotient (finiteIdeal β).BooleanQuotient :=
    (finiteIdeal α).liftBooleanQuotient ((finiteIdeal β).mkBooleanQuotient.comp fwdSet)
      fun s hs ↦ by
        rw [BoundedLatticeHom.comp_apply, mkBooleanQuotient_eq_bot_iff, mem_finiteIdeal_iff]
        exact ((mem_finiteIdeal_iff s).mp hs).image e
  let bwd : BoundedLatticeHom (finiteIdeal β).BooleanQuotient (finiteIdeal α).BooleanQuotient :=
    (finiteIdeal β).liftBooleanQuotient ((finiteIdeal α).mkBooleanQuotient.comp bwdSet)
      fun t ht ↦ by
        rw [BoundedLatticeHom.comp_apply, mkBooleanQuotient_eq_bot_iff, mem_finiteIdeal_iff]
        exact ((mem_finiteIdeal_iff t).mp ht).image e.symm
  have hleft : ∀ q, bwd (fwd q) = q := fun q ↦ by
    induction q using BooleanQuotient.ind with | _ s =>
    simp only [fwd, bwd, liftBooleanQuotient_mk, BoundedLatticeHom.comp_apply, fwdSet, bwdSet,
      BoundedLatticeHom.coe_mk, LatticeHom.coe_mk, SupHom.coe_mk]
    have hss : e.symm '' (e '' s) = s := by
      ext x
      simp
    rw [hss]
  have hright : ∀ q, fwd (bwd q) = q := fun q ↦ by
    induction q using BooleanQuotient.ind with | _ t =>
    simp only [fwd, bwd, liftBooleanQuotient_mk, BoundedLatticeHom.comp_apply, fwdSet, bwdSet,
      BoundedLatticeHom.coe_mk, LatticeHom.coe_mk, SupHom.coe_mk]
    have htt : e '' (e.symm '' t) = t := by
      ext y
      simp
    rw [htt]
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := fun {q₁ q₂} ↦
        ⟨fun h ↦ by simpa [hleft] using OrderHomClass.mono bwd h,
          fun h ↦ OrderHomClass.mono fwd h⟩ }

/-- **Bell's (1983) $\sigma$-$n$-Linked Hierarchy Theorem**: for every `n ≥ 2`, there exists a
Boolean subalgebra `B` of `(finiteIdeal ℕ).BooleanQuotient` that is $\sigma$-$n$-linked
(`BooleanAlgebra.IsSigmaLinked n B`) yet fails to be $\sigma$-$(n + 1)$-linked
(`¬ BooleanAlgebra.IsSigmaLinked (n + 1) B`).

Proved unconditionally under standard Lean axioms via an explicit finite-layer tree-avoidance
construction on `ℕ → Fin (n + 1)` and direct prefix diagonalization.

Citation: Murray Bell (1983), *Two Boolean algebras with extreme cellular and compactness
properties*, Canad. J. Math. 35 (1983), no. 5, 824–838 (`MR0735899`,
`doi:10.4153/CJM-1983-047-7`). -/
theorem bell_1983_exists_isSigmaLinked_not_succ :
    ∀ n : ℕ, 2 ≤ n →
      ∃ B : BooleanSubalgebra (finiteIdeal ℕ).BooleanQuotient,
        BooleanAlgebra.IsSigmaLinked n B ∧ ¬ BooleanAlgebra.IsSigmaLinked (n + 1) B := by
  intro n hn
  have hcard : Cardinal.mk (BellBase n) = Cardinal.mk ℕ := by
    rw [Cardinal.mk_eq_aleph0, Cardinal.mk_nat]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let Φ := finiteIdealBooleanQuotientOrderIso e
  let f : BoundedLatticeHom (bellSubalgebra n) (finiteIdeal ℕ).BooleanQuotient :=
    { toFun := fun b ↦ Φ b.1
      map_sup' := fun a b ↦ map_sup Φ a.1 b.1
      map_inf' := fun a b ↦ map_inf Φ a.1 b.1
      map_top' := map_top Φ
      map_bot' := map_bot Φ }
  let S : BooleanSubalgebra (finiteIdeal ℕ).BooleanQuotient := f.rangeSubalgebra
  have hbij : Function.Bijective f.rangeRestrict := by
    refine ⟨fun a b h ↦ Subtype.ext (Φ.injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := BoundedLatticeHom.mem_rangeSubalgebra.mp hy
    exact ⟨a, rfl⟩
  let iso : bellSubalgebra n ≃o S :=
    { toEquiv := Equiv.ofBijective f.rangeRestrict hbij
      map_rel_iff' := fun {a b} ↦ Φ.map_rel_iff }
  refine ⟨S, (OrderIso.isSigmaLinked_iff iso).mp (isSigmaLinked_bellSubalgebra n), ?_⟩
  intro hsucc
  exact not_isSigmaLinked_succ_bellSubalgebra (by omega)
    ((OrderIso.isSigmaLinked_iff iso).mpr hsucc)

/-! ### 3. Derived Sequence and Hierarchy Corollaries -/

/-- Combined Bell (1983) sequence of Boolean subalgebras of `(finiteIdeal ℕ).BooleanQuotient`:
`B 1` satisfies `IsBooleanCCC` while failing `IsSigmaLinked 2`, and for every `n ≥ 2`, `B n`
satisfies `IsSigmaLinked n` while failing `IsSigmaLinked (n + 1)`. -/
@[megatheorem_corollary]
theorem bell_1983_subalgebra_sequence :
    ∃ B : ℕ → BooleanSubalgebra (finiteIdeal ℕ).BooleanQuotient,
      Order.PataraiaAntimatroidSikorski.IsBooleanCCC (B 1) ∧
        ¬ BooleanAlgebra.IsSigmaLinked 2 (B 1) ∧
        ∀ n : ℕ, 2 ≤ n →
          BooleanAlgebra.IsSigmaLinked n (B n) ∧ ¬ BooleanAlgebra.IsSigmaLinked (n + 1) (B n) := by
  classical
  obtain ⟨B₁, hB₁_ccc, hB₁_not⟩ := bell_1983_exists_ccc_not_isSigmaLinked_two
  let B : ℕ → BooleanSubalgebra (finiteIdeal ℕ).BooleanQuotient
    | 0 => B₁
    | 1 => B₁
    | n + 2 => Classical.choose (bell_1983_exists_isSigmaLinked_not_succ (n + 2) (by omega))
  refine ⟨B, hB₁_ccc, hB₁_not, fun n hn ↦ ?_⟩
  rcases n with _ | _ | k
  · omega
  · omega
  · exact Classical.choose_spec (bell_1983_exists_isSigmaLinked_not_succ (k + 2) (by omega))

/-- For every `n ≥ 2`, the witnessing Boolean subalgebra of `(finiteIdeal ℕ).BooleanQuotient` from
`bell_1983_exists_isSigmaLinked_not_succ` is nontrivial, infinite, and satisfies `IsBooleanCCC`. -/
theorem bell_1983_exists_ccc_and_isSigmaLinked_not_succ {n : ℕ} (hn : 2 ≤ n) :
    ∃ B : BooleanSubalgebra (finiteIdeal ℕ).BooleanQuotient,
      Nontrivial B ∧ Infinite B ∧
        Order.PataraiaAntimatroidSikorski.IsBooleanCCC B ∧
        BooleanAlgebra.IsSigmaLinked n B ∧ ¬ BooleanAlgebra.IsSigmaLinked (n + 1) B := by
  obtain ⟨B, hlinked, hnot⟩ := bell_1983_exists_isSigmaLinked_not_succ n hn
  have hinf : Infinite B := BooleanAlgebra.infinite_of_not_isSigmaLinked hnot
  exact ⟨B, inferInstance, hinf, hlinked.to_isBooleanCCC hn, hlinked, hnot⟩

/-! ### 4. Standard Lean Axioms Witnesses and Sharpness Results -/

private def projPairFirstHom : BoundedLatticeHom (Set ℕ) (Set ℕ) where
  toFun A := (fun k ↦ (Nat.unpair k).1) ⁻¹' A
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

private def embedPowersetFiniteQuotient :
    BoundedLatticeHom (Set ℕ) (finiteIdeal ℕ).BooleanQuotient :=
  (finiteIdeal ℕ).mkBooleanQuotient.comp projPairFirstHom

private lemma embedPowersetFiniteQuotient_le_iff (A B : Set ℕ) :
    embedPowersetFiniteQuotient A ≤ embedPowersetFiniteQuotient B ↔ A ≤ B := by
  refine ⟨fun hle ↦ ?_, fun hle ↦ OrderHomClass.mono embedPowersetFiniteQuotient hle⟩
  by_contra hnot
  obtain ⟨n, hnA, hnB⟩ := Set.not_subset.mp hnot
  have hfin : (((fun k ↦ (Nat.unpair k).1) ⁻¹' A) \
      ((fun k ↦ (Nat.unpair k).1) ⁻¹' B)).Finite :=
    (mem_finiteIdeal_iff _).mp ((mkBooleanQuotient_le_iff).mp hle)
  have hsub : Set.range (fun m : ℕ ↦ Nat.pair n m) ⊆
      ((fun k ↦ (Nat.unpair k).1) ⁻¹' A) \ ((fun k ↦ (Nat.unpair k).1) ⁻¹' B) := by
    rintro _ ⟨m, rfl⟩
    have hunp : (Nat.unpair (Nat.pair n m)).1 = n := by simp [Nat.unpair_pair]
    exact ⟨by simpa [hunp] using hnA, by simpa [hunp] using hnB⟩
  have hinj : Function.Injective (fun m : ℕ ↦ Nat.pair n m) := fun m₁ m₂ h ↦
    (Nat.pair_eq_pair.mp h).2
  exact (Set.infinite_range_of_injective hinj) (hfin.subset hsub)

private lemma embedPowersetFiniteQuotient_injective :
    Function.Injective embedPowersetFiniteQuotient := fun A B h ↦
  le_antisymm ((embedPowersetFiniteQuotient_le_iff A B).mp h.le)
    ((embedPowersetFiniteQuotient_le_iff B A).mp h.ge)

/-- Positive standard Lean axioms witness: `(finiteIdeal ℕ).BooleanQuotient` contains a nontrivial
Boolean subalgebra (order-isomorphic to `Set ℕ`) that is $\sigma$-$n$-linked for every `n : ℕ`. -/
theorem exists_nontrivial_isSigmaLinked_booleanSubalgebra_finiteIdeal_nat :
    ∃ B : BooleanSubalgebra (finiteIdeal ℕ).BooleanQuotient,
      Nontrivial B ∧ ∀ n : ℕ, BooleanAlgebra.IsSigmaLinked n B := by
  let S := embedPowersetFiniteQuotient.rangeSubalgebra
  have hbij : Function.Bijective embedPowersetFiniteQuotient.rangeRestrict := by
    refine ⟨fun A B h ↦ embedPowersetFiniteQuotient_injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨A, rfl⟩ := BoundedLatticeHom.mem_rangeSubalgebra.mp hy
    exact ⟨A, rfl⟩
  let e : Set ℕ ≃o S :=
    { toEquiv := Equiv.ofBijective embedPowersetFiniteQuotient.rangeRestrict hbij
      map_rel_iff' := fun {A B} ↦ embedPowersetFiniteQuotient_le_iff A B }
  refine ⟨S, e.injective.nontrivial, fun n ↦ ?_⟩
  exact (OrderIso.isSigmaLinked_iff e).mp (BooleanAlgebra.isSigmaLinked_set_nat n)

private def binaryBranchCode (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * binaryBranchCode f k + if f k then 1 else 0

private lemma binaryBranchCode_ne_of_gt {f g : ℕ → Bool} {m : ℕ} (hfg : f m ≠ g m) :
    ∀ k : ℕ, m < k → binaryBranchCode f k ≠ binaryBranchCode g k
  | 0, hk => absurd hk (Nat.not_lt_zero m)
  | k + 1, hk => by
    intro heq
    simp only [binaryBranchCode] at heq
    have hf1 : (if f k then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have hg1 : (if g k then 1 else 0) ≤ 1 := by split_ifs <;> omega
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
    · exact binaryBranchCode_ne_of_gt hfg k hlt (by omega)
    · have hbit : (if f m then 1 else 0) = (if g m then 1 else 0) := by omega
      cases hf : f m <;> cases hg : g m <;> simp_all

private def binaryBranchSet (f : ℕ → Bool) : Set ℕ :=
  Set.range fun k : ℕ ↦ Nat.pair k (binaryBranchCode f k)

private lemma binaryBranchSet_infinite (f : ℕ → Bool) : (binaryBranchSet f).Infinite :=
  Set.infinite_range_of_injective fun _ _ h ↦ (Nat.pair_eq_pair.mp h).1

private lemma binaryBranchSet_inter_finite {f g : ℕ → Bool} (hfg : f ≠ g) :
    (binaryBranchSet f ∩ binaryBranchSet g).Finite := by
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hfg
  have hsub : binaryBranchSet f ∩ binaryBranchSet g ⊆
      (fun k : ℕ ↦ Nat.pair k (binaryBranchCode f k)) '' Set.Iic m := by
    rintro x ⟨⟨k₁, rfl⟩, ⟨k₂, hk₂⟩⟩
    obtain ⟨hk, hcode⟩ := Nat.pair_eq_pair.mp hk₂.symm
    subst hk
    have hle : k₁ ≤ m := by
      by_contra hlt
      exact binaryBranchCode_ne_of_gt hm k₁ (Nat.lt_of_not_le hlt) hcode
    exact ⟨k₁, hle, rfl⟩
  exact ((Set.finite_le_nat m).image _).subset hsub

/-- Negative standard Lean axioms witness: the ambient quotient `(finiteIdeal ℕ).BooleanQuotient`
fails the countable chain condition, witnessed by an uncountable almost-disjoint family of
branches indexed by `ℕ → Bool`. -/
theorem not_isBooleanCCC_finiteIdeal_booleanQuotient_nat :
    ¬ Order.PataraiaAntimatroidSikorski.IsBooleanCCC (finiteIdeal ℕ).BooleanQuotient := by
  intro hccc
  let elem : (ℕ → Bool) → (finiteIdeal ℕ).BooleanQuotient := fun f ↦
    (finiteIdeal ℕ).mkBooleanQuotient (binaryBranchSet f)
  have hne : ∀ f : ℕ → Bool, elem f ≠ ⊥ := fun f hbot ↦
    binaryBranchSet_infinite f ((mem_finiteIdeal_iff _).mp (mkBooleanQuotient_eq_bot_iff.mp hbot))
  have hdisj : Pairwise (Function.onFun Disjoint elem) := fun f g hfg ↦ by
    rw [Function.onFun, disjoint_iff]
    change (finiteIdeal ℕ).mkBooleanQuotient (binaryBranchSet f) ⊓
        (finiteIdeal ℕ).mkBooleanQuotient (binaryBranchSet g) = ⊥
    rw [← map_inf (finiteIdeal ℕ).mkBooleanQuotient, mkBooleanQuotient_eq_bot_iff,
      mem_finiteIdeal_iff]
    exact binaryBranchSet_inter_finite hfg
  have hcount : Countable (ℕ → Bool) := hccc.countable_index elem hne hdisj
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨k, hk⟩ := he fun n ↦ !(e n n)
  have hkk := congrFun hk k
  cases h : e k k <;> simp_all

/-- Negative standard Lean axioms witness: `(finiteIdeal ℕ).BooleanQuotient` is not
$\sigma$-$2$-linked. -/
theorem not_isSigmaLinked_two_finiteIdeal_booleanQuotient_nat :
    ¬ BooleanAlgebra.IsSigmaLinked 2 (finiteIdeal ℕ).BooleanQuotient := fun h ↦
  not_isBooleanCCC_finiteIdeal_booleanQuotient_nat (h.to_isBooleanCCC le_rfl)

/-- Boundary sharpness standard Lean axioms witness for `n = 1`:
`(finiteIdeal ℕ).BooleanQuotient` is $\sigma$-$1$-linked even though it fails `IsBooleanCCC`. -/
theorem isSigmaLinked_one_finiteIdeal_booleanQuotient_nat :
    BooleanAlgebra.IsSigmaLinked 1 (finiteIdeal ℕ).BooleanQuotient :=
  ⟨fun _ ↦ {b | b ≠ ⊥}, fun _ hb ↦ Set.mem_iUnion.mpr ⟨0, hb⟩,
    fun _ ↦ (BooleanAlgebra.isNLinked_one_iff _).mpr fun h ↦ h rfl⟩

/-- Hypothesis-sharpness standard Lean axioms witness: replacing `ℕ` by `Fin 2` collapses
`(finiteIdeal (Fin 2)).BooleanQuotient` to a subsingleton, which is $\sigma$-$n$-linked for
every `n : ℕ`. -/
theorem isSigmaLinked_finiteIdeal_booleanQuotient_fin_two (n : ℕ) :
    BooleanAlgebra.IsSigmaLinked n (finiteIdeal (Fin 2)).BooleanQuotient := by
  have : Subsingleton (finiteIdeal (Fin 2)).BooleanQuotient := by
    refine ⟨fun q₁ q₂ ↦ ?_⟩
    induction q₁ using BooleanQuotient.ind with | _ s₁ =>
    induction q₂ using BooleanQuotient.ind with | _ s₂ =>
    have hs₁ : (finiteIdeal (Fin 2)).mkBooleanQuotient s₁ = ⊥ :=
      mkBooleanQuotient_eq_bot_iff.mpr ((mem_finiteIdeal_iff s₁).mpr (Set.toFinite s₁))
    have hs₂ : (finiteIdeal (Fin 2)).mkBooleanQuotient s₂ = ⊥ :=
      mkBooleanQuotient_eq_bot_iff.mpr ((mem_finiteIdeal_iff s₂).mpr (Set.toFinite s₂))
    exact hs₁.trans hs₂.symm
  exact BooleanAlgebra.isSigmaLinked_of_countable

end Order.Ideal
