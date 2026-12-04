/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import PaperLib.SetTheory.Descriptive.Defs

import Mathlib.Topology.Baire.CompleteMetrizable
import PaperLib.SetTheory.Descriptive.PrunedTree
import PaperLib.SetTheory.Descriptive.SuslinBaire
import TauCeti.Topology.Baire.Mycielski

/-!
# Rosendal's Meager $E_0$-Reducibility Theorem and Comeager Cantor Block Partitions

This module develops Rosendal's meager $E_0$-reducibility theorem (`TauCeti.eZero`), Mycielski's
meager Cantor-antichain theorem, and comeager Cantor block partitions for Ferenczi–Rosendal's
Square Theorem, working directly on `Setoid (ℕ → Bool)` and `TauCeti.eZero`:

1. **Cantor coding and $\mathbf{E}_0'$**: `Descriptive.cantorOfSet`, `Descriptive.cantorSetEquiv`,
   and `Descriptive.cardEventualEqSetoid : Setoid (ℕ → Bool)` ($\boldsymbol{\Sigma}^0_2$, countable
   Borel, meager, and `≤ TauCeti.eZero`).
2. **Rosendal's meager $E_0$-reducibility and Mycielski's antichain**: continuous reduction of
   `TauCeti.eZero` to any meager relation above `cardEventualEqSetoid`
   (`Setoid.exists_continuous_borelReduction_eZero_of_isMeagre`,
   `Setoid.borelReducible_eZero_of_isMeagre`) and Mycielski's Cantor-antichain theorem
   (`Setoid.borelReducible_bot_of_isMeagre`).
3. **Comeager Cantor block partitions and analytic dichotomy**: nested finite-difference pairs
   (`BaireMeasurableSet.exists_subset_finite_ncard_sdiff_of_not_isMeagre`), alternating tail block
   partitions (`Descriptive.CantorTailPartition`,
   `BaireMeasurableSet.nonempty_cantorTailPartition_of_not_isMeagre`), and the analytic dichotomy
   (`Setoid.exists_equivClass_partition_of_analyticSet_not_borelReducible_eZero`), with witnesses.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Descriptive.cantorOfSet`, `Descriptive.cantorSetEquiv`: characteristic-sequence coding and
  canonical equivalence `(ℕ → Bool) ≃ Set ℕ`.
- `Descriptive.CardEventualEqRel`, `Descriptive.cardEventualEqSetoid`: Rosendal's cardinality
  eventual-equality equivalence relation $\mathbf{E}_0'$ on Cantor space `ℕ → Bool`.
- `Descriptive.CantorTailPartition`, `Descriptive.CantorTailPartition.mono`,
  `Descriptive.clopenZeroTailPartition`: alternating even/odd tail block partitions on `ℕ → Bool`
  along with monotonicity pushforward and clopen witness.

## Main results

- `Descriptive.cardEventualEqSetoid_le_eZero`,
  `Descriptive.isBoldfaceSigma0_two_cardEventualEqSetoid`,
  `Descriptive.isBorel_cardEventualEqSetoid`, `Descriptive.isCountableBorel_cardEventualEqSetoid`,
  `Descriptive.isMeagre_cardEventualEqSetoid`: structural complexity and witnesses for
  $\mathbf{E}_0'$.
- `Descriptive.exists_continuous_borelReduction_eZero_of_isMeagre_rel`,
  `Setoid.exists_continuous_borelReduction_eZero_of_isMeagre`,
  `Setoid.borelReducible_eZero_of_isMeagre`: Rosendal's meager $E_0$-reducibility theorem.
- `Setoid.borelReducible_bot_of_isMeagre`: equality on `ℕ → Bool` Borel-reduces to every meager
  equivalence relation on a nonempty perfect completely metrizable Borel space (Mycielski).
- `Descriptive.borelReducible_eZero_cardEventualEqSetoid`,
  `Descriptive.not_isSmooth_cardEventualEqSetoid`,
  `Descriptive.exists_nontrivial_meager_eZero_bireducible`: $E_0$ Borel-reduces to $\mathbf{E}_0'$,
  which is strictly finer than $E_0$ yet Borel-bireducible with $E_0$.
- `BaireMeasurableSet.exists_subset_finite_ncard_sdiff_of_not_isMeagre`,
  `BaireMeasurableSet.nonempty_cantorTailPartition_of_not_isMeagre`: nested finite-difference
  pairs and alternating tail block partitions for Baire-measurable non-meager sets.
- `Descriptive.exists_equivClass_partition_of_analyticSet_not_borelReducible`,
  `Setoid.exists_equivClass_partition_of_analyticSet_not_borelReducible_eZero`,
  `Descriptive.exists_nontrivial_analytic_not_borelReducible_eZero`: Rosendal's analytic
  non-$E_0$-reducibility partition dichotomy.

## References

- C. Rosendal, *Cofinal families of Borel equivalence relations and quasiorders*,
  J. Symb. Log. **70** (2005), no. 4, 1325–1340, doi:10.2178/jsl/1129642127.
- V. Ferenczi and C. Rosendal, *Ergodic Banach spaces*, Adv. Math. **195** (2005), no. 1,
  259–282, doi:10.1016/j.aim.2004.08.008.
- J. Mycielski, *Independent sets in topological algebras*, Fund. Math. **55** (1964), 139–147,
  doi:10.4064/fm-55-2-139-147.
- S. Gao, *Invariant Descriptive Set Theory*, Chapman & Hall/CRC, Boca Raton, FL, 2009,
  ISBN 978-1-58488-793-5, doi:10.1201/9781584887942.

## Tags

descriptive set theory, Borel equivalence relation, meager relation, E₀, Rosendal, Mycielski,
Cantor space
-/

public section

open Filter Function MeasureTheory PiNat Set TopologicalSpace

namespace Descriptive

open PaperLib.Descriptive

/-! ### Cantor Coding and Rosendal's Subrelation $\mathbf{E}_0'$ -/

/-- Characteristic-sequence coding `Descriptive.cantorOfSet A : ℕ → Bool` sending `A : Set ℕ` to
`fun n ↦ decide (n ∈ A)`. -/
@[expose] noncomputable def cantorOfSet (A : Set ℕ) (n : ℕ) : Bool :=
  @decide (n ∈ A) (Classical.propDecidable (n ∈ A))

/-- Definitional unfolding of `Descriptive.cantorOfSet`. -/
lemma cantorOfSet_def (A : Set ℕ) (n : ℕ) :
    cantorOfSet A n = @decide (n ∈ A) (Classical.propDecidable (n ∈ A)) := rfl

/-- Coordinate membership characterization: `Descriptive.cantorOfSet A n = true ↔ n ∈ A`. -/
@[simp, grind =]
lemma cantorOfSet_eq_true_iff (A : Set ℕ) (n : ℕ) : cantorOfSet A n = true ↔ n ∈ A := by
  classical simp [cantorOfSet]

/-- Coordinate non-membership characterization: `Descriptive.cantorOfSet A n = false ↔ n ∉ A`. -/
@[simp, grind =]
lemma cantorOfSet_eq_false_iff (A : Set ℕ) (n : ℕ) : cantorOfSet A n = false ↔ n ∉ A := by
  classical simp [cantorOfSet]

/-- Recovering `A : Set ℕ` as the `true`-support of `Descriptive.cantorOfSet A`. -/
lemma setOf_cantorOfSet_eq_true (A : Set ℕ) : {n : ℕ | cantorOfSet A n = true} = A := by
  ext n; simp

/-- Coding the `true`-support of `x : ℕ → Bool` recovers `x`. -/
@[simp]
lemma cantorOfSet_setOf_eq_true (x : ℕ → Bool) : cantorOfSet {n : ℕ | x n = true} = x := by
  ext n; cases h : x n <;> simp [h]

/-- Canonical equivalence between Cantor space `ℕ → Bool` and `Set ℕ`. -/
@[expose] noncomputable def cantorSetEquiv : (ℕ → Bool) ≃ Set ℕ where
  toFun x := {n : ℕ | x n = true}
  invFun := cantorOfSet
  left_inv := cantorOfSet_setOf_eq_true
  right_inv := setOf_cantorOfSet_eq_true

/-- Definitional unfolding of `Descriptive.cantorSetEquiv`. -/
lemma cantorSetEquiv_def : (cantorSetEquiv : (ℕ → Bool) → Set ℕ) = fun x ↦ {n : ℕ | x n = true} :=
  rfl

/-- Evaluation formula for `Descriptive.cantorSetEquiv`. -/
@[simp, grind =]
lemma cantorSetEquiv_apply (x : ℕ → Bool) : cantorSetEquiv x = {n : ℕ | x n = true} := rfl

/-- Evaluation formula for `Descriptive.cantorSetEquiv.symm`. -/
@[simp, grind =]
lemma cantorSetEquiv_symm_apply (A : Set ℕ) : cantorSetEquiv.symm A = cantorOfSet A := rfl

/-- Rosendal's cardinality eventual-equality relation $\mathbf{E}_0'$
(`Descriptive.CardEventualEqRel`) on `ℕ → Bool`. -/
@[expose] def CardEventualEqRel (x y : ℕ → Bool) : Prop :=
  ∃ n : ℕ, ((Finset.Iic n).filter fun i ↦ x i = true).card =
    ((Finset.Iic n).filter fun i ↦ y i = true).card ∧ ∀ i > n, x i = y i

/-- Definitional unfolding of `Descriptive.CardEventualEqRel`. -/
lemma cardEventualEqRel_def (x y : ℕ → Bool) :
    CardEventualEqRel x y = ∃ n : ℕ, ((Finset.Iic n).filter fun i ↦ x i = true).card =
      ((Finset.Iic n).filter fun i ↦ y i = true).card ∧ ∀ i > n, x i = y i := rfl

/-- Relational characterization of `Descriptive.CardEventualEqRel`. -/
@[simp, grind =]
lemma cardEventualEqRel_iff {x y : ℕ → Bool} :
    CardEventualEqRel x y ↔ ∃ n : ℕ, ((Finset.Iic n).filter fun i ↦ x i = true).card =
      ((Finset.Iic n).filter fun i ↦ y i = true).card ∧ ∀ i > n, x i = y i := Iff.rfl

private lemma card_filter_Iic_eq_of_le {x y : ℕ → Bool} {n m : ℕ} (hnm : n ≤ m)
    (hcard : ((Finset.Iic n).filter fun i ↦ x i = true).card =
      ((Finset.Iic n).filter fun i ↦ y i = true).card) (htail : ∀ i > n, x i = y i) :
    ((Finset.Iic m).filter fun i ↦ x i = true).card =
      ((Finset.Iic m).filter fun i ↦ y i = true).card := by
  have hpart (z : ℕ → Bool) : (Finset.Iic m).filter (fun i ↦ z i = true) =
      ((Finset.Iic n).filter fun i ↦ z i = true) ∪
        ((Finset.Ioc n m).filter fun i ↦ z i = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_union, Finset.mem_Ioc]
    exact ⟨fun ⟨him, hzi⟩ ↦ (le_or_gt i n).imp (fun hin ↦ ⟨hin, hzi⟩) (fun hni ↦ ⟨⟨hni, him⟩, hzi⟩),
      fun h ↦ h.elim (fun ⟨hin, hzi⟩ ↦ ⟨hin.trans hnm, hzi⟩) (fun ⟨⟨_, him⟩, hzi⟩ ↦ ⟨him, hzi⟩)⟩
  have hdisj (z : ℕ → Bool) : Disjoint ((Finset.Iic n).filter fun i ↦ z i = true)
      ((Finset.Ioc n m).filter fun i ↦ z i = true) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ioc] at hi1 hi2
    omega
  have hIoc_eq : ((Finset.Ioc n m).filter fun i ↦ x i = true) =
      ((Finset.Ioc n m).filter fun i ↦ y i = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact and_congr_right fun hi ↦ by rw [htail i hi.1]
  rw [hpart x, hpart y, Finset.card_union_of_disjoint (hdisj x),
    Finset.card_union_of_disjoint (hdisj y), hcard, hIoc_eq]

/-- Reflexivity of `Descriptive.CardEventualEqRel`. -/
@[refl]
lemma cardEventualEqRel_refl (x : ℕ → Bool) : CardEventualEqRel x x := ⟨0, rfl, fun _ _ ↦ rfl⟩

/-- Symmetry of `Descriptive.CardEventualEqRel`. -/
@[symm]
lemma cardEventualEqRel_symm {x y : ℕ → Bool} (h : CardEventualEqRel x y) : CardEventualEqRel y x :=
  let ⟨n, hcard, htail⟩ := h
  ⟨n, hcard.symm, fun i hi ↦ (htail i hi).symm⟩

/-- Transitivity of `Descriptive.CardEventualEqRel`. -/
@[trans]
lemma cardEventualEqRel_trans {x y z : ℕ → Bool}
    (hxy : CardEventualEqRel x y) (hyz : CardEventualEqRel y z) : CardEventualEqRel x z := by
  rcases hxy with ⟨n₁, hc₁, ht₁⟩
  rcases hyz with ⟨n₂, hc₂, ht₂⟩
  exact ⟨max n₁ n₂,
    (card_filter_Iic_eq_of_le (le_max_left n₁ n₂) hc₁ ht₁).trans
      (card_filter_Iic_eq_of_le (le_max_right n₁ n₂) hc₂ ht₂),
    fun i hi ↦ (ht₁ i ((le_max_left n₁ n₂).trans_lt hi)).trans
      (ht₂ i ((le_max_right n₁ n₂).trans_lt hi))⟩

/-- `Descriptive.CardEventualEqRel` ($\mathbf{E}_0'$) is an equivalence relation on `ℕ → Bool`. -/
theorem equivalence_cardEventualEqRel : Equivalence CardEventualEqRel :=
  ⟨cardEventualEqRel_refl, cardEventualEqRel_symm, cardEventualEqRel_trans⟩

/-- Rosendal's cardinality eventual-equality equivalence relation $\mathbf{E}_0'$ bundled as a
canonical `Setoid (ℕ → Bool)`. -/
@[expose] def cardEventualEqSetoid : Setoid (ℕ → Bool) where
  r := CardEventualEqRel
  iseqv := equivalence_cardEventualEqRel

/-- Definitional unfolding of `Descriptive.cardEventualEqSetoid`. -/
lemma cardEventualEqSetoid_def :
    cardEventualEqSetoid = ⟨CardEventualEqRel, equivalence_cardEventualEqRel⟩ := rfl

/-- Relational characterization of `Descriptive.cardEventualEqSetoid`. -/
@[simp, grind =]
lemma cardEventualEqSetoid_rel {x y : ℕ → Bool} :
    cardEventualEqSetoid x y ↔ ∃ n : ℕ, ((Finset.Iic n).filter fun i ↦ x i = true).card =
      ((Finset.Iic n).filter fun i ↦ y i = true).card ∧ ∀ i > n, x i = y i := Iff.rfl

/-- Bridge from `Descriptive.cardEventualEqSetoid` to `Descriptive.CardEventualEqRel`. -/
lemma cardEventualEqSetoid_iff_rel {x y : ℕ → Bool} :
    cardEventualEqSetoid x y ↔ CardEventualEqRel x y := Iff.rfl

/-- Every $\mathbf{E}_0'$-equivalent pair is $E_0$-equivalent
(`Descriptive.cardEventualEqSetoid ≤ TauCeti.eZero`). -/
theorem cardEventualEqSetoid_le_eZero : cardEventualEqSetoid ≤ TauCeti.eZero := fun _ _ ⟨n, _, ht⟩ ↦
  TauCeti.eZero_iff.mpr ((eventually_gt_atTop n).mono ht)

/-- Relational form of `Descriptive.cardEventualEqSetoid_le_eZero`. -/
lemma CardEventualEqRel.eZero {x y : ℕ → Bool} (h : CardEventualEqRel x y) : TauCeti.eZero x y :=
  cardEventualEqSetoid_le_eZero h

/-- The graph of `Descriptive.cardEventualEqSetoid` ($\mathbf{E}_0'$) belongs to
$\boldsymbol{\Sigma}^0_2((ℕ → Bool) × (ℕ → Bool))$. -/
theorem isBoldfaceSigma0_two_cardEventualEqSetoid :
    IsBoldfaceSigma0 2 {p : (ℕ → Bool) × (ℕ → Bool) | cardEventualEqSetoid p.1 p.2} := by
  rw [isBoldfaceSigma0_two_iff_exists_isClosed]
  refine ⟨fun n ↦ {p : (ℕ → Bool) × (ℕ → Bool) |
      ((Finset.Iic n).filter fun i ↦ p.1 i = true).card =
        ((Finset.Iic n).filter fun i ↦ p.2 i = true).card} ∩
      {p : (ℕ → Bool) × (ℕ → Bool) | ∀ i > n, p.1 i = p.2 i}, fun n ↦ IsClosed.inter ?_ ?_, ?_⟩
  · have hcont : Continuous (fun p : (ℕ → Bool) × (ℕ → Bool) ↦
        (fun i : Fin (n + 1) ↦ p.1 i.1, fun i : Fin (n + 1) ↦ p.2 i.1)) :=
      (continuous_pi fun i ↦ (continuous_apply i.1).comp continuous_fst).prodMk
        (continuous_pi fun i ↦ (continuous_apply i.1).comp continuous_snd)
    let S : Set ((Fin (n + 1) → Bool) × (Fin (n + 1) → Bool)) :=
      {q | (Finset.univ.filter fun i : Fin (n + 1) ↦ q.1 i = true).card =
        (Finset.univ.filter fun i : Fin (n + 1) ↦ q.2 i = true).card}
    have hEq : {p : (ℕ → Bool) × (ℕ → Bool) |
        ((Finset.Iic n).filter fun i ↦ p.1 i = true).card =
          ((Finset.Iic n).filter fun i ↦ p.2 i = true).card} =
        (fun p : (ℕ → Bool) × (ℕ → Bool) ↦
          (fun i : Fin (n + 1) ↦ p.1 i.1, fun i : Fin (n + 1) ↦ p.2 i.1)) ⁻¹' S := by
      ext ⟨x, y⟩
      have hbij (z : ℕ → Bool) : ((Finset.Iic n).filter fun i ↦ z i = true).card =
          (Finset.univ.filter fun i : Fin (n + 1) ↦ z i.1 = true).card :=
        Finset.card_bij
          (fun i hi ↦ ⟨i, Nat.lt_succ_of_le (Finset.mem_Iic.mp (Finset.mem_filter.mp hi).1)⟩)
          (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]) (fun _ _ _ _ h ↦ Fin.mk.inj h)
          (fun j hj ↦ ⟨j.1, Finset.mem_filter.mpr
            ⟨Finset.mem_Iic.mpr (Nat.le_of_lt_succ j.2), (Finset.mem_filter.mp hj).2⟩, rfl⟩)
      simp only [mem_ofPred_eq, mem_preimage, S, hbij x, hbij y]
    rw [hEq]
    exact (isClosed_discrete S).preimage hcont
  · have hEqT : {p : (ℕ → Bool) × (ℕ → Bool) | ∀ i > n, p.1 i = p.2 i} =
        ⋂ i : ℕ, ⋂ _ : i > n, {p : (ℕ → Bool) × (ℕ → Bool) | p.1 i = p.2 i} := by
      ext p; simp
    rw [hEqT]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_eq
      ((continuous_apply i).comp continuous_fst) ((continuous_apply i).comp continuous_snd)
  · ext p; simp [cardEventualEqSetoid_rel]

/-- `Descriptive.cardEventualEqSetoid` ($\mathbf{E}_0'$) is a Borel equivalence relation. -/
@[grind .]
theorem isBorel_cardEventualEqSetoid : cardEventualEqSetoid.IsBorel :=
  Setoid.isBorel_iff.mpr isBoldfaceSigma0_two_cardEventualEqSetoid.measurableSet

/-- `Descriptive.cardEventualEqSetoid` ($\mathbf{E}_0'$) is a countable Borel equivalence
relation. -/
@[grind .]
theorem isCountableBorel_cardEventualEqSetoid : cardEventualEqSetoid.IsCountableBorel :=
  (Setoid.isCountableBorel_iff _).mpr ⟨isBorel_cardEventualEqSetoid, fun x ↦
    (TauCeti.countable_setOf_eZero x).mono fun _ h ↦ cardEventualEqSetoid_le_eZero h⟩

/-- The graph of `Descriptive.cardEventualEqSetoid` is meager in `(ℕ → Bool) × (ℕ → Bool)`. -/
theorem isMeagre_cardEventualEqSetoid :
    IsMeagre {p : (ℕ → Bool) × (ℕ → Bool) | cardEventualEqSetoid p.1 p.2} :=
  TauCeti.isMeagre_eZero.mono fun _ h ↦ cardEventualEqSetoid_le_eZero h

/-- Positive `[Nontrivial]` distinct-pair witness for `Descriptive.cardEventualEqSetoid`. -/
lemma exists_ne_cardEventualEqSetoid : ∃ x y : ℕ → Bool, x ≠ y ∧ cardEventualEqSetoid x y := by
  refine ⟨cantorOfSet {0}, cantorOfSet {1}, fun h ↦ ?_, cardEventualEqSetoid_rel.mpr ⟨1, ?_, ?_⟩⟩
  · have hx0 : cantorOfSet {0} 0 = true := (cantorOfSet_eq_true_iff {0} 0).mpr rfl
    have hy0 : cantorOfSet {1} 0 = false := (cantorOfSet_eq_false_iff {1} 0).mpr (by decide)
    rw [h, hy0] at hx0
    exact Bool.false_ne_true hx0
  · have hx1 : ((Finset.Iic 1).filter fun i ↦ cantorOfSet {0} i = true) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Iic, cantorOfSet_eq_true_iff,
        mem_singleton_iff, Finset.mem_singleton]
      omega
    have hy1 : ((Finset.Iic 1).filter fun i ↦ cantorOfSet {1} i = true) = {1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Iic, cantorOfSet_eq_true_iff,
        mem_singleton_iff, Finset.mem_singleton]
      omega
    rw [hx1, hy1]
    rfl
  · intro i hi
    have hi0 : i ∉ ({0} : Set ℕ) := by simp; omega
    have hi1 : i ∉ ({1} : Set ℕ) := by simp; omega
    rw [(cantorOfSet_eq_false_iff {0} i).mpr hi0, (cantorOfSet_eq_false_iff {1} i).mpr hi1]

/-- Negative witness for `Descriptive.cardEventualEqSetoid`. -/
lemma not_cardEventualEqSetoid_const_false_true :
    ¬ cardEventualEqSetoid (fun _ ↦ false) (fun _ ↦ true) :=
  fun ⟨n, _, htail⟩ ↦ Bool.false_ne_true (htail (n + 1) (Nat.lt_succ_self n))

/-! ### Rosendal's Meager $E_0$-Reducibility Theorem and Mycielski's Antichain -/

private lemma exists_antitone_dense_isOpen_compl_of_isMeagre {Z : Type*} [TopologicalSpace Z]
    [BaireSpace Z] {M : Set Z} (hM : IsMeagre M) :
    ∃ G : ℕ → Set Z, (∀ k : ℕ, IsOpen (G k)) ∧ (∀ k : ℕ, Dense (G k)) ∧ Antitone G ∧
      (⋂ k : ℕ, G k) ⊆ Mᶜ := by
  obtain ⟨T, hT_sub, hT_gdelta, hT_dense⟩ := mem_residual.mp hM
  obtain ⟨U, hU_open, hTU⟩ := isGδ_iff_eq_iInter_nat.mp hT_gdelta
  have hU_dense : ∀ m : ℕ, Dense (U m) := fun m ↦ hT_dense.mono (hTU ▸ iInter_subset U m)
  let G : ℕ → Set Z := fun k ↦ ⋂ m ∈ Finset.Iic k, U m
  have hG_open : ∀ k : ℕ, IsOpen (G k) :=
    fun k ↦ (Finset.Iic k).finite_toSet.isOpen_biInter fun m _ ↦ hU_open m
  have hG_dense : ∀ k : ℕ, Dense (G k) := fun k ↦ by
    have hEq : G k = ⋂₀ ((fun m ↦ U m) '' (Finset.Iic k : Set ℕ)) := by ext z; simp [G]
    rw [hEq]
    exact ((Finset.Iic k).finite_toSet.image _).dense_sInter
      (forall_mem_image.mpr fun m _ ↦ hU_open m) (forall_mem_image.mpr fun m _ ↦ hU_dense m)
  have hG_anti : Antitone G := fun _ _ hk _ hz ↦ mem_iInter₂.mpr fun m hm ↦
    mem_iInter₂.mp hz m (Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hm).trans hk))
  refine ⟨G, hG_open, hG_dense, hG_anti, fun z hz ↦ hT_sub ?_⟩
  rw [hTU, mem_iInter]
  exact fun m ↦ mem_iInter₂.mp (mem_iInter.mp hz m) m (Finset.mem_Iic.mpr le_rfl)

private lemma exists_equal_length_wordCylinder_prod_subset_of_dense_isOpen
    {G : Set ((ℕ → Bool) × (ℕ → Bool))} (hGo : IsOpen G) (hGd : Dense G)
    {p₁ p₂ : List Bool} (hlen : p₁.length = p₂.length) :
    ∃ e₁ e₂ : List Bool, 0 < e₁.length ∧ e₁.length = e₂.length ∧
      wordCylinder (p₁ ++ e₁) ×ˢ wordCylinder (p₂ ++ e₂) ⊆ G := by
  have hcyl_open : IsOpen (wordCylinder p₁ ×ˢ wordCylinder p₂) :=
    (isOpen_wordCylinder p₁).prod (isOpen_wordCylinder p₂)
  have hcyl_ne : (wordCylinder p₁ ×ˢ wordCylinder p₂).Nonempty :=
    (wordCylinder_nonempty p₁).prod (wordCylinder_nonempty p₂)
  rcases hGd.inter_open_nonempty _ hcyl_open hcyl_ne with ⟨⟨x, y⟩, ⟨hxp₁, hyp₂⟩, hxyG⟩
  rcases isOpen_prod_iff.mp hGo x y hxyG with ⟨U₁, U₂, hU₁, hU₂, hxU₁, hyU₂, hUV⟩
  obtain ⟨L₁, hL₁⟩ := exists_wordCylinder_seqPrefix_subset hU₁ hxU₁
  obtain ⟨L₂, hL₂⟩ := exists_wordCylinder_seqPrefix_subset hU₂ hyU₂
  let m : ℕ := p₁.length
  let L : ℕ := max (max L₁ L₂) (m + 1)
  have hmL : m < L := Nat.lt_of_succ_le (le_max_right _ _)
  let e₁ : List Bool := (seqPrefix x L).drop m
  let e₂ : List Bool := (seqPrefix y L).drop m
  have he₁_len : e₁.length = L - m := by simp [e₁]
  have he₂_len : e₂.length = L - m := by simp [e₂]
  have hp₁_append : p₁ ++ e₁ = seqPrefix x L := by
    have hxp : seqPrefix x m = p₁ := mem_wordCylinder_iff_seqPrefix_eq.mp hxp₁
    have htake : (seqPrefix x L).take m = p₁ := by rw [take_seqPrefix, Nat.min_eq_left hmL.le, hxp]
    simpa [e₁, htake] using List.take_append_drop m (seqPrefix x L)
  have hp₂_append : p₂ ++ e₂ = seqPrefix y L := by
    have hyp : seqPrefix y m = p₂ := by
      dsimp [m]
      rw [hlen]
      exact mem_wordCylinder_iff_seqPrefix_eq.mp hyp₂
    have htake : (seqPrefix y L).take m = p₂ := by rw [take_seqPrefix, Nat.min_eq_left hmL.le, hyp]
    simpa [e₂, htake] using List.take_append_drop m (seqPrefix y L)
  refine ⟨e₁, e₂, by omega, by omega, ?_⟩
  rw [hp₁_append, hp₂_append]
  have hL₁_le : L₁ ≤ L := (le_max_left L₁ L₂).trans (le_max_left _ _)
  have hL₂_le : L₂ ≤ L := (le_max_right L₁ L₂).trans (le_max_left _ _)
  exact (prod_mono ((seqPrefix_prefix_of_le x hL₁_le).wordCylinder_subset.trans hL₁)
    ((seqPrefix_prefix_of_le y hL₂_le).wordCylinder_subset.trans hL₂)).trans hUV

private lemma exists_balanced_block_pair_of_dense_isOpen (k n_k : ℕ)
    (pref : (Fin k → Bool) → List Bool) (hpref : ∀ σ, (pref σ).length = n_k)
    {G : Set ((ℕ → Bool) × (ℕ → Bool))} (hGo : IsOpen G) (hGd : Dense G) :
    ∃ wF wT : List Bool, 0 < wF.length ∧ wF.length = wT.length ∧
      wF.count true = wT.count true ∧
      ∀ (σ τ : Fin k → Bool) (b₁ b₂ : Bool), b₁ ≠ b₂ →
        wordCylinder (pref σ ++ bif b₁ then wT else wF) ×ˢ
          wordCylinder (pref τ ++ bif b₂ then wT else wF) ⊆ G := by
  let pairs : List ((Fin k → Bool) × (Fin k → Bool)) := Finset.univ.toList
  -- Step 1: By folding over all `(σ, τ) : (Fin k → Bool) × (Fin k → Bool)`, iteratively extend
  -- equal-length blocks `u, v` so both `(pref σ ++ u) × (pref τ ++ v)` and the swapped product
  -- lie inside the dense open set `G`.
  have hfold : ∀ l : List ((Fin k → Bool) × (Fin k → Bool)),
      ∃ u v : List Bool, 0 < u.length ∧ u.length = v.length ∧ ∀ pq ∈ l,
        wordCylinder (pref pq.1 ++ u) ×ˢ wordCylinder (pref pq.2 ++ v) ⊆ G ∧
          wordCylinder (pref pq.1 ++ v) ×ˢ wordCylinder (pref pq.2 ++ u) ⊆ G := by
    intro l
    induction l with
    | nil => exact ⟨[false], [true], by simp, by simp, by simp⟩
    | cons pq tl ih =>
      rcases ih with ⟨u₀, v₀, hu₀_pos, huv₀_len, htl⟩
      have hlen1 : (pref pq.1 ++ u₀).length = (pref pq.2 ++ v₀).length := by
        simp [hpref pq.1, hpref pq.2, huv₀_len]
      obtain ⟨e₁, e₂, _, he12_len, hsub1⟩ :=
        exists_equal_length_wordCylinder_prod_subset_of_dense_isOpen hGo hGd hlen1
      let u₁ := u₀ ++ e₁
      let v₁ := v₀ ++ e₂
      have hu₁v₁_len : u₁.length = v₁.length := by simp [u₁, v₁, huv₀_len, he12_len]
      have hlen2 : (pref pq.1 ++ v₁).length = (pref pq.2 ++ u₁).length := by
        simp [hpref pq.1, hpref pq.2, hu₁v₁_len]
      obtain ⟨f₁, f₂, _, hf12_len, hsub2⟩ :=
        exists_equal_length_wordCylinder_prod_subset_of_dense_isOpen hGo hGd hlen2
      let u₂ := u₁ ++ f₂
      let v₂ := v₁ ++ f₁
      have hu₂_pos : 0 < u₂.length := by simp [u₂, u₁]; omega
      have hu₂v₂_len : u₂.length = v₂.length := by simp [u₂, v₂, hu₁v₁_len, hf12_len]
      refine ⟨u₂, v₂, hu₂_pos, hu₂v₂_len, fun pq' h ↦ ?_⟩
      rcases List.mem_cons.mp h with rfl | hmem
      · have hp1 : pref pq'.1 ++ u₀ ++ e₁ <+: pref pq'.1 ++ u₂ := ⟨f₂, by simp [u₂, u₁]⟩
        have hp2 : pref pq'.2 ++ v₀ ++ e₂ <+: pref pq'.2 ++ v₂ := ⟨f₁, by simp [v₂, v₁]⟩
        have hq1 : pref pq'.1 ++ v₁ ++ f₁ <+: pref pq'.1 ++ v₂ := ⟨[], by simp [v₂]⟩
        have hq2 : pref pq'.2 ++ u₁ ++ f₂ <+: pref pq'.2 ++ u₂ := ⟨[], by simp [u₂]⟩
        exact ⟨(prod_mono hp1.wordCylinder_subset hp2.wordCylinder_subset).trans hsub1,
          (prod_mono hq1.wordCylinder_subset hq2.wordCylinder_subset).trans hsub2⟩
      · rcases htl pq' hmem with ⟨htl1, htl2⟩
        have hpu : pref pq'.1 ++ u₀ <+: pref pq'.1 ++ u₂ := ⟨e₁ ++ f₂, by simp [u₂, u₁]⟩
        have hpv : pref pq'.2 ++ v₀ <+: pref pq'.2 ++ v₂ := ⟨e₂ ++ f₁, by simp [v₂, v₁]⟩
        have hpv' : pref pq'.1 ++ v₀ <+: pref pq'.1 ++ v₂ := ⟨e₂ ++ f₁, by simp [v₂, v₁]⟩
        have hpu' : pref pq'.2 ++ u₀ <+: pref pq'.2 ++ u₂ := ⟨e₁ ++ f₂, by simp [u₂, u₁]⟩
        exact ⟨(prod_mono hpu.wordCylinder_subset hpv.wordCylinder_subset).trans htl1,
          (prod_mono hpv'.wordCylinder_subset hpu'.wordCylinder_subset).trans htl2⟩
  -- Step 2: Balance `true`-counts via `wF := u ++ v` and `wT := v ++ u`.
  obtain ⟨u, v, hu_pos, huv_len, hall⟩ := hfold pairs
  refine ⟨u ++ v, v ++ u, by simp; omega, by simp [huv_len],
    by simp [List.count_append, Nat.add_comm], fun σ τ b₁ b₂ hne ↦ ?_⟩
  rcases hall (σ, τ) (Finset.mem_toList.mpr (Finset.mem_univ _)) with ⟨hFT, hTF⟩
  cases b₁ <;> cases b₂
  · exact (hne rfl).elim
  · dsimp only [cond]
    have hp1 : pref σ ++ u <+: pref σ ++ (u ++ v) := ⟨v, by simp⟩
    have hp2 : pref τ ++ v <+: pref τ ++ (v ++ u) := ⟨u, by simp⟩
    exact (prod_mono hp1.wordCylinder_subset hp2.wordCylinder_subset).trans hFT
  · dsimp only [cond]
    have hp1 : pref σ ++ v <+: pref σ ++ (v ++ u) := ⟨u, by simp⟩
    have hp2 : pref τ ++ u <+: pref τ ++ (u ++ v) := ⟨v, by simp⟩
    exact (prod_mono hp1.wordCylinder_subset hp2.wordCylinder_subset).trans hTF
  · exact (hne rfl).elim

private lemma exists_recursive_balanced_prefixes {G : ℕ → Set ((ℕ → Bool) × (ℕ → Bool))}
    (hG_open : ∀ k : ℕ, IsOpen (G k)) (hG_dense : ∀ k : ℕ, Dense (G k)) :
    ∃ (cutoff : ℕ → ℕ) (prefOf : ∀ k : ℕ, (Fin k → Bool) → List Bool)
      (wordPair : ℕ → List Bool × List Bool), StrictMono cutoff ∧
      (∀ (k : ℕ) (σ : Fin k → Bool), (prefOf k σ).length = cutoff k) ∧
      (∀ (k : ℕ) (σ τ : Fin k → Bool), (prefOf k σ).count true = (prefOf k τ).count true) ∧
      (∀ (k : ℕ) (σ : Fin (k + 1) → Bool), prefOf (k + 1) σ = prefOf k (fun i ↦ σ i.castSucc) ++
        bif σ (Fin.last k) then (wordPair k).2 else (wordPair k).1) ∧
      ∀ (k : ℕ) (σ τ : Fin k → Bool) (b₁ b₂ : Bool), b₁ ≠ b₂ →
        wordCylinder (prefOf k σ ++ bif b₁ then (wordPair k).2 else (wordPair k).1) ×ˢ
          wordCylinder (prefOf k τ ++ bif b₂ then (wordPair k).2 else (wordPair k).1) ⊆ G k := by
  let stepChoice : ∀ (k n_k : ℕ) (p : (Fin k → Bool) → List Bool), (∀ σ, (p σ).length = n_k) →
      {pair : List Bool × List Bool // 0 < pair.1.length ∧ pair.1.length = pair.2.length ∧
        pair.1.count true = pair.2.count true ∧ ∀ (σ τ : Fin k → Bool) (b₁ b₂ : Bool), b₁ ≠ b₂ →
          wordCylinder (p σ ++ bif b₁ then pair.2 else pair.1) ×ˢ
            wordCylinder (p τ ++ bif b₂ then pair.2 else pair.1) ⊆ G k} := fun k n_k p hp ↦
    let hex := exists_balanced_block_pair_of_dense_isOpen k n_k p hp (hG_open k) (hG_dense k)
    ⟨(hex.choose, hex.choose_spec.choose), hex.choose_spec.choose_spec⟩
  let build : ∀ k : ℕ,
      {st : ℕ × ((Fin k → Bool) → List Bool) // ∀ σ, (st.2 σ).length = st.1} := fun k ↦
    Nat.rec ⟨(0, fun _ ↦ []), fun _ ↦ rfl⟩ (fun j ih ↦
      let w := stepChoice j ih.1.1 ih.1.2 ih.2
      ⟨(ih.1.1 + (w.1.1).length, fun σ ↦ ih.1.2 (fun i ↦ σ i.castSucc) ++
        bif σ (Fin.last j) then w.1.2 else w.1.1), fun σ ↦ by
        simp only [List.length_append]
        rw [ih.2]
        cases σ (Fin.last j) <;> simp [w.2.2.1]⟩) k
  let cutoff : ℕ → ℕ := fun k ↦ (build k).1.1
  let prefOf : ∀ k : ℕ, (Fin k → Bool) → List Bool := fun k ↦ (build k).1.2
  let wordPair : ℕ → List Bool × List Bool :=
    fun k ↦ (stepChoice k (build k).1.1 (build k).1.2 (build k).2).1
  have hw_pos : ∀ k : ℕ, 0 < (wordPair k).1.length :=
    fun k ↦ (stepChoice k (build k).1.1 (build k).1.2 (build k).2).2.1
  have hw_cnt : ∀ k : ℕ, (wordPair k).1.count true = (wordPair k).2.count true :=
    fun k ↦ (stepChoice k (build k).1.1 (build k).1.2 (build k).2).2.2.2.1
  have hpref_succ : ∀ (k : ℕ) (σ : Fin (k + 1) → Bool), prefOf (k + 1) σ =
      prefOf k (fun i ↦ σ i.castSucc) ++
        bif σ (Fin.last k) then (wordPair k).2 else (wordPair k).1 := fun _ _ ↦ rfl
  refine ⟨cutoff, prefOf, wordPair,
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_add_of_pos_right (hw_pos k),
    fun k ↦ (build k).2, ?_, hpref_succ,
    fun k ↦ (stepChoice k (build k).1.1 (build k).1.2 (build k).2).2.2.2.2⟩
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro σ τ
    rw [hpref_succ, hpref_succ, List.count_append, List.count_append,
      ih (fun i ↦ σ i.castSucc) (fun i ↦ τ i.castSucc)]
    congr 1
    cases σ (Fin.last k) <;> cases τ (Fin.last k) <;> simp [hw_cnt k]

private lemma seqPrefix_count_true_eq_card_filter_range (m : ℕ) (g : ℕ → Bool) :
    (seqPrefix g m).count true = ((Finset.range m).filter fun i ↦ g i = true).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [seqPrefix_succ, List.count_append, ih, Finset.range_add_one, Finset.filter_insert]
    cases g m <;> simp [Finset.mem_range]

/-- **Rosendal's meager $E_0$-reducibility theorem** (relational continuous-reduction form): for
every binary relation `E` on Cantor space `ℕ → Bool` whose graph is meager in
`(ℕ → Bool) × (ℕ → Bool)` and contains `Descriptive.CardEventualEqRel`, there exists a continuous
map `f : (ℕ → Bool) → (ℕ → Bool)` reducing `TauCeti.eZero` to `E`. -/
theorem exists_continuous_borelReduction_eZero_of_isMeagre_rel
    {E : (ℕ → Bool) → (ℕ → Bool) → Prop}
    (hmeagre : IsMeagre {p : (ℕ → Bool) × (ℕ → Bool) | E p.1 p.2})
    (hsub : ∀ x y : ℕ → Bool, CardEventualEqRel x y → E x y) :
    ∃ f : (ℕ → Bool) → (ℕ → Bool),
      Continuous f ∧ ∀ α β : ℕ → Bool, TauCeti.eZero α β ↔ E (f α) (f β) := by
  have : PolishSpace Bool := inferInstance
  have : BaireSpace ((ℕ → Bool) × (ℕ → Bool)) := inferInstance
  -- Step 1: Extract dense open sets `G` disjoint from the graph of `E` and build the recursive
  -- balanced block substitution `cutoff`, `prefOf`, `wordPair`.
  obtain ⟨G, hG_open, hG_dense, hG_anti, hG_sub⟩ :=
    exists_antitone_dense_isOpen_compl_of_isMeagre hmeagre
  obtain ⟨cutoff, prefOf, wordPair, hcutoff_strictMono, hpref_len, hcount_pref, hpref_succ,
    hw_sep⟩ := exists_recursive_balanced_prefixes hG_open hG_dense
  have hcutoff_ge : ∀ k : ℕ, k ≤ cutoff k := hcutoff_strictMono.id_le
  -- Step 2: Assemble the continuous reduction `f` from `prefOf` and verify its prefix, cylinder,
  -- and continuity properties.
  let f : (ℕ → Bool) → (ℕ → Bool) := fun α i ↦
    let k := i + 1
    (prefOf k (fun j : Fin k ↦ α j.1))[i]'(by
      rw [hpref_len]; exact (Nat.lt_succ_self i).trans_le (hcutoff_ge k))
  have hpref_prefix {k m : ℕ} (hkm : k ≤ m) (α : ℕ → Bool) :
      prefOf k (fun j : Fin k ↦ α j.1) <+: prefOf m (fun j : Fin m ↦ α j.1) := by
    induction hkm with
    | refl => exact List.prefix_refl _
    | step _ ih => rw [hpref_succ]; exact ih.trans (List.prefix_append _ _)
  have hf_getElem (k : ℕ) (α : ℕ → Bool) (i : ℕ) (hi : i < cutoff k) :
      f α i = (prefOf k (fun j : Fin k ↦ α j.1))[i]'(by rwa [hpref_len]) := by
    dsimp only [f]
    exact (le_total (i + 1) k).elim (fun hik ↦ List.IsPrefix.getElem (hpref_prefix hik α) _)
      fun hki ↦ (List.IsPrefix.getElem (hpref_prefix hki α) _).symm
  have hf_mem_wordCylinder (k : ℕ) (α : ℕ → Bool) :
      f α ∈ wordCylinder (prefOf k (fun j : Fin k ↦ α j.1)) :=
    mem_wordCylinder_iff.mpr fun i hi ↦ hf_getElem k α i (by rwa [hpref_len] at hi)
  have hf_cont : Continuous f := continuous_pi fun i ↦ by
    let k := i + 1
    have hfactor : (fun α : ℕ → Bool ↦ f α i) =
        (fun σ : Fin k → Bool ↦ (prefOf k σ)[i]'(by
          rw [hpref_len]; exact (Nat.lt_succ_self i).trans_le (hcutoff_ge k))) ∘
        (fun α : ℕ → Bool ↦ fun j : Fin k ↦ α j.1) := rfl
    rw [hfactor]
    exact continuous_of_discreteTopology.comp (continuous_pi fun j ↦ continuous_apply j.1)
  refine ⟨f, hf_cont, fun α β ↦ ⟨?_, ?_⟩⟩
  -- Step 3: Forward direction (`TauCeti.eZero α β → E (f α) (f β)`) via `CardEventualEqRel`.
  · intro hE0
    rcases eventually_atTop.mp (TauCeti.eZero_iff.mp hE0) with ⟨K, hK⟩
    by_cases hK0 : K = 0
    · have hαβ : α = β := funext fun n ↦ hK n (by omega)
      rw [hαβ]
      exact hsub _ _ (cardEventualEqRel_refl _)
    · have hcut_pos : 0 < cutoff K := lt_of_lt_of_le (Nat.pos_of_ne_zero hK0) (hcutoff_ge K)
      refine hsub (f α) (f β) ⟨cutoff K - 1, ?_, ?_⟩
      · have hcard_eq_count (γ : ℕ → Bool) :
            ((Finset.Iic (cutoff K - 1)).filter fun i ↦ f γ i = true).card =
              (prefOf K (fun j : Fin K ↦ γ j.1)).count true := by
          have hseq : seqPrefix (f γ) (cutoff K) = prefOf K (fun j : Fin K ↦ γ j.1) := by
            have hc := mem_wordCylinder_iff_seqPrefix_eq.mp (hf_mem_wordCylinder K γ)
            rwa [hpref_len] at hc
          have hIic : Finset.Iic (cutoff K - 1) = Finset.range (cutoff K) := by
            ext i; simp only [Finset.mem_Iic, Finset.mem_range]; omega
          rw [← hseq, hIic, seqPrefix_count_true_eq_card_filter_range]
        rw [hcard_eq_count α, hcard_eq_count β]
        exact hcount_pref K _ _
      · intro i hi
        have hi_ge : cutoff K ≤ i := by omega
        let M := max (i + 1) K
        have hiM : i < cutoff M :=
          (Nat.lt_succ_self i).trans_le ((le_max_left (i + 1) K).trans (hcutoff_ge M))
        rw [hf_getElem M α i hiM, hf_getElem M β i hiM]
        have htail_agree (r : ℕ) (hr1 : cutoff K ≤ r) :
            ∀ {L : ℕ}, K ≤ L → ∀ (hr2 : r < cutoff L),
              (prefOf L (fun j : Fin L ↦ α j.1))[r]'(by rwa [hpref_len]) =
                (prefOf L (fun j : Fin L ↦ β j.1))[r]'(by rwa [hpref_len]) := by
          intro L hKL
          induction hKL with
          | refl => intro hr2; omega
          | @step L' hKL' ih =>
            intro hr2
            by_cases hrL' : r < cutoff L'
            · have hpα := List.IsPrefix.getElem (hpref_prefix (Nat.le_succ L') α)
                (by rwa [hpref_len] : r < (prefOf L' (fun j : Fin L' ↦ α j.1)).length)
              have hpβ := List.IsPrefix.getElem (hpref_prefix (Nat.le_succ L') β)
                (by rwa [hpref_len] : r < (prefOf L' (fun j : Fin L' ↦ β j.1)).length)
              rw [← hpα, ← hpβ]
              exact ih hrL'
            · have hgeL' : cutoff L' ≤ r := not_lt.mp hrL'
              simp only [hpref_succ]
              rw [List.getElem_append_right (by rwa [hpref_len]),
                List.getElem_append_right (by rwa [hpref_len])]
              simp only [hpref_len, Fin.val_last, hK L' hKL']
        exact htail_agree i hi_ge (le_max_right (i + 1) K) hiM
  -- Step 4: Reverse direction (`¬ TauCeti.eZero α β → ¬ E (f α) (f β)`) via `⋂ m, G m ⊆ {E}ᶜ`.
  · intro hEf
    by_contra hnotE0
    have hnot_iInter : (f α, f β) ∉ ⋂ m : ℕ, G m := fun hmem ↦ (hG_sub hmem) hEf
    rw [mem_iInter, not_forall] at hnot_iInter
    rcases hnot_iInter with ⟨m, hnotGm⟩
    rw [TauCeti.eZero_iff, eventually_atTop, not_exists] at hnotE0
    rcases not_forall.mp (hnotE0 m) with ⟨k, hk⟩
    rcases not_imp.mp hk with ⟨hmk, hne_k⟩
    have hfα_cyl := hf_mem_wordCylinder (k + 1) α
    have hfβ_cyl := hf_mem_wordCylinder (k + 1) β
    simp only [hpref_succ, Fin.val_castSucc, Fin.val_last] at hfα_cyl hfβ_cyl
    exact hnotGm (hG_anti hmk
      (hw_sep k (fun i ↦ α i.1) (fun i ↦ β i.1) (α k) (β k) hne_k ⟨hfα_cyl, hfβ_cyl⟩))

end Descriptive

namespace Setoid

/-- **Rosendal's meager $E_0$-reducibility theorem** (continuous-reduction form on `Setoid`): for
every `E : Setoid (ℕ → Bool)` whose graph is meager in `(ℕ → Bool) × (ℕ → Bool)` and satisfies
`Descriptive.cardEventualEqSetoid ≤ E`, there exists a continuous Borel reduction from
`TauCeti.eZero` to `E`. -/
theorem exists_continuous_borelReduction_eZero_of_isMeagre {E : Setoid (ℕ → Bool)}
    (hmeagre : IsMeagre {p : (ℕ → Bool) × (ℕ → Bool) | E p.1 p.2})
    (hle : Descriptive.cardEventualEqSetoid ≤ E) :
    ∃ f : (ℕ → Bool) → (ℕ → Bool),
      Continuous f ∧ ∀ α β : ℕ → Bool, TauCeti.eZero α β ↔ E (f α) (f β) :=
  Descriptive.exists_continuous_borelReduction_eZero_of_isMeagre_rel hmeagre fun _ _ h ↦ hle h

/-- **Rosendal's meager $E_0$-reducibility theorem**: if `E : Setoid (ℕ → Bool)` has meager graph
and `Descriptive.cardEventualEqSetoid ≤ E`, then `TauCeti.eZero.BorelReducible E`. -/
theorem borelReducible_eZero_of_isMeagre {E : Setoid (ℕ → Bool)}
    (hmeagre : IsMeagre {p : (ℕ → Bool) × (ℕ → Bool) | E p.1 p.2})
    (hle : Descriptive.cardEventualEqSetoid ≤ E) :
    TauCeti.eZero.BorelReducible E :=
  let ⟨f, hf_cont, hf_red⟩ := exists_continuous_borelReduction_eZero_of_isMeagre hmeagre hle
  borelReducible_iff.mpr ⟨f, hf_cont.measurable, hf_red⟩

/-- Every equivalence relation `E : Setoid X` with meager graph on a nonempty perfect completely
metrizable Borel space `X` Borel-reduces equality `(⊥ : Setoid (ℕ → Bool))` on Cantor space. -/
theorem borelReducible_bot_of_isMeagre {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [IsCompletelyMetrizableSpace X] [PerfectSpace X] [Nonempty X] {E : Setoid X}
    (hmeagre : IsMeagre {p : X × X | E p.1 p.2}) :
    (⊥ : Setoid (ℕ → Bool)).BorelReducible E :=
  let _ := ‹PerfectSpace X›
  (hasCantorAntichainOn_univ_of_isMeagre E hmeagre).borelReducible_bot

end Setoid

namespace Descriptive

/-! ### Comeager Cantor Block Partitions and Analytic Dichotomy -/

private lemma continuous_flipInterval (m d : ℕ) :
    Continuous (fun (x : ℕ → Bool) (i : ℕ) ↦ if m ≤ i ∧ i < m + d then !x i else x i) :=
  continuous_pi fun i ↦ by
    by_cases h : m ≤ i ∧ i < m + d
    · simp only [h, and_self, ↓reduceIte]
      exact continuous_of_discreteTopology.comp (continuous_apply i)
    · simp only [h, ↓reduceIte]
      exact continuous_apply i

private def flipIntervalHomeomorph (m d : ℕ) : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun x i := if m ≤ i ∧ i < m + d then !x i else x i
  invFun x i := if m ≤ i ∧ i < m + d then !x i else x i
  left_inv x := by ext i; by_cases h : m ≤ i ∧ i < m + d <;> simp [h]
  right_inv x := by ext i; by_cases h : m ≤ i ∧ i < m + d <;> simp [h]
  continuous_toFun := continuous_flipInterval m d
  continuous_invFun := continuous_flipInterval m d

@[simp]
private lemma flipIntervalHomeomorph_apply (m d : ℕ) (x : ℕ → Bool) (i : ℕ) :
    flipIntervalHomeomorph m d x i = if m ≤ i ∧ i < m + d then !x i else x i := rfl

private lemma exists_wordCylinder_and_antitone_dense_open_subset {𝒞 : Set (ℕ → Bool)}
    (hBaire : BaireMeasurableSet 𝒞) (hNotMeagre : ¬ IsMeagre 𝒞) :
    ∃ (s : List Bool) (V : ℕ → Set (ℕ → Bool)),
      IsMeagre (wordCylinder s \ 𝒞) ∧ (∀ k : ℕ, IsOpen (V k)) ∧
      (∀ k : ℕ, Dense (V k)) ∧ Antitone V ∧ wordCylinder s ∩ (⋂ k : ℕ, V k) ⊆ 𝒞 := by
  have : PolishSpace Bool := inferInstance
  have : BaireSpace (ℕ → Bool) := inferInstance
  obtain ⟨O, hO_open, hsymm⟩ := baireMeasurableSet_iff_exists_isOpen_isMeagre_symmDiff.mp hBaire
  have hO_ne : O.Nonempty := by
    by_contra hO_emp
    rw [not_nonempty_iff_eq_empty] at hO_emp
    subst hO_emp
    exact hNotMeagre (hsymm.mono fun x hx ↦ Or.inl ⟨hx, id⟩)
  rcases hO_ne with ⟨x₀, hx₀⟩
  obtain ⟨m, hm_sub⟩ := exists_wordCylinder_seqPrefix_subset hO_open hx₀
  let s : List Bool := seqPrefix x₀ m
  have hdiff_meagre : IsMeagre (wordCylinder s \ 𝒞) :=
    hsymm.mono fun x ⟨hxs, hxnot⟩ ↦ Or.inr ⟨hm_sub hxs, hxnot⟩
  obtain ⟨V, hV_open, hV_dense, hV_anti, hV_sub⟩ :=
    exists_antitone_dense_isOpen_compl_of_isMeagre hdiff_meagre
  refine ⟨s, V, hdiff_meagre, hV_open, hV_dense, hV_anti, fun x ⟨hxs, hxV⟩ ↦ ?_⟩
  by_contra hxnotC
  exact hV_sub hxV ⟨hxs, hxnotC⟩

/-- **Finite-difference nested pair theorem on Cantor space**: if `𝒞 ⊆ ℕ → Bool` has the Baire
property (`BaireMeasurableSet 𝒞`) and is non-meager, then for every `d : ℕ` there exist subsets
`A, A' : Set ℕ` with `cantorOfSet A ∈ 𝒞`, `cantorOfSet A' ∈ 𝒞`, `A ⊆ A'`, `(A' \ A).Finite`, and
`(A' \ A).ncard = d`. -/
theorem _root_.BaireMeasurableSet.exists_subset_finite_ncard_sdiff_of_not_isMeagre
    {𝒞 : Set (ℕ → Bool)} (hBaire : BaireMeasurableSet 𝒞) (hNotMeagre : ¬ IsMeagre 𝒞) (d : ℕ) :
    ∃ A A' : Set ℕ, cantorOfSet A ∈ 𝒞 ∧ cantorOfSet A' ∈ 𝒞 ∧ A ⊆ A' ∧
      (A' \ A).Finite ∧ (A' \ A).ncard = d := by
  have : PolishSpace Bool := inferInstance
  have : BaireSpace (ℕ → Bool) := inferInstance
  -- Step 1: Localize `𝒞` to a cylinder `wordCylinder s` where `wordCylinder s \ 𝒞` is meager,
  -- and pull back via interval flip `Φ` on `[s.length, s.length + d)`.
  obtain ⟨s, _, hdiff_meagre, _, _, _, _⟩ :=
    exists_wordCylinder_and_antitone_dense_open_subset hBaire hNotMeagre
  let m : ℕ := s.length
  let Φ := flipIntervalHomeomorph m d
  have hΦ_meagre : IsMeagre (Φ ⁻¹' (wordCylinder s \ 𝒞)) :=
    hdiff_meagre.preimage_of_isOpenMap Φ.continuous Φ.isOpenMap
  let U_sd : Set (ℕ → Bool) := wordCylinder (s ++ List.replicate d false)
  have hU_open : IsOpen U_sd := isOpen_wordCylinder (s ++ List.replicate d false)
  have hU_ne : U_sd.Nonempty := wordCylinder_nonempty _
  have hnot_sub : ¬ U_sd ⊆ (wordCylinder s \ 𝒞) ∪ Φ ⁻¹' (wordCylinder s \ 𝒞) := fun hsub ↦
    not_isMeagre_of_isOpen hU_open hU_ne ((hdiff_meagre.union hΦ_meagre).mono hsub)
  -- Step 2: Pick `x ∈ U_sd` so both `x` and `Φ x` avoid `wordCylinder s \ 𝒞`, giving `A ⊆ A'`
  -- with `A' \ A = [m, m + d)`.
  rcases not_subset.mp hnot_sub with ⟨x, hxU, hxNotErr⟩
  have hxs : x ∈ wordCylinder s := (List.prefix_append s _).wordCylinder_subset hxU
  have hxΦs : Φ x ∈ wordCylinder s := by
    rw [mem_wordCylinder_iff] at hxs ⊢
    intro i hi
    have hnot : ¬ (m ≤ i ∧ i < m + d) := fun h ↦ Nat.lt_irrefl i (hi.trans_le h.1)
    simp [Φ, hnot, hxs i hi]
  have hxC : x ∈ 𝒞 := by by_contra hnot; exact hxNotErr (Or.inl ⟨hxs, hnot⟩)
  have hx'C : Φ x ∈ 𝒞 := by by_contra hnot; exact hxNotErr (Or.inr ⟨hxΦs, hnot⟩)
  let A : Set ℕ := {i : ℕ | x i = true}
  let A' : Set ℕ := {i : ℕ | Φ x i = true}
  have hx_false_on (i : ℕ) (hmi : m ≤ i) (himd : i < m + d) : x i = false := by
    have hlen : i < (s ++ List.replicate d false).length := by simp; omega
    have hi_eq := (mem_wordCylinder_iff.mp hxU) i hlen
    rw [List.getElem_append_right (by omega)] at hi_eq
    simpa using hi_eq
  have hsub : A ⊆ A' := by
    intro i hiA
    simp only [A', mem_ofPred_eq, Φ, flipIntervalHomeomorph_apply]
    by_cases h : m ≤ i ∧ i < m + d
    · have hfalse := hx_false_on i h.1 h.2
      rw [hiA] at hfalse
      exact (Bool.false_ne_true hfalse.symm).elim
    · simp only [h, ↓reduceIte]
      exact hiA
  have hsdiff_eq : A' \ A = (Finset.Ico m (m + d) : Set ℕ) := by
    ext i
    simp only [Set.mem_sdiff, A, A', mem_ofPred_eq, Finset.mem_coe, Finset.mem_Ico,
      Φ, flipIntervalHomeomorph_apply]
    by_cases h : m ≤ i ∧ i < m + d
    · simp [h, hx_false_on i h.1 h.2]
    · simp [h]
  refine ⟨A, A', by simpa [A] using hxC, by simpa [A'] using hx'C, hsub, ?_, ?_⟩
  · rw [hsdiff_eq]; exact (Finset.Ico m (m + d)).finite_toSet
  · rw [hsdiff_eq, Set.ncard_coe_finset, Nat.card_Ico]; omega

/-- An **alternating tail block partition** (`Descriptive.CantorTailPartition 𝒞`) starting at
`cutoff` for `𝒞 ⊆ ℕ → Bool`: `evenSupport` and `oddSupport` partition `{k : ℕ | cutoff ≤ k}`,
`baseForEven ⊆ {k < cutoff} ∪ oddSupport`, `baseForOdd ⊆ {k < cutoff} ∪ evenSupport`,
`cantorOfSet (baseForEven ∪ S) ∈ 𝒞` for `S ⊆ evenSupport`, and `cantorOfSet (baseForOdd ∪ T) ∈ 𝒞`
for `T ⊆ oddSupport`. -/
@[ext]
structure CantorTailPartition (𝒞 : Set (ℕ → Bool)) where
  /-- Initial coordinate cutoff `m : ℕ` below which the cylinder prefix is fixed. -/
  cutoff : ℕ
  /-- Union of even tail blocks in `{k : ℕ | cutoff ≤ k}`. -/
  evenSupport : Set ℕ
  /-- Union of odd tail blocks in `{k : ℕ | cutoff ≤ k}`. -/
  oddSupport : Set ℕ
  /-- Fixed base subset contained in `{k < cutoff} ∪ oddSupport` for subsets of `evenSupport`. -/
  baseForEven : Set ℕ
  /-- Fixed base subset contained in `{k < cutoff} ∪ evenSupport` for subsets of `oddSupport`. -/
  baseForOdd : Set ℕ
  /-- Disjointness of the even and odd tail block supports. -/
  disjoint_supports : Disjoint evenSupport oddSupport
  /-- The even and odd tail supports partition `{k : ℕ | cutoff ≤ k}`. -/
  union_supports : evenSupport ∪ oddSupport = {k : ℕ | cutoff ≤ k}
  /-- Containment of `baseForEven` in `{k < cutoff} ∪ oddSupport`. -/
  baseForEven_subset : baseForEven ⊆ {k : ℕ | k < cutoff} ∪ oddSupport
  /-- Containment of `baseForOdd` in `{k < cutoff} ∪ evenSupport`. -/
  baseForOdd_subset : baseForOdd ⊆ {k : ℕ | k < cutoff} ∪ evenSupport
  /-- Every `S ⊆ evenSupport` produces `cantorOfSet (baseForEven ∪ S) ∈ 𝒞`. -/
  mem_of_subset_evenSupport : ∀ ⦃S : Set ℕ⦄, S ⊆ evenSupport → cantorOfSet (baseForEven ∪ S) ∈ 𝒞
  /-- Every `T ⊆ oddSupport` produces `cantorOfSet (baseForOdd ∪ T) ∈ 𝒞`. -/
  mem_of_subset_oddSupport : ∀ ⦃T : Set ℕ⦄, T ⊆ oddSupport → cantorOfSet (baseForOdd ∪ T) ∈ 𝒞

/-- `p.baseForEven` is disjoint from `p.evenSupport`. -/
lemma CantorTailPartition.disjoint_baseForEven {𝒞 : Set (ℕ → Bool)}
    (p : CantorTailPartition 𝒞) : Disjoint p.baseForEven p.evenSupport := by
  rw [Set.disjoint_left]
  intro k hkB hkE
  have hge : p.cutoff ≤ k := (p.union_supports ▸ Or.inl hkE : k ∈ {j : ℕ | p.cutoff ≤ j})
  exact (p.baseForEven_subset hkB).elim (fun hlt ↦ (not_lt_of_ge hge hlt).elim)
    (Set.disjoint_left.mp p.disjoint_supports hkE)

/-- `p.baseForOdd` is disjoint from `p.oddSupport`. -/
lemma CantorTailPartition.disjoint_baseForOdd {𝒞 : Set (ℕ → Bool)}
    (p : CantorTailPartition 𝒞) : Disjoint p.baseForOdd p.oddSupport := by
  rw [Set.disjoint_left]
  intro k hkB hkO
  have hge : p.cutoff ≤ k := (p.union_supports ▸ Or.inr hkO : k ∈ {j : ℕ | p.cutoff ≤ j})
  exact (p.baseForOdd_subset hkB).elim (fun hlt ↦ (not_lt_of_ge hge hlt).elim)
    fun hkE ↦ Set.disjoint_left.mp p.disjoint_supports hkE hkO

/-- Pushforward of an alternating tail block partition along `𝒞 ⊆ 𝒟`. -/
@[expose] def CantorTailPartition.mono {𝒞 𝒟 : Set (ℕ → Bool)} (hsub : 𝒞 ⊆ 𝒟)
    (p : CantorTailPartition 𝒞) : CantorTailPartition 𝒟 :=
  { p with
    mem_of_subset_evenSupport := fun _ hS ↦ hsub (p.mem_of_subset_evenSupport hS)
    mem_of_subset_oddSupport := fun _ hT ↦ hsub (p.mem_of_subset_oddSupport hT) }

/-- Pushforward preserves `cutoff`. -/
@[simp, grind =] lemma CantorTailPartition.mono_cutoff {𝒞 𝒟 : Set (ℕ → Bool)} (h : 𝒞 ⊆ 𝒟)
    (p : CantorTailPartition 𝒞) : (p.mono h).cutoff = p.cutoff := rfl

/-- Pushforward preserves `evenSupport`. -/
@[simp, grind =] lemma CantorTailPartition.mono_evenSupport {𝒞 𝒟 : Set (ℕ → Bool)} (h : 𝒞 ⊆ 𝒟)
    (p : CantorTailPartition 𝒞) : (p.mono h).evenSupport = p.evenSupport := rfl

/-- Pushforward preserves `oddSupport`. -/
@[simp, grind =] lemma CantorTailPartition.mono_oddSupport {𝒞 𝒟 : Set (ℕ → Bool)} (h : 𝒞 ⊆ 𝒟)
    (p : CantorTailPartition 𝒞) : (p.mono h).oddSupport = p.oddSupport := rfl

/-- Pushforward preserves `baseForEven`. -/
@[simp, grind =] lemma CantorTailPartition.mono_baseForEven {𝒞 𝒟 : Set (ℕ → Bool)} (h : 𝒞 ⊆ 𝒟)
    (p : CantorTailPartition 𝒞) : (p.mono h).baseForEven = p.baseForEven := rfl

/-- Pushforward preserves `baseForOdd`. -/
@[simp, grind =] lemma CantorTailPartition.mono_baseForOdd {𝒞 𝒟 : Set (ℕ → Bool)} (h : 𝒞 ⊆ 𝒟)
    (p : CantorTailPartition 𝒞) : (p.mono h).baseForOdd = p.baseForOdd := rfl

private lemma exists_uniform_word_for_all_prefixes (n : ℕ) {V : Set (ℕ → Bool)}
    (hVo : IsOpen V) (hVd : Dense V) :
    ∃ w : List Bool, 0 < w.length ∧ ∀ p : List Bool, p.length = n → wordCylinder (p ++ w) ⊆ V := by
  let prefs : List (Fin n → Bool) := Finset.univ.toList
  have hfold : ∀ l : List (Fin n → Bool),
      ∃ w : List Bool, 0 < w.length ∧ ∀ σ ∈ l, wordCylinder (List.ofFn σ ++ w) ⊆ V := by
    intro l
    induction l with
    | nil => exact ⟨[false], by simp, by simp⟩
    | cons σ tl ih =>
      rcases ih with ⟨w₀, hw₀_pos, htl⟩
      let c₀ := wordCylinder (List.ofFn σ ++ w₀)
      rcases hVd.inter_open_nonempty c₀ (isOpen_wordCylinder (List.ofFn σ ++ w₀))
        (wordCylinder_nonempty _) with ⟨x, hxc₀, hxV⟩
      obtain ⟨L, hL⟩ := exists_wordCylinder_seqPrefix_subset hVo hxV
      let m := n + w₀.length
      let L' := max L (m + 1)
      have hmL' : m < L' := Nat.lt_of_succ_le (le_max_right _ _)
      let ext : List Bool := (seqPrefix x L').drop m
      have hlen_c₀ : (List.ofFn σ ++ w₀).length = m := by simp [m]
      have hpref_x : seqPrefix x m = List.ofFn σ ++ w₀ := by
        have h := mem_wordCylinder_iff_seqPrefix_eq.mp hxc₀
        rwa [hlen_c₀] at h
      have hcomb : List.ofFn σ ++ (w₀ ++ ext) = seqPrefix x L' := by
        rw [← List.append_assoc]
        have htake : (seqPrefix x L').take m = List.ofFn σ ++ w₀ := by
          rw [take_seqPrefix, Nat.min_eq_left hmL'.le, hpref_x]
        simpa [ext, htake] using List.take_append_drop m (seqPrefix x L')
      refine ⟨w₀ ++ ext, by simp; omega, fun τ hτ ↦ ?_⟩
      rcases List.mem_cons.mp hτ with rfl | hmem
      · rw [hcomb]
        exact (seqPrefix_prefix_of_le x (le_max_left _ _)).wordCylinder_subset.trans hL
      · have hp : List.ofFn τ ++ w₀ <+: List.ofFn τ ++ (w₀ ++ ext) := ⟨ext, by simp⟩
        exact hp.wordCylinder_subset.trans (htl τ hmem)
  obtain ⟨w, hw_pos, hall⟩ := hfold prefs
  refine ⟨w, hw_pos, fun p hp ↦ ?_⟩
  let σ : Fin n → Bool := fun i ↦ p[i.1]'(hp ▸ i.2)
  have hofFn : List.ofFn σ = p := List.ext_getElem (by simp [hp]) fun i _ _ ↦ by simp [σ]
  rw [← hofFn]
  exact hall σ (Finset.mem_toList.mpr (Finset.mem_univ _))

private lemma cantorOfSet_mem_wordCylinder_inter_iInter_of_block
    (s : List Bool) {V : ℕ → Set (ℕ → Bool)} (hV_anti : Antitone V)
    {nSeq : ℕ → ℕ} {wSeq : ℕ → List Bool} (hn_zero : nSeq 0 = s.length)
    (hn_succ : ∀ k : ℕ, nSeq (k + 1) = nSeq k + (wSeq k).length) (hn_mono : Monotone nSeq)
    (hw_cyl : ∀ (k : ℕ) (p : List Bool), p.length = nSeq k → wordCylinder (p ++ wSeq k) ⊆ V k)
    {W X : Set ℕ} (hW_ge : ∀ i ∈ W, s.length ≤ i) (hX_ge : ∀ i ∈ X, s.length ≤ i)
    (idx : ℕ → ℕ) (hidx_ge : ∀ k : ℕ, k ≤ idx k)
    (hX_disj : ∀ k i : ℕ, nSeq (idx k) ≤ i → i < nSeq (idx k + 1) → i ∉ X)
    (hW_iff : ∀ (k i : ℕ) (hi : nSeq (idx k) ≤ i ∧ i < nSeq (idx k + 1)),
      i ∈ W ↔ (wSeq (idx k))[i - nSeq (idx k)]'(by have := hn_succ (idx k); omega) = true) :
    cantorOfSet ({i : ℕ | ∃ hi : i < s.length, s[i]'hi = true} ∪ W ∪ X) ∈
      wordCylinder s ∩ ⋂ k : ℕ, V k := by
  refine ⟨?_, mem_iInter.mpr fun k ↦ ?_⟩
  · rw [mem_wordCylinder_iff]
    intro i hi
    cases hsi : s[i]
    · rw [cantorOfSet_eq_false_iff]
      rintro ((⟨_, htrue⟩ | hw) | hx)
      · rw [hsi] at htrue; exact Bool.false_ne_true htrue
      · exact absurd (hW_ge i hw) (not_le.mpr hi)
      · exact absurd (hX_ge i hx) (not_le.mpr hi)
    · rw [cantorOfSet_eq_true_iff]
      exact Or.inl (Or.inl ⟨hi, hsi⟩)
  · refine hV_anti (hidx_ge k) ?_
    let r := idx k
    let z := cantorOfSet ({i : ℕ | ∃ hi : i < s.length, s[i]'hi = true} ∪ W ∪ X)
    let p := seqPrefix z (nSeq r)
    have hseq : seqPrefix z (nSeq (r + 1)) = p ++ wSeq r := by
      apply List.ext_getElem (by simp [p, hn_succ])
      intro i hi1 hi2
      rw [getElem_seqPrefix, List.getElem_append]
      split_ifs with hir
      · simp [p]
      · have hger : nSeq r ≤ i := by simpa [p] using not_lt.mp hir
        have hilt : i < nSeq (r + 1) := by simpa using hi1
        have hi_ge_m : s.length ≤ i := (hn_zero ▸ hn_mono (Nat.zero_le r)).trans hger
        have hi_not_P₀ : i ∉ {j : ℕ | ∃ hj : j < s.length, s[j]'hj = true} :=
          fun ⟨hlt, _⟩ ↦ absurd hlt (not_lt.mpr hi_ge_m)
        have hW_eq := hW_iff k i ⟨hger, hilt⟩
        have hp_len : p.length = nSeq r := length_seqPrefix z (nSeq r)
        simp only [hp_len]
        dsimp only [z]
        cases hwi : (wSeq r)[i - nSeq r]'(by have := hn_succ r; omega)
        · rw [cantorOfSet_eq_false_iff]
          rintro ((hp₀ | hw) | hx)
          · exact hi_not_P₀ hp₀
          · exact Bool.false_ne_true (hwi ▸ hW_eq.mp hw)
          · exact hX_disj k i hger hilt hx
        · rw [cantorOfSet_eq_true_iff]
          exact Or.inl (Or.inr (hW_eq.mpr hwi))
    have hzcyl : z ∈ wordCylinder (p ++ wSeq r) := by
      rw [mem_wordCylinder_iff_seqPrefix_eq]
      simpa [p, ← hn_succ] using hseq
    exact hw_cyl r p (length_seqPrefix z (nSeq r)) hzcyl

/-- **Comeager Cantor block-partition theorem**: every Baire-measurable non-meager subset
`𝒞 ⊆ ℕ → Bool` admits an alternating tail block partition `Descriptive.CantorTailPartition 𝒞`. -/
theorem _root_.BaireMeasurableSet.nonempty_cantorTailPartition_of_not_isMeagre
    {𝒞 : Set (ℕ → Bool)} (hBaire : BaireMeasurableSet 𝒞) (hNotMeagre : ¬ IsMeagre 𝒞) :
    Nonempty (CantorTailPartition 𝒞) := by
  -- Step 1: Obtain `wordCylinder s` and antitone dense open `V` with `wordCylinder s ∩ ⋂ V ⊆ 𝒞`,
  -- then recursively choose uniform extension words `wSeq k` inside `V k`.
  obtain ⟨s, V, _, hV_open, hV_dense, hV_anti, hsubC⟩ :=
    exists_wordCylinder_and_antitone_dense_open_subset hBaire hNotMeagre
  let m : ℕ := s.length
  let stepW : ∀ k n_k : ℕ, {w : List Bool //
      0 < w.length ∧ ∀ p : List Bool, p.length = n_k → wordCylinder (p ++ w) ⊆ V k} :=
    fun k n_k ↦
      let hex := exists_uniform_word_for_all_prefixes n_k (hV_open k) (hV_dense k)
      ⟨hex.choose, hex.choose_spec⟩
  let nSeq : ℕ → ℕ := fun k ↦ Nat.rec m (fun j nj ↦ nj + (stepW j nj).1.length) k
  let wSeq : ℕ → List Bool := fun k ↦ (stepW k (nSeq k)).1
  have hn_zero : nSeq 0 = m := rfl
  have hn_succ : ∀ k : ℕ, nSeq (k + 1) = nSeq k + (wSeq k).length := fun _ ↦ rfl
  have hw_pos : ∀ k : ℕ, 0 < (wSeq k).length := fun k ↦ (stepW k (nSeq k)).2.1
  have hw_cyl (k : ℕ) (p : List Bool) (hp : p.length = nSeq k) :
      wordCylinder (p ++ wSeq k) ⊆ V k := (stepW k (nSeq k)).2.2 p hp
  have hn_strictMono : StrictMono nSeq := strictMono_nat_of_lt_succ fun k ↦ by
    rw [hn_succ]; exact Nat.lt_add_of_pos_right (hw_pos k)
  have hn_ge_add (k : ℕ) : m + k ≤ nSeq k := by
    induction k with
    | zero => simp [hn_zero]
    | succ k ih =>
      have hlt : nSeq k < nSeq (k + 1) := hn_strictMono (Nat.lt_succ_self k)
      omega
  -- Step 2: Partition `[m, ∞)` into even/odd intervals `I k = [nSeq k, nSeq (k + 1))` and
  -- verify disjointness, coverage, and base/support containments.
  let I : ℕ → Set ℕ := fun k ↦ {i : ℕ | nSeq k ≤ i ∧ i < nSeq (k + 1)}
  have hI_disj {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) : Disjoint (I k₁) (I k₂) := by
    rw [Set.disjoint_left]
    intro i hi1 hi2
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact absurd (hi1.2.trans_le ((hn_strictMono.monotone (Nat.succ_le_of_lt hlt)).trans hi2.1))
        (lt_irrefl i)
    · exact hne rfl
    · exact absurd (hi2.2.trans_le ((hn_strictMono.monotone (Nat.succ_le_of_lt hgt)).trans hi1.1))
        (lt_irrefl i)
  let C_even : Set ℕ := ⋃ j : ℕ, I (2 * j)
  let C_odd : Set ℕ := ⋃ j : ℕ, I (2 * j + 1)
  let blockTrue : ℕ → Set ℕ := fun k ↦ {i : ℕ | ∃ hi : nSeq k ≤ i ∧ i < nSeq (k + 1),
    (wSeq k)[i - nSeq k]'(by have := hn_succ k; omega) = true}
  have hblockTrue_sub : ∀ k : ℕ, blockTrue k ⊆ I k := fun _ _ ⟨hi, _⟩ ↦ hi
  let P₀ : Set ℕ := {i : ℕ | ∃ hi : i < m, s[i]'hi = true}
  let W_even : Set ℕ := ⋃ j : ℕ, blockTrue (2 * j)
  let W_odd : Set ℕ := ⋃ j : ℕ, blockTrue (2 * j + 1)
  have hDisjEO : Disjoint C_even C_odd := by
    rw [Set.disjoint_left]
    rintro i ⟨_, ⟨j₁, rfl⟩, hi₁⟩ ⟨_, ⟨j₂, rfl⟩, hi₂⟩
    exact Set.disjoint_left.mp (hI_disj (by omega : 2 * j₁ ≠ 2 * j₂ + 1)) hi₁ hi₂
  have hUnionEO : C_even ∪ C_odd = {i : ℕ | m ≤ i} := by
    ext i
    simp only [C_even, C_odd, mem_union, mem_iUnion, I, mem_ofPred_eq]
    refine ⟨?_, fun hmi ↦ ?_⟩
    · rintro (⟨j, h1, _⟩ | ⟨j, h1, _⟩)
      · exact (hn_zero ▸ hn_strictMono.monotone (Nat.zero_le (2 * j))).trans h1
      · exact (hn_zero ▸ hn_strictMono.monotone (Nat.zero_le (2 * j + 1))).trans h1
    · have hloc : ∀ K : ℕ, i < nSeq K → ∃ k : ℕ, nSeq k ≤ i ∧ i < nSeq (k + 1) := by
        intro K
        induction K with
        | zero => intro hi0; rw [hn_zero] at hi0; omega
        | succ K ih => exact fun hiK ↦ (lt_or_ge i (nSeq K)).elim ih fun hge ↦ ⟨K, hge, hiK⟩
      obtain ⟨k, hik⟩ := hloc (i - m + 1) (by have := hn_ge_add (i - m + 1); omega)
      exact (Nat.even_or_odd' k).elim fun j hj ↦ hj.elim (fun h ↦ Or.inl ⟨j, h ▸ hik⟩)
        fun h ↦ Or.inr ⟨j, h ▸ hik⟩
  have hWeven_sub : W_even ⊆ C_even := iUnion_mono fun j ↦ hblockTrue_sub (2 * j)
  have hWodd_sub : W_odd ⊆ C_odd := iUnion_mono fun j ↦ hblockTrue_sub (2 * j + 1)
  -- Step 3: Assemble the partition; membership for `S ⊆ C_even` and `T ⊆ C_odd` follows from
  -- the opposite-parity uniform words `wSeq (2*k + 1)` and `wSeq (2*k)`.
  refine ⟨{
    cutoff := m, evenSupport := C_even, oddSupport := C_odd
    baseForEven := P₀ ∪ W_odd, baseForOdd := P₀ ∪ W_even
    disjoint_supports := hDisjEO, union_supports := hUnionEO
    baseForEven_subset := union_subset_union (fun _ ⟨hi, _⟩ ↦ hi) hWodd_sub
    baseForOdd_subset := union_subset_union (fun _ ⟨hi, _⟩ ↦ hi) hWeven_sub
    mem_of_subset_evenSupport := fun S hS ↦ hsubC
      (cantorOfSet_mem_wordCylinder_inter_iInter_of_block s hV_anti hn_zero hn_succ
        hn_strictMono.monotone hw_cyl
        (fun i hi ↦ (hUnionEO ▸ Or.inr (hWodd_sub hi) : i ∈ {r : ℕ | m ≤ r}))
        (fun i hi ↦ (hUnionEO ▸ Or.inl (hS hi) : i ∈ {r : ℕ | m ≤ r}))
        (fun k ↦ 2 * k + 1) (fun _ ↦ by omega)
        (fun k i h1 h2 hs ↦ Set.disjoint_left.mp hDisjEO (hS hs) (mem_iUnion.mpr ⟨k, h1, h2⟩))
        (fun k i hi ↦ ⟨fun hw ↦ by
          rcases mem_iUnion.mp hw with ⟨j, hi_j, hw_j⟩
          have hkj : j = k := by
            by_contra hne
            exact Set.disjoint_left.mp (hI_disj (by omega : 2 * j + 1 ≠ 2 * k + 1)) hi_j hi
          subst hkj
          exact hw_j, fun hwi ↦ mem_iUnion.mpr ⟨k, hi, hwi⟩⟩))
    mem_of_subset_oddSupport := fun T hT ↦ hsubC
      (cantorOfSet_mem_wordCylinder_inter_iInter_of_block s hV_anti hn_zero hn_succ
        hn_strictMono.monotone hw_cyl
        (fun i hi ↦ (hUnionEO ▸ Or.inl (hWeven_sub hi) : i ∈ {r : ℕ | m ≤ r}))
        (fun i hi ↦ (hUnionEO ▸ Or.inr (hT hi) : i ∈ {r : ℕ | m ≤ r}))
        (fun k ↦ 2 * k) (fun _ ↦ by omega)
        (fun k i h1 h2 ht ↦ Set.disjoint_right.mp hDisjEO (hT ht) (mem_iUnion.mpr ⟨k, h1, h2⟩))
        (fun k i hi ↦ ⟨fun hw ↦ by
          rcases mem_iUnion.mp hw with ⟨j, hi_j, hw_j⟩
          have hkj : j = k := by
            by_contra hne
            exact Set.disjoint_left.mp (hI_disj (by omega : 2 * j ≠ 2 * k)) hi_j hi
          subst hkj
          exact hw_j, fun hwi ↦ mem_iUnion.mpr ⟨k, hi, hwi⟩⟩)) }⟩

/-- **Rosendal's analytic non-$E_0$-reducibility partition dichotomy** (relational form). -/
theorem exists_equivClass_partition_of_analyticSet_not_borelReducible
    {E : (ℕ → Bool) → (ℕ → Bool) → Prop}
    (hAn : AnalyticSet {q : (ℕ → Bool) × (ℕ → Bool) | E q.1 q.2})
    (hE0' : ∀ x y : ℕ → Bool, CardEventualEqRel x y → E x y)
    (hNotRed : ¬ ∃ f : (ℕ → Bool) → (ℕ → Bool),
      Measurable f ∧ ∀ α β : ℕ → Bool, TauCeti.eZero α β ↔ E (f α) (f β)) :
    ∃ x₀ : ℕ → Bool, BaireMeasurableSet {y : ℕ → Bool | E x₀ y} ∧
      ¬ IsMeagre {y : ℕ → Bool | E x₀ y} ∧
      (∀ d : ℕ, ∃ A A' : Set ℕ, E x₀ (cantorOfSet A) ∧ E x₀ (cantorOfSet A') ∧
        A ⊆ A' ∧ (A' \ A).Finite ∧ (A' \ A).ncard = d) ∧
      Nonempty (CantorTailPartition {y : ℕ → Bool | E x₀ y}) := by
  have hNotMeagreE : ¬ IsMeagre {q : (ℕ → Bool) × (ℕ → Bool) | E q.1 q.2} := fun hm ↦ by
    obtain ⟨f, hf_cont, hf_red⟩ := exists_continuous_borelReduction_eZero_of_isMeagre_rel hm hE0'
    exact hNotRed ⟨f, hf_cont.measurable, hf_red⟩
  obtain ⟨x₀, hBaire, hNotMeagre⟩ := hAn.exists_not_isMeagre_fiber_of_not_isMeagre hNotMeagreE
  exact ⟨x₀, hBaire, hNotMeagre,
    fun d ↦ hBaire.exists_subset_finite_ncard_sdiff_of_not_isMeagre hNotMeagre d,
    hBaire.nonempty_cantorTailPartition_of_not_isMeagre hNotMeagre⟩

end Descriptive

namespace Setoid

/-- **Rosendal's analytic non-$E_0$-reducibility partition dichotomy** (`Setoid` form, descriptive
core of Ferenczi–Rosendal's Square Theorem): if `E : Setoid (ℕ → Bool)` has analytic graph,
satisfies `Descriptive.cardEventualEqSetoid ≤ E`, and `¬ TauCeti.eZero.BorelReducible E`, then
there exists `x₀ : ℕ → Bool` whose equivalence class `{y : ℕ → Bool | E x₀ y}` is Baire-measurable
and non-meager, contains nested pairs `A ⊆ A'` of every finite difference `(A' \ A).ncard = d`, and
admits a `Descriptive.CantorTailPartition`. -/
theorem exists_equivClass_partition_of_analyticSet_not_borelReducible_eZero
    {E : Setoid (ℕ → Bool)}
    (hAn : AnalyticSet {q : (ℕ → Bool) × (ℕ → Bool) | E q.1 q.2})
    (hle : Descriptive.cardEventualEqSetoid ≤ E)
    (hNotRed : ¬ TauCeti.eZero.BorelReducible E) :
    ∃ x₀ : ℕ → Bool, BaireMeasurableSet {y : ℕ → Bool | E x₀ y} ∧
      ¬ IsMeagre {y : ℕ → Bool | E x₀ y} ∧
      (∀ d : ℕ, ∃ A A' : Set ℕ, E x₀ (Descriptive.cantorOfSet A) ∧
        E x₀ (Descriptive.cantorOfSet A') ∧ A ⊆ A' ∧ (A' \ A).Finite ∧ (A' \ A).ncard = d) ∧
      Nonempty (Descriptive.CantorTailPartition {y : ℕ → Bool | E x₀ y}) :=
  Descriptive.exists_equivClass_partition_of_analyticSet_not_borelReducible hAn (fun _ _ h ↦ hle h)
    fun ⟨f, hf_meas, hf_red⟩ ↦ hNotRed (borelReducible_iff.mpr ⟨f, hf_meas, hf_red⟩)

end Setoid

namespace Descriptive

/-! ### Witnesses and Strict Borel-Reducibility Corollaries -/

/-- Canonical alternating tail block partition on `{x : ℕ → Bool | x 0 = true}`. -/
def clopenZeroTailPartition : CantorTailPartition {x : ℕ → Bool | x 0 = true} where
  cutoff := 1
  evenSupport := {k | 1 ≤ k ∧ Even k}
  oddSupport := {k | 1 ≤ k ∧ Odd k}
  baseForEven := {0}
  baseForOdd := {0}
  disjoint_supports := disjoint_left.mpr fun _ ⟨_, he⟩ ⟨_, ho⟩ ↦ (Nat.not_odd_iff_even.mpr he) ho
  union_supports := Set.ext fun k ↦ ⟨fun h ↦ h.elim And.left And.left,
    fun hk ↦ (Nat.even_or_odd k).imp (fun he ↦ ⟨hk, he⟩) fun ho ↦ ⟨hk, ho⟩⟩
  baseForEven_subset _ hk := Or.inl (by simp [mem_singleton_iff.mp hk])
  baseForOdd_subset _ hk := Or.inl (by simp [mem_singleton_iff.mp hk])
  mem_of_subset_evenSupport _ _ := by simp
  mem_of_subset_oddSupport _ _ := by simp

/-- Positive `[Nontrivial]` witness for `Descriptive.CantorTailPartition`. -/
lemma exists_nontrivial_cantorTailPartition :
    ∃ 𝒞 : Set (ℕ → Bool), 𝒞.Nonempty ∧ 𝒞 ≠ univ ∧ Nonempty (CantorTailPartition 𝒞) := by
  refine ⟨{x | x 0 = true}, ⟨fun _ ↦ true, rfl⟩, ?_, ⟨clopenZeroTailPartition⟩⟩
  intro h
  have hfalse : (fun _ : ℕ ↦ false) ∈ {x : ℕ → Bool | x 0 = true} := h ▸ mem_univ _
  exact Bool.false_ne_true hfalse

/-- Negative witness for `Descriptive.CantorTailPartition`: `∅` admits no tail block partition. -/
lemma isEmpty_cantorTailPartition_empty : IsEmpty (CantorTailPartition ∅) :=
  ⟨fun p ↦ p.mem_of_subset_evenSupport (empty_subset _)⟩

/-- `TauCeti.eZero` is Borel reducible to `Descriptive.cardEventualEqSetoid` ($\mathbf{E}_0'$). -/
theorem borelReducible_eZero_cardEventualEqSetoid :
    TauCeti.eZero.BorelReducible cardEventualEqSetoid :=
  Setoid.borelReducible_eZero_of_isMeagre isMeagre_cardEventualEqSetoid le_rfl

/-- `Descriptive.cardEventualEqSetoid` is not smooth (`¬ cardEventualEqSetoid.IsSmooth`). -/
theorem not_isSmooth_cardEventualEqSetoid : ¬ cardEventualEqSetoid.IsSmooth :=
  TauCeti.not_isSmooth_of_borelReducible_eZero borelReducible_eZero_cardEventualEqSetoid

/-- Positive `[Nontrivial]` witness for Rosendal's meager $E_0$-reducibility theorem:
`Descriptive.cardEventualEqSetoid` is a countable Borel meager equivalence relation strictly finer
than `TauCeti.eZero` to which `TauCeti.eZero` Borel reduces. -/
theorem exists_nontrivial_meager_eZero_bireducible :
    ∃ E : Setoid (ℕ → Bool), E.IsCountableBorel ∧
      IsMeagre {p : (ℕ → Bool) × (ℕ → Bool) | E p.1 p.2} ∧
      E < TauCeti.eZero ∧ TauCeti.eZero.BorelReducible E := by
  refine ⟨cardEventualEqSetoid, isCountableBorel_cardEventualEqSetoid,
    isMeagre_cardEventualEqSetoid, lt_of_le_not_ge cardEventualEqSetoid_le_eZero ?_,
    borelReducible_eZero_cardEventualEqSetoid⟩
  intro hge
  have he0 : TauCeti.eZero (cantorOfSet ∅) (cantorOfSet {0}) :=
    TauCeti.eZero_iff.mpr <| (eventually_gt_atTop 0).mono fun i hi ↦ by
      have hi0 : i ∉ ({0} : Set ℕ) := by simp; omega
      rw [(cantorOfSet_eq_false_iff ∅ i).mpr (notMem_empty i),
        (cantorOfSet_eq_false_iff {0} i).mpr hi0]
  rcases cardEventualEqSetoid_rel.mp (hge he0) with ⟨n, hcard, _⟩
  have hempty : ((Finset.Iic n).filter fun i ↦ cantorOfSet ∅ i = true) = ∅ := by ext i; simp
  have hsingle : ((Finset.Iic n).filter fun i ↦ cantorOfSet {0} i = true) = {0} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_Iic, cantorOfSet_eq_true_iff,
      mem_singleton_iff, Finset.mem_singleton]; omega
  rw [hempty, hsingle] at hcard; exact absurd hcard (by simp)

/-- Positive `[Nontrivial]` witness for Rosendal's analytic non-$E_0$-reducibility dichotomy using
`⊤ : Setoid (ℕ → Bool)`. -/
theorem exists_nontrivial_analytic_not_borelReducible_eZero :
    ∃ E : Setoid (ℕ → Bool), AnalyticSet {q : (ℕ → Bool) × (ℕ → Bool) | E q.1 q.2} ∧
      cardEventualEqSetoid ≤ E ∧ ¬ TauCeti.eZero.BorelReducible E ∧
      ∃ x₀ : ℕ → Bool, Nonempty (CantorTailPartition {y : ℕ → Bool | E x₀ y}) := by
  have : PolishSpace Bool := inferInstance
  have hUniv : MeasurableSet (univ : Set ((ℕ → Bool) × (ℕ → Bool))) := MeasurableSet.univ
  have hAn : AnalyticSet {q : (ℕ → Bool) × (ℕ → Bool) | (⊤ : Setoid (ℕ → Bool)) q.1 q.2} := by
    simpa using hUniv.analyticSet
  have hSmooth : (⊤ : Setoid (ℕ → Bool)).IsSmooth :=
    Setoid.isSmooth_iff.mpr ⟨fun _ _ ↦ false, measurable_const, fun _ _ ↦ by simp⟩
  have hNotRed : ¬ TauCeti.eZero.BorelReducible (⊤ : Setoid (ℕ → Bool)) :=
    fun h ↦ TauCeti.not_isSmooth_of_borelReducible_eZero h hSmooth
  obtain ⟨x₀, _, _, _, hPart⟩ :=
    Setoid.exists_equivClass_partition_of_analyticSet_not_borelReducible_eZero hAn le_top hNotRed
  exact ⟨⊤, hAn, le_top, hNotRed, x₀, hPart⟩

end Descriptive
