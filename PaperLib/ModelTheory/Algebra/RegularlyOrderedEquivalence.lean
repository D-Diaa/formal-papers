/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Algebra.RegularlyOrderedGroup
public import PaperLib.ModelTheory.Saturation.Basic

import PaperLib.ModelTheory.Saturation.KappaSaturatedExtension
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Monoid.Submonoid

/-!
# Robinson–Zakon Elementary Equivalence Theorem for Regularly Ordered Abelian Groups

This module completes the Robinson–Zakon (1960) classification of elementary equivalence for
regularly ordered abelian groups in `FirstOrder.Language.orderedGroupLanguage` under standard
Lean axioms, together with concrete witnesses on `ℤ`, `ℚ`, and additive subgroups of `ℚ`.

## Main definitions

* `FirstOrder.Language.GoodTuplePair`: finite tuple pairs preserving nonnegativity and
  `n`-divisibility of all `ℤ`-linear combinations.

## Main results

* `FirstOrder.Language.isDiscretelyOrdered_iff_of_elementarilyEquivalent`,
  `FirstOrder.Language.isRegularlyDiscrete_iff_of_elementarilyEquivalent`,
  `FirstOrder.Language.isRegularlyDense_iff_of_elementarilyEquivalent`,
  `FirstOrder.Language.isRegularlyOrdered_iff_of_elementarilyEquivalent`: elementary transfer of
  discreteness and regularity predicates.
* `FirstOrder.Language.exists_goodTuplePair_snoc_of_isLambdaSaturated`: one-step back-and-forth
  extension of a `GoodTuplePair` into an $\aleph_1$-saturated regularly ordered abelian group.
* `FirstOrder.Language.elementarilyEquivalent_of_isRegularlyOrdered`,
  `FirstOrder.Language.elementarilyEquivalent_of_subsingleton`,
  `FirstOrder.Language.elementarilyEquivalent_iff_of_isRegularlyOrdered`: the Robinson–Zakon
  classification of elementary equivalence for regularly ordered abelian groups.
* `FirstOrder.Language.isRegularlyDiscrete_int`, `FirstOrder.Language.isRegularlyDense_rat`,
  `FirstOrder.Language.not_elementarilyEquivalent_int_rat`,
  `FirstOrder.Language.addSubgroup_rat_gpIndex_le`,
  `FirstOrder.Language.addSubgroup_rat_isRegularlyOrdered`: concrete regularity and separation
  witnesses on `ℤ`, `ℚ`, and additive subgroups of `ℚ`.

## References

* A. Robinson and E. Zakon, *Elementary properties of ordered abelian groups*, Trans. Amer. Math.
  Soc. **96** (1960), 222–236, `doi:10.1090/s0002-9947-1960-0114855-0`.
* W. Hodges, *Model Theory*, Encyclopedia of Mathematics and its Applications **42**, Cambridge
  University Press, 1993, ISBN 978-0-521-30442-9, `doi:10.1017/cbo9780511551574`.
* K. Tent and M. Ziegler, *A Course in Model Theory*, Lecture Notes in Logic **40**, Cambridge
  University Press, 2012, `doi:10.1017/cbo9781139015417`.
-/

public section

namespace FirstOrder.Language

open Cardinal FirstOrder

universe u v

/-! ### 1. Elementary Transfer and Saturated Ordered Extensions -/

section SaturatedTransfer

section ElementaryTransfer
attribute [local instance] orderedGroupStructure

/-- Elementary equivalence in `orderedGroupLanguage` preserves `IsDiscretelyOrdered`. -/
theorem isDiscretelyOrdered_iff_of_elementarilyEquivalent {G : Type u} {H : Type v}
    [AddCommGroup G] [LinearOrder G] [AddCommGroup H] [LinearOrder H]
    (hGH : G ≅[orderedGroupLanguage] H) :
    IsDiscretelyOrdered G ↔ IsDiscretelyOrdered H := by
  rw [← realize_discretelyOrderedSentence_iff G, ← realize_discretelyOrderedSentence_iff H]
  exact hGH.realize_sentence discretelyOrderedSentence

/-- Elementary equivalence in `orderedGroupLanguage` preserves `IsRegularlyDiscrete`. -/
theorem isRegularlyDiscrete_iff_of_elementarilyEquivalent {G : Type u} {H : Type v}
    [AddCommGroup G] [LinearOrder G] [AddCommGroup H] [LinearOrder H]
    (hGH : G ≅[orderedGroupLanguage] H) :
    IsRegularlyDiscrete G ↔ IsRegularlyDiscrete H := by
  simp only [isRegularlyDiscrete_iff]
  refine and_congr (isDiscretelyOrdered_iff_of_elementarilyEquivalent hGH) ?_
  exact forall₂_congr fun p _ ↦ by rw [gpIndex_eq_of_elementarilyEquivalent hGH p]

/-- Elementary equivalence in `orderedGroupLanguage` preserves `IsRegularlyDense`. -/
theorem isRegularlyDense_iff_of_elementarilyEquivalent {G : Type u} {H : Type v}
    [AddCommGroup G] [LinearOrder G] [AddCommGroup H] [LinearOrder H]
    (hGH : G ≅[orderedGroupLanguage] H) :
    IsRegularlyDense G ↔ IsRegularlyDense H := by
  rw [isRegularlyDense_iff, isRegularlyDense_iff]
  refine forall₂_congr fun n _ ↦ ?_
  rw [← realize_regularlyDenseSentence_iff G n, ← realize_regularlyDenseSentence_iff H n]
  exact hGH.realize_sentence (regularlyDenseSentence n)

/-- Elementary equivalence in `orderedGroupLanguage` preserves `IsRegularlyOrdered`. -/
theorem isRegularlyOrdered_iff_of_elementarilyEquivalent {G : Type u} {H : Type v}
    [AddCommGroup G] [LinearOrder G] [AddCommGroup H] [LinearOrder H]
    (hGH : G ≅[orderedGroupLanguage] H) :
    IsRegularlyOrdered G ↔ IsRegularlyOrdered H :=
  or_congr (isRegularlyDiscrete_iff_of_elementarilyEquivalent hGH)
    (isRegularlyDense_iff_of_elementarilyEquivalent hGH)

end ElementaryTransfer

private lemma elementaryEquiv_congr_structure {L : Language.{0, 0}} {M : Type u} {N : Type v}
    {sM₁ sM₂ : L.Structure M} {sN₁ sN₂ : L.Structure N} (hM : sM₁ = sM₂) (hN : sN₁ = sN₂)
    (h : @ElementarilyEquivalent L M N sM₁ sN₁) : @ElementarilyEquivalent L M N sM₂ sN₂ := by
  subst hM; subst hN; exact h

private lemma isLambdaSaturated_congr_structure {L : Language.{0, 0}} {M : Type u}
    {sM₁ sM₂ : L.Structure M} {lam : Cardinal.{u}} (hM : sM₁ = sM₂)
    (h : @Language.IsLambdaSaturated L M sM₁ lam) :
    @Language.IsLambdaSaturated L M sM₂ lam := by
  subst hM; exact h

/-- Every linearly ordered abelian group admits an $\aleph_1$-saturated elementary extension in
the same universe carrying extracted `AddCommGroup`, `LinearOrder`, and `IsOrderedAddMonoid`
instances whose `orderedGroupStructure` matches the saturated `orderedGroupLanguage.Structure`.
-/
private lemma exists_aleph1Saturated_orderedGroup_extension (G : Type u)
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] :
    ∃ (G' : Type u) (_ : AddCommGroup G') (_ : LinearOrder G') (_ : IsOrderedAddMonoid G'),
      @Language.IsLambdaSaturated orderedGroupLanguage G' (orderedGroupStructure G')
        (ℵ₁ : Cardinal.{u}) ∧
      @ElementarilyEquivalent orderedGroupLanguage G G'
        (orderedGroupStructure G) (orderedGroupStructure G') ∧
      (Nontrivial G → Nontrivial G') := by
  let _ : orderedGroupLanguage.Structure G := orderedGroupStructure G
  let G' : Type u := orderedGroupLanguage.KappaSaturatedExtension (ℵ₁ : Cardinal.{u}) G
  let e : G ↪ₑ[orderedGroupLanguage] G' :=
    orderedGroupLanguage.kappaSaturatedEmbedding (ℵ₁ : Cardinal.{u}) G
  have hmod : G' ⊨ orderedAbelianGroupTheory :=
    (e.theory_model_iff orderedAbelianGroupTheory).mp (model_orderedAbelianGroupTheory G)
  let acg : AddCommGroup G' := addCommGroupOfModel G'
  let lo : LinearOrder G' := linearOrderOfModel G'
  have hoam : @IsOrderedAddMonoid G' acg.toAddCommMonoid lo.toPreorder :=
    isOrderedAddMonoidOfModel G'
  have hstruc : @orderedGroupStructure G' acg.toZero acg.toNeg acg.toAdd lo.toLE =
      instStructureKappaSaturatedExtension orderedGroupLanguage (ℵ₁ : Cardinal.{u}) G :=
    orderedGroupStructure_eq_ofModel G'
  refine ⟨G', acg, lo, hoam, ?_, ?_, fun _ ↦ e.injective.nontrivial⟩
  · exact isLambdaSaturated_congr_structure hstruc.symm
      (orderedGroupLanguage.isLambdaSaturated_kappaSaturatedExtension (ℵ₁ : Cardinal.{u}) G)
  · exact elementaryEquiv_congr_structure rfl hstruc.symm e.elementarilyEquivalent

end SaturatedTransfer

/-! ### 2. `GoodTuplePair` and Algebraic Preservation Lemmas -/

section GoodTuplePairSection

/-- A pair of $k$-tuples `a : Fin k → G` and `b : Fin k → H` is a `GoodTuplePair` if they satisfy
identical nonnegativity predicates and identical $n$-divisibility predicates ($n > 0$) on all
$\mathbb{Z}$-linear combinations. -/
@[expose] def GoodTuplePair (G : Type u) (H : Type v)
    [AddCommGroup G] [LinearOrder G] [AddCommGroup H] [LinearOrder H]
    {k : ℕ} (a : Fin k → G) (b : Fin k → H) : Prop :=
  (∀ c : Fin k → ℤ, 0 ≤ ∑ i, c i • a i ↔ 0 ≤ ∑ i, c i • b i) ∧
  (∀ n : ℕ, 0 < n → ∀ c : Fin k → ℤ,
    (∃ u : G, n • u = ∑ i, c i • a i) ↔ (∃ v : H, n • v = ∑ i, c i • b i))

/-- Definitional equation unfolding `GoodTuplePair`. -/
lemma goodTuplePair_def (G : Type u) (H : Type v)
    [AddCommGroup G] [LinearOrder G] [AddCommGroup H] [LinearOrder H]
    {k : ℕ} (a : Fin k → G) (b : Fin k → H) :
    GoodTuplePair G H a b =
      ((∀ c : Fin k → ℤ, 0 ≤ ∑ i, c i • a i ↔ 0 ≤ ∑ i, c i • b i) ∧
      (∀ n : ℕ, 0 < n → ∀ c : Fin k → ℤ,
        (∃ u : G, n • u = ∑ i, c i • a i) ↔ (∃ v : H, n • v = ∑ i, c i • b i))) := rfl

/-- Characterization of `GoodTuplePair`. -/
theorem goodTuplePair_iff {G : Type u} {H : Type v}
    [AddCommGroup G] [LinearOrder G] [AddCommGroup H] [LinearOrder H]
    {k : ℕ} {a : Fin k → G} {b : Fin k → H} :
    GoodTuplePair G H a b ↔
      (∀ c : Fin k → ℤ, 0 ≤ ∑ i, c i • a i ↔ 0 ≤ ∑ i, c i • b i) ∧
      (∀ n : ℕ, 0 < n → ∀ c : Fin k → ℤ,
        (∃ u : G, n • u = ∑ i, c i • a i) ↔ (∃ v : H, n • v = ∑ i, c i • b i)) := Iff.rfl

/-- Symmetry of `GoodTuplePair`. -/
@[symm]
theorem GoodTuplePair.symm {G : Type u} {H : Type v}
    [AddCommGroup G] [LinearOrder G] [AddCommGroup H] [LinearOrder H]
    {k : ℕ} {a : Fin k → G} {b : Fin k → H} (hab : GoodTuplePair G H a b) :
    GoodTuplePair H G b a :=
  ⟨fun c ↦ (hab.1 c).symm, fun n hn c ↦ (hab.2 n hn c).symm⟩

/-- Any empty tuple pair forms a `GoodTuplePair`. -/
theorem goodTuplePair_finZero (G : Type u) (H : Type v)
    [AddCommGroup G] [LinearOrder G] [AddCommGroup H] [LinearOrder H]
    (a : Fin 0 → G) (b : Fin 0 → H) : GoodTuplePair G H a b := by
  refine ⟨fun _ ↦ by simp, fun n _ _ ↦ ?_⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty]
  exact ⟨fun _ ↦ ⟨0, by simp⟩, fun _ ↦ ⟨0, by simp⟩⟩

private lemma sum_comp_equiv {M : Type*} [AddCommGroup M] {k k' : ℕ} (v : Fin k → M)
    (e : Fin k' ≃ Fin k) (c : Fin k' → ℤ) :
    ∑ j : Fin k', c j • v (e j) = ∑ i : Fin k, c (e.symm i) • v i :=
  Fintype.sum_equiv e _ (fun i ↦ c (e.symm i) • v i) fun j ↦ by simp

/-- Reindexing a `GoodTuplePair` along an equivalence `Fin k' ≃ Fin k` preserves `GoodTuplePair`.
-/
theorem GoodTuplePair.comp_equiv {G : Type u} {H : Type v}
    [AddCommGroup G] [LinearOrder G] [AddCommGroup H] [LinearOrder H]
    {k k' : ℕ} {a : Fin k → G} {b : Fin k → H} (hab : GoodTuplePair G H a b)
    (e : Fin k' ≃ Fin k) : GoodTuplePair G H (a ∘ e) (b ∘ e) := by
  refine ⟨fun c ↦ ?_, fun n hn c ↦ ?_⟩
  · simp only [Function.comp_apply, sum_comp_equiv a e c, sum_comp_equiv b e c]; exact hab.1 _
  · simp only [Function.comp_apply, sum_comp_equiv a e c, sum_comp_equiv b e c]
    exact hab.2 n hn _

section TupleArithmetic
variable {G : Type u} {H : Type v}
  [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
  [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]
  {k : ℕ} {a : Fin k → G} {b : Fin k → H}

private lemma sum_neg_coeff {M : Type*} [AddCommGroup M] (v : Fin k → M) (c : Fin k → ℤ) :
    ∑ i, (-c i) • v i = -(∑ i, c i • v i) := by
  simp only [neg_zsmul, Finset.sum_neg_distrib]

private lemma sum_sub_coeff {M : Type*} [AddCommGroup M] (v : Fin k → M) (c₁ c₂ : Fin k → ℤ) :
    ∑ i, (c₁ i - c₂ i) • v i = (∑ i, c₁ i • v i) - ∑ i, c₂ i • v i := by
  simp only [sub_eq_add_neg, add_zsmul, neg_zsmul, Finset.sum_add_distrib, Finset.sum_neg_distrib]

/-- `GoodTuplePair` preserves `∑ c_i a_i ≤ 0`. -/
theorem GoodTuplePair.sum_le_zero_iff (hab : GoodTuplePair G H a b) (c : Fin k → ℤ) :
    ∑ i, c i • a i ≤ 0 ↔ ∑ i, c i • b i ≤ 0 := by
  rw [← neg_nonneg, ← neg_nonneg, ← sum_neg_coeff a c, ← sum_neg_coeff b c]
  exact hab.1 (-c)

/-- `GoodTuplePair` preserves `∑ c_i a_i = 0`. -/
theorem GoodTuplePair.sum_eq_zero_iff (hab : GoodTuplePair G H a b) (c : Fin k → ℤ) :
    ∑ i, c i • a i = 0 ↔ ∑ i, c i • b i = 0 := by
  rw [le_antisymm_iff, le_antisymm_iff, hab.sum_le_zero_iff c, hab.1 c]

/-- `GoodTuplePair` preserves `0 < ∑ c_i a_i`. -/
theorem GoodTuplePair.sum_pos_iff (hab : GoodTuplePair G H a b) (c : Fin k → ℤ) :
    0 < ∑ i, c i • a i ↔ 0 < ∑ i, c i • b i := by
  rw [lt_iff_not_ge, lt_iff_not_ge, hab.sum_le_zero_iff c]

/-- `GoodTuplePair` preserves `∑ c₁_i a_i ≤ ∑ c₂_i a_i`. -/
theorem GoodTuplePair.sum_le_sum_iff (hab : GoodTuplePair G H a b) (c₁ c₂ : Fin k → ℤ) :
    ∑ i, c₁ i • a i ≤ ∑ i, c₂ i • a i ↔ ∑ i, c₁ i • b i ≤ ∑ i, c₂ i • b i := by
  rw [← sub_nonneg, ← sub_nonneg (b := ∑ i, c₁ i • b i), ← sum_sub_coeff a, ← sum_sub_coeff b]
  exact hab.1 (c₂ - c₁)

/-- `GoodTuplePair` preserves `∑ c₁_i a_i < ∑ c₂_i a_i`. -/
theorem GoodTuplePair.sum_lt_sum_iff (hab : GoodTuplePair G H a b) (c₁ c₂ : Fin k → ℤ) :
    ∑ i, c₁ i • a i < ∑ i, c₂ i • a i ↔ ∑ i, c₁ i • b i < ∑ i, c₂ i • b i := by
  rw [← sub_pos, ← sub_pos (b := ∑ i, c₁ i • b i), ← sum_sub_coeff a, ← sum_sub_coeff b]
  exact hab.sum_pos_iff (c₂ - c₁)

/-- `GoodTuplePair` preserves `∑ c₁_i a_i = ∑ c₂_i a_i`. -/
theorem GoodTuplePair.sum_eq_sum_iff (hab : GoodTuplePair G H a b) (c₁ c₂ : Fin k → ℤ) :
    ∑ i, c₁ i • a i = ∑ i, c₂ i • a i ↔ ∑ i, c₁ i • b i = ∑ i, c₂ i • b i := by
  rw [← sub_eq_zero, ← sub_eq_zero (a := ∑ i, c₁ i • b i), ← sum_sub_coeff a, ← sum_sub_coeff b]
  exact hab.sum_eq_zero_iff (c₁ - c₂)

private lemma zsmul_nonneg_of_pos_iff {M : Type*} [AddCommGroup M] [LinearOrder M]
    [IsOrderedAddMonoid M] {e : M} (he : 0 < e) (z : ℤ) : 0 ≤ z • e ↔ 0 ≤ z := by
  rcases le_or_gt 0 z with hz | hz
  · refine ⟨fun _ ↦ hz, fun _ ↦ ?_⟩
    rw [← Int.toNat_of_nonneg hz, natCast_zsmul]; exact nsmul_nonneg he.le _
  · refine ⟨fun h ↦ False.elim ?_, fun h ↦ absurd hz (not_lt_of_ge h)⟩
    have hpos : 0 < (-z).toNat := by omega
    have hneg : (-z).toNat • e = -(z • e) := by
      rw [← natCast_zsmul, Int.toNat_of_nonneg (by omega), neg_zsmul]
    exact not_lt_of_ge h (neg_pos.mp (hneg ▸ nsmul_pos he hpos.ne'))

private lemma leastPos_div_iff {M : Type*} [AddCommGroup M] [LinearOrder M]
    [IsOrderedAddMonoid M] {e : M} (he : 0 < e ∧ ∀ x : M, 0 < x → e ≤ x)
    {n : ℕ} (hn : 0 < n) (z : ℤ) : (∃ u : M, n • u = z • e) ↔ (n : ℤ) ∣ z := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ⟨q • e, ?_⟩⟩
  · have hn_pos : (0 : ℤ) < n := by exact_mod_cast hn
    let r : ℕ := (z % (n : ℤ)).toNat
    have hr_eq : (r : ℤ) = z % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z hn_pos.ne')
    have hr_lt : r < n := by exact_mod_cast (hr_eq ▸ Int.emod_lt_of_pos z hn_pos)
    have hz_eq : z = (n : ℤ) * (z / n) + r := by rw [hr_eq, Int.mul_ediv_add_emod]
    have hsub : (z - (n : ℤ) * (z / n)) • e = (r : ℤ) • e := by congr 1; linarith
    have hr_incongr : (r : ℤ) • e - (0 : ℤ) • e = n • (u - (z / n) • e) := by
      rw [zero_zsmul, sub_zero, smul_sub, hu, ← natCast_zsmul, smul_smul, sub_eq_add_neg,
        ← sub_zsmul, hsub]
    have hr0 : r = 0 := IsDiscretelyOrdered.nsmul_leastPos_incongr he hr_lt hn ⟨_, hr_incongr⟩
    exact Int.dvd_of_emod_eq_zero (by rw [← hr_eq, hr0]; rfl)
  · rw [hq, ← natCast_zsmul, smul_smul]

/-- The singleton tuples of least positive elements in two discretely ordered abelian groups form
a `GoodTuplePair`. -/
theorem goodTuplePair_leastPos_singleton {eG : G} (heG : 0 < eG ∧ ∀ x : G, 0 < x → eG ≤ x)
    {eH : H} (heH : 0 < eH ∧ ∀ y : H, 0 < y → eH ≤ y) :
    GoodTuplePair G H ![eG] ![eH] := by
  refine ⟨fun c ↦ ?_, fun n hn c ↦ ?_⟩
  · simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
    rw [zsmul_nonneg_of_pos_iff heG.1, zsmul_nonneg_of_pos_iff heH.1]
  · simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
    rw [leastPos_div_iff heG hn, leastPos_div_iff heH hn]

end TupleArithmetic

end GoodTuplePairSection

/-! ### 3. One-Step Back-and-Forth Extension -/

section OneStepExtension

private lemma nsmul_nonneg_iff_of_pos {M : Type*} [AddCommGroup M] [LinearOrder M]
    [IsOrderedAddMonoid M] {n : ℕ} (hn : 0 < n) (x : M) : 0 ≤ n • x ↔ 0 ≤ x :=
  ⟨fun h ↦ le_of_not_gt fun hx ↦ not_lt_of_ge h (nsmul_neg hx hn.ne'), fun h ↦ nsmul_nonneg h n⟩

private lemma nsmul_inj_of_pos {M : Type*} [AddCommGroup M] [LinearOrder M]
    [IsOrderedAddMonoid M] {n : ℕ} (hn : 0 < n) {x y : M} (h : n • x = n • y) : x = y := by
  have := isTorsionFree_of_isOrderedAddMonoid M
  exact (Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance).nsmul_right_injective
    hn.ne' h

private lemma ratDep_scale {M : Type*} [AddCommGroup M] {k m : ℕ} (v : Fin k → M) (w : M)
    (c₀ : Fin k → ℤ) (hw : m • w = ∑ i, c₀ i • v i) (c : Fin (k + 1) → ℤ) :
    m • (∑ i, c i • Fin.snoc v w i) =
      ∑ i : Fin k, ((m : ℤ) * c i.castSucc + c (Fin.last k) * c₀ i) • v i := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, smul_add, Finset.smul_sum]
  rw [← natCast_zsmul, smul_smul, mul_comm (m : ℤ), ← smul_smul, natCast_zsmul, hw,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← natCast_zsmul, smul_smul, smul_smul, add_zsmul]

private lemma exists_goodTuplePair_snoc_of_ratDependent {G : Type u} {H : Type v}
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]
    {k : ℕ} {a : Fin k → G} {b : Fin k → H} (hab : GoodTuplePair G H a b)
    (x : G) (m : ℕ) (hm : 0 < m) (c₀ : Fin k → ℤ) (hx : m • x = ∑ i, c₀ i • a i) :
    ∃ y : H, GoodTuplePair G H (Fin.snoc a x) (Fin.snoc b y) := by
  obtain ⟨y, hy⟩ := (hab.2 m hm c₀).1 ⟨x, hx⟩
  refine ⟨y, fun c ↦ ?_, fun n hn c ↦ ?_⟩
  · let c'' : Fin k → ℤ := fun i ↦ (m : ℤ) * c i.castSucc + c (Fin.last k) * c₀ i
    rw [← nsmul_nonneg_iff_of_pos hm, ratDep_scale a x c₀ hx c, hab.1 c'',
      ← ratDep_scale b y c₀ hy c, nsmul_nonneg_iff_of_pos hm]
  · let c'' : Fin k → ℤ := fun i ↦ (m : ℤ) * c i.castSucc + c (Fin.last k) * c₀ i
    have hma := ratDep_scale a x c₀ hx c
    have hmb := ratDep_scale b y c₀ hy c
    have hG : (∃ u : G, n • u = ∑ i, c i • Fin.snoc a x i) ↔
        ∃ u' : G, (n * m) • u' = ∑ i, c'' i • a i :=
      ⟨fun ⟨u, hu⟩ ↦ ⟨u, by rw [mul_comm, mul_nsmul', hu, hma]⟩,
        fun ⟨u', hu'⟩ ↦ ⟨u', nsmul_inj_of_pos hm (by rw [hma, ← hu', mul_comm, mul_nsmul'])⟩⟩
    have hH : (∃ v : H, n • v = ∑ i, c i • Fin.snoc b y i) ↔
        ∃ v' : H, (n * m) • v' = ∑ i, c'' i • b i :=
      ⟨fun ⟨v, hv⟩ ↦ ⟨v, by rw [mul_comm, mul_nsmul', hv, hmb]⟩,
        fun ⟨v', hv'⟩ ↦ ⟨v', nsmul_inj_of_pos hm (by rw [hmb, ← hv', mul_comm, mul_nsmul'])⟩⟩
    rw [hG, hH]
    exact hab.2 (n * m) (Nat.mul_pos hn hm) c''

section CaseBType
attribute [local instance] orderedGroupStructure

private def ogVarA0 (k : ℕ) (i : Fin k) :
    orderedGroupLanguage.Term ((ULift.{v} (Fin k) ⊕ Unit) ⊕ Fin 0) :=
  Term.var (Sum.inl (Sum.inl ⟨i⟩))

private def ogVarX0 (k : ℕ) :
    orderedGroupLanguage.Term ((ULift.{v} (Fin k) ⊕ Unit) ⊕ Fin 0) :=
  Term.var (Sum.inl (Sum.inr ()))

private def lbFormula (k n : ℕ) (c : Fin k → ℤ) :
    orderedGroupLanguage.Formula (ULift.{v} (Fin k) ⊕ Unit) :=
  (orderedGroupTerm.linComb c (ogVarA0 k)).lt (orderedGroupTerm.nsmul n (ogVarX0 k))

private def ubFormula (k n : ℕ) (c : Fin k → ℤ) :
    orderedGroupLanguage.Formula (ULift.{v} (Fin k) ⊕ Unit) :=
  (orderedGroupTerm.nsmul n (ogVarX0 k)).lt (orderedGroupTerm.linComb c (ogVarA0 k))

private def posDivFormula (k n : ℕ) (d : ℤ) (c : Fin k → ℤ) :
    orderedGroupLanguage.Formula (ULift.{v} (Fin k) ⊕ Unit) :=
  ∃' (orderedGroupTerm.nsmul n (Term.var (Sum.inr (0 : Fin 1))) ='
    orderedGroupTerm.add (orderedGroupTerm.zsmul d (Term.var (Sum.inl (Sum.inr ()))))
      (orderedGroupTerm.linComb c (fun i ↦ Term.var (Sum.inl (Sum.inl ⟨i⟩)))))

private lemma realize_lbFormula {H : Type v} [AddCommGroup H] [LinearOrder H]
    {k n : ℕ} (c : Fin k → ℤ) (b : Fin k → H) (y : H) :
    (lbFormula.{v} k n c).Realize (Sum.elim (b ∘ ULift.down) (fun _ : Unit ↦ y)) ↔
      ∑ i, c i • b i < n • y := by
  have : orderedGroupLanguage.OrderedStructure H := orderedStructure_orderedGroupStructure H
  simp [lbFormula, Formula.Realize, ogVarA0, ogVarX0]

private lemma realize_ubFormula {H : Type v} [AddCommGroup H] [LinearOrder H]
    {k n : ℕ} (c : Fin k → ℤ) (b : Fin k → H) (y : H) :
    (ubFormula.{v} k n c).Realize (Sum.elim (b ∘ ULift.down) (fun _ : Unit ↦ y)) ↔
      n • y < ∑ i, c i • b i := by
  have : orderedGroupLanguage.OrderedStructure H := orderedStructure_orderedGroupStructure H
  simp [ubFormula, Formula.Realize, ogVarA0, ogVarX0]

private lemma realize_posDivFormula {H : Type v} [AddCommGroup H] [LinearOrder H]
    {k n : ℕ} (d : ℤ) (c : Fin k → ℤ) (b : Fin k → H) (y : H) :
    (posDivFormula.{v} k n d c).Realize (Sum.elim (b ∘ ULift.down) (fun _ : Unit ↦ y)) ↔
      ∃ v : H, n • v = d • y + ∑ i, c i • b i := by
  simp [posDivFormula, Formula.Realize, BoundedFormula.realize_ex, Fin.snoc]

private lemma shift_div_iff {H : Type v} [AddCommGroup H] {n m : ℕ} (hdvd : n ∣ m) (d : ℤ)
    {y₀ : H} (z s : H) :
    (∃ v : H, n • v = d • (y₀ + m • z) + s) ↔ (∃ v : H, n • v = d • y₀ + s) := by
  obtain ⟨t, rfl⟩ := hdvd
  have heq : d • (y₀ + (n * t) • z) + s = (d • y₀ + s) + n • ((d * (t : ℤ)) • z) := by
    rw [smul_add, ← natCast_zsmul, Nat.cast_mul, smul_smul, mul_comm d ((n : ℤ) * t), mul_assoc,
      ← smul_smul, natCast_zsmul, mul_comm (t : ℤ) d]
    abel
  rw [heq]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨v - (d * (t : ℤ)) • z, by rw [smul_sub, hv]; abel⟩,
    fun ⟨v, hv⟩ ↦ ⟨v + (d * (t : ℤ)) • z, by rw [smul_add, hv]⟩⟩

private lemma exists_nsmul_pos_lt {H : Type v} [AddCommGroup H] [LinearOrder H]
    [IsOrderedAddMonoid H] [Nontrivial H] {M : ℕ} (hM : 0 < M) (A : H) :
    ∃ z : H, M • z < A := by
  rcases lt_or_ge 0 A with hA | hA
  · exact ⟨0, by simpa using hA⟩
  · obtain ⟨g, hg⟩ := exists_ne (0 : H)
    let e₁ : H := if 0 < g then g else -g
    have he₁ : 0 < e₁ := by
      dsimp [e₁]; split_ifs with h
      · exact h
      · exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hg)
    have hlt : A - e₁ < 0 := sub_lt_zero.mpr (lt_of_le_of_lt hA he₁)
    refine ⟨A - e₁, ?_⟩
    calc M • (A - e₁) = (M - 1) • (A - e₁) + (A - e₁) := by
          rw [← succ_nsmul, Nat.sub_add_cancel hM]
      _ ≤ 0 + (A - e₁) := add_le_add (nsmul_nonpos hlt.le _) le_rfl
      _ < A := by rw [zero_add]; exact sub_lt_self A he₁

private lemma exists_nsmul_pos_gt {H : Type v} [AddCommGroup H] [LinearOrder H]
    [IsOrderedAddMonoid H] [Nontrivial H] {M : ℕ} (hM : 0 < M) (A : H) :
    ∃ z : H, A < M • z := by
  obtain ⟨z, hz⟩ := exists_nsmul_pos_lt hM (-A)
  exact ⟨-z, by rw [smul_neg]; exact lt_neg.mp hz⟩

private lemma lt_nsmul_leastPos_imp_eq {G : Type u} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {e : G} (he : 0 < e ∧ ∀ x : G, 0 < x → e ≤ x) :
    ∀ (m : ℕ) (w : G), 0 < w → w < m • e → ∃ r : ℕ, w = r • e
  | 0, w, hw0, hwm => absurd hwm (not_lt_of_gt (by simpa using hw0))
  | m + 1, w, hw0, hwm => by
    rcases eq_or_lt_of_le (he.2 w hw0) with rfl | hlt
    · exact ⟨1, by simp⟩
    · have hw'm : w - e < m • e := by rw [succ_nsmul] at hwm; exact sub_lt_iff_lt_add.mpr hwm
      obtain ⟨r, hr⟩ := lt_nsmul_leastPos_imp_eq he m (w - e) (sub_pos.mpr hlt) hw'm
      exact ⟨r + 1, by rw [succ_nsmul, ← hr, sub_add_cancel]⟩

private lemma discrete_gap_of_ratIndependent {G : Type u} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {k : ℕ} {a : Fin k → G} (x : G)
    (hx_indep : ¬ ∃ (m : ℕ) (_ : 0 < m) (c : Fin k → ℤ), m • x = ∑ i, c i • a i)
    {i₀ : Fin k} (heG : 0 < a i₀ ∧ ∀ z : G, 0 < z → a i₀ ≤ z)
    {D : ℕ} (hD : 0 < D) {l_c u_c : Fin k → ℤ}
    (hl : ∑ i, l_c i • a i < D • x) (hu : D • x < ∑ i, u_c i • a i) (M : ℕ) :
    (∑ i, l_c i • a i) + M • a i₀ < ∑ i, u_c i • a i := by
  by_contra! hle
  have h1 : 0 < D • x - ∑ i, l_c i • a i := sub_pos.mpr hl
  have h2 : D • x - ∑ i, l_c i • a i < M • a i₀ := sub_lt_iff_lt_add'.mpr (lt_of_lt_of_le hu hle)
  obtain ⟨r, hr⟩ := lt_nsmul_leastPos_imp_eq heG M _ h1 h2
  refine hx_indep ⟨D, hD, fun i ↦ l_c i + if i = i₀ then (r : ℤ) else 0, ?_⟩
  rw [eq_add_of_sub_eq hr, add_comm]
  simp only [add_zsmul, Finset.sum_add_distrib, ite_smul, zero_zsmul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, natCast_zsmul]

private lemma list_prod_pos : ∀ l : List ℕ, (∀ n ∈ l, 0 < n) → 0 < l.prod
  | [], _ => Nat.one_pos
  | n :: t, h => Nat.mul_pos (h n (by simp)) (list_prod_pos t fun m hm ↦ h m (by simp [hm]))

private lemma list_exists_max {α M : Type*} [LinearOrder M] (f : α → M) :
    ∀ l : List α, l ≠ [] → ∃ a ∈ l, ∀ b ∈ l, f b ≤ f a
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, fun b hb ↦ by simp_all⟩
  | a :: c :: t, _ => by
    obtain ⟨m, hm_mem, hm_max⟩ := list_exists_max f (c :: t) (by simp)
    rcases le_or_gt (f m) (f a) with hma | ham
    · exact ⟨a, by simp, fun b hb ↦ by
        rcases List.mem_cons.mp hb with rfl | hb'
        exacts [le_rfl, (hm_max b hb').trans hma]⟩
    · exact ⟨m, List.mem_cons_of_mem _ hm_mem, fun b hb ↦ by
        rcases List.mem_cons.mp hb with rfl | hb'
        exacts [ham.le, hm_max b hb']⟩

private lemma list_exists_min {α M : Type*} [LinearOrder M]
    (f : α → M) (l : List α) (hl : l ≠ []) : ∃ a ∈ l, ∀ b ∈ l, f a ≤ f b :=
  list_exists_max (M := Mᵒᵈ) f l hl

private lemma sum_scale_coeff {M : Type*} [AddCommGroup M] {k : ℕ} (m : ℕ) (c : Fin k → ℤ)
    (v : Fin k → M) : ∑ i, ((m : ℤ) * c i) • v i = m • ∑ i, c i • v i := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← natCast_zsmul, smul_smul]

private def ratIndepType {G : Type u} [AddCommGroup G] [LinearOrder G]
    {k : ℕ} (a : Fin k → G) (x : G) :
    Set (orderedGroupLanguage.Formula (ULift.{v} (Fin k) ⊕ Unit)) :=
  { φ |
    (∃ n : ℕ, 0 < n ∧ ∃ c : Fin k → ℤ, ∑ i, c i • a i < n • x ∧ φ = lbFormula.{v} k n c) ∨
    (∃ n : ℕ, 0 < n ∧ ∃ c : Fin k → ℤ, n • x < ∑ i, c i • a i ∧ φ = ubFormula.{v} k n c) ∨
    (∃ n : ℕ, 0 < n ∧ ∃ (d : ℤ) (c : Fin k → ℤ),
      (∃ u : G, n • u = d • x + ∑ i, c i • a i) ∧ φ = posDivFormula.{v} k n d c) ∨
    (∃ n : ℕ, 0 < n ∧ ∃ (d : ℤ) (c : Fin k → ℤ),
      (¬ ∃ u : G, n • u = d • x + ∑ i, c i • a i) ∧ φ = ∼(posDivFormula.{v} k n d c)) }

private lemma decomp_finset_ratIndepType {G : Type u} {H : Type v}
    [AddCommGroup G] [LinearOrder G] [AddCommGroup H] [LinearOrder H]
    {k : ℕ} (a : Fin k → G) (b : Fin k → H) (x : G)
    (s : Finset (orderedGroupLanguage.Formula (ULift.{v} (Fin k) ⊕ Unit)))
    (hs : (↑s : Set _) ⊆ ratIndepType.{u, v} a x) :
    ∃ (L : List { q : ℕ × (Fin k → ℤ) // 0 < q.1 ∧ ∑ i, q.2 i • a i < q.1 • x })
      (U : List { q : ℕ × (Fin k → ℤ) // 0 < q.1 ∧ q.1 • x < ∑ i, q.2 i • a i })
      (N : ℕ), 0 < N ∧
      ∀ y : H,
        (∀ q ∈ L, ∑ i, q.1.2 i • b i < q.1.1 • y) →
        (∀ q ∈ U, q.1.1 • y < ∑ i, q.1.2 i • b i) →
        (∀ n : ℕ, 0 < n → n ∣ N → ∀ (d : ℤ) (c : Fin k → ℤ),
          (∃ u : G, n • u = d • x + ∑ i, c i • a i) ↔
          (∃ v : H, n • v = d • y + ∑ i, c i • b i)) →
        ∀ φ ∈ s, φ.Realize (Sum.elim (b ∘ ULift.down) (fun _ : Unit ↦ y)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨[], [], 1, Nat.one_pos, fun _ _ _ _ _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert φ s _ ih =>
    obtain ⟨L, U, N, hN, hreal⟩ :=
      ih (Set.Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert φ s)) hs)
    rcases hs (Finset.mem_coe.mpr (Finset.mem_insert_self φ s)) with
      ⟨n, hn, c, hxlt, rfl⟩ | ⟨n, hn, c, hxlt, rfl⟩ |
      ⟨n, hn, d, c, hex, rfl⟩ | ⟨n, hn, d, c, hnex, rfl⟩
    · refine ⟨⟨(n, c), hn, hxlt⟩ :: L, U, N, hN, fun y hL hU hdiv ψ hψ ↦ ?_⟩
      rcases Finset.mem_insert.mp hψ with rfl | hψs
      · exact (realize_lbFormula c b y).mpr (hL ⟨(n, c), hn, hxlt⟩ (by simp))
      · exact hreal y (fun q hq ↦ hL q (by simp [hq])) hU hdiv ψ hψs
    · refine ⟨L, ⟨(n, c), hn, hxlt⟩ :: U, N, hN, fun y hL hU hdiv ψ hψ ↦ ?_⟩
      rcases Finset.mem_insert.mp hψ with rfl | hψs
      · exact (realize_ubFormula c b y).mpr (hU ⟨(n, c), hn, hxlt⟩ (by simp))
      · exact hreal y hL (fun q hq ↦ hU q (by simp [hq])) hdiv ψ hψs
    · refine ⟨L, U, n * N, Nat.mul_pos hn hN, fun y hL hU hdiv ψ hψ ↦ ?_⟩
      rcases Finset.mem_insert.mp hψ with rfl | hψs
      · exact (realize_posDivFormula d c b y).mpr
          ((hdiv n hn (dvd_mul_right n N) d c).mp hex)
      · exact hreal y hL hU (fun m hm hmN ↦ hdiv m hm (dvd_mul_of_dvd_right hmN n)) ψ hψs
    · refine ⟨L, U, n * N, Nat.mul_pos hn hN, fun y hL hU hdiv ψ hψ ↦ ?_⟩
      rcases Finset.mem_insert.mp hψ with rfl | hψs
      · rw [Formula.realize_not, realize_posDivFormula, ← hdiv n hn (dvd_mul_right n N) d c]
        exact hnex
      · exact hreal y hL hU (fun m hm hmN ↦ hdiv m hm (dvd_mul_of_dvd_right hmN n)) ψ hψs

private lemma isFinitelySatisfiableOver_ratIndepType {G : Type u} {H : Type v}
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]
    [Nontrivial H]
    (hdisc : IsDiscretelyOrdered G ↔ IsDiscretelyOrdered H)
    (hregH : IsRegularlyOrdered H)
    (hGp : ∀ p : ℕ, p.Prime → GpIndex G p = GpIndex H p)
    {k : ℕ} {a : Fin k → G} {b : Fin k → H} (hab : GoodTuplePair G H a b)
    (hanchor : IsDiscretelyOrdered G → ∃ hk : 0 < k,
      (0 < a ⟨0, hk⟩ ∧ ∀ z : G, 0 < z → a ⟨0, hk⟩ ≤ z) ∧
      (0 < b ⟨0, hk⟩ ∧ ∀ z : H, 0 < z → b ⟨0, hk⟩ ≤ z))
    (x : G) (hx_dep : ¬ ∃ (m : ℕ) (_ : 0 < m) (c₀ : Fin k → ℤ), m • x = ∑ i, c₀ i • a i) :
    orderedGroupLanguage.IsFinitelySatisfiableOver (b ∘ ULift.down) (ratIndepType.{u, v} a x) := by
  intro s hs
  -- Step 1: Decompose the finite subtype into lower bounds `L`, upper bounds `U`, and modulus `N`.
  obtain ⟨L, U, N, hN, hreal⟩ := decomp_finset_ratIndepType a b x s hs
  obtain ⟨y₀, hy₀⟩ := exists_congruent_mod_N hGp a b hab.2 x N hN
  let LElem := { q : ℕ × (Fin k → ℤ) // 0 < q.1 ∧ ∑ i, q.2 i • a i < q.1 • x }
  let UElem := { q : ℕ × (Fin k → ℤ) // 0 < q.1 ∧ q.1 • x < ∑ i, q.2 i • a i }
  -- Step 2: Clear denominators across `L` and `U` using their common product `D`.
  let D : ℕ := (L.map (fun q ↦ q.1.1)).prod * (U.map (fun q ↦ q.1.1)).prod
  have hD : 0 < D := Nat.mul_pos
    (list_prod_pos _ (by simp only [List.mem_map]; rintro _ ⟨q, _, rfl⟩; exact q.2.1))
    (list_prod_pos _ (by simp only [List.mem_map]; rintro _ ⟨q, _, rfl⟩; exact q.2.1))
  have hdvdL : ∀ q ∈ L, q.1.1 ∣ D := fun q hq ↦
    dvd_mul_of_dvd_left (List.dvd_prod (List.mem_map.mpr ⟨q, hq, rfl⟩)) _
  have hdvdU : ∀ q ∈ U, q.1.1 ∣ D := fun q hq ↦
    dvd_mul_of_dvd_right (List.dvd_prod (List.mem_map.mpr ⟨q, hq, rfl⟩)) _
  let lCoeff : LElem → Fin k → ℤ := fun q i ↦ ((D / q.1.1 : ℕ) : ℤ) * q.1.2 i
  let uCoeff : UElem → Fin k → ℤ := fun q i ↦ ((D / q.1.1 : ℕ) : ℤ) * q.1.2 i
  have hl_lt_a : ∀ q ∈ L, ∑ i, lCoeff q i • a i < D • x := fun q hq ↦ by
    have hm_pos : 0 < D / q.1.1 := Nat.div_pos (Nat.le_of_dvd hD (hdvdL q hq)) q.2.1
    rw [sum_scale_coeff]
    conv_rhs => rw [← Nat.div_mul_cancel (hdvdL q hq), mul_nsmul']
    exact nsmul_lt_nsmul_right hm_pos.ne' q.2.2
  have hu_gt_a : ∀ q ∈ U, D • x < ∑ i, uCoeff q i • a i := fun q hq ↦ by
    have hm_pos : 0 < D / q.1.1 := Nat.div_pos (Nat.le_of_dvd hD (hdvdU q hq)) q.2.1
    rw [sum_scale_coeff]
    conv_lhs => rw [← Nat.div_mul_cancel (hdvdU q hq), mul_nsmul']
    exact nsmul_lt_nsmul_right hm_pos.ne' q.2.2
  have hl_b_of : ∀ {y : H} {q : LElem}, q ∈ L →
      ∑ i, lCoeff q i • b i < D • y → ∑ i, q.1.2 i • b i < q.1.1 • y := fun {y} {q} hq hy ↦ by
    rw [sum_scale_coeff] at hy
    conv at hy => rhs; rw [← Nat.div_mul_cancel (hdvdL q hq), mul_nsmul']
    exact lt_of_nsmul_lt_nsmul_right (D / q.1.1) hy
  have hu_b_of : ∀ {y : H} {q : UElem}, q ∈ U →
      D • y < ∑ i, uCoeff q i • b i → q.1.1 • y < ∑ i, q.1.2 i • b i := fun {y} {q} hq hy ↦ by
    rw [sum_scale_coeff] at hy
    conv at hy => lhs; rw [← Nat.div_mul_cancel (hdvdU q hq), mul_nsmul']
    exact lt_of_nsmul_lt_nsmul_right (D / q.1.1) hy
  let M : ℕ := D * N
  have hM : 0 < M := Nat.mul_pos hD hN
  have hfinish : ∀ z : H,
      (∀ q ∈ L, ∑ i, lCoeff q i • b i < D • (y₀ + N • z)) →
      (∀ q ∈ U, D • (y₀ + N • z) < ∑ i, uCoeff q i • b i) →
      ∃ yf : Unit → H, ∀ φ ∈ s, φ.Realize (Sum.elim (b ∘ ULift.down) yf) :=
    fun z hzL hzU ↦ ⟨fun _ ↦ y₀ + N • z, hreal (y₀ + N • z)
      (fun q hq ↦ hl_b_of hq (hzL q hq)) (fun q hq ↦ hu_b_of hq (hzU q hq))
      fun n hn hnN d c ↦ by rw [shift_div_iff hnN d z _, hy₀ n hn hnN d c]⟩
  -- Step 3: Place `y₀ + N • z` inside the open interval determined by `L` and `U`.
  by_cases hLe : L = []
  · by_cases hUe : U = []
    · subst hLe; subst hUe
      exact hfinish 0 (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h)
    · obtain ⟨qmin, _, hqmin⟩ :=
        list_exists_min (fun q : UElem ↦ ∑ i, uCoeff q i • b i) U hUe
      obtain ⟨z, hz⟩ := exists_nsmul_pos_lt hM ((∑ i, uCoeff qmin i • b i) - D • y₀)
      refine hfinish z (fun _ h ↦ by simp [hLe] at h)
        fun q hq ↦ lt_of_lt_of_le ?_ (hqmin q hq)
      rw [smul_add, ← mul_nsmul']; exact add_lt_of_lt_sub_left hz
  · by_cases hUe : U = []
    · obtain ⟨qmax, _, hqmax⟩ :=
        list_exists_max (fun q : LElem ↦ ∑ i, lCoeff q i • b i) L hLe
      obtain ⟨z, hz⟩ := exists_nsmul_pos_gt hM ((∑ i, lCoeff qmax i • b i) - D • y₀)
      refine hfinish z (fun q hq ↦ (hqmax q hq).trans_lt ?_) (fun _ h ↦ by simp [hUe] at h)
      rw [smul_add, ← mul_nsmul']; exact lt_add_of_sub_left_lt hz
    · obtain ⟨qmax, hqmax_mem, hqmax⟩ :=
        list_exists_max (fun q : LElem ↦ ∑ i, lCoeff q i • b i) L hLe
      obtain ⟨qmin, hqmin_mem, hqmin⟩ :=
        list_exists_min (fun q : UElem ↦ ∑ i, uCoeff q i • b i) U hUe
      have hlt_b : ∑ i, lCoeff qmax i • b i < ∑ i, uCoeff qmin i • b i :=
        (hab.sum_lt_sum_iff _ _).mp
          ((hl_lt_a qmax hqmax_mem).trans (hu_gt_a qmin hqmin_mem))
      let A : H := (∑ i, lCoeff qmax i • b i) - D • y₀
      let B : H := (∑ i, uCoeff qmin i • b i) - D • y₀
      have hz_ex : ∃ z : H, A < M • z ∧ M • z < B := by
        rcases hregH with hdiscH | hdenseH
        · obtain ⟨hk, heG, heH⟩ := hanchor (hdisc.mpr hdiscH.1)
          let i₀ : Fin k := ⟨0, hk⟩
          have hgap_a : (∑ i, lCoeff qmax i • a i) + M • a i₀ <
              ∑ i, uCoeff qmin i • a i :=
            discrete_gap_of_ratIndependent x hx_dep heG hD (hl_lt_a qmax hqmax_mem)
              (hu_gt_a qmin hqmin_mem) M
          have hgap_b : (∑ i, lCoeff qmax i • b i) + M • b i₀ <
              ∑ i, uCoeff qmin i • b i := by
            let lM : Fin k → ℤ := fun i ↦ lCoeff qmax i + if i = i₀ then (M : ℤ) else 0
            have hla : ∑ i, lM i • a i = (∑ i, lCoeff qmax i • a i) + M • a i₀ := by
              simp only [lM, add_zsmul, Finset.sum_add_distrib, ite_smul, zero_zsmul,
                Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, natCast_zsmul]
            have hlb : ∑ i, lM i • b i = (∑ i, lCoeff qmax i • b i) + M • b i₀ := by
              simp only [lM, add_zsmul, Finset.sum_add_distrib, ite_smul, zero_zsmul,
                Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, natCast_zsmul]
            rw [← hlb]; exact (hab.sum_lt_sum_iff lM (uCoeff qmin)).mp (hla ▸ hgap_a)
          have hgap_AB : A + M • b i₀ < B := by
            dsimp only [A, B]; rw [sub_add_eq_add_sub]; exact sub_lt_sub_right hgap_b _
          obtain ⟨q, r, hr, hA⟩ := hdiscH.euclidean_div heH hM A
          have hMr : M • (q + b i₀) = A + (M - r) • b i₀ := by
            rw [smul_add, hA, add_assoc]; congr 1
            rw [add_comm (r • b i₀), ← add_nsmul, Nat.sub_add_cancel hr.le]
          refine ⟨q + b i₀, ?_, ?_⟩
          · rw [hMr]; exact lt_add_of_pos_right A (nsmul_pos heH.1 (Nat.sub_pos_of_lt hr).ne')
          · have hleM : A + (M - r) • b i₀ ≤ A + M • b i₀ :=
              add_le_add le_rfl (nsmul_le_nsmul_left heH.1.le (Nat.sub_le M r))
            exact lt_of_le_of_lt (hMr ▸ hleM) hgap_AB
        · obtain ⟨w, hwA, hwB, z, rfl⟩ := hdenseH M hM A B (sub_lt_sub_right hlt_b _)
          exact ⟨z, hwA, hwB⟩
      obtain ⟨z, hzA, hzB⟩ := hz_ex
      refine hfinish z (fun q hq ↦ (hqmax q hq).trans_lt ?_)
        (fun q hq ↦ lt_of_lt_of_le ?_ (hqmin q hq))
      · rw [smul_add, ← mul_nsmul']; exact lt_add_of_sub_left_lt hzA
      · rw [smul_add, ← mul_nsmul']; exact add_lt_of_lt_sub_left hzB

private lemma goodTuplePair_snoc_of_realize_ratIndepType {G : Type u} {H : Type v}
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]
    {k : ℕ} {a : Fin k → G} {b : Fin k → H} (hab : GoodTuplePair G H a b)
    (x : G) (hx_dep : ¬ ∃ (m : ℕ) (_ : 0 < m) (c₀ : Fin k → ℤ), m • x = ∑ i, c₀ i • a i)
    {y : H}
    (hy : ∀ φ ∈ ratIndepType.{u, v} a x,
      φ.Realize (Sum.elim (b ∘ ULift.down) (fun _ : Unit ↦ y))) :
    GoodTuplePair G H (Fin.snoc a x) (Fin.snoc b y) := by
  refine ⟨fun c ↦ ?_, fun n hn c ↦ ?_⟩
  · let d := c (Fin.last k)
    let c' : Fin k → ℤ := fun i ↦ c i.castSucc
    have hsum_a : ∑ i, c i • Fin.snoc a x i = (∑ i, c' i • a i) + d • x := by
      rw [Fin.sum_univ_castSucc]; simp [c', d]
    have hsum_b : ∑ i, c i • Fin.snoc b y i = (∑ i, c' i • b i) + d • y := by
      rw [Fin.sum_univ_castSucc]; simp [c', d]
    rw [hsum_a, hsum_b]
    rcases lt_trichotomy d 0 with hd | hd0 | hd
    · let n : ℕ := (-d).toNat
      have hn : 0 < n := by omega
      have hda : d • x = -(n • x) := by
        rw [← natCast_zsmul, Int.toNat_of_nonneg (by omega), neg_zsmul, neg_neg]
      have hdb : d • y = -(n • y) := by
        rw [← natCast_zsmul, Int.toNat_of_nonneg (by omega), neg_zsmul, neg_neg]
      rw [hda, hdb, ← sub_eq_add_neg, sub_nonneg, ← sub_eq_add_neg, sub_nonneg]
      refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
      · have hlt : n • x < ∑ i, c' i • a i := lt_of_le_of_ne hle fun heq ↦
          hx_dep ⟨n, hn, c', heq⟩
        exact ((realize_ubFormula c' b y).mp
          (hy _ (Or.inr (Or.inl ⟨n, hn, c', hlt, rfl⟩)))).le
      · by_contra! hgt
        exact not_lt_of_ge hle
          ((realize_lbFormula c' b y).mp (hy _ (Or.inl ⟨n, hn, c', hgt, rfl⟩)))
    · rw [hd0, zero_zsmul, add_zero, zero_zsmul, add_zero]; exact hab.1 c'
    · let n : ℕ := d.toNat
      have hn : 0 < n := by omega
      have hda : d • x = n • x := by rw [← natCast_zsmul, Int.toNat_of_nonneg (by omega)]
      have hdb : d • y = n • y := by rw [← natCast_zsmul, Int.toNat_of_nonneg (by omega)]
      rw [hda, hdb]
      refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
      · have hge : ∑ i, (-c' i) • a i ≤ n • x := by
          rw [sum_neg_coeff]; rw [add_comm] at hle; exact neg_le_iff_add_nonneg.mpr hle
        have hlt : ∑ i, (-c' i) • a i < n • x := lt_of_le_of_ne hge fun heq ↦
          hx_dep ⟨n, hn, -c', heq.symm⟩
        have hlt_b : ∑ i, (-c' i) • b i < n • y :=
          (realize_lbFormula (-c') b y).mp (hy _ (Or.inl ⟨n, hn, -c', hlt, rfl⟩))
        rw [sum_neg_coeff] at hlt_b; rw [add_comm]
        exact neg_le_iff_add_nonneg.mp hlt_b.le
      · by_contra! hnot
        have hlt_a : n • x < ∑ i, (-c' i) • a i := by
          rw [sum_neg_coeff]; rw [add_comm] at hnot; exact lt_neg_iff_add_neg.mpr hnot
        have hlt_b : n • y < ∑ i, (-c' i) • b i :=
          (realize_ubFormula (-c') b y).mp (hy _ (Or.inr (Or.inl ⟨n, hn, -c', hlt_a, rfl⟩)))
        rw [sum_neg_coeff] at hlt_b; rw [add_comm] at hle
        exact not_lt_of_ge hle (lt_neg_iff_add_neg.mp hlt_b)
  · let d := c (Fin.last k)
    let c' : Fin k → ℤ := fun i ↦ c i.castSucc
    have hsum_a : ∑ i, c i • Fin.snoc a x i = d • x + ∑ i, c' i • a i := by
      rw [Fin.sum_univ_castSucc, add_comm]; simp [c', d]
    have hsum_b : ∑ i, c i • Fin.snoc b y i = d • y + ∑ i, c' i • b i := by
      rw [Fin.sum_univ_castSucc, add_comm]; simp [c', d]
    rw [hsum_a, hsum_b]
    by_cases hex : ∃ u : G, n • u = d • x + ∑ i, c' i • a i
    · exact ⟨fun _ ↦ (realize_posDivFormula d c' b y).mp
        (hy _ (Or.inr (Or.inr (Or.inl ⟨n, hn, d, c', hex, rfl⟩)))), fun _ ↦ hex⟩
    · have hny : ¬ ∃ v : H, n • v = d • y + ∑ i, c' i • b i := by
        have := hy _ (Or.inr (Or.inr (Or.inr ⟨n, hn, d, c', hex, rfl⟩)))
        rwa [Formula.realize_not, realize_posDivFormula] at this
      exact ⟨fun h ↦ absurd h hex, fun h ↦ absurd h hny⟩

/-- **One-step back-and-forth extension** in $\aleph_1$-saturated regularly ordered abelian
groups: given `GoodTuplePair a b` (anchored at least positive elements when discretely ordered),
every element `x : G` extends to a `GoodTuplePair (Fin.snoc a x) (Fin.snoc b y)` in `H`. -/
theorem exists_goodTuplePair_snoc_of_isLambdaSaturated {G : Type u} {H : Type v}
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]
    [Nontrivial H]
    (hsat : @Language.IsLambdaSaturated orderedGroupLanguage H (orderedGroupStructure H)
      (ℵ₁ : Cardinal.{v}))
    (hdisc : IsDiscretelyOrdered G ↔ IsDiscretelyOrdered H)
    (hregH : IsRegularlyOrdered H)
    (hGp : ∀ p : ℕ, p.Prime → GpIndex G p = GpIndex H p)
    {k : ℕ} {a : Fin k → G} {b : Fin k → H} (hab : GoodTuplePair G H a b)
    (hanchor : IsDiscretelyOrdered G → ∃ hk : 0 < k,
      (0 < a ⟨0, hk⟩ ∧ ∀ z : G, 0 < z → a ⟨0, hk⟩ ≤ z) ∧
      (0 < b ⟨0, hk⟩ ∧ ∀ z : H, 0 < z → b ⟨0, hk⟩ ≤ z))
    (x : G) :
    ∃ y : H, GoodTuplePair G H (Fin.snoc a x) (Fin.snoc b y) := by
  by_cases hx_dep : ∃ (m : ℕ) (_ : 0 < m) (c₀ : Fin k → ℤ), m • x = ∑ i, c₀ i • a i
  · obtain ⟨m, hm, c₀, hx⟩ := hx_dep
    exact exists_goodTuplePair_snoc_of_ratDependent hab x m hm c₀ hx
  · have hfin := isFinitelySatisfiableOver_ratIndepType hdisc hregH hGp hab hanchor x hx_dep
    have hI : #(ULift.{v} (Fin k)) < (ℵ₁ : Cardinal.{v}) :=
      (Cardinal.lt_aleph0_of_finite _).trans Cardinal.aleph0_lt_aleph_one
    obtain ⟨y, hy⟩ :=
      (isLambdaSaturated_iff_forall_isFinitelySatisfiableOver.mp hsat) hI
        (b ∘ ULift.down) (ratIndepType.{u, v} a x) hfin
    exact ⟨y, goodTuplePair_snoc_of_realize_ratIndepType hab x hx_dep hy⟩

end CaseBType

end OneStepExtension

/-! ### 4. Formula Preservation and Main Equivalence Theorems -/

section MainEquivalence

section FormulaBackAndForth
attribute [local instance] orderedGroupStructure

private lemma fin_append_snoc_eq {M : Type*} {k₀ m : ℕ} (a₀ : Fin k₀ → M) (xs : Fin m → M)
    (x : M) :
    Fin.append a₀ (Fin.snoc xs x) =
      (Fin.snoc (Fin.append a₀ xs) x) ∘ Fin.cast (add_assoc k₀ m 1).symm := by
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · have hcast : Fin.cast (add_assoc k₀ m 1).symm (Fin.castAdd (m + 1) j) =
        Fin.castSucc (Fin.castAdd m j) := Fin.ext rfl
    rw [Fin.append_left, Function.comp_apply, hcast, Fin.snoc_castSucc, Fin.append_left]
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · have hcast : Fin.cast (add_assoc k₀ m 1).symm (Fin.natAdd k₀ (Fin.last m)) =
          Fin.last (k₀ + m) := Fin.ext rfl
      rw [Fin.append_right, Fin.snoc_last, Function.comp_apply, hcast, Fin.snoc_last]
    · have hcast : Fin.cast (add_assoc k₀ m 1).symm (Fin.natAdd k₀ j'.castSucc) =
          Fin.castSucc (Fin.natAdd k₀ j') := Fin.ext rfl
      rw [Fin.append_right, Fin.snoc_castSucc, Function.comp_apply, hcast, Fin.snoc_castSucc,
        Fin.append_right]

private lemma realize_term_append_right {M : Type*} [AddCommGroup M] [LE M] {k₀ m : ℕ}
    (t : orderedGroupLanguage.Term (Empty ⊕ Fin m)) (a₀ : Fin k₀ → M) (xs : Fin m → M) :
    t.realize (Sum.elim Empty.elim xs) =
      ∑ i : Fin (k₀ + m),
        termCoeff (t.relabel (Sum.map id (Fin.natAdd k₀))) i • Fin.append a₀ xs i := by
  rw [← realize_eq_sum_termCoeff, Term.realize_relabel]
  congr 1; ext (e | j)
  · exact e.elim
  · simp [Fin.append_right]

private lemma realize_boundedFormula_iff_of_goodTuplePair {G : Type u} {H : Type v}
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]
    [Nontrivial G] [Nontrivial H]
    (hsatG : orderedGroupLanguage.IsLambdaSaturated G (ℵ₁ : Cardinal.{u}))
    (hsatH : orderedGroupLanguage.IsLambdaSaturated H (ℵ₁ : Cardinal.{v}))
    (hdisc : IsDiscretelyOrdered G ↔ IsDiscretelyOrdered H)
    (hregG : IsRegularlyOrdered G) (hregH : IsRegularlyOrdered H)
    (hGp : ∀ p : ℕ, p.Prime → GpIndex G p = GpIndex H p)
    {k₀ : ℕ} (a₀ : Fin k₀ → G) (b₀ : Fin k₀ → H)
    (hanchor : IsDiscretelyOrdered G → ∃ hk : 0 < k₀,
      (0 < a₀ ⟨0, hk⟩ ∧ ∀ z : G, 0 < z → a₀ ⟨0, hk⟩ ≤ z) ∧
      (0 < b₀ ⟨0, hk⟩ ∧ ∀ z : H, 0 < z → b₀ ⟨0, hk⟩ ≤ z)) :
    ∀ {m : ℕ} (φ : orderedGroupLanguage.BoundedFormula Empty m)
      (xs : Fin m → G) (ys : Fin m → H),
      GoodTuplePair G H (Fin.append a₀ xs) (Fin.append b₀ ys) →
      (φ.Realize Empty.elim xs ↔ φ.Realize Empty.elim ys) := by
  intro m φ
  induction φ with
  | falsum => intro _ _ _; exact Iff.rfl
  | equal t₁ t₂ =>
    intro xs ys hab
    change (t₁.realize (Sum.elim Empty.elim xs) = t₂.realize (Sum.elim Empty.elim xs)) ↔
      (t₁.realize (Sum.elim Empty.elim ys) = t₂.realize (Sum.elim Empty.elim ys))
    rw [realize_term_append_right t₁ a₀ xs, realize_term_append_right t₂ a₀ xs,
      realize_term_append_right t₁ b₀ ys, realize_term_append_right t₂ b₀ ys]
    exact hab.sum_eq_sum_iff _ _
  | rel R ts =>
    intro xs ys hab
    rcases R with r | r
    · exact r.elim
    · cases r
      change ((ts 0).realize (Sum.elim Empty.elim xs) ≤
          (ts 1).realize (Sum.elim Empty.elim xs)) ↔
        ((ts 0).realize (Sum.elim Empty.elim ys) ≤ (ts 1).realize (Sum.elim Empty.elim ys))
      rw [realize_term_append_right (ts 0) a₀ xs, realize_term_append_right (ts 1) a₀ xs,
        realize_term_append_right (ts 0) b₀ ys, realize_term_append_right (ts 1) b₀ ys]
      exact hab.sum_le_sum_iff _ _
  | imp f₁ f₂ ih₁ ih₂ =>
    intro xs ys hab
    simp only [BoundedFormula.realize_imp, ih₁ xs ys hab, ih₂ xs ys hab]
  | @all m f ih =>
    intro xs ys hab
    simp only [BoundedFormula.realize_all]
    have hanc' : IsDiscretelyOrdered G → ∃ hk : 0 < k₀ + m,
        (0 < Fin.append a₀ xs ⟨0, hk⟩ ∧ ∀ z : G, 0 < z → Fin.append a₀ xs ⟨0, hk⟩ ≤ z) ∧
        (0 < Fin.append b₀ ys ⟨0, hk⟩ ∧ ∀ z : H, 0 < z → Fin.append b₀ ys ⟨0, hk⟩ ≤ z) := by
      intro hg
      obtain ⟨hk₀, heG, heH⟩ := hanchor hg
      refine ⟨Nat.lt_of_lt_of_le hk₀ (Nat.le_add_right k₀ m), ?_⟩
      have h0 : (⟨0, Nat.lt_of_lt_of_le hk₀ (Nat.le_add_right k₀ m)⟩ : Fin (k₀ + m)) =
          Fin.castAdd m ⟨0, hk₀⟩ := Fin.ext rfl
      rw [h0, Fin.append_left, Fin.append_left]
      exact ⟨heG, heH⟩
    constructor
    · intro hx y
      have hancH : IsDiscretelyOrdered H → ∃ hk : 0 < k₀ + m,
          (0 < Fin.append b₀ ys ⟨0, hk⟩ ∧ ∀ z : H, 0 < z → Fin.append b₀ ys ⟨0, hk⟩ ≤ z) ∧
          (0 < Fin.append a₀ xs ⟨0, hk⟩ ∧ ∀ z : G, 0 < z → Fin.append a₀ xs ⟨0, hk⟩ ≤ z) :=
        fun hh ↦ let ⟨hk, ha, hb⟩ := hanc' (hdisc.mpr hh); ⟨hk, hb, ha⟩
      obtain ⟨x, hx'⟩ := exists_goodTuplePair_snoc_of_isLambdaSaturated hsatG hdisc.symm hregG
        (fun p hp ↦ (hGp p hp).symm) hab.symm hancH y
      have hab' : GoodTuplePair G H (Fin.append a₀ (Fin.snoc xs x))
          (Fin.append b₀ (Fin.snoc ys y)) := by
        rw [fin_append_snoc_eq, fin_append_snoc_eq]
        exact hx'.symm.comp_equiv (finCongr (add_assoc k₀ m 1).symm)
      exact (ih (Fin.snoc xs x) (Fin.snoc ys y) hab').mp (hx x)
    · intro hy x
      obtain ⟨y, hy'⟩ := exists_goodTuplePair_snoc_of_isLambdaSaturated hsatH hdisc hregH
        hGp hab hanc' x
      have hab' : GoodTuplePair G H (Fin.append a₀ (Fin.snoc xs x))
          (Fin.append b₀ (Fin.snoc ys y)) := by
        rw [fin_append_snoc_eq, fin_append_snoc_eq]
        exact hy'.comp_equiv (finCongr (add_assoc k₀ m 1).symm)
      exact (ih (Fin.snoc xs x) (Fin.snoc ys y) hab').mpr (hy y)

private lemma elementarilyEquivalent_of_isRegularlyOrdered_of_saturated {G : Type u} {H : Type v}
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]
    [Nontrivial G] [Nontrivial H]
    (hsatG : orderedGroupLanguage.IsLambdaSaturated G (ℵ₁ : Cardinal.{u}))
    (hsatH : orderedGroupLanguage.IsLambdaSaturated H (ℵ₁ : Cardinal.{v}))
    (hdisc : IsDiscretelyOrdered G ↔ IsDiscretelyOrdered H)
    (hregG : IsRegularlyOrdered G) (hregH : IsRegularlyOrdered H)
    (hGp : ∀ p : ℕ, p.Prime → GpIndex G p = GpIndex H p) :
    G ≅[orderedGroupLanguage] H := by
  rw [elementarilyEquivalent_iff]
  intro σ
  suffices h : BoundedFormula.Realize σ Empty.elim (![] : Fin 0 → G) ↔
      BoundedFormula.Realize σ Empty.elim (![] : Fin 0 → H) by
    dsimp only [Sentence.Realize, Formula.Realize]; convert h
  by_cases hg : IsDiscretelyOrdered G
  · obtain ⟨eG, heG⟩ := hg
    obtain ⟨eH, heH⟩ := hdisc.mp ⟨eG, heG⟩
    have ha : Fin.append ![eG] (![] : Fin 0 → G) = ![eG] ∘ finCongr (Nat.add_zero 1) := by
      ext i; fin_cases i; rfl
    have hb : Fin.append ![eH] (![] : Fin 0 → H) = ![eH] ∘ finCongr (Nat.add_zero 1) := by
      ext i; fin_cases i; rfl
    have hab : GoodTuplePair G H (Fin.append ![eG] (![] : Fin 0 → G))
        (Fin.append ![eH] (![] : Fin 0 → H)) := by
      rw [ha, hb]
      exact (goodTuplePair_leastPos_singleton heG heH).comp_equiv (finCongr (Nat.add_zero 1))
    exact realize_boundedFormula_iff_of_goodTuplePair hsatG hsatH hdisc hregG hregH hGp
      ![eG] ![eH] (fun _ ↦ ⟨Nat.one_pos, heG, heH⟩) σ ![] ![] hab
  · exact realize_boundedFormula_iff_of_goodTuplePair hsatG hsatH hdisc hregG hregH hGp
      (![] : Fin 0 → G) (![] : Fin 0 → H) (fun hg' ↦ absurd hg' hg) σ ![] ![]
      (goodTuplePair_finZero G H _ _)

end FormulaBackAndForth

/-- **Robinson--Zakon Elementary Equivalence Theorem**: Two nontrivial regularly ordered abelian
groups are elementarily equivalent in `orderedGroupLanguage` whenever they agree on discreteness
and have identical prime congruence indices `GpIndex · p` for all primes `p`. -/
theorem elementarilyEquivalent_of_isRegularlyOrdered {G : Type u} {H : Type v}
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]
    [Nontrivial G] [Nontrivial H]
    (hdisc : IsDiscretelyOrdered G ↔ IsDiscretelyOrdered H)
    (hregG : IsRegularlyOrdered G) (hregH : IsRegularlyOrdered H)
    (hGp : ∀ p : ℕ, p.Prime → GpIndex G p = GpIndex H p) :
    @ElementarilyEquivalent orderedGroupLanguage G H
      (orderedGroupStructure G) (orderedGroupStructure H) := by
  obtain ⟨G', acgG', loG', oamG', hsatG', hGG', hntG'⟩ :=
    exists_aleph1Saturated_orderedGroup_extension G
  obtain ⟨H', acgH', loH', oamH', hsatH', hHH', hntH'⟩ :=
    exists_aleph1Saturated_orderedGroup_extension H
  have : Nontrivial G' := hntG' inferInstance
  have : Nontrivial H' := hntH' inferInstance
  have hdisc' : IsDiscretelyOrdered G' ↔ IsDiscretelyOrdered H' :=
    (isDiscretelyOrdered_iff_of_elementarilyEquivalent hGG').symm.trans
      (hdisc.trans (isDiscretelyOrdered_iff_of_elementarilyEquivalent hHH'))
  have hregG' : IsRegularlyOrdered G' :=
    (isRegularlyOrdered_iff_of_elementarilyEquivalent hGG').mp hregG
  have hregH' : IsRegularlyOrdered H' :=
    (isRegularlyOrdered_iff_of_elementarilyEquivalent hHH').mp hregH
  have hGp' : ∀ p : ℕ, p.Prime → GpIndex G' p = GpIndex H' p := fun p hp ↦
    (gpIndex_eq_of_elementarilyEquivalent hGG' p).symm.trans
      ((hGp p hp).trans (gpIndex_eq_of_elementarilyEquivalent hHH' p))
  let _ : orderedGroupLanguage.Structure G := orderedGroupStructure G
  let _ : orderedGroupLanguage.Structure G' := orderedGroupStructure G'
  let _ : orderedGroupLanguage.Structure H := orderedGroupStructure H
  let _ : orderedGroupLanguage.Structure H' := orderedGroupStructure H'
  have hG'H' := @elementarilyEquivalent_of_isRegularlyOrdered_of_saturated G' H'
    acgG' loG' oamG' acgH' loH' oamH' _ _ hsatG' hsatH' hdisc' hregG' hregH' hGp'
  exact hGG'.trans (hG'H'.trans hHH'.symm)

/-- Any two `Subsingleton` ordered abelian groups are elementarily equivalent in
`orderedGroupLanguage`. -/
theorem elementarilyEquivalent_of_subsingleton {G : Type u} {H : Type v}
    [AddCommGroup G] [LinearOrder G] [AddCommGroup H] [LinearOrder H]
    [Subsingleton G] [Subsingleton H] :
    @ElementarilyEquivalent orderedGroupLanguage G H
      (orderedGroupStructure G) (orderedGroupStructure H) := by
  let _ : orderedGroupLanguage.Structure G := orderedGroupStructure G
  let _ : orderedGroupLanguage.Structure H := orderedGroupStructure H
  let e : G ≃[orderedGroupLanguage] H :=
    { toEquiv :=
        { toFun := fun _ ↦ 0
          invFun := fun _ ↦ 0
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _ }
      map_fun' := fun {_} _ _ ↦ Subsingleton.elim _ _
      map_rel' := fun {_} R x ↦ by
        rcases R with r | r
        · exact r.elim
        · cases r
          change (0 : H) ≤ 0 ↔ x 0 ≤ x 1
          exact ⟨fun _ ↦ le_of_eq (Subsingleton.elim _ _),
            fun _ ↦ le_of_eq (Subsingleton.elim _ _)⟩ }
  exact e.toElementaryEmbedding.elementarilyEquivalent

/-- Exact characterization of elementary equivalence between nontrivial regularly ordered abelian
groups. -/
theorem elementarilyEquivalent_iff_of_isRegularlyOrdered {G : Type u} {H : Type v}
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]
    [Nontrivial G] [Nontrivial H]
    (hregG : IsRegularlyOrdered G) (hregH : IsRegularlyOrdered H) :
    @ElementarilyEquivalent orderedGroupLanguage G H
        (orderedGroupStructure G) (orderedGroupStructure H) ↔
      (IsDiscretelyOrdered G ↔ IsDiscretelyOrdered H) ∧
        (∀ p : ℕ, p.Prime → GpIndex G p = GpIndex H p) :=
  ⟨fun hGH ↦ ⟨isDiscretelyOrdered_iff_of_elementarilyEquivalent hGH,
      fun p _ ↦ gpIndex_eq_of_elementarilyEquivalent hGH p⟩,
    fun ⟨hdisc, hGp⟩ ↦ elementarilyEquivalent_of_isRegularlyOrdered hdisc hregG hregH hGp⟩

end MainEquivalence

/-! ### 5. Concrete Witnesses: `ℤ`, `ℚ`, and Subgroups of `ℚ` -/

section ConcreteWitnesses

private lemma pigeonhole_emod {n : ℕ} (hn : 0 < n) (z : Fin (n + 1) → ℤ) :
    ∃ i j : Fin (n + 1), i ≠ j ∧ ∃ q : ℤ, z i - z j = (n : ℤ) * q := by
  have hn_pos : (0 : ℤ) < n := by exact_mod_cast hn
  let r : Fin (n + 1) → Fin n := fun i ↦ ⟨(z i % (n : ℤ)).toNat, by
    have hnn := Int.toNat_of_nonneg (Int.emod_nonneg (z i) hn_pos.ne')
    exact_mod_cast (hnn ▸ Int.emod_lt_of_pos (z i) hn_pos)⟩
  have hni : ¬ Function.Injective r := fun hinj ↦ by
    have := Fintype.card_le_of_injective r hinj; simp at this
  simp only [Function.Injective, not_forall] at hni
  obtain ⟨i, j, hij, hne⟩ := hni
  have hmod : z i % (n : ℤ) = z j % (n : ℤ) := by
    have hv := congrArg Fin.val hij; dsimp [r] at hv
    have hi := Int.toNat_of_nonneg (Int.emod_nonneg (z i) hn_pos.ne')
    have hj := Int.toNat_of_nonneg (Int.emod_nonneg (z j) hn_pos.ne')
    omega
  refine ⟨i, j, hne, z i / n - z j / n, ?_⟩
  linarith [Int.mul_ediv_add_emod (z i) n, Int.mul_ediv_add_emod (z j) n]

/-- The integers `ℤ` form a regularly discrete ordered abelian group. -/
theorem isRegularlyDiscrete_int : IsRegularlyDiscrete ℤ := by
  have hdisc : IsDiscretelyOrdered ℤ := ⟨1, zero_lt_one, fun x hx ↦ Int.add_one_le_iff.mpr hx⟩
  refine ⟨hdisc, fun p hp ↦ hdisc.gpIndex_eq_of_le hp.pos ?_⟩
  rw [gpIndex_le_iff_forall_exists_congr]
  intro f; obtain ⟨i, j, hne, q, hq⟩ := pigeonhole_emod hp.pos f
  exact ⟨i, j, hne, q, by rw [← natCast_zsmul, smul_eq_mul, hq]⟩

/-- The rationals `ℚ` form a regularly dense ordered abelian group. -/
theorem isRegularlyDense_rat : IsRegularlyDense ℚ := by
  intro n hn a b hab
  refine ⟨(a + b) / 2, by linarith, by linarith, ((a + b) / 2) / n, ?_⟩
  rw [nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]

/-- `ℤ` and `ℚ` are not elementarily equivalent in `orderedGroupLanguage`. -/
theorem not_elementarilyEquivalent_int_rat :
    ¬ @ElementarilyEquivalent orderedGroupLanguage ℤ ℚ
        (orderedGroupStructure ℤ) (orderedGroupStructure ℚ) := fun h ↦
  (isRegularlyDiscrete_int.1).not_isRegularlyDense
    ((isRegularlyDense_iff_of_elementarilyEquivalent h).mpr isRegularlyDense_rat)

private lemma exists_cyclic_gen_two_rat (S : AddSubgroup ℚ) (x y : S) :
    ∃ (g : S) (u v : ℤ), x = u • g ∧ y = v • g := by
  by_cases hx0 : x = 0
  · exact ⟨y, 0, 1, by simp [hx0], by simp⟩
  · by_cases hy0 : y = 0
    · exact ⟨x, 1, 0, by simp, by simp [hy0]⟩
    · let d₁ : ℕ := (x : ℚ).den; let d₂ : ℕ := (y : ℚ).den
      let a : ℤ := (x : ℚ).num * (d₂ : ℤ); let b : ℤ := (y : ℚ).num * (d₁ : ℤ)
      let D : ℕ := d₁ * d₂
      have hD : (D : ℚ) ≠ 0 := by positivity
      have clear_den : ∀ (w : ℚ) (dw : ℕ), ((w.num * (dw : ℤ) : ℤ) : ℚ) =
          (w.den * dw : ℕ) * w := fun w dw ↦ by
        have hdw : (w.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr w.den_nz
        push_cast; conv_rhs => rhs; rw [← Rat.num_div_den w]
        field_simp
      have ha : (a : ℚ) = (D : ℚ) * (x : ℚ) := clear_den (x : ℚ) d₂
      have hb : (b : ℚ) = (D : ℚ) * (y : ℚ) := by
        dsimp only [D]; rw [Nat.mul_comm d₁ d₂]; exact clear_den (y : ℚ) d₁
      let g : S := Int.gcdA a b • x + Int.gcdB a b • y
      have hg_rat : (D : ℚ) * (g : ℚ) = (Int.gcd a b : ℚ) := by
        have hbezQ : (Int.gcd a b : ℚ) = (a : ℚ) * Int.gcdA a b + (b : ℚ) * Int.gcdB a b := by
          exact_mod_cast Int.gcd_eq_gcd_ab a b
        rw [hbezQ, ha, hb]
        simp only [g, AddSubgroup.coe_add, AddSubgroupClass.coe_zsmul, zsmul_eq_mul]; ring
      obtain ⟨u, hu⟩ := Int.gcd_dvd_left a b; obtain ⟨v, hv⟩ := Int.gcd_dvd_right a b
      have hscale : ∀ (s : S) (m : ℤ),
          (D : ℚ) * (s : ℚ) = (Int.gcd a b : ℚ) * (m : ℚ) → s = m • g :=
        fun s m hs ↦ Subtype.ext <| mul_left_cancel₀ hD <| by
        rw [hs, ← hg_rat]; simp only [AddSubgroupClass.coe_zsmul, zsmul_eq_mul]; ring
      exact ⟨g, u, v, hscale x u (by rw [← ha]; exact_mod_cast hu),
        hscale y v (by rw [← hb]; exact_mod_cast hv)⟩

private lemma exists_cyclic_gen_fin_rat (S : AddSubgroup ℚ) :
    ∀ (m : ℕ) (f : Fin m → S), ∃ g : S, ∀ i : Fin m, ∃ z : ℤ, f i = z • g
  | 0, _ => ⟨0, fun i ↦ Fin.elim0 i⟩
  | m + 1, f => by
    obtain ⟨g₀, hg₀⟩ := exists_cyclic_gen_fin_rat S m (Fin.tail f)
    obtain ⟨g, u, v, hg₀_eq, hf0_eq⟩ := exists_cyclic_gen_two_rat S g₀ (f 0)
    refine ⟨g, fun i ↦ Fin.cases ⟨v, hf0_eq⟩ (fun j ↦ ?_) i⟩
    obtain ⟨z, hz⟩ := hg₀ j
    exact ⟨z * u, by change Fin.tail f j = (z * u) • g; rw [hz, hg₀_eq, mul_zsmul]⟩

/-- Every additive subgroup `S : AddSubgroup ℚ` has congruence index `GpIndex S n ≤ n` for all
positive `n : ℕ`. -/
theorem addSubgroup_rat_gpIndex_le (S : AddSubgroup ℚ) {n : ℕ} (hn : 0 < n) :
    GpIndex S n ≤ n := by
  rw [gpIndex_le_iff_forall_exists_congr]
  intro f; obtain ⟨g, hg⟩ := exists_cyclic_gen_fin_rat S (n + 1) f
  choose z hz using hg
  obtain ⟨i, j, hne, q, hq⟩ := pigeonhole_emod hn z
  refine ⟨i, j, hne, q • g, ?_⟩
  rw [hz i, hz j, sub_eq_add_neg, ← sub_zsmul, hq, ← natCast_zsmul, smul_smul]

private lemma exists_small_pos_of_not_discretelyOrdered_rat {S : AddSubgroup ℚ}
    (hndisc : ¬ IsDiscretelyOrdered S) {e₀ : S} (he₀ : 0 < e₀) :
    ∀ k : ℕ, ∃ e : S, 0 < e ∧ (2 ^ k : ℚ) * (e : ℚ) ≤ (e₀ : ℚ)
  | 0 => ⟨e₀, he₀, by simp⟩
  | k + 1 => by
    obtain ⟨e, he, hle⟩ := exists_small_pos_of_not_discretelyOrdered_rat hndisc he₀ k
    have hnot_min : ¬ ∀ x : S, 0 < x → e ≤ x := fun hmin ↦ hndisc ⟨e, he, hmin⟩
    push Not at hnot_min; obtain ⟨e', he'0, he'lt⟩ := hnot_min
    let e'' : S := if e' ≤ e - e' then e' else e - e'
    have he''0 : 0 < e'' := by dsimp [e'']; split_ifs <;> [exact he'0; exact sub_pos.mpr he'lt]
    have he''2 : (2 : ℚ) * (e'' : ℚ) ≤ (e : ℚ) := by
      have hcoe : ((e - e' : S) : ℚ) = (e : ℚ) - (e' : ℚ) := rfl
      dsimp [e'']; split_ifs with h
      · have hq : (e' : ℚ) ≤ (e : ℚ) - (e' : ℚ) := h; linarith
      · have hq : (e : ℚ) - (e' : ℚ) < (e' : ℚ) := not_le.mp h; linarith
    refine ⟨e'', he''0, le_trans ?_ hle⟩
    rw [pow_succ, mul_assoc]; exact mul_le_mul_of_nonneg_left he''2 (by positivity)

/-- Every additive subgroup `S : AddSubgroup ℚ` is regularly ordered. -/
theorem addSubgroup_rat_isRegularlyOrdered (S : AddSubgroup ℚ) : IsRegularlyOrdered S := by
  by_cases hdisc : IsDiscretelyOrdered S
  · exact Or.inl ⟨hdisc, fun p hp ↦
      hdisc.gpIndex_eq_of_le hp.pos (addSubgroup_rat_gpIndex_le S hp.pos)⟩
  · refine Or.inr fun n hn a b hab ↦ ?_
    obtain ⟨e, he0, hle⟩ :=
      exists_small_pos_of_not_discretelyOrdered_rat hdisc (sub_pos.mpr hab) n
    have hn_lt : (n : ℚ) < (2 ^ n : ℚ) := by exact_mod_cast Nat.lt_two_pow_self
    let step : S := n • e
    have hstep_eq : (step : ℚ) = (n : ℚ) * (e : ℚ) := by dsimp [step]; rw [nsmul_eq_mul]
    have hstep0 : (0 : ℚ) < (step : ℚ) := by
      rw [hstep_eq]; exact mul_pos (by exact_mod_cast hn) he0
    have hstep_lt : (step : ℚ) < (b : ℚ) - (a : ℚ) := by
      calc (step : ℚ) = (n : ℚ) * (e : ℚ) := hstep_eq
        _ < (2 ^ n : ℚ) * (e : ℚ) := mul_lt_mul_of_pos_right hn_lt he0
        _ ≤ ((b - a : S) : ℚ) := hle
        _ = (b : ℚ) - (a : ℚ) := by simp
    let m : ℤ := Int.floor ((a : ℚ) / (step : ℚ)) + 1
    have hcast : (m : ℚ) = (Int.floor ((a : ℚ) / (step : ℚ)) : ℚ) + 1 := by push_cast [m]; rfl
    have h1 : (a : ℚ) < (m : ℚ) * (step : ℚ) := by
      rw [hcast]; exact (div_lt_iff₀ hstep0).mp (Int.lt_floor_add_one _)
    have h2 : (m : ℚ) * (step : ℚ) < (b : ℚ) := by
      have hle' := (le_div_iff₀ hstep0).mp (Int.floor_le ((a : ℚ) / (step : ℚ)))
      rw [hcast, add_mul, one_mul]; linarith
    refine ⟨m • step, h1, h2, m • e, ?_⟩
    rw [← natCast_zsmul, smul_smul, mul_comm, ← smul_smul, natCast_zsmul]

end ConcreteWitnesses

end FirstOrder.Language
