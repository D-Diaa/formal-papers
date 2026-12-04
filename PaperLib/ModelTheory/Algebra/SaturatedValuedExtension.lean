/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Algebra.ValuedField
public import PaperLib.ModelTheory.Saturation.Defs
public import PaperLib.RingTheory.Valuation.Defectless

import PaperLib.ModelTheory.Algebra.TameHenselianPCFCore.TameAKESat
import PaperLib.ModelTheory.Saturation.SpecialModel
import Mathlib.Algebra.Field.ZMod
import Mathlib.ModelTheory.Skolem

/-!
# Saturated Extensions, Value-Group Embeddings, and Residue Embeddings for Valued Fields

This module develops model-theoretic and algebraic extension tools for valued fields under standard
Lean axioms, supporting back-and-forth arguments and embedding lemmas in $\aleph_1$-saturated
valued fields:

1. **Saturated elementary extensions and downward Löwenheim–Skolem**:
   - `PaperLib.FirstOrder.ValuedField.exists_aleph1_saturated_valElemEmbedding`: every valued field
     `(K, A)` admits an $\mathcal{L}_{\mathrm{val}}$-elementary embedding into an
     $\aleph_1$-saturated valued field `(K', A')`.
   - `PaperLib.FirstOrder.ValuedField.exists_countable_valElemSub`: every nontrivial valued field
     `(K, A)` (`A ≠ ⊤`) contains a countable elementary subfield `(E, A ∩ E)` containing any given
     countable subset.
2. **Divisible value-group order-embedding extensions**:
   - `PaperLib.FirstOrder.ValuedField.exists_valGroup_map_of_comap` and
     `PaperLib.FirstOrder.ValuedField.exists_valGroup_sub_map`: valuation-preserving field
     embeddings induce compatible order-preserving value-group embeddings and divisible-subgroup
     transfer maps.
   - `PaperLib.FirstOrder.ValuedField.exists_divisible_subgroup_step`: one-step divisible-hull
     extension of an order-preserving group embedding across a realized cut.
   - `PaperLib.FirstOrder.ValuedField.exists_valueGroup_orderEmb_extend`: extension of an
     order-preserving embedding from a divisible subgroup of a countable divisible linearly ordered
     abelian group into the value group of an $\aleph_1$-saturated nontrivial valued field with
     divisible value group.
3. **Partial-elementary residue-field extensions, prime-field embeddings, and valuation formulas**:
   - `PaperLib.FirstOrder.ValuedField.residueSubfieldMap` and
     `PaperLib.FirstOrder.ValuedField.exists_residue_partialElem_extend`: extending a partial
     $\mathcal{L}_{\mathrm{ring}}$-elementary map on residue fields to a countable subfield inside
     an $\aleph_1$-saturated valued field.
   - `PaperLib.FirstOrder.ValuedField.exists_realize_of_finset_sat`,
     `PaperLib.FirstOrder.ValuedField.valLtForm`,
     `PaperLib.FirstOrder.ValuedField.realize_valuedRing_term_sub`, and
     `PaperLib.FirstOrder.ValuedField.exists_primeField_embed_equalChar`: realizing finitely
     satisfiable countable 1-types, expressing strict valuation inequalities in
     $\mathcal{L}_{\mathrm{val}}$, evaluating terms on isomorphic subfields, and constructing
     compatible prime-field embeddings in equal characteristic.

## References

- W. Hodges, *Model Theory*, Encyclopedia of Mathematics and its Applications **42**, Cambridge
  University Press, 1993, DOI `10.1017/CBO9780511551574`, Chapters 3 and 10.
- F.-V. Kuhlmann, *The algebra and model theory of tame valued fields*, J. Reine Angew. Math.
  **719** (2016), 1–43, DOI `10.1515/crelle-2014-0029`, Sections 6–7.
-/

public section

noncomputable section

universe u v w

open FirstOrder FirstOrder.Language FirstOrder.ValuedField IsLocalRing Cardinal

namespace PaperLib.FirstOrder.ValuedField

private lemma card_valuedRing_le_aleph0 : Language.valuedRing.card ≤ ℵ₀ := by
  have hfun : Countable (Σ n, Language.valuedRing.Functions n) :=
    Function.Injective.countable (f := fun ⟨_, f⟩ ↦ match f with
      | Sum.inr e => Empty.elim e | Sum.inl .zero => (0 : Fin 5) | Sum.inl .one => 1
      | Sum.inl .neg => 2 | Sum.inl .add => 3 | Sum.inl .mul => 4) (fun ⟨_, a⟩ ⟨_, b⟩ h ↦ by
        rcases a with f₁ | e
        · rcases b with f₂ | e
          · cases f₁ <;> cases f₂ <;> simp at h <;> rfl
          · exact Empty.elim e
        · exact Empty.elim e)
  have hrel : Countable (Σ n, Language.valuedRing.Relations n) :=
    Function.Injective.countable (f := fun _ : Σ n, Language.valuedRing.Relations n ↦ ())
      (fun ⟨n₁, a⟩ ⟨n₂, b⟩ _ ↦ by
        rcases a with e | r₁; · exact Empty.elim e
        rcases b with e | r₂; · exact Empty.elim e
        rcases n₁ with _ | _ | _ <;> [exact Empty.elim r₁; skip; exact Empty.elim r₁]
        rcases n₂ with _ | _ | _ <;> [exact Empty.elim r₂; skip; exact Empty.elim r₂]
        cases r₁; cases r₂; rfl)
  exact Cardinal.add_le_of_le le_rfl Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0

/-! ### 1. Saturated Elementary Extensions and Downward Löwenheim–Skolem -/

/-- Every valued field `(K, A)` admits an $\mathcal{L}_{\mathrm{val}}$-elementary embedding into an
$\aleph_1$-saturated valued field `(K', A')` in the same universe. -/
theorem exists_aleph1_saturated_valElemEmbedding {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) :
    ∃ (K' : Type u) (_ : _root_.Field K') (A' : ValuationSubring K')
      (_ : @Language.ElementaryEmbedding Language.valuedRing K K'
        (valStructure A) (valStructure A')),
      @Language.IsLambdaSaturated Language.valuedRing K' (valStructure A') (Order.succ ℵ₀) := by
  let _ := valStructure A
  have hL : Cardinal.lift.{u} Language.valuedRing.card ≤ Cardinal.lift.{0} (ℵ₀ : Cardinal.{u}) := by
    simpa using Cardinal.lift_le.{u}.mpr card_valuedRing_le_aleph0
  obtain ⟨K', S', e, hsat, _⟩ := exists_elementaryEmbedding_isLambdaSaturated_card_le
    Language.valuedRing K (ℵ₀ : Cardinal.{u}) le_rfl hL
  have _ : @Theory.Model Language.valuedRing K' S' Theory.valuedField :=
    (e.elementarilyEquivalent.theory_model_iff (T := Theory.valuedField)).mp (model_valuedField A)
  let _ : _root_.Field K' := fieldOfModelValuedField K'
  let A' : ValuationSubring K' := valuationSubringOfModel K'
  have hS : valStructure A' = S' := valStructure_valuationSubringOfModel K'
  exact ⟨K', inferInstance, A', by rw [hS]; exact e, by rwa [hS]⟩

/-- Every nontrivial valued field (`A ≠ ⊤`) has infinite underlying carrier. -/
theorem infinite_of_ne_top {K : Type u} [_root_.Field K] {A : ValuationSubring K}
    (hA : A ≠ ⊤) : Infinite K := by
  by_contra hfin
  have _ : Finite K := not_infinite_iff_finite.mp hfin
  apply hA
  ext x
  simp only [_root_.ValuationSubring.mem_top, iff_true]
  by_cases hx0 : x = 0
  · exact hx0 ▸ A.zero_mem
  · obtain ⟨k, hk_pos, hpow⟩ : ∃ k : ℕ, 0 < k ∧ x ^ k = 1 :=
      ⟨orderOf (Units.mk0 x hx0), orderOf_pos (Units.mk0 x hx0),
        congrArg Units.val (pow_orderOf_eq_one (Units.mk0 x hx0))⟩
    have hle1 : A.valuation x ≤ 1 := by
      by_contra hgt
      have h1 : 1 < A.valuation x := lt_of_not_ge hgt
      have hpow_gt : 1 < A.valuation x ^ k := one_lt_pow₀ h1 hk_pos.ne'
      rw [← map_pow, hpow, map_one] at hpow_gt
      exact lt_irrefl _ hpow_gt
    exact (A.valuation_le_one_iff x).mp hle1

/-- The underlying field homomorphism of an $\mathcal{L}_{\mathrm{val}}$-elementary embedding. -/
def ringHomOfValElemEmb {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (e : @Language.ElementaryEmbedding Language.valuedRing K L
      (valStructure A) (valStructure B)) : K →+* L :=
  let _ := valStructure A; let _ := valStructure B
  let _ := FirstOrder.Ring.compatibleRingOfRing K; let _ := FirstOrder.Ring.compatibleRingOfRing L
  { toFun := e
    map_one' := by
      have h := e.toEmbedding.map_fun (Sum.inl FirstOrder.Ring.oneFunc :
        Language.valuedRing.Constants) Fin.elim0
      rw [valStructure_funMap_inl A, valStructure_funMap_inl B] at h
      simpa [FirstOrder.Ring.CompatibleRing.funMap_one] using h
    map_mul' := fun x y ↦ by
      have h := e.toEmbedding.map_fun (Sum.inl FirstOrder.Ring.mulFunc :
        Language.valuedRing.Functions 2) ![x, y]
      rw [valStructure_funMap_inl A, valStructure_funMap_inl B] at h
      simpa [FirstOrder.Ring.CompatibleRing.funMap_mul] using h
    map_zero' := by
      have h := e.toEmbedding.map_fun (Sum.inl FirstOrder.Ring.zeroFunc :
        Language.valuedRing.Constants) Fin.elim0
      rw [valStructure_funMap_inl A, valStructure_funMap_inl B] at h
      simpa [FirstOrder.Ring.CompatibleRing.funMap_zero] using h
    map_add' := fun x y ↦ by
      have h := e.toEmbedding.map_fun (Sum.inl FirstOrder.Ring.addFunc :
        Language.valuedRing.Functions 2) ![x, y]
      rw [valStructure_funMap_inl A, valStructure_funMap_inl B] at h
      simpa [FirstOrder.Ring.CompatibleRing.funMap_add] using h }

@[simp]
theorem ringHomOfValElemEmb_apply {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (e : @Language.ElementaryEmbedding Language.valuedRing K L
      (valStructure A) (valStructure B)) (x : K) :
    ringHomOfValElemEmb e x = e x := by
  rfl

/-- An $\mathcal{L}_{\mathrm{val}}$-elementary embedding pulls back the target valuation subring
to the source valuation subring. -/
theorem comap_ringHomOfValElemEmb {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (e : @Language.ElementaryEmbedding Language.valuedRing K L
      (valStructure A) (valStructure B)) :
    B.comap (ringHomOfValElemEmb e) = A := by
  let _ := valStructure A; let _ := valStructure B
  ext x
  have h := e.toEmbedding.map_rel Language.valuedRing.valRel ![x]
  rw [valStructure_relMap_valRel B, valStructure_relMap_valRel A] at h
  simpa using h

/-- **Downward Löwenheim–Skolem for nontrivial valued fields**: any countable subset `s` of a
nontrivial valued field `(K, A)` is contained in a countable subfield `E ≤ K` whose induced
valued-field structure `(E, A ∩ E)` embeds elementarily into `(K, A)`. -/
theorem exists_countable_valElemSub {K : Type u} [_root_.Field K] {A : ValuationSubring K}
    (hA_ne : A ≠ ⊤) (s : Set K) [Countable s] :
    ∃ (E : Subfield K) (_ : Countable E),
      s ⊆ (E : Set K) ∧
      ∃ e : @Language.ElementaryEmbedding Language.valuedRing E K
          (valStructure (A.comap E.subtype)) (valStructure A),
        ∀ x : E, e x = x.1 := by
  let _ := valStructure A
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  have _ : Infinite K := infinite_of_ne_top hA_ne
  obtain ⟨S, hsub, hcard⟩ := Language.exists_elementarySubstructure_card_eq Language.valuedRing s
    (ℵ₀ : Cardinal.{u}) le_rfl (by simp [Cardinal.mk_le_aleph0])
    ((Cardinal.lift_le.{u}.mpr card_valuedRing_le_aleph0).trans_eq (by simp))
    (by simp [Cardinal.aleph0_le_mk])
  have hS_cnt : Countable S :=
    Cardinal.mk_le_aleph0_iff.mp (by rw [← Cardinal.lift_le.{u, u}, hcard])
  let E : Subfield K :=
    { carrier := (S : Set K)
      zero_mem' := by
        change (0 : K) ∈ S.toSubstructure
        have h := S.toSubstructure.fun_mem (n := 0) (Sum.inl FirstOrder.Ring.zeroFunc) Fin.elim0
        rw [valStructure_funMap_inl A] at h
        simpa [FirstOrder.Ring.CompatibleRing.funMap_zero] using h
      one_mem' := by
        change (1 : K) ∈ S.toSubstructure
        have h := S.toSubstructure.fun_mem (n := 0) (Sum.inl FirstOrder.Ring.oneFunc) Fin.elim0
        rw [valStructure_funMap_inl A] at h
        simpa [FirstOrder.Ring.CompatibleRing.funMap_one] using h
      add_mem' := fun {a b} ha hb ↦ by
        change a + b ∈ S.toSubstructure
        have h := S.toSubstructure.fun_mem (n := 2) (Sum.inl FirstOrder.Ring.addFunc) ![a, b]
          (fun i ↦ by fin_cases i <;> assumption)
        rw [valStructure_funMap_inl A] at h
        simpa [FirstOrder.Ring.CompatibleRing.funMap_add] using h
      mul_mem' := fun {a b} ha hb ↦ by
        change a * b ∈ S.toSubstructure
        have h := S.toSubstructure.fun_mem (n := 2) (Sum.inl FirstOrder.Ring.mulFunc) ![a, b]
          (fun i ↦ by fin_cases i <;> assumption)
        rw [valStructure_funMap_inl A] at h
        simpa [FirstOrder.Ring.CompatibleRing.funMap_mul] using h
      neg_mem' := fun {a} ha ↦ by
        change -a ∈ S.toSubstructure
        have h := S.toSubstructure.fun_mem (n := 1) (Sum.inl FirstOrder.Ring.negFunc) ![a]
          (fun i ↦ by fin_cases i; exact ha)
        rw [valStructure_funMap_inl A] at h
        simpa [FirstOrder.Ring.CompatibleRing.funMap_neg] using h
      inv_mem' := fun {a} ha ↦ by
        by_cases h0 : a = 0
        · subst h0; rw [inv_zero]
          change (0 : K) ∈ S.toSubstructure
          have h := S.toSubstructure.fun_mem (n := 0) (Sum.inl FirstOrder.Ring.zeroFunc) Fin.elim0
          rw [valStructure_funMap_inl A] at h
          simpa [FirstOrder.Ring.CompatibleRing.funMap_zero] using h
        · let φ : Language.valuedRing.Formula Unit :=
            ∃' (ringTerm ((Term.var (Sum.inl ()) : Language.ring.Term (Unit ⊕ Fin 1)) * &0) ='
              ringTerm 1)
          have hK : @Formula.Realize _ K (valStructure A) _ φ (fun _ ↦ a) := by
            rw [Formula.Realize, BoundedFormula.realize_ex]; refine ⟨a⁻¹, ?_⟩
            change a * a⁻¹ = 1; exact mul_inv_cancel₀ h0
          have hS' := (S.subtype.map_formula φ (fun _ ↦ ⟨a, ha⟩)).mp hK
          rw [Formula.Realize, BoundedFormula.realize_ex] at hS'
          obtain ⟨⟨b, hb⟩, hmul⟩ := hS'
          have hmul' : a * b = 1 := congrArg Subtype.val hmul
          rwa [show a⁻¹ = b from inv_eq_of_mul_eq_one_right hmul'] }
  have hStr : (inferInstance : Language.valuedRing.Structure S) =
      valStructure (A.comap E.subtype) := by
    let _ := FirstOrder.Ring.compatibleRingOfRing E
    ext n f xs
    · rcases f with f | e
      · change ((valStructure A).funMap (Sum.inl f) (fun i ↦ (xs i : K))) =
          (((valStructure (A.comap E.subtype)).funMap (Sum.inl f) xs : E) : K)
        rw [valStructure_funMap_inl A, valStructure_funMap_inl (A.comap E.subtype)]
        cases f <;> simp only [FirstOrder.Ring.CompatibleRing.funMap_add,
          FirstOrder.Ring.CompatibleRing.funMap_mul, FirstOrder.Ring.CompatibleRing.funMap_neg,
          FirstOrder.Ring.CompatibleRing.funMap_zero, FirstOrder.Ring.CompatibleRing.funMap_one] <;>
          rfl
      · exact Empty.elim e
    · rcases f with e | r
      · exact Empty.elim e
      · rcases n with _ | _ | _
        · exact Empty.elim r
        · cases r; rfl
        · exact Empty.elim r
  refine ⟨E, hS_cnt, hsub, ?_⟩
  rw [← hStr]
  exact ⟨S.subtype, fun _ ↦ rfl⟩

/-! ### 2. Value-Group Order-Embedding Extensions -/

/-- A valuation-preserving field embedding `ι : K →+* L` (`B.comap ι = A`) induces an
order-preserving embedding of multiplicative value groups `A.ValueGroupˣ →*o B.ValueGroupˣ`. -/
theorem exists_valGroup_map_of_comap {K : Type u} {L : Type v}
    [_root_.Field K] [_root_.Field L] {A : ValuationSubring K} {B : ValuationSubring L}
    (ι : K →+* L) (hι : B.comap ι = A) :
    ∃ g : A.ValueGroupˣ →*o B.ValueGroupˣ,
      (∀ x y : A.ValueGroupˣ, g x ≤ g y ↔ x ≤ y) ∧
      ∀ (x : K) (hx : x ≠ 0),
        g (Units.mk0 (A.valuation x) ((A.valuation.ne_zero_iff).mpr hx)) =
          Units.mk0 (B.valuation (ι x))
            ((B.valuation.ne_zero_iff).mpr ((map_ne_zero ι).mpr hx)) := by
  classical
  have hle : ∀ x y : K, A.valuation x ≤ A.valuation y ↔ B.valuation (ι x) ≤ B.valuation (ι y) :=
    fun x y ↦ PaperLib.ValuationSubring.valuation_le_iff_of_comap_eq hι
  have heq : ∀ x y : K, A.valuation x = A.valuation y ↔ B.valuation (ι x) = B.valuation (ι y) :=
    fun x y ↦ PaperLib.ValuationSubring.valuation_eq_iff_of_comap_eq hι
  have hex : ∀ u : A.ValueGroupˣ, ∃ x : K, x ≠ 0 ∧ A.valuation x = u := fun u ↦ by
    obtain ⟨x, hx⟩ := A.valuation_surjective (u : A.ValueGroup)
    exact ⟨x, fun h0 ↦ u.ne_zero (by rw [← hx, h0, map_zero]), hx⟩
  choose lift hlift0 hliftv using hex
  let gFun : A.ValueGroupˣ → B.ValueGroupˣ := fun u ↦
    Units.mk0 (B.valuation (ι (lift u)))
      ((B.valuation.ne_zero_iff).mpr ((map_ne_zero ι).mpr (hlift0 u)))
  have hg_at : ∀ (x : K) (hx : x ≠ 0),
      gFun (Units.mk0 (A.valuation x) ((A.valuation.ne_zero_iff).mpr hx)) =
        Units.mk0 (B.valuation (ι x)) ((B.valuation.ne_zero_iff).mpr ((map_ne_zero ι).mpr hx)) :=
    fun x hx ↦ Units.ext <| (heq _ _).mp (hliftv _)
  have hg_emb : ∀ u v : A.ValueGroupˣ, gFun u ≤ gFun v ↔ u ≤ v := fun u v ↦ by
    change B.valuation (ι (lift u)) ≤ B.valuation (ι (lift v)) ↔ (u : A.ValueGroup) ≤ v
    rw [← hle, hliftv u, hliftv v]
  refine ⟨{ toFun := gFun
            map_one' := by
              have h1 := hg_at 1 one_ne_zero
              simpa using h1
            map_mul' := fun u v ↦ by
              have hu := hliftv u; have hv := hliftv v
              have huv : A.valuation (lift u * lift v) = (u * v : A.ValueGroupˣ) := by
                rw [map_mul, hu, hv]; rfl
              have h1 := hg_at (lift u * lift v) (mul_ne_zero (hlift0 u) (hlift0 v))
              rw [show Units.mk0 (A.valuation (lift u * lift v)) _ = u * v from Units.ext huv] at h1
              rw [h1]
              exact Units.ext (by simp [gFun, map_mul])
            monotone' := fun u v h ↦ (hg_emb u v).mpr h }, hg_emb, hg_at⟩

private lemma pow_le_pow_iff_of_pos {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
    {a b : G} {n : ℕ} (hn : 0 < n) : a ^ n ≤ b ^ n ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hlt
    have hba : b < a := lt_of_not_ge hlt
    have hpow : ∀ k : ℕ, b ^ (k + 1) < a ^ (k + 1) := fun k ↦ by
      induction k with
      | zero => simpa using hba
      | succ m ih =>
        rw [pow_succ b (m + 1), pow_succ a (m + 1)]
        exact mul_lt_mul_of_lt_of_lt ih hba
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact not_lt_of_ge h (hpow k)
  · intro h
    clear hn
    induction n with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ]; exact mul_le_mul' ih h

private lemma pow_eq_pow_iff_of_pos {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
    {a b : G} {n : ℕ} (hn : 0 < n) : a ^ n = b ^ n ↔ a = b := by
  rw [le_antisymm_iff, le_antisymm_iff, pow_le_pow_iff_of_pos hn, pow_le_pow_iff_of_pos hn]

private lemma mul_inv_le_one_iff' {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
    (a b : G) : a * b⁻¹ ≤ 1 ↔ a ≤ b := by
  constructor
  · intro h; have := mul_le_mul_right h b; simpa using this
  · intro h; have := mul_le_mul_right h b⁻¹; simpa using this

private lemma mul_le_one_iff_le_inv_right {G : Type*} [CommGroup G] [LinearOrder G]
    [IsOrderedMonoid G] (a b : G) : a * b ≤ 1 ↔ b ≤ a⁻¹ := by
  constructor
  · intro h; have := mul_le_mul_right h a⁻¹; simpa [mul_comm] using this
  · intro h; have := mul_le_mul_right h a; simpa [mul_comm] using this

private lemma zpow_le_one_of_cut {G G' : Type*}
    [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
    [CommGroup G'] [LinearOrder G'] [IsOrderedMonoid G']
    {H : Subgroup G} (hH_div : ∀ n ≠ 0, ∀ x : H, ∃ y : H, y ^ n = x)
    (f : H →*o G') (hf_emb : ∀ x y : H, f x ≤ f y ↔ x ≤ y)
    {g : G} (hg : g ∉ H) {d : G'}
    (hcut_lt : ∀ h : H, (h : G) < g → f h < d)
    (hcut_gt : ∀ h : H, g < (h : G) → d < f h)
    (h : H) (k : ℤ) :
    (h : G) * g ^ k ≤ 1 ↔ f h * d ^ k ≤ 1 := by
  have hd_not : ∀ u : H, d ≠ f u := fun u hEq ↦ by
    rcases lt_trichotomy (u : G) g with hlt | heq | hgt
    · exact ne_of_lt (hcut_lt u hlt) hEq.symm
    · exact hg (heq ▸ u.2)
    · exact ne_of_lt (hcut_gt u hgt) hEq
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · set m : ℕ := (-k).toNat
    have hm : 0 < m := by omega
    have hkm : k = -(m : ℤ) := by omega
    obtain ⟨u, hu⟩ := hH_div m hm.ne' h
    have hG_iff : (h : G) * g ^ k ≤ 1 ↔ (u : G) < g := by
      rw [hkm, zpow_neg, zpow_natCast, mul_inv_le_one_iff', ← hu, Subgroup.coe_pow,
        pow_le_pow_iff_of_pos hm]
      exact ⟨fun hle ↦ lt_of_le_of_ne hle (fun heq ↦ hg (heq ▸ u.2)), le_of_lt⟩
    have hG'_iff : f h * d ^ k ≤ 1 ↔ f u < d := by
      rw [hkm, zpow_neg, zpow_natCast, mul_inv_le_one_iff', ← hu, map_pow, pow_le_pow_iff_of_pos hm]
      exact ⟨fun hle ↦ lt_of_le_of_ne hle (fun heq ↦ hd_not u heq.symm), le_of_lt⟩
    rw [hG_iff, hG'_iff]
    exact ⟨hcut_lt u, fun hlt ↦ by
      rcases lt_trichotomy (u : G) g with h1 | h2 | h3
      · exact h1
      · exact (hg (h2 ▸ u.2)).elim
      · exact absurd (lt_trans hlt (hcut_gt u h3)) (lt_irrefl _)⟩
  · simp only [zpow_zero, mul_one]
    have h1 : f h ≤ 1 ↔ f h ≤ f 1 := by rw [map_one]
    rw [h1, hf_emb]
    rfl
  · set m : ℕ := k.toNat
    have hm : 0 < m := by omega
    have hkm : k = (m : ℤ) := by omega
    obtain ⟨u, hu⟩ := hH_div m hm.ne' h⁻¹
    have hG_iff : (h : G) * g ^ k ≤ 1 ↔ g < (u : G) := by
      rw [hkm, zpow_natCast, mul_le_one_iff_le_inv_right, ← Subgroup.coe_inv, ← hu,
        Subgroup.coe_pow, pow_le_pow_iff_of_pos hm]
      exact ⟨fun hle ↦ lt_of_le_of_ne hle (fun heq ↦ hg (heq ▸ u.2)), le_of_lt⟩
    have hG'_iff : f h * d ^ k ≤ 1 ↔ d < f u := by
      rw [hkm, zpow_natCast, mul_le_one_iff_le_inv_right, ← map_inv, ← hu, map_pow,
        pow_le_pow_iff_of_pos hm]
      exact ⟨fun hle ↦ lt_of_le_of_ne hle (fun heq ↦ hd_not u heq), le_of_lt⟩
    rw [hG_iff, hG'_iff]
    exact ⟨hcut_gt u, fun hlt ↦ by
      rcases lt_trichotomy g (u : G) with h1 | h2 | h3
      · exact h1
      · exact (hg (h2 ▸ u.2)).elim
      · exact absurd (lt_trans (hcut_lt u h3) hlt) (lt_irrefl _)⟩

/-- **One-step divisible-hull order-embedding extension**: given an order-preserving embedding
`f : H →*o G'` from a divisible subgroup `H ≤ G` of a divisible linearly ordered abelian group `G`
into a divisible linearly ordered abelian group `G'`, and an element `d ∈ G'` realizing the cut of
`g ∉ H` over `f(H)`, `f` extends to an order-preserving embedding on the divisible hull `H' ≤ G` of
`H` and `g` sending `g ↦ d`. -/
theorem exists_divisible_subgroup_step {G G' : Type*}
    [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
    [CommGroup G'] [LinearOrder G'] [IsOrderedMonoid G']
    (hG_div : ∀ n ≠ 0, ∀ x : G, ∃ y : G, y ^ n = x)
    (hG'_div : ∀ n ≠ 0, ∀ x : G', ∃ y : G', y ^ n = x)
    (H : Subgroup G) (hH_div : ∀ n ≠ 0, ∀ x : H, ∃ y : H, y ^ n = x)
    (f : H →*o G') (hf_emb : ∀ x y : H, f x ≤ f y ↔ x ≤ y)
    {g : G} (hg : g ∉ H) {d : G'}
    (hcut_lt : ∀ h : H, (h : G) < g → f h < d)
    (hcut_gt : ∀ h : H, g < (h : G) → d < f h) :
    ∃ (H' : Subgroup G) (hHH' : H ≤ H') (f' : H' →*o G'),
      (∀ n ≠ 0, ∀ x : H', ∃ y : H', y ^ n = x) ∧
      (∀ x y : H', f' x ≤ f' y ↔ x ≤ y) ∧
      (∀ h : H, f' ⟨h.1, hHH' h.2⟩ = f h) ∧
      ∃ hg' : g ∈ H', f' ⟨g, hg'⟩ = d := by
  classical
  let H' : Subgroup G :=
    { carrier := { x : G | ∃ (n : ℕ) (_ : 0 < n) (h : H) (k : ℤ), x ^ n = (h : G) * g ^ k }
      one_mem' := ⟨1, one_pos, 1, 0, by simp⟩
      mul_mem' := by
        rintro x y ⟨n₁, hn₁, h₁, k₁, hx⟩ ⟨n₂, hn₂, h₂, k₂, hy⟩
        refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, h₁ ^ n₂ * h₂ ^ n₁, k₁ * n₂ + k₂ * n₁, ?_⟩
        rw [mul_pow, pow_mul, hx, mul_comm n₁ n₂, pow_mul, hy, mul_pow, mul_pow,
          ← zpow_natCast (g ^ k₁), ← zpow_natCast (g ^ k₂), ← zpow_mul, ← zpow_mul,
          Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_pow, zpow_add]
        ac_rfl
      inv_mem' := by
        rintro x ⟨n, hn, h, k, hx⟩
        refine ⟨n, hn, h⁻¹, -k, ?_⟩
        rw [inv_pow, hx, mul_inv, zpow_neg, Subgroup.coe_inv, mul_comm] }
  have hHH' : H ≤ H' := fun x hx ↦ ⟨1, one_pos, ⟨x, hx⟩, 0, by simp⟩
  have hg' : g ∈ H' := ⟨1, one_pos, 1, 1, by simp⟩
  have hH'_div : ∀ n ≠ 0, ∀ x : H', ∃ y : H', y ^ n = x := by
    intro m hm x
    obtain ⟨y, hy⟩ := hG_div m hm x.1
    obtain ⟨n, hn, h, k, hx⟩ := x.2
    have hy_mem : y ∈ H' := ⟨m * n, Nat.mul_pos (Nat.pos_of_ne_zero hm) hn, h, k, by
      rw [pow_mul, hy, hx]⟩
    exact ⟨⟨y, hy_mem⟩, Subtype.ext hy⟩
  have hval_le : ∀ (x y : H') (n₁ n₂ : ℕ) (_ : 0 < n₁) (_ : 0 < n₂)
      (h₁ h₂ : H) (k₁ k₂ : ℤ) (r₁ r₂ : G'),
      x.1 ^ n₁ = (h₁ : G) * g ^ k₁ → y.1 ^ n₂ = (h₂ : G) * g ^ k₂ →
      r₁ ^ n₁ = f h₁ * d ^ k₁ → r₂ ^ n₂ = f h₂ * d ^ k₂ →
      (r₁ ≤ r₂ ↔ x ≤ y) := by
    intro x y n₁ n₂ hn₁ hn₂ h₁ h₂ k₁ k₂ r₁ r₂ hx hy hr₁ hr₂
    have hn12 : 0 < n₁ * n₂ := Nat.mul_pos hn₁ hn₂
    change r₁ ≤ r₂ ↔ x.1 ≤ y.1
    rw [← pow_le_pow_iff_of_pos hn12 (a := r₁) (b := r₂),
      ← pow_le_pow_iff_of_pos hn12 (a := x.1) (b := y.1)]
    have hL : r₁ ^ (n₁ * n₂) ≤ r₂ ^ (n₁ * n₂) ↔
        f (h₁ ^ n₂ * (h₂ ^ n₁)⁻¹) * d ^ (k₁ * n₂ - k₂ * n₁) ≤ 1 := by
      rw [pow_mul, hr₁, mul_comm n₁ n₂, pow_mul, hr₂, ← mul_inv_le_one_iff',
        mul_pow, mul_pow, mul_inv, map_mul, map_inv, map_pow, map_pow,
        ← zpow_natCast (d ^ k₁), ← zpow_natCast (d ^ k₂), ← zpow_mul, ← zpow_mul, zpow_sub]
      rw [show f h₁ ^ n₂ * d ^ (k₁ * ↑n₂) * ((f h₂ ^ n₁)⁻¹ * (d ^ (k₂ * ↑n₁))⁻¹) =
          f h₁ ^ n₂ * (f h₂ ^ n₁)⁻¹ * (d ^ (k₁ * ↑n₂) * (d ^ (k₂ * ↑n₁))⁻¹) by ac_rfl]
    have hR : x.1 ^ (n₁ * n₂) ≤ y.1 ^ (n₁ * n₂) ↔
        ((h₁ ^ n₂ * (h₂ ^ n₁)⁻¹ : H) : G) * g ^ (k₁ * n₂ - k₂ * n₁) ≤ 1 := by
      rw [pow_mul, hx, mul_comm n₁ n₂, pow_mul, hy, ← mul_inv_le_one_iff',
        mul_pow, mul_pow, mul_inv, Subgroup.coe_mul, Subgroup.coe_inv,
        Subgroup.coe_pow, Subgroup.coe_pow,
        ← zpow_natCast (g ^ k₁), ← zpow_natCast (g ^ k₂), ← zpow_mul, ← zpow_mul, zpow_sub]
      rw [show (h₁ : G) ^ n₂ * g ^ (k₁ * ↑n₂) * (((h₂ : G) ^ n₁)⁻¹ * (g ^ (k₂ * ↑n₁))⁻¹) =
          (h₁ : G) ^ n₂ * ((h₂ : G) ^ n₁)⁻¹ * (g ^ (k₁ * ↑n₂) * (g ^ (k₂ * ↑n₁))⁻¹) by ac_rfl]
    rw [hL, hR]
    exact (zpow_le_one_of_cut hH_div f hf_emb hg hcut_lt hcut_gt _ _).symm
  have hex_root : ∀ x : H', ∃ r : G', ∀ (n : ℕ) (_ : 0 < n) (h : H) (k : ℤ),
      x.1 ^ n = (h : G) * g ^ k → r ^ n = f h * d ^ k := fun x ↦ by
    obtain ⟨n₀, hn₀, h₀, k₀, hx₀⟩ := x.2
    obtain ⟨r, hr⟩ := hG'_div n₀ hn₀.ne' (f h₀ * d ^ k₀)
    refine ⟨r, fun n hn h k hx ↦ ?_⟩
    obtain ⟨r', hr'⟩ := hG'_div n hn.ne' (f h * d ^ k)
    have hrr' : r = r' := le_antisymm
      ((hval_le x x n₀ n hn₀ hn h₀ h k₀ k r r' hx₀ hx hr hr').mpr le_rfl)
      ((hval_le x x n n₀ hn hn₀ h h₀ k k₀ r' r hx hx₀ hr' hr).mpr le_rfl)
    exact hrr' ▸ hr'
  choose f'Fun hf'Spec using hex_root
  have hf'_emb : ∀ x y : H', f'Fun x ≤ f'Fun y ↔ x ≤ y := fun x y ↦ by
    obtain ⟨n₁, hn₁, h₁, k₁, hx⟩ := x.2
    obtain ⟨n₂, hn₂, h₂, k₂, hy⟩ := y.2
    exact hval_le x y n₁ n₂ hn₁ hn₂ h₁ h₂ k₁ k₂ (f'Fun x) (f'Fun y) hx hy
      (hf'Spec x n₁ hn₁ h₁ k₁ hx) (hf'Spec y n₂ hn₂ h₂ k₂ hy)
  let f' : H' →*o G' :=
    { toFun := f'Fun
      map_one' := by
        have h1 := hf'Spec 1 1 one_pos 1 0 (by simp)
        simpa using h1
      map_mul' := fun x y ↦ by
        obtain ⟨n₁, hn₁, h₁, k₁, hx⟩ := x.2
        obtain ⟨n₂, hn₂, h₂, k₂, hy⟩ := y.2
        have hxy : (x * y).1 ^ (n₁ * n₂) =
            ((h₁ ^ n₂ * h₂ ^ n₁ : H) : G) * g ^ (k₁ * n₂ + k₂ * n₁) := by
          change (x.1 * y.1) ^ (n₁ * n₂) = _
          rw [mul_pow, pow_mul, hx, mul_comm n₁ n₂, pow_mul, hy, mul_pow, mul_pow,
            ← zpow_natCast (g ^ k₁), ← zpow_natCast (g ^ k₂), ← zpow_mul, ← zpow_mul,
            Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_pow, zpow_add]
          ac_rfl
        have h1 := hf'Spec (x * y) (n₁ * n₂) (Nat.mul_pos hn₁ hn₂)
          (h₁ ^ n₂ * h₂ ^ n₁) (k₁ * n₂ + k₂ * n₁) hxy
        have h2 : (f'Fun x * f'Fun y) ^ (n₁ * n₂) =
            f (h₁ ^ n₂ * h₂ ^ n₁) * d ^ (k₁ * n₂ + k₂ * n₁) := by
          rw [mul_pow, pow_mul, hf'Spec x n₁ hn₁ h₁ k₁ hx, mul_comm n₁ n₂, pow_mul,
            hf'Spec y n₂ hn₂ h₂ k₂ hy, mul_pow, mul_pow, map_mul, map_pow, map_pow,
            ← zpow_natCast (d ^ k₁), ← zpow_natCast (d ^ k₂), ← zpow_mul, ← zpow_mul, zpow_add]
          ac_rfl
        exact (pow_eq_pow_iff_of_pos (Nat.mul_pos hn₁ hn₂)).mp (h1.trans h2.symm)
      monotone' := fun x y h ↦ (hf'_emb x y).mpr h }
  refine ⟨H', hHH', f', hH'_div, hf'_emb, fun h ↦ ?_, hg', ?_⟩
  · change f'Fun ⟨h.1, hHH' h.2⟩ = f h
    have h1 := hf'Spec ⟨h.1, hHH' h.2⟩ 1 one_pos h 0 (by simp)
    simpa using h1
  · change f'Fun ⟨g, hg'⟩ = d
    have h1 := hf'Spec ⟨g, hg'⟩ 1 one_pos 1 1 (by simp)
    simpa using h1

/-- **Countable value-group order-embedding extension into an $\aleph_1$-saturated valued field**:
any order-preserving embedding `f₀ : H₀ →*o B.ValueGroupˣ` from a divisible subgroup `H₀` of a
countable divisible linearly ordered abelian group `G` into the value group of a nontrivial
$\aleph_1$-saturated valued field `(L, B)` with divisible value group extends to an
order-preserving embedding `ρ : G →*o B.ValueGroupˣ`. -/
theorem exists_valueGroup_orderEmb_extend {G : Type u}
    [CommGroup G] [LinearOrder G] [IsOrderedMonoid G] [Countable G]
    (hG_div : ∀ n ≠ 0, ∀ x : G, ∃ y : G, y ^ n = x)
    {L : Type v} [_root_.Field L] {B : ValuationSubring L}
    (hsatB : @Language.IsLambdaSaturated Language.valuedRing L (valStructure B) (Order.succ ℵ₀))
    (hB_ne : B ≠ ⊤) (hB_div : B.IsDivisibleValueGroup)
    (H₀ : Subgroup G) (hH₀_div : ∀ n ≠ 0, ∀ x : H₀, ∃ y : H₀, y ^ n = x)
    (f₀ : H₀ →*o B.ValueGroupˣ) (hf₀_emb : ∀ x y : H₀, f₀ x ≤ f₀ y ↔ x ≤ y) :
    ∃ ρ : G →*o B.ValueGroupˣ,
      (∀ g₁ g₂ : G, ρ g₁ ≤ ρ g₂ ↔ g₁ ≤ g₂) ∧
      (∀ h : H₀, ρ h.1 = f₀ h) := by
  classical
  obtain ⟨enum, henum⟩ := exists_surjective_nat G
  let State := { S : Σ H : Subgroup G, H →*o B.ValueGroupˣ //
    (∀ n ≠ 0, ∀ x : S.1, ∃ y : S.1, y ^ n = x) ∧
    (∀ x y : S.1, S.2 x ≤ S.2 y ↔ x ≤ y) }
  have hstep : ∀ (st : State) (g : G),
      ∃ st' : State, ∃ (hle : st.1.1 ≤ st'.1.1),
        g ∈ st'.1.1 ∧ ∀ h : st.1.1, st'.1.2 ⟨h.1, hle h.2⟩ = st.1.2 h := fun st g ↦ by
    by_cases hg : g ∈ st.1.1
    · exact ⟨st, le_rfl, hg, fun _ ↦ rfl⟩
    · let H := st.1.1
      let f := st.1.2
      have _ : Countable H := inferInstance
      obtain ⟨eH, heH⟩ := exists_surjective_nat H
      let I : Type v := ULift.{v} ℕ
      have _ : Countable I := inferInstance
      have hsurj : ∀ h : H, ∃ c : L, B.valuation c = (f h : B.ValueGroup) :=
        fun h ↦ B.valuation_surjective (f h : B.ValueGroup)
      choose cL hcL using hsurj
      let c : I → L := fun i ↦ cL (eH i.down)
      let lo : Set I := { i | (eH i.down : G) < g }
      let hi : Set I := { i | g < (eH i.down : G) }
      have hc0 : ∀ i : I, c i ≠ 0 := fun i h0 ↦ by
        have h1 := hcL (eH i.down)
        rw [show cL (eH i.down) = 0 from h0, map_zero] at h1
        exact Units.ne_zero (f (eH i.down)) h1.symm
      obtain ⟨δ, hδ0, hδlo, hδhi, _⟩ := exists_divisible_power_chain_cut hsatB hB_ne hB_div c
        lo hi (fun i _ ↦ hc0 i) (fun j _ ↦ hc0 j) fun i hi' j hj' ↦ by
          change (eH i.down : G) < g at hi'
          change g < (eH j.down : G) at hj'
          have hij : eH i.down < eH j.down := lt_trans (a := (eH i.down : G)) hi' hj'
          change B.valuation (cL (eH i.down)) < B.valuation (cL (eH j.down))
          rw [hcL, hcL]
          exact Units.val_lt_val.mpr (lt_of_le_of_ne ((st.2.2 (eH i.down) (eH j.down)).mpr
            (le_of_lt hij)) fun hEq ↦
              ne_of_lt hij
                (le_antisymm ((st.2.2 _ _).mp hEq.le) ((st.2.2 _ _).mp hEq.ge)))
      let d : B.ValueGroupˣ := Units.mk0 (B.valuation (δ 0)) ((B.valuation.ne_zero_iff).mpr hδ0)
      have hcut_lt : ∀ h : H, (h : G) < g → f h < d := fun h hlt ↦ by
        obtain ⟨n, rfl⟩ := heH h
        have h1 := hδlo ⟨n⟩ hlt
        change B.valuation (cL (eH n)) < B.valuation (δ 0) at h1
        rw [hcL (eH n)] at h1
        exact h1
      have hcut_gt : ∀ h : H, g < (h : G) → d < f h := fun h hgt ↦ by
        obtain ⟨n, rfl⟩ := heH h
        have h1 := hδhi ⟨n⟩ hgt
        change B.valuation (δ 0) < B.valuation (cL (eH n)) at h1
        rw [hcL (eH n)] at h1
        exact h1
      obtain ⟨H', hHH', f', hH'_div, hf'_emb, hf'_ext, hg', _⟩ :=
        exists_divisible_subgroup_step hG_div hB_div
          H st.2.1 f st.2.2 hg hcut_lt hcut_gt
      exact ⟨⟨⟨H', f'⟩, hH'_div, hf'_emb⟩, hHH', hg', hf'_ext⟩
  let st₀ : State := ⟨⟨H₀, f₀⟩, hH₀_div, hf₀_emb⟩
  let seq : ℕ → State := Nat.rec st₀ fun n st ↦ Classical.choose (hstep st (enum n))
  have hseq_le : ∀ n, (seq n).1.1 ≤ (seq (n + 1)).1.1 :=
    fun n ↦ (Classical.choose_spec (hstep (seq n) (enum n))).1
  have hseq_mem : ∀ n, enum n ∈ (seq (n + 1)).1.1 :=
    fun n ↦ (Classical.choose_spec (hstep (seq n) (enum n))).2.1
  have hseq_ext : ∀ n (h : (seq n).1.1),
      (seq (n + 1)).1.2 ⟨h.1, hseq_le n h.2⟩ = (seq n).1.2 h :=
    fun n ↦ (Classical.choose_spec (hstep (seq n) (enum n))).2.2
  have hmono : Monotone fun n ↦ (seq n).1.1 := monotone_nat_of_le_succ hseq_le
  have hagree : ∀ {m n : ℕ} (hmn : m ≤ n) (x : G) (hx : x ∈ (seq m).1.1),
      (seq n).1.2 ⟨x, hmono hmn hx⟩ = (seq m).1.2 ⟨x, hx⟩ := by
    intro m n hmn x hx
    induction hmn with
    | refl => rfl
    | @step k hmk ih => exact (hseq_ext k ⟨x, hmono hmk hx⟩).trans ih
  have hex_stage : ∀ x : G, ∃ n : ℕ, x ∈ (seq n).1.1 := fun x ↦ by
    obtain ⟨n, rfl⟩ := henum x; exact ⟨n + 1, hseq_mem n⟩
  let idx : G → ℕ := fun x ↦ Classical.choose (hex_stage x)
  have hidx : ∀ x : G, x ∈ (seq (idx x)).1.1 := fun x ↦ Classical.choose_spec (hex_stage x)
  let ρFun : G → B.ValueGroupˣ := fun x ↦ (seq (idx x)).1.2 ⟨x, hidx x⟩
  have hρ_at : ∀ (n : ℕ) (x : G) (hx : x ∈ (seq n).1.1),
      ρFun x = (seq n).1.2 ⟨x, hx⟩ := fun n x hx ↦ by
    rcases le_total (idx x) n with hle | hle
    · exact (hagree hle x (hidx x)).symm
    · exact hagree hle x hx
  have hρ_emb : ∀ x y : G, ρFun x ≤ ρFun y ↔ x ≤ y := fun x y ↦ by
    let N := max (idx x) (idx y)
    have hxN : x ∈ (seq N).1.1 := hmono (le_max_left _ _) (hidx x)
    have hyN : y ∈ (seq N).1.1 := hmono (le_max_right _ _) (hidx y)
    rw [hρ_at N x hxN, hρ_at N y hyN]
    exact (seq N).2.2 ⟨x, hxN⟩ ⟨y, hyN⟩
  let ρ : G →*o B.ValueGroupˣ :=
    { toFun := ρFun
      map_one' := by
        rw [hρ_at 0 1 ((seq 0).1.1.one_mem)]
        exact map_one (seq 0).1.2
      map_mul' := fun x y ↦ by
        let N := max (idx x) (idx y)
        have hxN : x ∈ (seq N).1.1 := hmono (le_max_left _ _) (hidx x)
        have hyN : y ∈ (seq N).1.1 := hmono (le_max_right _ _) (hidx y)
        rw [hρ_at N (x * y) ((seq N).1.1.mul_mem hxN hyN), hρ_at N x hxN, hρ_at N y hyN]
        exact map_mul (seq N).1.2 ⟨x, hxN⟩ ⟨y, hyN⟩
      monotone' := fun x y h ↦ (hρ_emb x y).mpr h }
  exact ⟨ρ, hρ_emb, fun h ↦ hρ_at 0 h.1 h.2⟩

/-! ### 3. Partial-Elementary Residue-Field Extension Helpers -/

private def subfieldValInc {K : Type u} [_root_.Field K] (A : ValuationSubring K) (E : Subfield K) :
    (A.comap E.subtype) →+* A where
  toFun x := ⟨x.1.1, x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma isLocalHom_subfieldValInc {K : Type u} [_root_.Field K] (A : ValuationSubring K)
    (E : Subfield K) : IsLocalHom (subfieldValInc A E) := by
  refine ⟨fun x hx ↦ ?_⟩
  rw [isUnit_iff_exists_inv] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  have hx0 : x.1 ≠ 0 := by
    intro h0
    have h1 : (0 : K) = 1 := by
      have := congrArg Subtype.val hy
      simp [subfieldValInc, h0] at this
    exact zero_ne_one h1
  have hy_eq : (y : K) = (x.1 : K)⁻¹ := by
    apply mul_left_cancel₀ (show (x.1 : K) ≠ 0 from fun h ↦ hx0 (Subtype.ext h))
    have := congrArg Subtype.val hy
    simpa [subfieldValInc, mul_inv_cancel₀ (show (x.1 : K) ≠ 0 from fun h ↦ hx0 (Subtype.ext h))]
      using this
  refine ⟨⟨x.1⁻¹, ?_⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩
  change (x.1 : K)⁻¹ ∈ A
  rw [← hy_eq]
  exact y.2

/-- The canonical residue-field embedding induced by restricting a valuation subring `A` of `K`
to a subfield `E ≤ K`. -/
def residueSubfieldMap {K : Type u} [_root_.Field K] (A : ValuationSubring K) (E : Subfield K) :
    ResidueField (A.comap E.subtype) →+* ResidueField A :=
  let _ : IsLocalHom (subfieldValInc A E) := isLocalHom_subfieldValInc A E
  ResidueField.map (subfieldValInc A E)

@[simp]
theorem residueSubfieldMap_residue {K : Type u} [_root_.Field K] (A : ValuationSubring K)
    (E : Subfield K) (x : A.comap E.subtype) :
    residueSubfieldMap A E (residue (A.comap E.subtype) x) = residue A ⟨x.1.1, x.2⟩ := by
  let _ : IsLocalHom (subfieldValInc A E) := isLocalHom_subfieldValInc A E
  exact ResidueField.map_residue (subfieldValInc A E) x

private lemma realize_ringFormula_congr {α : Type*} [DecidableEq α] {R : Type*} [_root_.Field R]
    (φ : Language.ring.Formula α) (v₁ v₂ : α → R)
    (hv : ∀ x ∈ φ.freeVarFinset, v₁ x = v₂ x) :
    @Formula.Realize _ R (FirstOrder.Ring.compatibleRingOfRing R).toStructure _ φ v₁ ↔
      @Formula.Realize _ R (FirstOrder.Ring.compatibleRingOfRing R).toStructure _ φ v₂ := by
  let _ := (FirstOrder.Ring.compatibleRingOfRing R).toStructure
  have h1 : ∀ n (ψ : Language.ring.BoundedFormula α n) (xs : Fin n → R),
      (∀ x ∈ ψ.freeVarFinset, v₁ x = v₂ x) → (ψ.Realize v₁ xs ↔ ψ.Realize v₂ xs) := by
    intro n ψ
    induction ψ with
    | falsum => intros; exact Iff.rfl
    | equal t₁ t₂ =>
      intro xs hfree
      have ht : ∀ t : Language.ring.Term (α ⊕ Fin _),
          (∀ x ∈ t.varFinsetLeft, v₁ x = v₂ x) →
          t.realize (Sum.elim v₁ xs) = t.realize (Sum.elim v₂ xs) := by
        intro t
        induction t with
        | var a =>
          intro ht'
          cases a with
          | inl x => exact ht' x (by simp)
          | inr j => rfl
        | func f ts iht =>
          intro ht'
          simp only [Term.realize_func]
          congr 1; ext i; exact iht i fun x hx ↦ ht' x (by
            simp only [Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨i, hx⟩)
      dsimp only [BoundedFormula.Realize]
      rw [ht t₁ fun x hx ↦ hfree x (by simp [BoundedFormula.freeVarFinset, hx]),
        ht t₂ fun x hx ↦ hfree x (by simp [BoundedFormula.freeVarFinset, hx])]
    | rel r _ => exact Empty.elim r
    | imp ψ₁ ψ₂ ih₁ ih₂ =>
      intro xs hfree
      simp only [BoundedFormula.realize_imp]
      exact imp_congr
        (ih₁ xs fun x hx ↦ hfree x (by simp [BoundedFormula.freeVarFinset, hx]))
        (ih₂ xs fun x hx ↦ hfree x (by simp [BoundedFormula.freeVarFinset, hx]))
    | all ψ ih =>
      intro xs hfree
      simp only [BoundedFormula.realize_all]
      exact forall_congr' fun a ↦ ih (Fin.snoc xs a) fun x hx ↦ hfree x hx
  exact h1 0 φ default hv

/-- Extending a countable partial $\mathcal{L}_{\mathrm{ring}}$-elementary map between residue
fields to a ring embedding from the residue field of a countable subfield `E' ≤ K` into the residue
field of an $\aleph_1$-saturated valued field `(L, B)`. -/
theorem exists_residue_partialElem_extend
    {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (hsatB : @Language.IsLambdaSaturated Language.valuedRing L (valStructure B) (Order.succ ℵ₀))
    {E' : Subfield K} [Countable E']
    {I₀ : Type v} [Countable I₀] (r₀ : I₀ → ResidueField A) (s₀ : I₀ → ResidueField B)
    (h₀ : @Language.ElementarilyEquivalentOnTuples Language.ring (ResidueField A) (ResidueField B)
      (FirstOrder.Ring.compatibleRingOfRing _).toStructure
      (FirstOrder.Ring.compatibleRingOfRing _).toStructure I₀ r₀ s₀) :
    ∃ σ : ResidueField (A.comap E'.subtype) →+* ResidueField B,
      (∀ i : I₀, ∀ x : ResidueField (A.comap E'.subtype),
        residueSubfieldMap A E' x = r₀ i → σ x = s₀ i) ∧
      @Language.ElementarilyEquivalentOnTuples Language.ring (ResidueField A) (ResidueField B)
        (FirstOrder.Ring.compatibleRingOfRing _).toStructure
        (FirstOrder.Ring.compatibleRingOfRing _).toStructure (ResidueField (A.comap E'.subtype))
        (residueSubfieldMap A E') σ := by
  classical
  let _ := FirstOrder.Ring.compatibleRingOfRing (ResidueField A)
  let _ := FirstOrder.Ring.compatibleRingOfRing (ResidueField B)
  let _ := (FirstOrder.Ring.compatibleRingOfRing (ResidueField A)).toStructure
  let _ := (FirstOrder.Ring.compatibleRingOfRing (ResidueField B)).toStructure
  have _ : Countable (ResidueField (A.comap E'.subtype)) :=
    Function.Surjective.countable (f := residue (A.comap E'.subtype)) residue_surjective
  obtain ⟨enum, henum⟩ := exists_surjective_nat (ResidueField (A.comap E'.subtype))
  let RStep (n : ℕ) :=
    { s : Fin n → ResidueField B //
      @Language.ElementarilyEquivalentOnTuples Language.ring (ResidueField A) (ResidueField B)
        (FirstOrder.Ring.compatibleRingOfRing _).toStructure
        (FirstOrder.Ring.compatibleRingOfRing _).toStructure (I₀ ⊕ ULift.{v} (Fin n))
        (Sum.elim r₀ (fun k ↦ residueSubfieldMap A E' (enum k.down.1)))
        (Sum.elim s₀ (fun k ↦ s k.down)) }
  have h0_step : RStep 0 := ⟨Fin.elim0, by
    intro φ
    have hrelabel := h₀ (φ.relabel (fun a : I₀ ⊕ ULift.{v} (Fin 0) ↦
      match a with | Sum.inl i => i | Sum.inr k => Fin.elim0 k.down))
    rw [Formula.realize_relabel, Formula.realize_relabel] at hrelabel
    have hA : r₀ ∘ (fun a : I₀ ⊕ ULift.{v} (Fin 0) ↦
        match a with | Sum.inl i => i | Sum.inr k => Fin.elim0 k.down) =
        Sum.elim r₀ (fun k : ULift.{v} (Fin 0) ↦ residueSubfieldMap A E' (enum k.down.1)) := by
      ext a; rcases a with i | k
      · rfl
      · exact Fin.elim0 k.down
    have hB : s₀ ∘ (fun a : I₀ ⊕ ULift.{v} (Fin 0) ↦
        match a with | Sum.inl i => i | Sum.inr k => Fin.elim0 k.down) =
        Sum.elim s₀ (fun k : ULift.{v} (Fin 0) ↦ Fin.elim0 k.down) := by
      ext a; rcases a with i | k
      · rfl
      · exact Fin.elim0 k.down
    rw [hA, hB] at hrelabel
    exact hrelabel⟩
  have hsucc_step : ∀ (n : ℕ) (st : RStep n),
      ∃ st' : RStep (n + 1), ∀ k : Fin n, st'.1 k.castSucc = st.1 k := fun n st ↦ by
    obtain ⟨y, hy⟩ := exists_residue_elemEquiv_extend hsatB
      (Sum.elim r₀ (fun k : ULift.{v} (Fin n) ↦ residueSubfieldMap A E' (enum k.down.1)))
      (Sum.elim s₀ (fun k : ULift.{v} (Fin n) ↦ st.1 k.down))
      st.2 (residueSubfieldMap A E' (enum n))
    let s' : Fin (n + 1) → ResidueField B := Fin.snoc st.1 y
    refine ⟨⟨s', fun φ ↦ ?_⟩, fun k ↦ by simp [s']⟩
    let g : I₀ ⊕ ULift.{v} (Fin (n + 1)) → (I₀ ⊕ ULift.{v} (Fin n)) ⊕ Unit := fun
      | Sum.inl i => Sum.inl (Sum.inl i)
      | Sum.inr k => Fin.lastCases (Sum.inr ()) (fun j ↦ Sum.inl (Sum.inr ⟨j⟩)) k.down
    have h1 := hy (φ.relabel g)
    rw [Formula.realize_relabel, Formula.realize_relabel] at h1
    convert h1 using 2
    · ext a; rcases a with i | k
      · rfl
      · obtain ⟨k⟩ := k; refine Fin.lastCases ?_ ?_ k <;> simp [g]
    · ext a; rcases a with i | k
      · rfl
      · obtain ⟨k⟩ := k; refine Fin.lastCases ?_ ?_ k <;> simp [g, s']
  let seq : ∀ n : ℕ, RStep n := Nat.rec h0_step fun n st ↦ Classical.choose (hsucc_step n st)
  have hseq_ext : ∀ (n : ℕ) (k : Fin n), (seq (n + 1)).1 k.castSucc = (seq n).1 k :=
    fun n ↦ Classical.choose_spec (hsucc_step n (seq n))
  have hseq_agree : ∀ {m n : ℕ} (hmn : m ≤ n) (k : Fin m),
      (seq n).1 (Fin.castLE hmn k) = (seq m).1 k := by
    intro m n hmn k
    induction hmn with
    | refl => rfl
    | @step p hmp ih => exact (hseq_ext p (Fin.castLE hmp k)).trans ih
  let valB : ℕ → ResidueField B := fun n ↦ (seq (n + 1)).1 (Fin.last n)
  have hvalB_eq : ∀ {N n : ℕ} (hn : n < N), (seq N).1 ⟨n, hn⟩ = valB n := fun {N n} hn ↦ by
    exact hseq_agree (Nat.succ_le_of_lt hn) (Fin.last n)
  have hfin_elem : ∀ (N : ℕ) (φ : Language.ring.Formula (I₀ ⊕ ULift.{v} (Fin N))),
      @Formula.Realize _ (ResidueField A)
          (FirstOrder.Ring.compatibleRingOfRing _).toStructure _ φ
          (Sum.elim r₀ (fun k ↦ residueSubfieldMap A E' (enum k.down.1))) ↔
        @Formula.Realize _ (ResidueField B)
          (FirstOrder.Ring.compatibleRingOfRing _).toStructure _ φ
          (Sum.elim s₀ (fun k ↦ valB k.down.1)) := fun N φ ↦ by
    have h1 := (seq N).2 φ
    convert h1 using 2
    ext a; rcases a with i | k
    · rfl
    · exact (hvalB_eq k.down.2).symm
  let idx : ResidueField (A.comap E'.subtype) → ℕ := fun x ↦ Classical.choose (henum x)
  have hidx : ∀ x, enum (idx x) = x := fun x ↦ Classical.choose_spec (henum x)
  let σFun : ResidueField (A.comap E'.subtype) → ResidueField B := fun x ↦ valB (idx x)
  let σ : ResidueField (A.comap E'.subtype) →+* ResidueField B :=
    { toFun := σFun
      map_one' := by
        let N := idx 1 + 1
        let φ : Language.ring.Formula (I₀ ⊕ ULift.{v} (Fin N)) :=
          Term.var (Sum.inl (Sum.inr ⟨⟨idx 1, Nat.lt_succ_self _⟩⟩)) =' (1 : Language.ring.Term _)
        have hA : @Formula.Realize _ (ResidueField A)
            (FirstOrder.Ring.compatibleRingOfRing _).toStructure _ φ
            (Sum.elim r₀ (fun k ↦ residueSubfieldMap A E' (enum k.down.1))) := by
          simp [φ, Formula.Realize, FirstOrder.Ring.realize_one, hidx]
        simpa [φ, Formula.Realize, FirstOrder.Ring.realize_one, σFun]
          using (hfin_elem N φ).mp hA
      map_zero' := by
        let N := idx 0 + 1
        let φ : Language.ring.Formula (I₀ ⊕ ULift.{v} (Fin N)) :=
          Term.var (Sum.inl (Sum.inr ⟨⟨idx 0, Nat.lt_succ_self _⟩⟩)) =' (0 : Language.ring.Term _)
        have hA : @Formula.Realize _ (ResidueField A)
            (FirstOrder.Ring.compatibleRingOfRing _).toStructure _ φ
            (Sum.elim r₀ (fun k ↦ residueSubfieldMap A E' (enum k.down.1))) := by
          simp [φ, Formula.Realize, FirstOrder.Ring.realize_zero, hidx]
        simpa [φ, Formula.Realize, FirstOrder.Ring.realize_zero, σFun]
          using (hfin_elem N φ).mp hA
      map_mul' := fun x y ↦ by
        let N := max (idx (x * y)) (max (idx x) (idx y)) + 1
        let hxy : idx (x * y) < N := by omega
        let hx : idx x < N := by omega
        let hy : idx y < N := by omega
        let φ : Language.ring.Formula (I₀ ⊕ ULift.{v} (Fin N)) :=
          Term.var (Sum.inl (Sum.inr ⟨⟨idx (x * y), hxy⟩⟩)) ='
            (Term.var (Sum.inl (Sum.inr ⟨⟨idx x, hx⟩⟩)) *
             Term.var (Sum.inl (Sum.inr ⟨⟨idx y, hy⟩⟩)))
        have hA : @Formula.Realize _ (ResidueField A)
            (FirstOrder.Ring.compatibleRingOfRing _).toStructure _ φ
            (Sum.elim r₀ (fun k ↦ residueSubfieldMap A E' (enum k.down.1))) := by
          simp [φ, Formula.Realize, FirstOrder.Ring.realize_mul, hidx]
        simpa [φ, Formula.Realize, FirstOrder.Ring.realize_mul, σFun]
          using (hfin_elem N φ).mp hA
      map_add' := fun x y ↦ by
        let N := max (idx (x + y)) (max (idx x) (idx y)) + 1
        let hxy : idx (x + y) < N := by omega
        let hx : idx x < N := by omega
        let hy : idx y < N := by omega
        let φ : Language.ring.Formula (I₀ ⊕ ULift.{v} (Fin N)) :=
          Term.var (Sum.inl (Sum.inr ⟨⟨idx (x + y), hxy⟩⟩)) ='
            (Term.var (Sum.inl (Sum.inr ⟨⟨idx x, hx⟩⟩)) +
             Term.var (Sum.inl (Sum.inr ⟨⟨idx y, hy⟩⟩)))
        have hA : @Formula.Realize _ (ResidueField A)
            (FirstOrder.Ring.compatibleRingOfRing _).toStructure _ φ
            (Sum.elim r₀ (fun k ↦ residueSubfieldMap A E' (enum k.down.1))) := by
          simp [φ, Formula.Realize, FirstOrder.Ring.realize_add, hidx]
        simpa [φ, Formula.Realize, FirstOrder.Ring.realize_add, σFun]
          using (hfin_elem N φ).mp hA }
  refine ⟨σ, fun i x hx ↦ ?_, fun φ ↦ ?_⟩
  · let N := idx x + 1
    let φ : Language.ring.Formula (I₀ ⊕ ULift.{v} (Fin N)) :=
      Term.var (Sum.inl (Sum.inr ⟨⟨idx x, Nat.lt_succ_self _⟩⟩)) =' Term.var (Sum.inl (Sum.inl i))
    have hA : @Formula.Realize _ (ResidueField A)
        (FirstOrder.Ring.compatibleRingOfRing _).toStructure _ φ
        (Sum.elim r₀ (fun k ↦ residueSubfieldMap A E' (enum k.down.1))) := by
      simp [φ, Formula.Realize, hidx, hx]
    simpa [φ, Formula.Realize, σ, σFun] using (hfin_elem N φ).mp hA
  · let S : Finset (ResidueField (A.comap E'.subtype)) := φ.freeVarFinset
    let N : ℕ := S.sup idx + 1
    let g : ResidueField (A.comap E'.subtype) → I₀ ⊕ ULift.{v} (Fin N) := fun x ↦
      if hx : x ∈ S then
        Sum.inr ⟨⟨idx x, Nat.lt_succ_of_le (Finset.le_sup hx)⟩⟩
      else Sum.inr ⟨⟨0, Nat.succ_pos _⟩⟩
    have h1 := hfin_elem N (φ.relabel g)
    rw [Formula.realize_relabel, Formula.realize_relabel] at h1
    refine Iff.trans
      (realize_ringFormula_congr φ (residueSubfieldMap A E') _ fun x hx ↦ ?_)
      (Iff.trans h1 (realize_ringFormula_congr φ _ σ fun x hx ↦ ?_))
    · have hxS : x ∈ S := hx
      simp only [Function.comp_apply, g, hxS, ↓reduceDIte, Sum.elim_inr, hidx]
    · have hxS : x ∈ S := hx
      simp only [Function.comp_apply, g, hxS, ↓reduceDIte, Sum.elim_inr]; rfl

/-! ### 4. Type Realization, Valuation-Order Formula, and Prime-Field Embeddings -/

/-- Any finitely satisfiable family of $\mathcal{L}_{\mathrm{val}}$-formulas over a countable
parameter tuple is realized in an $\aleph_1$-saturated valued field. -/
theorem exists_realize_of_finset_sat {L : Type u} [_root_.Field L] {B : ValuationSubring L}
    (hsat : @Language.IsLambdaSaturated Language.valuedRing L (valStructure B) (Order.succ ℵ₀))
    {I : Type u} [Countable I] (c : I → L) {J : Type*}
    (Φ : J → Language.valuedRing.Formula (I ⊕ Unit))
    (hfin : ∀ s : Finset J, ∃ z : L, ∀ j ∈ s,
      @Formula.Realize _ L (valStructure B) _ (Φ j) (Sum.elim c (fun _ ↦ z))) :
    ∃ y : L, ∀ j : J,
      @Formula.Realize _ L (valStructure B) _ (Φ j) (Sum.elim c (fun _ ↦ y)) := by
  classical
  let _ := valStructure B
  let p : Set (Language.valuedRing.Formula (I ⊕ Unit)) := { ψ | ∃ s : Finset J, ∀ z : L,
    (∀ j ∈ s, @Formula.Realize _ L (valStructure B) _ (Φ j) (Sum.elim c (fun _ ↦ z))) →
    @Formula.Realize _ L (valStructure B) _ ψ (Sum.elim c (fun _ ↦ z)) }
  obtain ⟨y, hy⟩ := hsat.exists_realize_of_directed_one_type
    (Order.lt_succ_of_le (Cardinal.mk_le_aleph0 : #I ≤ ℵ₀)) c p ⟨∅, fun _ _ ↦ by simp⟩
    (by rintro _ ⟨s₁, h1⟩ _ ⟨s₂, h2⟩
        exact ⟨s₁ ∪ s₂, fun z hz ↦ (Formula.realize_inf).mpr
          ⟨h1 z fun j hj ↦ hz j (Finset.mem_union_left _ hj),
           h2 z fun j hj ↦ hz j (Finset.mem_union_right _ hj)⟩⟩)
    (by rintro _ ⟨s, h⟩; obtain ⟨z, hz⟩ := hfin s; exact ⟨z, h z hz⟩)
  exact ⟨y, fun j ↦ hy (Φ j) ⟨{j}, fun _ h ↦ h j (Finset.mem_singleton_self j)⟩⟩

/-- First-order $\mathcal{L}_{\mathrm{val}}$-formula expressing the strict valuation inequality
`v(t₁) < v(t₂)` (when `t₂ ≠ 0`). -/
def valLtForm {α : Type*} (t₁ t₂ : Language.ring.Term α) :
    Language.valuedRing.Formula α :=
  ∃' (valPred (ringTerm &0) ⊓
    (ringTerm (t₁.relabel Sum.inl) =' ringTerm (t₂.relabel Sum.inl * &0))) ⊓
  ∼(∃' (valPred (ringTerm &0) ⊓
    (ringTerm (t₂.relabel Sum.inl) =' ringTerm (t₁.relabel Sum.inl * &0))))

/-- Semantic characterization of `valLtForm`: when `t₂` evaluates to a nonzero element,
`valLtForm t₁ t₂` holds in `(K, A)` if and only if `A.valuation t₁ < A.valuation t₂`. -/
theorem realize_valLtForm {K : Type u} [_root_.Field K] (A : ValuationSubring K)
    {α : Type*} (t₁ t₂ : Language.ring.Term α) (v : α → K) :
    let _ := FirstOrder.Ring.compatibleRingOfRing K
    let a₁ := @Term.realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ v t₁
    let a₂ := @Term.realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ v t₂
    a₂ ≠ 0 →
      (@Formula.Realize _ K (valStructure A) _ (valLtForm t₁ t₂) v ↔
        A.valuation a₁ < A.valuation a₂) := by
  intro _ a₁ a₂ ha₂
  let _ := valStructure A
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  have _ : Language.valuedRing.ringLHom.IsExpansionOn K := valStructure_isExpansionOn A
  have hsnoc0 : ∀ w : K, (Fin.snoc (default : Fin 0 → K) w : Fin 1 → K) 0 = w := fun w ↦ by
    simp [Fin.snoc]
  have hrel : ∀ (t : Language.ring.Term α) (w : K),
      @Term.realize _ K (valStructure A) _
        (Sum.elim v (Fin.snoc (default : Fin 0 → K) w)) (ringTerm (t.relabel Sum.inl)) =
        @Term.realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ v t := fun t w ↦ by
    rw [Language.valuedRing.ringLHom.realize_onTerm]
    simp [Term.realize_relabel]
  have hrelMul : ∀ (t : Language.ring.Term α) (w : K),
      @Term.realize _ K (valStructure A) _
        (Sum.elim v (Fin.snoc (default : Fin 0 → K) w)) (ringTerm (t.relabel Sum.inl * &0)) =
        (@Term.realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ v t) * w :=
    fun t w ↦ by
      rw [Language.valuedRing.ringLHom.realize_onTerm]
      simp [FirstOrder.Ring.realize_mul, Term.realize_relabel, hsnoc0]
  have hex_iff : ∀ (x y : K), y ≠ 0 →
      ((∃ u : K, u ∈ A ∧ x = y * u) ↔ A.valuation x ≤ A.valuation y) := fun x y hy ↦ by
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [map_mul]
      exact mul_le_of_le_one_right zero_le ((A.valuation_le_one_iff u).mpr hu)
    · intro hle
      refine ⟨x / y, (A.valuation_le_one_iff (x / y)).mp ?_, (mul_div_cancel₀ x hy).symm⟩
      rw [map_div₀]
      exact div_le_one_of_le₀ hle zero_le
  have hpred : ∀ w : K,
      @BoundedFormula.Realize _ K (valStructure A) _ _ (valPred (ringTerm &0))
        v (Fin.snoc (default : Fin 0 → K) w) ↔ w ∈ A := fun w ↦ by
    rw [realize_valPred]
    simp [hsnoc0]
  simp only [valLtForm, Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual]
  have hleft : (∃ w : K, @BoundedFormula.Realize _ K (valStructure A) _ _ (valPred (ringTerm &0))
      v (Fin.snoc (default : Fin 0 → K) w) ∧
      @Term.realize _ K (valStructure A) _ (Sum.elim v (Fin.snoc (default : Fin 0 → K) w))
        (ringTerm (t₁.relabel Sum.inl)) =
      @Term.realize _ K (valStructure A) _ (Sum.elim v (Fin.snoc (default : Fin 0 → K) w))
        (ringTerm (t₂.relabel Sum.inl * &0))) ↔
      ∃ w : K, w ∈ A ∧ a₁ = a₂ * w := by
    refine exists_congr fun w ↦ and_congr (hpred w) ?_
    rw [hrel t₁ w, hrelMul t₂ w]
  have hright : (∃ w : K, @BoundedFormula.Realize _ K (valStructure A) _ _ (valPred (ringTerm &0))
      v (Fin.snoc (default : Fin 0 → K) w) ∧
      @Term.realize _ K (valStructure A) _ (Sum.elim v (Fin.snoc (default : Fin 0 → K) w))
        (ringTerm (t₂.relabel Sum.inl)) =
      @Term.realize _ K (valStructure A) _ (Sum.elim v (Fin.snoc (default : Fin 0 → K) w))
        (ringTerm (t₁.relabel Sum.inl * &0))) ↔
      ∃ w : K, w ∈ A ∧ a₂ = a₁ * w := by
    refine exists_congr fun w ↦ and_congr (hpred w) ?_
    rw [hrel t₂ w, hrelMul t₁ w]
  rw [hleft, hright, hex_iff a₁ a₂ ha₂]
  by_cases ha₁ : a₁ = 0
  · simp [ha₁, ha₂, zero_lt_iff.mpr ((A.valuation.ne_zero_iff).mpr ha₂)]
  · rw [hex_iff a₂ a₁ ha₁, lt_iff_le_not_ge]

/-- Given a ring isomorphism `f : E ≃+* F` between subfields of valued fields `(K, A)` and `(L, B)`,
every $\mathcal{L}_{\mathrm{val}}$-term evaluated at a tuple in `E` and its `f`-image in `F` yields
a pair of elements related by `f`. -/
theorem realize_valuedRing_term_sub {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    (A : ValuationSubring K) (B : ValuationSubring L) {E : Subfield K} {F : Subfield L}
    (f : E ≃+* F) {n : ℕ} (t : Language.valuedRing.Term (Empty ⊕ Fin n)) (xs : Fin n → E) :
    ∃ z : E,
      @Term.realize _ K (valStructure A) _ (Sum.elim Empty.elim (fun i ↦ (xs i : K))) t = z.1 ∧
      @Term.realize _ L (valStructure B) _ (Sum.elim Empty.elim (fun i ↦ (f (xs i) : L))) t =
        (f z : L) := by
  let _ := valStructure A; let _ := valStructure B
  let _ := FirstOrder.Ring.compatibleRingOfRing K; let _ := FirstOrder.Ring.compatibleRingOfRing L
  induction t with
  | var a => cases a with | inl e => exact Empty.elim e | inr i => exact ⟨xs i, rfl, rfl⟩
  | func g ts ih =>
    rcases g with g | e
    · have hstepK : @Term.realize _ K (valStructure A) _
          (Sum.elim Empty.elim (fun i ↦ (xs i : K))) (Term.func (Sum.inl g) ts) =
          (FirstOrder.Ring.compatibleRingOfRing K).toStructure.funMap g
            (fun i ↦ @Term.realize _ K (valStructure A) _
              (Sum.elim Empty.elim (fun i ↦ (xs i : K))) (ts i)) :=
        valStructure_funMap_inl A g _
      have hstepL : @Term.realize _ L (valStructure B) _
          (Sum.elim Empty.elim (fun i ↦ (f (xs i) : L))) (Term.func (Sum.inl g) ts) =
          (FirstOrder.Ring.compatibleRingOfRing L).toStructure.funMap g
            (fun i ↦ @Term.realize _ L (valStructure B) _
              (Sum.elim Empty.elim (fun i ↦ (f (xs i) : L))) (ts i)) :=
        valStructure_funMap_inl B g _
      cases g with
      | add =>
        obtain ⟨z₀, h0K, h0L⟩ := ih 0; obtain ⟨z₁, h1K, h1L⟩ := ih 1
        refine ⟨z₀ + z₁, ?_, ?_⟩
        · rw [hstepK, FirstOrder.Ring.CompatibleRing.funMap_add, h0K, h1K]; rfl
        · rw [hstepL, FirstOrder.Ring.CompatibleRing.funMap_add, h0L, h1L, map_add]; rfl
      | mul =>
        obtain ⟨z₀, h0K, h0L⟩ := ih 0; obtain ⟨z₁, h1K, h1L⟩ := ih 1
        refine ⟨z₀ * z₁, ?_, ?_⟩
        · rw [hstepK, FirstOrder.Ring.CompatibleRing.funMap_mul, h0K, h1K]; rfl
        · rw [hstepL, FirstOrder.Ring.CompatibleRing.funMap_mul, h0L, h1L, map_mul]; rfl
      | neg =>
        obtain ⟨z₀, h0K, h0L⟩ := ih 0
        refine ⟨-z₀, ?_, ?_⟩
        · rw [hstepK, FirstOrder.Ring.CompatibleRing.funMap_neg, h0K]; rfl
        · rw [hstepL, FirstOrder.Ring.CompatibleRing.funMap_neg, h0L, map_neg]; rfl
      | zero =>
        refine ⟨0, ?_, ?_⟩
        · rw [hstepK, FirstOrder.Ring.CompatibleRing.funMap_zero]; rfl
        · rw [hstepL, FirstOrder.Ring.CompatibleRing.funMap_zero, map_zero]; rfl
      | one =>
        refine ⟨1, ?_, ?_⟩
        · rw [hstepK, FirstOrder.Ring.CompatibleRing.funMap_one]; rfl
        · rw [hstepL, FirstOrder.Ring.CompatibleRing.funMap_one, map_one]; rfl
    · exact Empty.elim e

/-- Given two valuation-preserving embeddings `ιK : F →+* K` and `ιL : F →+* L` from a valued field
`(F, O_F)` with divisible value group, construct the compatible order-preserving value-group
embeddings `gK`, `gL` together with the divisible subgroup `H₀ = range gK` and order-preserving
transfer map `f₀ : H₀ →*o B.ValueGroupˣ`. -/
theorem exists_valGroup_sub_map {F : Type u} {K : Type v} {L : Type w}
    [_root_.Field F] [_root_.Field K] [_root_.Field L]
    {O_F : ValuationSubring F} {A : ValuationSubring K} {B : ValuationSubring L}
    (hOF_div : O_F.IsDivisibleValueGroup)
    (ιK : F →+* K) (hιK : A.comap ιK = O_F) (ιL : F →+* L) (hιL : B.comap ιL = O_F) :
    ∃ (gK : O_F.ValueGroupˣ →*o A.ValueGroupˣ) (gL : O_F.ValueGroupˣ →*o B.ValueGroupˣ)
      (H₀ : Subgroup A.ValueGroupˣ) (f₀ : H₀ →*o B.ValueGroupˣ),
      (H₀ = gK.toMonoidHom.range) ∧
      (∀ x y, gK x ≤ gK y ↔ x ≤ y) ∧
      (∀ x y, gL x ≤ gL y ↔ x ≤ y) ∧
      (∀ (x : F) (hx : x ≠ 0),
        gK (Units.mk0 (O_F.valuation x) ((O_F.valuation.ne_zero_iff).mpr hx)) =
          Units.mk0 (A.valuation (ιK x))
            ((A.valuation.ne_zero_iff).mpr ((map_ne_zero ιK).mpr hx))) ∧
      (∀ (x : F) (hx : x ≠ 0),
        gL (Units.mk0 (O_F.valuation x) ((O_F.valuation.ne_zero_iff).mpr hx)) =
          Units.mk0 (B.valuation (ιL x))
            ((B.valuation.ne_zero_iff).mpr ((map_ne_zero ιL).mpr hx))) ∧
      (∀ n ≠ 0, ∀ x : H₀, ∃ y : H₀, y ^ n = x) ∧
      (∀ x y : H₀, f₀ x ≤ f₀ y ↔ x ≤ y) ∧
      (∀ u : O_F.ValueGroupˣ, ∀ hmem : gK u ∈ H₀, f₀ ⟨gK u, hmem⟩ = gL u) := by
  classical
  obtain ⟨gK, hgK_emb, hgK_at⟩ := exists_valGroup_map_of_comap ιK hιK
  obtain ⟨gL, hgL_emb, hgL_at⟩ := exists_valGroup_map_of_comap ιL hιL
  have hgK_inj : Function.Injective gK := fun x y h ↦
    le_antisymm ((hgK_emb x y).mp h.le) ((hgK_emb y x).mp h.ge)
  let H₀ : Subgroup A.ValueGroupˣ := gK.toMonoidHom.range
  have hH₀_div : ∀ n ≠ 0, ∀ x : H₀, ∃ y : H₀, y ^ n = x := fun n hn ⟨x, u, hu⟩ ↦ by
    obtain ⟨v, hv⟩ := hOF_div n hn u
    refine ⟨⟨gK v, v, rfl⟩, Subtype.ext ?_⟩
    change gK v ^ n = x; rw [← map_pow, hv]; exact hu
  let pre : ∀ x : H₀, O_F.ValueGroupˣ := fun x ↦ Classical.choose x.2
  have hpre : ∀ x : H₀, gK (pre x) = x.1 := fun x ↦ Classical.choose_spec x.2
  let f₀ : H₀ →*o B.ValueGroupˣ :=
    { toFun := fun h ↦ gL (pre h)
      map_one' := by
        have h1 : pre 1 = 1 := hgK_inj ((hpre 1).trans (map_one gK).symm)
        rw [h1, map_one]
      map_mul' := fun x y ↦ by
        have h1 : pre (x * y) = pre x * pre y := hgK_inj <| by
          rw [hpre (x * y), map_mul, hpre x, hpre y]; rfl
        rw [h1, map_mul]
      monotone' := fun x y hxy ↦ by
        apply (hgL_emb _ _).mpr; apply (hgK_emb _ _).mp
        rw [hpre x, hpre y]; exact hxy }
  have hf₀_emb : ∀ x y : H₀, f₀ x ≤ f₀ y ↔ x ≤ y := fun x y ↦ by
    change gL (pre x) ≤ gL (pre y) ↔ (x : A.ValueGroupˣ) ≤ y
    rw [hgL_emb, ← hgK_emb, hpre x, hpre y]
  have hf₀_at : ∀ u : O_F.ValueGroupˣ, ∀ hmem : gK u ∈ H₀, f₀ ⟨gK u, hmem⟩ = gL u :=
    fun u hmem ↦ congrArg gL (hgK_inj (hpre ⟨gK u, hmem⟩))
  exact ⟨gK, gL, H₀, f₀, rfl, hgK_emb, hgL_emb, hgK_at, hgL_at, hH₀_div, hf₀_emb, hf₀_at⟩

/-- Elementarily equivalent fields have the same characteristic. -/
theorem ringChar_eq_of_ringElemEquiv {K : Type u} {L : Type v}
    [_root_.Field K] [_root_.Field L] (h : RingElemEquiv K L) :
    ringChar K = ringChar L := by
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
  · have hK : CharP K (ringChar K) := ringChar.charP K
    have hL : CharP L (ringChar K) := (h.charP_iff (ringChar K)).mp hK
    exact (ringChar.eq L (ringChar K)).symm
  · have _ : CharP K 0 := h0 ▸ ringChar.charP K
    have _ : CharZero K := CharP.charP_to_charZero K
    have _ : CharZero L := h.charZero_iff.mp inferInstance
    rw [h0, ringChar.eq_zero]

private lemma comap_zmodCastHom_eq_top {p : ℕ} [Fact p.Prime] {R : Type*} [_root_.Field R]
    [CharP R p] (O : ValuationSubring R) :
    O.comap (ZMod.castHom (dvd_refl p) R) = ⊤ := by
  ext z
  simp only [_root_.ValuationSubring.mem_comap, _root_.ValuationSubring.mem_top, iff_true]
  rw [← ZMod.natCast_zmod_val z, map_natCast]
  exact natCast_mem O z.val

private lemma comap_ratCastHom_eq_top {R : Type*} [_root_.Field R] [CharZero R]
    (O : ValuationSubring R) [CharZero (ResidueField O)] :
    O.comap (Rat.castHom R) = ⊤ := by
  ext q
  simp only [_root_.ValuationSubring.mem_comap, _root_.ValuationSubring.mem_top, iff_true,
    Rat.coe_castHom, Rat.cast_def]
  have hden_unit : IsUnit ((q.den : ℕ) : O) := notMem_maximalIdeal.mp fun h ↦
    (Nat.cast_ne_zero.mpr q.den_nz : (q.den : ResidueField O) ≠ 0)
      (by simpa using (residue_eq_zero_iff _).mpr h)
  obtain ⟨u, hu⟩ := hden_unit
  have hinv : ((q.den : R))⁻¹ ∈ O := by
    have hmul : (q.den : R) * (u⁻¹.1 : R) = 1 := by
      have := congrArg O.subtype (Units.mul_inv u); rwa [map_mul, map_one, hu] at this
    have hne : (q.den : R) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    rw [show (q.den : R)⁻¹ = (u⁻¹.1 : R) from
      mul_left_cancel₀ hne (by rw [mul_inv_cancel₀ hne, hmul])]
    exact u⁻¹.1.2
  rw [div_eq_mul_inv]
  exact O.mul_mem _ _ (intCast_mem O q.num) hinv

/-- Two equal-characteristic valued fields with elementarily equivalent residue fields admit
compatible trivial-valuation embeddings from their common prime field `P` (`ZMod p` or `ℚ`),
whose ring homomorphisms into `ResidueField B` are unique. -/
theorem exists_primeField_embed_equalChar
    {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (hcharK : ringChar K = ringChar (ResidueField A))
    (hcharL : ringChar L = ringChar (ResidueField B))
    (hRes : RingElemEquiv (ResidueField A) (ResidueField B)) :
    ∃ (P : Type) (_ : _root_.Field P) (_ : PerfectField P) (ιK : P →+* K) (ιL : P →+* L),
      A.comap ιK = ⊤ ∧ B.comap ιL = ⊤ ∧ ∀ (f g : P →+* ResidueField B), f = g := by
  have hcharRes : ringChar (ResidueField A) = ringChar (ResidueField B) :=
    ringChar_eq_of_ringElemEquiv hRes
  have hcharKL : ringChar K = ringChar L := hcharK.trans (hcharRes.trans hcharL.symm)
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
  · set p := ringChar K
    have _ : Fact p.Prime := ⟨hp⟩
    have _ : CharP K p := ringChar.charP K
    have _ : CharP L p := hcharKL ▸ ringChar.charP L
    refine ⟨ZMod p, inferInstance, inferInstance, ZMod.castHom (dvd_refl p) K,
      ZMod.castHom (dvd_refl p) L, comap_zmodCastHom_eq_top A, comap_zmodCastHom_eq_top B,
      fun f g ↦ ?_⟩
    ext x
    rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]
  · have _ : CharP K 0 := h0 ▸ ringChar.charP K
    have _ : CharZero K := CharP.charP_to_charZero K
    have _ : CharP (ResidueField A) 0 := (hcharK.symm.trans h0) ▸ ringChar.charP (ResidueField A)
    have _ : CharZero (ResidueField A) := CharP.charP_to_charZero (ResidueField A)
    have _ : CharP L 0 := (hcharKL.symm.trans h0) ▸ ringChar.charP L
    have _ : CharZero L := CharP.charP_to_charZero L
    have _ : CharP (ResidueField B) 0 :=
      (hcharRes.symm.trans (hcharK.symm.trans h0)) ▸ ringChar.charP (ResidueField B)
    have _ : CharZero (ResidueField B) := CharP.charP_to_charZero (ResidueField B)
    refine ⟨ℚ, inferInstance, PerfectField.ofCharZero, Rat.castHom K, Rat.castHom L,
      comap_ratCastHom_eq_top A, comap_ratCastHom_eq_top B, fun f g ↦ Subsingleton.elim f g⟩

end PaperLib.FirstOrder.ValuedField

end
