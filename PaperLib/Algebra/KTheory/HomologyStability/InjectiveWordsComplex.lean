/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.LinearAlgebra.Finsupp.LSum

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Complex of Injective Words, Kerz Acyclicity, and Symmetric-Group Orbits

Following F. D. Farmer (*Math. Z.* **169** (1979), 159–167), S. Maazen (*Homology Stability for
the General Linear Group*, Ph.D. thesis, Utrecht, 1979), and M. Kerz (*Homology Homotopy Appl.*
**7** (2005), 77–85), this module formalizes the augmented semi-simplicial chain complex of
injective words over a finite alphabet `S`, proves Kerz's elementary acyclicity theorem in all
degrees `p < |S|` over any commutative ring `k`, and establishes the transitive action,
stabilizer identification `S_{M-(m+1)} ≃* Stab_{S_M}(σ_m)`, and disjoint-support face
conjugation of the symmetric group `Equiv.Perm (Fin M)` on injective words in `Fin M`.

## Main definitions

* `InjectiveWord S n`: injective words of length `n` in an alphabet `S` (`Fin n ↪ S`).
* `InjectiveWord.face`: the `i`-th simplicial face map omitting entry `i`.
* `wordDiff k S p`: the alternating boundary `k[Inj_{p+1}(S)] →ₗ[k] k[Inj_p(S)]`.
* `stdInjWord M m hm`: the standard base injective word `i ↦ M - (m + 1) + i` in `Fin M`.
* `stabilizerStdInjWordIso M m hm`: `Equiv.Perm (Fin (M - (m + 1))) ≃* Stab_{S_M}(stdInjWord)`.

## Main results

* `wordDiff_comp_wordDiff`: `d_p ∘ d_{p+1} = 0`.
* `wordDiff_zero_surjective` and `wordDiff_exact_succ`: Kerz's acyclicity theorem showing
  exactness of the augmented complex of injective words in all degrees `p < Fintype.card S`.
* `instIsPretransitivePermInjectiveWord`: transitivity of `Equiv.Perm (Fin M)` on
  `InjectiveWord (Fin M) n`.
* `exists_perm_face_stdInjWord_comm`: every face of `stdInjWord M (m + 1)` is carried to
  `stdInjWord M m` by a permutation fixing `{0, …, M - (m + 2) - 1}` pointwise.
-/

public noncomputable section

universe u v

namespace PaperLib.Algebra.KTheory.HomologyStability.InjectiveWordsComplex

/-- Order-preserving embedding `Fin p ↪ Fin (p + 1)` omitting `i`. -/
def succAboveEmb {p : ℕ} (i : Fin (p + 1)) : Fin p ↪ Fin (p + 1) :=
  ⟨i.succAbove, Fin.succAbove_right_injective⟩

@[simp] lemma succAboveEmb_apply {p : ℕ} (i : Fin (p + 1)) (j : Fin p) :
    succAboveEmb i j = i.succAbove j := by rfl

/-- Simplicial identity `j.succ.succAbove (i.succAbove t) = i.castSucc.succAbove (j.succAbove t)`
for `i ≤ j`. -/
lemma succAbove_comp_succAbove_of_le {p : ℕ} {i j : Fin (p + 1)} (hij : i ≤ j) (t : Fin p) :
    j.succ.succAbove (i.succAbove t) = i.castSucc.succAbove (j.succAbove t) := by
  ext
  simp only [Fin.succAbove]
  have hij' : i.val ≤ j.val := hij
  split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- An injective word of length `n` in an alphabet `S`. -/
@[ext]
structure InjectiveWord (S : Type v) (n : ℕ) where
  /-- The underlying embedding `Fin n ↪ S`. -/
  toEmbedding : Fin n ↪ S

namespace InjectiveWord

variable {S : Type v}

instance {n : ℕ} : FunLike (InjectiveWord S n) (Fin n) S where
  coe w := w.toEmbedding
  coe_injective _ _ h := InjectiveWord.ext (DFunLike.coe_injective h)

lemma injective {n : ℕ} (w : InjectiveWord S n) : Function.Injective w :=
  w.toEmbedding.injective

instance : Subsingleton (InjectiveWord S 0) where
  allEq _ _ := InjectiveWord.ext (Function.Embedding.ext fun i => i.elim0)

/-- The unique empty injective word of length `0`. -/
def emptyWord (S : Type v) : InjectiveWord S 0 :=
  ⟨⟨Fin.elim0, fun i => i.elim0⟩⟩

/-- The `i`-th simplicial face of an injective word of length `p + 1`. -/
def face {p : ℕ} (i : Fin (p + 1)) (w : InjectiveWord S (p + 1)) : InjectiveWord S p :=
  ⟨(succAboveEmb i).trans w.toEmbedding⟩

@[simp] lemma face_apply {p : ℕ} (i : Fin (p + 1)) (w : InjectiveWord S (p + 1)) (t : Fin p) :
    w.face i t = w (i.succAbove t) := by rfl

/-- Simplicial face identity `d_i ∘ d_{j+1} = d_j ∘ d_i` for `i ≤ j`. -/
lemma face_comp {p : ℕ} (i j : Fin (p + 1)) (hij : i ≤ j) (w : InjectiveWord S (p + 2)) :
    (w.face j.succ).face i = (w.face i.castSucc).face j := by
  ext t
  exact congrArg w (succAbove_comp_succAbove_of_le hij t)

/-- Left action of `Equiv.Perm S` on `InjectiveWord S n` by post-composition. -/
instance {n : ℕ} : MulAction (Equiv.Perm S) (InjectiveWord S n) where
  smul g w := ⟨w.toEmbedding.trans g.toEmbedding⟩
  one_smul w := by ext t; rfl
  mul_smul g₁ g₂ w := by ext t; rfl

@[simp] lemma smul_apply {n : ℕ} (g : Equiv.Perm S) (w : InjectiveWord S n) (t : Fin n) :
    (g • w) t = g (w t) := by rfl

@[simp] lemma face_smul {p : ℕ} (i : Fin (p + 1)) (g : Equiv.Perm S)
    (w : InjectiveWord S (p + 1)) :
    (g • w).face i = g • (w.face i) := by
  ext t; rfl

end InjectiveWord

/-! ### 1. Augmented Boundary Complex and Kerz's Acyclicity Theorem -/

/-- The alternating boundary map `d_p : k[Inj_{p+1}(S)] →ₗ[k] k[Inj_p(S)]` on the free
`k`-module of injective words; for `p = 0` this is the augmentation onto `k[Inj_0(S)] ≃ k`. -/
def wordDiff (k : Type u) [CommRing k] (S : Type v) (p : ℕ) :
    (InjectiveWord S (p + 1) →₀ k) →ₗ[k] (InjectiveWord S p →₀ k) :=
  Finsupp.lsum k fun w =>
    ∑ i : Fin (p + 1), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.lsingle (w.face i)

@[simp] lemma wordDiff_single (k : Type u) [CommRing k] (S : Type v) (p : ℕ)
    (w : InjectiveWord S (p + 1)) (r : k) :
    wordDiff k S p (Finsupp.single w r) =
      ∑ i : Fin (p + 1), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (w.face i) r := by
  simp [wordDiff, Finsupp.lsum_single]

/-- Double-boundary identity `d_p ∘ d_{p+1} = 0` on injective words. -/
theorem wordDiff_comp_wordDiff (k : Type u) [CommRing k] (S : Type v) (p : ℕ)
    (z : InjectiveWord S (p + 2) →₀ k) :
    wordDiff k S p (wordDiff k S (p + 1) z) = 0 := by
  classical
  have hsingle : ∀ (w : InjectiveWord S (p + 2)) (r : k),
      wordDiff k S p (wordDiff k S (p + 1) (Finsupp.single w r)) = 0 := by
    intro w r
    rw [wordDiff_single, map_sum]
    simp_rw [map_zsmul, wordDiff_single, Finset.smul_sum, smul_smul, ← pow_add]
    rw [← Finset.sum_product', Finset.univ_product_univ]
    let P : Fin (p + 2) × Fin (p + 1) → Prop := fun q => q.2.castSucc < q.1
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin (p + 2) × Fin (p + 1))) P]
    have hbij :
        ∑ q ∈ Finset.univ.filter P,
            ((-1 : ℤ) ^ ((q.1 : ℕ) + (q.2 : ℕ))) •
              Finsupp.single ((w.face q.1).face q.2) r =
        ∑ q ∈ Finset.univ.filter (fun q => ¬ P q),
            - (((-1 : ℤ) ^ ((q.1 : ℕ) + (q.2 : ℕ))) •
              Finsupp.single ((w.face q.1).face q.2) r) := by
      refine Finset.sum_bij
        (fun q hq => (q.2.castSucc, ⟨q.1.val - 1, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Fin.lt_def,
            Fin.val_castSucc] at hq
          omega⟩)) ?_ ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, not_lt,
          Fin.lt_def, Fin.val_castSucc] at hq ⊢
        omega
      · intro q₁ hq₁ q₂ hq₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Fin.lt_def,
          Fin.val_castSucc] at hq₁ hq₂
        have h1 := congrArg (fun x => x.1.val) h
        have h2 := congrArg (fun x => x.2.val) h
        dsimp at h1 h2
        ext <;> omega
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, not_lt, Fin.le_def,
          Fin.val_castSucc] at hq
        refine ⟨(q.2.succ, ⟨q.1.val, by omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Fin.lt_def,
            Fin.val_castSucc, Fin.val_succ]
          omega
        · ext <;> simp
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Fin.lt_def,
          Fin.val_castSucc] at hq
        let j : Fin (p + 1) := ⟨q.1.val - 1, by omega⟩
        have hj : q.1 = j.succ := Fin.ext (by change q.1.val = (q.1.val - 1) + 1; omega)
        have hle : q.2 ≤ j := Fin.le_def.2 (by change q.2.val ≤ q.1.val - 1; omega)
        change ((-1 : ℤ) ^ ((q.1 : ℕ) + (q.2 : ℕ))) •
            Finsupp.single ((w.face q.1).face q.2) r =
          - (((-1 : ℤ) ^ ((q.2.castSucc : ℕ) + (j : ℕ))) •
            Finsupp.single ((w.face q.2.castSucc).face j) r)
        conv_lhs => rw [hj]
        rw [InjectiveWord.face_comp q.2 j hle w, ← neg_zsmul]
        congr 1
        have hpow : (j.succ : ℕ) + (q.2 : ℕ) = ((q.2.castSucc : ℕ) + (j : ℕ)) + 1 := by
          simp only [Fin.val_succ, Fin.val_castSucc]; omega
        rw [hpow, pow_succ, mul_neg_one]
    rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum, map_sum]
  exact Finset.sum_eq_zero fun w _ => hsingle w (z w)

/-- Augmentation surjectivity: when `S` is nonempty, `wordDiff k S 0` is surjective. -/
theorem wordDiff_zero_surjective (k : Type u) [CommRing k] {S : Type v} [Fintype S]
    (hS : 0 < Fintype.card S) (z : InjectiveWord S 0 →₀ k) :
    ∃ b : InjectiveWord S 1 →₀ k, wordDiff k S 0 b = z := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.1 hS
  let w₀ : InjectiveWord S 1 := ⟨⟨fun _ => a, fun i j _ => Subsingleton.elim i j⟩⟩
  refine ⟨Finsupp.single w₀ (z (InjectiveWord.emptyWord S)), ?_⟩
  rw [wordDiff_single, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_zsmul]
  ext e
  rw [Subsingleton.elim e (InjectiveWord.emptyWord S),
    Subsingleton.elim (w₀.face 0) (InjectiveWord.emptyWord S)]
  simp

private lemma finsupp_sum_apply {α M : Type*} [AddCommMonoid M] {ι : Type*} (s : Finset ι)
    (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  simp

private lemma mem_support_finset_sum {α M : Type*} [AddCommMonoid M] {ι : Type*} (s : Finset ι)
    (f : ι → α →₀ M) {a : α} (ha : a ∈ (∑ i ∈ s, f i).support) :
    ∃ i ∈ s, a ∈ (f i).support := by
  by_contra hall
  push Not at hall
  have h0 : (∑ i ∈ s, f i) a = 0 := by
    rw [finsupp_sum_apply]
    exact Finset.sum_eq_zero fun i hi => Finsupp.notMem_support_iff.1 (hall i hi)
  exact Finsupp.mem_support_iff.1 ha h0

private def wordRank {S : Type v} (a : S) {n : ℕ} (w : InjectiveWord S n) : ℕ := by
  classical
  exact if h : ∃ j : Fin n, w j = a then (Classical.choose h).val + 1 else 0

private lemma wordRank_eq_succ_of_apply {S : Type v} (a : S) {n : ℕ} (w : InjectiveWord S n)
    (j : Fin n) (hj : w j = a) : wordRank a w = j.val + 1 := by
  classical
  have hex : ∃ i : Fin n, w i = a := ⟨j, hj⟩
  simp only [wordRank, dite_eq_left hex]
  have heq : Classical.choose hex = j := w.injective ((Classical.choose_spec hex).trans hj.symm)
  rw [heq]

private lemma wordRank_eq_zero_iff {S : Type v} (a : S) {n : ℕ} (w : InjectiveWord S n) :
    wordRank a w = 0 ↔ ∀ j : Fin n, w j ≠ a := by
  classical
  unfold wordRank
  split_ifs with h
  · constructor
    · intro h0; exact h0.elim
    · intro hall; obtain ⟨j, hj⟩ := h; exact (hall j hj).elim
  · simp only [true_iff]
    intro j hj; exact h ⟨j, hj⟩

private lemma wordRank_le {S : Type v} (a : S) {n : ℕ} (w : InjectiveWord S n) :
    wordRank a w ≤ n := by
  classical
  unfold wordRank
  split_ifs with h
  · exact (Classical.choose h).is_lt
  · exact Nat.zero_le n

private lemma apply_of_wordRank_eq_succ {S : Type v} (a : S) {n : ℕ} (w : InjectiveWord S n)
    {r : ℕ} (hr : r < n) (h : wordRank a w = r + 1) : w ⟨r, hr⟩ = a := by
  classical
  unfold wordRank at h
  split_ifs at h with hex
  have hval : (Classical.choose hex).val = r := Nat.succ.inj h
  have hfin : Classical.choose hex = ⟨r, hr⟩ := Fin.ext hval
  rw [← hfin]; exact Classical.choose_spec hex

private def prependWord {S : Type v} (a : S) {n : ℕ} (w : InjectiveWord S n)
    (hw : ∀ j : Fin n, w j ≠ a) : InjectiveWord S (n + 1) :=
  ⟨⟨Fin.cases a w, by
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
    · rfl
    · exfalso; exact hw j' hij.symm
    · exfalso; exact hw i' hij
    · exact congrArg Fin.succ (w.injective hij)⟩⟩

private lemma prependWord_face_zero {S : Type v} (a : S) {n : ℕ} (w : InjectiveWord S n)
    (hw : ∀ j : Fin n, w j ≠ a) : (prependWord a w hw).face 0 = w := by
  ext t; rfl

private lemma prependWord_face_succ {S : Type v} (a : S) {n : ℕ} (w : InjectiveWord S (n + 1))
    (hw : ∀ j : Fin (n + 1), w j ≠ a) (i : Fin (n + 1)) :
    (prependWord a w hw).face i.succ = prependWord a (w.face i) (fun j => hw (i.succAbove j)) := by
  ext t
  refine Fin.cases ?_ (fun s => ?_) t
  · change (prependWord a w hw) (i.succ.succAbove 0) = a
    rw [Fin.succ_succAbove_zero]; rfl
  · change (prependWord a w hw) (i.succ.succAbove s.succ) = w (i.succAbove s)
    rw [Fin.succ_succAbove_succ]; rfl

private def prependLin (k : Type u) [CommRing k] {S : Type v} (a : S) (n : ℕ) :
    (InjectiveWord S n →₀ k) →ₗ[k] (InjectiveWord S (n + 1) →₀ k) := by
  classical
  exact Finsupp.lsum k fun w =>
    if hw : ∀ j : Fin n, w j ≠ a then Finsupp.lsingle (prependWord a w hw) else 0

private lemma wordDiff_prependLin_single {k : Type u} [CommRing k] {S : Type v} (a : S) (q : ℕ)
    (w : InjectiveWord S (q + 1)) (hw : ∀ j, w j ≠ a) (c : k) :
    wordDiff k S (q + 1) (prependLin k a (q + 1) (Finsupp.single w c)) =
      Finsupp.single w c - prependLin k a q (wordDiff k S q (Finsupp.single w c)) := by
  classical
  have h1 : prependLin k a (q + 1) (Finsupp.single w c) =
      Finsupp.single (prependWord a w hw) c := by
    simp [prependLin, Finsupp.lsum_single, hw]
  rw [h1, wordDiff_single, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_zsmul,
    prependWord_face_zero, wordDiff_single, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, prependWord_face_succ]
  have hw' : ∀ j : Fin q, w.face i j ≠ a := fun j => hw (i.succAbove j)
  have h2 : prependLin k a q (Finsupp.single (w.face i) c) =
      Finsupp.single (prependWord a (w.face i) hw') c := by
    simp only [prependLin, Finsupp.lsum_single, dite_eq_left hw', Finsupp.lsingle_apply]
  rw [h2, Fin.val_succ, pow_succ, mul_neg_one, neg_zsmul]

/-- Complement alphabet `{x : S // x ≠ a ∧ x ∉ range u}` after fixing `a` and a prefix `u`. -/
private abbrev SuffixAlpha {S : Type v} (a : S) {r : ℕ} (u : InjectiveWord S r) :=
  { x : S // x ≠ a ∧ ∀ i : Fin r, u i ≠ x }

private lemma card_suffixAlpha {S : Type v} [Fintype S] (a : S) {r : ℕ}
    (u : InjectiveWord S r) (hu : ∀ i : Fin r, u i ≠ a) :
    @Fintype.card (SuffixAlpha a u) (by classical exact inferInstance) =
      Fintype.card S - (r + 1) := by
  classical
  let s : Finset S := insert a (Finset.univ.image u)
  have ha_not : a ∉ Finset.univ.image u := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact hu
  have hs_card : s.card = r + 1 := by
    rw [Finset.card_insert_of_notMem ha_not,
      Finset.card_image_of_injective _ u.injective, Finset.card_fin]
  have hpred : ∀ x : S, x ∈ sᶜ ↔ (x ≠ a ∧ ∀ i : Fin r, u i ≠ x) := by
    intro x
    simp only [Finset.mem_compl, s, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and, not_or, not_exists]
  rw [Fintype.card_of_subtype sᶜ hpred, Finset.card_compl, hs_card]

/-- Splice a prefix `u` (length `r`), the pivot `a`, and a suffix `v` (length `m`) into an
injective word of length `n` (where `r + 1 + m = n`). -/
private def spliceWord {S : Type v} (a : S) {r m n : ℕ} (hrm : r + 1 + m = n)
    (u : InjectiveWord S r) (hu : ∀ i, u i ≠ a) (v : InjectiveWord (SuffixAlpha a u) m) :
    InjectiveWord S n :=
  ⟨⟨fun t =>
      if h1 : t.val < r then u ⟨t.val, h1⟩
      else if h2 : t.val = r then a
      else (v ⟨t.val - (r + 1), by omega⟩).1, by
    intro t₁ t₂ h
    dsimp only at h
    split_ifs at h with h1₁ h2₁ h1₂ h2₂ h1₂' h2₂'
    · have := u.injective h; exact Fin.ext (by simpa using congrArg Fin.val this)
    · exact (hu _ h).elim
    · exact ((v _).2.2 _ h).elim
    · exact (hu _ h.symm).elim
    · exact Fin.ext (by omega)
    · exact ((v _).2.1 h.symm).elim
    · exact ((v _).2.2 _ h.symm).elim
    · exact ((v _).2.1 h).elim
    · have := v.injective (Subtype.ext h)
      have hv := congrArg Fin.val this
      dsimp only at hv
      exact Fin.ext (by omega)⟩⟩

private lemma spliceWord_injective {S : Type v} (a : S) {r m n : ℕ} (hrm : r + 1 + m = n)
    (u : InjectiveWord S r) (hu : ∀ i, u i ≠ a) :
    Function.Injective (spliceWord a hrm u hu) := by
  intro v₁ v₂ h
  ext j
  have ht := congrFun (congrArg DFunLike.coe h) ⟨r + 1 + j.val, by omega⟩
  change (if h1 : r + 1 + j.val < r then _ else if h2 : r + 1 + j.val = r then _
      else (v₁ ⟨(r + 1 + j.val) - (r + 1), _⟩).1) =
    (if h1 : r + 1 + j.val < r then _ else if h2 : r + 1 + j.val = r then _
      else (v₂ ⟨(r + 1 + j.val) - (r + 1), _⟩).1) at ht
  have hn1 : ¬ (r + 1 + j.val < r) := by omega
  have hn2 : r + 1 + j.val ≠ r := by omega
  rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_right hn1, dite_eq_right hn2] at ht
  exact (by simpa [Nat.add_sub_cancel_left] using ht : (v₁ j).1 = (v₂ j).1)

private lemma spliceWord_at_pivot {S : Type v} (a : S) {r m n : ℕ} (hrm : r + 1 + m = n)
    (u : InjectiveWord S r) (hu : ∀ i, u i ≠ a) (v : InjectiveWord (SuffixAlpha a u) m) :
    spliceWord a hrm u hu v ⟨r, by omega⟩ = a := by
  change (if h1 : r < r then _ else if h2 : r = r then a else _) = a
  simp

private lemma spliceWord_at_prefix {S : Type v} (a : S) {r m n : ℕ} (hrm : r + 1 + m = n)
    (u : InjectiveWord S r) (hu : ∀ i, u i ≠ a) (v : InjectiveWord (SuffixAlpha a u) m)
    (i : Fin r) :
    spliceWord a hrm u hu v ⟨i.val, by omega⟩ = u i := by
  change (if h1 : i.val < r then u ⟨i.val, h1⟩ else _) = u i
  rw [dite_eq_left i.is_lt]

private lemma wordRank_spliceWord {S : Type v} (a : S) {r m n : ℕ} (hrm : r + 1 + m = n)
    (u : InjectiveWord S r) (hu : ∀ i, u i ≠ a) (v : InjectiveWord (SuffixAlpha a u) m) :
    wordRank a (spliceWord a hrm u hu v) = r + 1 :=
  wordRank_eq_succ_of_apply a _ ⟨r, by omega⟩ (spliceWord_at_pivot a hrm u hu v)

private lemma spliceWord_face_gt {S : Type v} (a : S) {r m n : ℕ} (hrm : r + 1 + m = n)
    (u : InjectiveWord S r) (hu : ∀ i, u i ≠ a) (v : InjectiveWord (SuffixAlpha a u) (m + 1))
    (j : Fin (m + 1)) :
    (spliceWord a (show r + 1 + (m + 1) = n + 1 by omega) u hu v).face
        ⟨r + 1 + j.val, by omega⟩ =
      spliceWord a hrm u hu (v.face j) := by
  have hrm1 : r + 1 + (m + 1) = n + 1 := by omega
  ext t
  change (spliceWord a hrm1 u hu v) ((⟨r + 1 + j.val, by omega⟩ : Fin (n + 1)).succAbove t) =
    (spliceWord a hrm u hu (v.face j)) t
  have hlt_iff : t.castSucc < (⟨r + 1 + j.val, by omega⟩ : Fin (n + 1)) ↔
      t.val < r + 1 + j.val := Iff.rfl
  by_cases ht1 : t.val < r
  · have hsa : ((⟨r + 1 + j.val, by omega⟩ : Fin (n + 1)).succAbove t).val = t.val := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (hlt_iff.2 (by omega))]; rfl
    change (if h1 : _ < r then _ else _) = (if h1 : t.val < r then _ else _)
    rw [dite_eq_left (by omega), dite_eq_left ht1]
    exact congrArg u (Fin.ext hsa)
  · by_cases ht2 : t.val = r
    · have hsa : ((⟨r + 1 + j.val, by omega⟩ : Fin (n + 1)).succAbove t).val = r := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (hlt_iff.2 (by omega))]; exact ht2
      change (if h1 : _ < r then _ else if h2 : _ = r then a else _) =
        (if h1 : t.val < r then _ else if h2 : t.val = r then a else _)
      rw [dite_eq_right (by omega), dite_eq_left hsa, dite_eq_right ht1, dite_eq_left ht2]
    · have hgt : r + 1 ≤ t.val := by omega
      let s : Fin m := ⟨t.val - (r + 1), by omega⟩
      have hsa_val : ((⟨r + 1 + j.val, by omega⟩ : Fin (n + 1)).succAbove t).val =
          r + 1 + (j.succAbove s).val := by
        simp only [Fin.succAbove]
        split_ifs with h₁ h₂ h₂
        · simp [s] at h₁ h₂ ⊢; omega
        · simp [Fin.lt_def, s] at h₁ h₂; omega
        · simp [Fin.lt_def, s] at h₁ h₂; omega
        · simp [s] at h₁ h₂ ⊢; omega
      change (if h1 : _ < r then _ else if h2 : _ = r then _ else _) =
        (if h1 : t.val < r then _ else if h2 : t.val = r then _ else _)
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right ht1, dite_eq_right ht2]
      exact congrArg (fun x : SuffixAlpha a u => x.1) (congrArg v (Fin.ext (by
        change ((⟨r + 1 + j.val, by omega⟩ : Fin (n + 1)).succAbove t).val - (r + 1) =
          (j.succAbove s).val
        rw [hsa_val]; omega)))

private lemma wordRank_face_le_of_le {S : Type v} (a : S) {r m n : ℕ} (hrm : r + 1 + m = n)
    (u : InjectiveWord S r) (hu : ∀ i, u i ≠ a) (v : InjectiveWord (SuffixAlpha a u) (m + 1))
    (i : Fin (n + 1)) (hi : i.val ≤ r) :
    wordRank a ((spliceWord a (show r + 1 + (m + 1) = n + 1 by omega) u hu v).face i) ≤ r := by
  have hrm1 : r + 1 + (m + 1) = n + 1 := by omega
  by_cases hir : i.val = r
  · have hzero : ∀ t : Fin n,
        (spliceWord a hrm1 u hu v).face i t ≠ a := by
      intro t hta
      have hpiv := spliceWord_at_pivot a hrm1 u hu v
      have heq := (spliceWord a hrm1 u hu v).injective (hta.trans hpiv.symm)
      have hne := Fin.succAbove_ne i t
      apply hne
      exact heq.trans (Fin.ext hir.symm)
    rw [(wordRank_eq_zero_iff a _).2 hzero]
    exact Nat.zero_le r
  · have hlt : i.val < r := by omega
    have hr1 : r - 1 < n := by omega
    have hsa : i.succAbove ⟨r - 1, hr1⟩ = ⟨r, by omega⟩ := by
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by change i.val ≤ r - 1; omega))]
      exact Fin.ext (by change (r - 1) + 1 = r; omega)
    have hval : (spliceWord a hrm1 u hu v).face i ⟨r - 1, hr1⟩ = a := by
      change (spliceWord a hrm1 u hu v) (i.succAbove ⟨r - 1, hr1⟩) = a
      rw [hsa]; exact spliceWord_at_pivot a hrm1 u hu v
    rw [wordRank_eq_succ_of_apply a _ ⟨r - 1, hr1⟩ hval]
    dsimp; omega

private def extractPrefix {S : Type v} {r n : ℕ} (hr : r ≤ n) (w : InjectiveWord S n) :
    InjectiveWord S r :=
  ⟨(Fin.castLEEmb hr).trans w.toEmbedding⟩

private lemma exists_splice_of_wordRank_eq_succ {S : Type v} (a : S) {r m n : ℕ}
    (hrm : r + 1 + m = n) (w : InjectiveWord S n) (hrk : wordRank a w = r + 1) :
    ∃ (hu : ∀ i : Fin r, extractPrefix (by omega : r ≤ n) w i ≠ a)
      (v : InjectiveWord (SuffixAlpha a (extractPrefix (by omega : r ≤ n) w)) m),
      spliceWord a hrm (extractPrefix (by omega : r ≤ n) w) hu v = w := by
  have hpiv : w ⟨r, by omega⟩ = a := apply_of_wordRank_eq_succ a w (by omega) hrk
  let u := extractPrefix (by omega : r ≤ n) w
  have hu : ∀ i : Fin r, u i ≠ a := by
    intro i hi
    have heq := w.injective (hi.trans hpiv.symm)
    have hval := congrArg Fin.val heq
    dsimp [u, extractPrefix] at hval; omega
  let v : InjectiveWord (SuffixAlpha a u) m :=
    ⟨⟨fun j => ⟨w ⟨r + 1 + j.val, by omega⟩,
        ⟨fun h => by
          have := congrArg Fin.val (w.injective (h.trans hpiv.symm)); dsimp at this; omega,
         fun i h => by
          have := congrArg Fin.val (w.injective h); dsimp [u, extractPrefix] at this; omega⟩⟩,
      fun j₁ j₂ h => by
        have := congrArg Fin.val (w.injective (congrArg Subtype.val h))
        dsimp at this; exact Fin.ext (by omega)⟩⟩
  refine ⟨hu, v, ?_⟩
  ext t
  change (if h1 : t.val < r then _ else if h2 : t.val = r then a else _) = w t
  split_ifs with h1 h2
  · rfl
  · rw [← hpiv]; exact congrArg w (Fin.ext h2.symm)
  · exact congrArg w (Fin.ext (by dsimp; omega))

private def sliceFinsupp {k : Type u} [CommRing k] {S : Type v} (a : S) {r m n : ℕ}
    (hrm : r + 1 + m = n) (u : InjectiveWord S r) (hu : ∀ i, u i ≠ a)
    (z : InjectiveWord S n →₀ k) : InjectiveWord (SuffixAlpha a u) m →₀ k := by
  classical
  exact z.sum fun w c =>
    if h : ∃ v : InjectiveWord (SuffixAlpha a u) m, spliceWord a hrm u hu v = w then
      Finsupp.single (Classical.choose h) c
    else 0

private lemma sliceFinsupp_apply {k : Type u} [CommRing k] {S : Type v} (a : S) {r m n : ℕ}
    (hrm : r + 1 + m = n) (u : InjectiveWord S r) (hu : ∀ i, u i ≠ a)
    (z : InjectiveWord S n →₀ k) (v : InjectiveWord (SuffixAlpha a u) m) :
    sliceFinsupp a hrm u hu z v = z (spliceWord a hrm u hu v) := by
  classical
  unfold sliceFinsupp
  rw [Finsupp.sum, finsupp_sum_apply]
  by_cases hmem : spliceWord a hrm u hu v ∈ z.support
  · rw [Finset.sum_eq_single (spliceWord a hrm u hu v)]
    · have hex : ∃ v', spliceWord a hrm u hu v' = spliceWord a hrm u hu v := ⟨v, rfl⟩
      rw [dite_eq_left hex]
      have hch : Classical.choose hex = v :=
        spliceWord_injective a hrm u hu (Classical.choose_spec hex)
      rw [hch, Finsupp.single_eq_same]
    · intro w _ hne
      split_ifs with hex
      · apply Finsupp.single_eq_of_ne
        intro heq; apply hne
        rw [heq, Classical.choose_spec hex]
      · simp
    · intro hnot; exact (hnot hmem).elim
  · rw [Finsupp.notMem_support_iff.1 hmem]
    refine Finset.sum_eq_zero fun w hw => ?_
    split_ifs with hex
    · apply Finsupp.single_eq_of_ne
      intro heq; apply hmem
      rw [heq, Classical.choose_spec hex]; exact hw
    · simp

private lemma wordDiff_apply_spliceWord {k : Type u} [CommRing k] {S : Type v} (a : S)
    {r m n : ℕ} (hrm : r + 1 + m = n) (u : InjectiveWord S r) (hu : ∀ i, u i ≠ a)
    (z : InjectiveWord S (n + 1) →₀ k)
    (hbound : ∀ w ∈ z.support, wordRank a w ≤ r + 1)
    (v' : InjectiveWord (SuffixAlpha a u) m) :
    wordDiff k S n z (spliceWord a hrm u hu v') =
      ((-1 : ℤ) ^ (r + 1)) •
        wordDiff k (SuffixAlpha a u) m
          (sliceFinsupp a (show r + 1 + (m + 1) = n + 1 by omega) u hu z) v' := by
  classical
  have hrm1 : r + 1 + (m + 1) = n + 1 := by omega
  let w' := spliceWord a hrm u hu v'
  have hL : wordDiff k S n z w' =
      ∑ w ∈ z.support, ∑ i : Fin (n + 1),
        if w.face i = w' then ((-1 : ℤ) ^ (i : ℕ)) • z w else 0 := by
    conv_lhs => rw [← Finsupp.sum_single z, Finsupp.sum]
    rw [map_sum, finsupp_sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [wordDiff_single, finsupp_sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Finsupp.single_apply, eq_comm]
  let z_u := sliceFinsupp a hrm1 u hu z
  have hR : wordDiff k (SuffixAlpha a u) m z_u v' =
      ∑ v ∈ z_u.support, ∑ j : Fin (m + 1),
        if v.face j = v' then ((-1 : ℤ) ^ (j : ℕ)) • z_u v else 0 := by
    conv_lhs => rw [← Finsupp.sum_single z_u, Finsupp.sum]
    rw [map_sum, finsupp_sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [wordDiff_single, finsupp_sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Finsupp.single_apply, eq_comm]
  rw [hL, hR, Finset.smul_sum]
  simp_rw [Finset.smul_sum, smul_ite, smul_zero, smul_smul, ← pow_add]
  let S_L := z.support.filter fun w => ∃ v, spliceWord a hrm1 u hu v = w
  have hL_filter :
      ∑ w ∈ z.support, ∑ i : Fin (n + 1),
          (if w.face i = w' then ((-1 : ℤ) ^ (i : ℕ)) • z w else 0) =
      ∑ w ∈ S_L, ∑ i : Fin (n + 1),
          (if w.face i = w' then ((-1 : ℤ) ^ (i : ℕ)) • z w else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not z.support
      (fun w => ∃ v, spliceWord a hrm1 u hu v = w)]
    have hzero : ∑ w ∈ z.support.filter (fun w => ¬ ∃ v, spliceWord a hrm1 u hu v = w),
        ∑ i : Fin (n + 1),
          (if w.face i = w' then ((-1 : ℤ) ^ (i : ℕ)) • z w else 0) = 0 := by
      refine Finset.sum_eq_zero fun w hw => Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.mem_filter] at hw
      split_ifs with hfi
      · exfalso
        have hw_le : wordRank a w ≤ r + 1 := hbound w hw.1
        have hpiv : w (i.succAbove ⟨r, by omega⟩) = a := by
          have := congrFun (congrArg DFunLike.coe hfi) ⟨r, by omega⟩
          exact this.trans (spliceWord_at_pivot a hrm u hu v')
        have hrk : wordRank a w = (i.succAbove ⟨r, by omega⟩).val + 1 :=
          wordRank_eq_succ_of_apply a w _ hpiv
        have hi_gt : r < i.val := by
          by_contra hle
          push Not at hle
          have hsa : i.succAbove ⟨r, by omega⟩ = (⟨r, by omega⟩ : Fin n).succ :=
            Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by change i.val ≤ r; omega))
          rw [hsa, Fin.val_succ] at hrk
          dsimp at hrk; omega
        have hsa_r : i.succAbove ⟨r, by omega⟩ = ⟨r, by omega⟩ := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by change r < i.val; omega))]; rfl
        rw [hsa_r] at hrk
        obtain ⟨hu', v, hv⟩ := exists_splice_of_wordRank_eq_succ a hrm1 w hrk
        have hu_eq : extractPrefix (by omega : r ≤ n + 1) w = u := by
          ext t
          have ht := congrFun (congrArg DFunLike.coe hfi) ⟨t.val, by omega⟩
          have hsat : i.succAbove ⟨t.val, by omega⟩ = ⟨t.val, by omega⟩ := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by change t.val < i.val; omega))]
            rfl
          change w ⟨t.val, by omega⟩ = u t
          rw [← hsat]
          exact ht.trans (spliceWord_at_prefix a hrm u hu v' t)
        subst hu_eq
        exact hw.2 ⟨v, hv⟩
      · rfl
    rw [hzero, add_zero]
  rw [hL_filter]
  refine Finset.sum_bij (fun w hw => Classical.choose (Finset.mem_filter.1 hw).2) ?_ ?_ ?_ ?_
  · intro w hw
    rw [Finsupp.mem_support_iff, sliceFinsupp_apply,
      Classical.choose_spec (Finset.mem_filter.1 hw).2]
    exact Finsupp.mem_support_iff.1 (Finset.mem_filter.1 hw).1
  · intro w₁ hw₁ w₂ hw₂ heq
    rw [← Classical.choose_spec (Finset.mem_filter.1 hw₁).2,
      ← Classical.choose_spec (Finset.mem_filter.1 hw₂).2, heq]
  · intro v hv
    refine ⟨spliceWord a hrm1 u hu v, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finsupp.mem_support_iff.2 ?_, ⟨v, rfl⟩⟩
      simpa [z_u, sliceFinsupp_apply] using Finsupp.mem_support_iff.1 hv
    · exact spliceWord_injective a hrm1 u hu
        (Classical.choose_spec
          (⟨v, rfl⟩ : ∃ v', spliceWord a hrm1 u hu v' = spliceWord a hrm1 u hu v))
  · intro w hw
    set v := Classical.choose (Finset.mem_filter.1 hw).2
    have hvw : spliceWord a hrm1 u hu v = w := Classical.choose_spec (Finset.mem_filter.1 hw).2
    have hzw : z_u v = z w := by rw [sliceFinsupp_apply, hvw]
    rw [hzw, ← hvw]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (n + 1)))
      (fun i => r < i.val)]
    have hlow : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => ¬ r < i.val),
        (if (spliceWord a hrm1 u hu v).face i = w' then
          ((-1 : ℤ) ^ (i : ℕ)) • z (spliceWord a hrm1 u hu v) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_filter] at hi
      split_ifs with heq
      · exfalso
        have hle := wordRank_face_le_of_le a hrm u hu v i (by omega)
        rw [heq, wordRank_spliceWord] at hle
        omega
      · rfl
    rw [hlow, add_zero]
    refine Finset.sum_bij (fun i hi => ⟨i.val - (r + 1), by
        rw [Finset.mem_filter] at hi; omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro i₁ hi₁ i₂ hi₂ h
      rw [Finset.mem_filter] at hi₁ hi₂
      have hv := congrArg Fin.val h; dsimp at hv
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨r + 1 + j.val, by omega⟩, by simp; omega, Fin.ext (by simp)⟩
    · intro i hi
      rw [Finset.mem_filter] at hi
      let j : Fin (m + 1) := ⟨i.val - (r + 1), by omega⟩
      have hij : i = ⟨r + 1 + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      have hpow : (i : ℕ) = r + 1 + (j : ℕ) := by dsimp [j]; omega
      have hface : (spliceWord a hrm1 u hu v).face i = spliceWord a hrm u hu (v.face j) := by
        rw [hij, spliceWord_face_gt a hrm u hu v j]
      have hiff : spliceWord a hrm u hu (v.face j) = w' ↔ v.face j = v' :=
        ⟨fun h => spliceWord_injective a hrm u hu h, fun h => congrArg _ h⟩
      change (if (spliceWord a hrm1 u hu v).face i = w' then
          ((-1 : ℤ) ^ (i : ℕ)) • z (spliceWord a hrm1 u hu v) else 0) =
        if v.face j = v' then
          ((-1 : ℤ) ^ (r + 1 + (j : ℕ))) • z (spliceWord a hrm1 u hu v) else 0
      rw [hface, hpow]
      simp [hiff]

private lemma wordDiff_exact_rank_succ {k : Type u} [CommRing k] {S : Type v}
    (a : S) (q r : ℕ) (hrq : r ≤ q) (z : InjectiveWord S (q + 1) →₀ k)
    (hbound : ∀ w ∈ z.support, wordRank a w ≤ r + 1)
    (hex_b : ∀ (u : InjectiveWord S r) (hu : ∀ i, u i ≠ a),
      ∃ b_u : InjectiveWord (SuffixAlpha a u) (q - r + 1) →₀ k,
        wordDiff k (SuffixAlpha a u) (q - r) b_u =
          sliceFinsupp a (show r + 1 + (q - r) = q + 1 by omega) u hu z) :
    ∃ b₁ : InjectiveWord S (q + 2) →₀ k,
      ∀ w ∈ (z - wordDiff k S (q + 1) b₁).support, wordRank a w ≤ r := by
  classical
  let m : ℕ := q - r
  have hrm1 : r + 1 + m = q + 1 := by omega
  have hrm2 : r + 1 + (m + 1) = q + 2 := by omega
  let U : Finset (InjectiveWord S r) :=
    (z.support.image (extractPrefix (by omega : r ≤ q + 1))).filter
      (fun u => ∀ i, u i ≠ a)
  let b₁ : InjectiveWord S (q + 2) →₀ k :=
    ∑ u ∈ U.attach,
      ((-1 : ℤ) ^ (r + 1)) •
        Finsupp.mapDomain (spliceWord a hrm2 u.1 (Finset.mem_filter.1 u.2).2)
          (Classical.choose (hex_b u.1 (Finset.mem_filter.1 u.2).2))
  have hb₁_bound : ∀ w ∈ b₁.support, wordRank a w ≤ r + 1 := by
    intro w hw
    obtain ⟨u, _, huw⟩ := mem_support_finset_sum U.attach _ hw
    have hmem2 := Finsupp.support_smul huw
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hmem2)
    rw [wordRank_spliceWord]
  refine ⟨b₁, fun w hw => ?_⟩
  by_contra hgt
  push Not at hgt
  have hle1 : wordRank a w ≤ r + 1 := by
    have hsub := Finsupp.support_sub hw
    rcases Finset.mem_union.1 hsub with hzw | hbw
    · exact hbound w hzw
    · conv at hbw => rw [← Finsupp.sum_single b₁, Finsupp.sum, map_sum]
      obtain ⟨w₂, hw₂, hww₂⟩ := mem_support_finset_sum b₁.support _ hbw
      rw [wordDiff_single] at hww₂
      obtain ⟨i, _, hiw⟩ := mem_support_finset_sum Finset.univ _ hww₂
      have hiw' := Finsupp.support_smul hiw
      rw [Finsupp.mem_support_single] at hiw'
      rcases hiw' with ⟨rfl, _⟩
      have hw₂_le := hb₁_bound w₂ hw₂
      by_cases hw₂_eq : wordRank a w₂ = r + 1
      · obtain ⟨hu₂, v₂, hv₂⟩ := exists_splice_of_wordRank_eq_succ a hrm2 w₂ hw₂_eq
        rw [← hv₂]
        by_cases hi : i.val ≤ r
        · exact (wordRank_face_le_of_le a hrm1 _ hu₂ v₂ i hi).trans (Nat.le_succ r)
        · let j : Fin (m + 1) := ⟨i.val - (r + 1), by omega⟩
          have hij : i = ⟨r + 1 + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          rw [hij, spliceWord_face_gt a hrm1 _ hu₂ v₂ j, wordRank_spliceWord]
      · exfalso
        have hw₂_lt : wordRank a w₂ ≤ r := by omega
        have hface_le : wordRank a (w₂.face i) ≤ wordRank a w₂ := by
          by_cases h0 : wordRank a (w₂.face i) = 0
          · rw [h0]; exact Nat.zero_le _
          · obtain ⟨t, ht⟩ : ∃ t, w₂.face i t = a := by
              by_contra hall; push Not at hall
              exact h0 ((wordRank_eq_zero_iff a _).2 hall)
            rw [wordRank_eq_succ_of_apply a _ t ht,
              wordRank_eq_succ_of_apply a w₂ (i.succAbove t) ht]
            have : t.val ≤ (i.succAbove t).val := by
              simp only [Fin.succAbove]; split_ifs <;> simp
            omega
        omega
  have hweq : wordRank a w = r + 1 := by omega
  let u := extractPrefix (by omega : r ≤ q + 1) w
  obtain ⟨hu, v, hvw⟩ := exists_splice_of_wordRank_eq_succ a hrm1 w hweq
  change spliceWord a hrm1 u hu v = w at hvw
  have hval_b₁ : wordDiff k S (q + 1) b₁ w = z w := by
    rw [← hvw, wordDiff_apply_spliceWord a hrm1 u hu b₁ hb₁_bound v]
    have hslice : sliceFinsupp a hrm2 u hu b₁ =
        if huU : u ∈ U then
          ((-1 : ℤ) ^ (r + 1)) •
            Classical.choose (hex_b u (Finset.mem_filter.1 huU).2)
        else 0 := by
      ext v₁
      rw [sliceFinsupp_apply]
      dsimp only [b₁]
      rw [finsupp_sum_apply]
      by_cases huU : u ∈ U
      · rw [dite_eq_left huU, Finset.sum_eq_single ⟨u, huU⟩]
        · simp only [Finsupp.smul_apply]
          congr 1
          rw [Finsupp.mapDomain, Finsupp.sum, finsupp_sum_apply]
          set g := Classical.choose (hex_b u (Finset.mem_filter.1 huU).2)
          by_cases hv₁ : v₁ ∈ g.support
          · rw [Finset.sum_eq_single v₁]
            · simp
            · intro v₂ _ hne
              exact Finsupp.single_eq_of_ne (fun h => hne (spliceWord_injective a hrm2 u _ h.symm))
            · intro hnot; exact (hnot hv₁).elim
          · rw [Finsupp.notMem_support_iff.1 hv₁]
            refine Finset.sum_eq_zero fun v₂ hv₂ => ?_
            exact Finsupp.single_eq_of_ne fun h =>
              hv₁ (spliceWord_injective a hrm2 u _ h.symm ▸ hv₂)
        · intro u' _ hne
          simp only [Finsupp.smul_apply]
          have hne_u : u'.1 ≠ u := fun h => hne (Subtype.ext h)
          have h0 : Finsupp.mapDomain (spliceWord a hrm2 u'.1 (Finset.mem_filter.1 u'.2).2)
              (Classical.choose (hex_b u'.1 (Finset.mem_filter.1 u'.2).2))
              (spliceWord a hrm2 u hu v₁) = 0 := by
            by_contra hnz
            obtain ⟨v₂, _, hv₂⟩ := Finset.mem_image.1
              (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hnz))
            apply hne_u
            ext t
            have ht := congrFun (congrArg DFunLike.coe hv₂) ⟨t.val, by omega⟩
            rw [spliceWord_at_prefix, spliceWord_at_prefix] at ht
            exact ht
          rw [h0, smul_zero]
        · intro hnot; exact (hnot (Finset.mem_attach U ⟨u, huU⟩)).elim
      · rw [dite_eq_right huU, Finsupp.zero_apply]
        refine Finset.sum_eq_zero fun u' _ => ?_
        simp only [Finsupp.smul_apply]
        have hne_u : u'.1 ≠ u := fun h => huU (h ▸ u'.2)
        have h0 : Finsupp.mapDomain (spliceWord a hrm2 u'.1 (Finset.mem_filter.1 u'.2).2)
            (Classical.choose (hex_b u'.1 (Finset.mem_filter.1 u'.2).2))
            (spliceWord a hrm2 u hu v₁) = 0 := by
          by_contra hnz
          obtain ⟨v₂, _, hv₂⟩ := Finset.mem_image.1
            (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hnz))
          apply hne_u
          ext t
          have ht := congrFun (congrArg DFunLike.coe hv₂) ⟨t.val, by omega⟩
          rw [spliceWord_at_prefix, spliceWord_at_prefix] at ht
          exact ht
        rw [h0, smul_zero]
    rw [hslice]
    by_cases huU : u ∈ U
    · rw [dite_eq_left huU, map_zsmul, Classical.choose_spec (hex_b u _),
        Finsupp.smul_apply, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
        one_pow, one_zsmul, sliceFinsupp_apply]
    · rw [dite_eq_right huU, map_zero, Finsupp.zero_apply, smul_zero]
      symm
      by_contra hzw
      apply huU
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_image.2
        ⟨w, Finsupp.mem_support_iff.2 (by rwa [← hvw]), rfl⟩, hu⟩
  exact Finsupp.mem_support_iff.1 hw (by simp [Finsupp.sub_apply, hval_b₁])

private theorem wordDiff_exact_of_card_eq {k : Type u} [CommRing k] :
    ∀ (n : ℕ) (S : Type v) [Fintype S], Fintype.card S = n →
      ∀ (q : ℕ), q + 1 < n → ∀ z : InjectiveWord S (q + 1) →₀ k,
        wordDiff k S q z = 0 →
        ∃ b : InjectiveWord S (q + 2) →₀ k, wordDiff k S (q + 1) b = z := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro S _ hcard q hqn
    obtain ⟨a⟩ := Fintype.card_pos_iff.1 (by omega : 0 < Fintype.card S)
    have hrank : ∀ r ≤ q + 1, ∀ z : InjectiveWord S (q + 1) →₀ k,
        wordDiff k S q z = 0 → (∀ w ∈ z.support, wordRank a w ≤ r) →
        ∃ b : InjectiveWord S (q + 2) →₀ k, wordDiff k S (q + 1) b = z := by
      intro r
      induction r with
      | zero =>
        intro _ z hz hbound
        refine ⟨prependLin k a (q + 1) z, ?_⟩
        have hstep : wordDiff k S (q + 1) (prependLin k a (q + 1) z) =
            z - prependLin k a q (wordDiff k S q z) := by
          conv_lhs => rw [← Finsupp.sum_single z, Finsupp.sum]
          rw [map_sum, map_sum]
          conv_rhs => rw [← Finsupp.sum_single z, Finsupp.sum, map_sum, map_sum,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun w hw => ?_
          have hw0 : ∀ j, w j ≠ a :=
            (wordRank_eq_zero_iff a w).1 (Nat.eq_zero_of_le_zero (hbound w hw))
          exact wordDiff_prependLin_single a q w hw0 (z w)
        rw [hstep, hz, map_zero, sub_zero]
      | succ r ihr =>
        intro hrq z hz hbound
        have hex_b : ∀ (u : InjectiveWord S r) (hu : ∀ i, u i ≠ a),
            ∃ b_u : InjectiveWord (SuffixAlpha a u) (q - r + 1) →₀ k,
              wordDiff k (SuffixAlpha a u) (q - r) b_u =
                sliceFinsupp a (show r + 1 + (q - r) = q + 1 by omega) u hu z := by
          intro u hu
          classical
          have hcu := card_suffixAlpha a u hu
          have haux : ∀ (m : ℕ) (hrm : r + 1 + m = q + 1),
              ∃ b_u : InjectiveWord (SuffixAlpha a u) (m + 1) →₀ k,
                wordDiff k (SuffixAlpha a u) m b_u = sliceFinsupp a hrm u hu z := by
            intro m
            rcases m with _ | m'
            · intro _
              exact wordDiff_zero_surjective k (by omega) _
            · intro hrm
              have hcy : wordDiff k (SuffixAlpha a u) m' (sliceFinsupp a hrm u hu z) = 0 := by
                ext v'
                have hval := wordDiff_apply_spliceWord a (show r + 1 + m' = q by omega) u hu z
                  hbound v'
                rw [hz, Finsupp.zero_apply] at hval
                have hmul := congrArg (fun c : k => ((-1 : ℤ) ^ (r + 1)) • c) hval.symm
                simp only [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
                  one_zsmul, smul_zero] at hmul
                exact hmul
              exact ih (Fintype.card S - (r + 1)) (by omega) (SuffixAlpha a u) hcu m' (by omega)
                _ hcy
          exact haux (q - r) (by omega)
        obtain ⟨b₁, hb₁⟩ := wordDiff_exact_rank_succ a q r (by omega) z hbound hex_b
        have hz' : wordDiff k S q (z - wordDiff k S (q + 1) b₁) = 0 := by
          rw [map_sub, hz, wordDiff_comp_wordDiff, sub_zero]
        obtain ⟨b₂, hb₂⟩ := ihr (by omega) (z - wordDiff k S (q + 1) b₁) hz' hb₁
        refine ⟨b₁ + b₂, ?_⟩
        rw [map_add, hb₂, add_sub_cancel]
    intro z hz
    exact hrank (q + 1) le_rfl z hz (fun w _ => wordRank_le a w)

/-- **Kerz's Acyclicity Theorem (2005).** For any finite alphabet `S`, any commutative ring `k`, and
any degree `q + 1 < |S|`, every `q`-cycle in the augmented complex of injective words over `S` is a
boundary. -/
theorem wordDiff_exact_succ (k : Type u) [CommRing k] {S : Type v} [Fintype S]
    (q : ℕ) (hq : q + 1 < Fintype.card S) (z : InjectiveWord S (q + 1) →₀ k)
    (hz : wordDiff k S q z = 0) :
    ∃ b : InjectiveWord S (q + 2) →₀ k, wordDiff k S (q + 1) b = z :=
  wordDiff_exact_of_card_eq (Fintype.card S) S rfl q hq z hz

/-! ### 2. Symmetric-Group Transitivity, Stabilizers, and Disjoint-Support Conjugators -/

/-- The standard base injective word `σ_m : i ↦ M - (m + 1) + i` in `Fin M` for `m < M`. -/
def stdInjWord (M m : ℕ) (hm : m < M) : InjectiveWord (Fin M) (m + 1) :=
  ⟨⟨fun i => ⟨M - (m + 1) + i.val, by omega⟩, fun i j h => by
    have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)⟩⟩

@[simp] lemma stdInjWord_apply (M m : ℕ) (hm : m < M) (i : Fin (m + 1)) :
    (stdInjWord M m hm i : ℕ) = M - (m + 1) + i.val := by rfl

/-- Transitivity of `Equiv.Perm (Fin M)` on injective words of any fixed length `n`. -/
theorem exists_perm_smul_eq (M n : ℕ) (w₁ w₂ : InjectiveWord (Fin M) n) :
    ∃ g : Equiv.Perm (Fin M), g • w₁ = w₂ := by
  classical
  let s₁ : Finset (Fin M) := Finset.univ.image w₁
  let s₂ : Finset (Fin M) := Finset.univ.image w₂
  have hc₁ : s₁.card = n := by
    rw [Finset.card_image_of_injective _ w₁.injective, Finset.card_fin]
  have hc₂ : s₂.card = n := by
    rw [Finset.card_image_of_injective _ w₂.injective, Finset.card_fin]
  have hmem₁ : ∀ x : Fin M, x ∈ s₁ ↔ x ∈ Set.range w₁ := by
    intro x; simp [s₁]
  have hmem₂ : ∀ x : Fin M, x ∈ s₂ ↔ x ∈ Set.range w₂ := by
    intro x; simp [s₂]
  let e₁ : { x : Fin M // x ∈ s₁ } ≃ { x : Fin M // x ∈ s₂ } :=
    (Equiv.subtypeEquivRight hmem₁).trans <|
      (Equiv.ofInjective w₁ w₁.injective).symm.trans <|
        (Equiv.ofInjective w₂ w₂.injective).trans
          (Equiv.subtypeEquivRight hmem₂).symm
  have hcompl_card : Fintype.card { x : Fin M // ¬ x ∈ s₁ } =
      Fintype.card { x : Fin M // ¬ x ∈ s₂ } := by
    rw [Fintype.card_of_subtype s₁ᶜ (fun x => Finset.mem_compl),
      Fintype.card_of_subtype s₂ᶜ (fun x => Finset.mem_compl),
      Finset.card_compl, Finset.card_compl, hc₁, hc₂]
  let e₂ : { x : Fin M // ¬ x ∈ s₁ } ≃ { x : Fin M // ¬ x ∈ s₂ } :=
    Fintype.equivOfCardEq hcompl_card
  let g : Equiv.Perm (Fin M) :=
    (Equiv.sumCompl (· ∈ s₁)).symm.trans
      ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ s₂)))
  refine ⟨g, InjectiveWord.ext (Function.Embedding.ext fun i => ?_)⟩
  have hi : w₁ i ∈ s₁ := Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩
  change g (w₁ i) = w₂ i
  simp only [g, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hi, Equiv.sumCongr_apply,
    Sum.map_inl, Equiv.sumCompl_apply_inl, e₁, Equiv.subtypeEquivRight_symm_apply_coe]
  rw [show (Equiv.subtypeEquivRight hmem₁) ⟨w₁ i, hi⟩ =
      Equiv.ofInjective w₁ w₁.injective i from Subtype.ext rfl,
    Equiv.symm_apply_apply]
  rfl

/-- `Equiv.Perm (Fin M)` acts transitively on `InjectiveWord (Fin M) n`. -/
instance instIsPretransitivePermInjectiveWord (M n : ℕ) :
    MulAction.IsPretransitive (Equiv.Perm (Fin M)) (InjectiveWord (Fin M) n) :=
  ⟨exists_perm_smul_eq M n⟩

/-- Stabilizer identification `Equiv.Perm (Fin (M - (m + 1))) ≃* Stab_{S_M}(stdInjWord M m)` whose
underlying inclusion is `Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb _)`. -/
def stabilizerStdInjWordIso (M m : ℕ) (hm : m < M) :
    Equiv.Perm (Fin (M - (m + 1))) ≃*
      MulAction.stabilizer (Equiv.Perm (Fin M)) (stdInjWord M m hm) :=
  MulEquiv.ofBijective
    ({ toFun := fun h =>
        ⟨Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb (Nat.sub_le M (m + 1))) h, by
          rw [MulAction.mem_stabilizer_iff]
          refine InjectiveWord.ext (Function.Embedding.ext fun i => ?_)
          change Equiv.Perm.viaEmbedding h (Fin.castLEEmb (Nat.sub_le M (m + 1)))
            (stdInjWord M m hm i) = stdInjWord M m hm i
          apply Equiv.Perm.viaEmbedding_apply_of_notMem
          rintro ⟨j, hj⟩
          have hv := congrArg Fin.val hj
          simp only [Fin.castLEEmb_apply, Fin.val_castLE, stdInjWord_apply] at hv; omega⟩
       map_one' := Subtype.ext (map_one _)
       map_mul' := fun h₁ h₂ => Subtype.ext (map_mul _ h₁ h₂) } :
      Equiv.Perm (Fin (M - (m + 1))) →*
        MulAction.stabilizer (Equiv.Perm (Fin M)) (stdInjWord M m hm))
    ⟨fun h₁ h₂ heq =>
        Equiv.Perm.viaEmbeddingHom_injective _ (congrArg Subtype.val heq),
     fun ⟨g, hg⟩ => by
      have hg_fix : ∀ x : Fin M, M - (m + 1) ≤ x.val → g x = x := by
        intro x hx
        let i : Fin (m + 1) := ⟨x.val - (M - (m + 1)), by omega⟩
        have hix : stdInjWord M m hm i = x :=
          Fin.ext (by rw [stdInjWord_apply]; dsimp [i]; omega)
        have hact := congrFun (congrArg DFunLike.coe (MulAction.mem_stabilizer_iff.1 hg)) i
        simpa [hix] using hact
      have hg_lt : ∀ x : Fin M, x.val < M - (m + 1) → (g x).val < M - (m + 1) := by
        intro x hx
        by_contra hge
        push Not at hge
        have h1 := hg_fix (g x) hge
        have h2 := g.injective h1
        omega
      have hgi_lt : ∀ x : Fin M, x.val < M - (m + 1) → (g.symm x).val < M - (m + 1) := by
        intro x hx
        by_contra hge
        push Not at hge
        have h1 := hg_fix (g.symm x) hge
        rw [Equiv.apply_symm_apply] at h1
        omega
      let h : Equiv.Perm (Fin (M - (m + 1))) :=
        { toFun := fun i => ⟨(g (Fin.castLE (Nat.sub_le M (m + 1)) i)).val,
            hg_lt _ i.is_lt⟩
          invFun := fun i => ⟨(g.symm (Fin.castLE (Nat.sub_le M (m + 1)) i)).val,
            hgi_lt _ i.is_lt⟩
          left_inv := fun i => Fin.ext (by
            change (g.symm (g (Fin.castLE _ i))).val = i.val
            rw [Equiv.symm_apply_apply]; rfl)
          right_inv := fun i => Fin.ext (by
            change (g (g.symm (Fin.castLE _ i))).val = i.val
            rw [Equiv.apply_symm_apply]; rfl) }
      refine ⟨h, Subtype.ext ?_⟩
      ext x
      by_cases hx : x.val < M - (m + 1)
      · let i : Fin (M - (m + 1)) := ⟨x.val, hx⟩
        have hix : Fin.castLEEmb (Nat.sub_le M (m + 1)) i = x := Fin.ext rfl
        rw [← hix]
        change (Equiv.Perm.viaEmbedding h (Fin.castLEEmb _) (Fin.castLEEmb _ i)).val = _
        rw [Equiv.Perm.viaEmbedding_apply]
        rfl
      · have hnot : x ∉ Set.range (Fin.castLEEmb (Nat.sub_le M (m + 1))) := by
          rintro ⟨j, hj⟩
          have hv := congrArg Fin.val hj; dsimp at hv; omega
        change (Equiv.Perm.viaEmbedding h (Fin.castLEEmb _) x).val = (g x).val
        rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ x hnot, hg_fix x (by omega)]⟩

@[simp] lemma coe_stabilizerStdInjWordIso (M m : ℕ) (hm : m < M)
    (h : Equiv.Perm (Fin (M - (m + 1)))) :
    ((stabilizerStdInjWordIso M m hm h :
        MulAction.stabilizer (Equiv.Perm (Fin M)) (stdInjWord M m hm)) : Equiv.Perm (Fin M)) =
      Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb (Nat.sub_le M (m + 1))) h := by
  rfl

/-- Canonical `Fintype` instance on `Stab_{S_M}(stdInjWord M m)` transported from
`Equiv.Perm (Fin (M - (m + 1)))`. -/
instance instFintypeStabilizerStdInjWord (M m : ℕ) (hm : m < M) :
    Fintype (MulAction.stabilizer (Equiv.Perm (Fin M)) (stdInjWord M m hm)) :=
  Fintype.ofEquiv (Equiv.Perm (Fin (M - (m + 1)))) (stabilizerStdInjWordIso M m hm).toEquiv

/-- Every face `d_i(σ_{m+1})` of the base `(m + 1)`-simplex is carried to `σ_m` by a permutation
`g ∈ S_M` fixing `{0, …, M - (m + 2) - 1}` pointwise, hence commuting with `S_{M - (m + 2)}`. -/
theorem exists_perm_face_stdInjWord_comm (M m : ℕ) (hm : m + 1 < M) (i : Fin (m + 2)) :
    ∃ g : Equiv.Perm (Fin M),
      (stdInjWord M (m + 1) hm).face i = g • stdInjWord M m (by omega) ∧
      ∀ h : Equiv.Perm (Fin (M - (m + 2))),
        g⁻¹ * Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb (Nat.sub_le M (m + 2))) h * g =
          Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb (Nat.sub_le M (m + 2))) h := by
  let tailEmb : Fin (m + 2) ↪ Fin M :=
    ⟨fun j => ⟨M - (m + 2) + j.val, by omega⟩, fun j₁ j₂ h => by
      have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)⟩
  let w₁ : InjectiveWord (Fin (m + 2)) (m + 1) :=
    ⟨⟨fun t => ⟨t.val + 1, by omega⟩, fun t₁ t₂ h => by
      have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)⟩⟩
  let w₂ : InjectiveWord (Fin (m + 2)) (m + 1) := ⟨succAboveEmb i⟩
  obtain ⟨g₀, hg₀⟩ := exists_perm_smul_eq (m + 2) (m + 1) w₁ w₂
  let g : Equiv.Perm (Fin M) := g₀.viaEmbedding tailEmb
  refine ⟨g, InjectiveWord.ext (Function.Embedding.ext fun t => ?_),
    fun h => Equiv.ext fun x => ?_⟩
  · change (stdInjWord M (m + 1) hm) (i.succAbove t) = g (stdInjWord M m (by omega) t)
    have ht1 : stdInjWord M m (by omega) t = tailEmb (w₁ t) := by
      apply Fin.ext
      change M - (m + 1) + t.val = M - (m + 2) + (t.val + 1)
      omega
    have ht2 : stdInjWord M (m + 1) hm (i.succAbove t) = tailEmb (w₂ t) := by
      apply Fin.ext; rfl
    have hg₀t : g₀ (w₁ t) = w₂ t := congrFun (congrArg DFunLike.coe hg₀) t
    rw [ht1, ht2, Equiv.Perm.viaEmbedding_apply, hg₀t]
  · have hg_fix : ∀ y : Fin M, y.val < M - (m + 2) → g y = y := by
      intro y hy
      apply Equiv.Perm.viaEmbedding_apply_of_notMem
      rintro ⟨j, hj⟩
      have hv := congrArg Fin.val hj
      change M - (m + 2) + j.val = y.val at hv
      omega
    have hgi_fix : ∀ y : Fin M, y.val < M - (m + 2) → g⁻¹ y = y := by
      intro y hy
      change g.symm y = y
      exact g.symm_apply_eq.2 (hg_fix y hy).symm
    have hg_ge : ∀ y : Fin M, M - (m + 2) ≤ y.val → M - (m + 2) ≤ (g y).val := by
      intro y hy
      by_contra hlt
      push Not at hlt
      have h1 := hg_fix (g y) hlt
      have h2 := g.injective h1
      omega
    have hh_fix : ∀ y : Fin M, M - (m + 2) ≤ y.val →
        Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb (Nat.sub_le M (m + 2))) h y = y := by
      intro y hy
      apply Equiv.Perm.viaEmbedding_apply_of_notMem
      rintro ⟨j, hj⟩
      have hv := congrArg Fin.val hj; dsimp at hv; omega
    have hh_lt : ∀ y : Fin M, y.val < M - (m + 2) →
        (Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb (Nat.sub_le M (m + 2))) h y).val <
          M - (m + 2) := by
      intro y hy
      let j : Fin (M - (m + 2)) := ⟨y.val, hy⟩
      have hjy : Fin.castLEEmb (Nat.sub_le M (m + 2)) j = y := Fin.ext rfl
      rw [← hjy]
      change (Equiv.Perm.viaEmbedding h (Fin.castLEEmb _) (Fin.castLEEmb _ j)).val < M - (m + 2)
      rw [Equiv.Perm.viaEmbedding_apply]
      exact (h j).is_lt
    change g⁻¹ (Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb (Nat.sub_le M (m + 2))) h (g x)) =
      Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb (Nat.sub_le M (m + 2))) h x
    by_cases hx : x.val < M - (m + 2)
    · rw [hg_fix x hx, hgi_fix _ (hh_lt x hx)]
    · rw [hh_fix (g x) (hg_ge x (by omega)), hh_fix x (by omega)]
      exact Equiv.symm_apply_apply g x

end PaperLib.Algebra.KTheory.HomologyStability.InjectiveWordsComplex
