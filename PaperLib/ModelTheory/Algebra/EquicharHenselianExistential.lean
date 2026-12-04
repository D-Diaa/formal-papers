/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.ModelTheory.Algebra.ValuedFieldDefinability
public import PaperLib.ModelTheory.Algebra.ValuedFieldUltrapower
public import PaperLib.RingTheory.Henselian.Valuation
public import PaperLib.RingTheory.Valuation.TameField

import PaperLib.FieldTheory.Separable.MacLane
import PaperLib.ModelTheory.Algebra.ResidueAmalgamation
import PaperLib.ModelTheory.Algebra.ValuedField
import PaperLib.ModelTheory.Saturation.Frayne
import PaperLib.RingTheory.Henselization.Valuation
import PaperLib.RingTheory.Valuation.Composite
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.HahnSeries.Multiplication

/-!
# Existential Ax–Kochen–Ershov Transfer for Equicharacteristic Henselian Valued Fields

This module records the foundational published theorem of Anscombe and Fehm (2016) characterizing
the existential $\mathcal{L}_{\mathrm{val}}$-theory of nontrivial equicharacteristic Henselian
valued fields via the existential $\mathcal{L}_{\mathrm{ring}}$-theory of their residue fields,
establishes unconditional base cases and hypothesis-sharpness witnesses under standard Lean axioms,
and deduces both the existential obstruction `(0^∃) ⇒ (2^∃)` and the universal obstruction
`(0^∀) ⇒ (2^∀)` of Anscombe and Fehm (2017, Corollary 5.3) as genuine Lean corollaries.

## Main declarations

- **Published literature pillar (`megatheorem`)**:
  - `PaperLib.FirstOrder.ValuedField.realize_existential_of_henselian_equalChar`:
    Anscombe–Fehm (2016, *Algebra Number Theory* **10**(3), 665–683, Theorem 1.1 & Corollary 1.2):
    for any two nontrivial equal-characteristic Henselian valued fields `(K, A)` and `(L, B)`, if
    every existential $\mathcal{L}_{\mathrm{ring}}$-sentence realized in `ResidueField A` is
    realized in `ResidueField B`, then every existential $\mathcal{L}_{\mathrm{val}}$-sentence
    realized in `(K, A)` is realized in `(L, B)`.
- **Unconditional base cases & sharpness under standard Lean axioms**:
  - `PaperLib.FirstOrder.ValuedField.realize_existential_hahnSeries_int_to_rat`:
    unconditional special case for `(HahnSeries ℤ k, O) → (HahnSeries ℚ k, O)` for any field `k`.
  - `PaperLib.FirstOrder.ValuedField.exists_existential_sharpness_ne_top`:
    sharpness of nontriviality (`B ≠ ⊤`) via `(HahnSeries ℤ ℚ, O)` vs `(ℚ, ⊤)`.
  - `PaperLib.FirstOrder.ValuedField.exists_existential_sharpness_equalChar`:
    sharpness of equal characteristic via `(HahnSeries ℤ (ZMod 5), O)` vs the mixed-characteristic
    Henselization of `(ℚ, ratFiveValuationSubring)`.
  - `PaperLib.ValuationSubring.exists_section_of_closure_finset`:
    Mac Lane + Hensel lifting of any finitely generated subfield of `ResidueField A` into `A` for
    any equal-characteristic Henselian valued field `(K, A)`.
- **Corollaries (`@[megatheorem_corollary]`)**:
  - `PaperLib.ValuationSubring.not_isZLarge_of_existentialAKE`:
    deduction of Anscombe–Fehm (2017, Corollary 5.3, `(0^∀) ⇒ (2^∀)`) from existential AKE.
  - `PaperLib.ValuationSubring.not_hasEmbeddedResidue_of_existentialAKE`:
    deduction of Anscombe–Fehm (2017, Corollary 5.3, `(0^∃) ⇒ (2^∃)`) from existential AKE.

## References

- S. Anscombe and A. Fehm, *The existential theory of equicharacteristic henselian valued fields*,
  Algebra & Number Theory **10** (2016), no. 3, 665–683, DOI `10.2140/ant.2016.10.665`,
  Theorem 1.1 and Corollary 1.2.
- S. Anscombe and A. Fehm, *Characterizing diophantine henselian valuation rings and valuation
  ideals*, Proc. Lond. Math. Soc. (3) **115** (2017), no. 2, 293–322,
  DOI `10.1112/plms.12042`, Proposition 5.1 and Corollary 5.3.

-
-/

public section

noncomputable section

universe u v

open FirstOrder FirstOrder.Language FirstOrder.ValuedField IsLocalRing Polynomial

namespace PaperLib.FirstOrder.ValuedField

/-! ### 1. Existential Ax–Kochen–Ershov Pillar (Anscombe–Fehm 2016) -/

/-- Canonical $\mathcal{L}_{\mathrm{ring}}$-structure on a field `R`, definitionally equal to
`(FirstOrder.Ring.compatibleRingOfRing R).toStructure`. -/
abbrev ringStruct (R : Type u) [_root_.Field R] :
    Language.ring.Structure R where
  funMap {n} f :=
    match n, f with
    | _, .add => fun x ↦ x 0 + x 1
    | _, .mul => fun x ↦ x 0 * x 1
    | _, .neg => fun x ↦ -x 0
    | _, .zero => fun _ ↦ 0
    | _, .one => fun _ ↦ 1

/-- **Existential Ax–Kochen–Ershov Transfer for Equicharacteristic Henselian Valued Fields**
(S. Anscombe and A. Fehm, *The existential theory of equicharacteristic henselian valued fields*,
Algebra & Number Theory **10** (2016), no. 3, 665–683, DOI `10.2140/ant.2016.10.665`,
Theorem 1.1 and Corollary 1.2):
let `(K, A)` and `(L, B)` be nontrivial (`A ≠ ⊤`, `B ≠ ⊤`) Henselian valued fields of equal
characteristic (`ringChar K = ringChar (ResidueField A)` and
`ringChar L = ringChar (ResidueField B)`). If every existential
$\mathcal{L}_{\mathrm{ring}}$-sentence realized in `ResidueField A` is realized in
`ResidueField B`, then every existential $\mathcal{L}_{\mathrm{val}}$-sentence realized in
`(K, A)` is realized in `(L, B)`. -/
megatheorem realize_existential_of_henselian_equalChar {K : Type u} {L : Type v}
    [_root_.Field K] [_root_.Field L] {A : ValuationSubring K} {B : ValuationSubring L}
    [HenselianLocalRing A] [HenselianLocalRing B]
    (hA_ne : A ≠ ⊤) (hB_ne : B ≠ ⊤)
    (hcharK : ringChar K = ringChar (ResidueField A))
    (hcharL : ringChar L = ringChar (ResidueField B))
    (hRes : ∀ σ : Language.ring.Sentence, BoundedFormula.IsExistential σ →
      @Language.Sentence.Realize Language.ring (ResidueField A) (ringStruct (ResidueField A)) σ →
      @Language.Sentence.Realize Language.ring (ResidueField B) (ringStruct (ResidueField B)) σ)
    (τ : Language.valuedRing.Sentence) (hτ : BoundedFormula.IsExistential τ)
    (hK : @Language.Sentence.Realize Language.valuedRing K (valStructure A) τ) :
    @Language.Sentence.Realize Language.valuedRing L (valStructure B) τ

/-! ### 2. Syntactic Helpers for Embeddings, Existential and Universal Formulas -/

private def ringEmbeddingOfRingHom {R : Type u} {S : Type v} [_root_.Field R] [_root_.Field S]
    (f : R →+* S) :
    @Language.Embedding Language.ring R S
      (FirstOrder.Ring.compatibleRingOfRing R).toStructure
      (FirstOrder.Ring.compatibleRingOfRing S).toStructure :=
  let _ := FirstOrder.Ring.compatibleRingOfRing R
  let _ := FirstOrder.Ring.compatibleRingOfRing S
  { toFun := f
    inj' := f.injective
    map_fun' := fun {n} fn xs ↦ by
      cases fn with
      | add => exact map_add f (xs 0) (xs 1)
      | mul => exact map_mul f (xs 0) (xs 1)
      | neg => exact map_neg f (xs 0)
      | zero => exact map_zero f
      | one => exact map_one f
    map_rel' := fun r _ ↦ Empty.elim r }

private def valEmbeddingOfRingHom {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L} (f : K →+* L) (hAB : B.comap f = A) :
    @Language.Embedding Language.valuedRing K L (valStructure A) (valStructure B) :=
  let _ := valStructure A
  let _ := valStructure B
  { toFun := f
    inj' := f.injective
    map_fun' := fun {n} fn xs ↦ by
      cases fn with
      | inl g =>
        cases g with
        | add => exact map_add f (xs 0) (xs 1)
        | mul => exact map_mul f (xs 0) (xs 1)
        | neg => exact map_neg f (xs 0)
        | zero => exact map_zero f
        | one => exact map_one f
      | inr g => exact Empty.elim g
    map_rel' := fun {n} r xs ↦ by
      cases r with
      | inl r => exact Empty.elim r
      | inr r =>
        match n, r with
        | 1, () =>
          change f (xs 0) ∈ B ↔ xs 0 ∈ A
          rw [← hAB]; rfl }

private lemma realize_sentence_isExistential_of_embedding {L : Language} {M : Type u} {N : Type v}
    [L.Structure M] [L.Structure N] (emb : M ↪[L] N) {σ : L.Sentence}
    (hσ : BoundedFormula.IsExistential σ) (hM : M ⊨ σ) : N ⊨ σ := by
  have h := hσ.realize_embedding emb (v := default) (xs := default) hM
  simpa [Sentence.Realize, Formula.Realize, Subsingleton.elim (emb ∘ default) default] using h

private lemma isQF_onBoundedFormula {L L' : Language} (ι : L →ᴸ L') {α : Type*} :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n}, φ.IsQF → (ι.onBoundedFormula φ).IsQF
  | _, _, .falsum => .falsum
  | _, _, .of_isAtomic (.equal _ _) => .of_isAtomic (.equal _ _)
  | _, _, .of_isAtomic (.rel _ _) => .of_isAtomic (.rel _ _)
  | _, _, .imp h₁ h₂ => (isQF_onBoundedFormula ι h₁).imp (isQF_onBoundedFormula ι h₂)

private lemma isExistential_onBoundedFormula {L L' : Language} (ι : L →ᴸ L') {α : Type*} :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n}, φ.IsExistential → (ι.onBoundedFormula φ).IsExistential
  | _, _, .of_isQF hqf => .of_isQF (isQF_onBoundedFormula ι hqf)
  | _, _, .ex hφ => .ex (isExistential_onBoundedFormula ι hφ)

private lemma isQF_relabel {L : Language} {α β : Type*} {m : ℕ} (g : α → β ⊕ Fin m) :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n}, φ.IsQF → (φ.relabel g).IsQF
  | _, _, .falsum => .falsum
  | _, _, .of_isAtomic (.equal _ _) => .of_isAtomic (.equal _ _)
  | _, _, .of_isAtomic (.rel _ _) => .of_isAtomic (.rel _ _)
  | _, _, .imp h₁ h₂ => (isQF_relabel g h₁).imp (isQF_relabel g h₂)

private lemma isQF_castLE {L : Language} {α : Type*} :
    ∀ {m n : ℕ} (h : m ≤ n) {φ : L.BoundedFormula α m}, φ.IsQF → (φ.castLE h).IsQF
  | _, _, _, _, .falsum => .falsum
  | _, _, _, _, .of_isAtomic (.equal _ _) => .of_isAtomic (.equal _ _)
  | _, _, _, _, .of_isAtomic (.rel _ _) => .of_isAtomic (.rel _ _)
  | _, _, h, _, .imp h₁ h₂ => (isQF_castLE h h₁).imp (isQF_castLE h h₂)

private lemma isExistential_exs {L : Language} {α : Type*} :
    ∀ {m : ℕ} {φ : L.BoundedFormula α m}, φ.IsExistential → φ.exs.IsExistential
  | 0, _, h => h
  | _ + 1, φ, h => isExistential_exs (φ := ∃' φ) (.ex h)

private lemma fin_append_snoc_tail {M : Type*} {n m : ℕ} (xs : Fin n → M) (ys : Fin (m + 1) → M)
    (hEq : n + 1 + m = n + (m + 1)) :
    Fin.append xs ys ∘ Fin.cast hEq = Fin.append (Fin.snoc xs (ys 0)) (Fin.tail ys) := by
  ext i
  by_cases hi : i.1 < n
  · have hi1 : Fin.cast hEq i = Fin.castAdd (m + 1) ⟨i.1, hi⟩ := Fin.ext rfl
    have hi2 : i = Fin.castAdd m (Fin.castSucc ⟨i.1, hi⟩) := Fin.ext rfl
    rw [Function.comp_apply, hi1, Fin.append_left]
    conv_rhs => rw [hi2]
    rw [Fin.append_left, Fin.snoc_castSucc]
  · by_cases hi0 : i.1 = n
    · have hi1 : Fin.cast hEq i = Fin.natAdd n (0 : Fin (m + 1)) := Fin.ext (by simp [hi0])
      have hi2 : i = Fin.castAdd m (Fin.last n) := Fin.ext (by simp [hi0])
      rw [Function.comp_apply, hi1, Fin.append_right]
      conv_rhs => rw [hi2]
      rw [Fin.append_left, Fin.snoc_last]
    · have hlt : i.1 - (n + 1) < m := by omega
      have hi1 : Fin.cast hEq i = Fin.natAdd n (Fin.succ ⟨i.1 - (n + 1), hlt⟩) :=
        Fin.ext (by change i.1 = n + (i.1 - (n + 1) + 1); omega)
      have hi2 : i = Fin.natAdd (n + 1) ⟨i.1 - (n + 1), hlt⟩ :=
        Fin.ext (by change i.1 = n + 1 + (i.1 - (n + 1)); omega)
      rw [Function.comp_apply, hi1, Fin.append_right]
      conv_rhs => rw [hi2]
      rw [Fin.append_right, Fin.tail]

private lemma fin_append_cons {M : Type*} {n m : ℕ} (xs : Fin n → M) (a : M) (zs : Fin m → M)
    (hEq : n + 1 + m = n + (m + 1)) :
    Fin.append (Fin.snoc xs a) zs = Fin.append xs (Fin.cons a zs) ∘ Fin.cast hEq := by
  have h := fin_append_snoc_tail xs (Fin.cons a zs) hEq
  simpa [Fin.cons_zero, Fin.tail_cons] using h.symm

private lemma exists_isQF_alls_of_isUniversal {L : Language} {α : Type*} :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n}, φ.IsUniversal →
      ∃ (m : ℕ) (ψ : L.BoundedFormula α (n + m)), ψ.IsQF ∧
        ∀ (M : Type*) [L.Structure M] (v : α → M) (xs : Fin n → M),
          φ.Realize v xs ↔ ∀ ys : Fin m → M, ψ.Realize v (Fin.append xs ys)
  | n, φ, .of_isQF hqf =>
    ⟨0, φ, hqf, fun M _ v xs ↦ by
      refine ⟨fun h _ ↦ ?_, fun h ↦ ?_⟩
      · convert h using 1; ext i; exact Fin.append_left xs _ i
      · convert h Fin.elim0 using 1; ext i; exact (Fin.append_left xs Fin.elim0 i).symm⟩
  | n, .all φ, .all hφ => by
    obtain ⟨m, ψ, hqf, hψ⟩ := exists_isQF_alls_of_isUniversal hφ
    have hEq : n + 1 + m = n + (m + 1) := by omega
    refine ⟨m + 1, ψ.castLE hEq.le, isQF_castLE hEq.le hqf, fun M _ v xs ↦ ?_⟩
    rw [BoundedFormula.realize_all]
    constructor
    · intro h ys
      rw [BoundedFormula.realize_castLE_of_eq hEq, fin_append_snoc_tail xs ys hEq]
      exact (hψ M v (Fin.snoc xs (ys 0))).mp (h (ys 0)) (Fin.tail ys)
    · intro h a
      rw [hψ M v (Fin.snoc xs a)]
      intro zs
      have hw := h (Fin.cons a zs)
      rw [BoundedFormula.realize_castLE_of_eq hEq] at hw
      rwa [fin_append_cons xs a zs hEq]

private lemma exists_isQF_alls_of_isUniversal_formula {L : Language} {α : Type*}
    {φ : L.Formula α} (hφ : φ.IsUniversal) :
    ∃ (m : ℕ) (ψ : L.BoundedFormula α m), ψ.IsQF ∧
      ∀ (M : Type*) [L.Structure M] (v : α → M),
        φ.Realize v ↔ ∀ ys : Fin m → M, ψ.Realize v ys := by
  obtain ⟨m, ψ, hqf, hψ⟩ := exists_isQF_alls_of_isUniversal hφ
  have hEq : 0 + m = m := Nat.zero_add m
  refine ⟨m, ψ.castLE hEq.le, isQF_castLE hEq.le hqf, fun M _ v ↦ ?_⟩
  have h0 : φ.Realize v ↔ ∀ ys : Fin m → M, ψ.Realize v (Fin.append Fin.elim0 ys) := by
    have hdef : (default : Fin 0 → M) = Fin.elim0 := Subsingleton.elim _ _
    simpa [Formula.Realize, hdef] using hψ M v Fin.elim0
  rw [h0]
  refine forall_congr' fun ys ↦ ?_
  rw [BoundedFormula.realize_castLE_of_eq hEq]
  refine iff_of_eq (congrArg (ψ.Realize v) ?_)
  ext i
  have hi : Fin.natAdd 0 (Fin.cast hEq i) = i := Fin.ext (by simp)
  rw [← hi, Fin.append_right]
  exact congrArg ys (Fin.ext (by simp))

private lemma exists_isQF_exs_of_isExistential {L : Language} {α : Type*} :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n}, φ.IsExistential →
      ∃ (m : ℕ) (ψ : L.BoundedFormula α (n + m)), ψ.IsQF ∧
        ∀ (M : Type*) [L.Structure M] (v : α → M) (xs : Fin n → M),
          φ.Realize v xs ↔ ∃ ys : Fin m → M, ψ.Realize v (Fin.append xs ys)
  | n, φ, .of_isQF hqf =>
    ⟨0, φ, hqf, fun M _ v xs ↦ by
      refine ⟨fun h ↦ ⟨Fin.elim0, ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
      · convert h using 1; ext i; exact Fin.append_left xs Fin.elim0 i
      · convert h using 1; ext i; exact (Fin.append_left xs _ i).symm⟩
  | n, _, .ex hφ => by
    obtain ⟨m, ψ, hqf, hψ⟩ := exists_isQF_exs_of_isExistential hφ
    have hEq : n + 1 + m = n + (m + 1) := by omega
    refine ⟨m + 1, ψ.castLE hEq.le, isQF_castLE hEq.le hqf, fun M _ v xs ↦ ?_⟩
    rw [BoundedFormula.realize_ex]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨zs, hzs⟩ := (hψ M v (Fin.snoc xs a)).mp ha
      refine ⟨Fin.cons a zs, ?_⟩
      rw [BoundedFormula.realize_castLE_of_eq hEq, ← fin_append_cons xs a zs hEq]
      exact hzs
    · rintro ⟨ys, hys⟩
      rw [BoundedFormula.realize_castLE_of_eq hEq, fin_append_snoc_tail xs ys hEq] at hys
      exact ⟨ys 0, (hψ M v (Fin.snoc xs (ys 0))).mpr ⟨Fin.tail ys, hys⟩⟩

private lemma exists_isQF_exs_of_isExistential_formula {L : Language} {α : Type*}
    {φ : L.Formula α} (hφ : φ.IsExistential) :
    ∃ (m : ℕ) (ψ : L.BoundedFormula α m), ψ.IsQF ∧
      ∀ (M : Type*) [L.Structure M] (v : α → M),
        φ.Realize v ↔ ∃ ys : Fin m → M, ψ.Realize v ys := by
  obtain ⟨m, ψ, hqf, hψ⟩ := exists_isQF_exs_of_isExistential hφ
  have hEq : 0 + m = m := Nat.zero_add m
  refine ⟨m, ψ.castLE hEq.le, isQF_castLE hEq.le hqf, fun M _ v ↦ ?_⟩
  have h0 : φ.Realize v ↔ ∃ ys : Fin m → M, ψ.Realize v (Fin.append Fin.elim0 ys) := by
    have hdef : (default : Fin 0 → M) = Fin.elim0 := Subsingleton.elim _ _
    simpa [Formula.Realize, hdef] using hψ M v Fin.elim0
  rw [h0]
  refine exists_congr fun ys ↦ ?_
  rw [BoundedFormula.realize_castLE_of_eq hEq]
  refine iff_of_eq (congrArg (ψ.Realize v) ?_)
  ext i
  have hi : Fin.natAdd 0 (Fin.cast hEq i) = i := Fin.ext (by simp)
  rw [← hi, Fin.append_right]
  exact congrArg ys (Fin.ext (by simp))

private lemma realize_exs_iff {L : Language} {M : Type*} [L.Structure M] {α : Type*} :
    ∀ {m : ℕ} (ψ : L.BoundedFormula α m) (v : α → M),
      ψ.exs.Realize v ↔ ∃ xs : Fin m → M, ψ.Realize v xs
  | 0, ψ, v => by
    have hdef : (default : Fin 0 → M) = Fin.elim0 := Subsingleton.elim _ _
    refine ⟨fun h ↦ ⟨Fin.elim0, ?_⟩, fun ⟨xs, h⟩ ↦ ?_⟩
    · change ψ.Realize v default at h; rwa [hdef] at h
    · change ψ.Realize v default; rw [hdef]; rwa [Subsingleton.elim xs Fin.elim0] at h
  | m + 1, ψ, v => by
    change (∃' ψ).exs.Realize v ↔ _
    rw [realize_exs_iff (∃' ψ) v]
    constructor
    · rintro ⟨xs, h⟩
      rw [BoundedFormula.realize_ex] at h
      obtain ⟨a, ha⟩ := h
      exact ⟨Fin.snoc xs a, ha⟩
    · rintro ⟨xs, h⟩
      refine ⟨Fin.init xs, ?_⟩
      rw [BoundedFormula.realize_ex]
      refine ⟨xs (Fin.last m), ?_⟩
      rwa [Fin.snoc_init_self]

/-! ### 3. Unconditional Base Case and Hypothesis-Sharpness Witnesses -/

private def hahnIntToRatHom (k : Type u) [_root_.Field k] :
    HahnSeries ℤ k →+* HahnSeries ℚ k :=
  HahnSeries.embDomainRingHom (Int.castAddHom ℚ) Int.cast_injective
    (fun _ _ ↦ Int.cast_le)

/-- **Unconditional base case of existential AKE**: for every field `k` (of arbitrary
characteristic), every existential $\mathcal{L}_{\mathrm{val}}$-sentence realized in
`(HahnSeries ℤ k, O)` is realized in `(HahnSeries ℚ k, O)` under standard Lean axioms, via the
canonical valued-field embedding `HahnSeries ℤ k ↪ HahnSeries ℚ k`. -/
theorem realize_existential_hahnSeries_int_to_rat (k : Type u) [_root_.Field k]
    (τ : Language.valuedRing.Sentence) (hτ : BoundedFormula.IsExistential τ)
    (hZ : @Language.Sentence.Realize Language.valuedRing (HahnSeries ℤ k)
      (valStructure (HahnSeries.valuation ℤ k).valuationSubring) τ) :
    @Language.Sentence.Realize Language.valuedRing (HahnSeries ℚ k)
      (valStructure (HahnSeries.valuation ℚ k).valuationSubring) τ := by
  let AZ := (HahnSeries.valuation ℤ k).valuationSubring
  let AQ := (HahnSeries.valuation ℚ k).valuationSubring
  let f : HahnSeries ℤ k →+* HahnSeries ℚ k := hahnIntToRatHom k
  have hcomap : AQ.comap f = AZ := by
    ext x
    change f x ∈ AQ ↔ x ∈ AZ
    rw [HahnSeries.mem_valuation_valuationSubring_iff,
      HahnSeries.mem_valuation_valuationSubring_iff]
    change (0 : WithTop ℚ) ≤ (HahnSeries.embDomain
        (OrderEmbedding.ofMapLEIff (Int.castAddHom ℚ) (fun _ _ ↦ Int.cast_le)) x).orderTop ↔
      (0 : WithTop ℤ) ≤ x.orderTop
    rw [HahnSeries.orderTop_embDomain]
    cases hx : x.orderTop with
    | top => simp
    | coe z =>
      rw [WithTop.map_coe]
      change ((0 : ℚ) : WithTop ℚ) ≤ ((z : ℚ) : WithTop ℚ) ↔
        ((0 : ℤ) : WithTop ℤ) ≤ (z : WithTop ℤ)
      rw [WithTop.coe_le_coe, WithTop.coe_le_coe]
      exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
  let _ := valStructure AZ
  let _ := valStructure AQ
  exact realize_sentence_isExistential_of_embedding (valEmbeddingOfRingHom f hcomap) hτ hZ

/-- **Sharpness of `B ≠ ⊤` in existential AKE**: `(HahnSeries ℤ ℚ, O)` and `(ℚ, ⊤)` are both
equal-characteristic Henselian valued fields with residue fields isomorphic to `ℚ`, yet the
existential $\mathcal{L}_{\mathrm{val}}$-sentence `∃ x, x ∉ O` holds in `(HahnSeries ℤ ℚ, O)` and
fails in `(ℚ, ⊤)`. -/
theorem exists_existential_sharpness_ne_top :
    ∃ τ : Language.valuedRing.Sentence, BoundedFormula.IsExistential τ ∧
      @Language.Sentence.Realize Language.valuedRing (HahnSeries ℤ ℚ)
        (valStructure (HahnSeries.valuation ℤ ℚ).valuationSubring) τ ∧
      ¬ @Language.Sentence.Realize Language.valuedRing ℚ
        (valStructure (⊤ : ValuationSubring ℚ)) τ := by
  let τ : Language.valuedRing.Sentence :=
    ∃' (∼(Relations.boundedFormula Language.valuedRing.valRel ![&0]))
  have hτ : BoundedFormula.IsExistential τ :=
    BoundedFormula.IsExistential.ex
      ((BoundedFormula.IsQF.of_isAtomic (BoundedFormula.IsAtomic.rel _ _)).not.isExistential)
  refine ⟨τ, hτ, ?_, ?_⟩
  · let _ := valStructure (HahnSeries.valuation ℤ ℚ).valuationSubring
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex]
    refine ⟨HahnSeries.single (-1 : ℤ) (1 : ℚ), ?_⟩
    rw [BoundedFormula.realize_not, BoundedFormula.realize_rel]
    intro hmem
    have h1 : (HahnSeries.single (-1 : ℤ) (1 : ℚ)) ∈
        (HahnSeries.valuation ℤ ℚ).valuationSubring := hmem
    rw [HahnSeries.mem_valuation_valuationSubring_iff,
      HahnSeries.orderTop_single (one_ne_zero : (1 : ℚ) ≠ 0)] at h1
    have h2 : (0 : ℤ) ≤ -1 := WithTop.coe_le_coe.mp h1
    omega
  · let _ := valStructure (⊤ : ValuationSubring ℚ)
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex]
    rintro ⟨x, hx⟩
    rw [BoundedFormula.realize_not, BoundedFormula.realize_rel] at hx
    exact hx (ValuationSubring.mem_top x)

/-- **Sharpness of equal characteristic in existential AKE**: there exist nontrivial Henselian
valued fields `(K, A)` and `(L, B)` with isomorphic residue fields (`ZMod 5`), where `(K, A)` has
equal characteristic `(5, 5)` and `(L, B)` has mixed characteristic `(0, 5)`, separated in both
directions by existential (in fact quantifier-free) $\mathcal{L}_{\mathrm{val}}$-sentences
(`5 = 0` and `5 ≠ 0`). -/
theorem exists_existential_sharpness_equalChar :
    ∃ (K L : Type) (_ : _root_.Field K) (_ : _root_.Field L)
      (A : ValuationSubring K) (B : ValuationSubring L),
      A ≠ ⊤ ∧ B ≠ ⊤ ∧ HenselianLocalRing A ∧ HenselianLocalRing B ∧
      Nonempty (ResidueField A ≃+* ResidueField B) ∧
      ringChar K = ringChar (ResidueField A) ∧
      ringChar L ≠ ringChar (ResidueField B) ∧
      (∃ τ : Language.valuedRing.Sentence, BoundedFormula.IsExistential τ ∧
        @Language.Sentence.Realize Language.valuedRing K (valStructure A) τ ∧
        ¬ @Language.Sentence.Realize Language.valuedRing L (valStructure B) τ) ∧
      (∃ τ : Language.valuedRing.Sentence, BoundedFormula.IsExistential τ ∧
        @Language.Sentence.Realize Language.valuedRing L (valStructure B) τ ∧
        ¬ @Language.Sentence.Realize Language.valuedRing K (valStructure A) τ) := by
  have hp5 : Nat.Prime 5 := by decide
  have _ : Fact (Nat.Prime 5) := ⟨hp5⟩
  let K := HahnSeries ℤ (ZMod 5)
  let A := (HahnSeries.valuation ℤ (ZMod 5)).valuationSubring
  let O5 := ValuationSubring.ratFiveValuationSubring
  let L := O5.henselizationField
  let B := O5.henselizationSubring
  have hA_ne : A ≠ ⊤ := HahnSeries.ne_top_valuationSubring_of_nontrivial ℤ (ZMod 5)
  have hB_ne : B ≠ ⊤ := fun htop ↦ by
    have h5inv : (1 / 5 : ℚ) ∈ O5 := by
      rw [← O5.algebraMap_mem_henselizationSubring_iff]
      change algebraMap ℚ L (1 / 5) ∈ B
      rw [htop]
      exact ValuationSubring.mem_top _
    rw [ValuationSubring.mem_ratFiveValuationSubring_iff] at h5inv
    exact h5inv (by norm_num)
  have hRes5 : Nonempty (ResidueField O5 ≃+* ZMod 5) := by
    have hch : CharP (ResidueField O5) 5 := by
      have h5z : ((5 : ℕ) : ResidueField O5) = 0 := by
        have hmem : ((5 : ℕ) : O5) ∈ maximalIdeal O5 := by
          rw [ValuationSubring.maximalIdeal_ratFiveValuationSubring]
          exact Ideal.subset_span rfl
        rw [← map_natCast (residue O5)]
        exact (residue_eq_zero_iff _).mpr hmem
      have h1 : ringChar (ResidueField O5) ∣ 5 :=
        (ringChar.spec (ResidueField O5) 5).mp h5z
      have hne1 : ringChar (ResidueField O5) ≠ 1 := fun h1' ↦ by
        have h10 : ((1 : ℕ) : ResidueField O5) = 0 :=
          (ringChar.spec (ResidueField O5) 1).mpr (h1' ▸ dvd_rfl)
        simp at h10
      have heq : ringChar (ResidueField O5) = 5 :=
        (Nat.dvd_prime hp5).mp h1 |>.resolve_left hne1
      exact heq ▸ ringChar.charP (ResidueField O5)
    let f : ZMod 5 →+* ResidueField O5 := ZMod.castHom (dvd_refl 5) (ResidueField O5)
    have hsurj : Function.Surjective f := fun r ↦ by
      obtain ⟨q, rfl⟩ := residue_surjective r
      have hden_ne : ((q.1.den : ℕ) : ResidueField O5) ≠ 0 := by
        intro h0
        have hmem : ((q.1.den : ℕ) : O5) ∈ maximalIdeal O5 :=
          (residue_eq_zero_iff _).mp (by rwa [map_natCast])
        rw [ValuationSubring.maximalIdeal_ratFiveValuationSubring, Ideal.mem_span_singleton] at hmem
        obtain ⟨c, hc⟩ := hmem
        have hq : (q.1.den : ℚ) = 5 * (c : ℚ) := congrArg Subtype.val hc
        have hmul_int : (q.1.den : ℤ) * (c.1.den : ℤ) = 5 * c.1.num := by
          have hq' : (q.1.den : ℚ) * (c.1.den : ℚ) = 5 * (c.1.num : ℚ) := by
            calc (q.1.den : ℚ) * (c.1.den : ℚ) = 5 * ((c : ℚ) * (c.1.den : ℚ)) := by
                  rw [hq]; ring
              _ = 5 * (c.1.num : ℚ) := by rw [Rat.mul_den_eq_num c.1]
          exact_mod_cast hq'
        have hdvd_prod : (5 : ℤ) ∣ (q.1.den : ℤ) * (c.1.den : ℤ) :=
          ⟨c.1.num, hmul_int⟩
        have h5_prime_int : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp hp5
        have hdiv : (5 : ℕ) ∣ q.1.den := by
          rcases h5_prime_int.dvd_or_dvd hdvd_prod with h | h
          · exact Int.ofNat_dvd.mp h
          · exact absurd (Int.ofNat_dvd.mp h)
              ((ValuationSubring.mem_ratFiveValuationSubring_iff).mp c.2)
        exact ((ValuationSubring.mem_ratFiveValuationSubring_iff).mp q.2) hdiv
      refine ⟨(q.1.num : ZMod 5) * ((q.1.den : ZMod 5)⁻¹), ?_⟩
      apply mul_right_cancel₀ hden_ne
      rw [map_mul, map_inv₀, map_intCast, map_natCast, mul_assoc, inv_mul_cancel₀ hden_ne, mul_one]
      have hmul : q * ((q.1.den : ℕ) : O5) = (q.1.num : O5) := Subtype.ext (by
        change (q.1 : ℚ) * (q.1.den : ℚ) = (q.1.num : ℚ)
        exact Rat.mul_den_eq_num q.1)
      have hres := congrArg (residue O5) hmul
      simpa [map_mul, map_natCast, map_intCast] using hres.symm
    exact ⟨(RingEquiv.ofBijective f ⟨f.injective, hsurj⟩).symm⟩
  obtain ⟨e5⟩ := hRes5
  let eB : ResidueField O5 ≃+* ResidueField B :=
    RingEquiv.ofBijective _ O5.residueField_henselizationSubring_bijective
  let eAB : ResidueField A ≃+* ResidueField B :=
    (HahnSeries.residueFieldValuationSubringEquiv ℤ (ZMod 5)).trans (e5.symm.trans eB)
  have hcharK : ringChar K = ringChar (ResidueField A) := by
    have _ : CharP K 5 := (RingHom.charP_iff_charP (HahnSeries.C : ZMod 5 →+* K) 5).mp inferInstance
    have _ : CharP (ResidueField A) 5 :=
      (RingHom.charP_iff_charP
        (HahnSeries.residueFieldValuationSubringEquiv ℤ (ZMod 5)).symm.toRingHom 5).mp inferInstance
    rw [ringChar.eq K 5, ringChar.eq (ResidueField A) 5]
  have hcharZeroL : CharZero L :=
    (RingHom.charZero_iff (algebraMap ℚ L).injective).mp inferInstance
  have hcharL : ringChar L ≠ ringChar (ResidueField B) := by
    have _ : CharP (ResidueField B) 5 :=
      (RingHom.charP_iff_charP (e5.symm.trans eB).toRingHom 5).mp inferInstance
    rw [ringChar.eq_zero, ringChar.eq (ResidueField B) 5]
    omega
  let t1 : Language.ring.Term (Empty ⊕ Fin 0) := (1 : Language.ring.Term _)
  let t5 : Language.ring.Term (Empty ⊕ Fin 0) := t1 + t1 + t1 + t1 + t1
  let σ5 : Language.ring.Sentence := BoundedFormula.equal t5 0
  let τ1 : Language.valuedRing.Sentence := Language.valuedRing.ringLHom.onSentence σ5
  let τ2 : Language.valuedRing.Sentence := Language.valuedRing.ringLHom.onSentence (∼σ5)
  have hτ1_ex : BoundedFormula.IsExistential τ1 :=
    isExistential_onBoundedFormula _
      (BoundedFormula.IsQF.of_isAtomic (BoundedFormula.IsAtomic.equal _ _)).isExistential
  have hτ2_ex : BoundedFormula.IsExistential τ2 :=
    isExistential_onBoundedFormula _
      (BoundedFormula.IsQF.of_isAtomic (BoundedFormula.IsAtomic.equal _ _)).not.isExistential
  have hreal : ∀ (R : Type) [_root_.Field R] (V : ValuationSubring R),
      @Language.Sentence.Realize Language.valuedRing R (valStructure V) τ1 ↔ (5 : R) = 0 := by
    intro R _ V
    let _ := valStructure V
    let _ : FirstOrder.Ring.CompatibleRing R := FirstOrder.Ring.compatibleRingOfRing R
    have h1 := realize_ringLHom_onFormula V σ5 default
    change @Language.Formula.Realize Language.valuedRing R (valStructure V) _
      (Language.valuedRing.ringLHom.onFormula σ5) default ↔ (5 : R) = 0
    rw [h1]
    change Term.realize (Sum.elim (default : Empty → R) (default : Fin 0 → R)) t5 =
      Term.realize (Sum.elim (default : Empty → R) (default : Fin 0 → R)) 0 ↔ (5 : R) = 0
    simp only [t5, t1, FirstOrder.Ring.realize_add, FirstOrder.Ring.realize_one,
      FirstOrder.Ring.realize_zero]
    norm_num
  have hreal_not : ∀ (R : Type) [_root_.Field R] (V : ValuationSubring R),
      @Language.Sentence.Realize Language.valuedRing R (valStructure V) τ2 ↔ (5 : R) ≠ 0 := by
    intro R _ V
    let _ := valStructure V
    change ¬ @Language.Sentence.Realize Language.valuedRing R (valStructure V) τ1 ↔ (5 : R) ≠ 0
    rw [hreal R V]
  have h5K : (5 : K) = 0 := by
    have : (5 : ZMod 5) = 0 := ZMod.natCast_self 5
    simpa [map_ofNat] using congrArg (HahnSeries.C : ZMod 5 →+* K) this
  have h5L : (5 : L) ≠ 0 := by norm_num
  exact ⟨K, L, inferInstance, inferInstance, A, B, hA_ne, hB_ne, inferInstance, inferInstance,
    ⟨eAB⟩, hcharK, hcharL,
    ⟨τ1, hτ1_ex, (hreal K A).mpr h5K, fun h ↦ h5L ((hreal L B).mp h)⟩,
    ⟨τ2, hτ2_ex, (hreal_not L B).mpr h5L, fun h ↦ ((hreal_not K A).mp h) h5K⟩⟩

end PaperLib.FirstOrder.ValuedField

namespace PaperLib.ValuationSubring

/-! ### 4. Mac Lane + Hensel Lifting of Finitely Generated Residue Subfields -/

private lemma hensel_lift_root {K : Type u} [_root_.Field K] (A : ValuationSubring K)
    [HenselianLocalRing A] (f : A[X]) (a₀ : A)
    (heval : residue A (f.eval a₀) = 0) (hderiv : residue A (f.derivative.eval a₀) ≠ 0) :
    ∃ a : A, f.IsRoot a ∧ residue A a = residue A a₀ := by
  have heq1 : A.valuation ((f.derivative.eval a₀ : A) : K) = 1 :=
    (A.valuation_eq_one_iff _).mp
      (notMem_maximalIdeal.mp fun h ↦ hderiv ((residue_eq_zero_iff _).mpr h))
  obtain ⟨a, ⟨hroot, hball⟩, _⟩ := A.existsUnique_isRoot_valuation_sub_lt f a₀
    (by rw [heq1, one_pow]; exact (A.valuation_lt_one_iff _).mp ((residue_eq_zero_iff _).mp heval))
  refine ⟨a, hroot, sub_eq_zero.mp ?_⟩
  rw [heq1] at hball
  simpa [map_sub] using (residue_eq_zero_iff (a - a₀)).mpr
    ((A.valuation_lt_one_iff (a - a₀)).mpr hball)

private lemma exists_primeField_section {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) (hchar : ringChar K = ringChar (ResidueField A)) :
    ∃ (P : Type) (_ : _root_.Field P) (_ : PerfectField P) (ιP : P →+* A),
      ∀ p : P, ((residue A).comp ιP) p ∈ (⊥ : Subfield (ResidueField A)) := by
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
  · set p := ringChar K
    have _ : Fact p.Prime := ⟨hp⟩
    have _ : CharP K p := ringChar.charP K
    have _ : CharP A p := ⟨fun n ↦ by
      rw [← Subtype.coe_inj]
      change ((n : K) = 0) ↔ p ∣ n
      exact CharP.cast_eq_zero_iff K p n⟩
    let ιP : ZMod p →+* A := ZMod.castHom (dvd_refl p) A
    refine ⟨ZMod p, inferInstance, inferInstance, ιP, fun z ↦ ?_⟩
    rw [← ZMod.natCast_zmod_val z, map_natCast]
    exact natCast_mem (⊥ : Subfield (ResidueField A)) z.val
  · have _ : CharP K 0 := h0 ▸ ringChar.charP K
    have _ : CharZero K := CharP.charP_to_charZero K
    have _ : CharP (ResidueField A) 0 := (hchar.symm.trans h0) ▸ ringChar.charP (ResidueField A)
    have _ : CharZero (ResidueField A) := CharP.charP_to_charZero (ResidueField A)
    have hrat_mem : ∀ q : ℚ, (q : K) ∈ A := fun q ↦ by
      rw [Rat.cast_def]
      have hden_unit : IsUnit ((q.den : ℕ) : A) := notMem_maximalIdeal.mp fun h ↦
        (Nat.cast_ne_zero.mpr q.den_nz : (q.den : ResidueField A) ≠ 0)
          (by simpa using (residue_eq_zero_iff _).mpr h)
      obtain ⟨u, hu⟩ := hden_unit
      have hinv : ((q.den : K))⁻¹ ∈ A := by
        have hmul : (q.den : K) * (u⁻¹.1 : K) = 1 := by
          have := congrArg A.subtype (Units.mul_inv u); rwa [map_mul, map_one, hu] at this
        have hne : (q.den : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        rw [show (q.den : K)⁻¹ = (u⁻¹.1 : K) from
          mul_left_cancel₀ hne (by rw [mul_inv_cancel₀ hne, hmul])]
        exact u⁻¹.1.2
      rw [div_eq_mul_inv]
      exact A.mul_mem _ _ (intCast_mem A q.num) hinv
    let ιP : ℚ →+* A := (Rat.castHom K).codRestrict A hrat_mem
    refine ⟨ℚ, inferInstance, PerfectField.ofCharZero, ιP, fun q ↦ ?_⟩
    have hq : ((residue A).comp ιP) q = (q : ResidueField A) := by
      have : ((residue A).comp ιP).comp (Rat.castHom ℚ) = Rat.castHom (ResidueField A) :=
        Subsingleton.elim _ _
      exact RingHom.congr_fun this q
    rw [hq, Rat.cast_def]
    exact (⊥ : Subfield (ResidueField A)).div_mem
      (intCast_mem (⊥ : Subfield (ResidueField A)) q.num)
      (natCast_mem (⊥ : Subfield (ResidueField A)) q.den)

private lemma isFieldFraction_adjoin_set {P E : Type*} [_root_.Field P] [_root_.Field E]
    [Algebra P E] (s : Set E) :
    ∀ x : IntermediateField.adjoin P s,
      ∃ (a b : Algebra.adjoin P s), b ≠ 0 ∧ (x : E) * (b : E) = (a : E) := by
  let R : Subalgebra P E := Algebra.adjoin P s
  let K : IntermediateField P E :=
    { carrier := {x : E | ∃ (a b : R), b ≠ 0 ∧ x * (b : E) = (a : E)}
      mul_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        push_cast; linear_combination (y * (b₂ : E)) * h₁ + (a₁ : E) * h₂
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        push_cast; linear_combination (b₂ : E) * h₁ + (b₁ : E) * h₂
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro x ⟨a, b, hb, h⟩
        by_cases hx0 : x = 0
        · refine ⟨0, 1, one_ne_zero, by simp [hx0]⟩
        · have ha0 : a ≠ 0 := by
            intro ha
            have hb0 : (b : E) ≠ 0 := fun h0 ↦ hb (Subtype.ext h0)
            have : x * (b : E) = 0 := h.trans (by simp [ha])
            exact (mul_ne_zero hx0 hb0) this
          refine ⟨b, a, ha0, ?_⟩
          calc x⁻¹ * (a : E) = x⁻¹ * (x * (b : E)) := by rw [h]
            _ = (b : E) := by rw [inv_mul_cancel_left₀ hx0]
      algebraMap_mem' := fun p ↦ ⟨⟨algebraMap P E p, Subalgebra.algebraMap_mem R p⟩,
        1, one_ne_zero, by simp⟩ }
  have hle : IntermediateField.adjoin P s ≤ K := IntermediateField.adjoin_le_iff.mpr fun x hx ↦
    ⟨⟨x, Algebra.subset_adjoin hx⟩, 1, one_ne_zero, by simp⟩
  intro x
  exact hle x.2

private lemma exists_lift_transcendenceField {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) {P : Type} [_root_.Field P] (ιP : P →+* A)
    [Algebra P (ResidueField A)]
    (hAlg : ∀ p : P, algebraMap P (ResidueField A) p = residue A (ιP p))
    (E : IntermediateField P (ResidueField A)) (t : Finset E)
    (ht_ind : AlgebraicIndependent P (fun i : t ↦ (i : E))) :
    ∃ sFt : IntermediateField.adjoin P (t : Set E) →+* A,
      ∀ x : IntermediateField.adjoin P (t : Set E),
        residue A (sFt x) = ((x : E) : ResidueField A) := by
  classical
  let Ft : IntermediateField P E := IntermediateField.adjoin P (t : Set E)
  let Rt : Subalgebra P E := Algebra.adjoin P (t : Set E)
  have hlift_t : ∀ i : t, ∃ a : A, residue A a = (i.1 : ResidueField A) :=
    fun i ↦ residue_surjective (i.1 : ResidueField A)
  choose a_t ha_t using hlift_t
  let _ : Algebra P A := ιP.toAlgebra
  let evalA : MvPolynomial t P →ₐ[P] A := MvPolynomial.aeval a_t
  let evalE : MvPolynomial t P →ₐ[P] E := MvPolynomial.aeval (fun i : t ↦ (i : E))
  have hres_evalA : ∀ f : MvPolynomial t P,
      residue A (evalA f) = (evalE f : ResidueField A) := fun f ↦ by
    induction f using MvPolynomial.induction_on with
    | C p =>
      simp only [evalA, evalE, MvPolynomial.aeval_C]
      exact (hAlg p).symm
    | add p q hp hq =>
      simp only [map_add, hp, hq]
      rfl
    | mul_X p i hp =>
      simp only [evalA, evalE, map_mul, MvPolynomial.aeval_X, hp, ha_t i]
      rfl
  have hevalE_inj : Function.Injective evalE := ht_ind
  have hevalE_range : evalE.range = Rt := by
    rw [MvPolynomial.aeval_range, Subtype.range_coe_subtype]
    rfl
  let eMv : MvPolynomial t P ≃+* Rt := RingEquiv.ofBijective
    (evalE.toRingHom.codRestrict Rt fun f ↦ hevalE_range ▸ ⟨f, rfl⟩)
    ⟨fun _ _ h ↦ hevalE_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
      rw [← hevalE_range] at hy; obtain ⟨f, rfl⟩ := hy; exact ⟨f, rfl⟩⟩
  let sR : Rt →+* A := evalA.toRingHom.comp eMv.symm.toRingHom
  have hsR_res : ∀ r : Rt, residue A (sR r) = ((r : E) : ResidueField A) := fun r ↦ by
    change residue A (evalA (eMv.symm r)) = ((r : E) : ResidueField A)
    rw [hres_evalA]
    exact congrArg (fun u : Rt ↦ ((u : E) : ResidueField A)) (eMv.apply_symm_apply r)
  have hsR_unit : ∀ r : Rt, r ≠ 0 → IsUnit (sR r) := fun r hr ↦ by
    apply notMem_maximalIdeal.mp
    intro hmax
    have h0 : ((r : E) : ResidueField A) = 0 :=
      (hsR_res r).symm.trans ((residue_eq_zero_iff _).mpr hmax)
    exact hr (Subtype.ext (Subtype.ext h0))
  have hFt_frac := isFieldFraction_adjoin_set (P := P) (E := E) (t : Set E)
  let invR : ∀ (b : Rt), b ≠ 0 → A := fun b hb ↦ ((hsR_unit b hb).unit⁻¹ : Aˣ).val
  have hinvR_mul : ∀ (b : Rt) (hb : b ≠ 0), sR b * invR b hb = 1 := fun b hb ↦ by
    change ((hsR_unit b hb).unit : A) * ((hsR_unit b hb).unit⁻¹ : Aˣ).val = 1
    exact Units.mul_inv (hsR_unit b hb).unit
  let sFt_fun : Ft → A := fun x ↦
    let a := Classical.choose (hFt_frac x)
    let b := Classical.choose (Classical.choose_spec (hFt_frac x))
    let hb := (Classical.choose_spec (Classical.choose_spec (hFt_frac x))).1
    sR a * invR b hb
  have hsFt_spec : ∀ (x : Ft) (a b : Rt) (hb : b ≠ 0), (x : E) * (b : E) = (a : E) →
      sFt_fun x * sR b = sR a := fun x a b hb hmul ↦ by
    dsimp only [sFt_fun]
    set a₀ := Classical.choose (hFt_frac x)
    set b₀ := Classical.choose (Classical.choose_spec (hFt_frac x))
    have hspec := Classical.choose_spec (Classical.choose_spec (hFt_frac x))
    have heqR : a₀ * b = a * b₀ := Subtype.ext <| by
      push_cast
      calc (a₀ : E) * (b : E) = ((x : E) * (b₀ : E)) * (b : E) := by rw [hspec.2]
        _ = ((x : E) * (b : E)) * (b₀ : E) := by ring
        _ = (a : E) * (b₀ : E) := by rw [hmul]
    have hsEq : sR a₀ * sR b = sR a * sR b₀ := by rw [← sR.map_mul, ← sR.map_mul, heqR]
    calc sR a₀ * invR b₀ hspec.1 * sR b
        = (sR a₀ * sR b) * invR b₀ hspec.1 := by ring
      _ = (sR a * sR b₀) * invR b₀ hspec.1 := by rw [hsEq]
      _ = sR a * (sR b₀ * invR b₀ hspec.1) := by ring
      _ = sR a * 1 := by rw [hinvR_mul b₀ hspec.1]
      _ = sR a := mul_one _
  have hcancel_unit : ∀ (u x y : A), IsUnit u → x * u = y * u → x = y := by
    rintro _ x y ⟨u, rfl⟩ h
    have h1 := congrArg (· * (u⁻¹ : Aˣ).val) h
    simpa [mul_assoc, Units.mul_inv] using h1
  let sFt : Ft →+* A :=
    { toFun := sFt_fun
      map_one' := by
        have h1 := hsFt_spec 1 1 1 one_ne_zero (by simp)
        simpa [sR.map_one] using h1
      map_zero' := by
        have h0 := hsFt_spec 0 0 1 one_ne_zero (by simp)
        simpa [sR.map_zero, sR.map_one] using h0
      map_mul' := fun x y ↦ by
        obtain ⟨a₁, b₁, hb₁, h₁⟩ := hFt_frac x
        obtain ⟨a₂, b₂, hb₂, h₂⟩ := hFt_frac y
        have hxy : ((x * y : Ft) : E) * ((b₁ * b₂ : Rt) : E) = ((a₁ * a₂ : Rt) : E) := by
          push_cast; linear_combination ((y : E) * (b₂ : E)) * h₁ + (a₁ : E) * h₂
        apply hcancel_unit (sR b₁ * sR b₂) _ _ ((hsR_unit b₁ hb₁).mul (hsR_unit b₂ hb₂))
        rw [← sR.map_mul b₁ b₂, hsFt_spec (x * y) (a₁ * a₂) (b₁ * b₂) (mul_ne_zero hb₁ hb₂) hxy,
          sR.map_mul a₁ a₂, sR.map_mul b₁ b₂]
        calc sR a₁ * sR a₂ = (sFt_fun x * sR b₁) * (sFt_fun y * sR b₂) := by
              rw [hsFt_spec x a₁ b₁ hb₁ h₁, hsFt_spec y a₂ b₂ hb₂ h₂]
          _ = sFt_fun x * sFt_fun y * (sR b₁ * sR b₂) := by ring
      map_add' := fun x y ↦ by
        obtain ⟨a₁, b₁, hb₁, h₁⟩ := hFt_frac x
        obtain ⟨a₂, b₂, hb₂, h₂⟩ := hFt_frac y
        have hxy : ((x + y : Ft) : E) * ((b₁ * b₂ : Rt) : E) =
            ((a₁ * b₂ + a₂ * b₁ : Rt) : E) := by
          push_cast; linear_combination (b₂ : E) * h₁ + (b₁ : E) * h₂
        apply hcancel_unit (sR b₁ * sR b₂) _ _ ((hsR_unit b₁ hb₁).mul (hsR_unit b₂ hb₂))
        rw [← sR.map_mul b₁ b₂,
          hsFt_spec (x + y) (a₁ * b₂ + a₂ * b₁) (b₁ * b₂) (mul_ne_zero hb₁ hb₂) hxy,
          sR.map_add, sR.map_mul, sR.map_mul, sR.map_mul b₁ b₂]
        calc sR a₁ * sR b₂ + sR a₂ * sR b₁
            = (sFt_fun x * sR b₁) * sR b₂ + (sFt_fun y * sR b₂) * sR b₁ := by
              rw [hsFt_spec x a₁ b₁ hb₁ h₁, hsFt_spec y a₂ b₂ hb₂ h₂]
          _ = (sFt_fun x + sFt_fun y) * (sR b₁ * sR b₂) := by ring }
  refine ⟨sFt, fun x ↦ ?_⟩
  obtain ⟨a, b, hb, hmul⟩ := hFt_frac x
  have hb_ne : ((b : E) : ResidueField A) ≠ 0 := fun h0 ↦ hb (Subtype.ext (Subtype.ext h0))
  apply mul_right_cancel₀ hb_ne
  rw [← hsR_res b, ← (residue A).map_mul, show sFt x * sR b = sR a from hsFt_spec x a b hb hmul,
    hsR_res a, hsR_res b]
  exact congrArg (fun u : E ↦ (u : ResidueField A)) hmul.symm

private lemma exists_lift_finiteSeparable {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) [HenselianLocalRing A]
    {P : Type} [_root_.Field P] [Algebra P (ResidueField A)]
    (E : IntermediateField P (ResidueField A))
    (Ft : IntermediateField P E)
    [FiniteDimensional Ft E] [Algebra.IsSeparable Ft E]
    (sFt : Ft →+* A) (hsFt_res : ∀ x : Ft, residue A (sFt x) = ((x : E) : ResidueField A)) :
    ∃ σE : E →+* A, (residue A).comp σE = E.val.toRingHom := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element Ft E
  let q : Ft[X] := minpoly Ft α
  have hq_int : IsIntegral Ft α := Algebra.IsIntegral.isIntegral α
  have hq_sep : q.Separable := Algebra.IsSeparable.isSeparable Ft α
  have hq_aeval : Polynomial.aeval α q = 0 := minpoly.aeval Ft α
  have hq_deriv : Polynomial.aeval α q.derivative ≠ 0 := hq_sep.aeval_derivative_ne_zero hq_aeval
  obtain ⟨a₀, ha₀⟩ := residue_surjective (α : ResidueField A)
  have hres_eval : ∀ (b : A) (hb : residue A b = (α : ResidueField A)) (r : Ft[X]),
      residue A ((r.map sFt).eval b) = ((Polynomial.aeval α r : E) : ResidueField A) := by
    intro b hb r
    rw [← Polynomial.eval₂_id, Polynomial.hom_eval₂, Polynomial.eval₂_map, hb]
    induction r using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      simp only [Polynomial.eval₂_add, map_add, h₁, h₂]
      rfl
    | monomial n c =>
      simp only [Polynomial.eval₂_monomial, RingHom.id_apply, RingHom.comp_apply,
        Polynomial.aeval_monomial, hsFt_res c]
      rfl
  obtain ⟨a, ha_root, ha_res⟩ := hensel_lift_root A (q.map sFt) a₀
    (by rw [hres_eval a₀ ha₀ q, hq_aeval]; rfl)
    (by
      rw [Polynomial.derivative_map, hres_eval a₀ ha₀ q.derivative]
      intro h0
      exact hq_deriv (Subtype.ext h0))
  have ha_res' : residue A a = (α : ResidueField A) := ha_res.trans ha₀
  have ha_eval₂ : Polynomial.eval₂ sFt a q = 0 := by
    rw [Polynomial.eval₂_eq_eval_map]
    exact ha_root
  let sAdj : AdjoinRoot q →+* A := AdjoinRoot.lift sFt a ha_eval₂
  let eAdj : AdjoinRoot q ≃ₐ[Ft] E :=
    (IntermediateField.adjoinRootEquivAdjoin Ft hq_int).trans <|
      (IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv
  let σE : E →+* A := sAdj.comp eAdj.symm.toRingHom
  refine ⟨σE, ?_⟩
  have hroot : eAdj (AdjoinRoot.root q) = α := by
    change ((IntermediateField.adjoinRootEquivAdjoin Ft hq_int) (AdjoinRoot.root q) : E) = α
    rw [IntermediateField.adjoinRootEquivAdjoin_apply_root]
    rfl
  have hcomp : ∀ x : AdjoinRoot q, residue A (sAdj x) = (eAdj x : ResidueField A) := fun x ↦ by
    obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective x
    change residue A (AdjoinRoot.lift sFt a ha_eval₂ (AdjoinRoot.mk q r)) = _
    rw [AdjoinRoot.lift_mk, Polynomial.eval₂_eq_eval_map, hres_eval a ha_res' r]
    congr 1
    let f1 : Polynomial Ft →+* E := (Polynomial.aeval α).toRingHom
    let f2 : Polynomial Ft →+* E := eAdj.toRingHom.comp (AdjoinRoot.mk q)
    have hf : f1 = f2 := Polynomial.ringHom_ext'
      (RingHom.ext fun c ↦ by
        change Polynomial.aeval α (Polynomial.C c) = eAdj (AdjoinRoot.mk q (Polynomial.C c))
        rw [Polynomial.aeval_C, AdjoinRoot.mk_C]
        exact (eAdj.commutes c).symm)
      (by
        change Polynomial.aeval α Polynomial.X = eAdj (AdjoinRoot.mk q Polynomial.X)
        rw [Polynomial.aeval_X, AdjoinRoot.mk_X, hroot])
    exact RingHom.congr_fun hf r
  ext y
  change residue A (sAdj (eAdj.symm y)) = (y : ResidueField A)
  rw [hcomp (eAdj.symm y), eAdj.apply_symm_apply]

/-- **Mac Lane + Hensel Lifting of Finitely Generated Residue Subfields**:
for any equal-characteristic Henselian valued field `(K, A)` and any finite subset `S` of
`ResidueField A`, there exists a ring homomorphism `σ : Subfield.closure S →+* A` satisfying
`(residue A).comp σ = (Subfield.closure S).subtype`. -/
theorem exists_section_of_closure_finset {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) [HenselianLocalRing A]
    (hchar : ringChar K = ringChar (ResidueField A))
    (S : Finset (ResidueField A)) :
    ∃ σ : Subfield.closure (S : Set (ResidueField A)) →+* A,
      (residue A).comp σ = (Subfield.closure (S : Set (ResidueField A))).subtype := by
  classical
  obtain ⟨P, _, hperfP, ιP, hPbot⟩ := exists_primeField_section A hchar
  let _ : Algebra P (ResidueField A) := ((residue A).comp ιP).toAlgebra
  let E : IntermediateField P (ResidueField A) :=
    IntermediateField.adjoin P (S : Set (ResidueField A))
  have hE_eq : E.toSubfield = Subfield.closure (S : Set (ResidueField A)) := by
    refine le_antisymm ?_ ?_
    · let Esub : IntermediateField P (ResidueField A) :=
        { Subfield.closure (S : Set (ResidueField A)) with
          algebraMap_mem' := fun p ↦
            (bot_le : (⊥ : Subfield (ResidueField A)) ≤
              Subfield.closure (S : Set (ResidueField A))) (hPbot p) }
      have hle : E ≤ Esub :=
        IntermediateField.adjoin_le_iff.mpr fun x hx ↦ Subfield.subset_closure hx
      exact hle
    · rw [Subfield.closure_le]
      intro x hx
      exact IntermediateField.subset_adjoin P (S : Set (ResidueField A)) hx
  have _ : Algebra.EssFiniteType P E :=
    IntermediateField.essFiniteType_iff.mpr (IntermediateField.fg_adjoin_finset S)
  have _ : Algebra.IsGeometricallyReduced P E := inferInstance
  have _ : Algebra.IsSeparablyGenerated P E :=
    (Algebra.isSeparablyGenerated_iff_isGeometricallyReduced P E).mpr inferInstance
  obtain ⟨t, ht_tb, ht_sep⟩ :=
    (Algebra.isSeparablyGenerated_iff_exists_finset_isSeparatingTranscendenceBasis P E).mp
      inferInstance
  let Ft : IntermediateField P E := IntermediateField.adjoin P (t : Set E)
  obtain ⟨sFt, hsFt_res⟩ := exists_lift_transcendenceField A ιP (fun _ ↦ rfl) E t ht_tb.1
  have hAlgE : Algebra.IsAlgebraic Ft E := by
    have hAlgR : Algebra.IsAlgebraic (Algebra.adjoin P (Set.range (fun i : t ↦ (i : E)))) E :=
      ht_tb.isAlgebraic
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨p, hp0, hpx⟩ := hAlgR.isAlgebraic x
    have hsub : Algebra.adjoin P (Set.range (fun i : t ↦ (i : E))) ≤ Ft.toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact IntermediateField.subset_adjoin P (t : Set E) i.2
    let f : Algebra.adjoin P (Set.range (fun i : t ↦ (i : E))) →+* Ft :=
      (Subalgebra.inclusion hsub).toRingHom
    have hpf0 : p.map f ≠ 0 := fun h ↦
      hp0 (Polynomial.map_injective f (Subalgebra.inclusion_injective hsub)
        (by rw [h, Polynomial.map_zero]))
    refine ⟨p.map f, hpf0, ?_⟩
    have hcomp : Polynomial.aeval x (p.map f) = Polynomial.aeval x p := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def]
      rfl
    rw [hcomp, hpx]
  have _ : Algebra.IsAlgebraic Ft E := hAlgE
  have _ : Algebra.IsSeparable Ft E := ht_sep
  have _ : FiniteDimensional Ft E := by
    let S_E : Finset E := S.attach.image fun x ↦
      ⟨x.1, IntermediateField.subset_adjoin P (S : Set (ResidueField A)) x.2⟩
    have htop : IntermediateField.adjoin Ft (S_E : Set E) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      let Ksub : IntermediateField P (ResidueField A) :=
        { carrier := {z : ResidueField A | ∃ hz : z ∈ E,
            (⟨z, hz⟩ : E) ∈ IntermediateField.adjoin Ft (S_E : Set E)}
          mul_mem' := by
            rintro _ _ ⟨hz₁, h₁⟩ ⟨hz₂, h₂⟩
            exact ⟨E.mul_mem hz₁ hz₂, (IntermediateField.adjoin Ft (S_E : Set E)).mul_mem h₁ h₂⟩
          one_mem' := ⟨E.one_mem, (IntermediateField.adjoin Ft (S_E : Set E)).one_mem⟩
          add_mem' := by
            rintro _ _ ⟨hz₁, h₁⟩ ⟨hz₂, h₂⟩
            exact ⟨E.add_mem hz₁ hz₂, (IntermediateField.adjoin Ft (S_E : Set E)).add_mem h₁ h₂⟩
          zero_mem' := ⟨E.zero_mem, (IntermediateField.adjoin Ft (S_E : Set E)).zero_mem⟩
          inv_mem' := by
            rintro _ ⟨hz, h⟩
            exact ⟨E.inv_mem hz, (IntermediateField.adjoin Ft (S_E : Set E)).inv_mem h⟩
          algebraMap_mem' := fun p ↦ ⟨E.algebraMap_mem p,
            IntermediateField.algebraMap_mem (IntermediateField.adjoin Ft (S_E : Set E))
              (⟨algebraMap P E p, Ft.algebraMap_mem p⟩ : Ft)⟩ }
      have hEK : E ≤ Ksub := IntermediateField.adjoin_le_iff.mpr fun z hz ↦
        ⟨IntermediateField.subset_adjoin P (S : Set (ResidueField A)) hz,
          IntermediateField.subset_adjoin Ft (S_E : Set E)
            (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩))⟩
      obtain ⟨_, hy'⟩ := hEK y.2
      exact hy'
    have _ := IntermediateField.finiteDimensional_adjoin (K := Ft) (L := E) (S := (S_E : Set E))
      (fun x _ ↦ Algebra.IsIntegral.isIntegral x)
    exact Module.Finite.equiv (IntermediateField.topEquiv.symm.trans
      (IntermediateField.equivOfEq htop.symm)).toLinearEquiv.symm
  obtain ⟨σE, hσE_res⟩ := exists_lift_finiteSeparable A E Ft sFt hsFt_res
  let eSub : Subfield.closure (S : Set (ResidueField A)) ≃+* E :=
    { toFun := fun x ↦ ⟨x.1, show x.1 ∈ E.toSubfield from hE_eq.symm ▸ x.2⟩
      invFun := fun y ↦ ⟨y.1, hE_eq ▸ y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  refine ⟨σE.comp eSub.toRingHom, ?_⟩
  ext x
  exact RingHom.congr_fun hσE_res (eSub x)

/-! ### 5. Universal Obstruction `(0^∀) ⇒ (2^∀)` from Existential AKE -/

private lemma ringChar_eq_of_ringElemEquiv {K : Type u} {L : Type v}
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

private def ringHomOfElementaryEmbedding {R : Type u} {S : Type v}
    [_root_.Field R] [_root_.Field S]
    (e : @Language.ElementaryEmbedding Language.ring R S
      (FirstOrder.Ring.compatibleRingOfRing R).toStructure
      (FirstOrder.Ring.compatibleRingOfRing S).toStructure) : R →+* S :=
  let _ := FirstOrder.Ring.compatibleRingOfRing R
  let _ := FirstOrder.Ring.compatibleRingOfRing S
  { toFun := e
    map_one' := by
      have h := e.toEmbedding.map_fun (FirstOrder.Ring.oneFunc : Language.ring.Constants) Fin.elim0
      simpa [FirstOrder.Ring.CompatibleRing.funMap_one] using h
    map_mul' := fun x y ↦ by
      have h := e.toEmbedding.map_fun FirstOrder.Ring.mulFunc ![x, y]
      simpa [FirstOrder.Ring.CompatibleRing.funMap_mul] using h
    map_zero' := by
      have h := e.toEmbedding.map_fun (FirstOrder.Ring.zeroFunc : Language.ring.Constants) Fin.elim0
      simpa [FirstOrder.Ring.CompatibleRing.funMap_zero] using h
    map_add' := fun x y ↦ by
      have h := e.toEmbedding.map_fun FirstOrder.Ring.addFunc ![x, y]
      simpa [FirstOrder.Ring.CompatibleRing.funMap_add] using h }

private def ringEquivUltrapowerToField {I : Type v} (U : Ultrafilter I) (R : Type u)
    [_root_.Field R] :
    let _ := (FirstOrder.Ring.compatibleRingOfRing R).toStructure
    let _ := (FirstOrder.Ring.compatibleRingOfRing
      (PaperLib.FirstOrder.ValuedField.UltrapowerField U R)).toStructure
    Language.ring.Equiv (Language.Ultrapower U R)
      (PaperLib.FirstOrder.ValuedField.UltrapowerField U R) := by
  let _ : Language.ring.Structure R := (FirstOrder.Ring.compatibleRingOfRing R).toStructure
  let _ : Language.ring.Structure (PaperLib.FirstOrder.ValuedField.UltrapowerField U R) :=
    (FirstOrder.Ring.compatibleRingOfRing
      (PaperLib.FirstOrder.ValuedField.UltrapowerField U R)).toStructure
  let eRing :
      Language.ring.Equiv (PaperLib.FirstOrder.ValuedField.UltrapowerField U R)
        (Language.Ultrapower U R) :=
    { toEquiv := PaperLib.FirstOrder.ValuedField.UltrapowerField.toUltrapower U R
      map_fun' := by
        intro m f x
        choose g hg using fun j : Fin m ↦
          PaperLib.FirstOrder.ValuedField.UltrapowerField.exists_ofFun (x j)
        have hx_eq : x = fun j ↦
            PaperLib.FirstOrder.ValuedField.UltrapowerField.ofFun U (g j) :=
          funext fun j ↦ (hg j).symm
        rw [hx_eq]
        have hcomp :
            ((PaperLib.FirstOrder.ValuedField.UltrapowerField.toUltrapower U R).toFun ∘
              fun j ↦ PaperLib.FirstOrder.ValuedField.UltrapowerField.ofFun U (g j)) =
            fun j ↦ ((g j : (U : Filter I).Product (fun _ ↦ R)) : Language.Ultrapower U R) :=
          rfl
        rw [hcomp]
        have hcast := Language.Ultraproduct.funMap_cast
          (L := Language.ring) (M := fun _ ↦ R) (u := U) f g
        refine Eq.trans ?_ hcast.symm
        cases f <;> rfl
      map_rel' := fun r _ ↦ Empty.elim r }
  exact eRing.symm

private lemma ringChar_eq_of_ringHom_injective {R S : Type*} [NonAssocSemiring R]
    [NonAssocSemiring S] (f : R →+* S) (hf : Function.Injective f) : ringChar R = ringChar S := by
  let p := ringChar S
  have hcS : CharP S p := ringChar.charP S
  have hcR : CharP R p :=
    ⟨fun n ↦ (map_eq_zero_iff f hf).symm.trans
      ((iff_of_eq (congrArg (· = 0) (map_natCast f n))).trans
        (@CharP.cast_eq_zero_iff S _ p hcS n))⟩
  exact @ringChar.eq R _ p hcR

private lemma realize_ringLHom_onBoundedFormula {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) {α : Type*} {n : ℕ}
    (φ : Language.ring.BoundedFormula α n) (v : α → K) (xs : Fin n → K) :
    @BoundedFormula.Realize _ K (valStructure A) _ _
        (Language.valuedRing.ringLHom.onBoundedFormula φ) v xs ↔
      @BoundedFormula.Realize _ K
        (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ _ φ v xs := by
  let _ : Language.ring.Structure K := (FirstOrder.Ring.compatibleRingOfRing K).toStructure
  let _ : Language.valuedRing.Structure K := valStructure A
  have _ : Language.valuedRing.ringLHom.IsExpansionOn K := valStructure_isExpansionOn A
  exact Language.valuedRing.ringLHom.realize_onBoundedFormula φ

private lemma realize_forall_valRel_imp_of_formula {R : Type u} [_root_.Field R]
    (B : ValuationSubring R) (φ : Language.ring.Formula (Fin 1)) :
    @Language.Sentence.Realize Language.valuedRing R (valStructure B)
        (∀' ((Relations.boundedFormula₁ Language.valuedRing.valRel &0) ⟹
          BoundedFormula.relabel (fun _ : Fin 1 ↦ (Sum.inr 0 : Empty ⊕ Fin 1))
            (Language.valuedRing.ringLHom.onFormula φ))) ↔
      ∀ x : R, x ∈ B → @Language.Formula.Realize Language.ring R
        (FirstOrder.Ring.compatibleRingOfRing R).toStructure _ φ ![x] := by
  let _ := valStructure B
  let _ := FirstOrder.Ring.compatibleRingOfRing R
  rw [Language.Sentence.Realize, Language.Formula.Realize, BoundedFormula.realize_all]
  refine forall_congr' fun x ↦ ?_
  rw [BoundedFormula.realize_imp, BoundedFormula.realize_rel₁, BoundedFormula.realize_relabel]
  have h1 : @Language.Formula.Realize Language.valuedRing R (valStructure B) _
      (Language.valuedRing.ringLHom.onFormula φ) ![x] ↔
      @Language.Formula.Realize Language.ring R
        (FirstOrder.Ring.compatibleRingOfRing R).toStructure _ φ ![x] :=
    realize_ringLHom_onFormula B φ ![x]
  have hsnoc0 : Fin.snoc (α := fun _ ↦ R) (default : Fin 0 → R) x (0 : Fin 1) = x :=
    Fin.snoc_last (α := fun _ ↦ R) x (default : Fin 0 → R)
  refine imp_congr ?_ ?_
  · have harg : Term.realize (L := Language.valuedRing)
        (Sum.elim (default : Empty → R) (Fin.snoc (default : Fin 0 → R) x))
        (&0 : Language.valuedRing.Term (Empty ⊕ Fin 1)) = x := hsnoc0
    rw [harg]
    exact valStructure_relMap_valRel B ![x]
  · refine Iff.trans ?_ h1
    rw [Language.Formula.Realize]
    refine iff_of_eq (congrArg₂
      (BoundedFormula.Realize (Language.valuedRing.ringLHom.onFormula φ))
      ?_ (Subsingleton.elim _ _))
    ext i; fin_cases i; exact hsnoc0

private lemma forall_mem_realize_of_valElemEquiv {K : Type u} {K₁ : Type v}
    [_root_.Field K] [_root_.Field K₁] {A : ValuationSubring K} {A₁ : ValuationSubring K₁}
    (hValEq : ValElemEquiv A A₁) (φ : Language.ring.Formula (Fin 1))
    (hK : ∀ x : K, x ∈ A → @Language.Formula.Realize Language.ring K
      (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ φ ![x]) :
    ∀ x : K₁, x ∈ A₁ → @Language.Formula.Realize Language.ring K₁
      (FirstOrder.Ring.compatibleRingOfRing K₁).toStructure _ φ ![x] := by
  let defSent : Language.valuedRing.Sentence :=
    ∀' ((Relations.boundedFormula₁ Language.valuedRing.valRel &0) ⟹
      BoundedFormula.relabel (fun _ : Fin 1 ↦ (Sum.inr 0 : Empty ⊕ Fin 1))
        (Language.valuedRing.ringLHom.onFormula φ))
  have hA : @Language.Sentence.Realize Language.valuedRing K (valStructure A) defSent :=
    (realize_forall_valRel_imp_of_formula A φ).mpr hK
  have hA₁ : @Language.Sentence.Realize Language.valuedRing K₁ (valStructure A₁) defSent :=
    (valElemEquiv_iff.mp hValEq defSent).mp hA
  exact (realize_forall_valRel_imp_of_formula A₁ φ).mp hA₁

/-- **Deduction of the Anscombe–Fehm Universal Obstruction (`(0^∀) ⇒ (2^∀)`) from Existential
AKE** (Anscombe–Fehm 2016, Theorem 1.1; Anscombe–Fehm 2017, Corollary 5.3):
if `(K, A)` is a nontrivial equal-characteristic Henselian valued field and `A` is universally
$\emptyset$-definable in `K`, then `ResidueField A` is not $\mathbb{Z}$-large. -/
@[megatheorem_corollary]
theorem not_isZLarge_of_existentialAKE {K : Type u} [_root_.Field K]
    {A : ValuationSubring K} [HenselianLocalRing A]
    (hA_ne : A ≠ ⊤)
    (hchar : ringChar K = ringChar (ResidueField A))
    (hDef : A.IsUniversalZeroDefinable) :
    ¬ PaperLib.Field.IsZLarge (ResidueField A) := by
  classical
  rintro ⟨F', _, E, V, hF'_eq, hV_ne, hV_hens, ⟨eV⟩⟩
  obtain ⟨φ, hφ_univ, hφ_def⟩ := hDef
  obtain ⟨m, ψ, hψ_qf, hψ_real⟩ :=
    PaperLib.FirstOrder.ValuedField.exists_isQF_alls_of_isUniversal_formula hφ_univ
  -- Build the existential `Language.ring`-sentence `∃ x ∃ y₁..yₘ, ¬ ψ(x, y₁..yₘ)`.
  let ψ' : Language.ring.BoundedFormula Empty (1 + m) :=
    (∼ψ).relabel (fun _ : Fin 1 ↦ (Sum.inr 0 : Empty ⊕ Fin 1))
  have hψ'_qf : ψ'.IsQF := PaperLib.FirstOrder.ValuedField.isQF_relabel _ hψ_qf.not
  let σ : Language.ring.Sentence := ψ'.exs
  have hσ_ex : BoundedFormula.IsExistential σ :=
    PaperLib.FirstOrder.ValuedField.isExistential_exs (.of_isQF hψ'_qf)
  have hσ_real : ∀ (R : Type u) [_root_.Field R],
      @Language.Sentence.Realize Language.ring R
        (FirstOrder.Ring.compatibleRingOfRing R).toStructure σ ↔
        ∃ (x : R) (ys : Fin m → R),
          ¬ @BoundedFormula.Realize Language.ring R
            (FirstOrder.Ring.compatibleRingOfRing R).toStructure _ _ ψ ![x] ys := by
    intro R _
    let _ : Language.ring.Structure R := (FirstOrder.Ring.compatibleRingOfRing R).toStructure
    rw [Language.Sentence.Realize, PaperLib.FirstOrder.ValuedField.realize_exs_iff]
    constructor
    · rintro ⟨zs, hz⟩
      rw [BoundedFormula.realize_relabel, BoundedFormula.realize_not] at hz
      refine ⟨zs (Fin.castAdd m 0), zs ∘ Fin.natAdd 1, fun h ↦ hz ?_⟩
      refine (iff_of_eq (congrArg (fun v ↦ ψ.Realize v (zs ∘ Fin.natAdd 1)) ?_)).mp h
      ext i; fin_cases i; rfl
    · rintro ⟨x, ys, hxy⟩
      refine ⟨Fin.append ![x] ys, ?_⟩
      rw [BoundedFormula.realize_relabel, BoundedFormula.realize_not]
      intro h
      apply hxy
      refine (iff_of_eq (congrArg₂ ψ.Realize ?_ ?_)).mp h
      · ext i; fin_cases i; simp [Fin.append]
      · ext j; simp [Fin.append]
  -- `K ⊨ σ` because `A ≠ ⊤` and `φ` universally defines `A`.
  have hK_σ : @Language.Sentence.Realize Language.ring K
      (FirstOrder.Ring.compatibleRingOfRing K).toStructure σ := by
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : K, x₀ ∉ A := by
      by_contra hall
      push Not at hall
      exact hA_ne (eq_top_iff.mpr fun x _ ↦ hall x)
    have hnotφ : ¬ @Language.Formula.Realize Language.ring K
        (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ φ ![x₀] :=
      fun h ↦ hx₀ ((hφ_def x₀).mpr h)
    let _ : Language.ring.Structure K := (FirstOrder.Ring.compatibleRingOfRing K).toStructure
    have h1 := (hψ_real K ![x₀]).not.mp hnotφ
    push Not at h1
    obtain ⟨ys, hys⟩ := h1
    exact (hσ_real K).mpr ⟨x₀, ys, hys⟩
  -- Transfer `σ` from `(K, A)` to `(E, V)` via existential AKE.
  have hcharE : ringChar E = ringChar (ResidueField V) := by
    have h1 : ringChar E = ringChar F' :=
      ringChar_eq_of_ringHom_injective E.subtype E.subtype.injective
    have h2 : ringChar (ResidueField V) = ringChar F' :=
      ringChar_eq_of_ringHom_injective eV.toRingHom eV.injective
    exact h1.trans h2.symm
  have hResEquiv : RingElemEquiv (ResidueField A) (ResidueField V) :=
    hF'_eq.trans (RingElemEquiv.of_ringEquiv eV.symm)
  let τ : Language.valuedRing.Sentence := Language.valuedRing.ringLHom.onSentence σ
  have hτ_ex : BoundedFormula.IsExistential τ :=
    PaperLib.FirstOrder.ValuedField.isExistential_onBoundedFormula _ hσ_ex
  have hK_τ : @Language.Sentence.Realize Language.valuedRing K (valStructure A) τ :=
    (realize_ringLHom_onSentence A σ).mpr hK_σ
  have hE_τ : @Language.Sentence.Realize Language.valuedRing E (valStructure V) τ :=
    PaperLib.FirstOrder.ValuedField.realize_existential_of_henselian_equalChar
      hA_ne hV_ne hchar hcharE
      (fun ρ _ hρ ↦ (ringElemEquiv_iff.mp hResEquiv ρ).mp hρ) τ hτ_ex hK_τ
  have hE_σ : @Language.Sentence.Realize Language.ring E
      (FirstOrder.Ring.compatibleRingOfRing E).toStructure σ :=
    (realize_ringLHom_onSentence V σ).mp hE_τ
  obtain ⟨a, ys, hE_notψ⟩ := (hσ_real E).mp hE_σ
  -- Apply Frayne's theorem to `F' ≡ ResidueField A` to embed `F'` into `ResidueField A₁`
  -- for an ultrapower `(K₁, A₁) := (UltrapowerField U K, ultrapower U A)`.
  let _ := FirstOrder.Ring.compatibleRingOfRing F'
  let _ := FirstOrder.Ring.compatibleRingOfRing (ResidueField A)
  obtain ⟨I, U, ⟨eF⟩⟩ :=
    ElementarilyEquivalent.exists_ultrapower_elementaryEmbedding hF'_eq.symm
  let _ := (FirstOrder.Ring.compatibleRingOfRing
    (PaperLib.FirstOrder.ValuedField.UltrapowerField U (ResidueField A))).toStructure
  let eU := ringEquivUltrapowerToField U (ResidueField A)
  let jUF : F' →+* PaperLib.FirstOrder.ValuedField.UltrapowerField U (ResidueField A) :=
    ringHomOfElementaryEmbedding (eU.toElementaryEmbedding.comp eF)
  let K₁ := PaperLib.FirstOrder.ValuedField.UltrapowerField U K
  let A₁ : ValuationSubring K₁ := PaperLib.FirstOrder.ValuedField.ultrapower U A
  let eResU :
      ResidueField A₁ ≃+* PaperLib.FirstOrder.ValuedField.UltrapowerField U (ResidueField A) :=
    PaperLib.FirstOrder.ValuedField.residueFieldUltrapowerEquiv U A
  let jRes : E →+* ResidueField A₁ := (eResU.symm.toRingHom.comp jUF).comp E.subtype
  have hValEq : ValElemEquiv A A₁ :=
    PaperLib.FirstOrder.ValuedField.valElemEquiv_ultrapower U A
  have _ : HenselianLocalRing A₁ := henselianLocalRing_of_valElemEquiv hValEq inferInstance
  have hchar₁ : ringChar K₁ = ringChar (ResidueField A₁) := by
    have hK₁ : ringChar K = ringChar K₁ := ringChar_eq_of_ringElemEquiv hValEq.ringElemEquiv
    have hR₁ : ringChar (ResidueField A) = ringChar (ResidueField A₁) :=
      ringChar_eq_of_ringElemEquiv (residueField_ringElemEquiv_of_valElemEquiv hValEq)
    exact hK₁.symm.trans (hchar.trans hR₁)
  -- Lift the subfield of `ResidueField A₁` generated by `jRes` of `{a} ∪ range ys` into `A₁`.
  let S : Finset (ResidueField A₁) :=
    insert (jRes a) (Finset.univ.image fun i : Fin m ↦ jRes (ys i))
  obtain ⟨sec, _⟩ := exists_section_of_closure_finset A₁ hchar₁ S
  let SubE : Subfield E := Subfield.closure (insert a (Set.range ys))
  have hjRes_mem : ∀ z : SubE, jRes z ∈ Subfield.closure (S : Set (ResidueField A₁)) := fun z ↦ by
    have hle : SubE ≤ (Subfield.closure (S : Set (ResidueField A₁))).comap jRes := by
      rw [Subfield.closure_le]
      rintro x (rfl | ⟨i, rfl⟩)
      · exact Subfield.subset_closure (by simp [S])
      · exact Subfield.subset_closure (by simp [S])
    exact hle z.2
  let gSub : SubE →+* K₁ := A₁.subtype.comp (sec.comp (jRes.comp SubE.subtype |>.codRestrict
    (Subfield.closure (S : Set (ResidueField A₁))) hjRes_mem))
  have ha_sub : a ∈ SubE := Subfield.subset_closure (Set.mem_insert a _)
  have hys_sub : ∀ i : Fin m, ys i ∈ SubE := fun i ↦
    Subfield.subset_closure (Set.mem_insert_of_mem a ⟨i, rfl⟩)
  let aSub : SubE := ⟨a, ha_sub⟩
  let ysSub : Fin m → SubE := fun i ↦ ⟨ys i, hys_sub i⟩
  -- Pull `¬ ψ(a, ys)` down to `SubE` and push up to `K₁` using quantifier-freeness of `ψ`.
  let embSubE := PaperLib.FirstOrder.ValuedField.ringEmbeddingOfRingHom SubE.subtype
  let embSubK₁ := PaperLib.FirstOrder.ValuedField.ringEmbeddingOfRingHom gSub
  have hSub_notψ : ¬ @BoundedFormula.Realize Language.ring SubE
      (FirstOrder.Ring.compatibleRingOfRing SubE).toStructure _ _ ψ ![aSub] ysSub := by
    let _ := FirstOrder.Ring.compatibleRingOfRing SubE
    let _ := FirstOrder.Ring.compatibleRingOfRing E
    intro h
    have hE := (hψ_qf.realize_embedding embSubE (v := ![aSub]) (xs := ysSub)).mpr h
    apply hE_notψ
    convert hE using 1
    · ext i; fin_cases i; rfl
    · rfl
  have hK₁_notψ : ¬ @BoundedFormula.Realize Language.ring K₁
      (FirstOrder.Ring.compatibleRingOfRing K₁).toStructure _ _ ψ ![gSub aSub] (gSub ∘ ysSub) := by
    let _ := FirstOrder.Ring.compatibleRingOfRing SubE
    let _ := FirstOrder.Ring.compatibleRingOfRing K₁
    intro h
    apply hSub_notψ
    refine (hψ_qf.realize_embedding embSubK₁ (v := ![aSub]) (xs := ysSub)).mp ?_
    convert h using 1
    · ext i; fin_cases i; rfl
    · rfl
  -- Yet `gSub aSub ∈ A₁`, and `ValElemEquiv A A₁` transfers `∀ x, x ∈ A → φ(x)` to `(K₁, A₁)`.
  have hga_mem : gSub aSub ∈ A₁ := (sec _).2
  have hK₁_φ : @Language.Formula.Realize Language.ring K₁
      (FirstOrder.Ring.compatibleRingOfRing K₁).toStructure _ φ ![gSub aSub] :=
    forall_mem_realize_of_valElemEquiv hValEq φ (fun x hx ↦ (hφ_def x).mp hx) (gSub aSub) hga_mem
  let _ : Language.ring.Structure K₁ := (FirstOrder.Ring.compatibleRingOfRing K₁).toStructure
  exact hK₁_notψ ((hψ_real K₁ ![gSub aSub]).mp hK₁_φ (gSub ∘ ysSub))

/-! ### 6. Existential Obstruction `(0^∃) ⇒ (2^∃)` from Existential AKE -/

/-- **Deduction of the Anscombe–Fehm Existential Obstruction (`(0^∃) ⇒ (2^∃)`) from Existential
AKE** (Anscombe–Fehm 2016, Theorem 1.1; Anscombe–Fehm 2017, Corollary 5.3):
if `(K, A)` is a nontrivial equal-characteristic Henselian valued field and `A` is existentially
$\emptyset$-definable in `K`, then `ResidueField A` does not have embedded residue. -/
@[megatheorem_corollary]
theorem not_hasEmbeddedResidue_of_existentialAKE {K : Type u} [_root_.Field K]
    {A : ValuationSubring K} [HenselianLocalRing A]
    (hA_ne : A ≠ ⊤)
    (hchar : ringChar K = ringChar (ResidueField A))
    (hDef : A.IsExistentialZeroDefinable) :
    ¬ PaperLib.Field.HasEmbeddedResidue (ResidueField A) := by
  classical
  intro hEmb
  obtain ⟨φ, hφ_ex, hφ_def⟩ := hDef
  obtain ⟨m, ψ, hψ_qf, hψ_real⟩ :=
    PaperLib.FirstOrder.ValuedField.exists_isQF_exs_of_isExistential_formula hφ_ex
  -- Special-model amalgamation produces `(K₁, A₁) ≡ (K, A)` with `V₁ ≠ ⊤` on `ResidueField A₁`
  -- and a field embedding `ι₁ : ResidueField V₁ →+* ResidueField A₁`.
  obtain ⟨K₁, _, A₁, V₁, hValEq, hV₁_ne, ⟨ι₁⟩⟩ :=
    exists_valElemEquiv_of_hasEmbeddedResidue A hEmb
  -- Form the composite valuation `B₁ := A₁.comapResidue V₁ ≤ A₁` and its Henselization `(H, Bh)`.
  let B₁ : ValuationSubring K₁ := A₁.comapResidue V₁
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ResidueField A₁, r₀ ∉ V₁ := by
    by_contra hall
    push Not at hall
    exact hV₁_ne (eq_top_iff.mpr fun r _ ↦ hall r)
  obtain ⟨a₀, ha₀_res⟩ := residue_surjective (R := A₁) r₀
  have ha₀_notB₁ : (a₀ : K₁) ∉ B₁ := fun hmem ↦ by
    have h1 := (A₁.mem_comapResidue_iff (B := V₁) (x := (a₀ : K₁))).mp hmem
    obtain ⟨_, h2⟩ := h1
    exact hr₀ (ha₀_res ▸ h2)
  let H := B₁.henselizationField
  let Bh : ValuationSubring H := B₁.henselizationSubring
  have hBh_ne : Bh ≠ ⊤ := fun htop ↦ ha₀_notB₁ <|
    (B₁.algebraMap_mem_henselizationSubring_iff (a := (a₀ : K₁))).mp (by
      change (algebraMap K₁ H (a₀ : K₁)) ∈ Bh
      rw [htop]
      exact ValuationSubring.mem_top _)
  -- Residue field of `(H, Bh)` embeds into `ResidueField A₁ ≡ ResidueField A`.
  let eResBh : ResidueField B₁ ≃+* ResidueField Bh :=
    RingEquiv.ofBijective _ B₁.residueField_henselizationSubring_bijective
  let eResB₁ : ResidueField B₁ ≃+* ResidueField V₁ := A₁.residueFieldComapResidueEquiv V₁
  let jRes : ResidueField Bh →+* ResidueField A₁ :=
    ι₁.comp (eResB₁.toRingHom.comp eResBh.symm.toRingHom)
  have hResA₁_eq : RingElemEquiv (ResidueField A) (ResidueField A₁) :=
    residueField_ringElemEquiv_of_valElemEquiv hValEq
  have hcharH : ringChar H = ringChar (ResidueField Bh) := by
    have h1 : ringChar K₁ = ringChar H :=
      ringChar_eq_of_ringHom_injective (algebraMap K₁ H) (algebraMap K₁ H).injective
    have h2 : ringChar K = ringChar K₁ := ringChar_eq_of_ringElemEquiv hValEq.ringElemEquiv
    have h3 : ringChar (ResidueField A) = ringChar (ResidueField A₁) :=
      ringChar_eq_of_ringElemEquiv hResA₁_eq
    have h4 : ringChar (ResidueField Bh) = ringChar (ResidueField A₁) :=
      ringChar_eq_of_ringHom_injective jRes jRes.injective
    exact h1.symm.trans (h2.symm.trans (hchar.trans (h3.trans h4.symm)))
  have hResImp : ∀ (ρ : Language.ring.Sentence), BoundedFormula.IsExistential ρ →
      @Language.Sentence.Realize Language.ring (ResidueField Bh)
        (FirstOrder.Ring.compatibleRingOfRing (ResidueField Bh)).toStructure ρ →
      @Language.Sentence.Realize Language.ring (ResidueField A)
        (FirstOrder.Ring.compatibleRingOfRing (ResidueField A)).toStructure ρ := by
    intro ρ hρ_ex hBh_ρ
    let _ : Language.ring.Structure (ResidueField Bh) :=
      (FirstOrder.Ring.compatibleRingOfRing (ResidueField Bh)).toStructure
    let _ : Language.ring.Structure (ResidueField A₁) :=
      (FirstOrder.Ring.compatibleRingOfRing (ResidueField A₁)).toStructure
    have hA₁_ρ := PaperLib.FirstOrder.ValuedField.realize_sentence_isExistential_of_embedding
      (PaperLib.FirstOrder.ValuedField.ringEmbeddingOfRingHom jRes) hρ_ex hBh_ρ
    exact (ringElemEquiv_iff.mp hResA₁_eq ρ).mpr hA₁_ρ
  -- Build the existential `Language.valuedRing`-sentence `∃ x ∃ y₁..yₘ, x ∉ O ∧ ψ(x, y₁..yₘ)`.
  let ψVal : Language.valuedRing.BoundedFormula Empty (1 + m) :=
    (∼(Relations.boundedFormula₁ Language.valuedRing.valRel &(Fin.castAdd m 0))) ⊓
      BoundedFormula.relabel (fun _ : Fin 1 ↦ (Sum.inr 0 : Empty ⊕ Fin 1))
        (Language.valuedRing.ringLHom.onBoundedFormula ψ)
  have hψVal_qf : ψVal.IsQF :=
    (BoundedFormula.IsQF.of_isAtomic (BoundedFormula.IsAtomic.rel _ _)).not.inf
      (PaperLib.FirstOrder.ValuedField.isQF_relabel _
        (PaperLib.FirstOrder.ValuedField.isQF_onBoundedFormula _ hψ_qf))
  let τ : Language.valuedRing.Sentence := ψVal.exs
  have hτ_ex : BoundedFormula.IsExistential τ :=
    PaperLib.FirstOrder.ValuedField.isExistential_exs (.of_isQF hψVal_qf)
  have hτ_real : ∀ {R : Type u} [_root_.Field R] (O : ValuationSubring R),
      @Language.Sentence.Realize Language.valuedRing R (valStructure O) τ ↔
        ∃ (x : R) (ys : Fin m → R), x ∉ O ∧
          @BoundedFormula.Realize Language.ring R
            (FirstOrder.Ring.compatibleRingOfRing R).toStructure _ _ ψ ![x] ys := by
    intro R _ O
    let _ := valStructure O
    let _ := FirstOrder.Ring.compatibleRingOfRing R
    rw [Language.Sentence.Realize, PaperLib.FirstOrder.ValuedField.realize_exs_iff]
    constructor
    · rintro ⟨zs, hz⟩
      rw [BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_rel₁,
        BoundedFormula.realize_relabel] at hz
      refine ⟨zs (Fin.castAdd m 0), zs ∘ Fin.natAdd 1, ?_, ?_⟩
      · intro hxO
        apply hz.1
        exact (valStructure_relMap_valRel O ![zs (Fin.castAdd m 0)]).mpr hxO
      · have h2 := (realize_ringLHom_onBoundedFormula O ψ
          (Sum.elim default (zs ∘ Fin.castAdd m) ∘ fun _ : Fin 1 ↦ Sum.inr 0)
          (zs ∘ Fin.natAdd 1)).mp hz.2
        refine (iff_of_eq (congrArg (fun v ↦ ψ.Realize v (zs ∘ Fin.natAdd 1)) ?_)).mp h2
        ext i; fin_cases i; rfl
    · rintro ⟨x, ys, hxO, hψ_xy⟩
      refine ⟨Fin.append ![x] ys, ?_⟩
      rw [BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_rel₁,
        BoundedFormula.realize_relabel]
      constructor
      · intro hrel
        apply hxO
        have hrel' : (valStructure O).RelMap Language.valuedRing.valRel ![x] := by
          simpa [Fin.append] using hrel
        exact (valStructure_relMap_valRel O ![x]).mp hrel'
      · refine (realize_ringLHom_onBoundedFormula O ψ _ _).mpr ?_
        refine (iff_of_eq (congrArg₂ ψ.Realize ?_ ?_)).mpr hψ_xy
        · ext i; fin_cases i; simp [Fin.append]
        · ext j; simp [Fin.append]
  -- Witness `(H, Bh) ⊨ τ` using `algebraMap K₁ H a₀ ∉ Bh` and `K₁ ⊨ φ(a₀)`.
  have hK₁_φa₀ : @Language.Formula.Realize Language.ring K₁
      (FirstOrder.Ring.compatibleRingOfRing K₁).toStructure _ φ ![(a₀ : K₁)] :=
    forall_mem_realize_of_valElemEquiv hValEq φ (fun x hx ↦ (hφ_def x).mp hx) (a₀ : K₁) a₀.2
  obtain ⟨ys₀, hys₀⟩ : ∃ ys₀ : Fin m → K₁,
      @BoundedFormula.Realize Language.ring K₁
        (FirstOrder.Ring.compatibleRingOfRing K₁).toStructure _ _ ψ ![(a₀ : K₁)] ys₀ := by
    let _ : Language.ring.Structure K₁ := (FirstOrder.Ring.compatibleRingOfRing K₁).toStructure
    exact (hψ_real K₁ ![(a₀ : K₁)]).mp hK₁_φa₀
  have hH_ψ : @BoundedFormula.Realize Language.ring H
      (FirstOrder.Ring.compatibleRingOfRing H).toStructure _ _ ψ
        ![algebraMap K₁ H (a₀ : K₁)] (algebraMap K₁ H ∘ ys₀) := by
    let _ := FirstOrder.Ring.compatibleRingOfRing K₁
    let _ := FirstOrder.Ring.compatibleRingOfRing H
    let embH := PaperLib.FirstOrder.ValuedField.ringEmbeddingOfRingHom (algebraMap K₁ H)
    have h1 := (hψ_qf.realize_embedding embH (v := ![(a₀ : K₁)]) (xs := ys₀)).mpr hys₀
    convert h1 using 1
    · ext i; fin_cases i; rfl
    · rfl
  have hH_τ : @Language.Sentence.Realize Language.valuedRing H (valStructure Bh) τ :=
    (hτ_real Bh).mpr ⟨algebraMap K₁ H (a₀ : K₁), algebraMap K₁ H ∘ ys₀,
      fun hmem ↦ ha₀_notB₁ ((B₁.algebraMap_mem_henselizationSubring_iff).mp hmem), hH_ψ⟩
  -- Transfer `τ` from `(H, Bh)` to `(K, A)` via existential AKE, contradicting `hφ_def`.
  have hK_τ : @Language.Sentence.Realize Language.valuedRing K (valStructure A) τ :=
    PaperLib.FirstOrder.ValuedField.realize_existential_of_henselian_equalChar
      hBh_ne hA_ne hcharH hchar hResImp τ hτ_ex hH_τ
  obtain ⟨x, ys, hx_notA, hK_ψ⟩ := (hτ_real A).mp hK_τ
  have hK_φx : @Language.Formula.Realize Language.ring K
      (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ φ ![x] := by
    let _ : Language.ring.Structure K := (FirstOrder.Ring.compatibleRingOfRing K).toStructure
    exact (hψ_real K ![x]).mpr ⟨ys, hK_ψ⟩
  exact hx_notA ((hφ_def x).mpr hK_φx)

end PaperLib.ValuationSubring
