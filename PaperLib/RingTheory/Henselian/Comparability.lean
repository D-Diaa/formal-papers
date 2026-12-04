module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gessica Alecci, Ihsane Hadeg, Franziska
   Jahnke, Margarete Ketelsen, Isabella Negrini, "Definability via the tilting correspondence",
   arXiv:2605.23466, https://arxiv.org/abs/2605.23466. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied.
-/

public import PaperLib.RingTheory.Valuation.TameField
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.FieldTheory.SplittingField.Construction

import Mathlib.NumberTheory.Padics.PadicNumbers
import PaperLib.RingTheory.Perfectoid.TiltField

/-!
# Comparability of Henselian Valuations and Separably Closed Residue Fields

This module proves **Engler–Prestel Theorem 4.4.2** under standard Lean axioms: if $A$ and $B$ are
two Henselian valuation subrings of a field $K$ and the residue field of $A$ is not separably
closed, then $A$ and $B$ are comparable ($A \le B$ or $B \le A$). Along the way we establish:

1. General-rank weak approximation (`ValuationSubring.exists_approx_one_zero_of_sup_eq_top`) for any
   two independent nontrivial valuation subrings ($A \sqcup B = \top$) of an arbitrary field,
   without rank-one or archimedean assumptions.
2. Separable closure of any field carrying two independent nontrivial Henselian valuation subrings
   (`ValuationSubring.isSepClosed_of_henselian_sup_eq_top`).
3. Persistence of separable closure to residue fields of arbitrary valuation subrings
   (`ValuationSubring.isSepClosed_residueField_of_isSepClosed`).
4. Engler–Prestel's comparability theorem
   (`ValuationSubring.comparable_of_henselian_of_not_isSepClosed_residueField`) and F. K. Schmidt's
   consequence (`ValuationSubring.comparable_of_henselian_of_not_isSepClosed`), together with a
   concrete $2$-adic/$3$-adic sharpness witness on $\mathbb{Q}$ showing that the Henselian
   hypothesis cannot be omitted.

## Main declarations

- `ValuationSubring.exists_lt_and_one_le_of_sup_eq_top`: rank-free one-sided approximation for
  independent valuation subrings $A \sqcup B = \top$.
- `ValuationSubring.exists_approx_one_zero_of_sup_eq_top`: rank-free simultaneous approximation near
  $0$ in $A$ and near $1$ in $B$ when $A \sqcup B = \top$.
- `ValuationSubring.isSepClosed_residueField_of_isSepClosed`: every valuation subring of a separably
  closed field has separably closed residue field.
- `ValuationSubring.isSepClosed_of_henselian_sup_eq_top`: a field admitting two independent
  nontrivial Henselian valuation subrings is separably closed.
- `ValuationSubring.comparable_of_henselian_of_not_isSepClosed_residueField`: **Engler–Prestel
  Theorem 4.4.2** ($A \le B \lor B \le A$ when $A, B$ are Henselian and $k_A$ is not separably
  closed).
- `ValuationSubring.isSepClosed_or_exists_henselian_coarsening_isSepClosed`: **Engler–Prestel
  Corollary 4.4.3** (dichotomy for two incomparable nontrivial Henselian valuation subrings).
- `ValuationSubring.exists_incomparable_non_henselian_rat`: concrete $2$-adic and $3$-adic witness
  on $\mathbb{Q}$ with non-separably-closed residue field where comparability fails without
  Henselianity.
-/

@[expose] public section

universe u

open Polynomial IsLocalRing

namespace ValuationSubring

/-! ### 1. General-Rank Weak Approximation for Independent Valuations -/

section WeakApproximation

/-- Given a nontrivial valuation subring `A ≠ ⊤` of `E`, there exists `π ≠ 0` with
`A.valuation π < 1`. -/
private theorem exists_valuation_lt_one {E : Type u} [Field E] {A : ValuationSubring E}
    (hA : A ≠ ⊤) : ∃ π : E, π ≠ 0 ∧ A.valuation π < 1 := by
  have hnot : ¬ ∀ x : E, x ∈ A := fun hall ↦
    hA (ext A ⊤ fun x ↦ ⟨fun _ ↦ mem_top x, fun _ ↦ hall x⟩)
  push Not at hnot
  obtain ⟨u, hu⟩ := hnot
  have hu0 : u ≠ 0 := fun h0 ↦ hu (h0 ▸ A.zero_mem)
  have hgt : 1 < A.valuation u := not_le.mp (mt (A.valuation_le_one_iff u).mp hu)
  refine ⟨u⁻¹, inv_ne_zero hu0, ?_⟩
  rw [map_inv₀]
  exact (inv_lt_one₀ (zero_lt_one.trans hgt)).mpr hgt

/-- **Rank-free one-sided approximation.** If `A, B : ValuationSubring E` satisfy `A ≠ ⊤` and
`A ⊔ B = ⊤`, then for every nonzero `a₀ : E` there exists a nonzero `x : E` with
`A.valuation x < A.valuation a₀` and `1 ≤ B.valuation x`. -/
theorem exists_lt_and_one_le_of_sup_eq_top {E : Type u} [Field E] {A B : ValuationSubring E}
    (hA : A ≠ ⊤) (hAB : A ⊔ B = ⊤) {a₀ : E} (ha₀ : a₀ ≠ 0) :
    ∃ x : E, x ≠ 0 ∧ A.valuation x < A.valuation a₀ ∧ 1 ≤ B.valuation x := by
  obtain ⟨π, hπ0, hπ_lt⟩ := exists_valuation_lt_one hA
  let m₀ : E := if A.valuation a₀ ≤ 1 then π * a₀ else π
  have hm₀_ne : m₀ ≠ 0 := by
    dsimp [m₀]
    split_ifs
    · exact mul_ne_zero hπ0 ha₀
    · exact hπ0
  have hm₀_lt1 : A.valuation m₀ < 1 := by
    dsimp [m₀]
    split_ifs with hle
    · rw [map_mul]
      exact (mul_le_of_le_one_right zero_le hle).trans_lt hπ_lt
    · exact hπ_lt
  have hm₀_lt_a₀ : A.valuation m₀ < A.valuation a₀ := by
    dsimp [m₀]
    split_ifs with hle
    · rw [map_mul]
      have hva₀ : 0 < A.valuation a₀ := zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr ha₀)
      exact (mul_lt_iff_lt_one_left hva₀).mpr hπ_lt
    · exact hπ_lt.trans (not_le.mp hle)
  have hm₀A : m₀ ∈ A := (A.valuation_le_one_iff m₀).mp hm₀_lt1.le
  let R : Subring E :=
    { carrier := {z : E | ∀ k : ℕ, m₀ * z ^ k ∈ A}
      zero_mem' := fun k ↦ by
        cases k with
        | zero => simpa using hm₀A
        | succ n => simp [A.zero_mem]
      one_mem' := fun k ↦ by simpa using hm₀A
      add_mem' := fun {y z} hy hz k ↦ by
        rw [← A.valuation_le_one_iff, map_mul, map_pow]
        have hsum : A.valuation (y + z) ≤ max (A.valuation y) (A.valuation z) :=
          A.valuation.map_add y z
        have hpow : A.valuation (y + z) ^ k ≤ max (A.valuation y) (A.valuation z) ^ k :=
          pow_le_pow_left' hsum k
        have hmul : A.valuation m₀ * A.valuation (y + z) ^ k ≤
            A.valuation m₀ * max (A.valuation y) (A.valuation z) ^ k :=
          mul_le_mul_right hpow (A.valuation m₀)
        refine hmul.trans ?_
        rcases le_total (A.valuation y) (A.valuation z) with hle | hle
        · rw [max_eq_right hle, ← map_pow, ← map_mul]
          exact (A.valuation_le_one_iff _).mpr (hz k)
        · rw [max_eq_left hle, ← map_pow, ← map_mul]
          exact (A.valuation_le_one_iff _).mpr (hy k)
      mul_mem' := fun {y z} hy hz k ↦ by
        rw [← A.valuation_le_one_iff, map_mul, map_pow, map_mul]
        rcases le_total (A.valuation y) (A.valuation z) with hle | hle
        · have h1 : (A.valuation y * A.valuation z) ^ k ≤ A.valuation z ^ (2 * k) := by
            rw [two_mul, pow_add, mul_pow]
            exact mul_le_mul_left (pow_le_pow_left' hle k) (A.valuation z ^ k)
          refine (mul_le_mul_right h1 (A.valuation m₀)).trans ?_
          rw [← map_pow, ← map_mul]
          exact (A.valuation_le_one_iff _).mpr (hz (2 * k))
        · have h1 : (A.valuation y * A.valuation z) ^ k ≤ A.valuation y ^ (2 * k) := by
            rw [two_mul, pow_add, mul_pow]
            exact mul_le_mul_right (pow_le_pow_left' hle k) (A.valuation y ^ k)
          refine (mul_le_mul_right h1 (A.valuation m₀)).trans ?_
          rw [← map_pow, ← map_mul]
          exact (A.valuation_le_one_iff _).mpr (hy (2 * k))
      neg_mem' := fun {y} hy k ↦ by
        rw [← A.valuation_le_one_iff, map_mul, map_pow, Valuation.map_neg, ← map_pow, ← map_mul]
        exact (A.valuation_le_one_iff _).mpr (hy k) }
  have hAR : A.toSubring ≤ R := fun a ha k ↦ A.mul_mem _ _ hm₀A (A.toSubring.pow_mem ha k)
  let W : ValuationSubring E :=
    ofSubring R fun x ↦ (A.mem_or_inv_mem x).imp (fun hx ↦ hAR hx) (fun hxi ↦ hAR hxi)
  have hW_sub : W.toSubring = R := ofSubring_toSubring R _
  have hAW : A ≤ W := fun a ha ↦ by
    rw [← mem_toSubring, hW_sub]
    exact hAR ha
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    have hmem : m₀⁻¹ ∈ R := by
      rw [← hW_sub, mem_toSubring, htop]
      exact mem_top _
    have h2 : m₀ * (m₀⁻¹) ^ 2 ∈ A := hmem 2
    have heq : m₀ * (m₀⁻¹) ^ 2 = m₀⁻¹ := by
      rw [sq, ← mul_assoc, mul_inv_cancel₀ hm₀_ne, one_mul]
    rw [heq, ← A.valuation_le_one_iff, map_inv₀] at h2
    have hgt : 1 < (A.valuation m₀)⁻¹ :=
      (one_lt_inv₀ (zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr hm₀_ne))).mpr hm₀_lt1
    exact not_lt_of_ge h2 hgt
  have hnotBW : ¬ B ≤ W := fun hBW ↦ hW_ne_top (top_unique (hAB ▸ sup_le hAW hBW))
  have hexB : ∃ b : E, b ∈ B ∧ b ∉ W := by
    by_contra! hall
    exact hnotBW hall
  obtain ⟨b, hbB, hbW⟩ := hexB
  have hbR : b ∉ R := by rwa [← hW_sub, mem_toSubring]
  change ¬ ∀ k : ℕ, m₀ * b ^ k ∈ A at hbR
  push Not at hbR
  obtain ⟨k, hbk⟩ := hbR
  have hbk_ne : b ^ k ≠ 0 := fun h0 ↦ hbk (by simp [h0, A.zero_mem])
  refine ⟨(b ^ k)⁻¹, inv_ne_zero hbk_ne, ?_, ?_⟩
  · have hgt : 1 < A.valuation (m₀ * b ^ k) := not_le.mp (mt (A.valuation_le_one_iff _).mp hbk)
    rw [map_mul] at hgt
    have hv_pos : 0 < A.valuation (b ^ k) :=
      zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr hbk_ne)
    have hlt_m₀ : A.valuation (b ^ k)⁻¹ < A.valuation m₀ := by
      rw [map_inv₀]
      rw [mul_comm] at hgt
      exact (inv_lt_iff_one_lt_mul₀' hv_pos).mpr hgt
    exact hlt_m₀.trans hm₀_lt_a₀
  · have hmemB : b ^ k ∈ B := B.toSubring.pow_mem hbB k
    have hle1 : B.valuation (b ^ k) ≤ 1 := (B.valuation_le_one_iff _).mpr hmemB
    have hvB_pos : 0 < B.valuation (b ^ k) :=
      zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr hbk_ne)
    rw [map_inv₀]
    exact (one_le_inv₀ hvB_pos).mpr hle1

/-- **Rank-free simultaneous weak approximation.** If `A, B : ValuationSubring E` satisfy `A ≠ ⊤`,
`B ≠ ⊤`, and `A ⊔ B = ⊤`, then for any nonzero `a₀, b₀ : E` there exists `t : E` with `t ≠ 0`,
`A.valuation t < A.valuation a₀`, and `B.valuation (1 - t) < B.valuation b₀`. -/
theorem exists_approx_one_zero_of_sup_eq_top {E : Type u} [Field E] {A B : ValuationSubring E}
    (hA : A ≠ ⊤) (hB : B ≠ ⊤) (hAB : A ⊔ B = ⊤) {a₀ b₀ : E} (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0) :
    ∃ t : E, t ≠ 0 ∧ A.valuation t < A.valuation a₀ ∧ B.valuation (1 - t) < B.valuation b₀ := by
  obtain ⟨πA, hπA0, hπA_lt⟩ := exists_valuation_lt_one hA
  obtain ⟨πB, hπB0, hπB_lt⟩ := exists_valuation_lt_one hB
  let a₁ : E := if A.valuation a₀ ≤ 1 then πA * a₀ else πA
  let b₁ : E := if B.valuation b₀ ≤ 1 then πB * b₀ else πB
  have ha₁_ne : a₁ ≠ 0 := by dsimp [a₁]; split_ifs <;> [exact mul_ne_zero hπA0 ha₀; exact hπA0]
  have hb₁_ne : b₁ ≠ 0 := by dsimp [b₁]; split_ifs <;> [exact mul_ne_zero hπB0 hb₀; exact hπB0]
  have ha₁_lt1 : A.valuation a₁ < 1 := by
    dsimp [a₁]; split_ifs with h
    · rw [map_mul]; exact (mul_le_of_le_one_right zero_le h).trans_lt hπA_lt
    · exact hπA_lt
  have hb₁_lt1 : B.valuation b₁ < 1 := by
    dsimp [b₁]; split_ifs with h
    · rw [map_mul]; exact (mul_le_of_le_one_right zero_le h).trans_lt hπB_lt
    · exact hπB_lt
  have ha₁_lt_a₀ : A.valuation a₁ < A.valuation a₀ := by
    dsimp [a₁]; split_ifs with h
    · rw [map_mul]
      exact (mul_lt_iff_lt_one_left (zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr ha₀))).mpr hπA_lt
    · exact hπA_lt.trans (not_le.mp h)
  have hb₁_lt_b₀ : B.valuation b₁ < B.valuation b₀ := by
    dsimp [b₁]; split_ifs with h
    · rw [map_mul]
      exact (mul_lt_iff_lt_one_left (zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr hb₀))).mpr hπB_lt
    · exact hπB_lt.trans (not_le.mp h)
  obtain ⟨x, hx0, hxA, hxB⟩ := exists_lt_and_one_le_of_sup_eq_top hA hAB ha₁_ne
  obtain ⟨y, hy0, hyB, hyA⟩ :=
    exists_lt_and_one_le_of_sup_eq_top hB (sup_comm B A ▸ hAB) hb₁_ne
  let w : E := x * y⁻¹
  have hw0 : w ≠ 0 := mul_ne_zero hx0 (inv_ne_zero hy0)
  have hwA_lt : A.valuation w < A.valuation a₁ := by
    dsimp [w]
    rw [map_mul, map_inv₀]
    have hyA_inv : (A.valuation y)⁻¹ ≤ 1 :=
      (inv_le_one₀ (zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr hy0))).mpr hyA
    exact (mul_le_of_le_one_right zero_le hyA_inv).trans_lt hxA
  have hwA_lt1 : A.valuation w < 1 := hwA_lt.trans ha₁_lt1
  have hwB_gt : (B.valuation b₁)⁻¹ < B.valuation w := by
    dsimp [w]
    rw [map_mul, map_inv₀]
    have hvy_pos : 0 < B.valuation y := zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr hy0)
    have hvb₁_pos : 0 < B.valuation b₁ := zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr hb₁_ne)
    have hyB_inv : (B.valuation b₁)⁻¹ < (B.valuation y)⁻¹ :=
      (inv_lt_inv₀ hvb₁_pos hvy_pos).mpr hyB
    exact hyB_inv.trans_le (le_mul_of_one_le_left zero_le hxB)
  have hwB_gt1 : 1 < B.valuation w :=
    ((one_lt_inv₀ (zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr hb₁_ne))).mpr hb₁_lt1).trans hwB_gt
  have h1w_ne : 1 + w ≠ 0 := fun h0 ↦ by
    have h1 := congrArg A.valuation h0
    rw [A.valuation.map_add_eq_of_lt_left (by simpa using hwA_lt1), map_one, map_zero] at h1
    exact one_ne_zero h1
  refine ⟨w * (1 + w)⁻¹, mul_ne_zero hw0 (inv_ne_zero h1w_ne), ?_, ?_⟩
  · rw [map_mul, map_inv₀, A.valuation.map_add_eq_of_lt_left (by simpa using hwA_lt1),
      map_one, inv_one, mul_one]
    exact hwA_lt.trans ha₁_lt_a₀
  · have hsub : 1 - w * (1 + w)⁻¹ = (1 + w)⁻¹ := by
      apply mul_right_cancel₀ h1w_ne
      rw [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ h1w_ne, mul_one, add_sub_cancel_right]
    rw [hsub, map_inv₀, B.valuation.map_add_eq_of_lt_right (by simpa using hwB_gt1)]
    have hvb₁_pos : 0 < B.valuation b₁ := zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr hb₁_ne)
    exact ((inv_lt_comm₀ hvb₁_pos (zero_lt_one.trans hwB_gt1)).mp hwB_gt).trans hb₁_lt_b₀

end WeakApproximation

/-! ### 2. Residue Fields of Separably Closed Fields and Independent Henselian Valuations -/

section SeparablyClosed

private theorem exists_monic_lift_residue {E : Type u} [Field E] (O : ValuationSubring E)
    (g : (ResidueField O)[X]) (hg : g.Monic) :
    ∃ f : O[X], f.Monic ∧ f.map (residue O) = g ∧ f.natDegree = g.natDegree := by
  classical
  let n := g.natDegree
  let f : O[X] := Polynomial.X ^ n +
    ∑ i ∈ Finset.range n, Polynomial.C (Quotient.out (g.coeff i)) * Polynomial.X ^ i
  have hdeg_lt : (∑ i ∈ Finset.range n,
      Polynomial.C (Quotient.out (g.coeff i)) * Polynomial.X ^ i).degree <
      (Polynomial.X ^ n : O[X]).degree := by
    rw [Polynomial.degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have him : m ≠ i := ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hi) hm)
    simp [him]
  have hmon : f.Monic := (Polynomial.monic_X_pow n).add_of_left hdeg_lt
  have hdeg : f.natDegree = n := by
    have h1 : f.degree = (Polynomial.X ^ n : O[X]).degree :=
      Polynomial.degree_add_eq_left_of_degree_lt hdeg_lt
    rw [Polynomial.degree_X_pow] at h1
    exact Polynomial.natDegree_eq_of_degree_eq_some h1
  have hmap : f.map (residue O) = g := by
    ext k
    rw [Polynomial.coeff_map]
    dsimp only [f]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
    by_cases hlt : k < n
    · simp only [ne_of_lt hlt, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single k]
      · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
        exact Quotient.out_eq (g.coeff k)
      · intro j _ hjk
        simp [Ne.symm hjk]
      · intro hk; exact absurd (Finset.mem_range.mpr hlt) hk
    · rw [Finset.sum_eq_zero fun j hj ↦ by
        have hjk : k ≠ j := ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hj) (not_lt.mp hlt))
        simp [hjk]]
      rw [add_zero]
      by_cases heq : k = n
      · subst heq; simp [n, Polynomial.coeff_natDegree, hg.leadingCoeff]
      · simp only [heq, ↓reduceIte, map_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq))).symm
  exact ⟨f, hmon, hmap, hdeg⟩

private theorem irreducible_map_subtype_of_monic_residue {E : Type u} [Field E]
    (O : ValuationSubring E) {f : O[X]} (hf : f.Monic)
    (hirr : Irreducible (f.map (residue O))) : Irreducible (f.map O.subtype) := by
  have hmonE : (f.map O.subtype).Monic := hf.map O.subtype
  have hdeg_pos : 0 < (f.map O.subtype).natDegree := by
    rw [hf.natDegree_map, ← hf.natDegree_map (residue O)]
    exact Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hirr)
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun p q hpq ↦ ?_⟩
  have hp0 : p ≠ 0 := fun h0 ↦ hmonE.ne_zero (by simp [hpq, h0])
  have hq0 : q ≠ 0 := fun h0 ↦ hmonE.ne_zero (by simp [hpq, h0])
  have hprim : ∀ r : E[X], r ≠ 0 → ∃ (c : E) (r₀ : O[X]),
      c ≠ 0 ∧ r = Polynomial.C c * r₀.map O.subtype ∧ r₀.map (residue O) ≠ 0 :=
    fun r hr ↦ by
      obtain ⟨i, hi, himax⟩ := r.support.exists_max_image (fun j ↦ O.valuation (r.coeff j))
        (Polynomial.support_nonempty.mpr hr)
      have hc0 : r.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
      have hvc0 : O.valuation (r.coeff i) ≠ 0 := O.valuation.ne_zero_iff.mpr hc0
      have hmem : ∀ j, (r.coeff i)⁻¹ * r.coeff j ∈ O := fun j ↦ by
        rw [← O.valuation_le_one_iff, map_mul, map_inv₀]
        by_cases hj : j ∈ r.support
        · exact (inv_mul_le_one₀ (zero_lt_iff.mpr hvc0)).mpr (himax j hj)
        · rw [Polynomial.notMem_support_iff.mp hj, map_zero, mul_zero]; exact zero_le_one
      let r₀ : O[X] := ∑ j ∈ r.support, Polynomial.monomial j ⟨(r.coeff i)⁻¹ * r.coeff j, hmem j⟩
      have hr₀_coeff : ∀ j, ((r₀.coeff j : O) : E) = (r.coeff i)⁻¹ * r.coeff j := fun j ↦ by
        have hsum : r₀.coeff j = ∑ l ∈ r.support,
            (Polynomial.monomial l (⟨(r.coeff i)⁻¹ * r.coeff l, hmem l⟩ : O)).coeff j :=
          map_sum (Polynomial.lcoeff O j) _ _
        rw [hsum]
        simp only [Polynomial.coeff_monomial]
        by_cases hj : j ∈ r.support
        · rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj]) (fun h ↦ absurd hj h)]
          simp
        · rw [Finset.sum_eq_zero (fun l hl ↦ by
            have hlj : l ≠ j := fun h ↦ hj (h ▸ hl); simp [hlj]),
            Polynomial.notMem_support_iff.mp hj, mul_zero]; rfl
      refine ⟨r.coeff i, r₀, hc0, ?_, ?_⟩
      · ext j
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, O.coe_subtype, hr₀_coeff j,
          ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
      · intro h0
        have hi0 := congrArg (fun s : (ResidueField O)[X] ↦ s.coeff i) h0
        rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hi0
        have heq1 : r₀.coeff i = 1 := Subtype.ext (by rw [hr₀_coeff i, inv_mul_cancel₀ hc0]; rfl)
        rw [heq1, map_one] at hi0
        exact one_ne_zero hi0
  obtain ⟨cp, p₀, hcp0, hp_eq, hp₀_ne⟩ := hprim p hp0
  obtain ⟨cq, q₀, hcq0, hq_eq, hq₀_ne⟩ := hprim q hq0
  have hprod_eq : f.map O.subtype = Polynomial.C (cp * cq) * (p₀ * q₀).map O.subtype := by
    rw [hpq, hp_eq, hq_eq, Polynomial.map_mul, map_mul]; ring
  have hsub_inj : Function.Injective O.subtype := Subtype.val_injective
  have hcpq_val : O.valuation (cp * cq) = 1 := by
    have hle1 : O.valuation (cp * cq) ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hinv_lt : O.valuation (cp * cq)⁻¹ < 1 := by
        rw [map_inv₀]; exact (inv_lt_one₀ (zero_lt_one.trans hgt)).mpr hgt
      have hinvO : (cp * cq)⁻¹ ∈ O := (O.valuation_le_one_iff _).mp hinv_lt.le
      have hinvM : (⟨(cp * cq)⁻¹, hinvO⟩ : O) ∈ maximalIdeal O :=
        (O.valuation_lt_one_iff _).mpr hinv_lt
      have heqO : p₀ * q₀ = Polynomial.C ⟨(cp * cq)⁻¹, hinvO⟩ * f := by
        apply Polynomial.map_injective O.subtype hsub_inj
        rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hprod_eq, ← mul_assoc,
          ← Polynomial.C_mul]
        change _ = Polynomial.C ((cp * cq)⁻¹ * (cp * cq)) * _
        rw [inv_mul_cancel₀ (mul_ne_zero hcp0 hcq0), map_one, one_mul, Polynomial.map_mul]
      have hbar0 : (p₀ * q₀).map (residue O) = 0 := by
        rw [heqO, Polynomial.map_mul, Polynomial.map_C,
          (residue_eq_zero_iff _).mpr hinvM, map_zero, zero_mul]
      rw [Polynomial.map_mul] at hbar0
      exact mul_ne_zero hp₀_ne hq₀_ne hbar0
    have hge1 : 1 ≤ O.valuation (cp * cq) := by
      have hmem : cp * cq ∈ O := (O.valuation_le_one_iff _).mp hle1
      have heqO : f = Polynomial.C ⟨cp * cq, hmem⟩ * (p₀ * q₀) := by
        apply Polynomial.map_injective O.subtype hsub_inj
        rw [Polynomial.map_mul, Polynomial.map_C]; exact hprod_eq
      by_contra hlt; push Not at hlt
      have hM : (⟨cp * cq, hmem⟩ : O) ∈ maximalIdeal O := (O.valuation_lt_one_iff _).mpr hlt
      have hfbar0 : f.map (residue O) = 0 := by
        rw [heqO, Polynomial.map_mul, Polynomial.map_C,
          (residue_eq_zero_iff _).mpr hM, map_zero, zero_mul]
      exact hirr.ne_zero hfbar0
    exact le_antisymm hle1 hge1
  have huO : cp * cq ∈ O := (O.valuation_le_one_iff _).mp hcpq_val.le
  have hu_unit : IsUnit (⟨cp * cq, huO⟩ : O) := (O.valuation_eq_one_iff _).mpr hcpq_val
  have heqO : f = Polynomial.C ⟨cp * cq, huO⟩ * (p₀ * q₀) := by
    apply Polynomial.map_injective O.subtype hsub_inj
    rw [Polynomial.map_mul, Polynomial.map_C]; exact hprod_eq
  have hfac_res : f.map (residue O) =
      (Polynomial.C (residue O ⟨cp * cq, huO⟩) * p₀.map (residue O)) *
        q₀.map (residue O) := by
    rw [heqO, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, mul_assoc]
  have hdeg_sum : p₀.natDegree + q₀.natDegree = f.natDegree := by
    have h1 := congrArg Polynomial.natDegree hprod_eq
    rw [hf.natDegree_map, Polynomial.natDegree_C_mul (mul_ne_zero hcp0 hcq0),
      Polynomial.natDegree_map_eq_of_injective hsub_inj,
      Polynomial.natDegree_mul (fun h0 ↦ hp₀_ne (by simp [h0]))
        (fun h0 ↦ hq₀_ne (by simp [h0]))] at h1
    exact h1.symm
  have hu_res_ne : residue O ⟨cp * cq, huO⟩ ≠ 0 :=
    (residue_ne_zero_iff_isUnit _).mpr hu_unit
  have hbar_sum : (p₀.map (residue O)).natDegree +
      (q₀.map (residue O)).natDegree = f.natDegree := by
    have h1 := congrArg Polynomial.natDegree hfac_res
    rw [hf.natDegree_map, Polynomial.natDegree_mul
      (mul_ne_zero (Polynomial.C_ne_zero.mpr hu_res_ne) hp₀_ne) hq₀_ne,
      Polynomial.natDegree_C_mul hu_res_ne] at h1
    exact h1.symm
  have hp_le : (p₀.map (residue O)).natDegree ≤ p₀.natDegree := Polynomial.natDegree_map_le
  have hq_le : (q₀.map (residue O)).natDegree ≤ q₀.natDegree := Polynomial.natDegree_map_le
  rcases hirr.isUnit_or_isUnit hfac_res with hup | huq
  · left
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hup
    rw [Polynomial.natDegree_C_mul hu_res_ne] at h0
    have hp0_deg : p.natDegree = 0 := by
      rw [hp_eq, Polynomial.natDegree_C_mul hcp0,
        Polynomial.natDegree_map_eq_of_injective hsub_inj]; omega
    exact Polynomial.isUnit_iff_degree_eq_zero.mpr
      ((Polynomial.degree_eq_iff_natDegree_eq hp0).mpr hp0_deg)
  · right
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit huq
    have hq0_deg : q.natDegree = 0 := by
      rw [hq_eq, Polynomial.natDegree_C_mul hcq0,
        Polynomial.natDegree_map_eq_of_injective hsub_inj]; omega
    exact Polynomial.isUnit_iff_degree_eq_zero.mpr
      ((Polynomial.degree_eq_iff_natDegree_eq hq0).mpr hq0_deg)

/-- Every valuation subring `O` of a separably closed field `E` has a separably closed residue
field `ResidueField O`. -/
theorem isSepClosed_residueField_of_isSepClosed {E : Type u} [Field E] [IsSepClosed E]
    (O : ValuationSubring E) : IsSepClosed (ResidueField O) := by
  refine IsSepClosed.of_exists_root (ResidueField O) fun g hg_mon hg_irr hg_sep ↦ ?_
  obtain ⟨f, hf_mon, hf_map, _⟩ := exists_monic_lift_residue O g hg_mon
  let fE : E[X] := f.map O.subtype
  have hfE_irr : Irreducible fE :=
    irreducible_map_subtype_of_monic_residue O hf_mon (hf_map.symm ▸ hg_irr)
  have hfE_deriv_ne : fE.derivative ≠ 0 := by
    intro h0
    rw [Polynomial.derivative_map] at h0
    have hf'_zero : f.derivative = 0 := Polynomial.map_injective O.subtype
      Subtype.val_injective (h0.trans (Polynomial.map_zero _).symm)
    have hg'_zero : g.derivative = 0 := by
      rw [← hf_map, Polynomial.derivative_map, hf'_zero, Polynomial.map_zero]
    have hu : IsUnit g := isCoprime_zero_right.mp (hg'_zero ▸ hg_sep)
    exact hg_irr.not_isUnit hu
  have hdeg_pos : 0 < fE.natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hfE_irr)
  have hfE_sep : fE.Separable := by
    rw [Polynomial.Separable, hfE_irr.coprime_iff_not_dvd]
    intro hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd hfE_deriv_ne
    have hlt := Polynomial.natDegree_derivative_lt hdeg_pos.ne'
    omega
  have hfE_deg_ne : fE.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (hf_mon.map O.subtype).ne_zero]
    exact ne_of_gt (Nat.cast_pos.mpr hdeg_pos)
  obtain ⟨x, hx⟩ := IsSepClosed.exists_root fE hfE_deg_ne hfE_sep
  have hx_int : IsIntegral O x :=
    ⟨f, hf_mon, by rw [← Polynomial.eval_map]; exact hx⟩
  have hxO : x ∈ O := by
    by_contra hxnot
    have hgt : 1 < O.valuation x := not_le.mp (mt (O.valuation_le_one_iff x).mp hxnot)
    have hx0 : x ≠ 0 := fun h0 ↦ hxnot (h0 ▸ O.zero_mem)
    have hxi_lt : O.valuation x⁻¹ < 1 := by
      rw [map_inv₀]; exact (inv_lt_one₀ (zero_lt_one.trans hgt)).mpr hgt
    have hxiO : x⁻¹ ∈ O := (O.valuation_le_one_iff _).mp hxi_lt.le
    obtain ⟨q, hq_mon, hq_ev⟩ := hx_int
    let d := q.natDegree
    have hd_pos : 0 < d := by
      by_contra hd0
      have hd0' : d = 0 := Nat.eq_zero_of_not_pos hd0
      rw [Polynomial.eq_one_of_monic_natDegree_zero hq_mon hd0', Polynomial.eval₂_one] at hq_ev
      exact one_ne_zero hq_ev
    have hsum : x ^ d + ∑ i ∈ Finset.range d, (q.coeff i : E) * x ^ i = 0 := by
      have hev : q.eval₂ O.subtype x = 0 := hq_ev
      have hqd : O.subtype (q.coeff q.natDegree) = 1 :=
        congrArg Subtype.val hq_mon.coeff_natDegree
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_comm, hqd, one_mul] at hev
      exact hev
    have hmul := congrArg (· * (x⁻¹) ^ (d - 1)) hsum
    rw [zero_mul, add_mul, Finset.sum_mul] at hmul
    have hxd : x ^ d * (x⁻¹) ^ (d - 1) = x := by
      have hd1 : (d - 1) + 1 = d := by omega
      calc
        x ^ d * (x⁻¹) ^ (d - 1) = (x ^ (d - 1) * x) * (x⁻¹) ^ (d - 1) := by
          rw [← pow_succ, hd1]
        _ = (x * x⁻¹) ^ (d - 1) * x := by rw [mul_pow, mul_right_comm]
        _ = x := by rw [mul_inv_cancel₀ hx0, one_pow, one_mul]
    have hterm : ∀ i ∈ Finset.range d,
        (q.coeff i : E) * x ^ i * (x⁻¹) ^ (d - 1) =
          (q.coeff i : E) * (x⁻¹) ^ (d - 1 - i) := fun i hi ↦ by
      have hid : i + (d - 1 - i) = d - 1 := by have := Finset.mem_range.mp hi; omega
      conv_lhs => rw [← hid, pow_add]
      have hxi_pow : x ^ i * (x⁻¹) ^ i = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx0, one_pow]
      calc
        (q.coeff i : E) * x ^ i * ((x⁻¹) ^ i * (x⁻¹) ^ (d - 1 - i))
            = (q.coeff i : E) * (x ^ i * (x⁻¹) ^ i) * (x⁻¹) ^ (d - 1 - i) := by ring
        _ = (q.coeff i : E) * (x⁻¹) ^ (d - 1 - i) := by rw [hxi_pow, mul_one]
    rw [hxd, Finset.sum_congr rfl hterm] at hmul
    have hx_eq : x = -∑ i ∈ Finset.range d, (q.coeff i : E) * (x⁻¹) ^ (d - 1 - i) :=
      eq_neg_of_add_eq_zero_left hmul
    have hrhsO : (-∑ i ∈ Finset.range d, (q.coeff i : E) * (x⁻¹) ^ (d - 1 - i)) ∈ O :=
      O.toSubring.neg_mem (O.toSubring.sum_mem fun i _ ↦
        O.toSubring.mul_mem (q.coeff i).2 (O.toSubring.pow_mem hxiO _))
    exact hxnot (hx_eq ▸ hrhsO)
  refine ⟨residue O ⟨x, hxO⟩, ?_⟩
  have hf_root : f.eval ⟨x, hxO⟩ = 0 := by
    apply Subtype.ext
    have hev := Polynomial.eval_map_apply (f := O.subtype) ⟨x, hxO⟩ (p := f)
    exact hev.symm.trans hx
  rw [← hf_map, Polynomial.eval_map_apply, hf_root, map_zero]

private theorem valuation_algEquiv_eq_of_henselian {E L : Type u} [Field E] [Field L]
    [Algebra E L] [FiniteDimensional E L] (B : ValuationSubring E) [HenselianLocalRing B]
    (σ : L ≃ₐ[E] L) (z : L) :
    (B.algebraicExtension L).valuation (σ z) = (B.algebraicExtension L).valuation z := by
  let BL := B.algebraicExtension L
  by_cases hz0 : z = 0
  · simp [hz0]
  have hσz0 : σ z ≠ 0 := by simpa using hz0
  have hcomap_σ : BL.comap σ.toRingHom = BL := by
    refine (B.eq_algebraicExtension_iff).mpr ?_
    ext c
    rw [mem_comap, mem_comap]
    change σ (algebraMap E L c) ∈ BL ↔ c ∈ B
    rw [σ.commutes, ← mem_comap, B.comap_algebraicExtension (L := L)]
  have _ : (BL.valueGroupSubgroup E).FiniteIndex := BL.finiteIndex_valueGroupSubgroup
  let e : ℕ := (BL.valueGroupSubgroup E).index
  have he_pos : 0 < e := Subgroup.index_pos
  let uz : BL.ValueGroupˣ := Units.mk0 (BL.valuation z) (BL.valuation.ne_zero_iff.mpr hz0)
  obtain ⟨uc, huc⟩ := pow_index_mem_range_unitMap (A := B) (B := BL) uz
  have hmem_vg : uz ^ e ∈ BL.valueGroupSubgroup E := by
    rw [← ValueGroup.range_unitMap_eq_valueGroupSubgroup (A := B) (B := BL)]
    exact ⟨uc, huc⟩
  obtain ⟨c, hc0, hc_val⟩ := BL.mem_valueGroupSubgroup_iff.mp hmem_vg
  have hze_eq : BL.valuation (z ^ e) = BL.valuation (algebraMap E L c) := by
    rw [map_pow]
    exact hc_val.symm
  have hce0 : algebraMap E L c ≠ 0 := by simpa using hc0
  have h1 : z ^ e * (algebraMap E L c)⁻¹ ∈ BL := by
    rw [← BL.valuation_le_one_iff, map_mul, map_inv₀, hze_eq,
      mul_inv_cancel₀ (BL.valuation.ne_zero_iff.mpr hce0)]
  have h2 : algebraMap E L c * (z ^ e)⁻¹ ∈ BL := by
    rw [← BL.valuation_le_one_iff, map_mul, map_inv₀, hze_eq,
      mul_inv_cancel₀ (BL.valuation.ne_zero_iff.mpr hce0)]
  have h1σ : (σ z) ^ e * (algebraMap E L c)⁻¹ ∈ BL := by
    have hmem : z ^ e * (algebraMap E L c)⁻¹ ∈ BL.comap σ.toRingHom := hcomap_σ.symm ▸ h1
    rw [mem_comap] at hmem
    simpa [map_mul, map_pow, map_inv₀, σ.commutes] using hmem
  have h2σ : algebraMap E L c * ((σ z) ^ e)⁻¹ ∈ BL := by
    have hmem : algebraMap E L c * (z ^ e)⁻¹ ∈ BL.comap σ.toRingHom := hcomap_σ.symm ▸ h2
    rw [mem_comap] at hmem
    simpa [map_mul, map_pow, map_inv₀, σ.commutes] using hmem
  have hσze_eq : BL.valuation (σ z) ^ e = BL.valuation (algebraMap E L c) := by
    apply le_antisymm
    · have hle := (BL.valuation_le_one_iff _).mpr h1σ
      rw [map_mul, map_pow, map_inv₀] at hle
      have hmul := mul_le_mul_left hle (BL.valuation (algebraMap E L c))
      rwa [mul_assoc, inv_mul_cancel₀ (BL.valuation.ne_zero_iff.mpr hce0), mul_one,
        one_mul] at hmul
    · have hle := (BL.valuation_le_one_iff _).mpr h2σ
      rw [map_mul, map_inv₀, map_pow] at hle
      have hmul := mul_le_mul_left hle (BL.valuation (σ z) ^ e)
      have hne : BL.valuation (σ z) ^ e ≠ 0 :=
        pow_ne_zero e (BL.valuation.ne_zero_iff.mpr hσz0)
      rwa [mul_assoc, inv_mul_cancel₀ hne, mul_one, one_mul] at hmul
  have hpow_eq : (Units.mk0 (BL.valuation (σ z)) (BL.valuation.ne_zero_iff.mpr hσz0)) ^ e =
      uz ^ e := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_mk0,
      hσze_eq, ← map_pow, hze_eq]
  have hu_eq : Units.mk0 (BL.valuation (σ z)) (BL.valuation.ne_zero_iff.mpr hσz0) = uz := by
    apply le_antisymm
    · exact (pow_le_pow_iff_le_of_pos he_pos).mp hpow_eq.le
    · exact (pow_le_pow_iff_le_of_pos he_pos).mp hpow_eq.ge
  exact congrArg Units.val hu_eq

private theorem valuation_algebraMap_lt_one_iff {E L : Type u} [Field E] [Field L] [Algebra E L]
    {B : ValuationSubring E} {BL : ValuationSubring L} (hcomap : BL.comap (algebraMap E L) = B)
    (x : E) : BL.valuation (algebraMap E L x) < 1 ↔ B.valuation x < 1 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  have hxL0 : algebraMap E L x ≠ 0 := by simpa using hx0
  have hposE : 0 < B.valuation x := zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr hx0)
  have hposL : 0 < BL.valuation (algebraMap E L x) :=
    zero_lt_iff.mpr (BL.valuation.ne_zero_iff.mpr hxL0)
  rw [← one_lt_inv₀ hposL, ← map_inv₀, ← not_le, BL.valuation_le_one_iff, ← map_inv₀,
    ← mem_comap, hcomap, ← B.valuation_le_one_iff, not_le, map_inv₀, one_lt_inv₀ hposE]

/-- **Separable closure under two independent Henselian valuations.** Any field `E` admitting two
nontrivial Henselian valuation subrings `A, B` with `A ⊔ B = ⊤` is separably closed. -/
theorem isSepClosed_of_henselian_sup_eq_top {E : Type u} [Field E] {A B : ValuationSubring E}
    [HenselianLocalRing A] [HenselianLocalRing B] (hA : A ≠ ⊤) (hB : B ≠ ⊤) (hAB : A ⊔ B = ⊤) :
    IsSepClosed E := by
  classical
  refine IsSepClosed.of_exists_root E fun p hp_mon hp_irr hp_sep ↦ ?_
  by_contra hno_root
  push Not at hno_root
  let n : ℕ := p.natDegree
  have hn_pos : 0 < n :=
    Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hp_irr)
  have hn_ge2 : 2 ≤ n := by
    by_contra hlt2
    have hn1 : n = 1 := by omega
    obtain ⟨x, hx⟩ := Polynomial.exists_root_of_degree_eq_one
      ((Polynomial.degree_eq_iff_natDegree_eq hp_irr.ne_zero).mpr hn1)
    exact hno_root x hx
  let L : Type u := p.SplittingField
  have _ : Normal E L := Normal.of_isSplittingField p
  let pL : L[X] := p.map (algebraMap E L)
  have hpL_mon : pL.Monic := hp_mon.map (algebraMap E L)
  have hpL_splits : pL.Splits := Polynomial.SplittingField.splits p
  have hpL_sep : pL.Separable := hp_sep.map
  have hpL_deg : pL.natDegree = n := hp_mon.natDegree_map (algebraMap E L)
  let R : Multiset L := pL.roots
  have hR_card : R.card = n :=
    (Polynomial.Splits.natDegree_eq_card_roots hpL_splits).symm.trans hpL_deg
  have hR_nodup : R.Nodup := Polynomial.nodup_roots hpL_sep
  have hR_ne : R ≠ 0 := by intro h0; rw [h0, Multiset.card_zero] at hR_card; omega
  obtain ⟨θ, hθR⟩ := Multiset.exists_mem_of_ne_zero hR_ne
  have hR_erase_card : (R.erase θ).card = n - 1 := by
    dsimp [R]
    rw [Multiset.card_erase_of_mem hθR]
    exact congrArg (· - 1) hR_card
  have hR_erase_ne : R.erase θ ≠ 0 := by
    intro h0; rw [h0, Multiset.card_zero] at hR_erase_card; omega
  obtain ⟨θ₁, hθ₁_er⟩ := Multiset.exists_mem_of_ne_zero hR_erase_ne
  have hθ₁R : θ₁ ∈ R := Multiset.mem_of_mem_erase hθ₁_er
  have hθ₁_ne_θ : θ₁ ≠ θ := by
    intro heq
    subst heq
    exact (Multiset.Nodup.notMem_erase hR_nodup) hθ₁_er
  let BL := B.algebraicExtension L
  have hBL_comap : BL.comap (algebraMap E L) = B := B.comap_algebraicExtension (L := L)
  have hminpoly : ∀ θ' ∈ R, minpoly E θ' = p := fun θ' hθ' ↦ by
    have hroot : (p.map (algebraMap E L)).IsRoot θ' :=
      (Polynomial.mem_roots hpL_mon.ne_zero).mp hθ'
    have haev : Polynomial.aeval θ' p = 0 := by
      rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact (minpoly.eq_of_irreducible_of_monic hp_irr haev hp_mon).symm
  have hconj : ∀ θ' ∈ R, ∃ σ : L ≃ₐ[E] L, σ θ = θ' := fun θ' hθ' ↦ by
    have haev : Polynomial.aeval θ' (minpoly E θ) = 0 := by
      rw [hminpoly θ hθR, Polynomial.aeval_def, ← Polynomial.eval_map]
      exact (Polynomial.mem_roots hpL_mon.ne_zero).mp hθ'
    exact minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic θ) haev
  have hval_diff_eq : ∀ (r : E) (θ' : L), θ' ∈ R →
      BL.valuation (algebraMap E L r - θ') = BL.valuation (algebraMap E L r - θ) :=
    fun r θ' hθ' ↦ by
      obtain ⟨σ, rfl⟩ := hconj θ' hθ'
      have hmap : σ (algebraMap E L r - θ) = algebraMap E L r - σ θ := by
        rw [map_sub, σ.commutes]
      rw [← hmap]
      exact valuation_algEquiv_eq_of_henselian B σ (algebraMap E L r - θ)
  have hval_eval : ∀ r : E,
      BL.valuation (algebraMap E L (p.eval r)) = BL.valuation (algebraMap E L r - θ) ^ n :=
    fun r ↦ by
      have hev : algebraMap E L (p.eval r) = pL.eval (algebraMap E L r) :=
        (Polynomial.eval_map_apply (f := algebraMap E L) r).symm
      rw [hev, Polynomial.Splits.eval_eq_prod_roots_of_monic hpL_splits hpL_mon,
        map_multiset_prod, Multiset.map_map]
      have hmap_eq : R.map (BL.valuation ∘ fun x ↦ algebraMap E L r - x) =
          Multiset.replicate R.card (BL.valuation (algebraMap E L r - θ)) :=
        Multiset.eq_replicate.mpr ⟨by simp, fun y hy ↦ by
          obtain ⟨θ', hθ', rfl⟩ := Multiset.mem_map.mp hy
          exact hval_diff_eq r θ' hθ'⟩
      change (R.map (BL.valuation ∘ fun x ↦ algebraMap E L r - x)).prod = _
      rw [hmap_eq, Multiset.prod_replicate, hR_card]
  let μ : BL.ValueGroup := BL.valuation (θ - θ₁)
  have hμ_pos : 0 < μ :=
    zero_lt_iff.mpr (BL.valuation.ne_zero_iff.mpr (sub_ne_zero.mpr hθ₁_ne_θ.symm))
  let M : BL.ValueGroup := max 1 (BL.valuation θ)
  have hM_ge1 : 1 ≤ M := le_max_left 1 _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  obtain ⟨πB, hπB0, hπB_lt1⟩ := exists_valuation_lt_one hB
  have hπBL_lt1 : BL.valuation (algebraMap E L πB) < 1 :=
    (valuation_algebraMap_lt_one_iff hBL_comap πB).mpr hπB_lt1
  let d_L : L := if 1 ≤ BL.valuation θ then (θ - θ₁) * θ⁻¹ else θ - θ₁
  have hd_L_ne : d_L ≠ 0 := by
    dsimp [d_L]
    split_ifs with h1θ
    · have hθ0 : θ ≠ 0 := fun h0 ↦ by simp [h0] at h1θ
      exact mul_ne_zero (sub_ne_zero.mpr hθ₁_ne_θ.symm) (inv_ne_zero hθ0)
    · exact sub_ne_zero.mpr hθ₁_ne_θ.symm
  have hd_L_val : BL.valuation d_L = μ * M⁻¹ := by
    dsimp [d_L, μ, M]
    split_ifs with h1θ
    · rw [max_eq_right h1θ, map_mul, map_inv₀]
    · rw [max_eq_left (le_of_not_ge h1θ), inv_one, mul_one]
  let z : L :=
    if μ * M⁻¹ ≤ 1 then algebraMap E L πB * d_L ^ n else algebraMap E L πB
  have hz_ne : z ≠ 0 := by
    dsimp [z]
    split_ifs
    · exact mul_ne_zero (by simpa using hπB0) (pow_ne_zero n hd_L_ne)
    · simpa using hπB0
  have hz_lt1 : BL.valuation z < 1 := by
    dsimp [z]
    split_ifs with hle
    · rw [map_mul, map_pow, hd_L_val]
      exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hle)).trans_lt hπBL_lt1
    · exact hπBL_lt1
  have hz_lt_bound : BL.valuation z < (μ * M⁻¹) ^ n := by
    dsimp [z]
    split_ifs with hle
    · rw [map_mul, map_pow, hd_L_val]
      have hpos : 0 < (μ * M⁻¹) ^ n := pow_pos (mul_pos hμ_pos (inv_pos.mpr hM_pos)) n
      exact (mul_lt_iff_lt_one_left hpos).mpr hπBL_lt1
    · exact hπBL_lt1.trans (one_lt_pow₀ (not_le.mp hle) hn_pos.ne')
  have _ : (BL.valueGroupSubgroup E).FiniteIndex := BL.finiteIndex_valueGroupSubgroup
  let e_idx : ℕ := (BL.valueGroupSubgroup E).index
  have he_pos : 0 < e_idx := Subgroup.index_pos
  let uz : BL.ValueGroupˣ := Units.mk0 (BL.valuation z) (BL.valuation.ne_zero_iff.mpr hz_ne)
  obtain ⟨ub₀, hub₀⟩ := pow_index_mem_range_unitMap (A := B) (B := BL) uz
  have hmem_b₀ : uz ^ e_idx ∈ BL.valueGroupSubgroup E := by
    rw [← ValueGroup.range_unitMap_eq_valueGroupSubgroup (A := B) (B := BL)]
    exact ⟨ub₀, hub₀⟩
  obtain ⟨b₀, hb₀_ne, hb₀_val⟩ := BL.mem_valueGroupSubgroup_iff.mp hmem_b₀
  have hb₀L_le_z : BL.valuation (algebraMap E L b₀) ≤ BL.valuation z := by
    have heq : BL.valuation (algebraMap E L b₀) = BL.valuation z ^ e_idx := hb₀_val
    rw [heq]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero he_pos.ne'
    rw [hm, pow_succ']
    exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hz_lt1.le)
  have hb₀L_lt1 : BL.valuation (algebraMap E L b₀) < 1 := hb₀L_le_z.trans_lt hz_lt1
  have hb₀L_lt_bound : BL.valuation (algebraMap E L b₀) < (μ * M⁻¹) ^ n :=
    hb₀L_le_z.trans_lt hz_lt_bound
  let g : E[X] := Polynomial.X ^ n - Polynomial.X ^ (n - 1)
  let q : E[X] := p - g
  have hg_mon : g.Monic := by
    refine (Polynomial.monic_X_pow n).sub_of_left ?_
    rw [Polynomial.degree_X_pow, Polynomial.degree_X_pow]
    exact Nat.cast_lt.mpr (by omega)
  have hq_deg_lt : q.degree < (n : WithBot ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    dsimp only [q, g]
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
    have hmn1 : m ≠ n - 1 := by omega
    rcases eq_or_lt_of_le hm with rfl | hgt
    · have hp_lead : p.coeff n = 1 := hp_mon.coeff_natDegree
      simp [hmn1, hp_lead]
    · have hp0 : p.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
      simp [hp0, hgt.ne', hmn1]
  obtain ⟨πA, hπA0, hπA_lt1⟩ := exists_valuation_lt_one hA
  let clampInv : E → E := fun y ↦ if 1 < A.valuation y then y⁻¹ else 1
  have hclamp_ne : ∀ y : E, clampInv y ≠ 0 := fun y ↦ by
    dsimp [clampInv]
    split_ifs with hy
    · exact inv_ne_zero fun h0 ↦ by simp [h0] at hy
    · exact one_ne_zero
  have hclamp_le1 : ∀ y : E, A.valuation (clampInv y) ≤ 1 := fun y ↦ by
    dsimp [clampInv]
    split_ifs with hy
    · rw [map_inv₀]; exact (inv_le_one₀ (zero_lt_one.trans hy)).mpr hy.le
    · simp
  have hclamp_mul_le1 : ∀ y : E, A.valuation (clampInv y) * A.valuation y ≤ 1 := fun y ↦ by
    dsimp [clampInv]
    split_ifs with hy
    · rw [map_inv₀, inv_mul_cancel₀ (ne_of_gt (zero_lt_one.trans hy))]
    · rw [map_one, one_mul]; exact not_lt.mp hy
  let a₀ : E := πA * clampInv (p.eval 1) * clampInv (q.derivative.eval 1) *
    ∏ i ∈ Finset.range n, clampInv (q.coeff i)
  have ha₀_ne : a₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hπA0 (hclamp_ne _)) (hclamp_ne _))
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hclamp_ne _)
  have hprod_le1 : ∀ s : Finset ℕ, A.valuation (∏ i ∈ s, clampInv (q.coeff i)) ≤ 1 := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s hj ih =>
      rw [Finset.prod_cons, map_mul]
      exact (mul_le_of_le_one_right zero_le ih).trans (hclamp_le1 _)
  have ha₀_mul_lt1_peval : A.valuation a₀ * A.valuation (p.eval 1) < 1 := by
    dsimp [a₀]
    rw [map_mul, map_mul, map_mul]
    let vπ := A.valuation πA
    let vp := A.valuation (clampInv (p.eval 1))
    let vq := A.valuation (clampInv (q.derivative.eval 1))
    let vP := A.valuation (∏ i ∈ Finset.range n, clampInv (q.coeff i))
    let ve := A.valuation (p.eval 1)
    have h1 : vq ≤ 1 := hclamp_le1 _
    have h2 : vP ≤ 1 := hprod_le1 _
    have h3 : vp * ve ≤ 1 := hclamp_mul_le1 _
    have hrearr : vπ * vp * vq * vP * ve = vπ * (vp * ve) * vq * vP := by
      rw [mul_right_comm _ vP ve, mul_right_comm _ vq ve, mul_assoc vπ vp ve]
    change vπ * vp * vq * vP * ve < 1
    rw [hrearr]
    have s1 : vπ * (vp * ve) * vq * vP ≤ vπ * (vp * ve) * vq := mul_le_of_le_one_right zero_le h2
    have s2 : vπ * (vp * ve) * vq ≤ vπ * (vp * ve) := mul_le_of_le_one_right zero_le h1
    have s3 : vπ * (vp * ve) ≤ vπ := mul_le_of_le_one_right zero_le h3
    exact (s1.trans (s2.trans s3)).trans_lt hπA_lt1
  have ha₀_mul_lt1_qderiv : A.valuation a₀ * A.valuation (q.derivative.eval 1) < 1 := by
    dsimp [a₀]
    rw [map_mul, map_mul, map_mul]
    let vπ := A.valuation πA
    let vp := A.valuation (clampInv (p.eval 1))
    let vq := A.valuation (clampInv (q.derivative.eval 1))
    let vP := A.valuation (∏ i ∈ Finset.range n, clampInv (q.coeff i))
    let vd := A.valuation (q.derivative.eval 1)
    have h1 : vp ≤ 1 := hclamp_le1 _
    have h2 : vP ≤ 1 := hprod_le1 _
    have h3 : vq * vd ≤ 1 := hclamp_mul_le1 _
    have hrearr : vπ * vp * vq * vP * vd = vπ * vp * (vq * vd) * vP := by
      rw [mul_right_comm _ vP vd, mul_assoc (vπ * vp) vq vd]
    change vπ * vp * vq * vP * vd < 1
    rw [hrearr]
    have s1 : vπ * vp * (vq * vd) * vP ≤ vπ * vp * (vq * vd) := mul_le_of_le_one_right zero_le h2
    have s2 : vπ * vp * (vq * vd) ≤ vπ * vp := mul_le_of_le_one_right zero_le h3
    have s3 : vπ * vp ≤ vπ := mul_le_of_le_one_right zero_le h1
    exact (s1.trans (s2.trans s3)).trans_lt hπA_lt1
  have ha₀_mul_lt1_coeff : ∀ i ∈ Finset.range n,
      A.valuation a₀ * A.valuation (q.coeff i) < 1 := fun i hi ↦ by
    dsimp [a₀]
    rw [map_mul, map_mul, map_mul, ← Finset.mul_prod_erase _ _ hi, map_mul]
    let vπ := A.valuation πA
    let vp := A.valuation (clampInv (p.eval 1))
    let vq := A.valuation (clampInv (q.derivative.eval 1))
    let vc := A.valuation (clampInv (q.coeff i))
    let vR := A.valuation (∏ j ∈ (Finset.range n).erase i, clampInv (q.coeff j))
    let vci := A.valuation (q.coeff i)
    have h1 : vp ≤ 1 := hclamp_le1 _
    have h2 : vq ≤ 1 := hclamp_le1 _
    have h3 : vR ≤ 1 := hprod_le1 _
    have h4 : vc * vci ≤ 1 := hclamp_mul_le1 _
    have hrearr : vπ * vp * vq * (vc * vR) * vci = vπ * vp * vq * (vc * vci) * vR := by
      rw [← mul_assoc (vπ * vp * vq) vc vR, mul_right_comm _ vR vci,
        mul_assoc (vπ * vp * vq) vc vci]
    change vπ * vp * vq * (vc * vR) * vci < 1
    rw [hrearr]
    have s1 : vπ * vp * vq * (vc * vci) * vR ≤ vπ * vp * vq * (vc * vci) :=
      mul_le_of_le_one_right zero_le h3
    have s2 : vπ * vp * vq * (vc * vci) ≤ vπ * vp * vq := mul_le_of_le_one_right zero_le h4
    have s3 : vπ * vp * vq ≤ vπ * vp := mul_le_of_le_one_right zero_le h2
    have s4 : vπ * vp ≤ vπ := mul_le_of_le_one_right zero_le h1
    exact (s1.trans (s2.trans (s3.trans s4))).trans_lt hπA_lt1
  obtain ⟨t, ht0, htA, htB⟩ := exists_approx_one_zero_of_sup_eq_top hA hB hAB ha₀_ne hb₀_ne
  have htq_mem : ∀ i ∈ Finset.range n, t * q.coeff i ∈ A := fun i hi ↦ by
    rw [← A.valuation_le_one_iff, map_mul]
    exact ((mul_le_mul_left htA.le _).trans_lt (ha₀_mul_lt1_coeff i hi)).le
  let gA : A[X] := Polynomial.X ^ n - Polynomial.X ^ (n - 1)
  let hA_poly : A[X] := gA + ∑ i : Fin n,
    Polynomial.C ⟨t * q.coeff i, htq_mem i (Finset.mem_range.mpr i.2)⟩ * Polynomial.X ^ (i : ℕ)
  have hhA_simp : hA_poly = gA + ∑ i : Fin n,
      Polynomial.C ⟨t * q.coeff i, htq_mem i (Finset.mem_range.mpr i.2)⟩ *
        Polynomial.X ^ (i : ℕ) := rfl
  have hhA_map : hA_poly.map A.subtype = g + Polynomial.C t * q := by
    rw [hhA_simp, Polynomial.map_add, Polynomial.map_sum]
    have hg_map : gA.map A.subtype = g := by simp [gA, g]
    rw [hg_map]
    congr 1
    ext k
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      A.coe_subtype, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hk : k < n
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · rintro ⟨j, hj⟩ _ hjk
        have hne : k ≠ j := fun h ↦ hjk (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero fun i _ ↦ by
        have hjk : k ≠ (i : ℕ) := ne_of_gt (lt_of_lt_of_le i.2 (not_lt.mp hk))
        simp [hjk]]
      have hqk0 : q.coeff k = 0 := Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hq_deg_lt (Nat.cast_le.mpr (not_lt.mp hk)))
      rw [hqk0, mul_zero]
  have hhA_mon : hA_poly.Monic := by
    rw [hhA_simp]
    have hgA_mon : gA.Monic := by
      refine (Polynomial.monic_X_pow n).sub_of_left ?_
      rw [Polynomial.degree_X_pow, Polynomial.degree_X_pow]
      exact Nat.cast_lt.mpr (by omega)
    refine hgA_mon.add_of_left ?_
    have hgA_deg : gA.degree = (n : WithBot ℕ) := by
      dsimp [gA]
      rw [Polynomial.degree_sub_eq_left_of_degree_lt]
      · exact Polynomial.degree_X_pow n
      · rw [Polynomial.degree_X_pow, Polynomial.degree_X_pow]
        exact Nat.cast_lt.mpr (by omega)
    rw [hgA_deg, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hmj : m ≠ (j : ℕ) := ne_of_gt (lt_of_lt_of_le j.2 hm)
    simp [hmj]
  have hg_eval1 : g.eval 1 = 0 := by simp [g]
  have hg_deriv_eval1 : g.derivative.eval 1 = 1 := by
    dsimp [g]
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X_pow,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, one_pow, mul_one, mul_one]
    have hn1 : ((n - 1 : ℕ) : E) = (n : E) - 1 := Nat.cast_pred hn_pos
    rw [hn1]
    ring
  have hhA_eval1_mem : hA_poly.eval 1 ∈ maximalIdeal A := by
    rw [A.valuation_lt_one_iff]
    have hev : ((hA_poly.eval 1 : A) : E) = t * p.eval 1 := by
      have h1 := Polynomial.eval_map_apply (f := A.subtype) (1 : A) (p := hA_poly)
      rw [hhA_map, A.coe_subtype, OneMemClass.coe_one, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, hg_eval1, zero_add] at h1
      have hpq1 : q.eval 1 = p.eval 1 := by simp [q, hg_eval1]
      rw [hpq1] at h1
      exact h1.symm
    rw [hev, map_mul]
    exact (mul_le_mul_left htA.le _).trans_lt ha₀_mul_lt1_peval
  have hhA_deriv1_unit : IsUnit (hA_poly.derivative.eval 1) := by
    rw [A.valuation_eq_one_iff]
    have hdv : ((hA_poly.derivative.eval 1 : A) : E) = 1 + t * q.derivative.eval 1 := by
      have h1 := Polynomial.eval_map_apply (f := A.subtype) (1 : A) (p := hA_poly.derivative)
      rw [← Polynomial.derivative_map, hhA_map, Polynomial.derivative_add,
        Polynomial.derivative_C_mul, A.coe_subtype, OneMemClass.coe_one, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, hg_deriv_eval1] at h1
      exact h1.symm
    have hlt1 : A.valuation (t * q.derivative.eval 1) < 1 := by
      rw [map_mul]
      exact (mul_le_mul_left htA.le _).trans_lt ha₀_mul_lt1_qderiv
    rw [hdv, A.valuation.map_add_eq_of_lt_left (by simpa using hlt1), map_one]
  obtain ⟨rA, hrA_root, _⟩ := HenselianLocalRing.is_henselian hA_poly hhA_mon 1
    hhA_eval1_mem hhA_deriv1_unit
  let r : E := rA.1
  have hr_eq0 : (g + Polynomial.C t * q).eval r = 0 := by
    have h1 := Polynomial.eval_map_apply (f := A.subtype) rA (p := hA_poly)
    rw [hhA_map] at h1
    exact h1.trans (by rw [hrA_root, map_zero])
  have hlin : (1 - t) * g.eval r + t * p.eval r = 0 := by
    have h1 : (g + Polynomial.C t * (p - g)).eval r = (1 - t) * g.eval r + t * p.eval r := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub]
      ring
    exact h1.symm.trans hr_eq0
  have ht_peval : t * p.eval r = -(1 - t) * g.eval r := by linear_combination hlin
  have ht1B_lt : BL.valuation (algebraMap E L (1 - t)) <
      BL.valuation (algebraMap E L b₀) := by
    by_cases h1t0 : 1 - t = 0
    · rw [h1t0, map_zero]
      exact zero_lt_iff.mpr (BL.valuation.ne_zero_iff.mpr (by simpa using hb₀_ne))
    · have hvb₀_ne : B.valuation b₀ ≠ 0 := B.valuation.ne_zero_iff.mpr hb₀_ne
      have hvb₀L_ne : BL.valuation (algebraMap E L b₀) ≠ 0 :=
        BL.valuation.ne_zero_iff.mpr (by simpa using hb₀_ne)
      have hquo_lt1 : B.valuation ((1 - t) * b₀⁻¹) < 1 := by
        rw [map_mul, map_inv₀]
        have hm := mul_lt_mul_of_pos_right htB (inv_pos.mpr (zero_lt_iff.mpr hvb₀_ne))
        rwa [mul_inv_cancel₀ hvb₀_ne] at hm
      have hquoL_lt1 : BL.valuation (algebraMap E L ((1 - t) * b₀⁻¹)) < 1 :=
        (valuation_algebraMap_lt_one_iff hBL_comap _).mpr hquo_lt1
      rw [map_mul, map_mul, map_inv₀, map_inv₀] at hquoL_lt1
      have hm := mul_lt_mul_of_pos_right hquoL_lt1 (zero_lt_iff.mpr hvb₀L_ne)
      rwa [mul_assoc, inv_mul_cancel₀ hvb₀L_ne, mul_one, one_mul] at hm
  have ht1B_lt1 : BL.valuation (algebraMap E L (1 - t)) < 1 := ht1B_lt.trans hb₀L_lt1
  have htB_eq1 : BL.valuation (algebraMap E L t) = 1 := by
    have h1 : algebraMap E L t = 1 + -algebraMap E L (1 - t) := by rw [map_sub, map_one]; ring
    have hneg : BL.valuation (-algebraMap E L (1 - t)) < BL.valuation 1 := by
      rw [Valuation.map_neg, map_one]; exact ht1B_lt1
    rw [h1, BL.valuation.map_add_eq_of_lt_left hneg, map_one]
  have hp_val_eq : BL.valuation (algebraMap E L (p.eval r)) =
      BL.valuation (algebraMap E L (1 - t)) * BL.valuation (algebraMap E L (g.eval r)) := by
    have hmap := congrArg (fun x ↦ BL.valuation (algebraMap E L x)) ht_peval
    rw [map_mul, map_mul, map_mul, map_mul, map_neg, Valuation.map_neg, htB_eq1, one_mul] at hmap
    exact hmap
  by_cases hrM : M < BL.valuation (algebraMap E L r)
  · have hr_gt1 : 1 < BL.valuation (algebraMap E L r) := hM_ge1.trans_lt hrM
    have hr_gt_θ : BL.valuation θ < BL.valuation (algebraMap E L r) :=
      (le_max_right 1 (BL.valuation θ)).trans_lt hrM
    have hp_rn : BL.valuation (algebraMap E L (p.eval r)) =
        BL.valuation (algebraMap E L r) ^ n := by
      rw [hval_eval r, sub_eq_add_neg,
        BL.valuation.map_add_eq_of_lt_left (by simpa [Valuation.map_neg] using hr_gt_θ)]
    have hg_rn : BL.valuation (algebraMap E L (g.eval r)) =
        BL.valuation (algebraMap E L r) ^ n := by
      have hg_ev : algebraMap E L (g.eval r) =
          (algebraMap E L r) ^ (n - 1) * (algebraMap E L r - 1) := by
        dsimp [g]
        rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_pow,
          Polynomial.eval_X, map_sub, map_pow, map_pow, mul_sub, mul_one, ← pow_succ]
        have hn1 : n - 1 + 1 = n := by omega
        rw [hn1]
      rw [hg_ev, map_mul, map_pow, sub_eq_add_neg,
        BL.valuation.map_add_eq_of_lt_left (by simpa [Valuation.map_neg] using hr_gt1), ← pow_succ]
      have hn1 : n - 1 + 1 = n := by omega
      rw [hn1]
    rw [hp_rn, hg_rn] at hp_val_eq
    have hrn_pos : 0 < BL.valuation (algebraMap E L r) ^ n :=
      pow_pos (zero_lt_one.trans hr_gt1) n
    have hlt_self : BL.valuation (algebraMap E L r) ^ n <
        BL.valuation (algebraMap E L r) ^ n := by
      conv_lhs => rw [hp_val_eq]
      exact (mul_lt_iff_lt_one_left hrn_pos).mpr ht1B_lt1
    exact lt_irrefl _ hlt_self
  · push Not at hrM
    have hg_le_Mn : BL.valuation (algebraMap E L (g.eval r)) ≤ M ^ n := by
      dsimp [g]
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_pow,
        Polynomial.eval_X, map_sub, sub_eq_add_neg]
      refine (BL.valuation.map_add _ _).trans ?_
      refine max_le ?_ ?_
      · rw [map_pow, map_pow]; exact pow_le_pow_left' hrM n
      · rw [Valuation.map_neg, map_pow, map_pow]
        exact (pow_le_pow_left' hrM (n - 1)).trans (pow_le_pow_right' hM_ge1 (Nat.sub_le n 1))
    have hp_lt_μn : BL.valuation (algebraMap E L (p.eval r)) < μ ^ n := by
      rw [hp_val_eq]
      have h1 : BL.valuation (algebraMap E L (1 - t)) *
          BL.valuation (algebraMap E L (g.eval r)) ≤
          BL.valuation (algebraMap E L (1 - t)) * M ^ n :=
        mul_le_mul_right hg_le_Mn _
      have h2 : BL.valuation (algebraMap E L (1 - t)) * M ^ n < (μ * M⁻¹) ^ n * M ^ n :=
        mul_lt_mul_of_pos_right (ht1B_lt.trans hb₀L_lt_bound) (pow_pos hM_pos n)
      have h3 : (μ * M⁻¹) ^ n * M ^ n = μ ^ n := by
        rw [mul_pow, mul_assoc, ← mul_pow, inv_mul_cancel₀ hM_pos.ne', one_pow, mul_one]
      exact (h1.trans_lt h2).trans_eq h3
    rw [hval_eval r] at hp_lt_μn
    have hrθ_lt_μ : BL.valuation (algebraMap E L r - θ) < μ := by
      by_cases h0 : algebraMap E L r - θ = 0
      · rw [h0, map_zero]; exact hμ_pos
      · let u1 : BL.ValueGroupˣ := Units.mk0 (BL.valuation (algebraMap E L r - θ))
          (BL.valuation.ne_zero_iff.mpr h0)
        let u2 : BL.ValueGroupˣ := Units.mk0 μ (ne_of_gt hμ_pos)
        have hlt_u : u1 ^ n < u2 ^ n := hp_lt_μn
        have hlt_u' : u1 < u2 := not_le.mp fun hge ↦
          not_le_of_gt hlt_u ((pow_le_pow_iff_le_of_pos hn_pos).mpr hge)
        exact hlt_u'
    have hrθ₁_lt_μ : BL.valuation (algebraMap E L r - θ₁) < μ := by
      rw [hval_diff_eq r θ₁ hθ₁R]
      exact hrθ_lt_μ
    have htri : μ ≤ max (BL.valuation (algebraMap E L r - θ₁))
        (BL.valuation (algebraMap E L r - θ)) := by
      have hsub : θ - θ₁ = (algebraMap E L r - θ₁) + -(algebraMap E L r - θ) := by ring
      dsimp [μ]
      rw [hsub]
      refine (BL.valuation.map_add _ _).trans_eq ?_
      rw [Valuation.map_neg]
    exact lt_irrefl μ (htri.trans_lt (max_lt hrθ₁_lt_μ hrθ_lt_μ))

end SeparablyClosed

/-! ### 3. Engler–Prestel Theorem 4.4.2 and Sharpness Witness -/

section Comparability

/-- **Engler–Prestel Theorem 4.4.2.** Let `A` and `B` be Henselian valuation subrings of a field
`K`. If `ResidueField A` is not separably closed, then `A` and `B` are comparable
(`A ≤ B ∨ B ≤ A`). -/
theorem comparable_of_henselian_of_not_isSepClosed_residueField {K : Type u} [Field K]
    (A B : ValuationSubring K) [HenselianLocalRing A] [HenselianLocalRing B]
    (hres : ¬ IsSepClosed (ResidueField A)) : A ≤ B ∨ B ≤ A := by
  by_contra hinc
  push Not at hinc
  obtain ⟨hnotAB, hnotBA⟩ := hinc
  let W : ValuationSubring K := A ⊔ B
  have hAW : A ≤ W := le_sup_left
  have hBW : B ≤ W := le_sup_right
  have hA_ne_W : A ≠ W := fun heq ↦ hnotBA (heq ▸ hBW)
  have hB_ne_W : B ≠ W := fun heq ↦ hnotAB (heq ▸ hAW)
  let Abar : ValuationSubring (ResidueField W) := W.mapResidue A hAW
  let Bbar : ValuationSubring (ResidueField W) := W.mapResidue B hBW
  have hW_Abar : W.comapResidue Abar = A := W.comapResidue_mapResidue A hAW
  have hW_Bbar : W.comapResidue Bbar = B := W.comapResidue_mapResidue B hBW
  have _ : HenselianLocalRing Abar :=
    ((henselianLocalRing_comapResidue_iff W Abar).mp (hW_Abar.symm ▸ inferInstance)).2
  have _ : HenselianLocalRing Bbar :=
    ((henselianLocalRing_comapResidue_iff W Bbar).mp (hW_Bbar.symm ▸ inferInstance)).2
  have hAbar_ne_top : Abar ≠ ⊤ := by
    intro htop
    apply hA_ne_W
    rw [← hW_Abar, htop]
    ext x
    rw [mem_comapResidue_iff]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, mem_top _⟩⟩
  have hBbar_ne_top : Bbar ≠ ⊤ := by
    intro htop
    apply hB_ne_W
    rw [← hW_Bbar, htop]
    ext x
    rw [mem_comapResidue_iff]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, mem_top _⟩⟩
  have hsup_top : Abar ⊔ Bbar = ⊤ := by
    let U := Abar ⊔ Bbar
    let W' := W.comapResidue U
    have hAW' : A ≤ W' := by
      rw [← hW_Abar]
      intro x hx
      rw [mem_comapResidue_iff] at hx ⊢
      exact ⟨hx.1, (le_sup_left : Abar ≤ U) hx.2⟩
    have hBW' : B ≤ W' := by
      rw [← hW_Bbar]
      intro x hx
      rw [mem_comapResidue_iff] at hx ⊢
      exact ⟨hx.1, (le_sup_right : Bbar ≤ U) hx.2⟩
    have hWW' : W ≤ W' := sup_le hAW' hBW'
    have hW'_eq : W' = W := le_antisymm (W.comapResidue_le U) hWW'
    have hmap_U : W.mapResidue W' (W.comapResidue_le U) = U := W.mapResidue_comapResidue U
    change U = ⊤
    rw [← hmap_U]
    ext r
    rw [mem_mapResidue_iff]
    refine ⟨fun _ ↦ mem_top r, fun _ ↦ ?_⟩
    obtain ⟨w, rfl⟩ := residue_surjective r
    have hwW' : (w : K) ∈ W' := hW'_eq.symm ▸ w.2
    exact ⟨w, rfl, hwW'⟩
  have _ : IsSepClosed (ResidueField W) :=
    isSepClosed_of_henselian_sup_eq_top hAbar_ne_top hBbar_ne_top hsup_top
  have _ : IsSepClosed (ResidueField Abar) := isSepClosed_residueField_of_isSepClosed Abar
  let eA : A ≃+* W.comapResidue Abar :=
    RingEquiv.subringCongr (congrArg ValuationSubring.toSubring hW_Abar.symm)
  let eRes : ResidueField A ≃+* ResidueField Abar :=
    (ResidueField.mapEquiv eA).trans (W.residueFieldComapResidueEquiv Abar)
  have hsepA : IsSepClosed (ResidueField A) := by
    refine IsSepClosed.of_exists_root (ResidueField A) fun g hg_mon hg_irr hg_sep ↦ ?_
    let g' : (ResidueField Abar)[X] := g.map eRes.toRingHom
    have hg'_mon : g'.Monic := hg_mon.map eRes.toRingHom
    have hg'_sep : g'.Separable := hg_sep.map
    have hdeg_pos : 0 < g'.natDegree := by
      rw [hg_mon.natDegree_map]
      exact Polynomial.natDegree_pos_iff_degree_pos.mpr
        (Polynomial.degree_pos_of_irreducible hg_irr)
    have hg'_deg_ne : g'.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hg'_mon.ne_zero]
      exact ne_of_gt (Nat.cast_pos.mpr hdeg_pos)
    obtain ⟨y, hy⟩ := IsSepClosed.exists_root g' hg'_deg_ne hg'_sep
    refine ⟨eRes.symm y, ?_⟩
    have hev2 : g'.eval y = eRes (g.eval (eRes.symm y)) := by
      have h := Polynomial.eval_map_apply (f := eRes.toRingHom) (eRes.symm y) (p := g)
      simpa [g', eRes.apply_symm_apply] using h
    exact eRes.injective (by rw [← hev2, hy, map_zero])
  exact hres hsepA

/-- **Engler–Prestel Corollary 4.4.3.** If `A` and `B` are two incomparable nontrivial Henselian
valuation subrings of a field `K`, then either `A ⊔ B = ⊤` and `K` is separably closed, or
`W = A ⊔ B` is a nontrivial Henselian coarsening (`A < W`, `B < W`, `W ≠ ⊤`) with separably closed
residue field `ResidueField W`. -/
theorem isSepClosed_or_exists_henselian_coarsening_isSepClosed {K : Type u} [Field K]
    {A B : ValuationSubring K} [HenselianLocalRing A] [HenselianLocalRing B]
    (hA : A ≠ ⊤) (hB : B ≠ ⊤) (hinc : ¬ (A ≤ B ∨ B ≤ A)) :
    (A ⊔ B = ⊤ ∧ IsSepClosed K) ∨
      ∃ W : ValuationSubring K,
        W = A ⊔ B ∧ A < W ∧ B < W ∧ W ≠ ⊤ ∧ HenselianLocalRing W ∧
          IsSepClosed (ResidueField W) := by
  push Not at hinc
  obtain ⟨hnotAB, hnotBA⟩ := hinc
  let W : ValuationSubring K := A ⊔ B
  by_cases hW : W = ⊤
  · exact Or.inl ⟨hW, isSepClosed_of_henselian_sup_eq_top hA hB hW⟩
  · right
    have hAW : A ≤ W := le_sup_left
    have hBW : B ≤ W := le_sup_right
    have hA_ne_W : A ≠ W := fun heq ↦ hnotBA (heq ▸ hBW)
    have hB_ne_W : B ≠ W := fun heq ↦ hnotAB (heq ▸ hAW)
    let Abar : ValuationSubring (ResidueField W) := W.mapResidue A hAW
    let Bbar : ValuationSubring (ResidueField W) := W.mapResidue B hBW
    have hW_Abar : W.comapResidue Abar = A := W.comapResidue_mapResidue A hAW
    have hW_Bbar : W.comapResidue Bbar = B := W.comapResidue_mapResidue B hBW
    have _ : HenselianLocalRing Abar :=
      ((henselianLocalRing_comapResidue_iff W Abar).mp (hW_Abar.symm ▸ inferInstance)).2
    have _ : HenselianLocalRing Bbar :=
      ((henselianLocalRing_comapResidue_iff W Bbar).mp (hW_Bbar.symm ▸ inferInstance)).2
    have hHensW : HenselianLocalRing W :=
      ((henselianLocalRing_comapResidue_iff W Abar).mp (hW_Abar.symm ▸ inferInstance)).1
    have hAbar_ne_top : Abar ≠ ⊤ := fun htop ↦ hA_ne_W <| by
      rw [← hW_Abar, htop]; ext x; rw [mem_comapResidue_iff]
      exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, mem_top _⟩⟩
    have hBbar_ne_top : Bbar ≠ ⊤ := fun htop ↦ hB_ne_W <| by
      rw [← hW_Bbar, htop]; ext x; rw [mem_comapResidue_iff]
      exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, mem_top _⟩⟩
    have hsup_top : Abar ⊔ Bbar = ⊤ := by
      let U := Abar ⊔ Bbar
      let W' := W.comapResidue U
      have hAW' : A ≤ W' := by
        rw [← hW_Abar]; intro x hx; rw [mem_comapResidue_iff] at hx ⊢
        exact ⟨hx.1, (le_sup_left : Abar ≤ U) hx.2⟩
      have hBW' : B ≤ W' := by
        rw [← hW_Bbar]; intro x hx; rw [mem_comapResidue_iff] at hx ⊢
        exact ⟨hx.1, (le_sup_right : Bbar ≤ U) hx.2⟩
      have hW'_eq : W' = W := le_antisymm (W.comapResidue_le U) (sup_le hAW' hBW')
      change U = ⊤
      rw [← W.mapResidue_comapResidue U]
      ext r; rw [mem_mapResidue_iff]
      refine ⟨fun _ ↦ mem_top r, fun _ ↦ ?_⟩
      obtain ⟨w, rfl⟩ := residue_surjective r
      have hwW' : (w : K) ∈ W' := hW'_eq.symm ▸ w.2
      exact ⟨w, rfl, hwW'⟩
    exact ⟨W, rfl, lt_of_le_of_ne hAW hA_ne_W, lt_of_le_of_ne hBW hB_ne_W, hW, hHensW,
      isSepClosed_of_henselian_sup_eq_top hAbar_ne_top hBbar_ne_top hsup_top⟩

/-- Concrete sharpness witness on `ℚ`: the `2`-adic and `3`-adic valuation subrings of `ℚ` have
non-separably-closed residue field (`X^2 + X + 1` has no root over `𝔽_2`), yet are incomparable
(`¬ (A ≤ B ∨ B ≤ A)`), showing that `HenselianLocalRing` cannot be omitted from
`comparable_of_henselian_of_not_isSepClosed_residueField`. -/
theorem exists_incomparable_non_henselian_rat :
    ∃ A B : ValuationSubring ℚ,
      A ≠ ⊤ ∧ B ≠ ⊤ ∧ ¬ IsSepClosed (ResidueField A) ∧ ¬ (A ≤ B ∨ B ≤ A) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let A : ValuationSubring ℚ :=
    (PerfectoidField.valuationSubring ℚ_[2]).comap (algebraMap ℚ ℚ_[2])
  let B : ValuationSubring ℚ :=
    (PerfectoidField.valuationSubring ℚ_[3]).comap (algebraMap ℚ ℚ_[3])
  have hmemA : ∀ q : ℚ, q ∈ A ↔ ‖(q : ℚ_[2])‖ ≤ 1 := fun q ↦ by
    simp [A, PerfectoidField.mem_valuationSubring_iff]
  have hmemB : ∀ q : ℚ, q ∈ B ↔ ‖(q : ℚ_[3])‖ ≤ 1 := fun q ↦ by
    simp [B, PerfectoidField.mem_valuationSubring_iff]
  have h2_norm2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
    simpa using (Padic.norm_p (p := 2))
  have h3_norm3 : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
    simpa using (Padic.norm_p (p := 3))
  have h3_norm2 : ‖(3 : ℚ_[2])‖ = 1 := by
    have h1 : (3 : ℚ_[2]) = 1 + 2 := by norm_num
    rw [h1]
    have hle : ‖(1 : ℚ_[2]) + 2‖ ≤ max ‖(1 : ℚ_[2])‖ ‖(2 : ℚ_[2])‖ :=
      IsUltrametricDist.norm_add_le_max 1 2
    have hge : ‖(1 : ℚ_[2])‖ ≤ max ‖(1 : ℚ_[2]) + 2‖ ‖(-2 : ℚ_[2])‖ := by
      simpa using IsUltrametricDist.norm_add_le_max ((1 : ℚ_[2]) + 2) (-2)
    rw [norm_one, h2_norm2] at hle
    rw [norm_neg, norm_one, h2_norm2] at hge
    refine le_antisymm (hle.trans (max_le le_rfl (by norm_num))) ?_
    exact not_lt.mp fun hlt ↦ not_lt_of_ge hge (max_lt hlt (by norm_num))
  have h2_norm3 : ‖(2 : ℚ_[3])‖ = 1 := by
    have hle : ‖(3 : ℚ_[3]) + (-1)‖ ≤ max ‖(3 : ℚ_[3])‖ ‖(-1 : ℚ_[3])‖ :=
      IsUltrametricDist.norm_add_le_max 3 (-1)
    have hge : ‖(-1 : ℚ_[3])‖ ≤ max ‖(3 : ℚ_[3]) + (-1)‖ ‖(-3 : ℚ_[3])‖ := by
      simpa using IsUltrametricDist.norm_add_le_max ((3 : ℚ_[3]) + (-1)) (-3)
    have hsub : (3 : ℚ_[3]) + (-1) = 2 := by norm_num
    rw [hsub, norm_neg, norm_one, h3_norm3] at hle
    rw [hsub, norm_neg, norm_neg, norm_one, h3_norm3] at hge
    refine le_antisymm (hle.trans (max_le (by norm_num) le_rfl)) ?_
    exact not_lt.mp fun hlt ↦ not_lt_of_ge hge (max_lt hlt (by norm_num))
  have hhalf_not_A : (2⁻¹ : ℚ) ∉ A := by
    rw [hmemA]; push_cast; rw [norm_inv, h2_norm2]; norm_num
  have hhalf_B : (2⁻¹ : ℚ) ∈ B := by
    rw [hmemB]; push_cast; rw [norm_inv, h2_norm3]; norm_num
  have hthird_A : (3⁻¹ : ℚ) ∈ A := by
    rw [hmemA]; push_cast; rw [norm_inv, h3_norm2]; norm_num
  have hthird_not_B : (3⁻¹ : ℚ) ∉ B := by
    rw [hmemB]; push_cast; rw [norm_inv, h3_norm3]; norm_num
  have hA_ne : A ≠ ⊤ := fun htop ↦ hhalf_not_A (htop ▸ mem_top _)
  have hB_ne : B ≠ ⊤ := fun htop ↦ hthird_not_B (htop ▸ mem_top _)
  have hinc : ¬ (A ≤ B ∨ B ≤ A) := by
    rintro (hAB | hBA)
    · exact hthird_not_B (hAB hthird_A)
    · exact hhalf_not_A (hBA hhalf_B)
  have hres2_zero : residue A 2 = 0 := by
    rw [residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal]
    intro hu
    obtain ⟨u, hu⟩ := hu
    let uinv : A := (u⁻¹ : Aˣ)
    have hmulA : (2 : A) * uinv = 1 := hu ▸ u.mul_inv
    have hmul : (2 : ℚ) * uinv.1 = 1 := by
      have h := congrArg Subtype.val hmulA
      push_cast at h
      exact h
    have hu_inv : uinv.1 = 2⁻¹ :=
      mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) (hmul.trans (mul_inv_cancel₀ (by norm_num)).symm)
    exact hhalf_not_A (hu_inv ▸ uinv.2)
  have hres_int : ∀ z : ℤ, residue A z = 0 ∨ residue A z = 1 := fun z ↦ by
    have hz_eq : z = 2 * (z / 2) + z % 2 := by omega
    have hmod : z % 2 = 0 ∨ z % 2 = 1 := Int.emod_two_eq_zero_or_one z
    have hmap : residue A z = residue A 2 * residue A (z / 2 : ℤ) + residue A (z % 2 : ℤ) := by
      conv_lhs => rw [hz_eq]
      push_cast
      rfl
    rcases hmod with h0 | h1
    · left; rw [hmap, hres2_zero, zero_mul, zero_add, h0, Int.cast_zero, map_zero]
    · right; rw [hmap, hres2_zero, zero_mul, zero_add, h1, Int.cast_one, map_one]
  have hint_norm : ∀ z : ℤ, ‖(z : ℚ_[2])‖ ≤ 1 := fun z ↦
    (hmemA z).mp (intCast_mem A.toSubring z)
  have hodd_norm : ∀ z : ℤ, z % 2 = 1 → ‖(z : ℚ_[2])‖ = 1 := fun z hmod ↦ by
    have hz_eq : (z : ℚ_[2]) = 1 + 2 * ((z / 2 : ℤ) : ℚ_[2]) := by
      have h : z = 2 * (z / 2) + 1 := by omega
      have hcast := congrArg (Int.cast (R := ℚ_[2])) h
      push_cast at hcast
      exact hcast.trans (add_comm _ _)
    have h2k_le : ‖(2 : ℚ_[2]) * ((z / 2 : ℤ) : ℚ_[2])‖ ≤ 2⁻¹ := by
      rw [norm_mul, h2_norm2]
      exact (mul_le_of_le_one_right (by norm_num) (hint_norm (z / 2)))
    have hge : ‖(1 : ℚ_[2])‖ ≤
        max ‖(1 : ℚ_[2]) + 2 * ((z / 2 : ℤ) : ℚ_[2])‖ ‖-(2 * ((z / 2 : ℤ) : ℚ_[2]))‖ := by
      simpa using IsUltrametricDist.norm_add_le_max
        ((1 : ℚ_[2]) + 2 * ((z / 2 : ℤ) : ℚ_[2])) (-(2 * ((z / 2 : ℤ) : ℚ_[2])))
    rw [norm_one, norm_neg, ← hz_eq] at hge
    refine le_antisymm (hint_norm z) ?_
    exact not_lt.mp fun hlt ↦ not_lt_of_ge hge (max_lt hlt (h2k_le.trans_lt (by norm_num)))
  have hres_two : ∀ r : ResidueField A, r = 0 ∨ r = 1 := fun r ↦ by
    obtain ⟨a, rfl⟩ := residue_surjective r
    let q : ℚ := a.1
    have hq_norm : ‖(q : ℚ_[2])‖ ≤ 1 := (hmemA q).mp a.2
    have hq_eq : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    have hden_odd : (q.den : ℤ) % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one (q.den : ℤ) with h0 | h1
      · exfalso
        have hdvd2 : 2 ∣ q.den := Int.dvd_iff_emod_eq_zero.mpr h0 |> Int.ofNat_dvd.mp
        have hnot_num : ¬ 2 ∣ q.num.natAbs := fun hdn ↦
          Nat.not_coprime_of_dvd_of_dvd (by omega : 1 < 2) hdn hdvd2 q.reduced
        have hnum_odd : q.num % 2 = 1 := by
          rcases Int.emod_two_eq_zero_or_one q.num with hm0 | hm1
          · exfalso
            have hd : (2 : ℤ) ∣ q.num := Int.dvd_iff_emod_eq_zero.mpr hm0
            exact hnot_num (Int.natAbs_dvd_natAbs.mpr hd)
          · exact hm1
        have hnum_norm : ‖(q.num : ℚ_[2])‖ = 1 := hodd_norm q.num hnum_odd
        obtain ⟨k, hk⟩ := hdvd2
        have hden_norm : ‖(q.den : ℚ_[2])‖ ≤ 2⁻¹ := by
          rw [hk, Nat.cast_mul, Nat.cast_ofNat, norm_mul, h2_norm2]
          exact mul_le_of_le_one_right (by norm_num) (hint_norm k)
        have hprod_norm : ‖(q : ℚ_[2]) * (q.den : ℚ_[2])‖ ≤ 2⁻¹ := by
          rw [norm_mul]
          exact (mul_le_mul hq_norm hden_norm (norm_nonneg _) zero_le_one).trans (by norm_num)
        have hcast_eq : (q : ℚ_[2]) * (q.den : ℚ_[2]) = (q.num : ℚ_[2]) := by exact_mod_cast hq_eq
        rw [hcast_eq, hnum_norm] at hprod_norm
        linarith
      · exact h1
    have ha_eq : a * (q.den : A) = (q.num : A) := Subtype.ext <| by
      change q * (q.den : ℚ) = (q.num : ℚ)
      exact hq_eq
    have hden_res1 : residue A (q.den : A) = 1 := by
      let m : ℤ := (q.den : ℤ) / 2
      have hex : (q.den : ℤ) = 2 * m + 1 := by dsimp [m]; omega
      have hcast : (q.den : A) = 2 * (m : A) + 1 := by
        apply Subtype.ext
        have hc := congrArg (Int.cast (R := ℚ)) hex
        push_cast at hc ⊢
        exact hc
      rw [hcast, map_add, map_mul, hres2_zero, zero_mul, zero_add, map_one]
    have hres_a : residue A a = residue A (q.num : A) := by
      calc
        residue A a = residue A a * 1 := (mul_one _).symm
        _ = residue A a * residue A (q.den : A) := by rw [hden_res1]
        _ = residue A (a * (q.den : A)) := (map_mul _ _ _).symm
        _ = residue A (q.num : A) := by rw [ha_eq]
    rw [hres_a]
    exact hres_int q.num
  have hnot_sep : ¬ IsSepClosed (ResidueField A) := by
    intro hsep
    let k := ResidueField A
    have htwo0 : (2 : k) = 0 := by
      change residue A 2 = 0
      exact hres2_zero
    let f : k[X] := Polynomial.X ^ 2 + Polynomial.X + 1
    have hf_mon : f.Monic := by
      have hdeg1 : (Polynomial.X + 1 : k[X]).degree < (Polynomial.X ^ 2 : k[X]).degree := by
        rw [Polynomial.degree_X_pow]
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
        · rw [Polynomial.degree_X]; decide
        · rw [Polynomial.degree_one]; decide
      simpa [f, add_assoc] using (Polynomial.monic_X_pow 2).add_of_left hdeg1
    have hf_deriv : f.derivative = 1 := by
      dsimp [f]
      rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_X_pow,
        Polynomial.derivative_X, Polynomial.derivative_one, add_zero]
      have hc : (Polynomial.C (2 : k)) = 0 := by rw [htwo0, map_zero]
      simp [hc]
    have hf_sep : f.Separable := ⟨0, 1, by rw [hf_deriv]; ring⟩
    have hf_deg_ne : f.degree ≠ 0 := by
      have hdeg1 : (Polynomial.X + 1 : k[X]).degree < (Polynomial.X ^ 2 : k[X]).degree := by
        rw [Polynomial.degree_X_pow]
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
        · rw [Polynomial.degree_X]; decide
        · rw [Polynomial.degree_one]; decide
      have hf2 : f.degree = 2 := by
        dsimp [f]; rw [add_assoc, Polynomial.degree_add_eq_left_of_degree_lt hdeg1,
          Polynomial.degree_X_pow]; rfl
      rw [hf2]; decide
    obtain ⟨r, hr⟩ := IsSepClosed.exists_root f hf_deg_ne hf_sep
    rw [Polynomial.IsRoot.def] at hr
    rcases hres_two r with rfl | rfl
    · simp [f] at hr
    · have h11 : (1 : k) + 1 = 0 := by
        have h12 : (1 : k) + 1 = 2 := by ring
        rw [h12, htwo0]
      have hev : f.eval 1 = (1 + 1) + 1 := by dsimp [f]; simp
      rw [hev, h11, zero_add] at hr
      exact one_ne_zero hr
  exact ⟨A, B, hA_ne, hB_ne, hnot_sep, hinc⟩

end Comparability

end ValuationSubring
