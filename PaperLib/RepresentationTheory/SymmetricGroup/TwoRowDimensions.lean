module

public import PaperLib.Combinatorics.Young.DominanceKostka
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
public import TauCeti.Combinatorics.Young.HookLength.Basic
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.YoungRule
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import PaperLib.Combinatorics.SymmetricFunction.HookContent
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength
import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose

/-!
# Two-Row Symmetric Group Permutation Characters, Hook Lengths, and Schur Dimensions

This module establishes the subset-stabilizer character formula for the two-row permutation
modules $M^{(n-r, r)}$ and exact dimension, hook-length, and Schur specialization formulas for
two-row shapes $(n - h, h)$ and two-column shapes $(2^h, 1^{n-2h})$ under standard Lean axioms:

1. **Subset transport cardinality (`Equiv.Perm.card_filter_map_eq`)**: counts permutations of
   `Fin m` mapping one subset `A` to another subset `B`.
2. **Two-row permutation character (`Nat.Partition.char_permutationModule_twoRow`,
   `Nat.Partition.card_fixed_subsets_eq_sum_spechtChar_twoRow`)**: identifies the character of
   $M^{(n-r, r)}$ with fixed $r$-subsets and expands it as $\sum_{j=0}^r \chi^{(n-j, j)}$.
3. **Two-row and two-column dimension and hook-length formulas**: proves exact formulas for
   $\dim_{\mathbb{Q}} S^{(n-h, h)}$, $\dim_{\mathbb{Q}} S^{(2^h, 1^{n-2h})}$, the hook-length
   products of $(n - h, h)$ and $(2^h, 1^{n-2h})$, the count of bounded semistandard Young
   tableaux, and $s_{(2^h, 1^{n-2h})}(1, \dots, 1)$.

## Main declarations

* `Equiv.Perm.card_filter_map_eq`.
* `Nat.Partition.char_permutationModule_twoRow`,
  `Nat.Partition.card_fixed_subsets_eq_sum_spechtChar_twoRow`,
  `Nat.Partition.finrank_spechtModule_twoRow`,
  `Nat.Partition.finrank_spechtModule_twoRow_eq_div`,
  `Nat.Partition.finrank_spechtModule_twoRow_conjugate`,
  `Nat.Partition.prod_hookLength_twoRow`,
  `Nat.Partition.prod_hookLength_twoRow_conjugate`,
  `Nat.Partition.card_boundedSSYT_twoRow_conjugate`,
  `Nat.Partition.eval_one_schurPoly_twoRow_conjugate`.

## Source correspondence

* T. Ceccherini-Silberstein, F. Scarabotti, and F. Tolli, *Harmonic Analysis on Finite Groups:
  Representation Theory, Gelfand Pairs and Markov Chains*, Cambridge Univ. Press (2008).
-/

public section

open CategoryTheory Finset
open scoped BigOperators Nat

section PrivateHelpers

private lemma finset_map_perm_one {m : ℕ} (S : Finset (Fin m)) :
    S.map (1 : Equiv.Perm (Fin m)).toEmbedding = S := by
  ext x; rw [Finset.mem_map_equiv]; rfl

private lemma finset_map_perm_eq_iff {m : ℕ} (A B : Finset (Fin m)) (w : Equiv.Perm (Fin m)) :
    A.map w.toEmbedding = B ↔ ∀ x : Fin m, w x ∈ B ↔ x ∈ A := by
  refine ⟨fun h x ↦ by rw [← h, Finset.mem_map_equiv]; simp, fun h ↦ ?_⟩
  ext y; rw [Finset.mem_map_equiv]
  exact ⟨fun hy ↦ by simpa using (h (w.symm y)).mpr hy,
    fun hy ↦ (h (w.symm y)).mp (by simpa using hy)⟩

private lemma finset_map_perm_comp {m : ℕ} (u v : Equiv.Perm (Fin m)) (S : Finset (Fin m)) :
    (S.map v.toEmbedding).map u.toEmbedding = S.map (u * v).toEmbedding := by
  ext y; simp only [Finset.mem_map_equiv]; rfl

end PrivateHelpers

/-! ### 1. Subset Transport Cardinality in Symmetric Groups -/

namespace Equiv.Perm

/-- Number of permutations `w : Equiv.Perm (Fin m)` mapping a subset `A : Finset (Fin m)` to
`B : Finset (Fin m)`: equals `A.card ! * (m - A.card)!` when `A.card = B.card`, and `0`
otherwise. -/
theorem card_filter_map_eq {m : ℕ} (A B : Finset (Fin m)) :
    (Finset.univ.filter fun w : Equiv.Perm (Fin m) ↦ A.map w.toEmbedding = B).card =
      if A.card = B.card then A.card.factorial * (m - A.card).factorial else 0 := by
  by_cases hAB : A.card = B.card
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hAB h, ← Fintype.card_coe]
    have h1 : Fintype.card {x : Fin m // x ∈ A} = Fintype.card {y : Fin m // y ∈ B} := by
      simp [hAB]
    have h2 : Fintype.card {x : Fin m // x ∉ A} = Fintype.card {y : Fin m // y ∉ B} := by
      simp [Fintype.card_subtype_compl, hAB]
    let eSub : {w : Equiv.Perm (Fin m) // w ∈ Finset.univ.filter
        fun w : Equiv.Perm (Fin m) ↦ A.map w.toEmbedding = B} ≃
        ({x : Fin m // x ∈ A} ≃ {y : Fin m // y ∈ B}) ×
        ({x : Fin m // x ∉ A} ≃ {y : Fin m // y ∉ B}) :=
      { toFun := fun ⟨w, hw⟩ ↦
          have hw' := (finset_map_perm_eq_iff A B w).mp (Finset.mem_filter.mp hw).2
          ({ toFun := fun x ↦ ⟨w x.1, (hw' x.1).mpr x.2⟩
             invFun := fun y ↦ ⟨w⁻¹ y.1, (hw' (w⁻¹ y.1)).mp (by simp [y.2])⟩
             left_inv := fun x ↦ Subtype.ext (w.symm_apply_apply x.1)
             right_inv := fun y ↦ Subtype.ext (w.apply_symm_apply y.1) },
           { toFun := fun x ↦ ⟨w x.1, fun hb ↦ x.2 ((hw' x.1).mp hb)⟩
             invFun := fun y ↦ ⟨w⁻¹ y.1, fun ha ↦ y.2 (by simpa using (hw' (w⁻¹ y.1)).mpr ha)⟩
             left_inv := fun x ↦ Subtype.ext (w.symm_apply_apply x.1)
             right_inv := fun y ↦ Subtype.ext (w.apply_symm_apply y.1) })
        invFun := fun ⟨e₁, e₂⟩ ↦
          ⟨{ toFun := fun x ↦ if hx : x ∈ A then (e₁ ⟨x, hx⟩).1 else (e₂ ⟨x, hx⟩).1
             invFun := fun y ↦ if hy : y ∈ B then (e₁.symm ⟨y, hy⟩).1 else (e₂.symm ⟨y, hy⟩).1
             left_inv := fun x ↦ by by_cases hx : x ∈ A <;> simp [hx, (e₁ _).2, (e₂ _).2]
             right_inv := fun y ↦ by
               by_cases hy : y ∈ B <;> simp [hy, (e₁.symm _).2, (e₂.symm _).2] },
           Finset.mem_filter.mpr ⟨Finset.mem_univ _,
             (finset_map_perm_eq_iff A B _).mpr fun x ↦ by
               by_cases hx : x ∈ A <;> simp [hx, (e₁ ⟨x, _⟩).2, (e₂ ⟨x, _⟩).2]⟩⟩
        left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (Equiv.ext fun x ↦ by by_cases hx : x ∈ A <;> simp)
        right_inv := fun ⟨e₁, e₂⟩ ↦ Prod.ext
          (Equiv.ext fun x ↦ Subtype.ext (by simp))
          (Equiv.ext fun x ↦ Subtype.ext (by simp [x.2])) }
    rw [Fintype.card_congr eSub, Fintype.card_prod,
      Fintype.card_equiv (Fintype.equivOfCardEq h1),
      Fintype.card_equiv (Fintype.equivOfCardEq h2),
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hAB, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun w _ hw ↦ hAB (by rw [← hw, Finset.card_map])

end Equiv.Perm

/-! ### 2. Two-Row Permutation Characters, Hook Lengths, and Schur Dimensions -/

namespace Nat.Partition

/-- The rational character of the two-row permutation module `TauCeti.permutationModule` at
`Nat.Partition.twoRow n r hr` evaluated on `σ` equals the number of `r`-element subsets of
`Fin n` fixed by `σ`. -/
theorem char_permutationModule_twoRow {n r : ℕ} (hr : 2 * r ≤ n) (σ : Equiv.Perm (Fin n)) :
    (TauCeti.permutationModule (R := ℚ) (Nat.Partition.twoRow n r hr)).ρ.character σ =
      (((Finset.univ.powersetCard r).filter (fun B ↦ B.map σ.toEmbedding = B)).card : ℚ) := by
  let μ := Nat.Partition.twoRow n r hr
  let R₀ : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ ¬ (TauCeti.youngBlock μ x : ℕ) < 1
  have hlen : (μ.parts.sort (· ≥ ·)).length ≤ 2 := by
    rw [Nat.Partition.sort_parts_twoRow]; split_ifs <;> simp
  have hR₀_card : R₀.card = r := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun x : Fin n ↦ (TauCeti.youngBlock μ x : ℕ) < 1)
    have htake : ((μ.parts.sort (· ≥ ·)).take 1).sum = n - r := by
      rw [Nat.Partition.sort_parts_twoRow]; split_ifs <;> simp <;> omega
    rw [Finset.card_univ, Fintype.card_fin, TauCeti.card_filter_youngBlock_lt, htake] at hpart
    change (n - r) + R₀.card = n at hpart; omega
  have hmem_young : ∀ τ : Equiv.Perm (Fin n),
      τ ∈ TauCeti.youngSubgroup μ ↔ R₀.map τ.toEmbedding = R₀ := fun τ ↦ by
    rw [TauCeti.mem_youngSubgroup_iff, funext_iff, finset_map_perm_eq_iff]
    refine forall_congr' fun x ↦ ?_
    simp only [R₀, Function.comp_apply, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    have h1 := (TauCeti.youngBlock μ (τ x)).isLt.trans_le hlen
    have h2 := (TauCeti.youngBlock μ x).isLt.trans_le hlen; omega
  let toPow : Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup μ →
      {B : Finset (Fin n) // B ∈ Finset.univ.powersetCard r} :=
    Quotient.lift (fun w ↦ ⟨R₀.map w.toEmbedding,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.card_map _).trans hR₀_card⟩⟩)
      fun w₁ w₂ hrel ↦ Subtype.ext <| by
        have h := congrArg (Finset.map w₁.toEmbedding)
          ((hmem_young (w₁⁻¹ * w₂)).mp (QuotientGroup.leftRel_apply.mp hrel))
        rw [finset_map_perm_comp, ← mul_assoc w₁ w₁⁻¹ w₂, mul_inv_cancel, one_mul] at h
        exact h.symm
  have hbij : Function.Bijective toPow := by
    refine ⟨fun q₁ q₂ ↦ ?_, fun ⟨B, hB⟩ ↦ ?_⟩
    · refine Quotient.inductionOn₂ q₁ q₂ fun w₁ w₂ heq ↦ Quotient.sound <|
        QuotientGroup.leftRel_apply.mpr ?_
      have heqv : R₀.map w₂.toEmbedding = R₀.map w₁.toEmbedding :=
        (congrArg Subtype.val heq).symm
      rw [hmem_young, ← finset_map_perm_comp w₁⁻¹ w₂ R₀, heqv,
        finset_map_perm_comp, inv_mul_cancel, finset_map_perm_one]
    · have hpos : 0 < (Finset.univ.filter fun w : Equiv.Perm (Fin n) ↦
          R₀.map w.toEmbedding = B).card := by
        rw [Equiv.Perm.card_filter_map_eq, hR₀_card, (Finset.mem_powersetCard.mp hB).2,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      exact ⟨QuotientGroup.mk w, Subtype.ext (Finset.mem_filter.mp hw).2⟩
  let e := Equiv.ofBijective toPow hbij
  have he_smul : ∀ q : Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup μ,
      (e (σ • q)).1 = (e q).1.map σ.toEmbedding :=
    Quotient.ind fun w ↦ (finset_map_perm_comp σ w R₀).symm
  rw [TauCeti.char_permutationModule]; congr 1
  rw [Nat.card_congr (e.subtypeEquiv (q := fun x ↦ x.1.map σ.toEmbedding = x.1) fun q ↦ by
      rw [← e.apply_eq_iff_eq, Subtype.ext_iff, he_smul q]),
    Nat.card_eq_fintype_card, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2, x.2⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, (Finset.mem_filter.mp y.2).1⟩, (Finset.mem_filter.mp y.2).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Young's-rule expansion of the number of `r`-element subsets of `Fin n` fixed by `σ` as the sum
of two-row Specht characters `∑ j : Fin (r + 1), χ^{(n - j, j)}(σ)` for `2 * r ≤ n`. -/
theorem card_fixed_subsets_eq_sum_spechtChar_twoRow {n r : ℕ} (hr : 2 * r ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    (((Finset.univ.powersetCard r).filter (fun B ↦ B.map σ.toEmbedding = B)).card : ℚ) =
      ∑ j : Fin (r + 1),
        (TauCeti.spechtChar (Nat.Partition.twoRow n j.1 (by omega)) σ : ℚ) := by
  rw [← char_permutationModule_twoRow hr σ,
    TauCeti.char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar]
  classical
  let f : Fin (r + 1) → n.Partition := fun j ↦ Nat.Partition.twoRow n j.1 (by omega)
  let emb : Fin (r + 1) ↪ n.Partition := ⟨f, fun _ _ h ↦ Fin.ext (Nat.Partition.twoRow_inj h)⟩
  have hsub : ∑ l : n.Partition,
      (TauCeti.kostkaNumber l (Nat.Partition.twoRow n r hr) : ℚ) * TauCeti.spechtChar l σ =
      ∑ l ∈ Finset.univ.map emb,
        (TauCeti.kostkaNumber l (Nat.Partition.twoRow n r hr) : ℚ) * TauCeti.spechtChar l σ := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun lam _ hnot ↦ ?_
    have hnot' : ¬ ∃ (j : ℕ) (_ : j ≤ r), lam = Nat.Partition.twoRow n j (by omega) := by
      rintro ⟨j, hj, rfl⟩
      exact hnot (Finset.mem_map.mpr ⟨⟨j, Nat.lt_succ_of_le hj⟩, Finset.mem_univ _, rfl⟩)
    rw [TauCeti.kostkaNumber_twoRow_eq_zero_of_not hr hnot', Nat.cast_zero, zero_mul]
  rw [hsub, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (TauCeti.kostkaNumber (f j) (Nat.Partition.twoRow n r hr) : ℚ) *
    TauCeti.spechtChar (f j) σ = TauCeti.spechtChar (f j) σ
  rw [TauCeti.kostkaNumber_twoRow_of_le hr (Nat.le_of_lt_succ j.isLt), Nat.cast_one, one_mul]

private lemma sum_finrank_spechtModule_twoRow {n r : ℕ} (hr : 2 * r ≤ n) :
    ∑ j : Fin (r + 1),
      Module.finrank ℚ
        (TauCeti.spechtModule (R := ℚ) (Nat.Partition.twoRow n j.1 (by omega))) =
      n.choose r := by
  have hrat := card_fixed_subsets_eq_sum_spechtChar_twoRow hr (1 : Equiv.Perm (Fin n))
  rw [Finset.filter_eq_self.mpr fun B _ ↦ finset_map_perm_one B,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hrat
  have hsum : ∑ j : Fin (r + 1),
      (TauCeti.spechtChar (Nat.Partition.twoRow n j.1 (by omega)) 1 : ℚ) =
      ∑ j : Fin (r + 1), (Module.finrank ℚ
        (TauCeti.spechtModule (R := ℚ) (Nat.Partition.twoRow n j.1 (by omega))) : ℚ) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [TauCeti.spechtChar_one, Int.cast_natCast]
  rw [hsum] at hrat; exact_mod_cast hrat.symm

/-- Dimension of the two-row Specht module $S^{(n-h, h)}$ as a difference of binomial
coefficients. -/
theorem finrank_spechtModule_twoRow {n h : ℕ} (hh : 2 * h ≤ n) :
    Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (Nat.Partition.twoRow n h hh)) =
      n.choose h - if h = 0 then 0 else n.choose (h - 1) := by
  rcases h with _ | m
  · simpa [Fin.sum_univ_one] using sum_finrank_spechtModule_twoRow hh
  · have h1 := sum_finrank_spechtModule_twoRow hh
    have h2 := sum_finrank_spechtModule_twoRow (n := n) (r := m) (by omega)
    rw [Fin.sum_univ_castSucc] at h1
    change (∑ i : Fin (m + 1), Module.finrank ℚ
      (TauCeti.spechtModule (R := ℚ) (Nat.Partition.twoRow n i.1 (by omega)))) + _ = _ at h1
    rw [h2] at h1
    simp only [Fin.val_last, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h1 ⊢; omega

private lemma mul_finrank_spechtModule_twoRow {n h : ℕ} (hh : 2 * h ≤ n) :
    (n + 1 - h) *
      Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (Nat.Partition.twoRow n h hh)) =
      (n + 1 - 2 * h) * n.choose h := by
  rw [finrank_spechtModule_twoRow hh]
  rcases h with _ | m
  · simp
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hrec := Nat.choose_succ_right_eq n m
    rw [show n + 1 - (m + 1) = n - m by omega,
      show n + 1 - 2 * (m + 1) = n - m - (m + 1) by omega,
      Nat.mul_sub_left_distrib, Nat.mul_comm (n - m) (n.choose m), ← hrec,
      Nat.mul_comm (n.choose (m + 1)) (m + 1), ← Nat.sub_mul]

/-- Hook-ratio quotient formula for the dimension of the two-row Specht module $S^{(n-h, h)}$. -/
theorem finrank_spechtModule_twoRow_eq_div {n h : ℕ} (hh : 2 * h ≤ n) :
    Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (Nat.Partition.twoRow n h hh)) =
      (n + 1 - 2 * h) * n.choose h / (n + 1 - h) :=
  Nat.eq_div_of_mul_eq_right (by omega) (mul_finrank_spechtModule_twoRow hh)

/-- Dimension of the two-column Specht module $S^{(2^h, 1^{n-2h})}$ attached to
`(Nat.Partition.twoRow n h hh).conjugate`. -/
theorem finrank_spechtModule_twoRow_conjugate {n h : ℕ} (hh : 2 * h ≤ n) :
    Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (Nat.Partition.twoRow n h hh).conjugate) =
      (n + 1 - 2 * h) * n.choose h / (n + 1 - h) := by
  have heq : (Module.finrank ℚ
      (TauCeti.spechtModule (R := ℚ) (Nat.Partition.twoRow n h hh).conjugate) : ℤ) =
      (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (Nat.Partition.twoRow n h hh)) : ℤ) := by
    rw [← TauCeti.spechtChar_one, ← TauCeti.spechtChar_one, TauCeti.spechtChar_conjugate]; simp
  rw [Int.ofNat.inj heq, finrank_spechtModule_twoRow_eq_div hh]

/-- Multiplicative hook-length product formula for the two-row shape `(n - h, h)`:
$(n + 1 - 2h) \prod_{c \in (n - h, h)} h(c) = (n + 1 - h)!\, h!$. -/
theorem prod_hookLength_twoRow {n h : ℕ} (hh : 2 * h ≤ n) :
    (n + 1 - 2 * h) *
      ∏ c ∈ (YoungDiagram.ofPartition (Nat.Partition.twoRow n h hh)).cells,
        (YoungDiagram.ofPartition (Nat.Partition.twoRow n h hh)).hookLength c =
      (n + 1 - h).factorial * h.factorial := by
  set P := ∏ c ∈ (YoungDiagram.ofPartition (Nat.Partition.twoRow n h hh)).cells,
    (YoungDiagram.ofPartition (Nat.Partition.twoRow n h hh)).hookLength c
  set f := Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (Nat.Partition.twoRow n h hh))
  have hfP := TauCeti.finrank_spechtModule_mul_prod_hookLength (Nat.Partition.twoRow n h hh)
  have hmf := mul_finrank_spechtModule_twoRow hh
  have hch := Nat.choose_mul_factorial_mul_factorial (n := n) (k := h) (by omega)
  have hsucc : (n + 1 - h) * (n - h).factorial = (n + 1 - h).factorial := by
    rw [show n + 1 - h = (n - h) + 1 by omega, Nat.factorial_succ]
  refine Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n) ?_
  calc
    n.factorial * ((n + 1 - 2 * h) * P)
        = ((n + 1 - 2 * h) * n.choose h) * P * (h.factorial * (n - h).factorial) := by
          rw [← hch]; ring
    _ = ((n + 1 - h) * f) * P * (h.factorial * (n - h).factorial) := by rw [← hmf]
    _ = (f * P) * (((n + 1 - h) * (n - h).factorial) * h.factorial) := by ring
    _ = n.factorial * ((n + 1 - h).factorial * h.factorial) := by rw [hfP, hsucc]

/-- Multiplicative hook-length product formula for the two-column shape
`(Nat.Partition.twoRow n h hh).conjugate`. -/
theorem prod_hookLength_twoRow_conjugate {n h : ℕ} (hh : 2 * h ≤ n) :
    (n + 1 - 2 * h) *
      ∏ c ∈ (YoungDiagram.ofPartition (Nat.Partition.twoRow n h hh).conjugate).cells,
        (YoungDiagram.ofPartition (Nat.Partition.twoRow n h hh).conjugate).hookLength c =
      (n + 1 - h).factorial * h.factorial := by
  rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.prod_hookLength_transpose]
  exact prod_hookLength_twoRow hh

private lemma prod_content_twoRow_conjugate {n h d : ℕ} (hh : 2 * h ≤ n) :
    ∏ c ∈ (YoungDiagram.ofPartition (Nat.Partition.twoRow n h hh).conjugate).cells,
      (d + c.2 - c.1) =
      (n - h).factorial * d.choose (n - h) * (h.factorial * (d + 1).choose h) := by
  let ν := YoungDiagram.ofPartition (Nat.Partition.twoRow n h hh)
  have hcells : ν.transpose.cells =
      (Finset.range (n - h)).map ⟨fun i ↦ (i, 0), fun _ _ h ↦ (Prod.mk.inj h).1⟩ ∪
      (Finset.range h).map ⟨fun i ↦ (i, 1), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
    ext ⟨i, j⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_prod_mk,
      YoungDiagram.mem_iff_lt_rowLen, Finset.mem_union, Finset.mem_map, Finset.mem_map]
    refine ⟨fun hij ↦ ?_, ?_⟩
    · rcases j with _ | _ | j'
      · exact Or.inl ⟨i, Finset.mem_range.mpr
          (by rwa [YoungDiagram.rowLen_ofPartition_twoRow_zero] at hij), rfl⟩
      · exact Or.inr ⟨i, Finset.mem_range.mpr
          (by rwa [YoungDiagram.rowLen_ofPartition_twoRow_one] at hij), rfl⟩
      · dsimp only [ν] at hij; rw [YoungDiagram.rowLen_ofPartition_twoRow_add_two] at hij
        exact absurd hij (Nat.not_lt_zero _)
    · rintro (⟨a, ha, hp⟩ | ⟨a, ha, hp⟩) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp <;> dsimp only [ν]
      · rw [YoungDiagram.rowLen_ofPartition_twoRow_zero]; exact Finset.mem_range.mp ha
      · rw [YoungDiagram.rowLen_ofPartition_twoRow_one]; exact Finset.mem_range.mp ha
  have hdisj : Disjoint
      ((Finset.range (n - h)).map ⟨fun i ↦ (i, 0), fun _ _ h ↦ (Prod.mk.inj h).1⟩)
      ((Finset.range h).map ⟨fun i ↦ (i, 1), fun _ _ h ↦ (Prod.mk.inj h).1⟩) := by
    rw [Finset.disjoint_left]; rintro _ h1 h2
    obtain ⟨_, _, ha⟩ := Finset.mem_map.mp h1; obtain ⟨_, _, hb⟩ := Finset.mem_map.mp h2
    exact Nat.zero_ne_one (Prod.mk.inj (ha.trans hb.symm)).2
  rw [YoungDiagram.ofPartition_conjugate, show (YoungDiagram.ofPartition
      (Nat.Partition.twoRow n h hh)).transpose.cells = ν.transpose.cells from rfl,
    hcells, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
  have hp0 : (∏ i ∈ Finset.range (n - h), (d + 0 - i)) = (n - h).factorial * d.choose (n - h) := by
    simp only [add_zero]
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
  have hp1 : (∏ i ∈ Finset.range h, (d + 1 - i)) = h.factorial * (d + 1).choose h := by
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
  exact congrArg₂ (· * ·) hp0 hp1

/-- Number of semistandard Young tableaux of two-column shape
`(Nat.Partition.twoRow n h hh).conjugate` with entries in `Fin d`. -/
theorem card_boundedSSYT_twoRow_conjugate {n h : ℕ} (hh : 2 * h ≤ n) (d : ℕ) :
    Nat.card (TauCeti.BoundedSSYT d
      (YoungDiagram.ofPartition (Nat.Partition.twoRow n h hh).conjugate)) =
      (n + 1 - 2 * h) * d.choose (n - h) * (d + 1).choose h / (n + 1 - h) := by
  let μ := YoungDiagram.ofPartition (Nat.Partition.twoRow n h hh).conjugate
  have hcol : μ.colLen 0 = n - h := by
    dsimp only [μ]
    rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.colLen_transpose,
      YoungDiagram.rowLen_ofPartition_twoRow_zero]
  by_cases hd : n - h ≤ d
  · have hsucc : (n + 1 - h).factorial = (n + 1 - h) * (n - h).factorial := by
      rw [show n + 1 - h = (n - h) + 1 by omega, Nat.factorial_succ]
    refine Nat.eq_div_of_mul_eq_right (by omega)
      (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.factorial_pos (n - h)) (Nat.factorial_pos h)) ?_)
    calc
      ((n - h).factorial * h.factorial) * ((n + 1 - h) * Nat.card (TauCeti.BoundedSSYT d μ))
          = Nat.card (TauCeti.BoundedSSYT d μ) * ((n + 1 - h).factorial * h.factorial) := by
            rw [hsucc]; ring
      _ = (n + 1 - 2 * h) * (Nat.card (TauCeti.BoundedSSYT d μ) *
            ∏ c ∈ μ.cells, μ.hookLength c) := by
            dsimp only [μ]; rw [← prod_hookLength_twoRow_conjugate hh]; ring
      _ = (n + 1 - 2 * h) * ∏ c ∈ μ.cells, (d + c.2 - c.1) := by
            rw [TauCeti.card_boundedSSYT_mul_prod_hookLength (hcol.trans_le hd)]
      _ = ((n - h).factorial * h.factorial) *
            ((n + 1 - 2 * h) * d.choose (n - h) * (d + 1).choose h) := by
            dsimp only [μ]; rw [prod_content_twoRow_conjugate hh]; ring
  · have hempty : IsEmpty (TauCeti.BoundedSSYT d μ) :=
      TauCeti.BoundedSSYT.isEmpty_of_lt_colLen (by omega)
    rw [Nat.card_of_isEmpty, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hd)]; simp

/-- Principal specialization $s_{(2^h, 1^{n-2h})}(1, \dots, 1)$ of the two-column Schur polynomial
over any commutative semiring. -/
theorem eval_one_schurPoly_twoRow_conjugate {σ R : Type*} [Fintype σ] [CommSemiring R]
    {n h : ℕ} (hh : 2 * h ≤ n) :
    MvPolynomial.eval (fun _ : σ ↦ (1 : R))
      (TauCeti.schurPoly σ R (Nat.Partition.twoRow n h hh).conjugate) =
      (((n + 1 - 2 * h) * (Fintype.card σ).choose (n - h) *
        (Fintype.card σ + 1).choose h / (n + 1 - h) : ℕ) : R) := by
  rw [TauCeti.eval_one_schurPoly_eq_card_boundedSSYT, card_boundedSSYT_twoRow_conjugate hh]

end Nat.Partition
