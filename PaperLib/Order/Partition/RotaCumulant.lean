/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Partition.Mobius
public import PaperLib.Order.Partition.TwoRowCategory
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Rota Partition Cumulants, Lindström Upper-Set Determinants, and Monic Gram Degrees

Combinatorial moment–cumulant inversion on the full partition lattice `Finpartition s` together with
exact Lindström determinant factorizations on coarsening-closed partition families and monic
polynomial degree bounds on arbitrary partition subfamilies:

1. **Multiplicative partition moments and Rota cumulants**: for any scalar moment sequence
   `m : ℕ → R` over a commutative ring `R`, `Finpartition.rotaMoment m P` multiplies `m #B` over
   all blocks `B ∈ P.parts`, and `Finpartition.rotaCumulant m Q` applies lower-interval Möbius
   inversion `∑ P ∈ Iic Q, μ_R(P, Q) M_P`, with scalar cumulants `Finpartition.rotaCumulantSeq m n`
   on `Fin n`. Using the interval factorization `Finpartition.IicOrderIso`, we establish the four
   equivalent Rota moment–cumulant formulas, block multiplicativity
   `rotaCumulant m Q = ∏ B ∈ Q.parts, rotaCumulantSeq m #B`, and the binomial Leibniz step
   recursion `m (n + 1) = ∑ j ∈ range (n + 1), C(n, j) * k(j + 1) * m(n - j)` (when `m 0 = 1`)
   together with its uniqueness theorem.
2. **Lindström's Gram determinant formula on coarsening-closed upper sets**: for any finite index
   type `ι`, loop count `N : ℕ`, and coarsening-closed family `U : Finset (Finpartition univ)`
   (`IsUpperSet (U : Set _)`), the restricted Gram matrix `G_U(P, Q) = N ^ #(P ⊔ Q).parts` has
   exact determinant `∏ P ∈ U, (N.descFactorial #P.parts : R)`, specialized to all partitions and to
   all even-block partitions.
3. **Strict diagonal dominance and monic Gram determinant polynomials**: for any finite subfamily
   `D : Finset (Finpartition univ)` over a nontrivial commutative ring `R`, the polynomial Gram
   determinant `det_{P, Q ∈ D} (X ^ #(P ⊔ Q).parts) ∈ R[X]` is monic of exact degree
   `∑ P ∈ D, #P.parts`.

## Main declarations

* `Finpartition.rotaMoment`, `Finpartition.rotaCumulant`, `Finpartition.rotaCumulantSeq`,
  `Finpartition.sum_Iic_rotaCumulant`, `Finpartition.eq_rotaCumulant_iff_forall_sum_Iic`,
  `Finpartition.rotaCumulant_eq_prod_rotaCumulantSeq`, `Finpartition.apply_eq_sum_rotaCumulant`,
  `Finpartition.rotaCumulantSeq_eq_sum_mu_mul_rotaMoment`,
  `Finpartition.succ_eq_sum_choose_mul_rotaCumulantSeq`,
  `Finpartition.eq_rotaCumulantSeq_of_succ_eq_sum_choose`: Rota's four equivalent moment–cumulant
  formulas, block multiplicativity, and Leibniz recursion characterization.
* `Finpartition.gramMatrixSubfamily`, `Finpartition.det_gramMatrixSubfamily_of_isUpperSet`,
  `Finpartition.det_gramMatrixSubfamily_univ`, `Finpartition.evenBlockFinset`,
  `Finpartition.isUpperSet_evenBlockFinset`,
  `Finpartition.det_gramMatrixSubfamily_evenBlockFinset`: Lindström's Gram determinant theorem on
  upper sets, full partition lattices, and even-block partition semilattices.
* `Finpartition.gramPolyMatrix`, `Finpartition.monic_det_gramPolyMatrix`,
  `Finpartition.natDegree_det_gramPolyMatrix`: monicity and exact degree `∑ P ∈ D, #P.parts` of the
  polynomial partition Gram determinant on arbitrary subfamilies `D`.
-/

public section

open Finset Polynomial

namespace Finpartition

section OrderCardLemmas

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- Coarsening decreases or preserves block count: if `P ≤ Q` in `Finpartition s`, then
`#Q.parts ≤ #P.parts`. -/
theorem card_parts_le_of_le {P Q : Finpartition s} (hPQ : P ≤ Q) :
    #Q.parts ≤ #P.parts := by
  rw [← sum_subpartCount_eq_card_parts hPQ, card_eq_sum_ones]
  exact sum_le_sum fun B hB ↦ subpartCount_pos_of_le hPQ hB

private lemma card_block_lt_of_ne_top {Q : Finpartition s} (hQ : Q ≠ ⊤) {B : Finset α}
    (hB : B ∈ Q.parts) : #B < #s := by
  have hBs : B ⊆ s := Q.le hB
  by_contra hge
  have heq : B = s := eq_of_subset_of_card_le hBs (not_lt.mp hge)
  subst heq
  apply hQ
  have hne : B.Nonempty := Q.nonempty_of_mem_parts hB
  ext C
  rw [parts_top hne.ne_empty, mem_singleton]
  refine ⟨fun hC ↦ ?_, fun hC ↦ hC ▸ hB⟩
  obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hC
  exact Q.eq_of_mem_parts hC hB hx (Q.le hC hx)

end OrderCardLemmas

section RotaCumulants

variable {α β R : Type*} [DecidableEq α] [DecidableEq β] [CommRing R]

/-- Multiplicative partition moment `M_P = ∏ B ∈ P.parts, m #B` associated to a scalar sequence
`m : ℕ → R`. -/
def rotaMoment (m : ℕ → R) {s : Finset α} (P : Finpartition s) : R :=
  ∏ B ∈ P.parts, m #B

/-- Definitional expansion of `Finpartition.rotaMoment`. -/
theorem rotaMoment_def (m : ℕ → R) {s : Finset α} (P : Finpartition s) :
    rotaMoment m P = ∏ B ∈ P.parts, m #B := by
  rfl

/-- On the empty set, `rotaMoment` evaluates to `1`. -/
@[simp, grind =]
theorem rotaMoment_empty (m : ℕ → R) :
    rotaMoment m (⊥ : Finpartition (∅ : Finset α)) = 1 := by
  simp [rotaMoment_def]

/-- On a nonempty set `s`, `rotaMoment` at the indiscrete one-block partition `⊤` equals `m #s`. -/
@[simp, grind =]
theorem rotaMoment_top (m : ℕ → R) {s : Finset α} (hs : s.Nonempty) :
    rotaMoment m (⊤ : Finpartition s) = m #s := by
  rw [rotaMoment_def, parts_top hs.ne_empty, prod_singleton]

/-- Rota partition cumulant `k_Q = ∑ P ∈ Iic Q, μ_R(P, Q) * M_P` defined by Möbius inversion on the
partition lattice `Finpartition s`. -/
def rotaCumulant (m : ℕ → R) {s : Finset α} (Q : Finpartition s) : R :=
  ∑ P ∈ Iic Q, IncidenceAlgebra.mu R P Q * rotaMoment m P

/-- Definitional expansion of `Finpartition.rotaCumulant`. -/
theorem rotaCumulant_def (m : ℕ → R) {s : Finset α} (Q : Finpartition s) :
    rotaCumulant m Q = ∑ P ∈ Iic Q, IncidenceAlgebra.mu R P Q * rotaMoment m P := by
  rfl

/-- Scalar Rota cumulant `k_n` (`0` at `n = 0`, and `k_{1_n}` on `Fin n` for `n ≥ 1`). -/
def rotaCumulantSeq (m : ℕ → R) (n : ℕ) : R :=
  if n = 0 then 0 else rotaCumulant m (⊤ : Finpartition (univ : Finset (Fin n)))

/-- Definitional expansion of `Finpartition.rotaCumulantSeq`. -/
theorem rotaCumulantSeq_def (m : ℕ → R) (n : ℕ) :
    rotaCumulantSeq m n =
      if n = 0 then 0 else rotaCumulant m (⊤ : Finpartition (univ : Finset (Fin n))) := by
  rfl

/-- At order `0`, `rotaCumulantSeq m 0 = 0`. -/
@[simp, grind =]
theorem rotaCumulantSeq_zero (m : ℕ → R) : rotaCumulantSeq m 0 = 0 := by
  rfl

private lemma card_mapBlock {s : Finset α} {t : Finset β} (e : s ≃ t) {B : Finset α}
    (hBs : B ⊆ s) : #(mapBlock e B) = #B := by
  have heq : mapBlock e B = (B.attach.image fun x ↦ (e ⟨x.1, hBs x.2⟩).1) := by
    ext y
    rw [mem_mapBlock, mem_image]
    refine ⟨fun ⟨hyt, hx⟩ ↦ ⟨⟨(e.symm ⟨y, hyt⟩).1, hx⟩, mem_attach _ _, by simp⟩, ?_⟩
    rintro ⟨⟨x, hxB⟩, _, rfl⟩
    exact ⟨(e ⟨x, hBs hxB⟩).2, by simpa using hxB⟩
  rw [heq, card_image_of_injective]
  · exact card_attach
  · intro x₁ x₂ h
    have he : (⟨x₁.1, hBs x₁.2⟩ : s) = ⟨x₂.1, hBs x₂.2⟩ := e.injective (Subtype.ext h)
    exact Subtype.ext (Subtype.mk.inj he)

/-- Transport along a subtype bijection `e : s ≃ t` preserves `rotaMoment`. -/
theorem rotaMoment_orderIsoOfSetEquiv (m : ℕ → R) {s : Finset α} {t : Finset β} (e : s ≃ t)
    (P : Finpartition s) :
    rotaMoment m (orderIsoOfSetEquiv e P) = rotaMoment m P := by
  simp only [rotaMoment_def, orderIsoOfSetEquiv_apply, mapSetEquiv_def]
  rw [prod_image]
  · refine prod_congr rfl fun B hB ↦ ?_
    rw [card_mapBlock e (P.le hB)]
  · intro A hA B hB heq
    rw [← mapBlock_symm_self e (P.le hA), ← mapBlock_symm_self e (P.le hB), heq]

/-- Transport along a subtype bijection `e : s ≃ t` preserves `rotaCumulant`. -/
theorem rotaCumulant_orderIsoOfSetEquiv (m : ℕ → R) {s : Finset α} {t : Finset β} (e : s ≃ t)
    (Q : Finpartition s) :
    rotaCumulant m (orderIsoOfSetEquiv e Q) = rotaCumulant m Q := by
  rw [rotaCumulant_def, rotaCumulant_def]
  refine (sum_bij (fun P _ ↦ (orderIsoOfSetEquiv e) P)
    (fun P hP ↦ mem_Iic.mpr ((orderIsoOfSetEquiv e).map_rel_iff.mpr (mem_Iic.mp hP)))
    (fun _ _ _ _ h ↦ (orderIsoOfSetEquiv e).injective h)
    (fun P' hP' ↦ ⟨(orderIsoOfSetEquiv e).symm P',
      mem_Iic.mpr (by simpa using (orderIsoOfSetEquiv e).symm.monotone (mem_Iic.mp hP')),
      (orderIsoOfSetEquiv e).apply_symm_apply P'⟩)
    (fun P _ ↦ ?_)).symm
  rw [IncidenceAlgebra.mu_orderIsoOfSetEquiv, rotaMoment_orderIsoOfSetEquiv]

/-- For any nonempty finite set `s`, `rotaCumulant m ⊤` equals `rotaCumulantSeq m #s`. -/
theorem rotaCumulant_top_eq_seq (m : ℕ → R) {s : Finset α} (hs : s.Nonempty) :
    rotaCumulant m (⊤ : Finpartition s) = rotaCumulantSeq m #s := by
  have hne : #s ≠ 0 := hs.card_pos.ne'
  simp only [rotaCumulantSeq_def, hne, ↓reduceIte]
  let e : s ≃ (univ : Finset (Fin #s)) := Fintype.equivOfCardEq (by simp)
  have htop : orderIsoOfSetEquiv e (⊤ : Finpartition s) = ⊤ := OrderIso.map_top _
  rw [← htop, rotaCumulant_orderIsoOfSetEquiv]

/-- **Rota's lower-interval moment–cumulant identity**: for every partition `Q : Finpartition s`,
`M_Q = ∑ P ∈ Iic Q, k_P`. -/
theorem sum_Iic_rotaCumulant (m : ℕ → R) {s : Finset α} (Q : Finpartition s) :
    ∑ P ∈ Iic Q, rotaCumulant m P = rotaMoment m Q := by
  have h := congrFun (Order.zetaLowerTransform_moebiusLowerTransform (rotaMoment m (s := s))) Q
  simpa only [Order.zetaLowerTransform_apply, Order.moebiusLowerTransform_apply,
    zsmul_eq_mul, IncidenceAlgebra.intCast_mu, rotaCumulant_def] using h

/-- **Uniqueness of Rota partition cumulants**: a function `c : Finpartition s → R` satisfies
`∀ Q, ∑ P ∈ Iic Q, c P = rotaMoment m Q` if and only if `c = rotaCumulant m`. -/
theorem eq_rotaCumulant_iff_forall_sum_Iic (m : ℕ → R) {s : Finset α}
    (c : Finpartition s → R) :
    (∀ Q : Finpartition s, ∑ P ∈ Iic Q, c P = rotaMoment m Q) ↔ c = rotaCumulant m := by
  refine ⟨fun hc ↦ funext fun Q ↦ ?_, fun h Q ↦ h ▸ sum_Iic_rotaCumulant m Q⟩
  have hzeta : Order.zetaLowerTransform c = rotaMoment m := funext hc
  have h := congrFun (Order.moebiusLowerTransform_zetaLowerTransform c) Q
  rw [hzeta] at h
  simpa only [Order.moebiusLowerTransform_apply, zsmul_eq_mul,
    IncidenceAlgebra.intCast_mu, rotaCumulant_def] using h.symm

private lemma prod_parts_of_le (w : ℕ → R) {s : Finset α} {P Q : Finpartition s} (hPQ : P ≤ Q) :
    (∏ C ∈ P.parts, w #C) = ∏ B : Q.parts, ∏ C ∈ (P.restrict (Q.le B.2)).parts, w #C := by
  rw [← biUnion_subparts_eq_parts hPQ, prod_biUnion (pairwiseDisjoint_subparts P Q),
    ← prod_coe_sort Q.parts]
  refine prod_congr rfl fun B _ ↦ ?_
  rw [← restrictPart_eq_restrict P hPQ B.2, parts_restrictPart]

private lemma sum_Iic_prod_parts (w : ℕ → R) {s : Finset α} (Q : Finpartition s) :
    (∑ P ∈ Iic Q, ∏ C ∈ P.parts, w #C) =
      ∏ B : Q.parts, ∑ ν : Finpartition B.1, ∏ C ∈ ν.parts, w #C := by
  have hsub : (∑ P ∈ Iic Q, ∏ C ∈ P.parts, w #C) =
      ∑ f ∈ (univ : Finset (∀ B : Q.parts, Finpartition B.1)),
        ∏ B : Q.parts, ∏ C ∈ (f B).parts, w #C := by
    refine sum_bij (fun P hP ↦ Q.IicOrderIso ⟨P, mem_Iic.mp hP⟩)
      (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val (Q.IicOrderIso.injective h))
      (fun f _ ↦ ⟨(Q.IicOrderIso.symm f).1, mem_Iic.mpr (Q.IicOrderIso.symm f).2,
        Q.IicOrderIso.apply_symm_apply f⟩)
      (fun P hP ↦ prod_parts_of_le w (mem_Iic.mp hP))
  rw [hsub]
  exact (Fintype.prod_sum fun (B : Q.parts) (ν : Finpartition B.1) ↦ ∏ C ∈ ν.parts, w #C).symm

private theorem rotaCumulant_eq_prod_aux (m : ℕ → R) :
    ∀ (n : ℕ) {γ : Type*} [DecidableEq γ] (s : Finset γ), #s = n →
      ∀ Q : Finpartition s, rotaCumulant m Q = ∏ B ∈ Q.parts, rotaCumulantSeq m #B := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro γ _ s hs
    by_cases hne : s.Nonempty
    · have hsum_ne_top : ∀ R_part : Finpartition s, R_part ≠ ⊤ →
          (∑ P ∈ Iic R_part, ∏ C ∈ P.parts, rotaCumulantSeq m #C) =
            ∑ P ∈ Iic R_part, rotaCumulant m P := by
        intro R_part hR
        rw [sum_Iic_prod_parts, sum_Iic_rotaCumulant, rotaMoment_def, ← prod_coe_sort R_part.parts]
        refine prod_congr rfl fun B _ ↦ ?_
        have hBlt : #B.1 < n := hs ▸ card_block_lt_of_ne_top hR B.2
        have hBne : B.1.Nonempty := R_part.nonempty_of_mem_parts B.2
        have heqB : (∑ ν : Finpartition B.1, ∏ C ∈ ν.parts, rotaCumulantSeq m #C) =
            ∑ ν ∈ Iic (⊤ : Finpartition B.1), rotaCumulant m ν := by
          have huniv : Iic (⊤ : Finpartition B.1) = univ := by ext; simp
          rw [huniv]
          exact sum_congr rfl fun ν _ ↦ (ih #B.1 hBlt B.1 rfl ν).symm
        rw [heqB, sum_Iic_rotaCumulant, rotaMoment_top m hBne]
      have hne_top_eq : ∀ d : ℕ, ∀ Q : Finpartition s, Q ≠ ⊤ → #s - #Q.parts = d →
          rotaCumulant m Q = ∏ B ∈ Q.parts, rotaCumulantSeq m #B := by
        intro d
        induction d using Nat.strong_induction_on with
        | ind d ihd =>
          intro Q hQ hd
          have htot := hsum_ne_top Q hQ
          have hQmem : Q ∈ Iic Q := mem_Iic.mpr le_rfl
          rw [← add_sum_erase _ _ hQmem, ← add_sum_erase _ _ hQmem] at htot
          have herase : (∑ P ∈ (Iic Q).erase Q, ∏ C ∈ P.parts, rotaCumulantSeq m #C) =
              ∑ P ∈ (Iic Q).erase Q, rotaCumulant m P := by
            refine sum_congr rfl fun P hP ↦ ?_
            obtain ⟨hPQne, hPQle⟩ := mem_erase.mp hP
            have hlt : P < Q := lt_of_le_of_ne (mem_Iic.mp hPQle) hPQne
            have hcard_lt : #Q.parts < #P.parts := card_parts_lt_of_lt hlt
            have hPle : #P.parts ≤ #s := card_parts_le_card P
            have hPne_top : P ≠ ⊤ := fun htop ↦ hQ (top_unique (htop ▸ hlt.le))
            exact (ihd (#s - #P.parts) (by omega) P hPne_top rfl).symm
          rw [herase] at htot
          exact (add_right_cancel htot).symm
      intro Q
      by_cases hQ : Q = ⊤
      · subst hQ
        rw [rotaCumulant_top_eq_seq m hne, parts_top hne.ne_empty, prod_singleton]
      · exact hne_top_eq (#s - #Q.parts) Q hQ rfl
    · rw [not_nonempty_iff_eq_empty] at hne
      subst hne
      intro Q
      have hparts : ∀ P : Finpartition (∅ : Finset γ), P.parts = ∅ := fun P ↦
        eq_empty_of_forall_notMem fun B hB ↦
          let ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
          notMem_empty x (P.le hB hx)
      have hQ : Q = ⊥ := Finpartition.ext ((hparts Q).trans (hparts ⊥).symm)
      subst hQ
      have hIic : Iic (⊥ : Finpartition (∅ : Finset γ)) = {⊥} := by
        ext P
        simp [Finpartition.ext ((hparts P).trans (hparts ⊥).symm)]
      rw [rotaCumulant_def, hIic, sum_singleton, IncidenceAlgebra.mu_self, one_mul,
        rotaMoment_empty, hparts ⊥, prod_empty]

/-- **Multiplicativity of Rota partition cumulants over blocks**: for every `Q : Finpartition s`,
`rotaCumulant m Q = ∏ B ∈ Q.parts, rotaCumulantSeq m #B`. -/
theorem rotaCumulant_eq_prod_rotaCumulantSeq (m : ℕ → R) {s : Finset α} (Q : Finpartition s) :
    rotaCumulant m Q = ∏ B ∈ Q.parts, rotaCumulantSeq m #B :=
  rotaCumulant_eq_prod_aux m #s s rfl Q

/-- **Rota's scalar moment–cumulant formula (`M_n = ∑_{ν ∈ P(n)} k_ν`)**: for every `n ≥ 1`,
`m n = ∑ ν : Finpartition (univ : Finset (Fin n)), ∏ B ∈ ν.parts, rotaCumulantSeq m #B`. -/
theorem apply_eq_sum_rotaCumulant (m : ℕ → R) {n : ℕ} (hn : n ≠ 0) :
    m n = ∑ ν : Finpartition (univ : Finset (Fin n)), ∏ B ∈ ν.parts, rotaCumulantSeq m #B := by
  have hne : (univ : Finset (Fin n)).Nonempty := by
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    exact univ_nonempty
  have h := sum_Iic_rotaCumulant m (⊤ : Finpartition (univ : Finset (Fin n)))
  have hIic : Iic (⊤ : Finpartition (univ : Finset (Fin n))) = univ := by ext; simp
  rw [hIic, rotaMoment_top m hne, card_fin] at h
  rw [← h]
  exact sum_congr rfl fun ν _ ↦ rotaCumulant_eq_prod_rotaCumulantSeq m ν

/-- **Rota's scalar Möbius inversion formula (`k_n = ∑_{ν ∈ P(n)} μ(ν, 1_n) M_ν`)**: for every
`n ≥ 1`, `rotaCumulantSeq m n` equals the Möbius sum over `Finpartition (univ : Finset (Fin n))`. -/
theorem rotaCumulantSeq_eq_sum_mu_mul_rotaMoment (m : ℕ → R) {n : ℕ} (hn : n ≠ 0) :
    rotaCumulantSeq m n =
      ∑ ν : Finpartition (univ : Finset (Fin n)),
        IncidenceAlgebra.mu R ν ⊤ * rotaMoment m ν := by
  have hIic : Iic (⊤ : Finpartition (univ : Finset (Fin n))) = univ := by ext; simp
  simp only [rotaCumulantSeq_def, hn, ↓reduceIte, rotaCumulant_def, hIic]

private lemma sum_finpartition_succ_prod (w : ℕ → R) (n : ℕ) :
    (∑ ν : Finpartition (univ : Finset (Fin (n + 1))), ∏ B ∈ ν.parts, w #B) =
      ∑ j ∈ range (n + 1),
        (n.choose j : R) * w (j + 1) *
          ∑ Q : Finpartition (univ : Finset (Fin (n - j))), ∏ C ∈ Q.parts, w #C := by
  let s : Finset (Fin (n + 1)) := univ
  let x₀ : Fin (n + 1) := Fin.last n
  let blockOf (T : Finset (Fin n)) : Finset (Fin (n + 1)) :=
    insert x₀ (T.map Fin.castSuccEmb)
  let restOf (T : Finset (Fin n)) : Finset (Fin (n + 1)) := s \ blockOf T
  let tailSet (ν : Finpartition s) : Finset (Fin n) :=
    univ.filter fun i : Fin n ↦ i.castSucc ∈ ν.part x₀
  have hcard_block (T : Finset (Fin n)) : #(blockOf T) = #T + 1 := by
    rw [card_insert_of_notMem, card_map]
    simp [x₀]
  have hcard_rest (T : Finset (Fin n)) : #(restOf T) = n - #T := by
    rw [card_sdiff_of_subset (subset_univ _), hcard_block]
    simp
  have hpart_eq_iff (ν : Finpartition s) (T : Finset (Fin n)) :
      tailSet ν = T ↔ ν.part x₀ = blockOf T := by
    refine ⟨fun hT ↦ ?_, fun hB ↦ ?_⟩
    · subst hT
      ext y
      simp only [blockOf, tailSet, mem_insert, mem_map, mem_filter, mem_univ, true_and,
        Fin.castSuccEmb_apply]
      refine ⟨fun hy ↦ ?_, ?_⟩
      · induction y using Fin.lastCases with
        | last => exact Or.inl rfl
        | cast i => exact Or.inr ⟨i, hy, rfl⟩
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ν.mem_part (mem_univ x₀)
        · exact hi
    · ext i
      simp [tailSet, hB, blockOf, x₀, Fin.castSucc_ne_last]
  have hbij : (∑ ν : Finpartition s, ∏ B ∈ ν.parts, w #B) =
      ∑ T : Finset (Fin n),
        w (#T + 1) * ∑ Q : Finpartition (restOf T), ∏ C ∈ Q.parts, w #C := by
    rw [← sum_fiberwise_of_maps_to (g := tailSet) (fun _ _ ↦ mem_univ _)]
    refine sum_congr rfl fun T _ ↦ ?_
    rw [mul_sum]
    symm
    refine sum_bij
      (fun Q _ ↦ disjUnionCompl (subset_univ (blockOf T)) (⊤ : Finpartition (blockOf T)) Q)
      (fun Q _ ↦ ?_)
      (fun Q₁ _ Q₂ _ heq ↦ ?_)
      (fun ν hν ↦ ?_)
      (fun Q _ ↦ ?_)
    · rw [mem_filter]
      refine ⟨mem_univ _, (hpart_eq_iff _ T).mpr ?_⟩
      have hx₀ : x₀ ∈ blockOf T := mem_insert_self _ _
      rw [part_disjUnionCompl_of_mem (subset_univ _) _ _ hx₀, part_top hx₀]
    · refine ext_of_part fun x hx ↦ ?_
      have hx_eq : (disjUnionCompl (subset_univ (blockOf T)) ⊤ Q₁).part x =
          (disjUnionCompl (subset_univ (blockOf T)) ⊤ Q₂).part x := by rw [heq]
      rwa [part_disjUnionCompl_of_notMem (subset_univ _) _ _ (mem_sdiff.mp hx).1
          (mem_sdiff.mp hx).2,
        part_disjUnionCompl_of_notMem (subset_univ _) _ _ (mem_sdiff.mp hx).1
          (mem_sdiff.mp hx).2] at hx_eq
    · have hpartB : ν.part x₀ = blockOf T := (hpart_eq_iff ν T).mp (mem_filter.mp hν).2
      refine ⟨ν.restrict sdiff_subset, mem_univ _, ext_of_part fun x hx ↦ ?_⟩
      by_cases hxB : x ∈ blockOf T
      · rw [part_disjUnionCompl_of_mem (subset_univ _) _ _ hxB, part_top hxB]
        have hx0 : x ∈ ν.part x₀ := hpartB.symm ▸ hxB
        exact hpartB.symm.trans (ν.part_eq_of_mem (ν.part_mem.mpr (mem_univ x₀)) hx0).symm
      · have hxs : x ∈ restOf T := mem_sdiff.mpr ⟨hx, hxB⟩
        rw [part_disjUnionCompl_of_notMem (subset_univ _) _ _ hx hxB, part_restrict _ _ hxs]
        refine inter_eq_left.mpr fun y hy ↦ mem_sdiff.mpr ⟨mem_univ y, fun hyB ↦ hxB ?_⟩
        have hy0 : y ∈ ν.part x₀ := hpartB.symm ▸ hyB
        have hxy : ν.part x = ν.part x₀ :=
          ν.eq_of_mem_parts (ν.part_mem.mpr hx) (ν.part_mem.mpr (mem_univ x₀)) hy hy0
        rw [← hpartB, ← hxy]
        exact ν.mem_part hx
    · rw [parts_disjUnionCompl, prod_union (disjoint_parts_compl _ Q),
        parts_top (insert_nonempty _ _).ne_empty, prod_singleton, hcard_block]
  rw [hbij]
  have hinner (T : Finset (Fin n)) :
      (∑ Q : Finpartition (restOf T), ∏ C ∈ Q.parts, w #C) =
        ∑ Q : Finpartition (univ : Finset (Fin (n - #T))), ∏ C ∈ Q.parts, w #C := by
    let e : restOf T ≃ (univ : Finset (Fin (n - #T))) :=
      Fintype.equivOfCardEq (by simp [hcard_rest T])
    refine Fintype.sum_equiv (orderIsoOfSetEquiv e).toEquiv _ _ fun Q ↦ ?_
    exact (rotaMoment_orderIsoOfSetEquiv w e Q).symm
  simp_rw [hinner]
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (n + 1))
    (fun T _ ↦ mem_range.mpr (Nat.lt_succ_of_le ((card_le_univ T).trans_eq (Fintype.card_fin n))))]
  refine sum_congr rfl fun j hj ↦ ?_
  have hcongr : ∑ T ∈ univ.filter (fun T : Finset (Fin n) ↦ #T = j),
        w (#T + 1) * (∑ Q : Finpartition (univ : Finset (Fin (n - #T))), ∏ C ∈ Q.parts, w #C) =
      ∑ _T ∈ powersetCard j (univ : Finset (Fin n)),
        w (j + 1) * (∑ Q : Finpartition (univ : Finset (Fin (n - j))), ∏ C ∈ Q.parts, w #C) := by
    have hfilt : (univ.filter fun T : Finset (Fin n) ↦ #T = j) =
        powersetCard j (univ : Finset (Fin n)) := by
      ext T
      simp [mem_powersetCard]
    rw [hfilt]
    refine sum_congr rfl fun T hT ↦ ?_
    rw [(mem_powersetCard.mp hT).2]
  rw [hcongr, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- **Leibniz step recursion for Rota cumulants**: when `m 0 = 1`, for every `n : ℕ`,
`m (n + 1) = ∑ j ∈ range (n + 1), C(n, j) * k_{j + 1} * m (n - j)`. -/
theorem succ_eq_sum_choose_mul_rotaCumulantSeq {m : ℕ → R} (hm0 : m 0 = 1) (n : ℕ) :
    m (n + 1) =
      ∑ j ∈ range (n + 1), (n.choose j : R) * rotaCumulantSeq m (j + 1) * m (n - j) := by
  rw [apply_eq_sum_rotaCumulant m (Nat.succ_ne_zero n),
    sum_finpartition_succ_prod (rotaCumulantSeq m) n]
  refine sum_congr rfl fun j hj ↦ ?_
  congr 1
  by_cases hnj : n - j = 0
  · rw [hnj, hm0]
    have hsub : Subsingleton (Finpartition (univ : Finset (Fin 0))) := by
      refine ⟨fun P Q ↦ ?_⟩
      ext B
      refine ⟨fun hB ↦ False.elim ?_, fun hB ↦ False.elim ?_⟩
      · obtain ⟨x, _⟩ := P.nonempty_of_mem_parts hB; exact Fin.elim0 x
      · obtain ⟨x, _⟩ := Q.nonempty_of_mem_parts hB; exact Fin.elim0 x
    have huniv : (univ : Finset (Finpartition (univ : Finset (Fin 0)))) = {⊥} := by
      ext P; simp [Subsingleton.elim P ⊥]
    rw [huniv, sum_singleton]
    have hempty : (⊥ : Finpartition (univ : Finset (Fin 0))).parts = ∅ := by
      ext B; simp
    rw [hempty, prod_empty]
  · exact (apply_eq_sum_rotaCumulant m hnj).symm

/-- **Uniqueness of the Leibniz moment–cumulant recursion**: if `m 0 = 1` and a sequence
`κ : ℕ → R` satisfies `m (n + 1) = ∑ j ∈ range (n + 1), C(n, j) * κ (j + 1) * m (n - j)` for all
`n : ℕ`, then `κ (n + 1) = rotaCumulantSeq m (n + 1)` for every `n : ℕ`. -/
theorem eq_rotaCumulantSeq_of_succ_eq_sum_choose {m κ : ℕ → R} (hm0 : m 0 = 1)
    (hrec : ∀ n : ℕ, m (n + 1) = ∑ j ∈ range (n + 1), (n.choose j : R) * κ (j + 1) * m (n - j)) :
    ∀ n : ℕ, κ (n + 1) = rotaCumulantSeq m (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h1 := hrec n
    have h2 := succ_eq_sum_choose_mul_rotaCumulantSeq hm0 n
    rw [sum_range_succ] at h1 h2
    have hinit : (∑ j ∈ range n, (n.choose j : R) * κ (j + 1) * m (n - j)) =
        ∑ j ∈ range n, (n.choose j : R) * rotaCumulantSeq m (j + 1) * m (n - j) := by
      refine sum_congr rfl fun j hj ↦ ?_
      rw [ih j (mem_range.mp hj)]
    rw [hinit] at h1
    rw [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, hm0, mul_one] at h1 h2
    exact add_left_cancel (h1.symm.trans h2)

end RotaCumulants

section GramSubfamily

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Partition Gram matrix `(PaperLib.Finpartition.gramEntry R (N : R) P.1 Q.1)_{P, Q ∈ U}`
restricted to a finite subfamily `U : Finset (Finpartition (univ : Finset ι))`. -/
noncomputable def gramMatrixSubfamily (R : Type*) [Semiring R] (N : ℕ)
    (U : Finset (Finpartition (univ : Finset ι))) : Matrix U U R :=
  Matrix.of fun P Q ↦ PaperLib.Finpartition.gramEntry R (N : R) P.1 Q.1

/-- Matrix entry evaluation of `Finpartition.gramMatrixSubfamily`. -/
@[simp, grind =]
theorem gramMatrixSubfamily_apply {R : Type*} [Semiring R] (N : ℕ)
    (U : Finset (Finpartition (univ : Finset ι))) (P Q : U) :
    gramMatrixSubfamily R N U P Q = (N : R) ^ #(P.1 ⊔ Q.1).parts := by
  simp [gramMatrixSubfamily, PaperLib.Finpartition.gramEntry_def]

end GramSubfamily

section LindstromUpperSet

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- **Lindström's Gram determinant theorem on coarsening-closed upper sets**: for any upper set
`U : Finset (Finpartition (univ : Finset ι))` (`IsUpperSet (U : Set _)`),
`det (gramMatrixSubfamily R N U) = ∏ P ∈ U, (N.descFactorial #P.parts : R)`. -/
theorem det_gramMatrixSubfamily_of_isUpperSet (N : ℕ)
    {U : Finset (Finpartition (univ : Finset ι))}
    (hU : IsUpperSet (U : Set (Finpartition (univ : Finset ι)))) :
    (gramMatrixSubfamily R N U).det = ∏ P ∈ U, (N.descFactorial #P.parts : R) := by
  -- Prove over `ℤ` first via `(det A_ℤ)^2 = 1`, then push along `Int.castRingHom R`
  suffices hint : (gramMatrixSubfamily ℤ N U).det = ∏ P ∈ U, (N.descFactorial #P.parts : ℤ) by
    have hmap : (Int.castRingHom R).mapMatrix (gramMatrixSubfamily ℤ N U) =
        gramMatrixSubfamily R N U := by
      ext P Q
      simp [gramMatrixSubfamily, PaperLib.Finpartition.gramEntry_def]
    rw [← hmap, ← RingHom.map_det, hint]
    simp
  let A : Matrix U U ℤ := Matrix.of fun P Q ↦ if P.1 ≤ Q.1 then 1 else 0
  let M : Matrix U U ℤ := Matrix.of fun P Q ↦ IncidenceAlgebra.mu ℤ P.1 Q.1
  let D : Matrix U U ℤ := Matrix.diagonal fun τ : U ↦ (N.descFactorial #τ.1.parts : ℤ)
  have hAM : A * M = 1 := by
    ext P Q
    simp only [A, M, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Subtype.ext_iff]
    have hsumU : (∑ τ : U, (if P.1 ≤ τ.1 then (1 : ℤ) else 0) * IncidenceAlgebra.mu ℤ τ.1 Q.1) =
        ∑ τ ∈ U, (if P.1 ≤ τ then (1 : ℤ) else 0) * IncidenceAlgebra.mu ℤ τ Q.1 :=
      sum_coe_sort U fun τ ↦ (if P.1 ≤ τ then (1 : ℤ) else 0) * IncidenceAlgebra.mu ℤ τ Q.1
    have hsumIcc : (∑ τ ∈ U, (if P.1 ≤ τ then (1 : ℤ) else 0) * IncidenceAlgebra.mu ℤ τ Q.1) =
        ∑ τ ∈ Icc P.1 Q.1,
          (IncidenceAlgebra.zeta ℤ : IncidenceAlgebra ℤ _) P.1 τ *
            IncidenceAlgebra.mu ℤ τ Q.1 := by
      symm
      refine (sum_subset (fun τ hτ ↦ hU (mem_Icc.mp hτ).1 P.2) fun τ _ hnot ↦ ?_).trans ?_
      · rw [mem_Icc, not_and_or] at hnot
        rcases hnot with h1 | h2
        · simp [IncidenceAlgebra.zeta_apply, h1]
        · rw [IncidenceAlgebra.apply_eq_zero_of_not_le h2, mul_zero]
      · refine sum_congr rfl fun τ _ ↦ ?_
        rw [IncidenceAlgebra.zeta_apply]
    have hzm : ∑ τ ∈ Icc P.1 Q.1,
        (IncidenceAlgebra.zeta ℤ : IncidenceAlgebra ℤ _) P.1 τ * IncidenceAlgebra.mu ℤ τ Q.1 =
        if P.1 = Q.1 then 1 else 0 := by
      have h1 := congrFun
        (DFunLike.congr_fun
          (IncidenceAlgebra.zeta_mul_mu (𝕜 := ℤ) (α := Finpartition (univ : Finset ι))) P.1)
        Q.1
      rwa [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply] at h1
    rw [hsumU, hsumIcc, hzm]
  have hdetA_sq : A.det * A.det = 1 := by
    have hmul1 : A.det * M.det = 1 := by rw [← Matrix.det_mul, hAM, Matrix.det_one]
    have hu : IsUnit A.det := IsUnit.of_mul_eq_one M.det hmul1
    rcases Int.isUnit_iff.mp hu with h1 | hm1
    · simp [h1]
    · simp [hm1]
  have hG : gramMatrixSubfamily ℤ N U = A * D * A.transpose := by
    ext P Q
    simp only [gramMatrixSubfamily, A, D, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, Matrix.of_apply]
    rw [PaperLib.Finpartition.gramEntry_eq_sum_descFactorial]
    have hcollapse : ∀ τ : U,
        (∑ σ : U, (if P.1 ≤ σ.1 then (1 : ℤ) else 0) *
          if σ = τ then (N.descFactorial #σ.1.parts : ℤ) else 0) =
        (if P.1 ≤ τ.1 then (1 : ℤ) else 0) * (N.descFactorial #τ.1.parts : ℤ) := fun τ ↦ by
      rw [Fintype.sum_eq_single τ (fun σ hne ↦ by simp [hne])]
      simp
    simp_rw [hcollapse]
    rw [sum_coe_sort U (fun τ ↦ (if P.1 ≤ τ then (1 : ℤ) else 0) *
      (N.descFactorial #τ.parts : ℤ) * (if Q.1 ≤ τ then 1 else 0))]
    symm
    refine sum_subset (subset_univ U) fun τ _ hnotU ↦ ?_
    have hnotle : ¬ P.1 ≤ τ := fun hle ↦ hnotU (hU hle P.2)
    simp [hnotle]
  rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    mul_right_comm A.det D.det A.det, hdetA_sq, one_mul, Matrix.det_diagonal,
    prod_coe_sort U (fun P ↦ (N.descFactorial #P.parts : ℤ))]

/-- **Lindström's full partition-lattice Gram determinant formula**:
`det_{P, Q ∈ P(ι)} (N ^ #(P ⊔ Q).parts) = ∏ P, N.descFactorial #P.parts`. -/
theorem det_gramMatrixSubfamily_univ (N : ℕ) :
    (gramMatrixSubfamily R N (univ : Finset (Finpartition (univ : Finset ι)))).det =
      ∏ P : Finpartition (univ : Finset ι), (N.descFactorial #P.parts : R) :=
  det_gramMatrixSubfamily_of_isUpperSet N (fun _ _ _ _ ↦ mem_univ _)

end LindstromUpperSet

/-- Finset `P_even(ι)` of partitions of `univ : Finset ι` whose blocks all have even cardinality. -/
def evenBlockFinset (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Finset (Finpartition (univ : Finset ι)) :=
  univ.filter fun P ↦ ∀ B ∈ P.parts, Even #B

section EvenBlockLindstrom

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Membership characterization for `Finpartition.evenBlockFinset`. -/
@[simp, grind =]
theorem mem_evenBlockFinset_iff {P : Finpartition (univ : Finset ι)} :
    P ∈ evenBlockFinset ι ↔ ∀ B ∈ P.parts, Even #B := by
  simp [evenBlockFinset]

/-- Every coarsening of an even-block partition is an even-block partition (`evenBlockFinset` is an
upper set in `Finpartition univ`). -/
theorem isUpperSet_evenBlockFinset :
    IsUpperSet (evenBlockFinset ι : Set (Finpartition (univ : Finset ι))) := by
  intro P Q hPQ hP
  rw [mem_coe, mem_evenBlockFinset_iff] at hP ⊢
  intro B hB
  rw [← biUnion_subparts_of_le hPQ hB,
    card_biUnion (fun C₁ hC₁ C₂ hC₂ hne ↦ P.disjoint (subparts_subset_parts P B hC₁)
      (subparts_subset_parts P B hC₂) hne)]
  exact even_sum _ fun C hC ↦ hP C (subparts_subset_parts P B hC)

/-- **Lindström's even-partition Gram determinant formula**: on `evenBlockFinset ι`
($P_{\mathrm{even}}$), `det G = ∏ P ∈ P_even, N.descFactorial #P.parts`. -/
theorem det_gramMatrixSubfamily_evenBlockFinset (N : ℕ) :
    (gramMatrixSubfamily R N (evenBlockFinset ι)).det =
      ∏ P ∈ evenBlockFinset ι, (N.descFactorial #P.parts : R) :=
  det_gramMatrixSubfamily_of_isUpperSet N isUpperSet_evenBlockFinset

end EvenBlockLindstrom

section MonicGramPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Polynomial partition Gram matrix `(X ^ #(P.1 ⊔ Q.1).parts)_{P, Q ∈ D}` over `R[X]`. -/
noncomputable def gramPolyMatrix (R : Type*) [CommRing R]
    (D : Finset (Finpartition (univ : Finset ι))) : Matrix D D R[X] :=
  Matrix.of fun P Q ↦ (X : R[X]) ^ #(P.1 ⊔ Q.1).parts

variable {R : Type*} [CommRing R]

/-- Entry evaluation of `Finpartition.gramPolyMatrix`. -/
@[simp, grind =]
theorem gramPolyMatrix_apply (D : Finset (Finpartition (univ : Finset ι))) (P Q : D) :
    gramPolyMatrix R D P Q = (X : R[X]) ^ #(P.1 ⊔ Q.1).parts := by
  rfl

/-- Strict off-diagonal Leibniz exponent bound: for every non-identity permutation `σ ≠ 1` of a
partition subfamily `D`, `∑ P : D, #(P.1 ⊔ (σ P).1).parts < ∑ P : D, #P.1.parts`. -/
theorem sum_card_parts_sup_lt_of_ne_one {D : Finset (Finpartition (univ : Finset ι))}
    {σ : Equiv.Perm D} (hσ : σ ≠ 1) :
    (∑ P : D, #(P.1 ⊔ (σ P).1).parts) < ∑ P : D, #P.1.parts := by
  have hle_each : ∀ P : D, #(P.1 ⊔ (σ P).1).parts ≤ #P.1.parts :=
    fun P ↦ card_parts_le_of_le le_sup_left
  refine lt_of_le_of_ne (sum_le_sum fun P _ ↦ hle_each P) fun heq ↦ hσ ?_
  have hall_eq : ∀ P : D, #(P.1 ⊔ (σ P).1).parts = #P.1.parts := fun P ↦ by
    have h0 : ∑ Q : D, (#Q.1.parts - #(Q.1 ⊔ (σ Q).1).parts) = 0 := by
      have hadd : (∑ Q : D, (#Q.1.parts - #(Q.1 ⊔ (σ Q).1).parts)) +
          ∑ Q : D, #(Q.1 ⊔ (σ Q).1).parts = ∑ Q : D, #Q.1.parts := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun Q _ ↦ Nat.sub_add_cancel (hle_each Q)
      omega
    have hP0 := (sum_eq_zero_iff.mp h0) P (mem_univ P)
    have hPle := hle_each P
    omega
  have hsup_eq : ∀ P : D, P.1 ⊔ (σ P).1 = P.1 := fun P ↦
    (eq_of_le_of_card_parts_le le_sup_left (hall_eq P).ge).symm
  have hσ_le : ∀ P : D, (σ P).1 ≤ P.1 := fun P ↦
    le_sup_right.trans (hsup_eq P).le
  have hcard_ge : ∀ P : D, #P.1.parts ≤ #(σ P).1.parts := fun P ↦
    card_parts_le_of_le (hσ_le P)
  have hsum_perm : (∑ P : D, #(σ P).1.parts) = ∑ P : D, #P.1.parts :=
    Equiv.sum_comp σ fun P : D ↦ #P.1.parts
  have hall_card_eq : ∀ P : D, #(σ P).1.parts = #P.1.parts := fun P ↦ by
    have h0 : ∑ Q : D, (#(σ Q).1.parts - #Q.1.parts) = 0 := by
      have hadd : (∑ Q : D, (#(σ Q).1.parts - #Q.1.parts)) + ∑ Q : D, #Q.1.parts =
          ∑ Q : D, #(σ Q).1.parts := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun Q _ ↦ Nat.sub_add_cancel (hcard_ge Q)
      omega
    have hP0 := (sum_eq_zero_iff.mp h0) P (mem_univ P)
    have hPge := hcard_ge P
    omega
  refine Equiv.ext fun P ↦ Subtype.ext ?_
  exact eq_of_le_of_card_parts_le (hσ_le P) (hall_card_eq P).le

/-- **Monicity of the polynomial partition Gram determinant**: for any finite subfamily
`D : Finset (Finpartition (univ : Finset ι))`, `(gramPolyMatrix R D).det` is monic of degree
`∑ P ∈ D, #P.parts` (and in particular monic whenever `[Nontrivial R]`). -/
theorem monic_det_gramPolyMatrix (D : Finset (Finpartition (univ : Finset ι))) :
    (gramPolyMatrix R D).det.Monic ∧
      (Nontrivial R → (gramPolyMatrix R D).det.natDegree = ∑ P ∈ D, #P.parts) := by
  let degD : ℕ := ∑ P : D, #P.1.parts
  have hdeg_eq : degD = ∑ P ∈ D, #P.parts := sum_coe_sort D (fun P ↦ #P.parts)
  rw [Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm D,
      (∏ P : D, gramPolyMatrix R D (σ P) P) =
        (X : R[X]) ^ (∑ P : D, #(P.1 ⊔ (σ P).1).parts) := fun σ ↦ by
    simp only [gramPolyMatrix_apply, sup_comm]
    rw [← prod_pow_eq_pow_sum]
  simp_rw [hterm]
  have h1_mem : (1 : Equiv.Perm D) ∈ (univ : Finset (Equiv.Perm D)) := mem_univ 1
  rw [← add_sum_erase _ _ h1_mem]
  simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq, sup_idem]
  set rem : R[X] := ∑ σ ∈ univ.erase (1 : Equiv.Perm D),
    Equiv.Perm.sign σ • (X : R[X]) ^ (∑ P : D, #(P.1 ⊔ (σ P).1).parts)
  by_cases hnt : Nontrivial R
  · have hrem_lt : ∀ σ ∈ univ.erase (1 : Equiv.Perm D),
        (Equiv.Perm.sign σ • (X : R[X]) ^ (∑ P : D, #(P.1 ⊔ (σ P).1).parts)).degree <
          ((X : R[X]) ^ degD).degree := by
      intro σ hσ
      have hne : σ ≠ 1 := (mem_erase.mp hσ).1
      have hlt := sum_card_parts_sup_lt_of_ne_one hne
      calc
        (Equiv.Perm.sign σ • (X : R[X]) ^ (∑ P : D, #(P.1 ⊔ (σ P).1).parts)).degree
          ≤ ((X : R[X]) ^ (∑ P : D, #(P.1 ⊔ (σ P).1).parts)).degree := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
              simp [hs, Units.smul_def]
        _ = ((∑ P : D, #(P.1 ⊔ (σ P).1).parts : ℕ) : WithBot ℕ) := degree_X_pow _
        _ < (degD : WithBot ℕ) := WithBot.coe_lt_coe.mpr hlt
        _ = ((X : R[X]) ^ degD).degree := (degree_X_pow degD).symm
    have hdeg_rem : rem.degree < ((X : R[X]) ^ degD).degree := by
      refine (degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (by rw [degree_X_pow]; exact WithBot.bot_lt_coe degD)]
      exact hrem_lt
    have hmonic : ((X : R[X]) ^ degD + rem).Monic :=
      (monic_X_pow degD).add_of_left hdeg_rem
    have hnat : ((X : R[X]) ^ degD + rem).natDegree = degD := by
      rw [natDegree_add_eq_left_of_degree_lt hdeg_rem, natDegree_X_pow]
    exact ⟨hmonic, fun _ ↦ hnat.trans hdeg_eq⟩
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
    exact ⟨Subsingleton.elim _ _, fun h ↦ False.elim (hnt h)⟩

/-- Over any nontrivial commutative ring `R`, the polynomial Gram determinant on `D` has exact
`natDegree` equal to `∑ P ∈ D, #P.parts`. -/
theorem natDegree_det_gramPolyMatrix [Nontrivial R]
    (D : Finset (Finpartition (univ : Finset ι))) :
    (gramPolyMatrix R D).det.natDegree = ∑ P ∈ D, #P.parts :=
  (monic_det_gramPolyMatrix D).2 ‹_›

end MonicGramPolynomial

end Finpartition
