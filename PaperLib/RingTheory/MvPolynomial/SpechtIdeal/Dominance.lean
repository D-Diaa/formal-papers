module

public import PaperLib.RingTheory.MvPolynomial.SpechtIdeal.Defs
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance

import TauCeti.Combinatorics.Enumerative.Partition.BoxMove
import TauCeti.Combinatorics.Young.Dominance

/-!
# Dominance Order and Vanishing Loci of Polynomial Specht Ideals

Over a commutative ring `R`, this module proves the dominance monotonicity of classical polynomial
Specht ideals `PaperLib.MvPolynomial.spechtIdeal R μ ≤ PaperLib.MvPolynomial.spechtIdeal R ν`
whenever `ν.Dominates μ`, characterizes the affine vanishing locus
`MvPolynomial.zeroLocus K (PaperLib.MvPolynomial.spechtIdeal K μ)` over a field `K` via the
coordinate-coincidence partition `PaperLib.Nat.Partition.orbitType y`, and establishes the three-way
equivalence between dominance, ideal inclusion, and reverse inclusion of zero loci over any
infinite field.

## Main declarations

- `PaperLib.MvPolynomial.vandermondeFinset_insert_eq`,
  `PaperLib.MvPolynomial.vandermondeFinset_insert`,
  `PaperLib.MvPolynomial.vandermondeFinset_eq_sum_erase_mul_eval`,
  `PaperLib.MvPolynomial.vandermondeFinset_mul_mem_span_move`: cofactor expansion and column-move
  ideal membership for subset Vandermonde polynomials.
- `PaperLib.MvPolynomial.spechtIdeal_mono_of_dominates`: contravariant monotonicity of
  `spechtIdeal` under dominance over any commutative ring `R`.
- `PaperLib.Nat.Partition.orbitType`, `PaperLib.Nat.Partition.orbitType_parts`,
  `PaperLib.Nat.Partition.orbitType_comp_equiv`, `PaperLib.Nat.Partition.exists_orbitType_eq`,
  `PaperLib.Nat.Partition.exists_tableau_fiber_orbitType`: the coordinate-coincidence partition of
  a vector and its equal-value fiber tableaux.
- `PaperLib.MvPolynomial.mem_zeroLocus_spechtIdeal_iff`,
  `PaperLib.MvPolynomial.zeroLocus_spechtIdeal`,
  `PaperLib.MvPolynomial.spechtIdeal_dominates_tfae`: exact vanishing locus over any field and
  three-way dominance equivalence over any infinite field.
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial
open Finset TauCeti

section VandermondeMove

/-- Inserting an element `a ∉ B` multiplies `vandermondeFinset R B` by `∏ b ∈ B, (X a - X b)`,
yielding `vandermondeFinset R (insert a B)` up to the explicit sign
`(-1 : ℤˣ) ^ (B.filter (a < ·)).card`. -/
theorem vandermondeFinset_insert_eq (R : Type*) [CommRing R] {σ : Type*} [LinearOrder σ]
    {B : Finset σ} {a : σ} (ha : a ∉ B) :
    (∏ b ∈ B, (X a - X b)) * vandermondeFinset R B =
      ((-1 : ℤˣ) ^ (B.filter (a < ·)).card) • vandermondeFinset R (insert a B) := by
  let sGt := B.filter (a < ·)
  let ε : ℤˣ := (-1) ^ sGt.card
  change (∏ b ∈ B, (X a - X b)) * vandermondeFinset R B =
    ε • vandermondeFinset R (insert a B)
  have hgt_eq : (insert a B).filter (a < ·) = sGt := by
    rw [Finset.filter_insert, ite_eq_right (fun h ↦ (lt_irrefl a h).elim)]
  have hprod_gt : ∏ j ∈ (insert a B).filter (a < ·), (X j - X a : MvPolynomial σ R) =
      ε • ∏ b ∈ sGt, (X a - X b) := by
    rw [hgt_eq, Units.smul_def, zsmul_eq_mul, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
    calc ∏ j ∈ sGt, (X j - X a : MvPolynomial σ R)
        = ∏ j ∈ sGt, -(X a - X j) := Finset.prod_congr rfl fun j _ ↦ by ring
      _ = (-1) ^ sGt.card * ∏ b ∈ sGt, (X a - X b) := by
          rw [Finset.prod_neg]
  have hprod_B :
      ∏ i ∈ B, ∏ j ∈ (insert a B).filter (i < ·), (X j - X i : MvPolynomial σ R) =
        (∏ b ∈ B.filter (· < a), (X a - X b)) * vandermondeFinset R B := by
    have hinner : ∀ i ∈ B,
        ∏ j ∈ (insert a B).filter (i < ·), (X j - X i : MvPolynomial σ R) =
          (if i < a then (X a - X i) else 1) * ∏ j ∈ B.filter (i < ·), (X j - X i) := by
      intro i _
      rw [Finset.filter_insert]
      split_ifs with hia
      · rw [Finset.prod_insert (by simp [ha])]
      · rw [one_mul]
    calc ∏ i ∈ B, ∏ j ∈ (insert a B).filter (i < ·), (X j - X i : MvPolynomial σ R)
        = ∏ i ∈ B, ((if i < a then (X a - X i) else 1) *
            ∏ j ∈ B.filter (i < ·), (X j - X i)) := Finset.prod_congr rfl hinner
      _ = (∏ i ∈ B, if i < a then (X a - X i) else 1) *
            ∏ i ∈ B, ∏ j ∈ B.filter (i < ·), (X j - X i) := Finset.prod_mul_distrib
      _ = (∏ b ∈ B.filter (· < a), (X a - X b)) * vandermondeFinset R B := by
          rw [Finset.prod_filter, vandermondeFinset_def]
  have hfilt : sGt = B.filter (fun b ↦ ¬ b < a) := by
    ext b
    simp only [sGt, Finset.mem_filter, and_congr_right_iff]
    intro hb
    have hne : b ≠ a := fun h ↦ ha (h ▸ hb)
    exact ⟨fun h ↦ h.asymm, fun h ↦ lt_of_le_of_ne (le_of_not_gt h) hne.symm⟩
  have hpart : (∏ b ∈ sGt, (X a - X b : MvPolynomial σ R)) *
      (∏ b ∈ B.filter (· < a), (X a - X b)) = ∏ b ∈ B, (X a - X b) := by
    rw [hfilt, mul_comm]
    exact Finset.prod_filter_mul_prod_filter_not B (· < a) (fun b ↦ (X a - X b))
  have hins : vandermondeFinset R (insert a B) =
      ε • ((∏ b ∈ B, (X a - X b)) * vandermondeFinset R B) := by
    rw [vandermondeFinset_def, Finset.prod_insert ha, hprod_gt, hprod_B, smul_mul_assoc,
      ← mul_assoc, hpart]
  have hε2 : ε * ε = 1 := by
    simp only [ε, ← mul_pow]
    simp
  rw [hins, smul_smul, hε2, one_smul]

/-- Inserting an element `a ∉ B` multiplies `vandermondeFinset R B` by `∏ b ∈ B, (X a - X b)` up
to a sign `ε : ℤˣ`. -/
theorem vandermondeFinset_insert (R : Type*) [CommRing R] {σ : Type*} [LinearOrder σ]
    {B : Finset σ} {a : σ} (ha : a ∉ B) :
    ∃ ε : ℤˣ, (∏ b ∈ B, (X a - X b)) * vandermondeFinset R B =
      ε • vandermondeFinset R (insert a B) :=
  ⟨(-1 : ℤˣ) ^ (B.filter (a < ·)).card, vandermondeFinset_insert_eq R ha⟩

/-- Cofactor expansion of `vandermondeFinset R A` against any monic polynomial `g` of degree
`A.card - 1` over `MvPolynomial σ R`. -/
theorem vandermondeFinset_eq_sum_erase_mul_eval (R : Type*) [CommRing R]
    {σ : Type*} [LinearOrder σ] {p : ℕ} (A : Finset σ) (hcard : A.card = p + 1)
    (g : Polynomial (MvPolynomial σ R)) (hg : g.Monic) (hdeg : g.natDegree = p) :
    vandermondeFinset R A =
      ∑ k : Fin (p + 1), (-1 : MvPolynomial σ R) ^ (k.1 + p) *
        g.eval (X (A.orderIsoOfFin hcard k).1) *
        vandermondeFinset R (A.erase (A.orderIsoOfFin hcard k).1) := by
  classical
  let a : Fin (p + 1) → σ := fun i ↦ (A.orderIsoOfFin hcard i).1
  let M : Matrix (Fin (p + 1)) (Fin (p + 1)) (MvPolynomial σ R) :=
    Matrix.vandermonde fun i ↦ X (a i)
  let c : Fin (p + 1) → MvPolynomial σ R := fun j ↦ g.coeff j.1
  have hM_det : vandermondeFinset R A = M.det := vandermondeFinset_eq_det_of_card A hcard
  have hc_last : c (Fin.last p) = 1 := by
    have hlead : g.leadingCoeff = 1 := hg.leadingCoeff
    rw [Polynomial.leadingCoeff, hdeg] at hlead
    simpa [c, Fin.val_last] using hlead
  have hcol_eval : (fun k : Fin (p + 1) ↦ ∑ j : Fin (p + 1), c j • M k j) =
      fun k ↦ g.eval (X (a k)) := by
    funext k
    simp only [c, M, Matrix.vandermonde_apply, smul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ g.coeff j * (X (a k)) ^ j)]
    exact (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg.le) (X (a k))).symm
  let M' := M.updateCol (Fin.last p) (fun k ↦ g.eval (X (a k)))
  have hdet_eq : M.det = M'.det := by
    have h := Matrix.det_updateCol_sum M (Fin.last p) c
    rw [hcol_eval, hc_last, one_smul] at h
    exact h.symm
  rw [hM_det, hdet_eq, Matrix.det_succ_column M' (Fin.last p)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hval_last : (Fin.last p).1 = p := Fin.val_last p
  have hcol_k : M' k (Fin.last p) = g.eval (X (a k)) := by
    simp [M', Matrix.updateCol_self]
  let B := A.erase (a k)
  have hmem_k : a k ∈ A := (A.orderIsoOfFin hcard k).2
  have hB : B.card = p := by
    rw [Finset.card_erase_of_mem hmem_k, hcard, Nat.add_sub_cancel]
  have hsub_eq : M'.submatrix k.succAbove (Fin.last p).succAbove =
      Matrix.vandermonde (fun i : Fin p ↦ (X (B.orderIsoOfFin hB i).1 : MvPolynomial σ R)) := by
    have hfun : (fun i : Fin p ↦ a (k.succAbove i)) =
        fun i : Fin p ↦ (B.orderIsoOfFin hB i).1 := by
      have hmem_sub : ∀ i : Fin p, a (k.succAbove i) ∈ B := fun i ↦ by
        refine Finset.mem_erase.mpr ⟨?_, (A.orderIsoOfFin hcard (k.succAbove i)).2⟩
        intro heq
        have hinj := (A.orderIsoOfFin hcard).injective (Subtype.ext heq)
        exact Fin.succAbove_ne k i hinj
      have hmono_sub : StrictMono (fun i : Fin p ↦ a (k.succAbove i)) :=
        fun _ _ h ↦ (A.orderIsoOfFin hcard).strictMono (Fin.strictMono_succAbove k h)
      funext i
      have hu := congrFun (Finset.orderEmbOfFin_unique hB hmem_sub hmono_sub) i
      simpa [Finset.coe_orderIsoOfFin_apply] using hu
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, M',
      Matrix.updateCol_ne (Fin.castSucc_lt_last j).ne, M, Matrix.vandermonde_apply,
      Fin.val_castSucc]
    rw [congrFun hfun i]
  rw [hval_last, hcol_k, hsub_eq, ← vandermondeFinset_eq_det_of_card B hB]

/-- **Column-move span inclusion**: for disjoint `A` and `B` with `B.card < A.card`,
`vandermondeFinset R A * vandermondeFinset R B` lies in the ideal generated by all single-element
moves `vandermondeFinset R (A.erase a) * vandermondeFinset R (insert a B)` for `a ∈ A`. -/
theorem vandermondeFinset_mul_mem_span_move (R : Type*) [CommRing R]
    {σ : Type*} [LinearOrder σ] {A B : Finset σ} (hdisj : Disjoint A B)
    (hcard : B.card < A.card) :
    vandermondeFinset R A * vandermondeFinset R B ∈
      Ideal.span {q : MvPolynomial σ R |
        ∃ a ∈ A, q = vandermondeFinset R (A.erase a) * vandermondeFinset R (insert a B)} := by
  classical
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · have hzero : vandermondeFinset R A * vandermondeFinset R B = 0 := Subsingleton.elim _ 0
    rw [hzero]
    exact Ideal.zero_mem _
  · let p : ℕ := A.card - 1
    have hA_card : A.card = p + 1 := by omega
    let g : Polynomial (MvPolynomial σ R) :=
      Polynomial.X ^ (p - B.card) * ∏ b ∈ B, (Polynomial.X - Polynomial.C (X b))
    have hg_monic_prod :
        (∏ b ∈ B, (Polynomial.X - Polynomial.C (X b : MvPolynomial σ R))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun b _ ↦ Polynomial.monic_X_sub_C _
    have hg : g.Monic := (Polynomial.monic_X_pow (p - B.card)).mul hg_monic_prod
    have hdeg : g.natDegree = p := by
      dsimp only [g]
      rw [(Polynomial.monic_X_pow (p - B.card)).natDegree_mul hg_monic_prod,
        Polynomial.natDegree_X_pow, Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
      omega
    rw [vandermondeFinset_eq_sum_erase_mul_eval R A hA_card g hg hdeg, Finset.sum_mul]
    refine Ideal.sum_mem _ fun k _ ↦ ?_
    let a : σ := (A.orderIsoOfFin hA_card k).1
    have ha_A : a ∈ A := (A.orderIsoOfFin hA_card k).2
    have ha_B : a ∉ B := Finset.disjoint_left.mp hdisj ha_A
    obtain ⟨ε, hε⟩ := vandermondeFinset_insert R ha_B
    have heval : g.eval (X a) =
        (X a) ^ (p - B.card) * ∏ b ∈ B, (X a - X b : MvPolynomial σ R) := by
      simp [g, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_prod]
    have hterm :
        (-1 : MvPolynomial σ R) ^ (k.1 + p) * g.eval (X a) *
            vandermondeFinset R (A.erase a) * vandermondeFinset R B =
          ((-1 : MvPolynomial σ R) ^ (k.1 + p) * (X a) ^ (p - B.card) *
              (ε : MvPolynomial σ R)) *
            (vandermondeFinset R (A.erase a) * vandermondeFinset R (insert a B)) := by
      rw [heval]
      have hmul : (∏ b ∈ B, (X a - X b : MvPolynomial σ R)) * vandermondeFinset R B =
          (ε : MvPolynomial σ R) * vandermondeFinset R (insert a B) := by
        simpa [Units.smul_def, zsmul_eq_mul] using hε
      linear_combination (X a ^ (p - B.card) * (-1) ^ (k.1 + p) *
        vandermondeFinset R (A.erase a)) * hmul
    rw [hterm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a, ha_A, rfl⟩)

end VandermondeMove

section DominanceInclusion

private lemma map_colLen_ofPartition {n : ℕ} (μ : n.Partition) :
    (Finset.univ.val.map fun j : Fin ((YoungDiagram.ofPartition μ).rowLen 0) ↦
      (YoungDiagram.ofPartition μ).colLen j.1) = μ.conjugate.parts := by
  let D := YoungDiagram.ofPartition μ
  have himg : (Finset.univ : Finset (Fin (D.rowLen 0))).map ⟨Fin.val, Fin.val_injective⟩ =
      Finset.range (D.rowLen 0) := by
    ext k
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Finset.mem_range]
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun hk ↦ ⟨⟨k, hk⟩, rfl⟩⟩
  have hval : (Finset.univ : Finset (Fin (D.rowLen 0))).val.map Fin.val =
      (Finset.range (D.rowLen 0)).val := by
    simpa [Finset.map_val] using congrArg Finset.val himg
  calc (Finset.univ.val.map fun j : Fin (D.rowLen 0) ↦ D.colLen j.1)
      = (Finset.univ.val.map Fin.val).map D.colLen :=
          (Multiset.map_map D.colLen Fin.val Finset.univ.val).symm
    _ = (Finset.range (D.rowLen 0)).val.map D.colLen := by rw [hval]
    _ = (Finset.range (D.transpose.colLen 0)).val.map D.transpose.rowLen := by
          simp [D]
    _ = (D.transpose.rowLens : Multiset ℕ) := (_root_.YoungDiagram.coe_rowLens D.transpose).symm
    _ = ((YoungDiagram.ofPartition μ.conjugate).rowLens : Multiset ℕ) := by
          rw [YoungDiagram.ofPartition_conjugate]
    _ = μ.conjugate.parts := by
          rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]

private lemma prod_vandermondeFinset_mem_spechtIdeal_of_multiset_card
    (R : Type*) [CommRing R] {n : ℕ} (μ : n.Partition)
    {ι : Type*} [Fintype ι] (S : ι → Finset (Fin n))
    (hdisj : Pairwise fun i₁ i₂ ↦ Disjoint (S i₁) (S i₂))
    (hparts : (Finset.univ.val.map fun i ↦ (S i).card) = μ.conjugate.parts) :
    (∏ i, vandermondeFinset R (S i)) ∈ spechtIdeal R μ := by
  classical
  let D := YoungDiagram.ofPartition μ
  have heq : (Finset.univ.val.map fun j : Fin (D.rowLen 0) ↦ D.colLen j.1) =
      Finset.univ.val.map fun i ↦ (S i).card :=
    (map_colLen_ofPartition μ).trans hparts.symm
  have hfib : ∀ k : ℕ, Fintype.card {j : Fin (D.rowLen 0) // D.colLen j.1 = k} =
      Fintype.card {i : ι // (S i).card = k} := fun k ↦ by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have hcnt := congrArg (Multiset.count k) heq
    rw [Multiset.count_map, Multiset.count_map] at hcnt
    simp_rw [eq_comm (a := k), ← Finset.filter_val, Finset.card_val] at hcnt
    exact hcnt
  let e : Fin (D.rowLen 0) ≃ ι :=
    (Equiv.sigmaFiberEquiv fun j : Fin (D.rowLen 0) ↦ D.colLen j.1).symm.trans
      ((Equiv.sigmaCongrRight fun k ↦ Fintype.equivOfCardEq (hfib k)).trans
        (Equiv.sigmaFiberEquiv fun i : ι ↦ (S i).card))
  have he_card : ∀ j : Fin (D.rowLen 0), (S (e j)).card = D.colLen j.1 := fun j ↦ by
    have he_eq : e j = ((Fintype.equivOfCardEq (hfib (D.colLen j.1))) ⟨j, rfl⟩).1 := rfl
    rw [he_eq, ((Fintype.equivOfCardEq (hfib (D.colLen j.1))) ⟨j, rfl⟩).2]
  have hdisj' : Pairwise fun j₁ j₂ ↦ Disjoint (S (e j₁)) (S (e j₂)) :=
    fun _ _ hne ↦ hdisj (e.injective.ne hne)
  have hmem := prod_vandermondeFinset_mem_spechtIdeal_of_pairwiseDisjoint R μ
    (fun j ↦ S (e j)) hdisj' he_card
  rwa [Fintype.prod_equiv e _ (fun i ↦ vandermondeFinset R (S i)) fun _ ↦ rfl] at hmem

private lemma map_colFinset_card {n : ℕ} (ξ : n.Partition)
    (T : YoungTableau (YoungDiagram.ofPartition ξ.conjugate)) :
    (Finset.univ.val.map fun j ↦ (colFinset ξ.conjugate T j).card) = ξ.parts := by
  have hcard_eq : (fun j ↦ (colFinset ξ.conjugate T j).card) =
      fun j : Fin ((YoungDiagram.ofPartition ξ.conjugate).rowLen 0) ↦
        (YoungDiagram.ofPartition ξ.conjugate).colLen j.1 :=
    funext fun j ↦ card_colFinset ξ.conjugate T j
  rw [hcard_eq, map_colLen_ofPartition ξ.conjugate, _root_.Nat.Partition.conjugate_conjugate]

private lemma spechtIdeal_conjugate_le_of_boxMove_zero (R : Type*) [CommRing R] {n : ℕ}
    {ξ₁ ξ₂ : n.Partition} {T : YoungTableau (YoungDiagram.ofPartition ξ₂.conjugate)}
    {a : ℕ} (ha : 0 < a) (hmove0 : ξ₂.parts + {a, 1} = ξ₁.parts + {a + 1}) :
    (∏ j, vandermondeFinset R (colFinset ξ₂.conjugate T j)) ∈ spechtIdeal R ξ₁.conjugate := by
  classical
  let D₂ := YoungDiagram.ofPartition ξ₂.conjugate
  let S₂ : Fin (D₂.rowLen 0) → Finset (Fin n) := colFinset ξ₂.conjugate T
  have hdisj₂ : Pairwise fun j₁ j₂ ↦ Disjoint (S₂ j₁) (S₂ j₂) :=
    fun _ _ hne ↦ disjoint_colFinset ξ₂.conjugate T hne
  have hparts₂ : (Finset.univ.val.map fun j ↦ (S₂ j).card) = ξ₂.parts :=
    map_colFinset_card ξ₂ T
  have ha1_mem : a + 1 ∈ ξ₂.parts := by
    have hrhs : a + 1 ∈ ξ₁.parts + ({a + 1} : Multiset ℕ) :=
      Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))
    rw [← hmove0, Multiset.mem_add] at hrhs
    exact hrhs.resolve_right <| by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
      omega
  obtain ⟨j₁, -, hj₁_card⟩ := Multiset.mem_map.mp (hparts₂ ▸ ha1_mem)
  have hmem_span := vandermondeFinset_mul_mem_span_move R
    (Finset.disjoint_empty_right (S₂ j₁)) (by rw [Finset.card_empty, hj₁_card]; omega)
  let P_rest := ∏ j ∈ Finset.univ.erase j₁, vandermondeFinset R (S₂ j)
  have hprod_split : (∏ j, vandermondeFinset R (S₂ j)) =
      (vandermondeFinset R (S₂ j₁) * vandermondeFinset R ∅) * P_rest := by
    rw [vandermondeFinset_empty, mul_one,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁)]
  rw [hprod_split]
  refine Submodule.span_induction (p := fun q _ ↦ q * P_rest ∈ spechtIdeal R ξ₁.conjugate)
    ?_ (by simp) (fun x y _ _ hx hy ↦ by rw [add_mul]; exact Ideal.add_mem _ hx hy)
    (fun c x _ hx ↦ by rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c hx) hmem_span
  rintro q ⟨x, hx, rfl⟩
  let S' : Option (Fin (D₂.rowLen 0)) → Finset (Fin n) := fun u ↦ match u with
    | none => insert x ∅
    | some j => if j = j₁ then (S₂ j₁).erase x else S₂ j
  have hdisj' : Pairwise fun u₁ u₂ ↦ Disjoint (S' u₁) (S' u₂) := by
    rintro (_ | j) (_ | j') hne
    · exact absurd rfl hne
    · dsimp [S']
      split_ifs with hj
      · exact Finset.disjoint_singleton_left.mpr (hj ▸ Finset.notMem_erase x (S₂ j₁))
      · exact Finset.disjoint_singleton_left.mpr fun hx' ↦
          Finset.disjoint_left.mp (hdisj₂ (Ne.symm hj)) hx hx'
    · dsimp [S']
      split_ifs with hj
      · exact Finset.disjoint_singleton_right.mpr (hj ▸ Finset.notMem_erase x (S₂ j₁))
      · exact Finset.disjoint_singleton_right.mpr fun hx' ↦
          Finset.disjoint_left.mp (hdisj₂ (Ne.symm hj)) hx hx'
    · have hjne : j ≠ j' := fun h ↦ hne (congrArg some h)
      by_cases hj : j = j₁ <;> by_cases hj' : j' = j₁
      · exact absurd (hj.trans hj'.symm) hjne
      · simp only [S', hj, hj', ↓reduceIte]
        rw [← hj]
        exact (hdisj₂ hjne).mono_left (Finset.erase_subset _ _)
      · simp only [S', hj, hj', ↓reduceIte]
        rw [← hj']
        exact (hdisj₂ hjne).mono_right (Finset.erase_subset _ _)
      · simp only [S', hj, hj', ↓reduceIte]
        exact hdisj₂ hjne
  have hparts' : (Finset.univ.val.map fun u ↦ (S' u).card) = ξ₁.conjugate.conjugate.parts := by
    rw [_root_.Nat.Partition.conjugate_conjugate]
    have huniv_opt : (Finset.univ : Finset (Option (Fin (D₂.rowLen 0)))) =
        insert none ((Finset.univ : Finset (Fin (D₂.rowLen 0))).map
          ⟨some, Option.some_injective _⟩) := by
      ext u
      cases u <;> simp
    have hmap_opt :
        (Finset.univ.val.map fun u : Option (Fin (D₂.rowLen 0)) ↦ (S' u).card) =
          1 ::ₘ (Finset.univ.val.map fun j ↦ (S' (some j)).card) := by
      rw [huniv_opt, Finset.insert_val_of_notMem (by simp), Multiset.map_cons, Finset.map_val,
        Multiset.map_map]
      congr 1
    have h1 : (Finset.univ.val.map fun j ↦ (S' (some j)).card) =
        a ::ₘ ((Finset.univ.val.erase j₁).map fun j ↦ (S₂ j).card) := by
      have hj₁_mem : j₁ ∈ (Finset.univ : Finset (Fin (D₂.rowLen 0))).val := Finset.mem_univ j₁
      conv_lhs => rw [← Multiset.cons_erase hj₁_mem, Multiset.map_cons]
      congr 1
      · simp [S', Finset.card_erase_of_mem hx, hj₁_card]
      · refine Multiset.map_congr rfl fun j hj ↦ ?_
        have hne : j ≠ j₁ := ((Multiset.Nodup.mem_erase_iff (Finset.nodup _)).mp hj).1
        simp [S', hne]
    have h2 : ξ₂.parts =
        (a + 1) ::ₘ ((Finset.univ.val.erase j₁).map fun j ↦ (S₂ j).card) := by
      have hj₁_mem : j₁ ∈ (Finset.univ : Finset (Fin (D₂.rowLen 0))).val := Finset.mem_univ j₁
      rw [← hparts₂]
      conv_lhs => rw [← Multiset.cons_erase hj₁_mem, Multiset.map_cons, hj₁_card]
    have hsum_eq : (Finset.univ.val.map fun u ↦ (S' u).card) + {a + 1} = ξ₁.parts + {a + 1} := by
      rw [← hmove0, hmap_opt, h1, h2]
      ext k
      simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_cons,
        Multiset.count_singleton]
      ring
    exact add_right_cancel hsum_eq
  have hmem' := prod_vandermondeFinset_mem_spechtIdeal_of_multiset_card R ξ₁.conjugate S'
    hdisj' hparts'
  have hprod_eq : (∏ u : Option (Fin (D₂.rowLen 0)), vandermondeFinset R (S' u)) =
      (vandermondeFinset R ((S₂ j₁).erase x) * vandermondeFinset R (insert x ∅)) * P_rest := by
    rw [Fintype.prod_option]
    have hprod_some : (∏ j : Fin (D₂.rowLen 0), vandermondeFinset R (S' (some j))) =
        vandermondeFinset R ((S₂ j₁).erase x) * P_rest := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁)]
      congr 1
      · simp [S']
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : j ≠ j₁ := (Finset.mem_erase.mp hj).1
        simp [S', hne]
    rw [hprod_some]
    dsimp [S']
    ring
  rwa [hprod_eq] at hmem'

private lemma spechtIdeal_conjugate_le_of_boxMove_pos (R : Type*) [CommRing R] {n : ℕ}
    {ξ₁ ξ₂ : n.Partition} {T : YoungTableau (YoungDiagram.ofPartition ξ₂.conjugate)}
    {a b : ℕ} (hba : b < a)
    (hmove' : ξ₂.parts + {a, b + 1} = ξ₁.parts + {a + 1, b}) :
    (∏ j, vandermondeFinset R (colFinset ξ₂.conjugate T j)) ∈ spechtIdeal R ξ₁.conjugate := by
  classical
  let D₂ := YoungDiagram.ofPartition ξ₂.conjugate
  let S₂ : Fin (D₂.rowLen 0) → Finset (Fin n) := colFinset ξ₂.conjugate T
  have hdisj₂ : Pairwise fun j₁ j₂ ↦ Disjoint (S₂ j₁) (S₂ j₂) :=
    fun _ _ hne ↦ disjoint_colFinset ξ₂.conjugate T hne
  have hparts₂ : (Finset.univ.val.map fun j ↦ (S₂ j).card) = ξ₂.parts :=
    map_colFinset_card ξ₂ T
  have ha1_mem : a + 1 ∈ ξ₂.parts := by
    have hrhs : a + 1 ∈ ξ₁.parts + ({a + 1, b} : Multiset ℕ) :=
      Multiset.mem_add.mpr (Or.inr (by simp))
    rw [← hmove', Multiset.mem_add] at hrhs
    exact hrhs.resolve_right <| by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
      omega
  have hb_mem : b ∈ ξ₂.parts := by
    have hrhs : b ∈ ξ₁.parts + ({a + 1, b} : Multiset ℕ) :=
      Multiset.mem_add.mpr (Or.inr (by simp))
    rw [← hmove', Multiset.mem_add] at hrhs
    exact hrhs.resolve_right <| by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
      omega
  obtain ⟨j₁, -, hj₁_card⟩ := Multiset.mem_map.mp (hparts₂ ▸ ha1_mem)
  obtain ⟨j₂, -, hj₂_card⟩ := Multiset.mem_map.mp (hparts₂ ▸ hb_mem)
  have hj₁₂ : j₁ ≠ j₂ := fun h ↦ by
    have heq : (S₂ j₁).card = (S₂ j₂).card := congrArg (fun j ↦ (S₂ j).card) h
    omega
  have hmem_span := vandermondeFinset_mul_mem_span_move R (hdisj₂ hj₁₂)
    (by rw [hj₁_card, hj₂_card]; omega)
  let restFin : Finset (Fin (D₂.rowLen 0)) := (Finset.univ.erase j₁).erase j₂
  let P_rest := ∏ j ∈ restFin, vandermondeFinset R (S₂ j)
  have hprod_split : (∏ j, vandermondeFinset R (S₂ j)) =
      (vandermondeFinset R (S₂ j₁) * vandermondeFinset R (S₂ j₂)) * P_rest := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁),
      ← Finset.mul_prod_erase (Finset.univ.erase j₁) _
        (Finset.mem_erase.mpr ⟨hj₁₂.symm, Finset.mem_univ _⟩)]
    ring
  rw [hprod_split]
  refine Submodule.span_induction (p := fun q _ ↦ q * P_rest ∈ spechtIdeal R ξ₁.conjugate)
    ?_ (by simp) (fun x y _ _ hx hy ↦ by rw [add_mul]; exact Ideal.add_mem _ hx hy)
    (fun c x _ hx ↦ by rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c hx) hmem_span
  rintro q ⟨x, hx, rfl⟩
  let S' : Fin (D₂.rowLen 0) → Finset (Fin n) := fun j ↦
    if j = j₁ then (S₂ j₁).erase x else if j = j₂ then insert x (S₂ j₂) else S₂ j
  have hsub : ∀ {u : Fin (D₂.rowLen 0)}, u ≠ j₂ → S' u ⊆ S₂ u := by
    intro u hu
    by_cases hu₁ : u = j₁
    · simp only [S', hu₁, ↓reduceIte]
      exact Finset.erase_subset _ _
    · simp only [S', hu₁, hu, ↓reduceIte, Subset.rfl]
  have hnot : ∀ {u : Fin (D₂.rowLen 0)}, u ≠ j₂ → x ∉ S' u := by
    intro u hu
    by_cases hu₁ : u = j₁
    · simp only [S', hu₁, ↓reduceIte]
      exact Finset.notMem_erase x _
    · simp only [S', hu₁, hu, ↓reduceIte]
      exact fun hx' ↦ Finset.disjoint_left.mp (hdisj₂ (Ne.symm hu₁)) hx hx'
  have hdisj' : Pairwise fun j j' ↦ Disjoint (S' j) (S' j') := by
    intro j j' hne
    by_cases hj₂ : j = j₂
    · have hj'₂ : j' ≠ j₂ := fun h ↦ hne (hj₂.trans h.symm)
      rw [hj₂]
      simp only [S', hj₁₂.symm, ↓reduceIte]
      exact Finset.disjoint_insert_left.mpr
        ⟨hnot hj'₂, (hdisj₂ (hj₂ ▸ hne)).mono_right (hsub hj'₂)⟩
    · by_cases hj'₂ : j' = j₂
      · rw [hj'₂]
        simp only [S', hj₁₂.symm, ↓reduceIte]
        exact Finset.disjoint_insert_right.mpr
          ⟨hnot hj₂, (hdisj₂ (hj'₂ ▸ hne)).mono_left (hsub hj₂)⟩
      · exact (hdisj₂ hne).mono (hsub hj₂) (hsub hj'₂)
  have hx₂ : x ∉ S₂ j₂ := Finset.disjoint_left.mp (hdisj₂ hj₁₂) hx
  have hparts' : (Finset.univ.val.map fun j ↦ (S' j).card) = ξ₁.conjugate.conjugate.parts := by
    rw [_root_.Nat.Partition.conjugate_conjugate]
    have hj₁_mem : j₁ ∈ (Finset.univ : Finset (Fin (D₂.rowLen 0))).val := Finset.mem_univ j₁
    have hj₂_mem : j₂ ∈ (Finset.univ.erase j₁).val :=
      Finset.mem_erase.mpr ⟨hj₁₂.symm, Finset.mem_univ j₂⟩
    have h1_decomp : (Finset.univ : Finset (Fin (D₂.rowLen 0))).val =
        j₁ ::ₘ (Finset.univ.erase j₁).val := by
      rw [Finset.erase_val, Multiset.cons_erase hj₁_mem]
    have h2_decomp : (Finset.univ.erase j₁).val = j₂ ::ₘ restFin.val := by
      rw [show restFin.val = (Finset.univ.erase j₁).val.erase j₂ from Finset.erase_val _ _,
        Multiset.cons_erase hj₂_mem]
    have hdecomp : (Finset.univ : Finset (Fin (D₂.rowLen 0))).val = j₁ ::ₘ (j₂ ::ₘ restFin.val) :=
      h1_decomp.trans (congrArg (j₁ ::ₘ ·) h2_decomp)
    have hS' : (Finset.univ.val.map fun j ↦ (S' j).card) =
        a ::ₘ ((b + 1) ::ₘ (restFin.val.map fun j ↦ (S₂ j).card)) := by
      conv_lhs => rw [hdecomp, Multiset.map_cons, Multiset.map_cons]
      congr 1
      · simp [S', Finset.card_erase_of_mem hx, hj₁_card]
      · congr 1
        · simp [S', hj₁₂.symm, Finset.card_insert_of_notMem hx₂, hj₂_card]
        · refine Multiset.map_congr rfl fun j hj ↦ ?_
          have hj_mem : j ∈ restFin := hj
          have hne₂ : j ≠ j₂ := (Finset.mem_erase.mp hj_mem).1
          have hne₁ : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj_mem).2).1
          simp [S', hne₁, hne₂]
    have hS₂ : ξ₂.parts = (a + 1) ::ₘ (b ::ₘ (restFin.val.map fun j ↦ (S₂ j).card)) := by
      rw [← hparts₂]
      conv_lhs => rw [hdecomp, Multiset.map_cons, Multiset.map_cons, hj₁_card, hj₂_card]
    have hsum_eq : (Finset.univ.val.map fun j ↦ (S' j).card) + {a + 1, b} =
        ξ₁.parts + {a + 1, b} := by
      rw [← hmove', hS', hS₂]
      ext k
      simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_cons,
        Multiset.count_singleton]
      ring
    exact add_right_cancel hsum_eq
  have hmem' := prod_vandermondeFinset_mem_spechtIdeal_of_multiset_card R ξ₁.conjugate S'
    hdisj' hparts'
  have hprod_eq : (∏ j : Fin (D₂.rowLen 0), vandermondeFinset R (S' j)) =
      (vandermondeFinset R ((S₂ j₁).erase x) * vandermondeFinset R (insert x (S₂ j₂))) *
        P_rest := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁),
      ← Finset.mul_prod_erase (Finset.univ.erase j₁) _
        (Finset.mem_erase.mpr ⟨hj₁₂.symm, Finset.mem_univ _⟩)]
    have hrest_eq : (∏ j ∈ restFin, vandermondeFinset R (S' j)) = P_rest := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne₂ : j ≠ j₂ := (Finset.mem_erase.mp hj).1
      have hne₁ : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [S', hne₁, hne₂]
    rw [hrest_eq]
    simp [S', hj₁₂.symm, mul_assoc]
  rwa [hprod_eq] at hmem'

private lemma spechtIdeal_conjugate_le_of_isBoxMove (R : Type*) [CommRing R] {n : ℕ}
    {ξ₁ ξ₂ : n.Partition} (hm : ξ₁.IsBoxMove ξ₂) :
    spechtIdeal R ξ₂.conjugate ≤ spechtIdeal R ξ₁.conjugate := by
  rw [spechtIdeal_le_iff]
  intro T
  obtain ⟨ε, hε⟩ := spechtPoly_eq_sign_smul_prod_vandermondeFinset R ξ₂.conjugate T
  rw [hε, Units.smul_def, zsmul_eq_mul]
  refine Ideal.mul_mem_left _ _ ?_
  obtain ⟨a, b, hba, hmove⟩ := (_root_.Nat.Partition.isBoxMove_iff).mp hm
  rcases Nat.eq_zero_or_pos b with rfl | hb_pos
  · exact spechtIdeal_conjugate_le_of_boxMove_zero R hba
      (by simpa [Multiset.filter_singleton] using hmove)
  · exact spechtIdeal_conjugate_le_of_boxMove_pos R hba
      (by simpa [Multiset.filter_singleton, hb_pos.ne'] using hmove)

/-- **Dominance monotonicity of classical Specht ideals**: over any commutative ring `R`, if `ν`
dominates `μ`, then `spechtIdeal R μ ≤ spechtIdeal R ν`. -/
theorem spechtIdeal_mono_of_dominates (R : Type*) [CommRing R] {n : ℕ}
    {μ ν : n.Partition} (h : ν.Dominates μ) :
    spechtIdeal R μ ≤ spechtIdeal R ν := by
  have hconj : μ.conjugate.Dominates ν.conjugate :=
    _root_.Nat.Partition.conjugate_dominates_conjugate_iff.mpr h
  have hchain : Relation.ReflTransGen _root_.Nat.Partition.IsBoxMove ν.conjugate μ.conjugate :=
    _root_.Nat.Partition.dominates_iff_reflTransGen_isBoxMove.mp hconj
  have hind : ∀ {ξ : n.Partition},
      Relation.ReflTransGen _root_.Nat.Partition.IsBoxMove ν.conjugate ξ →
        spechtIdeal R ξ.conjugate ≤ spechtIdeal R ν := by
    intro ξ hξ
    induction hξ with
    | refl => rw [_root_.Nat.Partition.conjugate_conjugate]
    | tail _ hstep ih => exact (spechtIdeal_conjugate_le_of_isBoxMove R hstep).trans ih
  simpa only [_root_.Nat.Partition.conjugate_conjugate] using hind hchain

end DominanceInclusion

end PaperLib.MvPolynomial

namespace PaperLib.Nat.Partition

open _root_.Nat.Partition TauCeti

/-- The **orbit type** (coordinate-coincidence partition) of `y : Fin n → α`: the partition of `n`
whose parts are the cardinalities of the nonempty equal-value fibers of `y`. -/
noncomputable def orbitType {n : ℕ} {α : Type*} (y : Fin n → α) : n.Partition :=
  let _ := Classical.decEq α
  { parts := (Finset.univ.image y).val.map fun a ↦ (Finset.univ.filter fun i ↦ y i = a).card
    parts_pos := by
      intro k hk
      rw [Multiset.mem_map] at hk
      obtain ⟨a, ha, rfl⟩ := hk
      rw [Finset.mem_val, Finset.mem_image] at ha
      obtain ⟨i, _, rfl⟩ := ha
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    parts_sum := by
      rw [← Finset.sum_eq_multiset_sum]
      simpa [Finset.card_fin] using
        (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
          (f := y) (t := Finset.univ.image y)
          fun i _ ↦ Finset.mem_image_of_mem y (Finset.mem_univ i)).symm }

/-- Definitional expansion of `PaperLib.Nat.Partition.orbitType`. -/
lemma orbitType_def {n : ℕ} {α : Type*} (y : Fin n → α) :
    (orbitType y).parts =
      let _ := Classical.decEq α
      (Finset.univ.image y).val.map fun a ↦ (Finset.univ.filter fun i ↦ y i = a).card := by rfl

/-- The parts of `orbitType y` are the fiber cardinalities over the image of `y`. -/
@[simp, grind =] theorem orbitType_parts {n : ℕ} {α : Type*} [DecidableEq α] (y : Fin n → α) :
    (orbitType y).parts =
      (Finset.univ.image y).val.map fun a ↦ (Finset.univ.filter fun i ↦ y i = a).card := by
  rw [orbitType_def]
  dsimp only
  have himg : @Finset.image (Fin n) α (Classical.decEq α) y Finset.univ =
      Finset.univ.image y := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
  rw [himg]
  refine Multiset.map_congr rfl fun a _ ↦ congrArg Finset.card ?_
  ext i
  simp

/-- Precomposing `y` with a permutation of `Fin n` preserves `orbitType y`. -/
@[simp] theorem orbitType_comp_equiv {n : ℕ} {α : Type*} (y : Fin n → α) (e : Fin n ≃ Fin n) :
    orbitType (y ∘ e) = orbitType y := by
  classical
  ext1
  rw [orbitType_parts, orbitType_parts]
  have himg : Finset.univ.image (y ∘ e) = Finset.univ.image y := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa using hi⟩⟩
  rw [himg]
  refine Multiset.map_congr rfl fun a _ ↦ ?_
  exact Finset.card_equiv e fun i ↦ by simp

/-- Over any infinite type `α`, every partition `μ : n.Partition` occurs as `orbitType y` for
some `y : Fin n → α`. -/
theorem exists_orbitType_eq {n : ℕ} (α : Type*) [Infinite α] (μ : n.Partition) :
    ∃ y : Fin n → α, orbitType y = μ := by
  classical
  let D := YoungDiagram.ofPartition μ
  let T : YoungTableau D := D.cells.equivFin
  let f : ℕ ↪ α := Infinite.natEmbedding α
  let e : Fin D.card ≃ Fin n := finCongr (YoungDiagram.card_ofPartition μ)
  let y : Fin n → α := fun i ↦ f (YoungTableau.rowIndex T (e.symm i))
  refine ⟨y, ?_⟩
  ext1
  have himg : Finset.univ.image y = (Finset.range (D.colLen 0)).map f := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨YoungTableau.rowIndex T (e.symm i), YoungTableau.rowIndex_lt_colLen_zero T _, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      have hmem : (r, 0) ∈ D := YoungDiagram.mem_iff_lt_colLen.mpr hr
      refine ⟨e (T ⟨(r, 0), (YoungDiagram.mem_cells _).mpr hmem⟩), ?_⟩
      simp [y]
  have hfib : ∀ r : ℕ, (Finset.univ.filter fun i : Fin n ↦ y i = f r).card = D.rowLen r :=
    fun r ↦ by
      rw [← YoungTableau.card_filter_rowIndex_eq T r]
      refine Finset.card_equiv e.symm fun i ↦ ?_
      simp [y, f.injective.eq_iff]
  rw [orbitType_parts, himg, Finset.map_val, Multiset.map_map]
  have hmap : (Finset.range (D.colLen 0)).val.map
      (fun r ↦ (Finset.univ.filter fun i ↦ y i = f r).card) =
      (Finset.range (D.colLen 0)).val.map D.rowLen :=
    Multiset.map_congr rfl fun r _ ↦ hfib r
  rw [Function.comp_def, hmap, ← YoungDiagram.coe_rowLens,
    YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]

/-- For every `y : Fin n → α`, there exists a Young tableau `S` of shape `orbitType y` whose rows
are precisely the equal-value fibers of `y`. -/
theorem exists_tableau_fiber_orbitType {n : ℕ} {α : Type*} (y : Fin n → α) :
    ∃ S : YoungTableau (YoungDiagram.ofPartition (orbitType y)),
      ∀ i j : Fin (YoungDiagram.ofPartition (orbitType y)).card,
        YoungTableau.rowIndex S i = YoungTableau.rowIndex S j ↔
          y (finCongr (YoungDiagram.card_ofPartition (orbitType y)) i) =
            y (finCongr (YoungDiagram.card_ofPartition (orbitType y)) j) := by
  classical
  let μ := orbitType y
  let D := YoungDiagram.ofPartition μ
  let s := Finset.univ.image y
  let sz : α → ℕ := fun a ↦ (Finset.univ.filter fun i ↦ y i = a).card
  let le_sz : α → α → Bool := fun a b ↦ decide (sz b ≤ sz a)
  let as : List α := s.toList.mergeSort le_sz
  have hperm_as : as.Perm s.toList := List.mergeSort_perm s.toList le_sz
  have hnodup_as : as.Nodup := hperm_as.nodup_iff.mpr (Finset.nodup_toList s)
  have hmem_as : ∀ a, a ∈ as ↔ a ∈ s := fun a ↦ by
    rw [hperm_as.mem_iff, Finset.mem_toList]
  have hpair_as : (as.map sz).Pairwise (· ≥ ·) := by
    rw [List.pairwise_map]
    have hsort := List.pairwise_mergeSort (le := le_sz)
      (fun a b c hab hbc ↦ by
        simp only [le_sz, decide_eq_true_eq] at hab hbc ⊢
        omega)
      (fun a b ↦ by
        simp only [le_sz, Bool.or_eq_true, decide_eq_true_eq]
        exact _root_.Nat.le_total (sz b) (sz a))
      s.toList
    refine hsort.imp fun {a b} hab ↦ ?_
    simpa [le_sz] using hab
  have hperm_sz : (as.map sz).Perm D.rowLens := by
    rw [← Multiset.coe_eq_coe]
    calc ((as.map sz : List ℕ) : Multiset ℕ)
        = (s.toList.map sz : Multiset ℕ) :=
          Multiset.coe_eq_coe.mpr (hperm_as.map sz)
      _ = s.val.map sz := by
          rw [← Multiset.map_coe, Finset.coe_toList]
      _ = μ.parts := (orbitType_parts y).symm
      _ = (D.rowLens : Multiset ℕ) := by
          rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]
  have hmap_sz : as.map sz = D.rowLens :=
    hperm_sz.eq_of_pairwise (le := (· ≥ ·))
      (fun _ _ _ _ h₁ h₂ ↦ _root_.Nat.le_antisymm h₂ h₁) hpair_as
      (YoungDiagram.rowLens_sorted D).pairwise
  have hlen_as : as.length = D.colLen 0 := by
    rw [← D.length_rowLens, ← hmap_sz, List.length_map]
  let asFin : Fin (D.colLen 0) → α := fun r ↦ as[r.1]'(hlen_as.symm ▸ r.2)
  have hrow_sz : ∀ r : Fin (D.colLen 0),
      (Finset.univ.filter fun i : Fin n ↦ y i = asFin r).card = D.rowLen r.1 :=
    fun r ↦ by
      have h1 : sz (asFin r) = (as.map sz)[r.1]'(by
          rw [List.length_map, hlen_as]; exact r.2) := by
        simp [asFin]
      change sz (asFin r) = D.rowLen r.1
      rw [h1]
      simp_rw [hmap_sz]
      rw [D.get_rowLens]
  have hmem_fib : ∀ i : Fin n, ∃ r : Fin (D.colLen 0), y i = asFin r := fun i ↦ by
    have hi : y i ∈ as := (hmem_as (y i)).mpr (Finset.mem_image_of_mem y (Finset.mem_univ i))
    obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem hi
    exact ⟨⟨r, hlen_as.symm ▸ hr⟩, hreq.symm⟩
  let rowOf : Fin n → Fin (D.colLen 0) := fun i ↦ (hmem_fib i).choose
  have hrowOf_eq : ∀ i : Fin n, y i = asFin (rowOf i) :=
    fun i ↦ (hmem_fib i).choose_spec
  let fib : Fin n → Finset (Fin n) := fun i ↦ Finset.univ.filter fun j ↦ y j = y i
  have hfib_card : ∀ i : Fin n, (fib i).card = D.rowLen (rowOf i).1 := fun i ↦ by
    have hrow := hrow_sz (rowOf i)
    have heq : asFin (rowOf i) = y i := (hrowOf_eq i).symm
    simpa only [fib, heq] using hrow
  let toCellFun : Fin n → ↥D.cells := fun i ↦
    let r := rowOf i
    let j := ((fib i).orderIsoOfFin (hfib_card i)).symm
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    ⟨(r.1, j.1), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr j.2)⟩
  have hord_inj : ∀ {s₁ s₂ : Finset (Fin n)} {k₁ k₂ : ℕ} (_hs : s₁ = s₂) (_hk : k₁ = k₂)
      (h₁ : s₁.card = k₁) (h₂ : s₂.card = k₂) (a : s₁) (b : s₂),
      ((s₁.orderIsoOfFin h₁).symm a).1 = ((s₂.orderIsoOfFin h₂).symm b).1 →
        (a : Fin n) = (b : Fin n) := by
    rintro s₁ _ k₁ _ rfl rfl h₁ h₂ a b hab
    exact congrArg Subtype.val ((s₁.orderIsoOfFin h₁).symm.injective (Fin.ext hab))
  have hinj_cell : Function.Injective toCellFun := by
    intro i₁ i₂ h
    have hcell : (toCellFun i₁).1 = (toCellFun i₂).1 := congrArg Subtype.val h
    have hr : rowOf i₁ = rowOf i₂ := Fin.ext (congrArg Prod.fst hcell)
    have hy : y i₁ = y i₂ := by
      rw [hrowOf_eq i₁, hrowOf_eq i₂, hr]
    have hfib_eq : fib i₁ = fib i₂ := by
      ext j
      simp [fib, hy]
    have hj_val : (((fib i₁).orderIsoOfFin (hfib_card i₁)).symm
        ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, rfl⟩⟩).1 =
      (((fib i₂).orderIsoOfFin (hfib_card i₂)).symm
        ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, rfl⟩⟩).1 := congrArg Prod.snd hcell
    exact hord_inj hfib_eq (congrArg (fun r : Fin (D.colLen 0) ↦ D.rowLen r.1) hr)
      (hfib_card i₁) (hfib_card i₂) _ _ hj_val
  have hcard_eq : Fintype.card (Fin n) = Fintype.card ↥D.cells := by
    rw [Fintype.card_fin, Fintype.card_coe, ← YoungDiagram.card, YoungDiagram.card_ofPartition]
  let eCells : Fin n ≃ ↥D.cells :=
    Equiv.ofBijective toCellFun ((Fintype.bijective_iff_injective_and_card toCellFun).mpr
      ⟨hinj_cell, hcard_eq⟩)
  let S : YoungTableau D := eCells.symm.trans (finCongr (YoungDiagram.card_ofPartition μ)).symm
  refine ⟨S, fun i j ↦ ?_⟩
  have hrow_S : ∀ k : Fin D.card,
      YoungTableau.rowIndex S k = (rowOf (finCongr (YoungDiagram.card_ofPartition μ) k)).1 :=
    fun k ↦ by
      let x := finCongr (YoungDiagram.card_ofPartition μ) k
      have hk : S (eCells x) = k := by simp [S, x]
      conv_lhs => rw [← hk, YoungTableau.rowIndex_apply S (eCells x)]
      rfl
  rw [hrow_S i, hrow_S j]
  set x₁ := finCongr (YoungDiagram.card_ofPartition μ) i
  set x₂ := finCongr (YoungDiagram.card_ofPartition μ) j
  refine ⟨fun h ↦ by rw [hrowOf_eq x₁, hrowOf_eq x₂, Fin.ext h], fun h ↦ ?_⟩
  rw [hrowOf_eq x₁, hrowOf_eq x₂] at h
  exact hnodup_as.getElem_inj_iff.mp h

end PaperLib.Nat.Partition

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial
open Finset TauCeti

section ZeroLocusAndTFAE

private lemma aeval_spechtPoly_ne_zero_iff {K : Type*} [Field K] {n : ℕ}
    {μ : n.Partition} {T : YoungTableau (YoungDiagram.ofPartition μ)} {y : Fin n → K} :
    aeval y (spechtPoly K μ T) ≠ 0 ↔
      ∀ u v : Fin (YoungDiagram.ofPartition μ).card,
        YoungTableau.colIndex T u = YoungTableau.colIndex T v →
          y (finCongr (YoungDiagram.card_ofPartition μ) u) =
            y (finCongr (YoungDiagram.card_ofPartition μ) v) → u = v := by
  let D := YoungDiagram.ofPartition μ
  let e := finCongr (YoungDiagram.card_ofPartition μ)
  have hprod : aeval y (spechtPoly K μ T) =
      ∏ j : Fin (D.rowLen 0), ∏ a : Fin (D.colLen j), ∏ b ∈ Finset.Ioi a,
        (y (tableauEntry μ T j b) - y (tableauEntry μ T j a)) := by
    dsimp only [D]
    simp only [spechtPoly_def, spechtColPoly_def, map_prod, map_sub, aeval_X]
  have hentry : ∀ u : Fin D.card,
      ∃ (j : Fin (D.rowLen 0)) (r : Fin (D.colLen j)),
        j.1 = YoungTableau.colIndex T u ∧ r.1 = YoungTableau.rowIndex T u ∧
          tableauEntry μ T j r = e u := fun u ↦ by
    have hmem : (YoungTableau.rowIndex T u, YoungTableau.colIndex T u) ∈ D :=
      YoungTableau.rowIndex_colIndex_mem T u
    have hj : YoungTableau.colIndex T u < D.rowLen 0 :=
      YoungDiagram.mem_iff_lt_rowLen.mp (D.up_left_mem (_root_.Nat.zero_le _) le_rfl hmem)
    have hr : YoungTableau.rowIndex T u < D.colLen (YoungTableau.colIndex T u) :=
      YoungDiagram.mem_iff_lt_colLen.mp hmem
    let c : ↥D.cells :=
      ⟨(YoungTableau.rowIndex T u, YoungTableau.colIndex T u), (YoungDiagram.mem_cells _).mpr hmem⟩
    have hTc : T c = u := YoungTableau.rowIndex_colIndex_injective T
      (Prod.ext (YoungTableau.rowIndex_apply T c) (YoungTableau.colIndex_apply T c))
    refine ⟨⟨YoungTableau.colIndex T u, hj⟩, ⟨YoungTableau.rowIndex T u, hr⟩, rfl, rfl, ?_⟩
    rw [tableauEntry_def]
    exact congrArg e hTc
  rw [hprod]
  simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left, Finset.mem_Ioi,
    sub_ne_zero]
  constructor
  · intro h u v hcol hy
    by_contra huv
    have hrow : YoungTableau.rowIndex T u ≠ YoungTableau.rowIndex T v := fun hr ↦
      huv (YoungTableau.rowIndex_colIndex_injective T (Prod.ext hr hcol))
    obtain ⟨ju, ru, hju, hru, htu⟩ := hentry u
    obtain ⟨jv, rv, hjv, hrv, htv⟩ := hentry v
    have hj_eq : ju = jv := Fin.ext (hju.trans (hcol.trans hjv.symm))
    subst hj_eq
    rcases lt_or_gt_of_ne hrow with hlt | hlt
    · have hlt' : ru < rv := Fin.lt_def.mpr (hru ▸ hrv ▸ hlt)
      exact h ju ru rv hlt' (by rw [htu, htv, hy])
    · have hlt' : rv < ru := Fin.lt_def.mpr (hru ▸ hrv ▸ hlt)
      exact h ju rv ru hlt' (by rw [htu, htv, hy])
  · intro h j a b hab heq
    let cu : ↥D.cells :=
      ⟨(b.1, j.1), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr b.2)⟩
    let cv : ↥D.cells :=
      ⟨(a.1, j.1), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr a.2)⟩
    have hcol : YoungTableau.colIndex T (T cu) = YoungTableau.colIndex T (T cv) := by
      rw [YoungTableau.colIndex_apply, YoungTableau.colIndex_apply]
    have hy : y (e (T cu)) = y (e (T cv)) := by
      simpa [tableauEntry_def, e, cu, cv] using heq
    have hTu := h (T cu) (T cv) hcol hy
    have hrow := congrArg (YoungTableau.rowIndex T) hTu
    rw [YoungTableau.rowIndex_apply, YoungTableau.rowIndex_apply] at hrow
    exact hab.ne' (Fin.ext hrow)

/-- Over any field `K`, `y : Fin n → K` belongs to `zeroLocus K (spechtIdeal K μ)` if and only if
`μ` does not dominate `PaperLib.Nat.Partition.orbitType y`. -/
@[grind =] theorem mem_zeroLocus_spechtIdeal_iff (K : Type*) [Field K]
    {n : ℕ} {μ : n.Partition} {y : Fin n → K} :
    y ∈ zeroLocus K (spechtIdeal K μ) ↔ ¬ μ.Dominates (PaperLib.Nat.Partition.orbitType y) := by
  have hnot :
      y ∉ zeroLocus K (spechtIdeal K μ) ↔ μ.Dominates (PaperLib.Nat.Partition.orbitType y) := by
    have hmem_iff : y ∈ zeroLocus K (spechtIdeal K μ) ↔
        ∀ T : YoungTableau (YoungDiagram.ofPartition μ), aeval y (spechtPoly K μ T) = 0 := by
      rw [mem_zeroLocus_iff]
      refine ⟨fun h T ↦ h _ (spechtPoly_mem_spechtIdeal K μ T), fun h p hp ↦ ?_⟩
      change p ∈ RingHom.ker (aeval y)
      exact ((spechtIdeal_le_iff (R := K)).mpr h) hp
    rw [hmem_iff]
    push Not
    constructor
    · rintro ⟨T, hT⟩
      obtain ⟨S, hS⟩ := PaperLib.Nat.Partition.exists_tableau_fiber_orbitType y
      let σ : Fin (YoungDiagram.ofPartition (PaperLib.Nat.Partition.orbitType y)).card ≃
          Fin (YoungDiagram.ofPartition μ).card :=
        (finCongr (YoungDiagram.card_ofPartition (PaperLib.Nat.Partition.orbitType y))).trans
          (finCongr (YoungDiagram.card_ofPartition μ)).symm
      refine TauCeti.dominates_of_rowIndex_colIndex_injective T S σ fun x₁ x₂ hrow hcol ↦ ?_
      have hy : y (finCongr (YoungDiagram.card_ofPartition μ) (σ x₁)) =
          y (finCongr (YoungDiagram.card_ofPartition μ) (σ x₂)) := by
        simpa [σ] using (hS x₁ x₂).mp hrow
      exact σ.injective ((aeval_spechtPoly_ne_zero_iff.mp hT) (σ x₁) (σ x₂) hcol hy)
    · intro hdom
      obtain ⟨S, hS⟩ := PaperLib.Nat.Partition.exists_tableau_fiber_orbitType y
      have hne : aeval y (spechtPoly K (PaperLib.Nat.Partition.orbitType y) S) ≠ 0 := by
        rw [aeval_spechtPoly_ne_zero_iff]
        intro u v hcol hy
        have hrow : YoungTableau.rowIndex S u = YoungTableau.rowIndex S v := (hS u v).mpr hy
        exact YoungTableau.rowIndex_colIndex_injective S (Prod.ext hrow hcol)
      by_contra hcon
      push Not at hcon
      have hle : spechtIdeal K (PaperLib.Nat.Partition.orbitType y) ≤ spechtIdeal K μ :=
        spechtIdeal_mono_of_dominates K hdom
      have hS_mem : spechtPoly K (PaperLib.Nat.Partition.orbitType y) S ∈ spechtIdeal K μ :=
        hle (spechtPoly_mem_spechtIdeal K _ S)
      have hy0 : y ∈ zeroLocus K (spechtIdeal K μ) := hmem_iff.mpr hcon
      exact hne ((mem_zeroLocus_iff.mp hy0) _ hS_mem)
  exact (not_iff_comm.mp hnot).symm

/-- **Exact vanishing locus of a classical Specht ideal**: over any field `K`,
`zeroLocus K (spechtIdeal K μ)` consists of all points `y : Fin n → K` whose orbit type
`PaperLib.Nat.Partition.orbitType y` is not dominated by `μ`. -/
theorem zeroLocus_spechtIdeal (K : Type*) [Field K] {n : ℕ} (μ : n.Partition) :
    zeroLocus K (spechtIdeal K μ) =
      {y : Fin n → K | ¬ μ.Dominates (PaperLib.Nat.Partition.orbitType y)} :=
  Set.ext fun _ ↦ mem_zeroLocus_spechtIdeal_iff K

/-- **Moustrou--Riener--Verdure three-way equivalence**: over any infinite field `K`, dominance
`ν.Dominates μ`, reverse ideal inclusion `spechtIdeal K μ ≤ spechtIdeal K ν`, and variety
inclusion `zeroLocus K (spechtIdeal K ν) ⊆ zeroLocus K (spechtIdeal K μ)` are equivalent. -/
theorem spechtIdeal_dominates_tfae (K : Type*) [Field K] [Infinite K] {n : ℕ}
    (μ ν : n.Partition) :
    List.TFAE
      [ν.Dominates μ,
       spechtIdeal K μ ≤ spechtIdeal K ν,
       zeroLocus K (spechtIdeal K ν) ⊆ zeroLocus K (spechtIdeal K μ)] := by
  tfae_have 1 → 2 := fun h ↦ spechtIdeal_mono_of_dominates K h
  tfae_have 2 → 3 := fun h ↦ zeroLocus_anti_mono h
  tfae_have 3 → 1 := by
    intro hsub
    obtain ⟨y, hy⟩ := PaperLib.Nat.Partition.exists_orbitType_eq K μ
    have hnot : y ∉ zeroLocus K (spechtIdeal K μ) := by
      rw [mem_zeroLocus_spechtIdeal_iff, hy]
      exact fun h ↦ h (_root_.Nat.Partition.dominates_refl μ)
    have hnotν : y ∉ zeroLocus K (spechtIdeal K ν) := fun h ↦ hnot (hsub h)
    rw [mem_zeroLocus_spechtIdeal_iff, hy, not_not] at hnotν
    exact hnotν
  tfae_finish

end ZeroLocusAndTFAE

section Examples

/-- Over `ℚ`, the constant zero vector `(0, 0, 0)` has orbit type `(3)`. -/
theorem orbitType_fin3_const_zero :
    PaperLib.Nat.Partition.orbitType (fun _ : Fin 3 ↦ (0 : ℚ)) =
      _root_.Nat.Partition.indiscrete 3 := by
  ext1
  rw [PaperLib.Nat.Partition.orbitType_parts, _root_.Nat.Partition.indiscrete_parts (by decide)]
  decide

/-- Over `ℚ`, the vector `(0, 0, 1)` has orbit type `(2, 1)`. -/
theorem orbitType_fin3_pair_zero_one :
    PaperLib.Nat.Partition.orbitType (fun i : Fin 3 ↦ if i.1 < 2 then (0 : ℚ) else 1) =
      TauCeti.Nat.Partition.singletonSecondRow 1 := by
  ext1
  rw [PaperLib.Nat.Partition.orbitType_parts, TauCeti.Nat.Partition.singletonSecondRow_parts]
  decide

/-- Over `ℚ`, the vector `(0, 1, 2)` has orbit type `(1, 1, 1)`. -/
theorem orbitType_fin3_injective :
    PaperLib.Nat.Partition.orbitType (fun i : Fin 3 ↦ (i.1 : ℚ)) =
      TauCeti.Nat.Partition.ones 3 := by
  ext1
  rw [PaperLib.Nat.Partition.orbitType_parts, TauCeti.Nat.Partition.ones_parts]
  decide

private lemma sort_parts_indiscrete_three :
    (_root_.Nat.Partition.indiscrete 3).parts.sort (· ≥ ·) = [3] := by
  rw [_root_.Nat.Partition.indiscrete_parts (by decide), Multiset.sort_singleton]

private lemma sort_parts_ones_three :
    (TauCeti.Nat.Partition.ones 3).parts.sort (· ≥ ·) = [1, 1, 1] := by
  rw [TauCeti.Nat.Partition.ones_parts, show Multiset.replicate 3 1 = ↑[1, 1, 1] from rfl,
    Multiset.coe_sort]
  exact List.mergeSort_eq_self _ (by simp)

/-- Over `ℚ`, `(0, 0, 0)` vanishes on `spechtIdeal ℚ (2, 1)` while `(0, 0, 1)` does not, and
`(0, 0, 1)` vanishes on `spechtIdeal ℚ (1, 1, 1)` while `(0, 1, 2)` does not. -/
private theorem zeroLocus_spechtIdeal_fin3_witnesses :
    (fun _ : Fin 3 ↦ (0 : ℚ)) ∈
        zeroLocus ℚ (spechtIdeal ℚ (TauCeti.Nat.Partition.singletonSecondRow 1)) ∧
      (fun i : Fin 3 ↦ if i.1 < 2 then (0 : ℚ) else 1) ∉
        zeroLocus ℚ (spechtIdeal ℚ (TauCeti.Nat.Partition.singletonSecondRow 1)) ∧
      (fun i : Fin 3 ↦ if i.1 < 2 then (0 : ℚ) else 1) ∈
        zeroLocus ℚ (spechtIdeal ℚ (TauCeti.Nat.Partition.ones 3)) ∧
      (fun i : Fin 3 ↦ (i.1 : ℚ)) ∉
        zeroLocus ℚ (spechtIdeal ℚ (TauCeti.Nat.Partition.ones 3)) := by
  simp only [mem_zeroLocus_spechtIdeal_iff, orbitType_fin3_const_zero,
    orbitType_fin3_pair_zero_one, orbitType_fin3_injective, not_not,
    _root_.Nat.Partition.dominates_iff_forall_fin, sort_parts_indiscrete_three,
    TauCeti.Nat.Partition.sort_parts_singletonSecondRow, sort_parts_ones_three]
  decide

/-- Over `ℚ` in `3` variables, the Specht ideal of `(1, 1, 1)` is strictly contained in the
Specht ideal of `(2, 1)`, separated at `(0, 0, 1)` in their vanishing loci. -/
theorem spechtIdeal_fin3_strict_inclusion :
    spechtIdeal ℚ (TauCeti.Nat.Partition.ones 3) <
      spechtIdeal ℚ (TauCeti.Nat.Partition.singletonSecondRow 1) := by
  have hdom : (TauCeti.Nat.Partition.singletonSecondRow 1).Dominates
      (TauCeti.Nat.Partition.ones 3) := by
    rw [_root_.Nat.Partition.dominates_iff_forall_fin, sort_parts_ones_three,
      TauCeti.Nat.Partition.sort_parts_singletonSecondRow]
    decide
  refine lt_of_le_of_ne (spechtIdeal_mono_of_dominates ℚ hdom) ?_
  intro heq
  have hmem := zeroLocus_spechtIdeal_fin3_witnesses.2.2.1
  have hnmem := zeroLocus_spechtIdeal_fin3_witnesses.2.1
  rw [heq] at hmem
  exact hnmem hmem

end Examples

end PaperLib.MvPolynomial
