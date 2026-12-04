module

public import PaperLib.RepresentationTheory.Symmetric.Branching
public import PaperLib.RepresentationTheory.Symmetric.FrobeniusTransposition
public import PaperLib.RepresentationTheory.Symmetric.LittlewoodRichardson
public import PaperLib.RepresentationTheory.Symmetric.OuterInduction
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.Basic
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.YoungRule
public import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow
public import TauCeti.RepresentationTheory.Symmetric.YoungSubgroup

import PaperLib.RepresentationTheory.Symmetric.Alternating
import Mathlib.Data.Nat.Prime.Factorial
import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Symmetric.PermutationModule.SingletonSecondRow
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose

/-!
# Young-Subgroup Invariants, Transposition Defects, and $3$-Cycle Characters

This module develops two foundational pillars in the representation theory of symmetric groups
$S_d = \mathrm{Equiv.Perm}(\mathrm{Fin}\, d)$:

1. **Young-subgroup fixed vectors, Kostka unitriangularity, and block-swap counting**:
   Over any field $F$ with $(d! : F) \ne 0$, $(S_F^\lambda)^{S_\lambda}$ is one-dimensional
   (`TauCeti.finrank_invariants_spechtModule_youngSubgroup`,
   `TauCeti.finrank_invariants_spechtModule_youngSubgroup_of_ringChar`), and over $\mathbb{C}$
   the space $\mathrm{Hom}_{\mathbb{C}[S_d]}(S_{\mathbb{C}}^\lambda, \mathrm{Ind}_{S_\nu}^{S_d} 1)$
   has dimension $K_{\lambda\nu}$
   (`TauCeti.finrank_hom_spechtModule_indFDRep_youngSubgroup_kostka`), equal to $1$ at $\nu =
   \lambda$ (`TauCeti.finrank_hom_spechtModule_indFDRep_youngSubgroup`, with polytabloid-model
   complex and rational forms `TauCeti.finrank_hom_spechtModule_complex_indFDRep_youngSubgroup` and
   `TauCeti.finrank_hom_spechtModule_rat_indFDRep_youngSubgroup`), together with Kostka dominance
   unitriangularity (`TauCeti.eq_of_sum_kostkaNumber_nsmul_eq`,
   `TauCeti.eq_of_sum_kostkaNumber_mul_eq`) and transposition counting in $S_\lambda$ and
   $S_d \setminus S_\lambda$ (`TauCeti.two_mul_sum_choose_two_parts_add_eq_sum_sq`,
   `TauCeti.card_isSwap_mem_youngSubgroup`, `TauCeti.card_filter_isSwap_mem_youngSubgroup`,
   `TauCeti.two_mul_card_isSwap_notMem_youngSubgroup_add_sum_sq`).
2. **Transposition defect $p(\lambda)$, Pieri decomposition of
   $\mathrm{Ind}_{S_{d-2} \times S_2}^{S_d} 1$, and $3$-cycle characters**:
   `TauCeti.spechtTranspositionDefect` measures the $(-1)$-eigenspace dimension of a transposition
   on $S_{\mathbb{C}}^\lambda$, satisfying $2 p(\lambda) = f^\lambda - \chi^\lambda(\sigma)$
   (`TauCeti.two_mul_spechtTranspositionDefect_eq`), Frobenius's content identity
   (`TauCeti.choose_two_mul_two_mul_spechtTranspositionDefect`), conjugate complementarity for
   $d \ge 2$ (`TauCeti.spechtTranspositionDefect_conjugate_add`, with $d = 1$ sharpness witness
   `TauCeti.spechtTranspositionDefect_conjugate_add_one`), Young branching and removable-corner
   recursions for $d \ge 3$ (`TauCeti.spechtTranspositionDefect_eq_sum_lowerCovers`,
   `TauCeti.spechtTranspositionDefect_eq_sum_corners`, with $d = 2$ sharpness witness
   `TauCeti.spechtTranspositionDefect_ones_two_ne_sum`), closed evaluations on $(d)$, $(1^d)$,
   $(d - 1, 1)$, and $(d - 2, 2)$ (`TauCeti.spechtTranspositionDefect_indiscrete`,
   `TauCeti.spechtTranspositionDefect_ones`, `TauCeti.spechtTranspositionDefect_of_parts_pred_one`,
   `TauCeti.spechtTranspositionDefect_of_parts_two`), the dimension formula
   `TauCeti.two_mul_finrank_spechtModule_of_parts_two`, and the $3$-cycle character formula
   $2 \chi^{(d - 2, 2)}(\sigma) = (d - 4)(d - 5) - 2$ for $d \ge 4$
   (`TauCeti.two_mul_spechtChar_threeCycle_of_parts_two`).

## Main declarations

* `TauCeti.finrank_invariants_spechtModule_youngSubgroup`,
  `TauCeti.finrank_invariants_spechtModule_youngSubgroup_of_ringChar`,
  `TauCeti.finrank_hom_spechtModule_indFDRep_youngSubgroup_kostka`,
  `TauCeti.finrank_hom_spechtModule_indFDRep_youngSubgroup`,
  `TauCeti.finrank_hom_spechtModule_complex_indFDRep_youngSubgroup`,
  `TauCeti.finrank_hom_spechtModule_rat_indFDRep_youngSubgroup`.
* `TauCeti.eq_of_sum_kostkaNumber_nsmul_eq`, `TauCeti.eq_of_sum_kostkaNumber_mul_eq`,
  `TauCeti.two_mul_sum_choose_two_parts_add_eq_sum_sq`, `TauCeti.card_isSwap_mem_youngSubgroup`,
  `TauCeti.card_filter_isSwap_mem_youngSubgroup`,
  `TauCeti.two_mul_card_isSwap_notMem_youngSubgroup_add_sum_sq`.
* `TauCeti.spechtTranspositionDefect`, `TauCeti.spechtTranspositionDefect_def`,
  `TauCeti.spechtTranspositionDefect_of_lt_two`,
  `TauCeti.spechtTranspositionDefect_eq_finrank_eigenspace_of_isSwap`,
  `TauCeti.two_mul_spechtTranspositionDefect_eq`,
  `TauCeti.choose_two_mul_two_mul_spechtTranspositionDefect`.
* `TauCeti.spechtTranspositionDefect_conjugate_add`,
  `TauCeti.spechtTranspositionDefect_conjugate_add_one`,
  `TauCeti.spechtTranspositionDefect_eq_sum_lowerCovers`,
  `TauCeti.spechtTranspositionDefect_eq_sum_corners`,
  `TauCeti.spechtTranspositionDefect_indiscrete`, `TauCeti.spechtTranspositionDefect_ones`,
  `TauCeti.spechtTranspositionDefect_ones_two_ne_sum`,
  `TauCeti.spechtTranspositionDefect_of_parts_pred_one`,
  `TauCeti.two_mul_finrank_spechtModule_of_parts_two`,
  `TauCeti.spechtTranspositionDefect_of_parts_two`,
  `TauCeti.two_mul_spechtChar_threeCycle_of_parts_two`.
-/

public section

open CategoryTheory Module
open scoped BigOperators

namespace TauCeti

open YoungDiagram (ofPartition)
open YoungTableau

/-! ### Young-Subgroup Fixed Vectors, Kostka Unitriangularity, and Block-Swap Counting -/

section YoungSubgroupFixedVectors

private theorem rowSymmetrizer_mul_single_mul_columnAntisymmetrizer_eq_zero_field
    {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {μ : YoungDiagram} (t : YoungTableau μ)
    (σ : Equiv.Perm (Fin μ.card)) (h : RowMeetsColumnTwice t (relabel σ t)) :
    rowSymmetrizer (R := F) t * MonoidAlgebra.single σ (1 : F) *
      columnAntisymmetrizer (R := F) t = 0 := by
  obtain ⟨x, y, hxy, hrow, hcol⟩ := (rowMeetsColumnTwice_relabel_iff t σ).mp h
  have hxy' : σ⁻¹ x ≠ σ⁻¹ y :=
    fun he ↦ hxy ((σ⁻¹ : Equiv.Perm (Fin μ.card)).injective he)
  have habsorb : rowSymmetrizer (R := F) t * MonoidAlgebra.single (Equiv.swap x y) (1 : F) =
      rowSymmetrizer (R := F) t :=
    mul_rowSymmetrizer_right t ⟨Equiv.swap x y, swap_mem_rowSubgroup hrow⟩
  have hsign : MonoidAlgebra.single (Equiv.swap (σ⁻¹ x) (σ⁻¹ y)) (1 : F) *
      columnAntisymmetrizer (R := F) t =
      ((Equiv.Perm.sign (Equiv.swap (σ⁻¹ x) (σ⁻¹ y)) : ℤ) : F) •
        columnAntisymmetrizer (R := F) t :=
    mul_columnAntisymmetrizer_left t
      ⟨Equiv.swap (σ⁻¹ x) (σ⁻¹ y), swap_mem_colSubgroup hcol⟩
  have hswap : MonoidAlgebra.single (Equiv.swap x y) (1 : F) * MonoidAlgebra.single σ (1 : F) =
      MonoidAlgebra.single σ (1 : F) *
        MonoidAlgebra.single (Equiv.swap (σ⁻¹ x) (σ⁻¹ y)) (1 : F) := by
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one,
      Equiv.swap_mul_eq_mul_swap]
  have hneg : ((Equiv.Perm.sign (Equiv.swap (σ⁻¹ x) (σ⁻¹ y)) : ℤ) : F) = -1 := by
    rw [Equiv.Perm.sign_swap hxy']; simp
  let z := rowSymmetrizer (R := F) t * MonoidAlgebra.single σ (1 : F) *
    columnAntisymmetrizer (R := F) t
  have key : z = -z :=
    calc z
        = rowSymmetrizer (R := F) t * (MonoidAlgebra.single (Equiv.swap x y) (1 : F) *
            MonoidAlgebra.single σ (1 : F)) * columnAntisymmetrizer (R := F) t := by
          rw [← mul_assoc (rowSymmetrizer (R := F) t), habsorb]
      _ = rowSymmetrizer (R := F) t * MonoidAlgebra.single σ (1 : F) *
            (MonoidAlgebra.single (Equiv.swap (σ⁻¹ x) (σ⁻¹ y)) (1 : F) *
              columnAntisymmetrizer (R := F) t) := by rw [hswap]; simp only [mul_assoc]
      _ = -z := by rw [hsign, hneg, neg_one_smul, mul_neg]
  have htwo : (2 : F) • z = 0 := by rw [two_smul]; nth_rewrite 2 [key]; exact add_neg_cancel _
  exact (smul_eq_zero.mp htwo).resolve_left h2

private theorem rowSymmetrizer_mul_single_mul_columnAntisymmetrizer_eq_sign_smul_field
    {F : Type*} [Field F] {μ : YoungDiagram} (t : YoungTableau μ)
    {p q : Equiv.Perm (Fin μ.card)} (hp : p ∈ rowSubgroup t) (hq : q ∈ colSubgroup t) :
    rowSymmetrizer (R := F) t * MonoidAlgebra.single (p * q) (1 : F) *
      columnAntisymmetrizer (R := F) t =
      ((Equiv.Perm.sign q : ℤ) : F) • youngSymmetrizer (R := F) t := by
  have hrow : rowSymmetrizer (R := F) t * MonoidAlgebra.single p (1 : F) =
      rowSymmetrizer (R := F) t := mul_rowSymmetrizer_right t ⟨p, hp⟩
  have hcol : MonoidAlgebra.single q (1 : F) * columnAntisymmetrizer (R := F) t =
      ((Equiv.Perm.sign q : ℤ) : F) • columnAntisymmetrizer (R := F) t :=
    mul_columnAntisymmetrizer_left t ⟨q, hq⟩
  have hpq : MonoidAlgebra.single (p * q) (1 : F) =
      MonoidAlgebra.single p (1 : F) * MonoidAlgebra.single q (1 : F) := by
    rw [MonoidAlgebra.single_mul_single, mul_one]
  rw [hpq, ← mul_assoc, hrow, mul_assoc, hcol, mul_smul_comm, youngSymmetrizer_def]

private theorem natCast_factorial_ne_zero_of_ringChar {F : Type*} [Field F] {m : ℕ}
    (hchar : ringChar F = 0 ∨ m < ringChar F) : (m.factorial : F) ≠ 0 := by
  rw [Ne, ringChar.spec]
  rcases hchar with h0 | hgt
  · rw [h0, zero_dvd_iff]; exact m.factorial_ne_zero
  · have hp : Nat.Prime (ringChar F) :=
      (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right (by omega)
    rw [Nat.Prime.dvd_factorial hp]; omega

private theorem youngSubgroup_card_ne_zero_of_factorial {F : Type*} [Field F] {m : ℕ}
    (hfac : (m.factorial : F) ≠ 0) (D : YoungDiagram) (hm : D.card = m) :
    (Nat.card (youngSubgroup (shapePartition D)) : F) ≠ 0 := by
  have hcard_dvd : Nat.card (youngSubgroup (shapePartition D)) ∣ m.factorial := by
    have hdvd := Subgroup.card_subgroup_dvd_card (youngSubgroup (shapePartition D))
    rw [Nat.card_perm, Nat.card_fin] at hdvd; exact hm ▸ hdvd
  intro hz; obtain ⟨k, hk⟩ := hcard_dvd
  have hmul := congrArg (Nat.cast (R := F)) hk
  rw [Nat.cast_mul, hz, zero_mul] at hmul; exact hfac hmul

private theorem coe_asAlgebraHom_subrepresentation {F : Type*} [Field F] {G V : Type*}
    [Group G] [AddCommGroup V] [Module F V] {ρ : _root_.Representation F G V}
    (S : Subrepresentation ρ) (a : MonoidAlgebra F G) (x : S.toSubmodule) :
    ((S.toRepresentation.asAlgebraHom a x : S.toSubmodule) : V) = ρ.asAlgebraHom a (x : V) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single g r => simp [_root_.Representation.asAlgebraHom_single, S.toRepresentation_apply]

private theorem finrank_invariants_spechtSubrepresentation_aux
    {F : Type*} [Field F] {m : ℕ} (hfac : (m.factorial : F) ≠ 0)
    (D : YoungDiagram) (hm : D.card = m) :
    Module.finrank F (_root_.Representation.invariants
      ((spechtSubrepresentation (R := F) D).toRepresentation.comp
        (youngSubgroup (shapePartition D)).subtype)) = 1 := by
  classical
  let S := spechtSubrepresentation (R := F) D
  let Y := youngSubgroup (shapePartition D)
  have hcard_ne : (Nat.card Y : F) ≠ 0 := youngSubgroup_card_ne_zero_of_factorial hfac D hm
  rcases le_or_gt m 1 with hm1 | hm2
  · have _ : Subsingleton (Fin D.card) := Fin.subsingleton_iff_le_one.mpr (hm ▸ hm1)
    have _ : Subsingleton (Equiv.Perm (Fin D.card)) := inferInstance
    obtain ⟨t⟩ := YoungTableau.nonempty D
    have hspan : S.toSubmodule = F ∙ polytabloid (R := F) t := by
      rw [spechtSubrepresentation_eq_span_orbit t]
      refine le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun σ ↦ ?_))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (Submodule.subset_span ⟨1, by simp⟩)))
      rw [Subsingleton.elim σ 1, map_one, _root_.one_apply_eq_self]
      exact SetLike.mem_coe.mpr (Submodule.mem_span_singleton_self _)
    have hinv : _root_.Representation.invariants (S.toRepresentation.comp Y.subtype) = ⊤ := by
      rw [eq_top_iff]; intro x _; rw [_root_.Representation.mem_invariants]; intro g
      rw [MonoidHom.comp_apply, Subsingleton.elim (Y.subtype g) 1, map_one,
        _root_.one_apply_eq_self]
    rw [hinv, finrank_top, hspan]
    exact finrank_span_singleton (polytabloid_ne_zero t)
  · have h2ne : (2 : F) ≠ 0 := by
      obtain ⟨k, hk⟩ := Nat.dvd_factorial (by omega) hm2
      intro hz
      have hmul : (m.factorial : F) = (2 : F) * (k : F) := by
        simpa [Nat.cast_mul, Nat.cast_ofNat] using congrArg (Nat.cast (R := F)) hk
      rw [hz, zero_mul] at hmul; exact hfac hmul
    obtain ⟨t₀⟩ := YoungTableau.nonempty D
    let t := relabel (rowYoungConjugator t₀)⁻¹ t₀
    have hrow_eq : rowSubgroup t = Y := by
      have h := youngSubgroup_map_conj_eq_rowSubgroup t
      have h1 : rowYoungConjugator t = 1 := by simp [t, rowYoungConjugator_relabel]
      have hid : (1 : MulAut (Equiv.Perm (Fin D.card))).toMonoidHom = MonoidHom.id _ := rfl
      rw [h1, map_one, hid, Subgroup.map_id] at h
      exact h.symm
    let M := permutationModule (R := F) (shapePartition D)
    let et : S.toSubmodule :=
      ⟨polytabloid (R := F) t, polytabloid_mem_spechtSubrepresentation t⟩
    let w₀ : S.toSubmodule := S.toRepresentation.asAlgebraHom (rowSymmetrizer (R := F) t) et
    have hw₀_coe : (w₀ : M.V) = M.ρ.asAlgebraHom (rowSymmetrizer (R := F) t)
        (polytabloid (R := F) t) :=
      coe_asAlgebraHom_subrepresentation S (rowSymmetrizer (R := F) t) et
    have hcard_row : Nat.card (rowSubgroup t) = Nat.card Y := by rw [hrow_eq]
    have hw₀_coeff : (w₀ : M.V).coeff (tabloid t) = (Nat.card Y : F) := by
      rw [hw₀_coe, rowSymmetrizer_def, map_sum, LinearMap.sum_apply, MonoidAlgebra.coeff_sum,
        Finsupp.finsetSum_apply]
      have hterm : ∀ p : rowSubgroup t,
          (M.ρ.asAlgebraHom (MonoidAlgebra.of F (Equiv.Perm (Fin D.card)) p)
            (polytabloid (R := F) t)).coeff (tabloid t) = 1 := fun p ↦ by
        rw [MonoidAlgebra.of_apply, _root_.Representation.asAlgebraHom_single_one,
          polytabloid_eq_sum, map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
          Finset.sum_eq_single (1 : colSubgroup t)]
        · have hp1 : (p : Equiv.Perm (Fin D.card)) • tabloid t = tabloid t :=
            smul_tabloid_eq_self_iff.mpr p.2
          simp only [Subgroup.coe_one, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_smul]
          change (M.ρ (p : Equiv.Perm (Fin D.card)) (MonoidAlgebra.single (tabloid t) 1)).coeff
            (tabloid t) = 1
          rw [_root_.Representation.ofMulAction_single, hp1]; exact Finsupp.single_eq_same
        · intro q _ hq
          rw [map_smul, _root_.Representation.ofMulAction_single]
          have hne : (p : Equiv.Perm (Fin D.card)) •
              ((q : Equiv.Perm (Fin D.card)) • tabloid t) ≠ tabloid t := by
            rw [← mul_smul, Ne, smul_tabloid_eq_self_iff]; intro hpq
            have hmem : (q : Equiv.Perm (Fin D.card)) ∈ rowSubgroup t ⊓ colSubgroup t :=
              Subgroup.mem_inf.mpr ⟨by simpa using mul_mem (inv_mem p.2) hpq, q.2⟩
            rw [rowSubgroup_inf_colSubgroup_eq_bot t, Subgroup.mem_bot] at hmem
            exact hq (Subtype.ext hmem)
          change (((Equiv.Perm.sign (q : Equiv.Perm (Fin D.card)) : ℤ) : F) •
            Finsupp.single ((p : Equiv.Perm (Fin D.card)) •
              ((q : Equiv.Perm (Fin D.card)) • tabloid t)) (1 : F)) (tabloid t) = 0
          rw [Finsupp.smul_apply, Finsupp.single_apply, ite_eq_right hne, smul_zero]
        · exact fun h1 ↦ absurd (Finset.mem_univ _) h1
      rw [Finset.sum_congr rfl fun p _ ↦ hterm p, Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, hcard_row, nsmul_eq_mul, mul_one]
    have hw₀_ne : w₀ ≠ 0 := fun hz ↦ hcard_ne <| by
      have hc := congrArg (fun x : S.toSubmodule ↦ (x : M.V).coeff (tabloid t)) hz
      simpa only [ZeroMemClass.coe_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        hw₀_coeff] using hc
    have hw₀_inv :
        w₀ ∈ _root_.Representation.invariants (S.toRepresentation.comp Y.subtype) := by
      rw [_root_.Representation.mem_invariants]; intro g; apply Subtype.ext
      rw [MonoidHom.comp_apply, Subgroup.coe_subtype, Subrepresentation.toRepresentation_apply,
        LinearMap.restrict_apply, Submodule.coe_mk, hw₀_coe]
      have hg : (g : Equiv.Perm (Fin D.card)) ∈ rowSubgroup t := hrow_eq.symm ▸ g.2
      rw [← _root_.Representation.asAlgebraHom_single_one, ← _root_.mul_apply_eq_comp,
        ← map_mul, mul_rowSymmetrizer_left t ⟨g, hg⟩]
    have hmem_span : ∀ v : S.toSubmodule,
        S.toRepresentation.asAlgebraHom (rowSymmetrizer (R := F) t) v ∈ F ∙ w₀ := fun v ↦ by
      have hv : v ∈ (⊤ : Submodule F S.toSubmodule) := Submodule.mem_top
      rw [← spechtSubrepresentation_span_orbit_polytabloid_eq_top (R := F) t] at hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨σ, rfl⟩ := hx
        have hcoe : ((S.toRepresentation.asAlgebraHom (rowSymmetrizer (R := F) t)
            (S.toRepresentation σ et) : S.toSubmodule) : M.V) =
            M.ρ.asAlgebraHom (rowSymmetrizer (R := F) t * MonoidAlgebra.single σ (1 : F) *
              columnAntisymmetrizer (R := F) t) (MonoidAlgebra.single (tabloid t) 1) := by
          rw [coe_asAlgebraHom_subrepresentation, Subrepresentation.toRepresentation_apply,
            LinearMap.restrict_apply]
          change M.ρ.asAlgebraHom (rowSymmetrizer (R := F) t)
            (M.ρ σ (polytabloid (R := F) t)) = _
          rw [polytabloid_def, ← _root_.Representation.asAlgebraHom_single_one M.ρ σ,
            ← _root_.mul_apply_eq_comp, ← _root_.mul_apply_eq_comp, ← map_mul, ← map_mul,
            mul_assoc]
        by_cases hrc : RowMeetsColumnTwice t (relabel σ t)
        · have hz : S.toRepresentation.asAlgebraHom (rowSymmetrizer (R := F) t)
              (S.toRepresentation σ et) = 0 := by
            apply Subtype.ext
            rw [hcoe, rowSymmetrizer_mul_single_mul_columnAntisymmetrizer_eq_zero_field h2ne t σ
              hrc, map_zero, LinearMap.zero_apply, ZeroMemClass.coe_zero]
          rw [hz]; exact Submodule.zero_mem _
        · obtain ⟨p, hp, q, hq, rfl⟩ := Set.mem_mul.mp (mem_mul_of_not_rowMeetsColumnTwice hrc)
          have hval : S.toRepresentation.asAlgebraHom (rowSymmetrizer (R := F) t)
              (S.toRepresentation (p * q) et) = ((Equiv.Perm.sign q : ℤ) : F) • w₀ := by
            apply Subtype.ext
            rw [hcoe,
              rowSymmetrizer_mul_single_mul_columnAntisymmetrizer_eq_sign_smul_field t hp hq,
              youngSymmetrizer_def, map_smul, map_mul, LinearMap.smul_apply,
              _root_.mul_apply_eq_comp, ← polytabloid_def, ← hw₀_coe, SetLike.val_smul]
          rw [hval]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
    have hinv_eq : _root_.Representation.invariants (S.toRepresentation.comp Y.subtype) =
        F ∙ w₀ := by
      refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₀_inv))
      intro w hw; rw [_root_.Representation.mem_invariants] at hw
      have hact : S.toRepresentation.asAlgebraHom (rowSymmetrizer (R := F) t) w =
          (Nat.card Y : F) • w := by
        rw [rowSymmetrizer_def, map_sum, LinearMap.sum_apply]
        have hterm : ∀ p : rowSubgroup t,
            S.toRepresentation.asAlgebraHom
              (MonoidAlgebra.of F (Equiv.Perm (Fin D.card)) p) w = w := fun p ↦ by
          rw [MonoidAlgebra.of_apply, _root_.Representation.asAlgebraHom_single_one]
          exact hw ⟨p, hrow_eq ▸ p.2⟩
        rw [Finset.sum_congr rfl fun p _ ↦ hterm p, Finset.sum_const, Finset.card_univ,
          ← Nat.card_eq_fintype_card, hcard_row, ← Nat.cast_smul_eq_nsmul F]
      have hsp := hmem_span w; rw [hact] at hsp
      have hsmul := (F ∙ w₀).smul_mem (Nat.card Y : F)⁻¹ hsp
      rwa [smul_smul, inv_mul_cancel₀ hcard_ne, one_smul] at hsmul
    rw [hinv_eq]; exact finrank_span_singleton hw₀_ne

private theorem youngSubgroup_map_finCongr {m n : ℕ} (h : m = n)
    (μ : m.Partition) (ν : n.Partition) (hp : μ.parts = ν.parts) :
    (youngSubgroup μ).map (finCongr h).permCongrHom.toMonoidHom = youngSubgroup ν := by
  subst h; obtain rfl := Nat.Partition.ext hp
  have h1 : (finCongr (rfl : m = m)).permCongrHom.toMonoidHom =
      MonoidHom.id (Equiv.Perm (Fin m)) := by ext σ x; rfl
  rw [h1, Subgroup.map_id]

/-- Over any field `F` in which `d!` is nonzero and for any partition `lam` of `d`, the
Young-subgroup fixed subspace $(S_F^\lambda)^{S_\lambda}$ has dimension $1$. -/
theorem finrank_invariants_spechtModule_youngSubgroup {F : Type*} [Field F] {d : ℕ}
    (hfac : (d.factorial : F) ≠ 0) (lam : d.Partition) :
    Module.finrank F (_root_.Representation.invariants
      ((spechtModule (R := F) lam).ρ.comp (youngSubgroup lam).subtype)) = 1 := by
  set e := (finCongr (YoungDiagram.card_ofPartition lam).symm).permCongrHom
  have hparts : lam.parts = (shapePartition (ofPartition lam)).parts := by
    rw [shapePartition_parts, YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]
  have he : (youngSubgroup lam).map e.toMonoidHom =
      youngSubgroup (shapePartition (ofPartition lam)) :=
    youngSubgroup_map_finCongr (YoungDiagram.card_ofPartition lam).symm lam
      (shapePartition (ofPartition lam)) hparts
  have hiso : (_root_.Representation.invariants
      ((spechtModule (R := F) lam).ρ.comp (youngSubgroup lam).subtype)) ≃ₗ[F]
      _root_.Representation.invariants
        ((spechtSubrepresentation (R := F) (ofPartition lam)).toRepresentation.comp
          (youngSubgroup (shapePartition (ofPartition lam))).subtype) :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨v, by
        rw [_root_.Representation.mem_invariants] at hv ⊢; intro g
        obtain ⟨h, hh, hgh⟩ := Subgroup.mem_map.mp (by rw [he]; exact g.2)
        dsimp only [e] at hgh
        have hv' := hv ⟨h, hh⟩
        simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, FDRep.of_ρ'] at hv' ⊢
        rwa [hgh] at hv'⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨v, by
        rw [_root_.Representation.mem_invariants] at hv ⊢; intro h
        have hmem : e h ∈ youngSubgroup (shapePartition (ofPartition lam)) :=
          he ▸ Subgroup.mem_map_of_mem _ h.2
        simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype, FDRep.of_ρ',
          MulEquiv.coe_toMonoidHom] using hv ⟨e h, hmem⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [hiso.finrank_eq]
  exact finrank_invariants_spechtSubrepresentation_aux hfac (ofPartition lam)
    (YoungDiagram.card_ofPartition lam)

/-- Characteristic criterion version of `finrank_invariants_spechtModule_youngSubgroup` for any
field `F` with `ringChar F = 0` or `d < ringChar F`. -/
theorem finrank_invariants_spechtModule_youngSubgroup_of_ringChar {F : Type*} [Field F] {d : ℕ}
    (hchar : ringChar F = 0 ∨ d < ringChar F) (lam : d.Partition) :
    Module.finrank F (_root_.Representation.invariants
      ((spechtModule (R := F) lam).ρ.comp (youngSubgroup lam).subtype)) = 1 :=
  finrank_invariants_spechtModule_youngSubgroup (natCast_factorial_ne_zero_of_ringChar hchar) lam

/-- **Young's rule over $\mathbb{C}$**: for any partitions `lam, nu` of `d`, the multiplicity of
`spechtModuleℂ lam` in $\mathrm{Ind}_{S_\nu}^{S_d} 1$ equals `kostkaNumber lam nu`. -/
theorem finrank_hom_spechtModule_indFDRep_youngSubgroup_kostka {d : ℕ}
    (lam nu : d.Partition) :
    Module.finrank ℂ (spechtModuleℂ lam ⟶
      indFDRep (FDRep.of (_root_.Representation.trivial ℂ (youngSubgroup nu) ℂ))) =
      kostkaNumber lam nu := by
  have _ : Invertible (Nat.card (Equiv.Perm (Fin d)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hfac : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  apply Nat.cast_injective (R := ℂ); apply mul_left_cancel₀ hfac
  have hpair := ClassFunction.characterPairing_ofFDRep_eq_finrank
    (indFDRep (FDRep.of (_root_.Representation.trivial ℂ (youngSubgroup nu) ℂ)))
    (spechtModuleℂ lam)
  rw [ClassFunction.characterPairing_symm, ClassFunction.characterPairing_ofFDRep, Nat.card_perm,
    Nat.card_fin] at hpair
  rw [← hpair, ← mul_assoc, mul_inv_cancel₀ hfac, one_mul]
  have hy := congrArg (algebraMap ℚ ℂ) (sum_spechtChar_mul_char_permutationModule lam nu)
  rw [map_sum, map_mul, map_natCast, map_natCast] at hy; rw [← hy]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hind : (indFDRep (FDRep.of
      (_root_.Representation.trivial ℂ (youngSubgroup nu) ℂ))).character π⁻¹ =
      algebraMap ℚ ℂ ((permutationModule (R := ℚ) nu).ρ.character π) := by
    have hconj : IsConj π π⁻¹ :=
      Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv π).symm
    have h1 := ClassFunction.eq_of_isConj
      (ClassFunction.ofFDRep
        (indFDRep (FDRep.of (_root_.Representation.trivial ℂ (youngSubgroup nu) ℂ)))) hconj
    simp only [ClassFunction.ofFDRep_apply] at h1
    rw [← h1, character_indFDRep, FDRep.of_ρ', char_ind_trivial, char_permutationModule,
      map_natCast]
  rw [character_spechtModuleℂ_intCast, hind, map_mul, map_intCast]

/-- **Multiplicity of $S_{\mathbb{C}}^\lambda$ in $\mathrm{Ind}_{S_\lambda}^{S_d} 1$**:
for every partition `lam` of `d`,
$\dim_{\mathbb{C}} \mathrm{Hom}_{\mathbb{C}[S_d]}(S_{\mathbb{C}}^\lambda,
\mathrm{Ind}_{S_\lambda}^{S_d} 1) = 1$. -/
theorem finrank_hom_spechtModule_indFDRep_youngSubgroup {d : ℕ} (lam : d.Partition) :
    Module.finrank ℂ (spechtModuleℂ lam ⟶
      indFDRep (FDRep.of (_root_.Representation.trivial ℂ (youngSubgroup lam) ℂ))) = 1 := by
  rw [finrank_hom_spechtModule_indFDRep_youngSubgroup_kostka, kostkaNumber_self]

private theorem finrank_hom_spechtModule_charZero_indFDRep_youngSubgroup {K : Type*} [Field K]
    [CharZero K] {d : ℕ} (lam : d.Partition) :
    Module.finrank K (spechtModule (R := K) lam ⟶
      indFDRep (FDRep.of (_root_.Representation.trivial K (youngSubgroup lam) K))) = 1 := by
  have _ : Invertible (Nat.card (Equiv.Perm (Fin d)) : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have h1 := finrank_invariants_spechtModule_youngSubgroup (F := K)
    (Nat.cast_ne_zero.mpr d.factorial_ne_zero) lam
  have hhom : Module.finrank K (indFDRep (FDRep.of
      (_root_.Representation.trivial K (youngSubgroup lam) K)) ⟶
      spechtModule (R := K) lam) = 1 := by
    rw [FDRep.finrank_hom_indFDRep]
    have heq : Module.finrank K
        (FDRep.of (_root_.Representation.trivial K (youngSubgroup lam) K) ⟶
          Subgroup.resFDRep (youngSubgroup lam) (spechtModule (R := K) lam)) =
        Module.finrank K (_root_.Representation.invariants
          ((spechtModule (R := K) lam).ρ.comp (youngSubgroup lam).subtype)) :=
      ((FDRep.forget₂HomLinearEquiv _ _).symm.trans
        (Rep.trivialHomEquivInvariants ((forget₂ _ _).obj _))).finrank_eq
    rw [heq, h1]
  have hpair := ClassFunction.characterPairing_ofFDRep_eq_finrank
    (spechtModule (R := K) lam)
    (indFDRep (FDRep.of (_root_.Representation.trivial K (youngSubgroup lam) K)))
  have hpair2 := ClassFunction.characterPairing_ofFDRep_eq_finrank
    (indFDRep (FDRep.of (_root_.Representation.trivial K (youngSubgroup lam) K)))
    (spechtModule (R := K) lam)
  rw [ClassFunction.characterPairing_symm] at hpair2
  exact (Nat.cast_injective (R := K) (hpair2.symm.trans hpair)).trans hhom

/-- Polytabloid-model version of `finrank_hom_spechtModule_indFDRep_youngSubgroup` over `ℂ`. -/
@[simp]
theorem finrank_hom_spechtModule_complex_indFDRep_youngSubgroup {d : ℕ} (lam : d.Partition) :
    Module.finrank ℂ (spechtModule (R := ℂ) lam ⟶
      indFDRep (FDRep.of (_root_.Representation.trivial ℂ (youngSubgroup lam) ℂ))) = 1 :=
  finrank_hom_spechtModule_charZero_indFDRep_youngSubgroup lam

/-- Rational version of `finrank_hom_spechtModule_indFDRep_youngSubgroup`. -/
@[simp]
theorem finrank_hom_spechtModule_rat_indFDRep_youngSubgroup {d : ℕ} (lam : d.Partition) :
    Module.finrank ℚ (spechtModule (R := ℚ) lam ⟶
      indFDRep (FDRep.of (_root_.Representation.trivial ℚ (youngSubgroup lam) ℚ))) = 1 :=
  finrank_hom_spechtModule_charZero_indFDRep_youngSubgroup lam

open scoped DominanceOrder in
/-- **Dominance unitriangularity of Kostka multiplicities**: if `f, g : d.Partition → M` in an
additive cancellative commutative monoid satisfy
$\sum_{\lambda \vdash d} K_{\lambda\nu} \cdot f(\lambda) =
\sum_{\lambda \vdash d} K_{\lambda\nu} \cdot g(\lambda)$ for all $\nu \vdash d$, then $f = g$. -/
theorem eq_of_sum_kostkaNumber_nsmul_eq {d : ℕ} {M : Type*} [AddCancelCommMonoid M]
    {f g : d.Partition → M}
    (h : ∀ nu : d.Partition,
      ∑ lam : d.Partition, kostkaNumber lam nu • f lam =
        ∑ lam : d.Partition, kostkaNumber lam nu • g lam) :
    f = g := by
  classical
  funext nu
  induction nu using WellFoundedGT.induction with
  | ind nu ih =>
    have hnu := h nu
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ nu),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ nu), kostkaNumber_self, one_nsmul,
      one_nsmul] at hnu
    have hrest : ∑ lam ∈ Finset.univ.erase nu, kostkaNumber lam nu • f lam =
        ∑ lam ∈ Finset.univ.erase nu, kostkaNumber lam nu • g lam :=
      Finset.sum_congr rfl fun lam hlam ↦ by
        have hne : lam ≠ nu := Finset.ne_of_mem_erase hlam
        by_cases hdom : lam.Dominates nu
        · rw [ih lam (lt_of_le_of_ne (DominanceOrder.partition_le_iff.mpr hdom) hne.symm)]
        · rw [kostkaNumber_eq_zero_of_not_dominates hdom, zero_nsmul, zero_nsmul]
    rw [hrest] at hnu; exact add_right_cancel hnu

/-- Ring-valued specialization of `eq_of_sum_kostkaNumber_nsmul_eq`: the Kostka matrix is
injective on functions `d.Partition → R` over any commutative ring `R`. -/
theorem eq_of_sum_kostkaNumber_mul_eq {d : ℕ} {R : Type*} [CommRing R]
    {f g : d.Partition → R}
    (h : ∀ nu : d.Partition,
      ∑ lam : d.Partition, (kostkaNumber lam nu : R) * f lam =
        ∑ lam : d.Partition, (kostkaNumber lam nu : R) * g lam) :
    f = g :=
  eq_of_sum_kostkaNumber_nsmul_eq fun nu ↦ by simpa only [nsmul_eq_mul] using h nu

/-! ### Counting Transpositions in Young Subgroups -/

private theorem two_mul_choose_two_add_self (p : ℕ) : 2 * p.choose 2 + p = p ^ 2 := by
  rw [Nat.choose_two_right]
  rcases Nat.even_or_odd p with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hmul : (k + k) * (k + k - 1) = 2 * (k * (k + k - 1)) := by ring
    rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
    rcases k with _ | k
    · simp
    · have hsub : k + 1 + (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hsub]; ring
  · have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    rw [hsub]
    have hmul : (2 * k + 1) * (2 * k) = 2 * (k * (2 * k + 1)) := by ring
    rw [hmul, Nat.mul_div_cancel_left _ (by omega)]; ring

/-- Twice the sum of $\binom{p}{2}$ over the parts $p$ of $\lambda \vdash d$, plus $d$, equals the
sum of squares $\sum_{p \in \lambda} p^2$. -/
theorem two_mul_sum_choose_two_parts_add_eq_sum_sq {d : ℕ} (lam : d.Partition) :
    2 * (lam.parts.map (Nat.choose · 2)).sum + d = (lam.parts.map (· ^ 2)).sum := by
  have h1 : 2 * (lam.parts.map (Nat.choose · 2)).sum =
      (lam.parts.map fun p ↦ 2 * p.choose 2).sum := by
    simpa only [Multiset.map_map, Function.comp_def] using
      (Multiset.sum_map_mul_left (s := lam.parts) (a := 2) (f := (Nat.choose · 2))).symm
  have h2 : (lam.parts.map fun p ↦ 2 * p.choose 2).sum + lam.parts.sum =
      (lam.parts.map fun p ↦ 2 * p.choose 2 + p).sum := by
    conv_lhs => rhs; rw [← Multiset.map_id' lam.parts]
    rw [← Multiset.sum_map_add]
  rw [lam.parts_sum] at h2
  rw [h1, h2]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun p _ ↦ two_mul_choose_two_add_self p)

private theorem card_lt_pairs_fin (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n.choose 2 := by
  rw [Fintype.card_subtype, ← Equiv.Perm.transpositionPairs_def,
    Equiv.Perm.card_transpositionPairs]

/-- The number of transpositions in $S_d$ belonging to the Young subgroup $S_\lambda$ equals
$\sum_{p \in \lambda} \binom{p}{2}$. -/
theorem card_isSwap_mem_youngSubgroup {d : ℕ} (lam : d.Partition) :
    Nat.card {τ : Equiv.Perm (Fin d) // τ ∈ youngSubgroup lam ∧ τ.IsSwap} =
      (lam.parts.map (Nat.choose · 2)).sum := by
  classical
  let L := lam.parts.sort (· ≥ ·)
  let e := youngBlocksEquiv lam
  let P := Σ i : Fin L.length, {p : Fin (L.get i) × Fin (L.get i) // p.1 < p.2}
  let φ : P → {τ : Equiv.Perm (Fin d) // τ ∈ youngSubgroup lam ∧ τ.IsSwap} :=
    fun ⟨i, ⟨(a, b), hab⟩⟩ ↦
      ⟨Equiv.swap (e ⟨i, a⟩) (e ⟨i, b⟩),
        by
          rw [mem_youngSubgroup_iff]; funext x; rw [Function.comp_apply]
          rcases eq_or_ne x (e ⟨i, a⟩) with rfl | hxa
          · simp [e]
          · rcases eq_or_ne x (e ⟨i, b⟩) with rfl | hxb
            · simp [e]
            · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb],
        ⟨e ⟨i, a⟩, e ⟨i, b⟩,
          fun h ↦ hab.ne (eq_of_heq (Sigma.mk.inj_iff.mp (e.injective h)).2), rfl⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i₁, ⟨⟨a₁, b₁⟩, h₁⟩⟩ ⟨i₂, ⟨⟨a₂, b₂⟩, h₂⟩⟩ hφ
      dsimp only at h₁ h₂
      have hswap : Equiv.swap (e ⟨i₁, a₁⟩) (e ⟨i₁, b₁⟩) =
          Equiv.swap (e ⟨i₂, a₂⟩) (e ⟨i₂, b₂⟩) := Subtype.ext_iff.mp hφ
      have hne₁ : e ⟨i₁, a₁⟩ ≠ e ⟨i₁, b₁⟩ :=
        fun h ↦ h₁.ne (eq_of_heq (Sigma.mk.inj_iff.mp (e.injective h)).2)
      have hne₂ : e ⟨i₂, a₂⟩ ≠ e ⟨i₂, b₂⟩ :=
        fun h ↦ h₂.ne (eq_of_heq (Sigma.mk.inj_iff.mp (e.injective h)).2)
      have hsupp : ({e ⟨i₁, a₁⟩, e ⟨i₁, b₁⟩} : Finset (Fin d)) =
          {e ⟨i₂, a₂⟩, e ⟨i₂, b₂⟩} := by
        have hs := congrArg Equiv.Perm.support hswap
        rwa [Equiv.Perm.support_swap hne₁, Equiv.Perm.support_swap hne₂] at hs
      have hm : e ⟨i₁, a₁⟩ ∈
          ({e ⟨i₂, a₂⟩, e ⟨i₂, b₂⟩} : Finset (Fin d)) :=
        hsupp ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have hi : i₁ = i₂ := by
        rcases hm with hm | hm <;> exact (Sigma.mk.inj_iff.mp (e.injective hm)).1
      subst hi
      have hm_b : e ⟨i₁, b₁⟩ ∈
          ({e ⟨i₁, a₂⟩, e ⟨i₁, b₂⟩} : Finset (Fin d)) :=
        hsupp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hn_a : e ⟨i₁, a₂⟩ ∈
          ({e ⟨i₁, a₁⟩, e ⟨i₁, b₁⟩} : Finset (Fin d)) :=
        hsupp.symm ▸ Finset.mem_insert_self _ _
      have hn_b : e ⟨i₁, b₂⟩ ∈
          ({e ⟨i₁, a₁⟩, e ⟨i₁, b₁⟩} : Finset (Fin d)) :=
        hsupp.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton, EmbeddingLike.apply_eq_iff_eq,
        Sigma.mk.inj_iff, heq_eq_eq, true_and, ← Fin.val_inj] at hm hm_b hn_a hn_b
      have hlt₁ : a₁.val < b₁.val := h₁
      have hlt₂ : a₂.val < b₂.val := h₂
      have ha : a₁ = a₂ := Fin.ext (by omega)
      have hb : b₁ = b₂ := Fin.ext (by omega)
      subst ha hb; rfl
    · rintro ⟨τ, hmem, x, y, hxy, hτ⟩
      subst hτ
      obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective x
      obtain ⟨⟨j, b⟩, rfl⟩ := e.surjective y
      have hij : i = j := by
        have hb_eq := congrFun ((mem_youngSubgroup_iff lam _).mp hmem) (e ⟨i, a⟩)
        simp only [e, Function.comp_apply, Equiv.swap_apply_left,
          youngBlock_youngBlocksEquiv] at hb_eq
        exact hb_eq.symm
      subst hij
      have hab : a ≠ b := fun h ↦ hxy (h ▸ rfl)
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact ⟨⟨i, ⟨(a, b), hlt⟩⟩, rfl⟩
      · exact absurd rfl hab
      · exact ⟨⟨i, ⟨(b, a), hgt⟩⟩, Subtype.ext (Equiv.swap_comm _ _)⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [card_lt_pairs_fin, List.get_eq_getElem]
  rw [Fin.sum_univ_fun_getElem L (fun x : ℕ ↦ x.choose 2), ← Multiset.sum_coe,
    ← Multiset.map_coe]
  simp only [L, Multiset.sort_eq]

/-- Finset-filter form of `card_isSwap_mem_youngSubgroup`. -/
theorem card_filter_isSwap_mem_youngSubgroup {d : ℕ} (lam : d.Partition)
    [DecidablePred fun τ : Equiv.Perm (Fin d) ↦ τ ∈ youngSubgroup lam ∧ τ.IsSwap] :
    (Finset.univ.filter fun τ : Equiv.Perm (Fin d) ↦
      τ ∈ youngSubgroup lam ∧ τ.IsSwap).card =
      (lam.parts.map (Nat.choose · 2)).sum := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, card_isSwap_mem_youngSubgroup]

private theorem card_isSwap_perm_fin (d : ℕ) :
    Nat.card {τ : Equiv.Perm (Fin d) // τ.IsSwap} = d.choose 2 := by
  have h := card_isSwap_mem_youngSubgroup (Nat.Partition.indiscrete d)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Nat.choose_zero_succ]
    rw [Nat.card_eq_zero]; exact Or.inl ⟨fun ⟨_, x, _, _, _⟩ ↦ Fin.elim0 x⟩
  · rw [youngSubgroup_indiscrete, Nat.Partition.indiscrete_parts hd.ne',
      Multiset.map_singleton, Multiset.sum_singleton] at h
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun τ ↦
      ⟨fun hτ ↦ ⟨Subgroup.mem_top τ, hτ⟩, fun hτ ↦ hτ.2⟩)).trans h

/-- Twice the number of transpositions in $S_d \setminus S_\lambda$, plus
$\sum_{p \in \lambda} p^2$, equals $d^2$. -/
theorem two_mul_card_isSwap_notMem_youngSubgroup_add_sum_sq {d : ℕ} (lam : d.Partition) :
    2 * Nat.card {τ : Equiv.Perm (Fin d) // τ ∉ youngSubgroup lam ∧ τ.IsSwap} +
      (lam.parts.map (· ^ 2)).sum = d ^ 2 := by
  classical
  have hpart : Nat.card {τ : Equiv.Perm (Fin d) // τ ∈ youngSubgroup lam ∧ τ.IsSwap} +
      Nat.card {τ : Equiv.Perm (Fin d) // τ ∉ youngSubgroup lam ∧ τ.IsSwap} =
      d.choose 2 := by
    rw [← card_isSwap_perm_fin d, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype]
    have h1 : (Finset.univ.filter fun τ : Equiv.Perm (Fin d) ↦
          τ ∈ youngSubgroup lam ∧ τ.IsSwap) =
        (Finset.univ.filter (Equiv.Perm.IsSwap (α := Fin d))).filter
          (· ∈ youngSubgroup lam) := by
      ext τ; simp [and_comm]
    have h2 : (Finset.univ.filter fun τ : Equiv.Perm (Fin d) ↦
          τ ∉ youngSubgroup lam ∧ τ.IsSwap) =
        (Finset.univ.filter (Equiv.Perm.IsSwap (α := Fin d))).filter
          (· ∉ youngSubgroup lam) := by
      ext τ; simp [and_comm]
    rw [h1, h2, Finset.card_filter_add_card_filter_not]
  rw [card_isSwap_mem_youngSubgroup] at hpart
  have hsq := two_mul_sum_choose_two_parts_add_eq_sum_sq lam
  have hd2 := two_mul_choose_two_add_self d
  omega

end YoungSubgroupFixedVectors

/-! ### Transposition Defect $p(\lambda)$ and $3$-Cycle Specht Characters -/

section TranspositionDefect

/-- For a partition `lam` of `d`, the **transposition defect** $p(\lambda) \in \mathbb{N}$ is $0$
when $d < 2$, and for $2 \le d$ equals the dimension of the $(-1)$-eigenspace of the adjacent
transposition $(0 \; 1)$ on the complex Specht module `TauCeti.spechtModuleℂ lam`. -/
noncomputable def spechtTranspositionDefect {d : ℕ} (lam : d.Partition) : ℕ :=
  if hd : 2 ≤ d then
    Module.finrank ℂ (Module.End.eigenspace
      ((spechtModuleℂ lam).ρ (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)) (-1))
  else 0

/-- Defining equation for `TauCeti.spechtTranspositionDefect`. -/
theorem spechtTranspositionDefect_def {d : ℕ} (lam : d.Partition) :
    spechtTranspositionDefect lam =
      if hd : 2 ≤ d then
        Module.finrank ℂ (Module.End.eigenspace
          ((spechtModuleℂ lam).ρ (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)) (-1))
      else 0 := (rfl)

/-- For $d < 2$, `spechtTranspositionDefect` vanishes. -/
@[simp]
theorem spechtTranspositionDefect_of_lt_two {d : ℕ} (hd : d < 2) (lam : d.Partition) :
    spechtTranspositionDefect lam = 0 :=
  dite_eq_right (by omega)

/-- For every transposition `σ` in $S_d$, `spechtTranspositionDefect lam` equals the dimension of
the $(-1)$-eigenspace of `σ` on `spechtModuleℂ lam`. -/
theorem spechtTranspositionDefect_eq_finrank_eigenspace_of_isSwap {d : ℕ} (lam : d.Partition)
    {σ : Equiv.Perm (Fin d)} (hσ : σ.IsSwap) :
    spechtTranspositionDefect lam =
      Module.finrank ℂ (Module.End.eigenspace ((spechtModuleℂ lam).ρ σ) (-1)) := by
  obtain ⟨x, y, hxy, rfl⟩ := hσ
  have hd : 2 ≤ d := by
    by_contra hlt
    have _ : Subsingleton (Fin d) := Fin.subsingleton_iff_le_one.mpr (by omega)
    exact hxy (Subsingleton.elim x y)
  rw [spechtTranspositionDefect_def, dite_eq_left hd]
  set σ₀ : Equiv.Perm (Fin d) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hne₀ : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp
  obtain ⟨g, hg⟩ := isConj_iff.mp (Equiv.Perm.isConj_swap hne₀ hxy)
  let ρ := (spechtModuleℂ lam).ρ
  let e : Module.End.eigenspace (ρ σ₀) (-1) ≃ₗ[ℂ]
      Module.End.eigenspace (ρ (Equiv.swap x y)) (-1) :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨ρ g v, by
        rw [Module.End.mem_eigenspace_iff] at hv ⊢
        rw [← hg, map_mul, map_mul, _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp,
          ← _root_.mul_apply_eq_comp (ρ g⁻¹), ← map_mul, inv_mul_cancel, map_one,
          _root_.one_apply_eq_self, hv, map_smul]⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨ρ g⁻¹ w, by
        rw [Module.End.mem_eigenspace_iff] at hw ⊢
        have hgs : σ₀ = g⁻¹ * Equiv.swap x y * g := by rw [← hg]; group; rfl
        rw [hgs, map_mul, map_mul, _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp,
          ← _root_.mul_apply_eq_comp (ρ g), ← map_mul, mul_inv_cancel, map_one,
          _root_.one_apply_eq_self, hw, map_smul]⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext <| by
        dsimp only
        rw [← _root_.mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
          _root_.one_apply_eq_self]
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext <| by
        dsimp only
        rw [← _root_.mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
          _root_.one_apply_eq_self]
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun c _ ↦ Subtype.ext (map_smul _ c _) }
  exact e.finrank_eq

/-- **Transposition defect character formula**: for every transposition $\sigma \in S_d$,
$2 p(\lambda) = \dim_{\mathbb{C}} S_{\mathbb{C}}^\lambda - \chi^\lambda(\sigma)$ in $\mathbb{Z}$
(avoiding integer-division truncation). -/
theorem two_mul_spechtTranspositionDefect_eq {d : ℕ} (lam : d.Partition)
    {σ : Equiv.Perm (Fin d)} (hσ : σ.IsSwap) :
    (2 * spechtTranspositionDefect lam : ℤ) =
      (Module.finrank ℂ (spechtModuleℂ lam) : ℤ) - spechtChar lam σ := by
  rw [spechtTranspositionDefect_eq_finrank_eigenspace_of_isSwap lam hσ]
  let T : Module.End ℂ (spechtModuleℂ lam) := (spechtModuleℂ lam).ρ σ
  have hsq : ∀ v : spechtModuleℂ lam, T (T v) = v := fun v ↦ by
    obtain ⟨x, y, _, rfl⟩ := hσ
    change ((spechtModuleℂ lam).ρ (Equiv.swap x y) *
      (spechtModuleℂ lam).ρ (Equiv.swap x y)) v = v
    rw [← map_mul, Equiv.swap_mul_self, map_one, _root_.one_apply_eq_self]
  let P : Module.End ℂ (spechtModuleℂ lam) := (2 : ℂ)⁻¹ • (LinearMap.id - T)
  have hproj : LinearMap.IsProj (Module.End.eigenspace T (-1)) P :=
    { map_mem := fun v ↦ by
        rw [Module.End.mem_eigenspace_iff]; dsimp only [P]
        rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_sub,
          hsq v, neg_one_smul, ← smul_neg, neg_sub]
      map_id := fun v hv ↦ by
        have hTv : T v = -v := by
          simpa only [neg_one_smul] using Module.End.mem_eigenspace_iff.mp hv
        dsimp only [P]
        rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, hTv, sub_neg_eq_add,
          ← two_smul ℂ v, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] }
  have htr := hproj.trace
  have htr_eval : LinearMap.trace ℂ (spechtModuleℂ lam) P =
      (2 : ℂ)⁻¹ *
        ((Module.finrank ℂ (spechtModuleℂ lam) : ℂ) - (spechtChar lam σ : ℂ)) := by
    dsimp only [P]
    have hid :
        (LinearMap.id : Module.End ℂ (spechtModuleℂ lam)) = (spechtModuleℂ lam).ρ 1 := by
      rw [map_one]; rfl
    rw [map_smul, map_sub, smul_eq_mul, hid]
    congr 1
    have h1 : LinearMap.trace ℂ (spechtModuleℂ lam) ((spechtModuleℂ lam).ρ 1) =
        (Module.finrank ℂ (spechtModuleℂ lam) : ℂ) := by
      simpa only [FDRep.character] using FDRep.char_one (spechtModuleℂ lam)
    have h2 : LinearMap.trace ℂ (spechtModuleℂ lam) T = (spechtChar lam σ : ℂ) := by
      simpa only [FDRep.character] using character_spechtModuleℂ_intCast lam σ
    rw [h1, h2]
  rw [htr_eval] at htr
  apply Int.cast_injective (α := ℂ)
  have hmul := congrArg ((2 : ℂ) * ·) htr.symm
  rw [← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul] at hmul
  push_cast; exact hmul

private theorem eq_indiscrete_of_le_one {d : ℕ} (hd : d ≤ 1) (lam : d.Partition) :
    lam = Nat.Partition.indiscrete d := by
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
  · exact Subsingleton.elim _ _
  · apply Nat.Partition.ext
    have hsum := lam.parts_sum
    have hne : lam.parts ≠ 0 := fun h0 ↦ by rw [h0] at hsum; simp at hsum
    have hpos : 0 < lam.parts.card := Multiset.card_pos.mpr hne
    have hcard1 : lam.parts.card = 1 := le_antisymm lam.card_parts_le hpos
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hcard1
    rw [ha, Multiset.sum_singleton] at hsum
    rw [ha, hsum, Nat.Partition.indiscrete_parts one_ne_zero]

/-- **Frobenius total-content identity for `spechtTranspositionDefect`**: for every
$d \in \mathbb{N}$ and $\lambda \vdash d$,
$\binom{d}{2} (2 p(\lambda)) =
(\binom{d}{2} - \kappa(\lambda)) \dim_{\mathbb{C}} S_{\mathbb{C}}^\lambda$. -/
theorem choose_two_mul_two_mul_spechtTranspositionDefect {d : ℕ} (lam : d.Partition) :
    (d.choose 2 : ℤ) * (2 * spechtTranspositionDefect lam : ℤ) =
      ((d.choose 2 : ℤ) - lam.totalContent) *
        (Module.finrank ℂ (spechtModuleℂ lam) : ℤ) := by
  by_cases hd : 2 ≤ d
  · have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp
    have hσ : (Equiv.swap (⟨0, by omega⟩ : Fin d) ⟨1, by omega⟩).IsSwap :=
      ⟨_, _, hne, rfl⟩
    rw [two_mul_spechtTranspositionDefect_eq lam hσ, mul_sub,
      choose_two_mul_spechtChar_swap lam hne, finrank_spechtModuleℂ, ← lam.totalContent_def]
    ring
  · have hlt : d < 2 := by omega
    rw [eq_indiscrete_of_le_one (by omega) lam, Nat.Partition.totalContent_indiscrete,
      spechtTranspositionDefect_of_lt_two hlt, Nat.choose_eq_zero_of_lt hlt]
    simp

/-- **Conjugate complementarity**: for $d \ge 2$ and $\lambda \vdash d$,
$p(\lambda^t) + p(\lambda) = \dim_{\mathbb{C}} S_{\mathbb{C}}^\lambda$. -/
theorem spechtTranspositionDefect_conjugate_add {d : ℕ} (hd : 2 ≤ d) (lam : d.Partition) :
    spechtTranspositionDefect lam.conjugate + spechtTranspositionDefect lam =
      Module.finrank ℂ (spechtModuleℂ lam) := by
  set σ : Equiv.Perm (Fin d) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp
  have hσ : σ.IsSwap := ⟨_, _, hne, rfl⟩
  have h1 := two_mul_spechtTranspositionDefect_eq lam.conjugate hσ
  have h2 := two_mul_spechtTranspositionDefect_eq lam hσ
  have hchar : spechtChar lam.conjugate σ = -spechtChar lam σ := by
    rw [spechtChar_conjugate, Equiv.Perm.sign_swap hne]; simp
  have hdim : Module.finrank ℂ (spechtModuleℂ lam.conjugate) =
      Module.finrank ℂ (spechtModuleℂ lam) := by
    have hc1 := spechtChar_conjugate lam 1
    rw [Equiv.Perm.sign_one, Units.val_one, one_mul, spechtChar_one, spechtChar_one,
      ← finrank_spechtModuleℂ, ← finrank_spechtModuleℂ] at hc1
    exact Int.ofNat.inj hc1
  omega

/-- Sharpness of `2 ≤ d` in `spechtTranspositionDefect_conjugate_add`: at $d = 1$,
$p(\lambda^t) + p(\lambda) = 0 \ne 1 = \dim_{\mathbb{C}} S_{\mathbb{C}}^\lambda$. -/
theorem spechtTranspositionDefect_conjugate_add_one (lam : (1 : ℕ).Partition) :
    spechtTranspositionDefect lam.conjugate + spechtTranspositionDefect lam = 0 ∧
      Module.finrank ℂ (spechtModuleℂ lam) = 1 := by
  refine ⟨by simp, ?_⟩
  rw [eq_indiscrete_of_le_one le_rfl lam, finrank_spechtModuleℂ, finrank_spechtModule_indiscrete]

/-- **Young branching recursion for `spechtTranspositionDefect`**: for $d \ge 3$ and
$\lambda \vdash d$,
$p(\lambda) = \sum_{\mu \vdash d - 1,\, \mu \subseteq \lambda} p(\mu)$. -/
theorem spechtTranspositionDefect_eq_sum_lowerCovers {d : ℕ} (hd : 3 ≤ d) (lam : d.Partition) :
    spechtTranspositionDefect lam =
      ∑ mu : (d - 1).Partition with ofPartition mu ≤ ofPartition lam,
        spechtTranspositionDefect mu := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hsub : m + 3 - 1 = m + 2 := by omega
  revert lam; rw [hsub]; intro lam
  let τ : Equiv.Perm (Fin (m + 2)) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hne_τ : (⟨0, by omega⟩ : Fin (m + 2)) ≠ ⟨1, by omega⟩ := by simp
  have hτ : τ.IsSwap := ⟨_, _, hne_τ, rfl⟩
  let σ : Equiv.Perm (Fin (m + 2 + 1)) := Equiv.Perm.finCastSuccHom (m + 2) τ
  have hσ_eq : σ = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Equiv.Perm.finCastSuccHom_apply_last, Equiv.swap_apply_of_ne_of_ne] <;>
        simp [Fin.ext_iff]
    · rw [Equiv.Perm.finCastSuccHom_apply_castSucc]
      rcases eq_or_ne j ⟨0, by omega⟩ with rfl | hj0
      · simp [τ]
      · rcases eq_or_ne j ⟨1, by omega⟩ with rfl | hj1
        · simp [τ]
        · have hj0' : j.castSucc ≠ ⟨0, by omega⟩ := fun h ↦
            hj0 (Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val h))
          have hj1' : j.castSucc ≠ ⟨1, by omega⟩ := fun h ↦
            hj1 (Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val h))
          rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1, Equiv.swap_apply_of_ne_of_ne hj0' hj1']
  have hσ : σ.IsSwap := hσ_eq ▸ ⟨_, _, by simp, rfl⟩
  have hL := two_mul_spechtTranspositionDefect_eq lam hσ
  rw [finrank_spechtModuleℂ, finrank_spechtModule_eq_sum_le lam, spechtChar_finCastSuccHom lam τ,
    Nat.cast_sum, ← Finset.sum_sub_distrib] at hL
  have hsum : ∑ x ∈ Finset.univ.filter (fun mu : (m + 2).Partition ↦
      ofPartition mu ≤ ofPartition lam),
      ((Module.finrank ℚ (spechtModule (R := ℚ) x) : ℤ) - spechtChar x τ) =
      2 * (∑ mu : (m + 2).Partition with ofPartition mu ≤ ofPartition lam,
        spechtTranspositionDefect mu : ℕ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun mu _ ↦ ?_
    rw [← finrank_spechtModuleℂ, ← two_mul_spechtTranspositionDefect_eq mu hτ]
  rw [hsum] at hL; omega

private noncomputable def cornersEquivLowerPartitions {n : ℕ} (lam : (n + 1).Partition) :
    (ofPartition lam).corners ≃ {mu : n.Partition // ofPartition mu ≤ ofPartition lam} :=
  Equiv.ofBijective
    (fun c ↦ ⟨(YoungDiagram.mem_corners.mp c.2).erasePartition,
      YoungDiagram.ofPartition_erasePartition _ ▸ YoungDiagram.erase_le _ _⟩)
    ⟨fun c₁ c₂ h ↦ by
      have hdiag := congrArg (fun x : {mu : n.Partition // _} ↦ ofPartition x.1) h
      dsimp only at hdiag
      rw [YoungDiagram.ofPartition_erasePartition, YoungDiagram.ofPartition_erasePartition] at hdiag
      have hcard : (ofPartition lam).card = ((ofPartition lam).erase c₁.1).card + 1 := by
        have := (YoungDiagram.mem_corners.mp c₁.2).card_erase; omega
      exact Subtype.ext (((YoungDiagram.le_iff_existsUnique_corner_erase hcard).mp
        (YoungDiagram.erase_le _ _)).unique ⟨c₁.2, rfl⟩ ⟨c₂.2, hdiag⟩),
    fun ⟨mu, hle⟩ ↦ by
      obtain ⟨c, ⟨hc_mem, hmu⟩, -⟩ := (YoungDiagram.le_iff_existsUnique_corner_erase
        (by rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition])).mp hle
      exact ⟨⟨c, hc_mem⟩, Subtype.ext (YoungDiagram.ofPartition_injective
        (by rw [YoungDiagram.ofPartition_erasePartition, ← hmu]))⟩⟩

/-- Removable-corner form of Young's branching recursion for `spechtTranspositionDefect` when
$n \ge 2$ (degree $n + 1 \ge 3$). -/
theorem spechtTranspositionDefect_eq_sum_corners {n : ℕ} (hn : 2 ≤ n)
    (lam : (n + 1).Partition) :
    spechtTranspositionDefect lam =
      ∑ c ∈ (ofPartition lam).corners.attach,
        spechtTranspositionDefect (YoungDiagram.mem_corners.mp c.2).erasePartition := by
  classical
  rw [spechtTranspositionDefect_eq_sum_lowerCovers (by omega : 3 ≤ n + 1) lam,
    Finset.sum_subtype (p := (ofPartition · ≤ ofPartition lam)) _ (fun _ ↦ by simp),
    ← Finset.univ_eq_attach]
  exact (Fintype.sum_equiv (cornersEquivLowerPartitions lam) _ _ fun _ ↦ rfl).symm

/-- The trivial partition $(d)$ has transposition defect $0$ for every $d \in \mathbb{N}$. -/
@[simp]
theorem spechtTranspositionDefect_indiscrete (d : ℕ) :
    spechtTranspositionDefect (Nat.Partition.indiscrete d) = 0 := by
  by_cases hd : 2 ≤ d
  · have hσ : (Equiv.swap (⟨0, by omega⟩ : Fin d) ⟨1, by omega⟩).IsSwap :=
      ⟨_, _, by simp, rfl⟩
    have h := two_mul_spechtTranspositionDefect_eq (Nat.Partition.indiscrete d) hσ
    rw [finrank_spechtModuleℂ, finrank_spechtModule_indiscrete, spechtChar_indiscrete] at h
    omega
  · exact spechtTranspositionDefect_of_lt_two (by omega) _

/-- For $d \ge 2$, the sign partition $(1^d)$ has transposition defect $1$. -/
theorem spechtTranspositionDefect_ones {d : ℕ} (hd : 2 ≤ d) :
    spechtTranspositionDefect (TauCeti.Nat.Partition.ones d) = 1 := by
  have h := spechtTranspositionDefect_conjugate_add hd (Nat.Partition.indiscrete d)
  rwa [conjugate_indiscrete, spechtTranspositionDefect_indiscrete, add_zero,
    finrank_spechtModuleℂ, finrank_spechtModule_indiscrete] at h

/-- Sharpness of `3 ≤ d` in `spechtTranspositionDefect_eq_sum_lowerCovers`: at $d = 2$ and
$\lambda = (1, 1)$, $p((1, 1)) = 1$ whereas every $\mu \vdash 1$ has $p(\mu) = 0$. -/
theorem spechtTranspositionDefect_ones_two_ne_sum :
    spechtTranspositionDefect (TauCeti.Nat.Partition.ones 2) = 1 ∧
      (∑ mu : (1 : ℕ).Partition with ofPartition mu ≤
        ofPartition (TauCeti.Nat.Partition.ones 2), spechtTranspositionDefect mu) = 0 := by
  classical
  exact ⟨spechtTranspositionDefect_ones le_rfl,
    Finset.sum_eq_zero fun mu _ ↦ spechtTranspositionDefect_of_lt_two (by omega) mu⟩

private theorem eq_singletonSecondRow_of_parts {m : ℕ} {lam : (m + 2).Partition}
    (hlam : lam.parts = {m + 1, 1}) :
    lam = TauCeti.Nat.Partition.singletonSecondRow m :=
  Nat.Partition.ext (hlam.trans (TauCeti.Nat.Partition.singletonSecondRow_parts m).symm)

private theorem spechtChar_singletonSecondRow_add_one {m : ℕ} (σ : Equiv.Perm (Fin (m + 2))) :
    spechtChar (TauCeti.Nat.Partition.singletonSecondRow m) σ + 1 =
      Nat.card {x : Fin (m + 2) // σ x = x} := by
  have hprod := congrFun (Representation.char_iso
    (permutationModuleSingletonSecondRowEquivProd m)) σ
  rw [Representation.char_prod, Representation.char_trivial, Module.finrank_self, Nat.cast_one,
    char_permutationModule_singletonSecondRow,
    congrFun (Representation.char_iso
      (standardRepresentationEquivSpechtModuleSingletonSecondRow m)) σ,
    FDRep.character_ρ, ← spechtChar_cast] at hprod
  have hq : (spechtChar (TauCeti.Nat.Partition.singletonSecondRow m) σ : ℚ) + 1 =
      (Nat.card {x : Fin (m + 2) // σ x = x} : ℚ) := by linarith
  exact_mod_cast hq

/-- For $d \ge 2$ and any partition $\lambda \vdash d$ with parts $\{d - 1, 1\}$ (the standard
representation), `spechtTranspositionDefect lam = 1`. -/
theorem spechtTranspositionDefect_of_parts_pred_one {d : ℕ} (hd : 2 ≤ d) {lam : d.Partition}
    (hlam : lam.parts = {d - 1, 1}) :
    spechtTranspositionDefect lam = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hparts : lam.parts = {m + 1, 1} := by simpa using hlam
  rw [eq_singletonSecondRow_of_parts hparts]
  set σ : Equiv.Perm (Fin (m + 2)) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hne : (⟨0, by omega⟩ : Fin (m + 2)) ≠ ⟨1, by omega⟩ := by simp
  have hσ : σ.IsSwap := ⟨_, _, hne, rfl⟩
  have h2 := two_mul_spechtTranspositionDefect_eq (TauCeti.Nat.Partition.singletonSecondRow m) hσ
  have hch := spechtChar_singletonSecondRow_add_one σ
  have hfix : Nat.card {x : Fin (m + 2) // σ x = x} = m := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hcompl : (Finset.univ.filter fun x : Fin (m + 2) ↦ σ x = x) = (σ.support)ᶜ := by
      ext x; simp [Equiv.Perm.mem_support]
    rw [hcompl, Finset.card_compl, Fintype.card_fin, Equiv.Perm.support_swap hne,
      Finset.card_pair hne]; omega
  rw [hfix] at hch
  rw [finrank_spechtModuleℂ, finrank_spechtModule_singletonSecondRow] at h2
  omega

/-! ### Pieri Characterization of $\mathrm{Ind}_{S_{d-2} \times S_2}^{S_d} 1$ and the $3$-Cycle
Character of $(d - 2, 2)$ -/

private theorem sort_parts_pair {a b : ℕ} (hab : b ≤ a) :
    ({a, b} : Multiset ℕ).sort (· ≥ ·) = [a, b] := by
  rw [Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simpa using hab),
    Multiset.sort_singleton]

private theorem interlacedBy_indiscrete_two_iff {m : ℕ} (kap : (m + 4).Partition) :
    (ofPartition kap).InterlacedBy (ofPartition (Nat.Partition.indiscrete (m + 2))) ↔
      kap = Nat.Partition.indiscrete (m + 4) ∨
        kap.parts = {m + 3, 1} ∨ kap.parts = {m + 2, 2} := by
  have hind_sort : (Nat.Partition.indiscrete (m + 2)).parts.sort (· ≥ ·) = [m + 2] := by
    rw [Nat.Partition.indiscrete_parts (by omega), Multiset.sort_singleton]
  have hind0 : (ofPartition (Nat.Partition.indiscrete (m + 2))).rowLen 0 = m + 2 := by
    rw [YoungDiagram.rowLen_ofPartition, hind_sort]; rfl
  have hind1 : ∀ i ≥ 1, (ofPartition (Nat.Partition.indiscrete (m + 2))).rowLen i = 0 :=
    fun i hi ↦ by
      rw [YoungDiagram.rowLen_ofPartition, hind_sort, List.getD_eq_default _ _ (by simp; omega)]
  refine ⟨fun hint ↦ ?_, fun h ↦ ?_⟩
  · rw [YoungDiagram.interlacedBy_iff] at hint
    have h0 := hint 0; rw [hind0] at h0
    have h1 := hint 1; rw [hind1 1 le_rfl] at h1
    have hcol : (ofPartition kap).colLen 0 ≤ 2 := by
      by_contra hgt
      have hmem : (2, 0) ∈ ofPartition kap := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
      have hr2 : 0 < (ofPartition kap).rowLen 2 := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      have hle0 : (ofPartition kap).rowLen 2 ≤ 0 := h1.1
      exact absurd hr2 (by omega)
    have hsum := YoungDiagram.card_eq_sum_range_rowLen (ofPartition kap) hcol
    rw [YoungDiagram.card_ofPartition, Finset.sum_range_succ, Finset.sum_range_one] at hsum
    have hlen : (kap.parts.sort (· ≥ ·)).length ≤ 2 := by
      rw [Multiset.length_sort, ← YoungDiagram.colLen_zero_ofPartition]
      exact hcol
    have hr0_eq := YoungDiagram.rowLen_ofPartition kap 0
    have hr1_eq := YoungDiagram.rowLen_ofPartition kap 1
    rcases hp : kap.parts.sort (· ≥ ·) with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
    · have hs : (kap.parts.sort (· ≥ ·)).sum = m + 4 := by
        rw [← Multiset.sum_coe, Multiset.sort_eq, kap.parts_sum]
      rw [hp] at hs; simp at hs
    · left; apply Nat.Partition.ext
      have hs : (kap.parts.sort (· ≥ ·)).sum = m + 4 := by
        rw [← Multiset.sum_coe, Multiset.sort_eq, kap.parts_sum]
      rw [hp, List.sum_singleton] at hs; subst hs
      rw [← Multiset.sort_eq kap.parts (· ≥ ·), hp, Nat.Partition.indiscrete_parts (by omega)]
      rfl
    · rw [hp] at hr0_eq hr1_eq
      simp only [List.getD_cons_zero, List.getD_cons_succ] at hr0_eq hr1_eq
      have hb_pos : 0 < b := kap.parts_pos (by rw [← Multiset.mem_sort (· ≥ ·), hp]; simp)
      have hparts_eq : kap.parts = {a, b} := by
        rw [← Multiset.sort_eq kap.parts (· ≥ ·), hp]; rfl
      rcases (show b = 1 ∨ b = 2 by omega) with rfl | rfl
      · right; left; have ha : a = m + 3 := by omega
        subst ha; exact hparts_eq
      · right; right; have ha : a = m + 2 := by omega
        subst ha; exact hparts_eq
    · rw [hp] at hlen; simp at hlen
  · rw [YoungDiagram.interlacedBy_iff]
    have check_pair : ∀ a b : ℕ, b ≤ a → m + 2 ≤ a → b ≤ m + 2 →
        kap.parts = {a, b} → ∀ i,
          (ofPartition kap).rowLen (i + 1) ≤
            (ofPartition (Nat.Partition.indiscrete (m + 2))).rowLen i ∧
          (ofPartition (Nat.Partition.indiscrete (m + 2))).rowLen i ≤
            (ofPartition kap).rowLen i := fun a b hab ha hb hkp i ↦ by
      have hs : kap.parts.sort (· ≥ ·) = [a, b] := hkp ▸ sort_parts_pair hab
      rcases i with _ | _ | i
      · rw [hind0, YoungDiagram.rowLen_ofPartition, YoungDiagram.rowLen_ofPartition, hs]
        exact ⟨hb, ha⟩
      · rw [hind1 1 le_rfl, YoungDiagram.rowLen_ofPartition, YoungDiagram.rowLen_ofPartition, hs]
        exact ⟨le_rfl, Nat.zero_le _⟩
      · rw [hind1 (i + 2) (by omega), YoungDiagram.rowLen_ofPartition,
          YoungDiagram.rowLen_ofPartition, hs]
        exact ⟨le_rfl, le_rfl⟩
    rcases h with rfl | h1 | h2
    · intro i
      have hs : (Nat.Partition.indiscrete (m + 4)).parts.sort (· ≥ ·) = [m + 4] := by
        rw [Nat.Partition.indiscrete_parts (by omega), Multiset.sort_singleton]
      rcases i with _ | i
      · rw [hind0, YoungDiagram.rowLen_ofPartition, YoungDiagram.rowLen_ofPartition, hs]
        simp only [List.getD_cons_zero]
        exact ⟨Nat.zero_le _, by omega⟩
      · rw [hind1 (i + 1) (by omega), YoungDiagram.rowLen_ofPartition,
          YoungDiagram.rowLen_ofPartition, hs]
        exact ⟨le_rfl, le_rfl⟩
    · exact check_pair (m + 3) 1 (by omega) (by omega) (by omega) h1
    · exact check_pair (m + 2) 2 (by omega) le_rfl (by omega) h2

private noncomputable def twoPartPartition (m : ℕ) : (m + 4).Partition where
  parts := {m + 2, 2}
  parts_pos {x} hx := by simp at hx; omega
  parts_sum := by simp

private theorem twoPartPartition_parts (m : ℕ) :
    (twoPartPartition m).parts = {m + 2, 2} := rfl

private theorem character_indFDRep_finBlockSubgroup_two {m : ℕ}
    (σ : Equiv.Perm (Fin (m + 2 + 2))) :
    (indFDRep (FDRep.of (_root_.Representation.trivial ℚ
      (Equiv.Perm.finBlockSubgroup (m + 2) 2) ℚ))).character σ =
      (spechtChar (Nat.Partition.indiscrete (m + 4)) σ : ℚ) +
        (spechtChar (TauCeti.Nat.Partition.singletonSecondRow (m + 2)) σ : ℚ) +
        (spechtChar (twoPartPartition m) σ : ℚ) := by
  classical
  have houter : ClassFunction.ofFDRep (indFDRep (FDRep.of
      (_root_.Representation.trivial ℚ (Equiv.Perm.finBlockSubgroup (m + 2) 2) ℚ))) =
      ClassFunction.outerIndProd
        (ClassFunction.ofFDRep (spechtModule (R := ℚ) (Nat.Partition.indiscrete (m + 2))))
        (ClassFunction.ofFDRep (spechtModule (R := ℚ) (Nat.Partition.indiscrete 2))) := by
    rw [ClassFunction.outerIndProd_def, ← Subgroup.indClassFunction_ofFDRep]
    congr 1; ext s
    rw [ClassFunction.ofFDRep_apply, FDRep.character_of_trivial, ClassFunction.comap_apply,
      ClassFunction.externalProd_apply, ClassFunction.ofFDRep_apply, ClassFunction.ofFDRep_apply,
      ← spechtChar_cast, ← spechtChar_cast, spechtChar_indiscrete, spechtChar_indiscrete]
    simp
  have happ := congrArg (fun f : ClassFunction ℚ _ ↦ f.1 σ)
    (houter.trans (outerIndProd_spechtModule_indiscrete_eq_sum (a := m + 2) (b := 2)
      (Nat.Partition.indiscrete (m + 2))))
  simp only [ClassFunction.ofFDRep_apply, Submodule.coe_sum, Finset.sum_apply,
    ← spechtChar_cast] at happ
  rw [happ]
  let p0 := Nat.Partition.indiscrete (m + 4)
  let p1 := TauCeti.Nat.Partition.singletonSecondRow (m + 2)
  let p2 := twoPartPartition m
  have hp1_parts : p1.parts = {m + 3, 1} := TauCeti.Nat.Partition.singletonSecondRow_parts (m + 2)
  have hne01 : p0 ≠ p1 := fun h ↦ by
    have := congrArg (fun q : (m + 4).Partition ↦ q.parts.card) h
    rw [Nat.Partition.indiscrete_parts (by omega), hp1_parts] at this; simp at this
  have hne02 : p0 ≠ p2 := fun h ↦ by
    have := congrArg (fun q : (m + 4).Partition ↦ q.parts.card) h
    rw [Nat.Partition.indiscrete_parts (by omega), twoPartPartition_parts] at this; simp at this
  have hne12 : p1 ≠ p2 := fun h ↦ by
    have hmem : (2 : ℕ) ∈ p1.parts := h ▸ by rw [twoPartPartition_parts]; simp
    rw [hp1_parts] at hmem; simp at hmem
  have hmem0 : (ofPartition p0).InterlacedBy (ofPartition (Nat.Partition.indiscrete (m + 2))) :=
    (interlacedBy_indiscrete_two_iff p0).mpr (.inl rfl)
  have hmem1 : (ofPartition p1).InterlacedBy (ofPartition (Nat.Partition.indiscrete (m + 2))) :=
    (interlacedBy_indiscrete_two_iff p1).mpr (.inr (.inl hp1_parts))
  have hmem2 : (ofPartition p2).InterlacedBy (ofPartition (Nat.Partition.indiscrete (m + 2))) :=
    (interlacedBy_indiscrete_two_iff p2).mpr (.inr (.inr rfl))
  have huniv : Finset.univ =
      ({⟨p0, hmem0⟩, ⟨p1, hmem1⟩, ⟨p2, hmem2⟩} :
        Finset {κ : (m + 4).Partition //
          (ofPartition κ).InterlacedBy (ofPartition (Nat.Partition.indiscrete (m + 2)))}) := by
    ext ⟨κ, hκ⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff]
    rcases (interlacedBy_indiscrete_two_iff κ).mp hκ with rfl | h1 | h2
    · exact .inl rfl
    · exact .inr (.inl (Nat.Partition.ext (h1.trans hp1_parts.symm)))
    · exact .inr (.inr (Nat.Partition.ext h2))
  rw [huniv, Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]),
    Finset.sum_singleton]
  ring

private theorem index_finBlockSubgroup_two (m : ℕ) :
    (Equiv.Perm.finBlockSubgroup (m + 2) 2).index = (m + 4).choose 2 := by
  have hmul := (Equiv.Perm.finBlockSubgroup (m + 2) 2).index_mul_card
  rw [Equiv.Perm.natCard_finBlockSubgroup, Nat.card_perm, Nat.card_fin] at hmul
  have hcmul := Nat.choose_mul_factorial_mul_factorial (by omega : 2 ≤ m + 4)
  have hsub : m + 4 - 2 = m + 2 := by omega
  rw [hsub, mul_assoc, mul_comm (2 : ℕ).factorial] at hcmul
  exact Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (m + 2).factorial_pos (Nat.factorial_pos 2)) (hmul.trans hcmul.symm)

/-- For $d \ge 4$ and any partition $\lambda \vdash d$ with parts $\{d - 2, 2\}$,
$2 \dim_{\mathbb{C}} S_{\mathbb{C}}^\lambda = d (d - 3)$. -/
theorem two_mul_finrank_spechtModule_of_parts_two {d : ℕ} (hd : 4 ≤ d) {lam : d.Partition}
    (hlam : lam.parts = {d - 2, 2}) :
    2 * Module.finrank ℂ (spechtModuleℂ lam) = d * (d - 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hparts : lam.parts = {m + 2, 2} := by simpa using hlam
  obtain rfl : lam = twoPartPartition m := Nat.Partition.ext hparts
  have h1 := character_indFDRep_finBlockSubgroup_two (m := m) 1
  have htriv : Module.finrank ℚ
      (FDRep.of (_root_.Representation.trivial ℚ (Equiv.Perm.finBlockSubgroup (m + 2) 2) ℚ)) =
      1 := Module.finrank_self ℚ
  rw [FDRep.char_one, finrank_indFDRep, htriv, mul_one, index_finBlockSubgroup_two,
    spechtChar_indiscrete, spechtChar_one, spechtChar_one, finrank_spechtModule_singletonSecondRow,
    ← finrank_spechtModuleℂ] at h1
  have hnat : (m + 4).choose 2 =
      1 + (m + 3) + Module.finrank ℂ (spechtModuleℂ (twoPartPartition m)) := by
    exact_mod_cast h1
  have hc2 := two_mul_choose_two_add_self (m + 4)
  have hsub : m + 4 - 3 = m + 1 := by omega
  rw [hsub]; linarith

/-- For $d \ge 4$ and any partition $\lambda \vdash d$ with parts $\{d - 2, 2\}$, the transposition
defect satisfies $p(\lambda) = d - 3$. -/
theorem spechtTranspositionDefect_of_parts_two {d : ℕ} (hd : 4 ≤ d) {lam : d.Partition}
    (hlam : lam.parts = {d - 2, 2}) :
    spechtTranspositionDefect lam = d - 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hparts : lam.parts = {m + 2, 2} := by simpa using hlam
  obtain rfl : lam = twoPartPartition m := Nat.Partition.ext hparts
  have hs : (twoPartPartition m).parts.sort (· ≥ ·) = [m + 2, 2] :=
    sort_parts_pair (by omega)
  have hcol : (ofPartition (twoPartPartition m)).colLen 0 ≤ 2 := by
    rw [YoungDiagram.colLen_zero_ofPartition, twoPartPartition_parts]; simp
  have h2c := YoungDiagram.two_mul_contentSum_eq_sum_range hcol
  rw [Finset.sum_range_succ, Finset.sum_range_one, YoungDiagram.rowLen_ofPartition,
    YoungDiagram.rowLen_ofPartition, hs] at h2c
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one] at h2c
  have hfrob := choose_two_mul_two_mul_spechtTranspositionDefect (twoPartPartition m)
  rw [Nat.Partition.totalContent_def] at hfrob
  have h2f := two_mul_finrank_spechtModule_of_parts_two (by omega : 4 ≤ m + 4)
    (twoPartPartition_parts m)
  have hc2 := two_mul_choose_two_add_self (m + 4)
  have hc2_z : 2 * ((m + 4).choose 2 : ℤ) = ((m : ℤ) + 4) * ((m : ℤ) + 3) := by
    have hz : (2 : ℤ) * ((m + 4).choose 2 : ℤ) + ((m : ℤ) + 4) = ((m : ℤ) + 4) ^ 2 := by
      exact_mod_cast hc2
    linarith
  have h2f_z : 2 * (Module.finrank ℂ (spechtModuleℂ (twoPartPartition m)) : ℤ) =
      ((m : ℤ) + 4) * ((m : ℤ) + 1) := by
    have hsub : m + 4 - 3 = m + 1 := by omega
    rw [hsub] at h2f; exact_mod_cast h2f
  have h4 := congrArg ((4 : ℤ) * ·) hfrob
  have hkey : ((m : ℤ) + 4) * ((m : ℤ) + 3) *
      (2 * ((spechtTranspositionDefect (twoPartPartition m) : ℤ) - ((m : ℤ) + 1))) = 0 := by
    nlinarith
  have hpos : ((m : ℤ) + 4) * ((m : ℤ) + 3) ≠ 0 := by positivity
  have hzero := (mul_eq_zero.mp hkey).resolve_left hpos
  omega

private theorem finBlockSubgroup_eq_fiberSubgroup (a b : ℕ) :
    Equiv.Perm.finBlockSubgroup a b =
      fiberSubgroup (fun x : Fin (a + b) ↦ decide (a ≤ x.val)) := by
  classical
  let f : Fin (a + b) → Bool := fun x ↦ decide (a ≤ x.val)
  have hle : Equiv.Perm.finBlockSubgroup a b ≤ fiberSubgroup f := by
    intro π hπ
    obtain ⟨⟨σ₁, σ₂⟩, rfl⟩ := Equiv.Perm.mem_finBlockSubgroup_iff.mp hπ
    rw [mem_fiberSubgroup]; intro x
    cases x using Fin.addCases with
    | left i =>
      rw [Equiv.Perm.finSumPerm_apply_castAdd]
      simp [f, Fin.val_castAdd, (σ₁ i).isLt.not_ge, i.isLt.not_ge]
    | right j =>
      rw [Equiv.Perm.finSumPerm_apply_natAdd]
      simp [f, Fin.val_natAdd]
  have hf_true : (Finset.univ.filter fun x : Fin (a + b) ↦ f x = true).card = b := by
    rw [← Fintype.card_subtype]
    refine (Fintype.card_congr ?_).trans (Fintype.card_fin b)
    exact
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x.val - a, by
          simp only [f, decide_eq_true_eq] at hx; have := x.isLt; omega⟩
        invFun := fun j ↦ ⟨Fin.natAdd a j, by simp [f]⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| Fin.ext <| by
          simp only [f, decide_eq_true_eq] at hx; simp; omega
        right_inv := fun j ↦ Fin.ext <| by simp }
  have hf_false : (Finset.univ.filter fun x : Fin (a + b) ↦ f x = false).card = a := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (a + b)))) (p := fun x ↦ f x = true)
    simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin, hf_true] at htot
    omega
  have hcard : Nat.card (fiberSubgroup f) = Nat.card (Equiv.Perm.finBlockSubgroup a b) := by
    rw [natCard_fiberSubgroup, Fintype.prod_bool, hf_true, hf_false, mul_comm,
      Equiv.Perm.natCard_finBlockSubgroup]
  exact Subgroup.eq_of_le_of_card_ge hle hcard.le

/-- **Three-cycle character formula for $(d - 2, 2)$**: for $d \ge 4$, any partition
$\lambda \vdash d$ with parts $\{d - 2, 2\}$, and any $3$-cycle $\sigma \in S_d$,
$2 \chi^\lambda(\sigma) = (d - 4)(d - 5) - 2$. -/
theorem two_mul_spechtChar_threeCycle_of_parts_two {d : ℕ} (hd : 4 ≤ d) {lam : d.Partition}
    (hlam : lam.parts = {d - 2, 2}) {σ : Equiv.Perm (Fin d)} (hσ : σ.IsThreeCycle) :
    2 * spechtChar lam σ = ((d : ℤ) - 4) * ((d : ℤ) - 5) - 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hparts : lam.parts = {m + 2, 2} := by simpa using hlam
  obtain rfl : lam = twoPartPartition m := Nat.Partition.ext hparts
  have hpow3 : σ ^ 3 = 1 := by rw [← hσ.orderOf]; exact pow_orderOf_eq_one σ
  have hcard3 : σ.support.card = 3 := hσ.card_support
  have hf₀_true : (Finset.univ.filter fun x : Fin (m + 2 + 2) ↦
      decide (m + 2 ≤ x.val) = true).card = 2 := by
    have heq : (Finset.univ.filter fun x : Fin (m + 2 + 2) ↦ decide (m + 2 ≤ x.val) = true) =
        {Fin.natAdd (m + 2) 0, Fin.natAdd (m + 2) 1} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_insert, Finset.mem_singleton, ← Fin.val_inj, Fin.val_natAdd]
      have := x.isLt; omega
    rw [heq, Finset.card_pair (by simp)]
  have hf₀_false : (Finset.univ.filter fun x : Fin (m + 2 + 2) ↦
      decide (m + 2 ≤ x.val) = false).card = m + 2 := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (m + 2 + 2))))
      (p := fun x ↦ decide (m + 2 ≤ x.val) = true)
    simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin, hf₀_true] at htot
    omega
  have hfixed3 : Nat.card {q : Equiv.Perm (Fin (m + 2 + 2)) ⧸
      Equiv.Perm.finBlockSubgroup (m + 2) 2 // σ • q = q} = (m + 1).choose 2 := by
    rw [finBlockSubgroup_eq_fiberSubgroup, card_fixedPoints_quotient_fiberSubgroup]
    have hc_compl : ((σ.support)ᶜ).card = m + 1 := by
      rw [Finset.card_compl, Fintype.card_fin, hcard3]; omega
    rw [← hc_compl, ← Finset.card_powersetCard]
    refine Finset.card_bij (fun c _ ↦ Finset.univ.filter fun x ↦ c x = true)
      (fun c hc ↦ ?_) (fun c₁ _ c₂ _ h ↦ ?_) (fun s hs ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hct : (Finset.univ.filter fun x ↦ c x = true).card = 2 := by
        have hc2 : (Finset.univ.filter fun x ↦ c x = true).card =
            (Finset.univ.filter fun x : Fin (m + 2 + 2) ↦
              decide (m + 2 ≤ x.val) = true).card := by
          convert hc.2 true
        exact hc2.trans hf₀_true
      refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, hct⟩
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_compl, Equiv.Perm.mem_support, not_not]
      by_contra hne_x
      have hx1 : c (σ x) = true := (congrFun hc.1 x).trans hx.2
      have hx2 : c (σ (σ x)) = true := (congrFun hc.1 (σ x)).trans hx1
      have h01 : x ≠ σ x := Ne.symm hne_x
      have h12 : σ x ≠ σ (σ x) := fun h ↦ h01 (σ.injective h)
      have h02 : x ≠ σ (σ x) := fun h ↦ by
        have h3 : (σ ^ 3) x = x := by rw [hpow3]; rfl
        have h3' : (σ ^ 3) x = σ (σ (σ x)) := by simp [pow_succ, Equiv.Perm.mul_apply]
        rw [h3', ← h] at h3; exact hne_x h3
      have hsub3 : ({x, σ x, σ (σ x)} : Finset (Fin (m + 2 + 2))) ⊆
          Finset.univ.filter (fun y ↦ c y = true) := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> simp [hx.2, hx1, hx2]
      have hc3 := Finset.card_le_card hsub3
      rw [hct, Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12] at hc3
      omega
    · funext x
      have hx := Finset.ext_iff.mp h x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      cases hc1 : c₁ x <;> cases hc2 : c₂ x <;> simp_all
    · obtain ⟨hsub, hcard2⟩ := Finset.mem_powersetCard.mp hs
      refine ⟨fun x ↦ decide (x ∈ s), ?_, by ext x; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨funext fun x ↦ ?_, fun b ↦ ?_⟩
      · simp only [Function.comp_apply, decide_eq_decide]
        constructor <;> intro hmem
        · have hfix : σ (σ x) = σ x :=
            Equiv.Perm.notMem_support.mp (Finset.mem_compl.mp (hsub hmem))
          rwa [σ.injective hfix] at hmem
        · have hfix : σ x = x :=
            Equiv.Perm.notMem_support.mp (Finset.mem_compl.mp (hsub hmem))
          rwa [hfix]
      · cases b
        · have hcomp : (Finset.univ.filter fun x ↦ decide (x ∈ s) = false) = sᶜ := by
            ext x; simp
          have hlhs : (Finset.univ.filter fun x ↦ decide (x ∈ s) = false).card = m + 2 := by
            rw [hcomp, Finset.card_compl, Fintype.card_fin, hcard2]; omega
          convert hlhs.trans hf₀_false.symm
        · have hcomp : (Finset.univ.filter fun x ↦ decide (x ∈ s) = true) = s := by ext x; simp
          have hlhs : (Finset.univ.filter fun x ↦ decide (x ∈ s) = true).card = 2 := by
            rw [hcomp, hcard2]
          convert hlhs.trans hf₀_true.symm
  have hchar := character_indFDRep_finBlockSubgroup_two (m := m) σ
  rw [character_indFDRep, FDRep.of_ρ', char_ind_trivial, hfixed3, spechtChar_indiscrete,
    Int.cast_one] at hchar
  have hstd := spechtChar_singletonSecondRow_add_one (m := m + 2) σ
  have hfix_pt : Nat.card {x : Fin (m + 4) // σ x = x} = m + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hcompl : (Finset.univ.filter fun x : Fin (m + 2 + 2) ↦ σ x = x) = (σ.support)ᶜ := by
      ext x; simp [Equiv.Perm.mem_support]
    change (Finset.univ.filter fun x : Fin (m + 2 + 2) ↦ σ x = x).card = m + 1
    rw [hcompl, Finset.card_compl, Fintype.card_fin, hcard3]; omega
  rw [hfix_pt] at hstd
  have h2c := two_mul_choose_two_add_self (m + 1)
  have h2z : 2 * ((m + 1).choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
    have hcast : (2 : ℤ) * ((m + 1).choose 2 : ℤ) + ((m : ℤ) + 1) = ((m : ℤ) + 1) ^ 2 := by
      exact_mod_cast h2c
    linarith
  have hrel : ((m + 1).choose 2 : ℤ) =
      1 + spechtChar (TauCeti.Nat.Partition.singletonSecondRow (m + 2)) σ +
        spechtChar (twoPartPartition m) σ := by
    exact_mod_cast hchar
  have hm2 : (m : ℤ) * ((m : ℤ) + 1) - 2 - 2 * (m : ℤ) =
      ((m : ℤ) + 4 - 4) * ((m : ℤ) + 4 - 5) - 2 := by ring
  push_cast at hstd ⊢; linarith

end TranspositionDefect

end TauCeti
