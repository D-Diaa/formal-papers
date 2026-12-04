/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.SchurQ.StrictBasis
public import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.CauchyIdentity
public import PaperLib.Combinatorics.SymmetricFunction.BiAlphabet

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Schur's $P$-Functions via Hall–Littlewood Specialization at $t = -1$

Defines Schur's $P$-functions $P_\mu \in \Lambda_R$ as the $t = -1$ specialization of the
stable Hall–Littlewood symmetric functions (`SchurQ.schurP`, `SchurQ.schurPDeg`), evaluates
$b_\mu(-1)$ (`SchurQ.hlB_neg_one`), connects single-row $P_n$ to `SchurQ.thetaEndo` and
Macdonald's generating series $K(x, t)$ (`SchurQ.seriesH_thetaEndo`,
`SchurQ.seriesH_thetaEndo_mul_rescale_neg_one`), establishes the shifted Cauchy identity
(`SchurQ.sum_distincts_two_pow_mul_aeval_hallLittlewoodP`,
`SchurQ.mk_sum_distincts_two_pow_mul_aeval_hallLittlewoodP`), exhibits $(P_\mu)_{\mu \vDash n}$
as a $\mathbb{Q}$-basis (`SchurQ.schurPBasis`) and odd-generator polynomial isomorphism
$\mathbb{Q}[P_1, P_3, \dots] \simeq \mathrm{im}(\theta)$ (`SchurQ.schurPOddAlgEquiv`), and
proves the one-variable specialization $P_\mu(1, 0, \dots) = \delta_{\mu,(n)}$
(`SchurQ.aeval_singleOne_hallLittlewoodP`, `SchurQ.evalOneZeroAlgHom_schurP`).

## Main declarations

- `SchurQ.hlB_neg_one`
- `SchurQ.schurPDeg`, `SchurQ.schurP`, `SchurQ.specialization_schurP`, `SchurQ.schurP_zero`,
  `SchurQ.symMap_schurP`
- `SchurQ.plethysticScaleAlgHom_neg_one`, `SchurQ.two_nsmul_schurP_indiscrete`,
  `SchurQ.thetaEndo_of_stableHsymm_eq_two_smul_schurP`,
  `SchurQ.schurP_indiscrete_mem_range_thetaEndo`
- `SchurQ.seriesH_thetaEndo`, `SchurQ.seriesH_thetaEndo_mul_rescale_neg_one`
- `SchurQ.sum_distincts_two_pow_mul_aeval_hallLittlewoodP`,
  `SchurQ.mk_sum_distincts_two_pow_mul_aeval_hallLittlewoodP`
- `SchurQ.schurP_mem_range_thetaEndo`, `SchurQ.linearIndependent_schurP_distincts`,
  `SchurQ.schurPBasis`, `SchurQ.coe_schurPBasis_apply`, `SchurQ.schurPOddAlgEquiv`,
  `SchurQ.schurPOddAlgEquiv_symm_X`
- `SchurQ.hallLittlewoodP_one_indiscrete`, `SchurQ.aeval_singleOne_hallLittlewoodP`,
  `SchurQ.evalOneZeroAlgHom`, `SchurQ.evalOneZeroAlgHom_schurP`
-/

public section

namespace SchurQ

open TauCeti DirectSum Finset MvPolynomial HallLittlewood
open YoungDiagram (ofPartition)

section Definitions

private theorem colLen_ofPartition_eq_card_filter {n : ℕ} (μ : n.Partition) (i : ℕ) :
    (ofPartition μ).colLen i = (μ.parts.filter (i < ·)).card := by
  let L : List ℕ := μ.parts.sort (· ≥ ·)
  have hL_len : L.length = (ofPartition μ).colLen 0 := by
    change (μ.parts.sort (· ≥ ·)).length = (ofPartition μ).colLen 0
    rw [← YoungDiagram.rowLens_ofPartition_eq_sort_parts, YoungDiagram.length_rowLens]
  have hget {j : ℕ} (hj : j < L.length) : L[j] = (ofPartition μ).rowLen j := by
    have hj' : j < (ofPartition μ).rowLens.length := by
      rwa [YoungDiagram.rowLens_ofPartition_eq_sort_parts]
    rw [← (ofPartition μ).getD_rowLens j, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj', Option.getD_some]
    simp only [L, ← YoungDiagram.rowLens_ofPartition_eq_sort_parts]
  have hcol_le : (ofPartition μ).colLen i ≤ L.length := by
    rw [hL_len]; exact (ofPartition μ).colLen_anti 0 i (Nat.zero_le i)
  have hfilter : ((Finset.range L.length).filter fun j ↦ i < L[j]!) =
      Finset.range ((ofPartition μ).colLen i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hjL, hji⟩
      rw [getElem!_pos L j hjL, hget hjL, ← YoungDiagram.mem_iff_lt_rowLen,
        YoungDiagram.mem_iff_lt_colLen] at hji
      exact hji
    · intro hji
      refine ⟨hji.trans_le hcol_le, ?_⟩
      rw [getElem!_pos L j (hji.trans_le hcol_le), hget (hji.trans_le hcol_le),
        ← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
      exact hji
  have hcard1 : ((Finset.range L.length).filter fun j ↦ i < L[j]!).card =
      (ofPartition μ).colLen i := by
    rw [hfilter, Finset.card_range]
  have hcard2 : ((Finset.range L.length).filter fun j ↦ i < L[j]!).card =
      (L.filter (i < ·)).length := by
    rw [← List.countP_eq_length_filter]
    have hcountP : L.countP (fun x ↦ decide (i < x)) =
        ((List.finRange L.length).map fun j ↦ L[j]).countP (fun x ↦ decide (i < x)) := by
      congr 1
      refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
      simp
    rw [hcountP, List.countP_map, List.countP_eq_length_filter]
    have hbi : ((List.finRange L.length).filter fun j ↦ decide (i < L[j])).length =
        ((Finset.range L.length).filter fun j ↦ i < L[j]!).card := by
      have h1 : (Finset.range L.length).filter (fun j ↦ i < L[j]!) =
          (Finset.univ.filter fun j : Fin L.length ↦ i < L[j]).image Fin.val := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨hj, hlt⟩
          refine ⟨⟨j, hj⟩, ?_, rfl⟩
          rwa [getElem!_pos L j hj] at hlt
        · rintro ⟨⟨j, hj⟩, hlt, rfl⟩
          refine ⟨hj, ?_⟩
          rwa [getElem!_pos L j hj]
      rw [h1, Finset.card_image_of_injective _ Fin.val_injective]
      have h2 : (Finset.univ.filter fun j : Fin L.length ↦ i < L[j]).card =
          ((List.finRange L.length).filter fun j ↦ decide (i < L[j])).length := by
        have hnodup : ((List.finRange L.length).filter
            fun j : Fin L.length ↦ decide (i < L[j])).Nodup :=
          (List.nodup_finRange L.length).filter _
        rw [← List.toFinset_card_of_nodup hnodup]
        congr 1
        ext j
        simp
      exact h2.symm
    exact hbi.symm
  have hmult : (L.filter (i < ·)).length = (μ.parts.filter (i < ·)).card := by
    change ((L : Multiset ℕ).filter (i < ·)).card = _
    rw [Multiset.sort_eq]
  rw [← hcard1, hcard2, hmult]

private theorem colLen_sub_ofPartition_eq_count {n i : ℕ} (μ : n.Partition) (hi : 1 ≤ i) :
    (ofPartition μ).colLen (i - 1) - (ofPartition μ).colLen i = μ.parts.count i := by
  rw [colLen_ofPartition_eq_card_filter, colLen_ofPartition_eq_card_filter]
  have hsplit : μ.parts.filter (i - 1 < ·) =
      μ.parts.filter (i = ·) + μ.parts.filter (i < ·) := by
    ext a
    rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter, Multiset.count_filter]
    by_cases hlt : i < a
    · have h1 : i - 1 < a := by omega
      have h2 : i ≠ a := by omega
      simp [hlt, h1, h2]
    · rcases eq_or_ne a i with rfl | heq
      · simp [show a - 1 < a by omega]
      · have h1 : ¬ i - 1 < a := by omega
        have h2 : i ≠ a := Ne.symm heq
        simp [hlt, h2, h1]
  rw [hsplit, Multiset.card_add, Nat.add_sub_cancel, ← Multiset.count_eq_card_filter_eq]

private theorem parts_le_rowLen_zero {n i : ℕ} {μ : n.Partition} (hi : i ∈ μ.parts) :
    1 ≤ i ∧ i ≤ (ofPartition μ).rowLen 0 := by
  refine ⟨μ.parts_pos hi, ?_⟩
  let L : List ℕ := μ.parts.sort (· ≥ ·)
  have hiL : i ∈ L := (Multiset.mem_sort (· ≥ ·)).mpr hi
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hiL
  have hk' : k < (ofPartition μ).rowLens.length := by
    rwa [YoungDiagram.rowLens_ofPartition_eq_sort_parts]
  have hget : L[k] = (ofPartition μ).rowLen k := by
    rw [← (ofPartition μ).getD_rowLens k, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk', Option.getD_some]
    simp only [L, ← YoungDiagram.rowLens_ofPartition_eq_sort_parts]
  rw [hget]
  exact (ofPartition μ).rowLen_anti 0 k (Nat.zero_le k)

/-- Evaluation of $b_\mu(t)$ at $t = -1$: equals $2^{\ell(\mu)}$ when $\mu$ has distinct parts
and $0$ otherwise. -/
theorem hlB_neg_one (R : Type*) [CommRing R] {n : ℕ} (μ : n.Partition) :
    hlB (ofPartition μ) (-1 : R) =
      if μ ∈ Nat.Partition.distincts n then (2 : R) ^ μ.parts.card else 0 := by
  rw [hlB_eq_prod_Icc]
  have hprod :
      (∏ i ∈ Finset.Icc 1 ((ofPartition μ).rowLen 0),
          ∏ k ∈ Finset.Icc 1 ((ofPartition μ).colLen (i - 1) - (ofPartition μ).colLen i),
            (1 - (-1 : R) ^ k)) =
        ∏ i ∈ Finset.Icc 1 ((ofPartition μ).rowLen 0),
          ∏ k ∈ Finset.Icc 1 (μ.parts.count i), (1 - (-1 : R) ^ k) :=
    Finset.prod_congr rfl fun i hi ↦ by
      rw [colLen_sub_ofPartition_eq_count μ (Finset.mem_Icc.mp hi).1]
  rw [hprod]
  by_cases hμ : μ ∈ Nat.Partition.distincts n
  · rw [ite_eq_left hμ]
    have hnodup : μ.parts.Nodup := (Finset.mem_filter.mp hμ).2
    have hcount_le : ∀ i, μ.parts.count i ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnodup
    have hfac (i : ℕ) : (∏ k ∈ Finset.Icc 1 (μ.parts.count i), (1 - (-1 : R) ^ k)) =
        if i ∈ μ.parts then (2 : R) else 1 := by
      by_cases hi : i ∈ μ.parts
      · have hc1 : μ.parts.count i = 1 :=
          Nat.le_antisymm (hcount_le i) (Multiset.count_pos.mpr hi)
        rw [ite_eq_left hi, hc1, Finset.Icc_self, Finset.prod_singleton, pow_one,
          sub_neg_eq_add, one_add_one_eq_two]
      · have hc0 : μ.parts.count i = 0 := Multiset.count_eq_zero.mpr hi
        rw [ite_eq_right hi, hc0]
        simp
    simp_rw [hfac, ← Multiset.mem_toFinset]
    have hsub : μ.parts.toFinset ⊆ Finset.Icc 1 ((ofPartition μ).rowLen 0) := fun i hi ↦
      Finset.mem_Icc.mpr (parts_le_rowLen_zero (Multiset.mem_toFinset.mp hi))
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.prod_const,
      Multiset.toFinset_card_of_nodup hnodup]
  · rw [ite_eq_right hμ]
    have hnot : ¬ μ.parts.Nodup := fun hn ↦ hμ (Finset.mem_filter.mpr ⟨Finset.mem_univ μ, hn⟩)
    rw [Multiset.nodup_iff_count_le_one, not_forall] at hnot
    obtain ⟨i, hi⟩ := hnot
    have hic : 2 ≤ μ.parts.count i := by omega
    have himem : i ∈ μ.parts := Multiset.count_pos.mp (by omega)
    have hiIcc : i ∈ Finset.Icc 1 ((ofPartition μ).rowLen 0) :=
      Finset.mem_Icc.mpr (parts_le_rowLen_zero himem)
    refine Finset.prod_eq_zero hiIcc (Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨by omega, hic⟩) ?_)
    norm_num

/-- Degree-$n$ component of Schur's $P$-function $P_\mu \in \Lambda_R^n$, defined as
`TauCeti.stableHallLittlewoodP R μ (-1)`. -/
noncomputable def schurPDeg (R : Type*) [CommRing R] {n : ℕ} (μ : n.Partition) :
    stableSymmetricSubmodule R n :=
  stableHallLittlewoodP R μ (-1)

/-- Definitional expansion of `SchurQ.schurPDeg`. -/
theorem schurPDeg_def (R : Type*) [CommRing R] {n : ℕ} (μ : n.Partition) :
    schurPDeg R μ = stableHallLittlewoodP R μ (-1) := (rfl)

/-- Schur's $P$-function $P_\mu \in \Lambda_R$, defined as the $t = -1$ specialization of the
stable Hall–Littlewood symmetric function. -/
noncomputable def schurP (R : Type*) [CommRing R] {n : ℕ} (μ : n.Partition) :
    SymmetricFunction R :=
  DirectSum.of _ n (schurPDeg R μ)

/-- Definitional expansion of `SchurQ.schurP`. -/
theorem schurP_def (R : Type*) [CommRing R] {n : ℕ} (μ : n.Partition) :
    schurP R μ = DirectSum.of _ n (schurPDeg R μ) := (rfl)

/-- Specializing `schurP R μ` to `d` variables yields `hallLittlewoodP R d (ofPartition μ) (-1)`. -/
@[simp] theorem specialization_schurP (R : Type*) [CommRing R] {n : ℕ} (d : ℕ)
    (μ : n.Partition) :
    SymmetricFunction.specialization R d (schurP R μ) =
      hallLittlewoodP R d (ofPartition μ) (-1) := by
  rw [schurP_def, SymmetricFunction.specialization_of, schurPDeg_def,
    coe_stableSymmetricProj_stableHallLittlewoodP]

/-- In degree `0`, `schurP R μ = 1`. -/
@[simp] theorem schurP_zero (R : Type*) [CommRing R] (μ : (0 : ℕ).Partition) :
    schurP R μ = 1 := by
  have hμ : μ = TauCeti.Nat.Partition.ones 0 := Subsingleton.elim _ _
  subst hμ
  rw [schurP_def, schurPDeg_def, stableHallLittlewoodP_ones, stableEsymm_zero]
  exact SymmetricFunction.of_stableSymmetricOne (R := R)

/-- Base change `symMap f` commutes with `schurP`. -/
@[simp] theorem symMap_schurP {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (μ : n.Partition) : symMap f (schurP R μ) = schurP S μ := by
  refine SymmetricFunction.ext_specialization fun d ↦ ?_
  rw [specialization_symMap, specialization_schurP, specialization_schurP, map_hallLittlewoodP,
    map_neg, map_one]

end Definitions

section OneRowAndSeries

/-- Over any commutative ring `R`, `plethysticScaleAlgHom R (-1)` agrees with `thetaEndo R`. -/
theorem plethysticScaleAlgHom_neg_one (R : Type*) [CommRing R] :
    plethysticScaleAlgHom R (-1) = thetaEndo R := by
  refine SymmetricFunction.algHom_ext_hsymm fun r ↦ ?_
  rw [plethysticScaleAlgHom_of_stableHsymm, stableQGen_def, thetaEndo_of_stableHsymm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp

/-- For $n \ge 1$, $2 P_{(n)} = \theta(h_n) = \iota(q_n)$ in $\Lambda_R$. -/
theorem two_nsmul_schurP_indiscrete (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    2 • schurP R (Nat.Partition.indiscrete n) = toSym R (qGen R n) := by
  have hQ_eq : stableHallLittlewoodQ R (Nat.Partition.indiscrete n) (-1) =
      stableQGenPartDeg R (Nat.Partition.indiscrete n) (-1) := by
    obtain ⟨c, hc_dom, hc_self, hc_eq⟩ :=
      stableHallLittlewoodQ_eq_sum_qGenPartDeg_ring R (Nat.Partition.indiscrete n) (-1)
    rw [hc_eq]
    refine (Finset.sum_eq_single (Nat.Partition.indiscrete n) (fun ξ _ hξ ↦ ?_)
      (fun h ↦ absurd (mem_univ _) h)).trans (by rw [hc_self, one_smul])
    have hnot : ¬ ξ.Dominates (Nat.Partition.indiscrete n) := fun h ↦
      hξ (Nat.Partition.dominates_indiscrete_iff.mp h)
    rw [hc_dom ξ hnot, zero_smul]
  have hmem : Nat.Partition.indiscrete n ∈ Nat.Partition.distincts n := by
    rw [Nat.Partition.distincts, Finset.mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [Nat.Partition.indiscrete_parts (by omega)]
    exact Multiset.nodup_singleton n
  have hB : hlB (ofPartition (Nat.Partition.indiscrete n)) (-1 : R) = 2 := by
    rw [hlB_neg_one, ite_eq_left hmem, Nat.Partition.indiscrete_parts (by omega),
      Multiset.card_singleton, pow_one]
  have hLHS : (DirectSum.of _ n (stableHallLittlewoodQ R (Nat.Partition.indiscrete n) (-1)) :
      SymmetricFunction R) = 2 • schurP R (Nat.Partition.indiscrete n) := by
    rw [stableHallLittlewoodQ_def, hB, DirectSum.of_smul, ← schurPDeg_def, ← schurP_def,
      two_smul R, two_nsmul]
  have hRHS : (DirectSum.of _ n (stableQGenPartDeg R (Nat.Partition.indiscrete n) (-1)) :
      SymmetricFunction R) = toSym R (qGen R n) := by
    rw [of_stableQGenPartDeg, stableQGenPart_def, Nat.Partition.indiscrete_parts (by omega),
      Multiset.map_singleton, Multiset.prod_singleton, ← plethysticScaleAlgHom_of_stableHsymm,
      plethysticScaleAlgHom_neg_one, ← toSym_thetaHom, qGen_def]
  rw [← hLHS, hQ_eq, hRHS]

/-- Over any commutative ring `R`, $\theta(h_n) = 2 P_{(n)}$ for $n \ge 1$. -/
theorem thetaEndo_of_stableHsymm_eq_two_smul_schurP (R : Type*) [CommRing R] {n : ℕ}
    (hn : 1 ≤ n) :
    thetaEndo R (DirectSum.of _ n (stableHsymm R n)) =
      (2 : R) • schurP R (Nat.Partition.indiscrete n) := by
  rw [← toSym_thetaHom, ← qGen_def, ← two_nsmul_schurP_indiscrete R hn, two_nsmul, two_smul]

/-- Over a commutative $\mathbb{Q}$-algebra `R`, $P_{(n)} \in \mathrm{im}(\theta)$ for
$n \ge 1$. -/
theorem schurP_indiscrete_mem_range_thetaEndo (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ}
    (hn : 1 ≤ n) : schurP R (Nat.Partition.indiscrete n) ∈ (thetaEndo R).range := by
  refine (AlgHom.mem_range (thetaEndo R)).mpr ⟨algebraMap ℚ R (1 / 2 : ℚ) •
    (DirectSum.of _ n (stableHsymm R n) : SymmetricFunction R), ?_⟩
  rw [map_smul, thetaEndo_of_stableHsymm_eq_two_smul_schurP R hn, smul_smul,
    ← map_ofNat (algebraMap ℚ R) 2, ← map_mul, one_div_mul_cancel (by norm_num : (2 : ℚ) ≠ 0),
    map_one, one_smul]

/-- Generating series identity $K(x, t) = \theta(H(x, t)) = E(x, t)\, H(x, t)$. -/
theorem seriesH_thetaEndo (R : Type*) [CommRing R] :
    TauCeti.SymmetricFunction.seriesH (thetaEndo R) =
      TauCeti.SymmetricFunction.seriesE (AlgHom.id R (SymmetricFunction R)) *
        TauCeti.SymmetricFunction.seriesH (AlgHom.id R (SymmetricFunction R)) := by
  ext n
  rw [TauCeti.SymmetricFunction.coeff_seriesH, thetaEndo_of_stableHsymm, PowerSeries.coeff_mul]
  simp only [TauCeti.SymmetricFunction.coeff_seriesE, TauCeti.SymmetricFunction.coeff_seriesH,
    AlgHom.id_apply]

/-- Inversion identity $K(x, t) K(x, -t) = 1$ in $\Lambda_R\llbracket t \rrbracket$. -/
theorem seriesH_thetaEndo_mul_rescale_neg_one (R : Type*) [CommRing R] :
    TauCeti.SymmetricFunction.seriesH (thetaEndo R) *
        PowerSeries.rescale (-1) (TauCeti.SymmetricFunction.seriesH (thetaEndo R)) = 1 := by
  let idAlg := AlgHom.id R (SymmetricFunction R)
  have hresE : PowerSeries.rescale (-1) (TauCeti.SymmetricFunction.seriesE idAlg) =
      TauCeti.SymmetricFunction.seriesNegE idAlg := PowerSeries.ext fun n ↦ by
    rw [PowerSeries.coeff_rescale, TauCeti.SymmetricFunction.coeff_seriesE,
      TauCeti.SymmetricFunction.coeff_seriesNegE, AlgHom.id_apply]
  have h1 : TauCeti.SymmetricFunction.seriesH idAlg *
      TauCeti.SymmetricFunction.seriesNegE idAlg = 1 :=
    TauCeti.SymmetricFunction.seriesH_mul_seriesNegE idAlg
  have h2 := congrArg (PowerSeries.rescale (-1)) h1
  rw [map_mul, map_one] at h2
  rw [seriesH_thetaEndo, map_mul, hresE]
  calc (TauCeti.SymmetricFunction.seriesE idAlg * TauCeti.SymmetricFunction.seriesH idAlg) *
        (TauCeti.SymmetricFunction.seriesNegE idAlg *
          PowerSeries.rescale (-1) (TauCeti.SymmetricFunction.seriesH idAlg))
      = (TauCeti.SymmetricFunction.seriesH idAlg *
          TauCeti.SymmetricFunction.seriesNegE idAlg) *
        (PowerSeries.rescale (-1) (TauCeti.SymmetricFunction.seriesH idAlg) *
          TauCeti.SymmetricFunction.seriesE idAlg) := by ring
    _ = 1 * (PowerSeries.rescale (-1) (TauCeti.SymmetricFunction.seriesH idAlg) *
          TauCeti.SymmetricFunction.seriesE idAlg) := by rw [h1]
    _ = 1 := by
        rw [one_mul]
        have hresNegE : PowerSeries.rescale (-1) (TauCeti.SymmetricFunction.seriesNegE idAlg) =
            TauCeti.SymmetricFunction.seriesE idAlg := PowerSeries.ext fun n ↦ by
          rw [PowerSeries.coeff_rescale, TauCeti.SymmetricFunction.coeff_seriesNegE,
            TauCeti.SymmetricFunction.coeff_seriesE, AlgHom.id_apply]
          simp [← mul_assoc, ← mul_pow]
        rw [← hresNegE]
        exact h2

end OneRowAndSeries

section ShiftedCauchyAndBasis

/-- **Shifted Cauchy identity (degree-`d` form)**: for any commutative ring `R`, commutative
`R`-algebra `S`, alphabets $u : \mathrm{Fin}\, m \to S$ and $v : \mathrm{Fin}\, n \to S$,
$$\sum_{\mu \vDash d} 2^{\ell(\mu)} P_\mu(u) P_\mu(v) = \sum_{a+b=d} e_a(uv) h_b(uv).$$ -/
theorem sum_distincts_two_pow_mul_aeval_hallLittlewoodP {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {m n d : ℕ} (u : Fin m → S) (v : Fin n → S) :
    ∑ μ ∈ Nat.Partition.distincts d, (2 : R) ^ μ.parts.card •
        (aeval u (hallLittlewoodP R m (ofPartition μ) (-1)) *
          aeval v (hallLittlewoodP R n (ofPartition μ) (-1))) =
      ∑ p ∈ antidiagonal d,
        aeval (fun q : Fin m × Fin n ↦ u q.1 * v q.2) (esymm (Fin m × Fin n) R p.1) *
          aeval (fun q : Fin m × Fin n ↦ u q.1 * v q.2) (hsymm (Fin m × Fin n) R p.2) := by
  have hC := sum_aeval_hallLittlewoodQ_mul_hallLittlewoodP (R := R) (d := d) u v (-1)
  have hLHS : (∑ μ : d.Partition, aeval u (hallLittlewoodQ R m (ofPartition μ) (-1)) *
        aeval v (hallLittlewoodP R n (ofPartition μ) (-1))) =
      ∑ μ ∈ Nat.Partition.distincts d, (2 : R) ^ μ.parts.card •
        (aeval u (hallLittlewoodP R m (ofPartition μ) (-1)) *
          aeval v (hallLittlewoodP R n (ofPartition μ) (-1))) := by
    calc (∑ μ : d.Partition, aeval u (hallLittlewoodQ R m (ofPartition μ) (-1)) *
            aeval v (hallLittlewoodP R n (ofPartition μ) (-1)))
        = ∑ μ : d.Partition, if μ ∈ Nat.Partition.distincts d then
            (2 : R) ^ μ.parts.card •
              (aeval u (hallLittlewoodP R m (ofPartition μ) (-1)) *
                aeval v (hallLittlewoodP R n (ofPartition μ) (-1))) else 0 := by
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [hallLittlewoodQ_def, map_mul, aeval_C, hlB_neg_one, ← Algebra.smul_def,
            smul_mul_assoc]
          split_ifs with hμ
          · rfl
          · simp
      _ = ∑ μ ∈ Nat.Partition.distincts d, (2 : R) ^ μ.parts.card •
            (aeval u (hallLittlewoodP R m (ofPartition μ) (-1)) *
              aeval v (hallLittlewoodP R n (ofPartition μ) (-1))) := by
          rw [← Finset.sum_filter]
          congr 1; ext μ; simp
  have hRHS : aeval (fun q : Fin m × Fin n ↦ u q.1 * v q.2) (qGenHL (Fin m × Fin n) R d (-1)) =
      ∑ p ∈ antidiagonal d,
        aeval (fun q : Fin m × Fin n ↦ u q.1 * v q.2) (esymm (Fin m × Fin n) R p.1) *
          aeval (fun q : Fin m × Fin n ↦ u q.1 * v q.2) (hsymm (Fin m × Fin n) R p.2) := by
    rw [qGenHL_def, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul, map_mul, neg_neg, one_pow, one_smul]
  rw [← hLHS, hC, hRHS]

/-- **Shifted Cauchy identity (power-series form)**:
$$\sum_{d \ge 0} \Bigl(\sum_{\mu \vDash d} 2^{\ell(\mu)} P_\mu(u) P_\mu(v)\Bigr) X^d
= \prod_{i=1}^m \prod_{j=1}^n (1 + u_i v_j X) \cdot
\prod_{i=1}^m \prod_{j=1}^n \Bigl(\sum_{b \ge 0} (u_i v_j)^b X^b\Bigr).$$ -/
theorem mk_sum_distincts_two_pow_mul_aeval_hallLittlewoodP {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {m n : ℕ} (u : Fin m → S) (v : Fin n → S) :
    PowerSeries.mk (fun d ↦ ∑ μ ∈ Nat.Partition.distincts d, (2 : R) ^ μ.parts.card •
        (aeval u (hallLittlewoodP R m (ofPartition μ) (-1)) *
          aeval v (hallLittlewoodP R n (ofPartition μ) (-1)))) =
      (∏ i : Fin m, ∏ j : Fin n, (1 + PowerSeries.C (u i * v j) * PowerSeries.X)) *
        (∏ i : Fin m, ∏ j : Fin n, PowerSeries.mk fun b ↦ (u i * v j) ^ b) := by
  have h := mk_sum_aeval_hallLittlewoodQ_mul_hallLittlewoodP (R := R) u v (-1)
  have hLHS : PowerSeries.mk (fun d ↦ ∑ μ : d.Partition,
        aeval u (hallLittlewoodQ R m (ofPartition μ) (-1)) *
          aeval v (hallLittlewoodP R n (ofPartition μ) (-1))) =
      PowerSeries.mk (fun d ↦ ∑ μ ∈ Nat.Partition.distincts d, (2 : R) ^ μ.parts.card •
        (aeval u (hallLittlewoodP R m (ofPartition μ) (-1)) *
          aeval v (hallLittlewoodP R n (ofPartition μ) (-1)))) := by
    ext d
    simp only [PowerSeries.coeff_mk]
    have hc := sum_distincts_two_pow_mul_aeval_hallLittlewoodP (R := R) (d := d) u v
    have hcd := sum_aeval_hallLittlewoodQ_mul_hallLittlewoodP (R := R) (d := d) u v (-1)
    rw [hcd]
    rw [qGenHL_def, map_sum]
    refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans hc.symm
    rw [map_smul, map_mul, neg_neg, one_pow, one_smul]
  rw [← hLHS, h]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_neg, map_one, neg_one_mul, map_neg PowerSeries.C, neg_mul, sub_neg_eq_add]

/-- Over $\mathbb{Q}$, every strict Schur $P$-function $P_\mu$ ($\mu \vDash n$) lies in
`(thetaEndo ℚ).range`. -/
theorem schurP_mem_range_thetaEndo {n : ℕ} (μ : n.Partition)
    (hμ : μ ∈ Nat.Partition.distincts n) :
    schurP ℚ μ ∈ (thetaEndo ℚ).range := by
  have hQ := of_stableHallLittlewoodQ_eq_plethysticScaleAlgHom_of_stableTransformedHL ℚ μ (-1)
  rw [plethysticScaleAlgHom_neg_one, stableHallLittlewoodQ_def, hlB_neg_one, ite_eq_left hμ,
    DirectSum.of_smul, ← schurPDeg_def, ← schurP_def] at hQ
  have h2 : (2 : ℚ) ^ μ.parts.card ≠ 0 := by positivity
  refine (AlgHom.mem_range (thetaEndo ℚ)).mpr ⟨((2 : ℚ) ^ μ.parts.card)⁻¹ •
      (DirectSum.of _ n (stableTransformedHL ℚ μ (-1)) : SymmetricFunction ℚ), ?_⟩
  rw [map_smul, ← hQ, smul_smul, inv_mul_cancel₀ h2, one_smul]

private theorem directSum_finset_sum_apply {ι : Type*} {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] {α : Type*} (s : Finset α)
    (f : α → DirectSum ι M) (k : ι) :
    (∑ a ∈ s, f a) k = ∑ a ∈ s, f a k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Over $\mathbb{Q}$, the strict Schur $P$-functions $(P_\mu)_{n \in \mathbb{N}, \mu \vDash n}$
are linearly independent. -/
theorem linearIndependent_schurP_distincts :
    LinearIndependent ℚ
      (fun i : Σ n : ℕ, Nat.Partition.distincts n ↦ schurP ℚ i.2.1) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  rcases i with ⟨n, μ, hμ⟩
  classical
  let fn : n.Partition → ℚ := fun ν ↦
    if hν : ν ∈ Nat.Partition.distincts n then
      if (⟨n, ⟨ν, hν⟩⟩ : Σ m : ℕ, Nat.Partition.distincts m) ∈ s then g ⟨n, ⟨ν, hν⟩⟩ else 0
    else 0
  have hdeg : (∑ j ∈ s, g j • schurP ℚ j.2.1) n = 0 := by rw [hg]; rfl
  have hsum_eq : ∑ ν : n.Partition, fn ν • stableHallLittlewoodP ℚ ν (-1) =
      (∑ j ∈ s, g j • schurP ℚ j.2.1) n := by
    rw [directSum_finset_sum_apply]
    have hterm (ν : n.Partition) :
        fn ν • stableHallLittlewoodP ℚ ν (-1) =
          ∑ j ∈ s, if h : j.1 = n then
            if (h ▸ j.2.1) = ν then g j • stableHallLittlewoodP ℚ ν (-1) else 0
          else 0 := by
      by_cases hν : ν ∈ Nat.Partition.distincts n
      · by_cases hs : (⟨n, ⟨ν, hν⟩⟩ : Σ m : ℕ, Nat.Partition.distincts m) ∈ s
        · rw [Finset.sum_eq_single (⟨n, ⟨ν, hν⟩⟩ : Σ m : ℕ, Nat.Partition.distincts m)]
          · rw [dite_eq_left rfl, ite_eq_left rfl]
            simp [fn, hν, hs]
          · intro b _ hne
            rw [dite_eq_right_iff]
            intro hmn
            rcases b with ⟨m, bν, hbν⟩
            dsimp at hmn
            subst hmn
            rw [ite_eq_right]
            rintro rfl
            exact hne rfl
          · exact fun hnot ↦ absurd hs hnot
        · rw [Finset.sum_eq_zero fun b hb ↦ dite_eq_right_iff.mpr fun hmn ↦ ite_eq_right fun h ↦ by
              rcases b with ⟨m, bν, hbν⟩; dsimp at hmn; subst hmn; dsimp at h; subst h
              exact hs hb]
          simp [fn, hν, hs]
      · rw [Finset.sum_eq_zero fun b _ ↦ dite_eq_right_iff.mpr fun hmn ↦ ite_eq_right fun h ↦ by
            rcases b with ⟨m, bν, hbν⟩; dsimp at hmn; subst hmn; dsimp at h; subst h
            exact hν hbν]
        simp [fn, hν]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases j with ⟨m, ν, hν⟩
    by_cases hmn : m = n
    · subst hmn
      refine (Finset.sum_eq_single ν (fun η _ hη ↦ ?_) (fun h ↦ absurd (mem_univ ν) h)).trans ?_
      · rw [dite_eq_left rfl, ite_eq_right]
        exact fun h ↦ hη h.symm
      · rw [dite_eq_left rfl, ite_eq_left rfl, DirectSum.smul_apply, schurP_def,
          DirectSum.of_eq_same, schurPDeg_def]
    · rw [Finset.sum_eq_zero fun η _ ↦ dite_eq_right hmn, DirectSum.smul_apply, schurP_def,
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm hmn), smul_zero]
  have hsub : ∑ ν : n.Partition, fn ν • stableHallLittlewoodP ℚ ν (-1) = 0 := hsum_eq.trans hdeg
  have hproj : ∑ ν : n.Partition, fn ν • hallLittlewoodP ℚ n (ofPartition ν) (-1) = 0 := by
    have h0 := congrArg (fun z ↦ (stableSymmetricProj ℚ n n z : MvPolynomial (Fin n) ℚ)) hsub
    simpa only [map_sum, Submodule.coe_sum, map_smul, Submodule.coe_smul,
      coe_stableSymmetricProj_stableHallLittlewoodP, map_zero, Submodule.coe_zero] using h0
  have hfn := (linearIndependent_iff'.mp (linearIndependent_hallLittlewoodP (R := ℚ)
    (le_rfl : n ≤ n) (-1))) univ fn hproj μ (mem_univ μ)
  simpa only [fn, hμ, ↓reduceDIte, hi, ↓reduceIte] using hfn

private noncomputable def schurQSubalgebraEquivRat : SchurQAlg ℚ ≃ₐ[ℚ] (thetaEndo ℚ).range :=
  AlgEquiv.ofBijective
    ((toSym ℚ).codRestrict (thetaEndo ℚ).range fun x ↦ by
      obtain ⟨y, rfl⟩ := thetaHom_surjective ℚ x; exact ⟨y, (toSym_thetaHom ℚ y).symm⟩)
    ⟨fun _ _ hxy ↦ toSym_injective_rat (congrArg Subtype.val hxy),
      fun ⟨_, y, rfl⟩ ↦ ⟨thetaHom ℚ y, Subtype.ext (toSym_thetaHom ℚ y)⟩⟩

@[simp] private theorem coe_schurQSubalgebraEquivRat_apply (x : SchurQAlg ℚ) :
    (schurQSubalgebraEquivRat x : SymmetricFunction ℚ) = toSym ℚ x := rfl

private noncomputable def schurPBasisVec (i : Σ n : ℕ, Nat.Partition.distincts n) :
    (thetaEndo ℚ).range :=
  ⟨schurP ℚ i.2.1, schurP_mem_range_thetaEndo i.2.1 i.2.2⟩

/-- Over $\mathbb{Q}$, the strict Schur $P$-functions $(P_\mu)_{n \in \mathbb{N}, \mu \vDash n}$
form a $\mathbb{Q}$-basis of `(thetaEndo ℚ).range`. -/
noncomputable def schurPBasis :
    Module.Basis (Σ n : ℕ, Nat.Partition.distincts n) ℚ (thetaEndo ℚ).range :=
  Module.Basis.mk
    (v := schurPBasisVec)
    (linearIndependent_schurP_distincts.of_comp (thetaEndo ℚ).range.toSubmodule.subtype)
    (by
      intro x _
      have hdeg_le (n : ℕ) :
          (degreeSubmodule ℚ n).map schurQSubalgebraEquivRat.toLinearMap ≤
            Submodule.span ℚ (Set.range schurPBasisVec) := by
        let gFn (μ : Nat.Partition.distincts n) : stableSymmetricSubmodule ℚ n :=
          ((2 : ℚ) ^ μ.1.parts.card)⁻¹ • stableTransformedHL ℚ μ.1 (-1)
        have hgFn (μ : Nat.Partition.distincts n) :
            thetaEndo ℚ (DirectSum.of _ n (gFn μ)) = schurP ℚ μ.1 := by
          have hQ :=
            of_stableHallLittlewoodQ_eq_plethysticScaleAlgHom_of_stableTransformedHL ℚ μ.1 (-1)
          rw [plethysticScaleAlgHom_neg_one, stableHallLittlewoodQ_def, hlB_neg_one,
            ite_eq_left μ.2, DirectSum.of_smul, ← schurPDeg_def, ← schurP_def] at hQ
          have h2 : (2 : ℚ) ^ μ.1.parts.card ≠ 0 := by positivity
          dsimp only [gFn]
          rw [DirectSum.of_smul, map_smul, ← hQ, smul_smul, inv_mul_cancel₀ h2, one_smul]
        let wn : Nat.Partition.distincts n → degreeSubmodule ℚ n := fun μ ↦
          ⟨thetaHom ℚ (DirectSum.of _ n (gFn μ)), mem_degreeSubmodule_iff.mpr ⟨gFn μ, rfl⟩⟩
        have hcomp_wn (μ : Nat.Partition.distincts n) :
            ((thetaEndo ℚ).range.toSubmodule.subtype.comp
              (schurQSubalgebraEquivRat.toLinearMap.comp (degreeSubmodule ℚ n).subtype))
              (wn μ) = schurP ℚ μ.1 := by
          change (schurQSubalgebraEquivRat (thetaHom ℚ (DirectSum.of _ n (gFn μ))) :
            SymmetricFunction ℚ) = schurP ℚ μ.1
          rw [coe_schurQSubalgebraEquivRat_apply, toSym_thetaHom, hgFn]
        have hli_wn : LinearIndependent ℚ wn := by
          refine LinearIndependent.of_comp
            ((thetaEndo ℚ).range.toSubmodule.subtype.comp
              (schurQSubalgebraEquivRat.toLinearMap.comp (degreeSubmodule ℚ n).subtype)) ?_
          rw [show (((thetaEndo ℚ).range.toSubmodule.subtype.comp
              (schurQSubalgebraEquivRat.toLinearMap.comp (degreeSubmodule ℚ n).subtype)) ∘ wn) =
              fun μ : Nat.Partition.distincts n ↦ schurP ℚ μ.1 from funext hcomp_wn]
          exact linearIndependent_schurP_distincts.comp
            (fun μ : Nat.Partition.distincts n ↦ (⟨n, μ⟩ : Σ m, Nat.Partition.distincts m))
            (fun _ _ h ↦ by cases h; rfl)
        have : FiniteDimensional ℚ (degreeSubmodule ℚ n) :=
          Module.Finite.of_basis (qStrictBasisDegree ℚ n)
        have hfin : Module.finrank ℚ (degreeSubmodule ℚ n) =
            Fintype.card (Nat.Partition.distincts n) :=
          Module.finrank_eq_card_basis (qStrictBasisDegree ℚ n)
        have htop_n := hli_wn.span_eq_top_of_card_eq_finrank' hfin.symm
        intro w hw
        obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hw
        have hy_mem : (⟨y, hy⟩ : degreeSubmodule ℚ n) ∈ Submodule.span ℚ (Set.range wn) := by
          rw [htop_n]; trivial
        have hmap := Submodule.apply_mem_span_image_of_mem_span
          (schurQSubalgebraEquivRat.toLinearMap.comp (degreeSubmodule ℚ n).subtype) hy_mem
        refine Submodule.span_mono ?_ hmap
        rintro _ ⟨_, ⟨μ, rfl⟩, rfl⟩
        refine ⟨⟨n, μ⟩, Subtype.ext ?_⟩
        change schurP ℚ μ.1 =
          (schurQSubalgebraEquivRat (thetaHom ℚ (DirectSum.of _ n (gFn μ))) :
            SymmetricFunction ℚ)
        rw [coe_schurQSubalgebraEquivRat_apply, toSym_thetaHom, hgFn]
      obtain ⟨y, hy⟩ := schurQSubalgebraEquivRat.surjective x
      obtain ⟨z, rfl⟩ := thetaHom_surjective ℚ y
      classical
      rw [← hy, ← DirectSum.sum_support_of z, map_sum, map_sum]
      refine Submodule.sum_mem _ fun n _ ↦ hdeg_le n ?_
      exact Submodule.mem_map_of_mem (mem_degreeSubmodule_iff.mpr ⟨z n, rfl⟩))

/-- Coercion of `schurPBasis i` to `SymmetricFunction ℚ` equals `schurP ℚ i.2.1`. -/
@[simp] theorem coe_schurPBasis_apply (i : Σ n : ℕ, Nat.Partition.distincts n) :
    (schurPBasis i : SymmetricFunction ℚ) = schurP ℚ i.2.1 := by
  rw [schurPBasis, Module.Basis.mk_apply]
  rfl

private noncomputable def doubleVarsEquiv : MvPolynomial ℕ ℚ ≃ₐ[ℚ] MvPolynomial ℕ ℚ :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun k ↦ (2 : ℚ) • MvPolynomial.X k)
    (MvPolynomial.aeval fun k ↦ (1 / 2 : ℚ) • MvPolynomial.X k)
    (by ext k; simp [smul_smul])
    (by ext k; simp [smul_smul])

/-- Over $\mathbb{Q}$, `(thetaEndo ℚ).range` is isomorphic as a $\mathbb{Q}$-algebra to the
polynomial ring $\mathbb{Q}[X_0, X_1, \dots]$ via $P_{(2k+1)} \leftrightarrow X_k$. -/
noncomputable def schurPOddAlgEquiv : (thetaEndo ℚ).range ≃ₐ[ℚ] MvPolynomial ℕ ℚ :=
  schurQSubalgebraEquivRat.symm.trans (oddSpecEquiv.trans doubleVarsEquiv)

/-- The inverse of `SchurQ.schurPOddAlgEquiv` sends `MvPolynomial.X k` to $P_{(2k+1)}$. -/
@[simp] theorem schurPOddAlgEquiv_symm_X (k : ℕ) :
    (schurPOddAlgEquiv.symm (MvPolynomial.X k) : SymmetricFunction ℚ) =
      schurP ℚ (Nat.Partition.indiscrete (2 * k + 1)) := by
  have h1 : (doubleVarsEquiv.symm (MvPolynomial.X k) : MvPolynomial ℕ ℚ) =
      (1 / 2 : ℚ) • MvPolynomial.X k := by
    change MvPolynomial.aeval (fun j ↦ (1 / 2 : ℚ) • MvPolynomial.X j) (MvPolynomial.X k) = _
    simp
  rw [schurPOddAlgEquiv, AlgEquiv.symm_trans_apply, AlgEquiv.symm_trans_apply, h1, map_smul,
    oddSpecEquiv_symm_apply, map_smul, AlgEquiv.symm_symm, Subalgebra.coe_smul,
    coe_schurQSubalgebraEquivRat_apply, oddPolyAlgHom_X,
    ← two_nsmul_schurP_indiscrete ℚ (by omega), ← Nat.cast_smul_eq_nsmul ℚ 2, smul_smul]
  norm_num

end ShiftedCauchyAndBasis

section OneVariableSpecialization

/-- In one variable ($n = 1$), $P_{(d)}(x_0; t) = x_0^d$ over every commutative ring `R`. -/
theorem hallLittlewoodP_one_indiscrete (R : Type*) [CommRing R] (d : ℕ) (t : R) :
    hallLittlewoodP R 1 (ofPartition (Nat.Partition.indiscrete d)) t = X 0 ^ d := by
  let μ := ofPartition (Nat.Partition.indiscrete d)
  have hcol : μ.colLen 0 ≤ 1 := by
    rw [YoungDiagram.colLen_zero_ofPartition]
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · rw [Nat.Partition.indiscrete_parts hd, Multiset.card_singleton]
  have hrow : μ.rowLen 0 = d := by
    rcases eq_or_ne d 0 with rfl | hd
    · have h0 : μ = ⊥ := YoungDiagram.ext (Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
        have hpos : 0 < μ.card := Finset.card_pos.mpr ⟨p, hp⟩
        rw [YoungDiagram.card_ofPartition] at hpos; exact Nat.not_lt_zero _ hpos)
      rw [h0, YoungDiagram.rowLen_bot]
    · have hl : μ.rowLens = [d] := by
        rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Nat.Partition.indiscrete_parts hd]
        simp
      have hk : 0 < μ.rowLens.length := by rw [hl]; simp
      rw [← μ.getD_rowLens 0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
        Option.getD_some]
      simp [hl]
  have hmul := hlMultiplicity_mul_alternant_mul_hallLittlewoodP R hcol t
  have hmult : hlMultiplicity R 1 μ t = 1 := by
    rw [hlMultiplicity_def]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    rw [hlPartMult_eq_sub_colLen hcol k]
    by_cases hk : k = 0
    · subst hk; simp only [↓reduceIte]
      have hsub : 1 - μ.colLen 0 ≤ 1 := Nat.sub_le _ _
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsub with h0 | h1
      · rw [h0, QAnalogue.qFactorial_zero]
      · rw [h1, QAnalogue.qFactorial_one_right]
    · simp only [hk, ↓reduceIte]
      have hle1 : μ.colLen (k - 1) - μ.colLen k ≤ 1 :=
        (Nat.sub_le _ _).trans ((μ.colLen_anti 0 (k - 1) (Nat.zero_le _)).trans hcol)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · rw [h0, QAnalogue.qFactorial_zero]
      · rw [h1, QAnalogue.qFactorial_one_right]
  have halt : alternant (Fin 1) R (fun j : Fin 1 ↦ 1 - 1 - (j : ℕ)) = 1 := by
    rw [alternant_def, Matrix.det_fin_one]
    simp
  have hsym : hlSymmetrizer R 1 μ t = X 0 ^ d := by
    rw [hlSymmetrizer_def, skewSymmetrize_def, hlKernel_def, Fintype.sum_unique]
    have h1 : (default : Equiv.Perm (Fin 1)) = 1 := Subsingleton.elim _ _
    have hkern : (∏ i : Fin 1, ∏ j ∈ Finset.Ioi i,
        ((X i : MvPolynomial (Fin 1) R) - C t * X j)) = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j hj ↦ ?_
      exfalso; have := Finset.mem_Ioi.mp hj; omega
    rw [h1, Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, MvPolynomial.rename_id, hkern,
      mul_one]
    simp [hrow]
  rw [hmult, map_one, one_mul, halt, one_mul, hsym] at hmul
  exact hmul

/-- Specializing `(x_0, ..., x_{m-1}) ↦ (1, 0, ..., 0)` ($m \ge 1$) evaluates `hallLittlewoodP` at
$\mu \vdash d$ to `1` when $\mu = (d)$ and `0` otherwise. -/
theorem aeval_singleOne_hallLittlewoodP (R : Type*) [CommRing R] {m d : ℕ} (hm : 1 ≤ m)
    (μ : d.Partition) (t : R) :
    aeval (Pi.single ⟨0, hm⟩ (1 : R) : Fin m → R) (hallLittlewoodP R m (ofPartition μ) t) =
      if μ = Nat.Partition.indiscrete d then 1 else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  induction k with
  | zero =>
    have hvec : (Pi.single ⟨0, hm⟩ (1 : R) : Fin 1 → R) = fun _ ↦ 1 := by
      ext i; simp [Fin.fin_one_eq_zero i]
    rw [hvec]
    split_ifs with hμ
    · subst hμ; rw [hallLittlewoodP_one_indiscrete, map_pow, aeval_X, one_pow]
    · have h1lt : 1 < (ofPartition μ).colLen 0 := by
        rw [YoungDiagram.colLen_zero_ofPartition]
        by_contra hle
        rcases eq_or_ne d 0 with rfl | hd
        · exact hμ (Subsingleton.elim _ _)
        · have hc1 : μ.parts.card = 1 := by
            by_contra hc
            have hc0 : μ.parts.card = 0 := by omega
            have hs := μ.parts_sum
            rw [Multiset.card_eq_zero.mp hc0, Multiset.sum_zero] at hs
            exact hd hs.symm
          obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc1
          have had : a = d := by simpa [ha] using μ.parts_sum
          exact hμ (Nat.Partition.ext (by rw [ha, had, Nat.Partition.indiscrete_parts hd]))
      rw [hallLittlewoodP_eq_zero_of_lt_colLen R h1lt t, map_zero]
  | succ k ih =>
    have hsnoc : (Pi.single ⟨0, hm⟩ (1 : R) : Fin (k + 2) → R) =
        Fin.snoc (Pi.single ⟨0, Nat.succ_pos k⟩ (1 : R) : Fin (k + 1) → R) 0 := by
      ext i
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, Pi.single_eq_of_ne (by simp [Fin.ext_iff])]
      | cast j =>
        rw [Fin.snoc_castSucc]
        by_cases hj : j = ⟨0, Nat.succ_pos k⟩
        · subst hj
          simp [Pi.single_eq_same]
        · have hj' : j.castSucc ≠ ⟨0, hm⟩ := fun h ↦
            hj (Fin.ext (by simpa using congrArg Fin.val h))
          rw [Pi.single_eq_of_ne hj', Pi.single_eq_of_ne hj]
    rw [hsnoc]
    have hcomp : aeval (Fin.snoc (Pi.single ⟨0, Nat.succ_pos k⟩ (1 : R) : Fin (k + 1) → R) 0)
        (hallLittlewoodP R (k + 2) (ofPartition μ) t) =
        aeval (Pi.single ⟨0, Nat.succ_pos k⟩ (1 : R) : Fin (k + 1) → R)
          (aeval (Fin.snoc (X : Fin (k + 1) → MvPolynomial (Fin (k + 1)) R) 0)
            (hallLittlewoodP R (k + 2) (ofPartition μ) t)) := by
      rw [← AlgHom.comp_apply]
      refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) _
      induction i using Fin.lastCases with
      | last => simp [Fin.snoc_last]
      | cast j => simp [Fin.snoc_castSucc]
    rw [hcomp, aeval_snoc_zero_hallLittlewoodP]
    exact ih (Nat.succ_pos _)

/-- The one-variable evaluation $R$-algebra homomorphism $\Lambda_R \to R$ sending
$f \mapsto f(1, 0, 0, \dots)$. -/
noncomputable def evalOneZeroAlgHom (R : Type*) [CommRing R] : SymmetricFunction R →ₐ[R] R :=
  (MvPolynomial.aeval fun _ : Fin 1 ↦ (1 : R)).comp (SymmetricFunction.specialization R 1)

/-- Evaluating `evalOneZeroAlgHom R` at Schur's $P$-function $P_\mu$ ($\mu \vdash d$) yields `1`
if $\mu = (d)$ and `0` otherwise. -/
@[simp] theorem evalOneZeroAlgHom_schurP (R : Type*) [CommRing R] {d : ℕ} (μ : d.Partition) :
    evalOneZeroAlgHom R (schurP R μ) = if μ = Nat.Partition.indiscrete d then 1 else 0 := by
  rw [evalOneZeroAlgHom, AlgHom.comp_apply, specialization_schurP]
  have hvec : (fun _ : Fin 1 ↦ (1 : R)) = Pi.single ⟨0, Nat.zero_lt_one⟩ (1 : R) := by
    ext i; simp [Fin.fin_one_eq_zero i]
  rw [hvec]
  exact aeval_singleOne_hallLittlewoodP R Nat.zero_lt_one μ (-1)

end OneVariableSpecialization

end SchurQ
