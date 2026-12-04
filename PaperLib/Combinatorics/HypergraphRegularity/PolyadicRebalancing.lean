/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.HypergraphRegularity.EquitablePartition
public import PaperLib.Combinatorics.HypergraphRegularity.PolyadicEnergy
import PaperLib.Combinatorics.HypergraphRegularity.PolyadicSlicing
import PaperLib.Combinatorics.HypergraphRegularity.PolyadicRegularity
import PaperLib.Combinatorics.HypergraphRegularity.AddressPartition
import PaperLib.Combinatorics.HypergraphRegularity.AddressSpace
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polyadic Rebalancing, Exact Gluing, and Equipartition Divisibility

Reusable Layer 3 infrastructure supporting the Rödl–Schacht Regular Approximation Lemma:
canonical parameter-vector normalization (`canonVec`, `PartitePartitionFamily.toCanon`),
transitivity of `PartitePartitionFamily.Refines`, automatic divisibility of equipartition part
counts under refinement (`card_parts_dvd_of_equipartition_le`), the exact-partition polyad
gluing lemma (`isPolyadRegular_of_exact_glue`) with zero dependence on the number of sub-polyads,
surplus/deficit multi-color rebalancing inside a regular parent cell
(`exists_polyad_color_rebalance`, `exists_polyad_color_direct_slice`), and shadow-lifting bounds
from `m`-subsets to `(m + 1)`-subsets (`card_bad_extensions_le`).

## Main declarations

* `TauCeti.canonVec`, `TauCeti.PartitePartitionFamily.toCanon`: canonical normalization of a
  `PartitePartitionFamily` parameter vector to `[1, t]^(k - 1)` with `1` outside `Icc 1 (k - 1)`.
* `TauCeti.PartitePartitionFamily.Refines.trans`: transitivity of partition-family refinement.
* `TauCeti.card_parts_dvd_of_equipartition_le`: if equipartition `P₁'` refines equipartition `P₁`
  on a sufficiently large vertex set, then `#P₁.parts ∣ #P₁'.parts`.
* `TauCeti.PartitePartitionFamily.polyad_exact_partition_of_refines` and
  `TauCeti.PartitePartitionFamily.isPolyadRegular_of_exact_glue`: exact disjoint decomposition of
  every coarse polyad's cross-cliques into fine polyads and quantitative gluing of polyad
  regularity.
* `TauCeti.exists_polyad_color_rebalance` and `TauCeti.exists_polyad_color_direct_slice`:
  regularity-preserving multi-color redistribution inside a parent cell on a single polyad.
* `TauCeti.card_bad_extensions_le`: lifts bad `m`-sets to bad `(m + 1)`-sets with factor `m + 1`.
-/

public section

open Finset
open scoped symmDiff

namespace TauCeti

section BasicHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Normalizes a parameter vector `a : ℕ → ℕ` to agree with `a` on `Icc 1 (k - 1)` (with
`canonVec k a 1 = a 1` definitionally) and equal `1` outside `Icc 1 (k - 1)`. -/
@[expose] def canonVec (k : ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 1 => a 1
  | i => if 2 ≤ i ∧ i ≤ k - 1 then a i else 1

@[simp] lemma canonVec_one (k : ℕ) (a : ℕ → ℕ) : canonVec k a 1 = a 1 := rfl

lemma canonVec_of_mem {k : ℕ} (a : ℕ → ℕ) {i : ℕ} (hi : i ∈ Icc 1 (k - 1)) :
    canonVec k a i = a i := by
  have hi1 := (mem_Icc.mp hi).1; have hik := (mem_Icc.mp hi).2
  cases i with
  | zero => omega
  | succ n =>
    cases n with
    | zero => rfl
    | succ r => simp only [canonVec, show 2 ≤ r + 2 ∧ r + 2 ≤ k - 1 by omega, and_self, ite_true]

lemma canonVec_of_not_mem {k : ℕ} (hk : 2 ≤ k) (a : ℕ → ℕ) {i : ℕ} (hi : i ∉ Icc 1 (k - 1)) :
    canonVec k a i = 1 := by
  cases i with
  | zero => simp [canonVec]
  | succ n =>
    cases n with
    | zero => exfalso; exact hi (mem_Icc.mpr ⟨le_rfl, by omega⟩)
    | succ r =>
      have hnot : ¬ (2 ≤ r + 2 ∧ r + 2 ≤ k - 1) := fun h ↦ hi (mem_Icc.mpr ⟨by omega, h.2⟩)
      simp only [canonVec, hnot, ite_false]

lemma isCanonVec_canonVec {k t : ℕ} (hk : 2 ≤ k) {a : ℕ → ℕ}
    (ha : ∀ i ∈ Icc 1 (k - 1), 1 ≤ a i ∧ a i ≤ t) :
    IsCanonVec k t (canonVec k a) :=
  ⟨fun i hi ↦ by rw [canonVec_of_mem a hi]; exact ha i hi,
   fun i hi ↦ canonVec_of_not_mem hk a hi⟩

/-- Polyad regularity depends on `H` only through `H ∩ polyadSupportedCliques P₁ j G`. -/
lemma isPolyadRegular_congr_inter {P₁ : Finpartition (univ : Finset V)} {j : ℕ} {δ d : ℝ}
    {H₁ H₂ G : Finset (Finset V)}
    (heq : H₁ ∩ polyadSupportedCliques P₁ j G = H₂ ∩ polyadSupportedCliques P₁ j G) :
    IsPolyadRegular P₁ j δ d 1 H₁ G ↔ IsPolyadRegular P₁ j δ d 1 H₂ G := by
  have hsub_eq : ∀ Q ⊆ G,
      H₁ ∩ polyadSupportedCliques P₁ j Q = H₂ ∩ polyadSupportedCliques P₁ j Q := fun Q hQ ↦ by
    have hKQ : polyadSupportedCliques P₁ j Q ⊆ polyadSupportedCliques P₁ j G :=
      polyadSupportedCliques_mono hQ
    calc H₁ ∩ polyadSupportedCliques P₁ j Q
        = (H₁ ∩ polyadSupportedCliques P₁ j G) ∩ polyadSupportedCliques P₁ j Q := by
          rw [inter_assoc, inter_eq_right.mpr hKQ]
      _ = (H₂ ∩ polyadSupportedCliques P₁ j G) ∩ polyadSupportedCliques P₁ j Q := by rw [heq]
      _ = H₂ ∩ polyadSupportedCliques P₁ j Q := by rw [inter_assoc, inter_eq_right.mpr hKQ]
  simp only [isPolyadRegular_one_iff]
  exact ⟨fun h Q hQ hpos hge ↦ by rw [← hsub_eq Q hQ]; exact h Q hQ hpos hge,
    fun h Q hQ hpos hge ↦ by rw [hsub_eq Q hQ]; exact h Q hQ hpos hge⟩

/-- The empty `j`-graph is `(δ, 0, 1)`-polyad-regular on any polyad (`0 ≤ δ`). -/
lemma isPolyadRegular_empty_zero {P₁ : Finpartition (univ : Finset V)} {j : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ) (G : Finset (Finset V)) :
    IsPolyadRegular P₁ j δ 0 1 ∅ G := by
  rw [isPolyadRegular_one_iff]; intro Q _ _ _; simp [hδ]

/-- The complete `j`-graph `univ.powersetCard j` is `(δ, 1, 1)`-polyad-regular on any polyad
(`0 ≤ δ`). -/
lemma isPolyadRegular_complete {P₁ : Finpartition (univ : Finset V)} {j : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ) (G : Finset (Finset V)) :
    IsPolyadRegular P₁ j δ 1 1 ((univ : Finset V).powersetCard j) G := by
  rw [isPolyadRegular_one_iff]; intro Q _ hpos _
  have hsub : polyadSupportedCliques P₁ j Q ⊆ (univ : Finset V).powersetCard j := fun e he ↦
    (mem_supportedCliques.mp (mem_polyadSupportedCliques.mp he).1).1
  rw [inter_eq_right.mpr hsub, div_self (Nat.cast_pos.mpr hpos).ne', sub_self, abs_zero]
  exact hδ

/-- Subpolyad regularity inheritance: if `D` is `(μ, d, 1)`-regular on a coarse polyad `Qhat₀`,
and `P₁' ≤ P₁` with `Qhat ⊆ Qhat₀` and `K_{P₁'}(Qhat) ⊆ K_{P₁}(Qhat₀)`, then `D` is
`(ε_D, d, 1)`-regular on `Qhat` whenever `μ ≤ ε_D` and
`μ * #K_{P₁}(Qhat₀) ≤ ε_D * #K_{P₁'}(Qhat)`. -/
theorem isPolyadRegular_of_subpolyad {P₁ P₁' : Finpartition (univ : Finset V)} {j : ℕ}
    {μ ε_D d : ℝ} {D Qhat₀ Qhat : Finset (Finset V)}
    (hle : P₁' ≤ P₁) (hsub : Qhat ⊆ Qhat₀)
    (hKsub : polyadSupportedCliques P₁' j Qhat ⊆ polyadSupportedCliques P₁ j Qhat₀)
    (hreg : IsPolyadRegular P₁ j μ d 1 D Qhat₀)
    (hμε : μ ≤ ε_D)
    (hratio : μ * (#(polyadSupportedCliques P₁ j Qhat₀) : ℝ) ≤
      ε_D * (#(polyadSupportedCliques P₁' j Qhat) : ℝ)) :
    IsPolyadRegular P₁' j ε_D d 1 D Qhat := by
  rw [isPolyadRegular_one_iff] at hreg ⊢
  intro R hR hpos hbig
  have hKeq : polyadSupportedCliques P₁' j R = polyadSupportedCliques P₁ j R := by
    ext e; simp only [mem_polyadSupportedCliques, and_congr_right_iff]
    intro hsupp
    refine ⟨fun he' ↦ (mem_polyadSupportedCliques.mp (hKsub (mem_polyadSupportedCliques.mpr
        ⟨(supportedCliques_mono hR) hsupp, he'⟩))).2,
      fun he ↦ ?_⟩
    rcases mem_crossEdges.mp he with ⟨hc, hle1⟩
    refine mem_crossEdges.mpr ⟨hc, fun B hB ↦ ?_⟩
    rcases hle hB with ⟨A, hA, hBA⟩
    exact (card_le_card (inter_subset_inter_left hBA)).trans (hle1 A hA)
  rw [hKeq] at hpos hbig ⊢
  exact (hreg R (hR.trans hsub) hpos (hratio.trans hbig)).trans hμε

/-- If equipartition `P₁'` refines equipartition `P₁` on a vertex set with
`(#P₁'.parts + 2) * #P₁'.parts ≤ |V|`, then `#P₁.parts` divides `#P₁'.parts`. -/
theorem card_parts_dvd_of_equipartition_le {P₁ P₁' : Finpartition (univ : Finset V)}
    (heq : P₁.IsEquipartition) (heq' : P₁'.IsEquipartition) (hle : P₁' ≤ P₁)
    (hpos : 1 ≤ #P₁.parts) (hn : (#P₁'.parts + 2) * #P₁'.parts ≤ Fintype.card V) :
    #P₁.parts ∣ #P₁'.parts := by
  classical
  have hpos' : 1 ≤ #P₁'.parts := by
    by_contra h0; push Not at h0
    have hP0 : P₁'.parts = ∅ := card_eq_zero.mp (by omega)
    obtain ⟨A, hA⟩ := card_pos.mp hpos
    obtain ⟨v, hv⟩ := P₁.nonempty_of_mem_parts hA
    have hcov : P₁'.parts.biUnion id = univ := by
      ext x; simp only [mem_biUnion, id_eq, mem_univ, iff_true]
      exact ⟨P₁'.part x, P₁'.part_mem.mpr (mem_univ x), P₁'.mem_part_self.mpr (mem_univ x)⟩
    rw [hP0, biUnion_empty] at hcov
    exact absurd (hcov.symm ▸ mem_univ v) (notMem_empty v)
  let fib (A : Finset V) : Finset (Finset V) := P₁'.parts.filter fun B ↦ B ⊆ A
  have hfib_cov : ∀ A ∈ P₁.parts, (fib A).biUnion id = A := fun A hA ↦ by
    ext v; simp only [fib, mem_biUnion, mem_filter, id_eq]
    refine ⟨fun ⟨B, ⟨_, hBA⟩, hvB⟩ ↦ hBA hvB, fun hvA ↦ ?_⟩
    let B := P₁'.part v
    have hB : B ∈ P₁'.parts := P₁'.part_mem.mpr (mem_univ v)
    have hvB : v ∈ B := P₁'.mem_part_self.mpr (mem_univ v)
    obtain ⟨A', hA', hBA'⟩ := hle hB
    have hAA' : A' = A := by_contra fun hne ↦
      Finset.disjoint_left.mp (P₁.disjoint hA' hA hne) (hBA' hvB) hvA
    exact ⟨B, ⟨hB, hAA' ▸ hBA'⟩, hvB⟩
  have hfib_sum : ∑ A ∈ P₁.parts, #(fib A) = #P₁'.parts := by
    rw [← card_biUnion]
    · congr 1; ext B; simp only [fib, mem_biUnion, mem_filter]
      exact ⟨fun ⟨_, _, hB, _⟩ ↦ hB, fun hB ↦ let ⟨A, hA, hBA⟩ := hle hB; ⟨A, hA, hB, hBA⟩⟩
    · intro A₁ hA₁ A₂ hA₂ hne
      change Disjoint (fib A₁) (fib A₂)
      rw [Finset.disjoint_left]; intro B hB1 hB2
      obtain ⟨v, hv⟩ := P₁'.nonempty_of_mem_parts (mem_filter.mp hB1).1
      exact Finset.disjoint_left.mp (P₁.disjoint hA₁ hA₂ hne)
        ((mem_filter.mp hB1).2 hv) ((mem_filter.mp hB2).2 hv)
  set q := Fintype.card V / #P₁'.parts
  have hq_ge : #P₁'.parts + 2 ≤ q := (Nat.le_div_iff_mul_le hpos').mpr hn
  have hcard_bounds : ∀ A ∈ P₁.parts, #(fib A) * q ≤ #A ∧ #A ≤ #(fib A) * (q + 1) := fun A hA ↦ by
    have hsumA : #A = ∑ B ∈ fib A, #B := by
      calc #A = #((fib A).biUnion id) := by rw [hfib_cov A hA]
        _ = ∑ B ∈ fib A, #B := card_biUnion fun B₁ hB₁ B₂ hB₂ hne ↦
            P₁'.disjoint (mem_filter.mp hB₁).1 (mem_filter.mp hB₂).1 hne
    have hB_bd : ∀ B ∈ fib A, q ≤ #B ∧ #B ≤ q + 1 := fun B hB ↦ by
      have hB' := (Finpartition.isEquipartition_iff_card_parts_eq_average P₁').mp heq' B
        (mem_filter.mp hB).1
      rw [card_univ] at hB'
      rcases hB' with h | h <;> rw [h] <;> omega
    rw [hsumA]
    refine ⟨?_, ?_⟩
    · calc #(fib A) * q = ∑ _B ∈ fib A, q := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ B ∈ fib A, #B := sum_le_sum fun B hB ↦ (hB_bd B hB).1
    · calc ∑ B ∈ fib A, #B ≤ ∑ _B ∈ fib A, (q + 1) := sum_le_sum fun B hB ↦ (hB_bd B hB).2
        _ = #(fib A) * (q + 1) := by rw [sum_const, smul_eq_mul]
  have hfib_eq : ∀ A₁ ∈ P₁.parts, ∀ A₂ ∈ P₁.parts, #(fib A₁) = #(fib A₂) := fun A₁ h₁ A₂ h₂ ↦ by
    have hdiff : #A₁ ≤ #A₂ + 1 ∧ #A₂ ≤ #A₁ + 1 := ⟨heq h₁ h₂, heq h₂ h₁⟩
    have hb1 := hcard_bounds A₁ h₁; have hb2 := hcard_bounds A₂ h₂
    have hle1 : #(fib A₁) ≤ #P₁'.parts := card_le_card (filter_subset _ _)
    have hle2 : #(fib A₂) ≤ #P₁'.parts := card_le_card (filter_subset _ _)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (#(fib A₁) + 1) * q ≤ #(fib A₂) * q := Nat.mul_le_mul_right q hlt
      nlinarith
    · have : (#(fib A₂) + 1) * q ≤ #(fib A₁) * q := Nat.mul_le_mul_right q hgt
      nlinarith
  obtain ⟨A₀, hA₀⟩ := card_pos.mp hpos
  refine ⟨#(fib A₀), ?_⟩
  rw [← hfib_sum, sum_congr rfl fun A hA ↦ hfib_eq A hA A₀ hA₀, sum_const, smul_eq_mul]

/-- Shadow-lifting bound: the number of `(m + 1)`-subsets of `V` containing at least one `m`-set
from `Bad_m ⊆ univ.powersetCard m` satisfies
`(#Bad_ext : ℝ) * C(|V|, m) ≤ (m + 1) * (#Bad_m : ℝ) * C(|V|, m + 1)`. -/
theorem card_bad_extensions_le {m : ℕ} (Bad_m : Finset (Finset V))
    (hsub : Bad_m ⊆ (univ : Finset V).powersetCard m) :
    (#(((univ : Finset V).powersetCard (m + 1)).filter fun e ↦
        ∃ f ∈ e.powersetCard m, f ∈ Bad_m) : ℝ) * ((Fintype.card V).choose m : ℝ) ≤
      ((m + 1 : ℕ) : ℝ) * (#Bad_m : ℝ) * ((Fintype.card V).choose (m + 1) : ℝ) := by
  classical
  set Bad_ext := ((univ : Finset V).powersetCard (m + 1)).filter fun e ↦
    ∃ f ∈ e.powersetCard m, f ∈ Bad_m
  have hnat : #Bad_ext ≤ #Bad_m * (Fintype.card V - m) := by
    have hcov : Bad_ext ⊆ Bad_m.biUnion fun f ↦ (univ \ f).image fun v ↦ insert v f := by
      intro e he
      rcases mem_filter.mp he with ⟨he_pow, f, hf_pow, hfB⟩
      rcases mem_powersetCard.mp he_pow with ⟨_, hec⟩
      rcases mem_powersetCard.mp hf_pow with ⟨hfe, hfc⟩
      obtain ⟨v, hv⟩ := card_pos.mp (by rw [card_sdiff_of_subset hfe, hec, hfc]; omega)
      rcases mem_sdiff.mp hv with ⟨hve, hvf⟩
      refine mem_biUnion.mpr ⟨f, hfB, mem_image.mpr ⟨v, mem_sdiff.mpr ⟨mem_univ v, hvf⟩, ?_⟩⟩
      exact eq_of_subset_of_card_le (insert_subset hve hfe)
        (by rw [card_insert_of_notMem hvf, hfc, hec])
    calc #Bad_ext ≤ #(Bad_m.biUnion fun f ↦ (univ \ f).image fun v ↦ insert v f) :=
          card_le_card hcov
      _ ≤ ∑ f ∈ Bad_m, #((univ \ f).image fun v ↦ insert v f) := card_biUnion_le
      _ ≤ ∑ f ∈ Bad_m, #(univ \ f) := sum_le_sum fun f _ ↦ card_image_le
      _ = ∑ _f ∈ Bad_m, (Fintype.card V - m) := sum_congr rfl fun f hf ↦ by
          rw [card_sdiff_of_subset (subset_univ f), card_univ, (mem_powersetCard.mp (hsub hf)).2]
      _ = #Bad_m * (Fintype.card V - m) := by rw [sum_const, smul_eq_mul]
  have hch : (Fintype.card V - m) * (Fintype.card V).choose m =
      (m + 1) * (Fintype.card V).choose (m + 1) := by
    have h := Nat.choose_succ_right_eq (Fintype.card V) m
    linarith
  have hmul : #Bad_ext * (Fintype.card V).choose m ≤
      (m + 1) * #Bad_m * (Fintype.card V).choose (m + 1) := by
    calc #Bad_ext * (Fintype.card V).choose m
        ≤ (#Bad_m * (Fintype.card V - m)) * (Fintype.card V).choose m :=
          Nat.mul_le_mul_right _ hnat
      _ = #Bad_m * ((Fintype.card V - m) * (Fintype.card V).choose m) := by ring
      _ = #Bad_m * ((m + 1) * (Fintype.card V).choose (m + 1)) := by rw [hch]
      _ = (m + 1) * #Bad_m * (Fintype.card V).choose (m + 1) := by ring
  exact_mod_cast hmul

end BasicHelpers

/-! ### Canonical normalization, transitivity, and exact polyad gluing -/

namespace PartitePartitionFamily

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Re-indexes `P : PartitePartitionFamily k a V` to `canonVec k a` without altering any cluster,
part, or polyad. -/
@[expose] def toCanon {k : ℕ} {a : ℕ → ℕ} (P : PartitePartitionFamily k a V) :
    PartitePartitionFamily k (canonVec k a) V where
  two_le_k := P.two_le_k
  k_le_a1 := P.k_le_a1
  cluster := P.cluster
  cluster_disjoint := P.cluster_disjoint
  cluster_nonempty := P.cluster_nonempty
  cluster_cover := P.cluster_cover
  parts := P.parts
  parts_nonempty := P.parts_nonempty
  parts_disjoint := P.parts_disjoint
  parts_cover := P.parts_cover
  parts_refines := P.parts_refines
  parts_card_in_polyad j hj Phat hPhat :=
    (P.parts_card_in_polyad j hj Phat hPhat).trans
      (canonVec_of_mem a
        (mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).1; omega, (mem_Icc.mp hj).2⟩)).symm

@[simp] lemma toCanon_cluster {k : ℕ} {a : ℕ → ℕ} (P : PartitePartitionFamily k a V) :
    P.toCanon.cluster = P.cluster := rfl

@[simp] lemma toCanon_parts {k : ℕ} {a : ℕ → ℕ} (P : PartitePartitionFamily k a V) :
    P.toCanon.parts = P.parts := rfl

lemma toCanon_finpartition {k : ℕ} {a : ℕ → ℕ} (P : PartitePartitionFamily k a V) :
    P.toCanon.finpartition = P.finpartition :=
  Finpartition.ext (by simp [finpartition_parts]; rfl)

lemma toCanon_polyads {k : ℕ} {a : ℕ → ℕ} (P : PartitePartitionFamily k a V) {j : ℕ}
    (hj : j ∈ Icc 1 (k - 1)) : P.toCanon.polyads j = P.polyads j := by
  have hps : ∀ {J : Finset V}, J ∈ crossEdgesOf P.cluster (j + 1) →
      P.toCanon.polyadOfSet j J = P.polyadOfSet j J := fun {J} hJ ↦ by
    have hjk := (mem_Icc.mp hj).2
    rcases eq_or_lt_of_le (mem_Icc.mp hj).1 with rfl | hj2
    · obtain ⟨φC⟩ := P.toCanon.exists_labelling; obtain ⟨φP⟩ := P.exists_labelling
      have hJC : J ∈ crossEdgesOf P.toCanon.cluster (1 + 1) := hJ
      rw [← φC.polyadOfAddress_addressOfSet hj hJC, ← φP.polyadOfAddress_addressOfSet hj hJ,
        Labelling.polyadOfAddress_one, Labelling.polyadOfAddress_one,
        Labelling.addressOfSet_clusters, Labelling.addressOfSet_clusters]; rfl
    · rw [P.toCanon.polyadOfSet_eq_biUnion_cellOfEdge (mem_Icc.mp hj).1 hjk hJ,
        P.polyadOfSet_eq_biUnion_cellOfEdge (mem_Icc.mp hj).1 hjk hJ]
      refine biUnion_congr rfl fun I hI ↦ ?_
      have hIc := (mem_powersetCard.mp hI).2 ▸
        P.subset_mem_crossEdgesOf hJ (mem_powersetCard.mp hI).1
      have hC := P.cellOfEdge_mem (mem_Icc.mpr ⟨hj2, hjk⟩) hIc
      exact P.toCanon.cellOfEdge_eq_of_mem (mem_Icc.mpr ⟨hj2, hjk⟩) hC.1 hC.2
  ext Phat; rw [P.toCanon.mem_polyads_iff hj, P.mem_polyads_iff hj]
  exact ⟨fun ⟨J, hJ, hEq⟩ ↦ ⟨J, hJ, (hps hJ).symm.trans hEq⟩,
    fun ⟨J, hJ, hEq⟩ ↦ ⟨J, hJ, (hps hJ).trans hEq⟩⟩

lemma toCanon_isExactEquitable {k : ℕ} {a : ℕ → ℕ} {P : PartitePartitionFamily k a V} {η ε : ℝ}
    (h : P.IsExactEquitable η ε) : P.toCanon.IsExactEquitable η ε := by
  have h' := P.isExactEquitable_iff.mp h
  refine P.toCanon.isExactEquitable_iff.mpr ⟨h'.1, h'.2.1, fun j hj Phat hPhat C hC hCsub ↦ ?_⟩
  have hj1 : j - 1 ∈ Icc 1 (k - 1) :=
    mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).1; omega, by have := (mem_Icc.mp hj).2; omega⟩
  rw [canonVec_of_mem a
    (mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).1; omega, (mem_Icc.mp hj).2⟩), toCanon_finpartition]
  exact h'.2.2 j hj Phat (P.toCanon_polyads hj1 ▸ hPhat) C hC hCsub

lemma toCanon_isBounded {k t : ℕ} {a : ℕ → ℕ} {P : PartitePartitionFamily k a V}
    (h : P.IsBounded t) : P.toCanon.IsBounded t :=
  P.toCanon.isBounded_iff.mpr fun i hi ↦ by
    rw [canonVec_of_mem a hi]; exact P.isBounded_iff.mp h i hi

lemma toCanon_isCanonVec {k t : ℕ} {a : ℕ → ℕ} {P : PartitePartitionFamily k a V}
    (h : P.IsBounded t) : IsCanonVec k t (canonVec k a) := by
  refine isCanonVec_canonVec P.two_le_k fun i hi ↦ ⟨?_, P.isBounded_iff.mp h i hi⟩
  by_cases hi1 : i = 1
  · subst hi1; have := P.k_le_a1; have := P.two_le_k; omega
  · have hi2 : i ∈ Icc 2 (k - 1) := mem_Icc.mpr ⟨by have := (mem_Icc.mp hi).1; omega,
      (mem_Icc.mp hi).2⟩
    by_contra h0; push Not at h0
    have hai0 : a i = 0 := by omega
    obtain ⟨S, _, hSc⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (a 1)))) (n := i)
      (by rw [card_univ, Fintype.card_fin]; have := (mem_Icc.mp hi2).2; have := P.k_le_a1; omega)
    obtain ⟨e, he, _⟩ := P.exists_crossEdge_clusterSetOf S
    rw [hSc, ← P.parts_cover i hi2] at he; rcases mem_biUnion.mp he with ⟨C, hC, _⟩
    rcases P.parts_refines i hi2 C hC with ⟨Phat, hPhat, hCPhat⟩
    have hpos : 0 < #((P.parts i).filter fun D ↦ D ⊆ crossCliquesOf P.cluster (i - 1) i Phat) :=
      card_pos.mpr ⟨C, mem_filter.mpr ⟨hC, hCPhat⟩⟩
    rw [P.parts_card_in_polyad i hi2 Phat hPhat] at hpos; omega

lemma toCanon_refines {k : ℕ} {a aQ : ℕ → ℕ} {P : PartitePartitionFamily k a V}
    {Q : PartitePartitionFamily k aQ V} (h : P.Refines Q) : P.toCanon.Refines Q :=
  P.toCanon.refines_iff.mpr (P.refines_iff.mp h)

lemma toCanon_isPerfectlyRegular {k : ℕ} {a : ℕ → ℕ} {P : PartitePartitionFamily k a V} {ε : ℝ}
    {H : Finset (Finset V)} (h : P.IsPerfectlyRegular ε H) :
    P.toCanon.IsPerfectlyRegular ε H := by
  refine P.toCanon.isPerfectlyRegular_iff.mpr fun Phat hPhat ↦ ?_
  have hk1 : k - 1 ∈ Icc 1 (k - 1) := mem_Icc.mpr ⟨by have := P.two_le_k; omega, le_rfl⟩
  rw [toCanon_finpartition]
  exact P.isPerfectlyRegular_iff.mp h Phat (P.toCanon_polyads hk1 ▸ hPhat)

/-- Distinct polyads in `P.polyads (j - 1)` have disjoint `j`-cross-cliques. -/
lemma polyads_crossCliques_disjoint {k : ℕ} {a : ℕ → ℕ} (P : PartitePartitionFamily k a V)
    {j : ℕ} (hj : j ∈ Icc 2 k) {P₁ P₂ : Finset (Finset V)}
    (h₁ : P₁ ∈ P.polyads (j - 1)) (h₂ : P₂ ∈ P.polyads (j - 1)) (hne : P₁ ≠ P₂) :
    Disjoint (crossCliquesOf P.cluster (j - 1) j P₁)
      (crossCliquesOf P.cluster (j - 1) j P₂) := by
  have hj2 := (mem_Icc.mp hj).1; have hjk := (mem_Icc.mp hj).2
  have hj1 : j - 1 ∈ Icc 1 (k - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
  have hsub : j - 1 + 1 = j := Nat.sub_add_cancel (by omega)
  refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ hne ?_
  have h1 := P.polyadOfSet_eq_of_mem_crossCliques hj1 h₁ (by rwa [hsub])
  have h2 := P.polyadOfSet_eq_of_mem_crossCliques hj1 h₂ (by rwa [hsub])
  exact h1.symm.trans h2

/-- Transitivity of `PartitePartitionFamily.Refines`. -/
theorem Refines.trans {k : ℕ} {aP aQ aR : ℕ → ℕ}
    {P : PartitePartitionFamily k aP V} {Q : PartitePartitionFamily k aQ V}
    {R : PartitePartitionFamily k aR V} (hPQ : P.Refines Q) (hQR : Q.Refines R) :
    P.Refines R := by
  have h1 := P.refines_iff.mp hPQ
  have h2 := Q.refines_iff.mp hQR
  refine P.refines_iff.mpr ⟨fun A hA ↦ ?_, fun j hj A hA ↦ ?_⟩
  · rcases h1.1 A hA with ⟨B, hB, hAB⟩ | hAemp
    · rcases h2.1 B hB with ⟨C, hC, hBC⟩ | hBemp
      · exact Or.inl ⟨C, hC, hAB.trans hBC⟩
      · have hB0 : B = ∅ :=
          subset_empty.mp (by simpa only [sdiff_self, bot_eq_empty] using hBemp)
        exact Or.inr (by simp [subset_empty.mp (hB0 ▸ hAB)])
    · have hA0 : A = ∅ :=
        subset_empty.mp (by simpa only [sdiff_self, bot_eq_empty] using hAemp)
      exact Or.inr (by simp [hA0])
  · rcases h1.2 j hj A hA with ⟨B, hB, hAB⟩ | hAout
    · rcases h2.2 j hj B hB with ⟨C, hC, hBC⟩ | hBout
      · exact Or.inl ⟨C, hC, hAB.trans hBC⟩
      · exact Or.inr fun e he ↦
          let ⟨heQ, heR⟩ := mem_sdiff.mp (hBout (hAB he))
          mem_sdiff.mpr ⟨hPQ.crossEdgesOf_subset j heQ, heR⟩
    · exact Or.inr fun e he ↦
        let ⟨heP, heQ⟩ := mem_sdiff.mp (hAout he)
        mem_sdiff.mpr ⟨heP, fun heR ↦ heQ (hQR.crossEdgesOf_subset j heR)⟩

/-- Exact disjoint decomposition of a coarse polyad's cross-cliques into fine polyads whenever
`P'.Refines P`, together with the intersection identity `K_P(Q) ∩ K_{P'}(Qhat) = K_{P'}(Q ∩ Qhat)`
holding uniformly for all `2 ≤ j ≤ k`. -/
theorem polyad_exact_partition_of_refines {k : ℕ} {aP aP' : ℕ → ℕ}
    {P : PartitePartitionFamily k aP V} {P' : PartitePartitionFamily k aP' V}
    (href : P'.Refines P) {j : ℕ} (hj : j ∈ Icc 2 k)
    {Phat : Finset (Finset V)} (hPhat : Phat ∈ P.polyads (j - 1)) :
    let S := (P'.polyads (j - 1)).filter fun Qhat ↦
      crossCliquesOf P'.cluster (j - 1) j Qhat ⊆ crossCliquesOf P.cluster (j - 1) j Phat
    (S : Set (Finset (Finset V))).PairwiseDisjoint
      (fun Qhat ↦ crossCliquesOf P'.cluster (j - 1) j Qhat) ∧
    S.biUnion (fun Qhat ↦ crossCliquesOf P'.cluster (j - 1) j Qhat) =
      crossCliquesOf P.cluster (j - 1) j Phat ∧
    (∀ Qhat ∈ S, (crossCliquesOf P'.cluster (j - 1) j Qhat).Nonempty → Qhat ⊆ Phat) ∧
    (∀ Qhat ∈ S, ∀ Q ⊆ Phat,
      crossCliquesOf P.cluster (j - 1) j Q ∩ crossCliquesOf P'.cluster (j - 1) j Qhat =
        crossCliquesOf P'.cluster (j - 1) j (Q ∩ Qhat)) := by
  classical
  have hj2 := (mem_Icc.mp hj).1; have hjk := (mem_Icc.mp hj).2
  have hj1 : j - 1 ∈ Icc 1 (k - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
  have hjsub : j - 1 + 1 = j := Nat.sub_add_cancel (by omega)
  let φP := P.exists_labelling.some
  let φP' := P'.exists_labelling.some
  dsimp only
  set S := (P'.polyads (j - 1)).filter fun Qhat ↦
    crossCliquesOf P'.cluster (j - 1) j Qhat ⊆ crossCliquesOf P.cluster (j - 1) j Phat
  refine ⟨fun Q₁ h₁ Q₂ h₂ hne ↦ P'.polyads_crossCliques_disjoint
      (mem_Icc.mpr ⟨hj2, hjk⟩) (mem_filter.mp h₁).1 (mem_filter.mp h₂).1 hne,
    ?_, fun Qhat hQhat _ ↦ href.polyad_subset_of_crossCliques_subset hj1
      (mem_filter.mp hQhat).1 hPhat (by simpa only [hjsub] using (mem_filter.mp hQhat).2),
    fun Qhat hQhat Q _ ↦ ?_⟩
  · ext e; simp only [mem_biUnion, S, mem_filter]
    refine ⟨fun ⟨Qhat, ⟨_, hsub⟩, he⟩ ↦ hsub he, fun heKP ↦ ?_⟩
    have heP : e ∈ crossEdgesOf P.cluster j := (mem_crossCliquesOf.mp heKP).1
    have heP' : e ∈ crossEdgesOf P'.cluster j := href.crossEdgesOf_subset j heP
    have hcov' := (φP'.polyadOfAddress_crossCliques_partition hj1).1
    have heP'1 : e ∈ crossEdgesOf P'.cluster (j - 1 + 1) := by rwa [hjsub]
    rw [← hcov'] at heP'1
    rcases mem_biUnion.mp heP'1 with ⟨x, _, hex⟩
    set Qhat := φP'.polyadOfAddress (j - 1) x
    have hx_ne : x ∈ φP'.nonemptyAddresses (j - 1) (mem_Icc.mp hj1).2 :=
      (φP'.mem_nonemptyAddresses_iff_crossCliques_nonempty hj1).mpr ⟨e, hex⟩
    have hQhat_mem : Qhat ∈ P'.polyads (j - 1) :=
      mem_coe.mp ((φP'.polyadOfAddress_bijOn hj1).mapsTo (mem_coe.mpr hx_ne))
    have hex' : e ∈ crossCliquesOf P'.cluster (j - 1) j Qhat := by rwa [hjsub] at hex
    have hKQ_img : crossCliquesOf P'.cluster (j - 1) (j - 1 + 1) Qhat ∈
        (univ : Finset (AddressSpace aP' (j - 1 + 1) (j - 1))).image
          (fun z ↦ crossCliquesOf P'.cluster (j - 1) (j - 1 + 1) (φP'.polyadOfAddress (j - 1) z)) :=
      mem_image_of_mem _ (mem_univ x)
    rcases PartitePartitionFamily.Refines.polyad_crossCliques_refines P' href φP' φP hj1 _ hKQ_img
        with ⟨KP', hKP'_img, hsub'⟩ | hnoncross
    · rcases mem_image.mp hKP'_img with ⟨y, _, rfl⟩
      set Phat' := φP.polyadOfAddress (j - 1) y
      have hy_ne : y ∈ φP.nonemptyAddresses (j - 1) (mem_Icc.mp hj1).2 :=
        (φP.mem_nonemptyAddresses_iff_crossCliques_nonempty hj1).mpr ⟨e, hsub' hex⟩
      have hPhat'_mem : Phat' ∈ P.polyads (j - 1) :=
        mem_coe.mp ((φP.polyadOfAddress_bijOn hj1).mapsTo (mem_coe.mpr hy_ne))
      have heKP' : e ∈ crossCliquesOf P.cluster (j - 1) j Phat' := by
        have := hsub' hex; rwa [hjsub] at this
      have hPeq : Phat' = Phat := by_contra fun hne ↦
        Finset.disjoint_left.mp (P.polyads_crossCliques_disjoint
          (mem_Icc.mpr ⟨hj2, hjk⟩) hPhat'_mem hPhat hne) heKP' heKP
      refine ⟨Qhat, ⟨hQhat_mem, ?_⟩, hex'⟩
      rw [← hPeq]; rwa [hjsub] at hsub'
    · exfalso; exact (mem_sdiff.mp (hnoncross hex)).2 (by rwa [hjsub])
  · ext e; simp only [mem_inter, mem_crossCliquesOf]
    refine ⟨fun ⟨⟨_, hsubQ⟩, ⟨he', hsubQhat⟩⟩ ↦ ⟨he', subset_inter hsubQ hsubQhat⟩,
      fun ⟨he', hsubQQ⟩ ↦ ?_⟩
    have heQhat : e ∈ crossCliquesOf P'.cluster (j - 1) j Qhat :=
      mem_crossCliquesOf.mpr ⟨he', hsubQQ.trans inter_subset_right⟩
    have heP : e ∈ crossEdgesOf P.cluster j :=
      (mem_crossCliquesOf.mp ((mem_filter.mp hQhat).2 heQhat)).1
    exact ⟨⟨heP, hsubQQ.trans inter_subset_left⟩, ⟨he', hsubQQ.trans inter_subset_right⟩⟩

/-- **Exact-partition polyad gluing lemma**: if `P'.Refines P` and `H` is `(ε, d, 1)`-regular
(`0 ≤ d ≤ 1`) on every fine polyad `Qhat ∈ P'.polyads (j - 1)` whose cross-cliques lie in
`K_P(Phat)`, then `H` is `(δ, d, 1)`-regular on `Phat` whenever `ε * (1 + 1 / δ) ≤ δ`
(with zero dependence on the number of fine polyads!). -/
theorem isPolyadRegular_of_exact_glue {k : ℕ} {aP aP' : ℕ → ℕ}
    {P : PartitePartitionFamily k aP V} {P' : PartitePartitionFamily k aP' V}
    (href : P'.Refines P) {j : ℕ} (hj : j ∈ Icc 2 k)
    {Phat H : Finset (Finset V)} (hPhat : Phat ∈ P.polyads (j - 1))
    {ε δ d : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hglue : ε * (1 + 1 / δ) ≤ δ)
    (hreg : ∀ Qhat ∈ P'.polyads (j - 1),
      crossCliquesOf P'.cluster (j - 1) j Qhat ⊆ crossCliquesOf P.cluster (j - 1) j Phat →
      IsPolyadRegular P'.finpartition j ε d 1 H Qhat) :
    IsPolyadRegular P.finpartition j δ d 1 H Phat := by
  classical
  obtain ⟨hS_disj, hS_cov, _, hS_inter⟩ := polyad_exact_partition_of_refines href hj hPhat
  set S := (P'.polyads (j - 1)).filter fun Qhat ↦
    crossCliquesOf P'.cluster (j - 1) j Qhat ⊆ crossCliquesOf P.cluster (j - 1) j Phat
  rw [isPolyadRegular_one_iff]; intro Q hQ hKQ_pos hKQ_ge
  rw [P.polyadSupportedCliques_finpartition] at hKQ_pos hKQ_ge ⊢
  rw [P.polyadSupportedCliques_finpartition] at hKQ_ge
  set KQ := crossCliquesOf P.cluster (j - 1) j Q
  set KP := crossCliquesOf P.cluster (j - 1) j Phat
  have hKQ_sub : KQ ⊆ KP := fun e he ↦
    let ⟨he', hsub⟩ := mem_crossCliquesOf.mp he
    mem_crossCliquesOf.mpr ⟨he', hsub.trans hQ⟩
  have hKQ_part : KQ = S.biUnion fun Qhat ↦ crossCliquesOf P'.cluster (j - 1) j (Q ∩ Qhat) := by
    calc KQ = KQ ∩ KP := (inter_eq_left.mpr hKQ_sub).symm
      _ = KQ ∩ S.biUnion (fun Qhat ↦ crossCliquesOf P'.cluster (j - 1) j Qhat) := by rw [hS_cov]
      _ = S.biUnion fun Qhat ↦ KQ ∩ crossCliquesOf P'.cluster (j - 1) j Qhat := by
          ext e; simp only [mem_inter, mem_biUnion]
          exact ⟨fun ⟨he, Qhat, hQhat, heQ⟩ ↦ ⟨Qhat, hQhat, he, heQ⟩,
            fun ⟨Qhat, hQhat, he, heQ⟩ ↦ ⟨he, Qhat, hQhat, heQ⟩⟩
      _ = S.biUnion fun Qhat ↦ crossCliquesOf P'.cluster (j - 1) j (Q ∩ Qhat) :=
          biUnion_congr rfl fun Qhat hQhat ↦ hS_inter Qhat hQhat Q hQ
  have hdisj_sub : (S : Set (Finset (Finset V))).PairwiseDisjoint
      (fun Qhat ↦ crossCliquesOf P'.cluster (j - 1) j (Q ∩ Qhat)) := fun Q₁ h₁ Q₂ h₂ hne ↦
    (hS_disj h₁ h₂ hne).mono
      (by dsimp only; rw [← hS_inter Q₁ h₁ Q hQ]; exact inter_subset_right)
      (by dsimp only; rw [← hS_inter Q₂ h₂ Q hQ]; exact inter_subset_right)
  have hcard_KQ : (#KQ : ℝ) =
      ∑ Qhat ∈ S, (#(crossCliquesOf P'.cluster (j - 1) j (Q ∩ Qhat)) : ℝ) := by
    rw [hKQ_part, card_biUnion hdisj_sub, Nat.cast_sum]
  have hcard_HKQ : (#(H ∩ KQ) : ℝ) =
      ∑ Qhat ∈ S, (#(H ∩ crossCliquesOf P'.cluster (j - 1) j (Q ∩ Qhat)) : ℝ) := by
    have hbi : H ∩ KQ =
        S.biUnion fun Qhat ↦ H ∩ crossCliquesOf P'.cluster (j - 1) j (Q ∩ Qhat) := by
      rw [hKQ_part]; ext e; simp only [mem_inter, mem_biUnion]
      exact ⟨fun ⟨heH, Qhat, hQhat, heQ⟩ ↦ ⟨Qhat, hQhat, heH, heQ⟩,
        fun ⟨Qhat, hQhat, heH, heQ⟩ ↦ ⟨heH, Qhat, hQhat, heQ⟩⟩
    rw [hbi, card_biUnion fun Q₁ h₁ Q₂ h₂ hne ↦
        (hdisj_sub h₁ h₂ hne).mono inter_subset_right inter_subset_right, Nat.cast_sum]
  have hcard_KP : (#KP : ℝ) = ∑ Qhat ∈ S, (#(crossCliquesOf P'.cluster (j - 1) j Qhat) : ℝ) := by
    rw [← hS_cov, card_biUnion hS_disj, Nat.cast_sum]
  have hterm : ∀ Qhat ∈ S,
      |(#(H ∩ crossCliquesOf P'.cluster (j - 1) j (Q ∩ Qhat)) : ℝ) -
          d * (#(crossCliquesOf P'.cluster (j - 1) j (Q ∩ Qhat)) : ℝ)| ≤
        ε * (#(crossCliquesOf P'.cluster (j - 1) j (Q ∩ Qhat)) : ℝ) +
          ε * (#(crossCliquesOf P'.cluster (j - 1) j Qhat) : ℝ) := fun Qhat hQhat ↦ by
    set A := crossCliquesOf P'.cluster (j - 1) j (Q ∩ Qhat)
    set B := crossCliquesOf P'.cluster (j - 1) j Qhat
    by_cases hbig : ε * (#B : ℝ) ≤ (#A : ℝ) ∧ 0 < #A
    · have hregQ := isPolyadRegular_one_iff.mp
        (hreg Qhat (mem_filter.mp hQhat).1 (mem_filter.mp hQhat).2) (Q ∩ Qhat) inter_subset_right
        (by rw [P'.polyadSupportedCliques_finpartition]; exact hbig.2)
        (by rw [P'.polyadSupportedCliques_finpartition, P'.polyadSupportedCliques_finpartition]
            exact hbig.1)
      rw [P'.polyadSupportedCliques_finpartition] at hregQ
      have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hbig.2
      have h1 : |(#(H ∩ A) : ℝ) - d * (#A : ℝ)| ≤ ε * (#A : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hregQ hApos.le
        have hmul' : |((#(H ∩ A) : ℝ) / (#A : ℝ) - d) * (#A : ℝ)| ≤ ε * (#A : ℝ) := by
          rw [abs_mul, abs_of_pos hApos]; exact hmul
        rwa [sub_mul, div_mul_cancel₀ _ hApos.ne'] at hmul'
      have : 0 ≤ ε * (#B : ℝ) := mul_nonneg hε (Nat.cast_nonneg _)
      linarith
    · have hle_B : (#A : ℝ) ≤ ε * (#B : ℝ) := by
        by_cases h0 : #A = 0
        · rw [h0, Nat.cast_zero]; exact mul_nonneg hε (Nat.cast_nonneg _)
        · by_contra hgt; push Not at hgt
          exact hbig ⟨hgt.le, Nat.pos_of_ne_zero h0⟩
      have hHA : (#(H ∩ A) : ℝ) ≤ (#A : ℝ) := by exact_mod_cast card_le_card inter_subset_right
      have hdA : d * (#A : ℝ) ≤ (#A : ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hd1 (Nat.cast_nonneg _)
      have habs : |(#(H ∩ A) : ℝ) - d * (#A : ℝ)| ≤ (#A : ℝ) :=
        abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) #(H ∩ A)],
          by linarith [mul_nonneg hd0 (Nat.cast_nonneg (α := ℝ) #A)]⟩
      have : 0 ≤ ε * (#A : ℝ) := mul_nonneg hε (Nat.cast_nonneg _)
      linarith
  have hsum_err : |(#(H ∩ KQ) : ℝ) - d * (#KQ : ℝ)| ≤ ε * (#KQ : ℝ) + ε * (#KP : ℝ) := by
    rw [hcard_HKQ, hcard_KQ, mul_sum, ← sum_sub_distrib]
    have hcalc : |∑ Qhat ∈ S, ((#(H ∩ crossCliquesOf P'.cluster (j - 1) j (Q ∩ Qhat)) : ℝ) -
            d * (#(crossCliquesOf P'.cluster (j - 1) j (Q ∩ Qhat)) : ℝ))| ≤
        ∑ Qhat ∈ S, (ε * (#(crossCliquesOf P'.cluster (j - 1) j (Q ∩ Qhat)) : ℝ) +
            ε * (#(crossCliquesOf P'.cluster (j - 1) j Qhat) : ℝ)) :=
      (abs_sum_le_sum_abs _ S).trans (sum_le_sum hterm)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← hcard_KP] at hcalc
    exact hcalc
  have hKQposR : (0 : ℝ) < (#KQ : ℝ) := Nat.cast_pos.mpr hKQ_pos
  have hKP_le : (#KP : ℝ) ≤ (1 / δ) * (#KQ : ℝ) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]; linarith
  have herr_le : ε * (#KQ : ℝ) + ε * (#KP : ℝ) ≤ δ * (#KQ : ℝ) := calc
    ε * (#KQ : ℝ) + ε * (#KP : ℝ)
        ≤ ε * (#KQ : ℝ) + ε * ((1 / δ) * (#KQ : ℝ)) := by
          linarith [mul_le_mul_of_nonneg_left hKP_le hε]
    _ = (ε * (1 + 1 / δ)) * (#KQ : ℝ) := by ring
    _ ≤ δ * (#KQ : ℝ) := mul_le_mul_of_nonneg_right hglue hKQposR.le
  have htot := hsum_err.trans herr_le
  have hdiv : |((#(H ∩ KQ) : ℝ) - d * (#KQ : ℝ)) / (#KQ : ℝ)| ≤ δ := by
    rw [abs_div, abs_of_pos hKQposR, div_le_iff₀ hKQposR]; exact htot
  rwa [sub_div, mul_div_cancel_right₀ _ hKQposR.ne'] at hdiv

end PartitePartitionFamily

/-! ### Multi-color rebalancing and direct slicing inside a parent cell on a polyad -/

section ColorRebalancing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Surplus/deficit multi-color rebalancing on a single polyad**:
given pairwise-disjoint active colors `H b` (`b ∈ B`, `B.Nonempty`) partitioning `D ∩ K` where
each `H b` is `(δ', d_old b, 1)`-regular on `G` (`d_old b = #(H b ∩ K) / #K`), and target
densities `d_new b ≥ 0` whose sum agrees with `#(D ∩ K) / #K` up to `η_sum`, returns
pairwise-disjoint `G_loc : Fin s → Finset (Finset V)` partitioning `D ∩ K` (supported on `B`)
such that every `b ∈ B` is `((9 * #B + 3) * δ' + 3 * η_sum, d_new b, 1)`-regular on `G`, with
total edit distance `≤ (∑ b ∈ B, |d_new b - d_old b| + 6 * #B * δ' + 2 * η_sum) * #K`. -/
theorem exists_polyad_color_rebalance {s : ℕ} {P₁ : Finpartition (univ : Finset V)} {j : ℕ}
    {G D : Finset (Finset V)} {H : Fin s → Finset (Finset V)} {B : Finset (Fin s)}
    {δ' η_sum : ℝ} {d_new : Fin s → ℝ}
    (hBne : B.Nonempty)
    (hdisjH : (B : Set (Fin s)).PairwiseDisjoint H)
    (hcovH : B.biUnion (fun b ↦ H b ∩ polyadSupportedCliques P₁ j G) =
      D ∩ polyadSupportedCliques P₁ j G)
    (hKpos : 0 < #(polyadSupportedCliques P₁ j G))
    (hδ'0 : 0 < δ') (hη0 : 0 ≤ η_sum)
    (hε_tot : 3 * (#B : ℝ) * δ' + η_sum ≤ 1)
    (hregH : ∀ b ∈ B, IsPolyadRegular P₁ j δ'
      ((#(H b ∩ polyadSupportedCliques P₁ j G) : ℝ) / (#(polyadSupportedCliques P₁ j G) : ℝ))
      1 (H b) G)
    (hd_new0 : ∀ b ∈ B, 0 ≤ d_new b)
    (hsum_close : |(#(D ∩ polyadSupportedCliques P₁ j G) : ℝ) /
        (#(polyadSupportedCliques P₁ j G) : ℝ) - ∑ b ∈ B, d_new b| ≤ η_sum)
    (hcard : (1 : ℝ) + ((#B + 2 : ℕ) : ℝ) + (#G : ℝ) <
      (3 / 2 : ℝ) * δ' ^ 3 * (#(polyadSupportedCliques P₁ j G) : ℝ)) :
    ∃ G_loc : Fin s → Finset (Finset V),
      (Pairwise fun a b ↦ Disjoint (G_loc a) (G_loc b)) ∧
      B.biUnion G_loc = D ∩ polyadSupportedCliques P₁ j G ∧
      (∀ b, b ∉ B → G_loc b = ∅) ∧
      (∀ b ∈ B, IsPolyadRegular P₁ j ((9 * (#B : ℝ) + 3) * δ' + 3 * η_sum)
        (d_new b) 1 (G_loc b) G) ∧
      (∑ b ∈ B, (#(G_loc b ∆ (H b ∩ polyadSupportedCliques P₁ j G)) : ℝ)) ≤
        ((∑ b ∈ B, |d_new b -
            (#(H b ∩ polyadSupportedCliques P₁ j G) : ℝ) /
              (#(polyadSupportedCliques P₁ j G) : ℝ)|) +
          6 * (#B : ℝ) * δ' + 2 * η_sum) * (#(polyadSupportedCliques P₁ j G) : ℝ) := by
  classical
  set K := polyadSupportedCliques P₁ j G
  set d_old : Fin s → ℝ := fun b ↦ (#(H b ∩ K) : ℝ) / (#K : ℝ)
  set ε_R : ℝ := 3 * (#B : ℝ) * δ' + η_sum
  have hB1 : (1 : ℝ) ≤ (#B : ℝ) := by exact_mod_cast card_pos.mpr hBne
  have hδ'1 : δ' ≤ 1 := by nlinarith
  have hεR_pos : 0 < ε_R := by positivity
  have hδ'_le_εR : δ' ≤ ε_R := by simp only [ε_R]; nlinarith
  have hd_old0 : ∀ b, 0 ≤ d_old b := fun _ ↦ by positivity
  have hsum_old : ∑ b ∈ B, d_old b = (#(D ∩ K) : ℝ) / (#K : ℝ) := by
    simp only [d_old, ← sum_div, ← Nat.cast_sum]
    rw [← card_biUnion (fun a ha b hb hne ↦ (hdisjH ha hb hne).mono inter_subset_left
      inter_subset_left), hcovH]
  set B_pos := B.filter fun b ↦ d_new b < d_old b
  set B_neg := B.filter fun b ↦ ¬ (d_new b < d_old b)
  set S_pos : ℝ := ∑ b ∈ B_pos, (d_old b - d_new b)
  set S_neg : ℝ := ∑ b ∈ B_neg, (d_new b - d_old b)
  have hS_pos0 : 0 ≤ S_pos := sum_nonneg fun b hb ↦ by linarith [(mem_filter.mp hb).2]
  have hS_neg0 : 0 ≤ S_neg := sum_nonneg fun b hb ↦ by
    have := (mem_filter.mp hb).2; push Not at this; linarith
  have hS_diff : S_pos - S_neg = (∑ b ∈ B, d_old b) - ∑ b ∈ B, d_new b := by
    have hpart := (sum_filter_add_sum_filter_not B (fun b ↦ d_new b < d_old b)
      (fun b ↦ d_old b - d_new b)).symm
    rw [sum_sub_distrib] at hpart
    have hneg_eq : ∑ b ∈ B_neg, (d_old b - d_new b) = -S_neg := by
      simp only [S_neg, ← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hS_sum : S_pos + S_neg = ∑ b ∈ B, |d_new b - d_old b| := by
    rw [← sum_filter_add_sum_filter_not B (fun b ↦ d_new b < d_old b)]
    congr 1
    · exact sum_congr rfl fun b hb ↦ by
        rw [abs_of_neg (by linarith [(mem_filter.mp hb).2])]; ring
    · exact sum_congr rfl fun b hb ↦ by
        have := (mem_filter.mp hb).2; push Not at this; rw [abs_of_nonneg (by linarith)]
  have hS_close : |S_pos - S_neg| ≤ η_sum := by rwa [hS_diff, hsum_old]
  have hslice_pos : ∀ b ∈ B_pos, ∃ (keep give : Finset (Finset V)),
      Disjoint keep give ∧ keep ∪ give = H b ∩ K ∧
      IsPolyadRegular P₁ j (3 * δ') (d_new b) 1 keep G ∧
      IsPolyadRegular P₁ j (3 * δ') (d_old b - d_new b) 1 give G := fun b hb ↦ by
    have hbB := (mem_filter.mp hb).1; have hlt := (mem_filter.mp hb).2
    have hd_pos : 0 < d_old b := lt_of_le_of_lt (hd_new0 b hbB) hlt
    let w : Fin 2 → ℝ := fun i ↦ if i = 0 then d_new b / d_old b else 1 - d_new b / d_old b
    have hw0 : ∀ i, 0 ≤ w i := fun i ↦ by
      fin_cases i
      · exact div_nonneg (hd_new0 b hbB) hd_pos.le
      · simp only [Fin.mk_one, w, one_ne_zero, ↓reduceIte, sub_nonneg, div_le_one hd_pos]
        exact hlt.le
    have hw1 : (∑ i : Fin 2, w i) = 1 := by simp [Fin.sum_univ_two, w]
    have hcard2 : (1 : ℝ) + (2 : ℝ) + (#G : ℝ) < (3 / 2 : ℝ) * δ' ^ 3 * (#K : ℝ) := by
      have : (2 : ℝ) ≤ ((#B + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ #B + 2)
      linarith
    obtain ⟨sp, hdisj, hcov, hreg, _⟩ := exists_polyad_weighted_slicing (hregH b hbB) hδ'0 hδ'1
      hw0 hw1 hcard2
    have hcov01 : sp 0 ∪ sp 1 = H b ∩ K := by
      rw [← hcov]; ext e; simp [Fin.exists_fin_two]
    refine ⟨sp 0, sp 1, hdisj (by decide), hcov01, ?_, ?_⟩
    · have h0 := hreg 0
      rwa [show w 0 * d_old b = d_new b by simp [w, div_mul_cancel₀ _ hd_pos.ne']] at h0
    · have h1 := hreg 1
      rwa [show w 1 * d_old b = d_old b - d_new b by
        simp [w, sub_mul, div_mul_cancel₀ _ hd_pos.ne']] at h1
  let keep_of (b : Fin s) : Finset (Finset V) :=
    if h : b ∈ B_pos then (hslice_pos b h).choose else H b ∩ K
  let give_of (b : Fin s) : Finset (Finset V) :=
    if h : b ∈ B_pos then (hslice_pos b h).choose_spec.choose else ∅
  have hpos_spec : ∀ b (hb : b ∈ B_pos),
      Disjoint (keep_of b) (give_of b) ∧ keep_of b ∪ give_of b = H b ∩ K ∧
      IsPolyadRegular P₁ j (3 * δ') (d_new b) 1 (keep_of b) G ∧
      IsPolyadRegular P₁ j (3 * δ') (d_old b - d_new b) 1 (give_of b) G := fun b hb ↦ by
    simpa only [keep_of, give_of, hb, ↓reduceDIte] using (hslice_pos b hb).choose_spec.choose_spec
  have hkeep_sub : ∀ b ∈ B, keep_of b ⊆ H b ∩ K := fun b _ ↦ by
    by_cases h : b ∈ B_pos
    · exact subset_union_left.trans (hpos_spec b h).2.1.subset
    · simp [keep_of, h]
  have hgive_sub : ∀ b ∈ B_pos, give_of b ⊆ H b ∩ K := fun b hb ↦
    subset_union_right.trans (hpos_spec b hb).2.1.subset
  set R : Finset (Finset V) := B_pos.biUnion give_of
  have hR_sub_K : R ⊆ K :=
    biUnion_subset.mpr fun b hb ↦ (hgive_sub b hb).trans inter_subset_right
  have hR_disj_keep : ∀ b ∈ B, Disjoint R (keep_of b) := fun b hb ↦
    Finset.disjoint_left.mpr fun e heR heK ↦ by
      rcases mem_biUnion.mp heR with ⟨a, ha, hea⟩
      by_cases hab : a = b
      · subst hab; exact Finset.disjoint_left.mp (hpos_spec a ha).1 heK hea
      · exact Finset.disjoint_left.mp (hdisjH (mem_filter.mp ha).1 hb hab)
          (mem_inter.mp (hgive_sub a ha hea)).1 (mem_inter.mp (hkeep_sub b hb heK)).1
  have hdisj_give : (B_pos : Set (Fin s)).PairwiseDisjoint give_of := fun a ha b hb hne ↦
    (hdisjH (mem_filter.mp ha).1 (mem_filter.mp hb).1 hne).mono
      ((hgive_sub a ha).trans inter_subset_left) ((hgive_sub b hb).trans inter_subset_left)
  have hreg_R_pos : IsPolyadRegular P₁ j (3 * (#B_pos : ℝ) * δ') S_pos 1 R G := by
    have hbi := isPolyadRegular_biUnion_sum hdisj_give (fun _ _ ↦ by positivity)
      (fun b hb ↦ (hpos_spec b hb).2.2.2)
    rw [sum_const, nsmul_eq_mul] at hbi
    exact hbi.mono_delta (by ring_nf; exact le_rfl)
  have hBp_le : (#B_pos : ℝ) ≤ (#B : ℝ) := by exact_mod_cast card_le_card (filter_subset _ _)
  have hreg_R : IsPolyadRegular P₁ j ε_R S_neg 1 R G :=
    (hreg_R_pos.density_shift hη0 hS_close).mono_delta (by simp only [ε_R]; nlinarith)
  have hR_card : (#R : ℝ) ≤ (S_pos + 3 * (#B : ℝ) * δ') * (#K : ℝ) := by
    have hεp1 : 3 * (#B_pos : ℝ) * δ' ≤ 1 := by simp only [ε_R] at hε_tot; nlinarith
    have habs := hreg_R_pos.abs_density_sub_le (card_pos.mp hKpos) hεp1
    rw [inter_eq_left.mpr hR_sub_K] at habs
    have hKposR : (0 : ℝ) < (#K : ℝ) := Nat.cast_pos.mpr hKpos
    have hhi := (abs_le.mp habs).2; rw [sub_le_iff_le_add, div_le_iff₀ hKposR] at hhi
    have hBmul : 3 * (#B_pos : ℝ) * δ' ≤ 3 * (#B : ℝ) * δ' := by nlinarith
    nlinarith
  have h2R_le : 2 * (#R : ℝ) ≤
      ((∑ b ∈ B, |d_new b - d_old b|) + 6 * (#B : ℝ) * δ' + η_sum) * (#K : ℝ) := by
    have h2S : 2 * S_pos ≤ (∑ b ∈ B, |d_new b - d_old b|) + η_sum := by
      have := (abs_le.mp hS_close).2; linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) #K]
  have htake_full : ∃ take : Fin s → Finset (Finset V),
      (B : Set (Fin s)).PairwiseDisjoint take ∧ B.biUnion take = R ∧
      (∀ b ∈ B, IsPolyadRegular P₁ j (3 * ε_R)
        (if b ∈ B_neg then d_new b - d_old b else 0) 1 (take b) G) := by
    by_cases hSn : S_neg = 0
    · obtain ⟨b₀, hb₀⟩ := hBne
      refine ⟨fun b ↦ if b = b₀ then R else ∅,
        fun a _ b _ hne ↦ by dsimp only [Function.onFun]; split_ifs <;> simp_all,
        by ext e; simp only [mem_biUnion]; exact ⟨fun ⟨a, _, ha⟩ ↦ by split_ifs at ha <;> simp_all,
            fun he ↦ ⟨b₀, hb₀, by simp [he]⟩⟩,
        fun b _ ↦ ?_⟩
      have hd_eq : ∀ c ∈ B_neg, d_new c - d_old c = 0 := fun c hc ↦
        (sum_eq_zero_iff_of_nonneg fun x hx ↦ by
          have := (mem_filter.mp hx).2; push Not at this; linarith).mp hSn c hc
      have htar0 : (if b ∈ B_neg then d_new b - d_old b else 0) = 0 := by
        by_cases h : b ∈ B_neg <;> simp [h, hd_eq]
      dsimp only; rw [htar0]; split_ifs
      · exact (hSn ▸ hreg_R).mono_delta (by linarith)
      · exact isPolyadRegular_empty_zero (by positivity) G
    · have hSn_pos : 0 < S_neg := lt_of_le_of_ne hS_neg0 (Ne.symm hSn)
      let eN : Fin #B_neg ≃ B_neg := (Finset.equivFin B_neg).symm
      let w : Fin #B_neg → ℝ := fun i ↦ (d_new (eN i).1 - d_old (eN i).1) / S_neg
      have hw0 : ∀ i, 0 ≤ w i := fun i ↦
        div_nonneg (by have := (mem_filter.mp (eN i).2).2; push Not at this; linarith) hSn_pos.le
      have hw1 : (∑ i : Fin #B_neg, w i) = 1 := by
        simp only [w, ← sum_div]
        have hsum_e : ∑ i : Fin #B_neg, (d_new (eN i).1 - d_old (eN i).1) = S_neg :=
          (Equiv.sum_comp eN (fun x : B_neg ↦ d_new x.1 - d_old x.1)).trans
            (sum_coe_sort B_neg fun x ↦ d_new x - d_old x)
        rw [hsum_e, div_self hSn_pos.ne']
      have hcard_N : (1 : ℝ) + (#B_neg : ℝ) + (#G : ℝ) < (3 / 2 : ℝ) * ε_R ^ 3 * (#K : ℝ) := by
        have h1 : (#B_neg : ℝ) ≤ ((#B + 2 : ℕ) : ℝ) := by
          exact_mod_cast (card_le_card (filter_subset _ _)).trans (by omega : #B ≤ #B + 2)
        have h2 : δ' ^ 3 ≤ ε_R ^ 3 := pow_le_pow_left₀ hδ'0.le hδ'_le_εR 3
        have h3 : (3 / 2 : ℝ) * δ' ^ 3 * (#K : ℝ) ≤ (3 / 2 : ℝ) * ε_R ^ 3 * (#K : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num))
            (Nat.cast_nonneg _)
        linarith
      obtain ⟨sp, hsp_disj, hsp_cov, hsp_reg, _⟩ :=
        exists_polyad_weighted_slicing hreg_R hεR_pos hε_tot hw0 hw1 hcard_N
      have hsp_cov' : univ.biUnion sp = R := hsp_cov.trans (inter_eq_left.mpr hR_sub_K)
      let take : Fin s → Finset (Finset V) := fun b ↦
        if h : b ∈ B_neg then sp (eN.symm ⟨b, h⟩) else ∅
      refine ⟨take, fun a _ b _ hne ↦ by
          dsimp only [Function.onFun, take]; split_ifs with ha hb
          · exact hsp_disj fun h ↦ hne (congrArg Subtype.val (eN.symm.injective h))
          · exact disjoint_empty_right _
          · exact disjoint_empty_left _
          · exact disjoint_empty_right _,
        by
          rw [← hsp_cov']; ext e; simp only [mem_biUnion, mem_univ, true_and, take]
          refine ⟨fun ⟨b, _, he⟩ ↦ ?_, fun ⟨i, hei⟩ ↦ ⟨(eN i).1, (mem_filter.mp (eN i).2).1, ?_⟩⟩
          · by_cases hb : b ∈ B_neg
            · rw [dite_eq_left hb] at he; exact ⟨eN.symm ⟨b, hb⟩, he⟩
            · rw [dite_eq_right hb] at he; exact absurd he (notMem_empty e)
          · simp only [(eN i).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]; exact hei,
        fun b _ ↦ by
          by_cases hb : b ∈ B_neg
          · simp only [take, hb, ↓reduceDIte, ↓reduceIte]
            have hr := hsp_reg (eN.symm ⟨b, hb⟩)
            have hwmul : w (eN.symm ⟨b, hb⟩) * S_neg = d_new b - d_old b := by
              simp only [w, Equiv.apply_symm_apply, div_mul_cancel₀ _ hSn_pos.ne']
            rwa [hwmul] at hr
          · simp only [take, hb, ↓reduceDIte, ↓reduceIte]
            exact isPolyadRegular_empty_zero (mul_nonneg (by norm_num) hεR_pos.le) G⟩
  obtain ⟨take, htake_disj, htake_cov, htake_reg⟩ := htake_full
  have htake_sub_R : ∀ b ∈ B, take b ⊆ R := fun b hb ↦ htake_cov ▸ subset_biUnion_of_mem take hb
  let G_loc : Fin s → Finset (Finset V) := fun b ↦ if b ∈ B then keep_of b ∪ take b else ∅
  refine ⟨G_loc, ?_, ?_, fun b hb ↦ by simp [G_loc, hb], ?_, ?_⟩
  · intro a b hab; simp only [G_loc]; split_ifs with ha hb
    · exact disjoint_union_left.mpr
        ⟨disjoint_union_right.mpr ⟨(hdisjH ha hb hab).mono
            ((hkeep_sub a ha).trans inter_subset_left) ((hkeep_sub b hb).trans inter_subset_left),
          (hR_disj_keep a ha).symm.mono_right (htake_sub_R b hb)⟩,
        disjoint_union_right.mpr ⟨(hR_disj_keep b hb).mono_left (htake_sub_R a ha),
          htake_disj ha hb hab⟩⟩
    · exact disjoint_empty_right _
    · exact disjoint_empty_left _
    · exact disjoint_empty_right _
  · rw [← hcovH]; ext e; simp only [mem_biUnion, G_loc]
    refine ⟨fun ⟨b, hb, he⟩ ↦ ?_, fun ⟨b, hb, he⟩ ↦ ?_⟩
    · simp only [hb, ↓reduceIte, mem_union] at he
      rcases he with hek | het
      · exact ⟨b, hb, hkeep_sub b hb hek⟩
      · rcases mem_biUnion.mp (htake_sub_R b hb het) with ⟨a, ha, hea⟩
        exact ⟨a, (mem_filter.mp ha).1, hgive_sub a ha hea⟩
    · by_cases hbp : b ∈ B_pos
      · rcases mem_union.mp ((hpos_spec b hbp).2.1.symm ▸ he) with hek | heg
        · exact ⟨b, hb, by simp [hb, hek]⟩
        · have heR : e ∈ R := mem_biUnion.mpr ⟨b, hbp, heg⟩
          rcases mem_biUnion.mp (htake_cov.symm ▸ heR) with ⟨c, hc, hec⟩
          exact ⟨c, hc, by simp [hc, hec]⟩
      · exact ⟨b, hb, by simp [hb, keep_of, hbp, he]⟩
  · intro b hb; simp only [G_loc, hb, ↓reduceIte]
    have hdisj_kt : Disjoint (keep_of b) (take b) :=
      (hR_disj_keep b hb).symm.mono_right (htake_sub_R b hb)
    have hpair_bi := isPolyadRegular_biUnion_sum (s := ({0, 1} : Finset (Fin 2)))
      (H := fun i : Fin 2 ↦ if i = 0 then keep_of b else take b)
      (δ := fun i : Fin 2 ↦ if i = 0 then 3 * δ' else 3 * ε_R)
      (d := fun i : Fin 2 ↦ if i = 0 then (if b ∈ B_pos then d_new b else d_old b)
        else (if b ∈ B_neg then d_new b - d_old b else 0))
      (by
        intro i _ j _ hne; dsimp only [Function.onFun]
        fin_cases i <;> fin_cases j
        · exact absurd rfl hne
        · simpa using hdisj_kt
        · simpa using hdisj_kt.symm
        · exact absurd rfl hne)
      (by intro i _; fin_cases i <;> positivity)
      (by
        intro i _; fin_cases i
        · simp only [Fin.zero_eta, ↓reduceIte]
          by_cases hbp : b ∈ B_pos
          · simp only [hbp, ↓reduceIte]; exact (hpos_spec b hbp).2.2.1
          · simp only [hbp, keep_of, ↓reduceDIte, ↓reduceIte]
            exact ((isPolyadRegular_congr_inter (by simp [K])).mpr
              (hregH b hb)).mono_delta (by linarith)
        · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]; exact htake_reg b hb)
    have hbi_eq : ({0, 1} : Finset (Fin 2)).biUnion (fun i ↦ if i = 0 then keep_of b else take b) =
        keep_of b ∪ take b := by ext e; simp
    have hd_sum : (∑ i ∈ ({0, 1} : Finset (Fin 2)),
        if i = 0 then (if b ∈ B_pos then d_new b else d_old b)
        else (if b ∈ B_neg then d_new b - d_old b else 0)) = d_new b := by
      simp only [sum_pair (by decide : (0 : Fin 2) ≠ 1), ↓reduceIte, one_ne_zero]
      by_cases hlt : d_new b < d_old b
      · simp [B_pos, B_neg, hb, hlt]
      · have hle : d_old b ≤ d_new b := le_of_not_gt hlt
        simp [B_pos, B_neg, hb, hlt, hle]
    have hδ_sum : (∑ i ∈ ({0, 1} : Finset (Fin 2)),
        if i = 0 then 3 * δ' else 3 * ε_R) ≤ (9 * (#B : ℝ) + 3) * δ' + 3 * η_sum := by
      simp only [sum_pair (by decide : (0 : Fin 2) ≠ 1), ↓reduceIte, one_ne_zero, ε_R]
      linarith
    rw [hbi_eq, hd_sum] at hpair_bi
    exact hpair_bi.mono_delta hδ_sum
  · have hsymm_sub : ∀ b ∈ B,
        G_loc b ∆ (H b ∩ K) ⊆ give_of b ∪ take b := fun b hb e he ↦ by
      simp only [G_loc, hb, ↓reduceIte, mem_symmDiff, mem_union] at he ⊢
      rcases he with ⟨hek | het, hnotH⟩ | ⟨heH, hnotG⟩
      · exact absurd (hkeep_sub b hb hek) hnotH
      · exact Or.inr het
      · by_cases hbp : b ∈ B_pos
        · rcases mem_union.mp ((hpos_spec b hbp).2.1.symm ▸ heH) with hek | heg
          · exact absurd (Or.inl hek) hnotG
          · exact Or.inl heg
        · exact absurd (Or.inl (by simpa [keep_of, hbp] using heH)) hnotG
    have hsum_symm : (∑ b ∈ B, (#(G_loc b ∆ (H b ∩ K)) : ℝ)) ≤ 2 * (#R : ℝ) := by
      have h1 : ∑ b ∈ B, #(G_loc b ∆ (H b ∩ K)) ≤ ∑ b ∈ B, (#(give_of b) + #(take b)) :=
        sum_le_sum fun b hb ↦ (card_le_card (hsymm_sub b hb)).trans (card_union_le _ _)
      have h2 : ∑ b ∈ B, #(give_of b) = #R := by
        rw [← sum_filter_add_sum_filter_not B (fun b ↦ d_new b < d_old b)]
        have hzero : ∑ b ∈ B_neg, #(give_of b) = 0 := sum_eq_zero fun b hb ↦ by
          have : b ∉ B_pos := fun h ↦ (mem_filter.mp hb).2 (mem_filter.mp h).2
          simp [give_of, this]
        rw [hzero, add_zero, ← card_biUnion hdisj_give]
      have h3 : ∑ b ∈ B, #(take b) = #R := by rw [← card_biUnion htake_disj, htake_cov]
      have hnat : ∑ b ∈ B, #(G_loc b ∆ (H b ∩ K)) ≤ 2 * #R := by
        rw [sum_add_distrib, h2, h3] at h1; omega
      exact_mod_cast hnat
    have : 0 ≤ η_sum * (#K : ℝ) := mul_nonneg hη0 (Nat.cast_nonneg _)
    linarith

/-- **Direct slicing of a regular parent cell into target densities**: used on `P'`-irregular
polyads `Qhat` where `D` is still `(ε_D, d_D, 1)`-regular (`D ∈ Q.parts k` or the non-crossing
complement), yielding pairwise-disjoint `G_loc` partitioning `D ∩ K` with every `b ∈ B` being
`(3 * (ε_D + η_sum), d_new b, 1)`-regular on `G`. -/
theorem exists_polyad_color_direct_slice {s : ℕ} {P₁ : Finpartition (univ : Finset V)} {j : ℕ}
    {G D : Finset (Finset V)} {B : Finset (Fin s)}
    {ε_D d_D η_sum : ℝ} {d_new : Fin s → ℝ}
    (hBne : B.Nonempty)
    (hregD : IsPolyadRegular P₁ j ε_D d_D 1 D G)
    (hεD : 0 < ε_D) (hη0 : 0 ≤ η_sum) (hε_tot : ε_D + η_sum ≤ 1)
    (hd_new0 : ∀ b ∈ B, 0 ≤ d_new b)
    (hsum_close : |d_D - ∑ b ∈ B, d_new b| ≤ η_sum)
    (hcard : (1 : ℝ) + (#B : ℝ) + (#G : ℝ) <
      (3 / 2 : ℝ) * (ε_D + η_sum) ^ 3 * (#(polyadSupportedCliques P₁ j G) : ℝ)) :
    ∃ G_loc : Fin s → Finset (Finset V),
      (Pairwise fun a b ↦ Disjoint (G_loc a) (G_loc b)) ∧
      B.biUnion G_loc = D ∩ polyadSupportedCliques P₁ j G ∧
      (∀ b, b ∉ B → G_loc b = ∅) ∧
      (∀ b ∈ B, IsPolyadRegular P₁ j (3 * (ε_D + η_sum)) (d_new b) 1 (G_loc b) G) := by
  classical
  set K := polyadSupportedCliques P₁ j G
  set S : ℝ := ∑ b ∈ B, d_new b
  have hS0 : 0 ≤ S := sum_nonneg hd_new0
  have hregD' : IsPolyadRegular P₁ j (ε_D + η_sum) S 1 D G :=
    hregD.density_shift hη0 hsum_close
  by_cases hSz : S = 0
  · obtain ⟨b₀, hb₀⟩ := hBne
    have hdb0 : ∀ b ∈ B, d_new b = 0 := fun b hb ↦
      (sum_eq_zero_iff_of_nonneg hd_new0).mp hSz b hb
    refine ⟨fun b ↦ if b = b₀ then D ∩ K else ∅,
      fun a b hne ↦ by dsimp only; split_ifs <;> simp_all,
      by ext e; simp only [mem_biUnion]; exact ⟨fun ⟨a, _, ha⟩ ↦ by split_ifs at ha <;> simp_all,
          fun he ↦ ⟨b₀, hb₀, by simp [he]⟩⟩,
      fun b hb ↦ by dsimp only; exact ite_eq_right fun h ↦ absurd (h ▸ hb₀) hb,
      fun b hb ↦ by
        dsimp only; rw [hdb0 b hb]; split_ifs
        · exact ((isPolyadRegular_congr_inter (by simp [K])).mpr (hSz ▸ hregD')).mono_delta
            (by linarith)
        · exact isPolyadRegular_empty_zero (by positivity) G⟩
  · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hSz)
    let eB : Fin #B ≃ B := (Finset.equivFin B).symm
    let w : Fin #B → ℝ := fun i ↦ d_new (eB i).1 / S
    have hw0 : ∀ i, 0 ≤ w i := fun i ↦ div_nonneg (hd_new0 _ (eB i).2) hSpos.le
    have hw1 : (∑ i : Fin #B, w i) = 1 := by
      simp only [w, ← sum_div]
      have hsum_e : ∑ i : Fin #B, d_new (eB i).1 = S :=
        (Equiv.sum_comp eB (fun x : B ↦ d_new x.1)).trans (sum_coe_sort B d_new)
      rw [hsum_e, div_self hSpos.ne']
    obtain ⟨sp, hsp_disj, hsp_cov, hsp_reg, _⟩ :=
      exists_polyad_weighted_slicing hregD' (by linarith) hε_tot hw0 hw1 hcard
    let G_loc : Fin s → Finset (Finset V) := fun b ↦ if h : b ∈ B then sp (eB.symm ⟨b, h⟩) else ∅
    refine ⟨G_loc, fun a b hne ↦ by
        simp only [G_loc]; split_ifs with ha hb
        · exact hsp_disj fun h ↦ hne (congrArg Subtype.val (eB.symm.injective h))
        · exact disjoint_empty_right _
        · exact disjoint_empty_left _
        · exact disjoint_empty_right _,
      by
        rw [← hsp_cov]; ext e; simp only [mem_biUnion, mem_univ, true_and, G_loc]
        refine ⟨fun ⟨b, hb, he⟩ ↦ ⟨eB.symm ⟨b, hb⟩, by simpa [hb] using he⟩,
          fun ⟨i, hei⟩ ↦ ⟨(eB i).1, (eB i).2, by simp [(eB i).2, hei]⟩⟩,
      fun b hb ↦ by simp [G_loc, hb],
      fun b hb ↦ by
        simp only [G_loc, hb, ↓reduceDIte]
        have hr := hsp_reg (eB.symm ⟨b, hb⟩)
        rwa [show w (eB.symm ⟨b, hb⟩) * S = d_new b by simp [w, div_mul_cancel₀ _ hSpos.ne']] at hr⟩

end ColorRebalancing

end TauCeti
