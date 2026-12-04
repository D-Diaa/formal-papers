/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.GradedAlgebra.Subalgebra

import Mathlib.FieldTheory.Galois.IsGaloisGroup
import TauCeti.RingTheory.GradedAlgebra.AlgebraicIndependent
import TauCeti.RingTheory.GradedAlgebra.HilbertSeries
import TauCeti.RingTheory.GradedAlgebra.Nakayama
import TauCeti.RingTheory.Ideal.Cotangent.Span

/-!
# Minimal Homogeneous Generating Sets and Graded Invariant Subalgebras

This module develops basic structural results for $\mathbb{N}$-graded algebras over a field
and their invariant subalgebras under group actions:

1. **Decomposable elements and minimal homogeneous generating sets** (`GradedAlgebra`):
   an element of an $\mathbb{N}$-graded $k$-algebra $R = \bigoplus_{n \in \mathbb{N}} \mathcal{R}_n$
   is *decomposable* (`GradedAlgebra.IsDecomposable`) if it lies in the square $R_+^2$ of the
   irrelevant ideal $R_+ = \bigoplus_{n > 0} \mathcal{R}_n$. When $R$ is connected
   ($\mathcal{R}_0 = k$), every element of a minimal homogeneous $k$-algebra generating set
   (`GradedAlgebra.IsMinimalHomogGenSet`) has positive degree and is indecomposable, and minimal
   homogeneous generating sets are characterized by their images forming a $k$-basis of the
   cotangent space $R_+ / R_+^2$
   (`GradedAlgebra.isMinimalHomogGenSet_iff_linearIndependent_span_toCotangent`).
2. **Indecomposable quotients and degree-multiplicity invariance** (`GradedAlgebra`):
   for $n > 0$, the degree-$n$ indecomposable quotient
   `GradedAlgebra.indecomposableQuotient` $\mathcal{R}_n / (R_+^2 \cap \mathcal{R}_n)$ embeds
   $k$-linearly into $R_+ / R_+^2$ (`GradedAlgebra.indecomposableQuotientToCotangent`), so its
   $k$-dimension equals the number of degree-$n$ elements in any finite minimal homogeneous
   generating set (`GradedAlgebra.finrank_indecomposableQuotient_eq_card`,
   `GradedAlgebra.card_filter_mem_grade_eq_of_isMinimalHomogGenSet`).
3. **Graded invariant subalgebras and fraction-field extensions** (`FixedPoints`):
   for a degree-preserving action of a group $G$ on an $\mathbb{N}$-graded $k$-algebra $S$, the
   invariant subalgebra $S^G$ is homogeneous (`FixedPoints.subalgebra_isHomogeneous`), inherits a
   natural $\mathbb{N}$-grading (`FixedPoints.gradedAlgebra`), and remains connected when $S$ is
   connected (`FixedPoints.connected`). When $S$ is a domain and $G$ acts faithfully and
   finitely, $[\mathrm{Frac}(S) : \mathrm{Frac}(S^G)] = |G|$
   (`FixedPoints.finrank_fractionRing_eq_card`), and any integrally closed subalgebra
   $A \subseteq S^G$ with $S$ integral over $A$ and
   $0 < [\mathrm{Frac}(S) : \mathrm{Frac}(A)] \le |G|$ equals $S^G$
   (`FixedPoints.subalgebra_eq_of_isIntegrallyClosed_of_finrank_le`).

## Main declarations

* `GradedAlgebra.IsDecomposable`, `GradedAlgebra.isDecomposable_iff`,
  `GradedAlgebra.IsMinimalHomogGenSet`, `GradedAlgebra.isMinimalHomogGenSet_iff`,
  `GradedAlgebra.indecomposableQuotient`.
* `GradedAlgebra.exists_pos_mem_of_mem_isMinimalHomogGenSet`,
  `GradedAlgebra.mem_irrelevant_sq_of_degree_not_mem`,
  `GradedAlgebra.not_mem_irrelevant_sq_of_mem_isMinimalHomogGenSet`,
  `GradedAlgebra.not_mem_isMinimalHomogGenSet_of_isDecomposable`,
  `GradedAlgebra.isMinimalHomogGenSet_iff_linearIndependent_span_toCotangent`.
* `GradedAlgebra.indecomposableQuotientToCotangent`,
  `GradedAlgebra.indecomposableQuotientToCotangent_mk`,
  `GradedAlgebra.injective_indecomposableQuotientToCotangent`,
  `GradedAlgebra.finrank_indecomposableQuotient_eq_card`,
  `GradedAlgebra.card_filter_mem_grade_eq_of_isMinimalHomogGenSet`.
* `FixedPoints.subalgebra_isHomogeneous`, `FixedPoints.gradedAlgebra`,
  `FixedPoints.connected`, `FixedPoints.finrank_fractionRing_eq_card`,
  `FixedPoints.subalgebra_eq_of_isIntegrallyClosed_of_finrank_le`.
-/

public section

namespace GradedAlgebra

open DirectSum

section MinimalHomogGenSet

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]
  (ℛ : ℕ → Submodule k R) [GradedAlgebra ℛ]

/-- An element of `R` is decomposable when it lies in the square of the irrelevant ideal. -/
@[expose] def IsDecomposable (x : R) : Prop :=
  x ∈ (HomogeneousIdeal.irrelevant ℛ).toIdeal ^ 2

/-- Definitional characterization of `GradedAlgebra.IsDecomposable`. -/
@[simp] theorem isDecomposable_iff (x : R) :
    IsDecomposable ℛ x ↔ x ∈ (HomogeneousIdeal.irrelevant ℛ).toIdeal ^ 2 :=
  Iff.rfl

/-- A set `s ⊆ R` is a minimal homogeneous `k`-algebra generating set of `R`. -/
@[expose] def IsMinimalHomogGenSet (s : Set R) : Prop :=
  (∀ x ∈ s, SetLike.IsHomogeneousElem ℛ x) ∧
    Algebra.adjoin k s = ⊤ ∧ ∀ t ⊂ s, Algebra.adjoin k t ≠ ⊤

omit [GradedAlgebra ℛ] in
/-- Definitional characterization of `GradedAlgebra.IsMinimalHomogGenSet`. -/
@[simp] theorem isMinimalHomogGenSet_iff (s : Set R) :
    IsMinimalHomogGenSet ℛ s ↔
      (∀ x ∈ s, SetLike.IsHomogeneousElem ℛ x) ∧
        Algebra.adjoin k s = ⊤ ∧ ∀ t ⊂ s, Algebra.adjoin k t ≠ ⊤ :=
  Iff.rfl

/-- Degree-$n$ indecomposable quotient `ℛ n ⧸ ((irrelevant ℛ)^2 ∩ ℛ n)`. -/
abbrev indecomposableQuotient (n : ℕ) : Type _ :=
  (ℛ n) ⧸ (((HomogeneousIdeal.irrelevant ℛ).toIdeal ^ 2).restrictScalars k).comap (ℛ n).subtype

private theorem eq_of_mem_graded_ne_zero {x : R} (hx0 : x ≠ 0) {d₁ d₂ : ℕ}
    (h1 : x ∈ ℛ d₁) (h2 : x ∈ ℛ d₂) : d₁ = d₂ := by
  by_contra hne
  have h0 : (decompose ℛ x d₂ : R) = 0 := decompose_of_mem_ne ℛ h1 hne
  rw [decompose_of_mem_same ℛ h2] at h0
  exact hx0 h0

private theorem irrelevant_sq_isHomogeneous :
    ((HomogeneousIdeal.irrelevant ℛ).toIdeal ^ 2).IsHomogeneous ℛ := by
  rw [pow_two]
  exact (HomogeneousIdeal.irrelevant ℛ).isHomogeneous.mul
    (HomogeneousIdeal.irrelevant ℛ).isHomogeneous

private theorem coe_decompose_sum_filter {ι : Type*} [Fintype ι] (g : ι → R) (d : ι → ℕ)
    (hg : ∀ i, g i ∈ ℛ (d i)) (c : ι → k) (n : ℕ) :
    (decompose ℛ (∑ i : ι, c i • g i) n : R) =
      ∑ j ∈ Finset.univ.filter (fun i ↦ d i = n), c j • g j := by
  classical
  rw [decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
  split_ifs with hid
  · rw [decompose_of_mem_same ℛ (hid ▸ hg i)]
  · rw [decompose_of_mem_ne ℛ (hg i) hid, smul_zero]

private theorem irrelevant_eq_span_of_adjoin_eq_top {s : Set R}
    (hs : ∀ x ∈ s, ∃ d, 0 < d ∧ x ∈ ℛ d) (hadj : Algebra.adjoin k s = ⊤) :
    (HomogeneousIdeal.irrelevant ℛ).toIdeal = Ideal.span s := by
  have hsp : Ideal.span s ≤ (HomogeneousIdeal.irrelevant ℛ).toIdeal := Ideal.span_le.2 fun x hx ↦
    let ⟨_, hd, hxd⟩ := hs x hx; HomogeneousIdeal.mem_irrelevant_of_mem ℛ hd hxd
  refine le_antisymm (fun z hz ↦ ?_) hsp
  have hdecomp : ∀ y ∈ Algebra.adjoin k s, ∃ c : k, y - algebraMap k R c ∈ Ideal.span s := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact ⟨0, by simpa using Ideal.subset_span hx⟩
    | algebraMap r => exact ⟨r, by simp⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨ca, hca⟩ := ha
      obtain ⟨cb, hcb⟩ := hb
      exact ⟨ca + cb, by simpa [map_add, add_sub_add_comm] using Ideal.add_mem _ hca hcb⟩
    | mul a b _ _ ha hb =>
      obtain ⟨ca, hca⟩ := ha
      obtain ⟨cb, hcb⟩ := hb
      exact ⟨ca * cb, by
        simpa only [map_mul, show a * b - algebraMap k R ca * algebraMap k R cb =
          (a - algebraMap k R ca) * b + algebraMap k R ca * (b - algebraMap k R cb) by ring] using
          Ideal.add_mem _ (Ideal.mul_mem_right _ _ hca) (Ideal.mul_mem_left _ _ hcb)⟩
  obtain ⟨c, hc⟩ := hdecomp z (hadj ▸ Algebra.mem_top)
  have hcI : algebraMap k R c ∈ (HomogeneousIdeal.irrelevant ℛ).toIdeal := by
    simpa using Ideal.sub_mem _ hz (hsp hc)
  rw [HomogeneousIdeal.mem_iff, HomogeneousIdeal.mem_irrelevant_iff] at hcI
  have h0 : (decompose ℛ (algebraMap k R c) 0 : R) = 0 := hcI
  rw [decompose_of_mem_same ℛ (SetLike.algebraMap_mem_graded ℛ c)] at h0
  rwa [h0, sub_zero] at hc

private theorem smul_mem_irrelevant_sub
    (hx : ∀ y ∈ ℛ 0, y ∈ (⊥ : Subalgebra k R)) (r : R) :
    ∃ c : k, r - algebraMap k R c ∈ (HomogeneousIdeal.irrelevant ℛ).toIdeal := by
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (hx (decompose ℛ r 0 : R) (SetLike.coe_mem _))
  refine ⟨c, ?_⟩
  rw [HomogeneousIdeal.mem_iff, HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
    decompose_sub, DFinsupp.sub_apply, Submodule.coe_sub,
    decompose_of_mem_same ℛ (SetLike.algebraMap_mem_graded ℛ c), hc, sub_self]

private theorem span_toCotangent_k_eq_top_iff
    (hconn : ∀ x ∈ ℛ 0, x ∈ (⊥ : Subalgebra k R)) {ι : Type*}
    (f : ι → (HomogeneousIdeal.irrelevant ℛ).toIdeal) :
    Submodule.span k (Set.range fun i ↦ (HomogeneousIdeal.irrelevant ℛ).toIdeal.toCotangent (f i)) =
        ⊤ ↔
      Submodule.span R
          (Set.range fun i ↦ (HomogeneousIdeal.irrelevant ℛ).toIdeal.toCotangent (f i)) =
        ⊤ := by
  refine ⟨fun h ↦ eq_top_iff.2 fun y _ ↦ ?_, fun h ↦ eq_top_iff.2 ?_⟩
  · let t := Set.range fun i ↦ (HomogeneousIdeal.irrelevant ℛ).toIdeal.toCotangent (f i)
    have hle : Submodule.span k t ≤ (Submodule.span R t).restrictScalars k :=
      Submodule.span_le.2 fun z hz ↦ Submodule.subset_span hz
    exact hle (h ▸ Submodule.mem_top)
  · rintro y -
    have hy : y ∈ Submodule.span R
        (Set.range fun i ↦ (HomogeneousIdeal.irrelevant ℛ).toIdeal.toCotangent (f i)) :=
      h ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem _ hz => exact Submodule.subset_span hz
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul r a _ ha =>
      obtain ⟨c, hr⟩ := smul_mem_irrelevant_sub ℛ hconn r
      have h0 : (r - algebraMap k R c) • a = 0 := by
        obtain ⟨z, rfl⟩ := (HomogeneousIdeal.irrelevant ℛ).toIdeal.toCotangent_surjective a
        rw [← map_smul, Ideal.toCotangent_eq_zero]
        change (r - algebraMap k R c) * (z : R) ∈ (HomogeneousIdeal.irrelevant ℛ).toIdeal ^ 2
        rw [pow_two]
        exact Ideal.mul_mem_mul hr z.2
      rw [sub_smul, algebraMap_smul, sub_eq_zero] at h0
      rw [h0]
      exact Submodule.smul_mem _ c ha

private theorem sum_smul_mem_irrelevant_sq_of_toCotangent_eq
    {ι : Type*} (u : Finset ι) (g : ι → R)
    (hg : ∀ i, g i ∈ (HomogeneousIdeal.irrelevant ℛ).toIdeal) (c : ι → k) (z : R)
    (hz : z ∈ (HomogeneousIdeal.irrelevant ℛ).toIdeal)
    (hc : ∑ i ∈ u, c i • (HomogeneousIdeal.irrelevant ℛ).toIdeal.toCotangent ⟨g i, hg i⟩ =
      (HomogeneousIdeal.irrelevant ℛ).toIdeal.toCotangent ⟨z, hz⟩) :
    z - ∑ i ∈ u, c i • g i ∈ (HomogeneousIdeal.irrelevant ℛ).toIdeal ^ 2 := by
  set I := (HomogeneousIdeal.irrelevant ℛ).toIdeal
  have hc' : ∑ i ∈ u, c i • I.toCotangent ⟨g i, hg i⟩ = I.toCotangent ⟨z, hz⟩ := hc
  have h1 : (⟨z - ∑ i ∈ u, c i • g i, Ideal.sub_mem _ hz (I.sum_mem fun i _ ↦ by
      rw [Algebra.smul_def]; exact I.mul_mem_left _ (hg i))⟩ : I) =
      ⟨z, hz⟩ - ∑ i ∈ u, (algebraMap k R (c i)) • ⟨g i, hg i⟩ := by
    ext
    simp [Algebra.smul_def]
  have h0 : I.toCotangent ⟨z - ∑ i ∈ u, c i • g i, Ideal.sub_mem _ hz (I.sum_mem fun i _ ↦ by
      rw [Algebra.smul_def]; exact I.mul_mem_left _ (hg i))⟩ = 0 := by
    rw [h1, map_sub, map_sum]
    simp_rw [map_smul, algebraMap_smul]
    rw [hc', sub_self]
  exact (Ideal.toCotangent_eq_zero I _).1 h0

omit [GradedAlgebra ℛ] in
/-- In a connected graded algebra, every element of a minimal homogeneous generating set has
positive degree. -/
theorem exists_pos_mem_of_mem_isMinimalHomogGenSet
    (hconn : ∀ x ∈ ℛ 0, x ∈ (⊥ : Subalgebra k R)) {s : Set R}
    (hs : IsMinimalHomogGenSet ℛ s) {x : R} (hx : x ∈ s) :
    ∃ d, 0 < d ∧ x ∈ ℛ d := by
  obtain ⟨d, hxd⟩ := hs.1 x hx
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exfalso
    have hadj : Algebra.adjoin k (s \ {x}) = ⊤ := by
      rw [← hs.2.1, le_antisymm_iff]
      refine ⟨Algebra.adjoin_mono Set.sdiff_subset, Algebra.adjoin_le fun y hy ↦ ?_⟩
      by_cases hyx : y = x
      · rw [hyx]; exact bot_le (a := Algebra.adjoin k (s \ {x})) (hconn x hxd)
      · exact Algebra.subset_adjoin ⟨hy, hyx⟩
    exact hs.2.2 _ ⟨Set.sdiff_subset, fun h ↦ (h hx).2 rfl⟩ hadj
  · exact ⟨d, hd, hxd⟩

/-- Any homogeneous element of positive degree `n` not occurring among the degrees of a
positive-degree homogeneous generating family is decomposable. -/
theorem mem_irrelevant_sq_of_degree_not_mem {ι : Type*} (g : ι → R) (d : ι → ℕ)
    (hg_mem : ∀ i, g i ∈ ℛ (d i)) (hg_pos : ∀ i, 0 < d i)
    (hgen : Algebra.adjoin k (Set.range g) = ⊤) {n : ℕ} (hn : 0 < n)
    (hno : ∀ i, d i ≠ n) {x : R} (hx : x ∈ ℛ n) : IsDecomposable ℛ x := by
  classical
  have hx' : x ∈ Algebra.adjoin k (Set.range g) := hgen ▸ Algebra.mem_top
  rw [Algebra.adjoin_range_eq_range_aeval] at hx'
  obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hx'
  set Q := MvPolynomial.weightedHomogeneousComponent d n P
  have hQ : MvPolynomial.aeval g Q = MvPolynomial.aeval g P := by
    rw [TauCeti.GradedAlgebra.aeval_weightedHomogeneousComponent ℛ hg_mem,
      decompose_of_mem_same ℛ hx]
  rw [isDecomposable_iff, ← hQ, Q.as_sum, map_sum]
  refine Ideal.sum_mem _ fun m hm ↦ ?_
  have hw : Finsupp.weight d m = n :=
    MvPolynomial.weightedHomogeneousComponent_mem d P n (MvPolynomial.mem_support_iff.1 hm)
  have hm0 : m ≠ 0 := by rintro rfl; simp at hw; omega
  have hmdeg : 2 ≤ m.degree := by
    by_contra hlt
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hm0
    have hle : m i ≤ m.degree := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    have hpos : 0 < m i := (Finsupp.mem_support_iff.1 hi).bot_lt
    have hm_single : m = Finsupp.single i 1 := Finsupp.ext fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp; omega
      · simp only [Finsupp.single_eq_of_ne hji]
        by_contra hj0
        have hj := Finsupp.mem_support_iff.2 hj0
        have hsum : m i + m j ≤ m.degree :=
          Finset.add_le_sum (f := (m : ι → ℕ)) (fun _ _ ↦ Nat.zero_le _) hi hj (Ne.symm hji)
        have hjpos : 0 < m j := (Finsupp.mem_support_iff.1 hj).bot_lt
        omega
    rw [hm_single, Finsupp.weight_apply, Finsupp.sum_single_index (by simp), one_smul] at hw
    exact hno i hw
  obtain ⟨i₁, hi₁⟩ := Finsupp.support_nonempty_iff.2 hm0
  let m₁ := m - Finsupp.single i₁ 1
  have hm₁_add : Finsupp.single i₁ 1 + m₁ = m := add_tsub_cancel_of_le
    (Finsupp.single_le_iff.2 (Nat.succ_le_of_lt (Finsupp.mem_support_iff.1 hi₁).bot_lt))
  have hm₁0 : m₁ ≠ 0 := fun h0 ↦ by
    rw [h0, add_zero] at hm₁_add
    rw [← hm₁_add, Finsupp.degree_single] at hmdeg
    omega
  obtain ⟨i₂, hi₂⟩ := Finsupp.support_nonempty_iff.2 hm₁0
  let m₂ := m₁ - Finsupp.single i₂ 1
  have hm₂_add : Finsupp.single i₂ 1 + m₂ = m₁ := add_tsub_cancel_of_le
    (Finsupp.single_le_iff.2 (Nat.succ_le_of_lt (Finsupp.mem_support_iff.1 hi₂).bot_lt))
  have hmon : MvPolynomial.monomial m (Q.coeff m) =
      MvPolynomial.X i₁ * MvPolynomial.X i₂ * MvPolynomial.monomial m₂ (Q.coeff m) := by
    change MvPolynomial.monomial m (Q.coeff m) = MvPolynomial.monomial (Finsupp.single i₁ 1) 1 *
      MvPolynomial.monomial (Finsupp.single i₂ 1) 1 * MvPolynomial.monomial m₂ (Q.coeff m)
    rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul,
      add_assoc, hm₂_add, hm₁_add]
  rw [hmon, map_mul, map_mul, pow_two]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul
    (by simpa using HomogeneousIdeal.mem_irrelevant_of_mem ℛ (hg_pos i₁) (hg_mem i₁))
    (by simpa using HomogeneousIdeal.mem_irrelevant_of_mem ℛ (hg_pos i₂) (hg_mem i₂)))

/-- In a connected graded algebra, no element of a minimal homogeneous generating set is
decomposable. -/
theorem not_mem_irrelevant_sq_of_mem_isMinimalHomogGenSet
    (hconn : ∀ x ∈ ℛ 0, x ∈ (⊥ : Subalgebra k R)) {s : Set R}
    (hs : IsMinimalHomogGenSet ℛ s) {x : R} (hx : x ∈ s) : ¬ IsDecomposable ℛ x := by
  intro hxdec
  rw [isDecomposable_iff] at hxdec
  have hpos : ∀ y ∈ s, ∃ d, 0 < d ∧ y ∈ ℛ d :=
    fun y hy ↦ exists_pos_mem_of_mem_isMinimalHomogGenSet ℛ hconn hs hy
  have hirr := irrelevant_eq_span_of_adjoin_eq_top ℛ hpos hs.2.1
  have hle : (HomogeneousIdeal.irrelevant ℛ).toIdeal ≤
      Ideal.span (s \ {x}) ⊔ (HomogeneousIdeal.irrelevant ℛ).toIdeal ^ 2 := by
    nth_rw 1 [hirr]
    rw [Ideal.span_le]
    intro y hy
    rcases eq_or_ne y x with rfl | hyx
    · exact Ideal.mem_sup_right hxdec
    · exact Ideal.mem_sup_left (Ideal.subset_span ⟨hy, hyx⟩)
  exact hs.2.2 (s \ {x}) ⟨Set.sdiff_subset, fun h ↦ (h hx).2 rfl⟩
    (TauCeti.GradedAlgebra.adjoin_eq_top_of_irrelevant_le_of_mem_bot ℛ hconn
      (fun y hy ↦ hpos y hy.1) hle)

/-- In a connected graded algebra, a decomposable element cannot belong to any minimal
homogeneous generating set. -/
theorem not_mem_isMinimalHomogGenSet_of_isDecomposable
    (hconn : ∀ x ∈ ℛ 0, x ∈ (⊥ : Subalgebra k R)) {s : Set R}
    (hs : IsMinimalHomogGenSet ℛ s) {x : R} (hxdec : IsDecomposable ℛ x) : x ∉ s :=
  fun hxs ↦ not_mem_irrelevant_sq_of_mem_isMinimalHomogGenSet ℛ hconn hs hxs hxdec

private theorem mem_adjoin_sdiff_of_lt_deg
    (hconn : ∀ x ∈ ℛ 0, x ∈ (⊥ : Subalgebra k R)) {s : Set R}
    (hs : ∀ x ∈ s, ∃ d, 0 < d ∧ x ∈ ℛ d) (hadj : Algebra.adjoin k s = ⊤)
    {x₀ : R} {d₀ : ℕ} (hx₀d : x₀ ∈ ℛ d₀) (hx₀0 : x₀ ≠ 0) :
    ∀ {m : ℕ}, m < d₀ → ∀ y ∈ ℛ m, y ∈ Algebra.adjoin k (s \ {x₀}) := by
  classical
  choose deg _ hdeg_mem using fun y : s ↦ hs y.1 y.2
  intro m hm y hy
  rcases Nat.eq_zero_or_pos m with rfl | _
  · exact bot_le (a := Algebra.adjoin k (s \ {x₀})) (hconn y hy)
  · have hy' : y ∈ Algebra.adjoin k (Set.range (Subtype.val : s → R)) := by
      simpa using hadj ▸ Algebra.mem_top
    refine Algebra.adjoin_mono (fun z hz ↦ ?_)
      (TauCeti.GradedAlgebra.mem_adjoin_image_of_mem_adjoin_range ℛ hdeg_mem hy' hy)
    obtain ⟨u, hu, rfl⟩ := hz
    exact ⟨u.2, fun hux ↦ (ne_of_lt (lt_of_le_of_lt hu hm))
      (eq_of_mem_graded_ne_zero ℛ hx₀0 (hux ▸ hdeg_mem u) hx₀d)⟩

private theorem decompose_mem_adjoin_sdiff_of_mem_irrelevant_sq
    (hconn : ∀ x ∈ ℛ 0, x ∈ (⊥ : Subalgebra k R)) {s : Set R}
    (hs : ∀ x ∈ s, ∃ d, 0 < d ∧ x ∈ ℛ d) (hadj : Algebra.adjoin k s = ⊤)
    {x₀ : R} {d₀ : ℕ} (hx₀d : x₀ ∈ ℛ d₀) (hx₀0 : x₀ ≠ 0)
    {w : R} (hw : w ∈ (HomogeneousIdeal.irrelevant ℛ).toIdeal ^ 2) :
    (decompose ℛ w d₀ : R) ∈ Algebra.adjoin k (s \ {x₀}) := by
  classical
  have hlt : ∀ {m : ℕ}, m < d₀ → ∀ y ∈ ℛ m, y ∈ Algebra.adjoin k (s \ {x₀}) :=
    fun hm y hy ↦ mem_adjoin_sdiff_of_lt_deg ℛ hconn hs hadj hx₀d hx₀0 hm y hy
  rw [pow_two] at hw
  refine Submodule.mul_induction_on hw (fun a ha b hb ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [HomogeneousIdeal.mem_iff, HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply]
      at ha hb
    have hab : a * b = ∑ p ∈ (decompose ℛ a).support, ∑ q ∈ (decompose ℛ b).support,
        (decompose ℛ a p : R) * (decompose ℛ b q : R) := by
      conv_lhs => rw [← sum_support_decompose ℛ a, ← sum_support_decompose ℛ b]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.mul_sum _ _ _
    rw [hab, decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
    refine Subalgebra.sum_mem _ fun p hp ↦ ?_
    rw [decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
    refine Subalgebra.sum_mem _ fun q hq ↦ ?_
    have hmul : (decompose ℛ a p : R) * (decompose ℛ b q : R) ∈ ℛ (p + q) :=
      SetLike.mul_mem_graded (SetLike.coe_mem _) (SetLike.coe_mem _)
    by_cases hpq : p + q = d₀
    · rw [decompose_of_mem_same ℛ (hpq ▸ hmul)]
      have hp0 : 0 < p := Nat.pos_of_ne_zero fun h ↦ by
        subst h; exact DFinsupp.mem_support_iff.1 hp (Subtype.ext ha)
      have hq0 : 0 < q := Nat.pos_of_ne_zero fun h ↦ by
        subst h; exact DFinsupp.mem_support_iff.1 hq (Subtype.ext hb)
      exact Subalgebra.mul_mem _ (hlt (by omega) _ (SetLike.coe_mem _))
        (hlt (by omega) _ (SetLike.coe_mem _))
    · rw [decompose_of_mem_ne ℛ hmul hpq]
      exact Subalgebra.zero_mem _
  · rw [decompose_add, DFinsupp.add_apply, Submodule.coe_add]
    exact Subalgebra.add_mem _ hx hy

/-- Graded Nakayama basis criterion: in a connected graded $k$-algebra, a set `s` of homogeneous
elements of positive degree is a minimal homogeneous generating set if and only if its image in
the cotangent space $R_+ / R_+^2$ is a $k$-basis. -/
theorem isMinimalHomogGenSet_iff_linearIndependent_span_toCotangent
    (hconn : ∀ x ∈ ℛ 0, x ∈ (⊥ : Subalgebra k R)) {s : Set R}
    (hs : ∀ x ∈ s, ∃ d, 0 < d ∧ x ∈ ℛ d) :
    IsMinimalHomogGenSet ℛ s ↔
      LinearIndependent k (fun x : s ↦
        (HomogeneousIdeal.irrelevant ℛ).toIdeal.toCotangent
          ⟨x.1, let ⟨_, hd, hxd⟩ := hs x.1 x.2; HomogeneousIdeal.mem_irrelevant_of_mem ℛ hd hxd⟩) ∧
      Submodule.span k (Set.range fun x : s ↦
        (HomogeneousIdeal.irrelevant ℛ).toIdeal.toCotangent
          ⟨x.1, let ⟨_, hd, hxd⟩ := hs x.1 x.2
            HomogeneousIdeal.mem_irrelevant_of_mem ℛ hd hxd⟩) = ⊤ := by
  classical
  set I := (HomogeneousIdeal.irrelevant ℛ).toIdeal
  have hxs : ∀ x ∈ s, x ∈ I := fun x hx ↦
    let ⟨_, hd, hxd⟩ := hs x hx; HomogeneousIdeal.mem_irrelevant_of_mem ℛ hd hxd
  let f : s → I := fun x ↦ ⟨x.1, hxs x.1 x.2⟩
  constructor
  · intro hmin
    have hI : I = Ideal.span s := irrelevant_eq_span_of_adjoin_eq_top ℛ hs hmin.2.1
    have hspR : Submodule.span R (Set.range fun x : s ↦ I.toCotangent (f x)) = ⊤ := by
      rw [Ideal.span_range_toCotangent_eq_top_iff]
      simp only [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hI]
      exact le_sup_left
    refine ⟨?_, (span_toCotangent_k_eq_top_iff ℛ hconn f).2 hspR⟩
    rw [linearIndependent_iff']
    intro u c hc i hi
    by_contra hci
    choose deg hdeg_pos hdeg_mem using fun y : s ↦ hs y.1 y.2
    have hi0 : (i : R) ≠ 0 := fun h0 ↦ not_mem_irrelevant_sq_of_mem_isMinimalHomogGenSet ℛ hconn
      hmin i.2 (by rw [isDecomposable_iff, h0]; exact (I ^ 2).zero_mem)
    have hsub : (0 : R) - ∑ j ∈ u, c j • (j : R) ∈ I ^ 2 :=
      sum_smul_mem_irrelevant_sq_of_toCotangent_eq ℛ u (fun j ↦ (j : R)) (fun j ↦ hxs j.1 j.2)
        c 0 I.zero_mem (hc.trans (map_zero _).symm)
    have hc_sum : (∑ j ∈ u, c j • (j : R)) ∈ (HomogeneousIdeal.irrelevant ℛ).toIdeal ^ 2 := by
      simpa [I] using (I ^ 2).neg_mem hsub
    have hsum_adj := decompose_mem_adjoin_sdiff_of_mem_irrelevant_sq ℛ hconn hs hmin.2.1
      (hdeg_mem i) hi0 hc_sum
    have hfilt : (decompose ℛ (∑ j ∈ u, c j • (j : R)) (deg i) : R) =
        ∑ j ∈ u.filter (fun j ↦ deg j = deg i), c j • (j : R) := by
      rw [decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
      split_ifs with hjd
      · rw [decompose_of_mem_same ℛ (hjd ▸ hdeg_mem j)]
      · rw [decompose_of_mem_ne ℛ (hdeg_mem j) hjd, smul_zero]
    have hif : i ∈ u.filter (fun j ↦ deg j = deg i) := Finset.mem_filter.2 ⟨hi, rfl⟩
    rw [hfilt, ← Finset.add_sum_erase _ _ hif] at hsum_adj
    have hrest_adj : (∑ j ∈ (u.filter fun j ↦ deg j = deg i).erase i, c j • (j : R)) ∈
        Algebra.adjoin k (s \ {(i : R)}) :=
      Subalgebra.sum_mem (Algebra.adjoin k (s \ {(i : R)})) fun j hj ↦
        (Algebra.adjoin k (s \ {(i : R)})).smul_mem
          (Algebra.subset_adjoin ⟨j.2, fun hji ↦ (Finset.mem_erase.1 hj).1 (Subtype.ext hji)⟩) _
    have hi_mem : (i : R) ∈ Algebra.adjoin k (s \ {(i : R)}) := by
      have hci_mem : c i • (i : R) ∈ Algebra.adjoin k (s \ {(i : R)}) := by
        simpa using Subalgebra.sub_mem _ hsum_adj hrest_adj
      have := Subalgebra.smul_mem (Algebra.adjoin k (s \ {(i : R)})) hci_mem (c i)⁻¹
      rwa [smul_smul, inv_mul_cancel₀ hci, one_smul] at this
    have hadj_diff : Algebra.adjoin k (s \ {(i : R)}) = ⊤ := by
      rw [← hmin.2.1, le_antisymm_iff]
      refine ⟨Algebra.adjoin_mono Set.sdiff_subset, Algebra.adjoin_le fun y hy ↦ ?_⟩
      rcases eq_or_ne y (i : R) with rfl | hyi
      · exact hi_mem
      · exact Algebra.subset_adjoin ⟨hy, hyi⟩
    exact hmin.2.2 _ ⟨Set.sdiff_subset, fun h ↦ (h i.2).2 rfl⟩ hadj_diff
  · rintro ⟨hlind, hspan⟩
    refine ⟨fun x hx ↦ let ⟨d, _, hxd⟩ := hs x hx; ⟨d, hxd⟩, ?_, ?_⟩
    · have hspR := (span_toCotangent_k_eq_top_iff ℛ hconn f).1 hspan
      rw [Ideal.span_range_toCotangent_eq_top_iff] at hspR
      simp only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] at hspR
      exact TauCeti.GradedAlgebra.adjoin_eq_top_of_irrelevant_le_of_mem_bot ℛ hconn hs hspR
    · intro t hts hadj
      obtain ⟨x, hxs', hxt⟩ := Set.exists_of_ssubset hts
      have hIt : I ≤ Ideal.span t :=
        (irrelevant_eq_span_of_adjoin_eq_top ℛ (fun y hy ↦ hs y (hts.1 hy)) hadj).le
      obtain ⟨m, r, g, hrg⟩ := Submodule.mem_span_set'.1 (hIt (hxs x hxs'))
      choose c hc using fun j : Fin m ↦ smul_mem_irrelevant_sub ℛ hconn (r j)
      have hcot : I.toCotangent (f ⟨x, hxs'⟩) =
          ∑ j : Fin m, (c j) • I.toCotangent (f ⟨(g j).1, hts.1 (g j).2⟩) := by
        have hsub : (⟨x, hxs x hxs'⟩ : I) - ∑ j : Fin m, (algebraMap k R (c j)) •
              (⟨(g j).1, hxs (g j).1 (hts.1 (g j).2)⟩ : I) ∈ LinearMap.ker I.toCotangent := by
          rw [I.mem_toCotangent_ker]
          have h1 : x - ∑ j : Fin m, algebraMap k R (c j) * (g j).1 =
              ∑ j : Fin m, (r j - algebraMap k R (c j)) * (g j).1 := by
            rw [← hrg, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by simp [smul_eq_mul, sub_mul]
          have hsm : (∑ j : Fin m, (r j - algebraMap k R (c j)) * (g j).1) ∈ I ^ 2 := by
            rw [pow_two]
            exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_mul (hc j) (hxs _ (hts.1 (g j).2))
          simpa [Algebra.smul_def, h1] using hsm
        have hker := LinearMap.mem_ker.1 hsub
        rw [map_sub, map_sum] at hker
        simp only [algebraMap_smul] at hker
        exact sub_eq_zero.1 hker
      apply hlind.notMem_span_image (x := ⟨x, hxs'⟩) (s := {z : s | (z : R) ∈ t}) (fun h ↦ hxt h)
      rw [hcot]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(g j).1, hts.1 (g j).2⟩, (g j).2, rfl⟩)

/-- Canonical `k`-linear injection from `indecomposableQuotient ℛ n` into
`(HomogeneousIdeal.irrelevant ℛ).toIdeal.Cotangent` for `0 < n`. -/
@[expose] noncomputable def indecomposableQuotientToCotangent (n : ℕ) (hn : 0 < n) :
    indecomposableQuotient ℛ n →ₗ[k] (HomogeneousIdeal.irrelevant ℛ).toIdeal.Cotangent :=
  Submodule.liftQ _
    { toFun := fun x ↦ (HomogeneousIdeal.irrelevant ℛ).toIdeal.toCotangent
        ⟨x.1, HomogeneousIdeal.mem_irrelevant_of_mem ℛ hn x.2⟩
      map_add' := fun x y ↦ by rw [← map_add]; rfl
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]
        have h1 : (⟨(c • x : ℛ n).1, HomogeneousIdeal.mem_irrelevant_of_mem ℛ hn (c • x).2⟩ :
            (HomogeneousIdeal.irrelevant ℛ).toIdeal) =
            (algebraMap k R c) • ⟨x.1, HomogeneousIdeal.mem_irrelevant_of_mem ℛ hn x.2⟩ := by
          ext
          change (c • (x : R)) = algebraMap k R c • (x : R)
          rw [algebraMap_smul]
        rw [h1, map_smul, algebraMap_smul] }
    fun x hx ↦ by
      rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.restrictScalars_mem] at hx
      exact (Ideal.toCotangent_eq_zero _ _).2 hx

/-- Evaluation of `GradedAlgebra.indecomposableQuotientToCotangent` on a quotient class. -/
theorem indecomposableQuotientToCotangent_mk (n : ℕ) (hn : 0 < n) (x : ℛ n) :
    indecomposableQuotientToCotangent ℛ n hn (Submodule.Quotient.mk x) =
      (HomogeneousIdeal.irrelevant ℛ).toIdeal.toCotangent
        ⟨x.1, HomogeneousIdeal.mem_irrelevant_of_mem ℛ hn x.2⟩ :=
  rfl

/-- For `0 < n`, `GradedAlgebra.indecomposableQuotientToCotangent` is injective. -/
theorem injective_indecomposableQuotientToCotangent (n : ℕ) (hn : 0 < n) :
    Function.Injective (indecomposableQuotientToCotangent ℛ n hn) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  change (HomogeneousIdeal.irrelevant ℛ).toIdeal.toCotangent _ = 0 at hy
  rw [Ideal.toCotangent_eq_zero] at hy
  exact (Submodule.Quotient.mk_eq_zero _).2 hy

/-- In a connected graded $k$-algebra, for any finite minimal homogeneous generating family
`g : ι → R` with `g i ∈ ℛ (d i)` and any `n > 0`, the $k$-dimension of
`indecomposableQuotient ℛ n` equals the number of indices `i` with `d i = n`. -/
theorem finrank_indecomposableQuotient_eq_card
    (hconn : ∀ x ∈ ℛ 0, x ∈ (⊥ : Subalgebra k R))
    {ι : Type*} [Fintype ι] (g : ι → R) (d : ι → ℕ)
    (hg_inj : Function.Injective g) (hg_mem : ∀ i, g i ∈ ℛ (d i))
    (hg_min : IsMinimalHomogGenSet ℛ (Set.range g)) {n : ℕ} (hn : 0 < n) :
    Module.finrank k (indecomposableQuotient ℛ n) = (Finset.univ.filter fun i ↦ d i = n).card := by
  classical
  have hg_pos : ∀ i, 0 < d i := fun i ↦ by
    obtain ⟨d', hd', hd'm⟩ := exists_pos_mem_of_mem_isMinimalHomogGenSet ℛ hconn hg_min ⟨i, rfl⟩
    have hgi0 : g i ≠ 0 := fun h0 ↦
      not_mem_irrelevant_sq_of_mem_isMinimalHomogGenSet ℛ hconn hg_min ⟨i, rfl⟩
        (by rw [isDecomposable_iff, h0]; exact Ideal.zero_mem _)
    have := eq_of_mem_graded_ne_zero ℛ hgi0 (hg_mem i) hd'm
    omega
  have hs_pos : ∀ x ∈ Set.range g, ∃ d', 0 < d' ∧ x ∈ ℛ d' := by
    rintro _ ⟨i, rfl⟩
    exact ⟨d i, hg_pos i, hg_mem i⟩
  obtain ⟨hlind, hspan⟩ :=
    (isMinimalHomogGenSet_iff_linearIndependent_span_toCotangent ℛ hconn hs_pos).1 hg_min
  let cot : ι → (HomogeneousIdeal.irrelevant ℛ).toIdeal.Cotangent := fun i ↦
    (HomogeneousIdeal.irrelevant ℛ).toIdeal.toCotangent
      ⟨g i, HomogeneousIdeal.mem_irrelevant_of_mem ℛ (hg_pos i) (hg_mem i)⟩
  have hcot_li : LinearIndependent k cot :=
    (linearIndependent_equiv (Equiv.ofInjective g hg_inj)).2 hlind
  have hcot_sp : Submodule.span k (Set.range cot) = ⊤ := by
    convert hspan using 2
    ext y
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨g i, i, rfl⟩, hi⟩, fun ⟨⟨_, i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩⟩
  let ιn := {i : ι // d i = n}
  have hmem_n : ∀ j : ιn, g j.1 ∈ ℛ n := fun j ↦
    Eq.mp (congrArg (fun m ↦ g j.1 ∈ ℛ m) j.2) (hg_mem j.1)
  let q : ιn → indecomposableQuotient ℛ n := fun j ↦ Submodule.mkQ _ ⟨g j.1, hmem_n j⟩
  have hq_li : LinearIndependent k q := by
    refine LinearIndependent.of_comp (indecomposableQuotientToCotangent ℛ n hn) ?_
    have hcomp : indecomposableQuotientToCotangent ℛ n hn ∘ q = cot ∘ Subtype.val := by ext j; rfl
    rw [hcomp]
    exact hcot_li.comp Subtype.val Subtype.val_injective
  have hq_sp : Submodule.span k (Set.range q) = ⊤ := by
    rw [eq_top_iff]
    rintro y -
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hx_cot : (HomogeneousIdeal.irrelevant ℛ).toIdeal.toCotangent
          ⟨x.1, HomogeneousIdeal.mem_irrelevant_of_mem ℛ hn x.2⟩ ∈
        Submodule.span k (Set.range cot) := hcot_sp ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hx_cot
    obtain ⟨c, hc⟩ := hx_cot
    have hproj := irrelevant_sq_isHomogeneous ℛ n
      (sum_smul_mem_irrelevant_sq_of_toCotangent_eq ℛ Finset.univ g
        (fun i ↦ HomogeneousIdeal.mem_irrelevant_of_mem ℛ (hg_pos i) (hg_mem i)) c x.1
        (HomogeneousIdeal.mem_irrelevant_of_mem ℛ hn x.2) hc)
    have hsub : (∑ j ∈ Finset.univ.filter fun i ↦ d i = n, c j • g j) =
        ∑ j : ιn, c j.1 • g j.1 := Finset.sum_subtype _ (fun _ ↦ by simp) _
    rw [decompose_sub, DFinsupp.sub_apply, Submodule.coe_sub, decompose_of_mem_same ℛ x.2,
      coe_decompose_sum_filter ℛ g d hg_mem c n, hsub] at hproj
    have hcoe : (⟨∑ j : ιn, c j.1 • g j.1,
          (ℛ n).sum_mem fun j _ ↦ (ℛ n).smul_mem _ (hmem_n j)⟩ : ℛ n) =
        ∑ j : ιn, c j.1 • ⟨g j.1, hmem_n j⟩ :=
      Subtype.ext (by simp [AddSubmonoidClass.coe_finsetSum])
    have hsum : ∑ j : ιn, c j.1 • q j = (Submodule.mkQ _)
        ⟨∑ j : ιn, c j.1 • g j.1, (ℛ n).sum_mem fun j _ ↦ (ℛ n).smul_mem _ (hmem_n j)⟩ := by
      rw [hcoe, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← LinearMap.map_smul]
    have hmk : Submodule.Quotient.mk x = ∑ j : ιn, c j.1 • q j := by
      rw [← sub_eq_zero, hsum, ← Submodule.mkQ_apply, ← map_sub, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hproj
    rw [hmk]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hq_li hq_sp.ge), Fintype.card_subtype]

/-- Any two finite minimal homogeneous generating sets of a connected graded $k$-algebra contain
the same number of elements in each degree `n : ℕ`. -/
theorem card_filter_mem_grade_eq_of_isMinimalHomogGenSet
    (hconn : ∀ x ∈ ℛ 0, x ∈ (⊥ : Subalgebra k R))
    (n : ℕ) [DecidablePred fun x ↦ x ∈ ℛ n] (s₁ s₂ : Finset R)
    (hs₁ : IsMinimalHomogGenSet ℛ (s₁ : Set R))
    (hs₂ : IsMinimalHomogGenSet ℛ (s₂ : Set R)) :
    (s₁.filter fun x ↦ x ∈ ℛ n).card = (s₂.filter fun x ↦ x ∈ ℛ n).card := by
  classical
  have hmem_deg : ∀ (s : Finset R) [DecidablePred fun x ↦ x ∈ ℛ n],
      IsMinimalHomogGenSet ℛ (s : Set R) → (s.filter fun x ↦ x ∈ ℛ n).card =
        if n = 0 then 0 else Module.finrank k (indecomposableQuotient ℛ n) := fun s _ hs ↦ by
    choose deg hdeg_pos hdeg_mem using
      fun x : s ↦ exists_pos_mem_of_mem_isMinimalHomogGenSet ℛ hconn hs x.2
    have hne0 : ∀ x : s, (x : R) ≠ 0 := fun x hx0 ↦
      not_mem_irrelevant_sq_of_mem_isMinimalHomogGenSet ℛ hconn hs x.2
        (by rw [isDecomposable_iff, hx0]; exact Ideal.zero_mem _)
    have hiff : ∀ x : s, (x : R) ∈ ℛ n ↔ deg x = n := fun x ↦
      ⟨fun hxm ↦ eq_of_mem_graded_ne_zero ℛ (hne0 x) (hdeg_mem x) hxm, fun hdn ↦ hdn ▸ hdeg_mem x⟩
    have hcard :
        (s.filter fun x ↦ x ∈ ℛ n).card = (Finset.univ.filter fun x : s ↦ deg x = n).card := by
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, (Finset.mem_filter.1 hx).1⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, (hiff _).1 (Finset.mem_filter.1 hx).2⟩⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨x.1, Finset.mem_filter.2 ⟨x.2,
            (hiff x).2 (Finset.mem_filter.1 hx).2⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    rw [hcard]
    rcases Nat.eq_zero_or_pos n with rfl | hm
    · simp only [↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _; exact (hdeg_pos x).ne'
    · rw [ite_eq_right_iff.2 (fun h0 ↦ absurd h0 hm.ne')]
      exact (finrank_indecomposableQuotient_eq_card ℛ hconn (Subtype.val : s → R) deg
        Subtype.val_injective hdeg_mem (by simpa using hs) hm).symm
  rw [hmem_deg s₁ hs₁, hmem_deg s₂ hs₂]

end MinimalHomogGenSet

end GradedAlgebra

namespace FixedPoints

open DirectSum

section Graded

variable {k S G : Type*} [Field k] [CommRing S] [Algebra k S]
  (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜]
  [Group G] [MulSemiringAction G S] [SMulCommClass G k S]

/-- If `G` preserves each graded component `𝒜 d`, then the invariant subalgebra `S^G` is
homogeneous with respect to `𝒜`. -/
theorem subalgebra_isHomogeneous
    (hhom : ∀ (g : G) (d : ℕ) (x : S), x ∈ 𝒜 d → g • x ∈ 𝒜 d) :
    DirectSum.SetLike.IsHomogeneous 𝒜 (FixedPoints.subalgebra k S G) := by
  intro d x hx
  rw [FixedPoints.mem_subalgebra] at hx ⊢
  intro g
  let φ : 𝒜 →+*ᵍ 𝒜 :=
    { __ := MulSemiringAction.toRingHom G S g, map_mem := fun {i} y hy ↦ hhom g i y hy }
  have hdecomp : (decompose 𝒜 (g • x) d : S) = g • (decompose 𝒜 x d : S) :=
    (GradedRingHom.map_directSumDecompose 𝒜 𝒜 φ (x := x) (i := d)).symm
  rw [← hdecomp, hx g]

/-- Induced `ℕ`-graded algebra structure on the invariant subalgebra `S^G`. -/
@[expose, instance_reducible]
noncomputable def gradedAlgebra
    (hhom : ∀ (g : G) (d : ℕ) (x : S), x ∈ 𝒜 d → g • x ∈ 𝒜 d) :
    GradedAlgebra ((FixedPoints.subalgebra k S G).grading 𝒜) :=
  Subalgebra.gradedAlgebra (subalgebra_isHomogeneous 𝒜 hhom)

omit [GradedAlgebra 𝒜] in
/-- If `S` is connected (`𝒜 0 ⊆ k`), then the invariant subalgebra `S^G` is also connected. -/
theorem connected (hconn : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k S)) :
    ∀ x ∈ (FixedPoints.subalgebra k S G).grading 𝒜 0,
      x ∈ (⊥ : Subalgebra k (FixedPoints.subalgebra k S G)) := by
  intro x hx
  rw [Subalgebra.mem_grading_iff] at hx
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (hconn (x : S) hx)
  exact Algebra.mem_bot.2 ⟨c, Subtype.ext hc⟩

end Graded

section FractionRing

private theorem finrank_intermediate_eq_one_range {KA KR L : Type*} [Field KA] [Field KR] [Field L]
    [Algebra KA KR] [Algebra KA L] [Algebra KR L] [IsScalarTower KA KR L] {n : ℕ}
    (hpos : 0 < Module.finrank KA L) (hR : Module.finrank KR L = n)
    (hfin : Module.finrank KA L ≤ n) (hn : 0 < n) (y : KR) : y ∈ Set.range (algebraMap KA KR) := by
  have : Module.Finite KA L := Module.finite_of_finrank_pos hpos
  have : Module.Finite KA KR := Module.Finite.of_injective
    (IsScalarTower.toAlgHom KA KR L).toLinearMap (RingHom.injective (algebraMap KR L))
  have hmul := Module.finrank_mul_finrank KA KR L
  have hARpos : 0 < Module.finrank KA KR := Module.finrank_pos
  have hle1 : Module.finrank KA KR ≤ 1 := by
    rw [hR] at hmul
    have hmul_le : Module.finrank KA KR * n ≤ 1 * n := by rw [one_mul]; omega
    exact Nat.le_of_mul_le_mul_right hmul_le hn
  have hbot : (⊥ : IntermediateField KA KR) = ⊤ :=
    IntermediateField.bot_eq_top_iff_finrank_eq_one.2 (le_antisymm hle1 hARpos)
  exact IntermediateField.mem_bot.1 (hbot ▸ IntermediateField.mem_top)

variable {k S G : Type*} [Field k] [CommRing S] [IsDomain S] [Algebra k S]
  [Group G] [Finite G] [MulSemiringAction G S] [SMulCommClass G k S] [FaithfulSMul G S]

/-- For a faithful action of a finite group `G` on a domain `S`, the fraction field extension
`Frac(S) / Frac(S^G)` has degree `Nat.card G`. -/
theorem finrank_fractionRing_eq_card :
    let := FractionRing.liftAlgebra (FixedPoints.subalgebra k S G) (FractionRing S)
    Module.finrank (FractionRing (FixedPoints.subalgebra k S G)) (FractionRing S) =
      Nat.card G := by
  let R := FixedPoints.subalgebra k S G
  let := FractionRing.liftAlgebra R (FractionRing S)
  let := IsFractionRing.mulSemiringAction G S (FractionRing S)
  have : IsGaloisGroup G R S :=
    { faithful := ‹_›, commutes := inferInstance, isInvariant := inferInstance }
  have := IsGaloisGroup.to_isFractionRing G R S (FractionRing R) (FractionRing S)
  exact (IsGaloisGroup.card_eq_finrank G (FractionRing R) (FractionRing S)).symm

/-- If `A ≤ S^G` is an integrally closed `k`-subalgebra of a domain `S` with `S` integral over `A`
and `0 < [Frac(S) : Frac(A)] ≤ Nat.card G`, then `A = S^G`. -/
theorem subalgebra_eq_of_isIntegrallyClosed_of_finrank_le
    (A : Subalgebra k S) (hAR : A ≤ FixedPoints.subalgebra k S G)
    [IsIntegrallyClosed A] [Algebra.IsIntegral A S]
    (hpos : let := FractionRing.liftAlgebra A (FractionRing S)
      0 < Module.finrank (FractionRing A) (FractionRing S))
    (hfin : let := FractionRing.liftAlgebra A (FractionRing S)
      Module.finrank (FractionRing A) (FractionRing S) ≤ Nat.card G) :
    A = FixedPoints.subalgebra k S G := by
  let R := FixedPoints.subalgebra k S G
  let instAS := FractionRing.liftAlgebra A (FractionRing S)
  let instRS := FractionRing.liftAlgebra R (FractionRing S)
  let inc : A →+* R := (Subalgebra.inclusion hAR).toRingHom
  have hAFR_inj : Function.Injective ((algebraMap R (FractionRing R)).comp inc) :=
    (IsFractionRing.injective R (FractionRing R)).comp fun _ _ hxy ↦
      Subtype.ext (congrArg (Subtype.val : R → S) hxy)
  let fAR : FractionRing A →+* FractionRing R := IsFractionRing.lift hAFR_inj
  let instKR : Algebra (FractionRing A) (FractionRing R) := fAR.toAlgebra
  have hstAS := FractionRing.isScalarTower_liftAlgebra A (FractionRing S)
  have hstRS := FractionRing.isScalarTower_liftAlgebra R (FractionRing S)
  have hcomp : (algebraMap (FractionRing R) (FractionRing S)).comp fAR =
      algebraMap (FractionRing A) (FractionRing S) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors A)
    ext a
    simp only [RingHom.comp_apply, IsFractionRing.lift_algebraMap, fAR, inc]
    rw [← IsScalarTower.algebraMap_apply R (FractionRing R) (FractionRing S),
      ← IsScalarTower.algebraMap_apply A (FractionRing A) (FractionRing S)]
    rfl
  have : IsScalarTower (FractionRing A) (FractionRing R) (FractionRing S) :=
    .of_algebraMap_eq' hcomp.symm
  have : FaithfulSMul (FractionRing A) (FractionRing S) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (RingHom.injective (algebraMap (FractionRing A) (FractionRing S)))
  refine le_antisymm hAR fun r hr ↦ ?_
  obtain ⟨z, hz⟩ := finrank_intermediate_eq_one_range (KA := FractionRing A) (KR := FractionRing R)
    (L := FractionRing S) hpos finrank_fractionRing_eq_card hfin Nat.card_pos
    (algebraMap R (FractionRing R) ⟨r, hr⟩)
  have hfz : algebraMap (FractionRing A) (FractionRing S) z = algebraMap S (FractionRing S) r := by
    rw [← hcomp, RingHom.comp_apply, show fAR z = algebraMap (FractionRing A) (FractionRing R) z
      from rfl, hz, ← IsScalarTower.algebraMap_apply R (FractionRing R) (FractionRing S)]
    rfl
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 <|
    (isIntegral_algebraMap_iff (R := A) (A := FractionRing A) (B := FractionRing S)).1
      (hfz ▸ (Algebra.IsIntegral.isIntegral (R := A) r).algebraMap)
  have har : (a : S) = r := by
    apply IsFractionRing.injective S (FractionRing S)
    change algebraMap S (FractionRing S) (algebraMap A S a) = algebraMap S (FractionRing S) r
    rw [← IsScalarTower.algebraMap_apply A S (FractionRing S),
      IsScalarTower.algebraMap_apply A (FractionRing A) (FractionRing S), ha, hfz]
  exact har ▸ a.2

end FractionRing

end FixedPoints
