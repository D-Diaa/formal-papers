/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import PaperLib.RingTheory.GradedResolution.PureDiagram

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Monic

/-!
# Boij–Söderberg Chain Decompositions, Simplicial Cones, and Multiplicity Bounds

Building on `PaperLib.RingTheory.GradedResolution.PureDiagram`, this module establishes the
simplicial chain-cone structure and multiplicity inequalities of Boij–Söderberg theory inside
`TauCeti.Bigraded.RatSeries`, proved under standard Lean axioms:

1. **Simplicial chain decomposition and cone intersections**: `ℚ`-linear independence of canonical
   pure diagrams along chains, greedy minimal-shift extraction of the initial degree sequence and
   its positive weight, uniqueness of positive chain decompositions, and compatibility of
   `ℚ≥0`-cones under chain intersection (`cone(π(C₁)) ⊓ cone(π(C₂)) = cone(π(C₁ ∩ C₂))`).
2. **Huneke–Miller and Boij–Söderberg multiplicity bounds**: evaluation of the normalized `c`-th
   alternating moment functional `momentFunctional c d₀` on pure diagrams, the general
   variable-length chain upper bound, and sharp two-sided constant-length multiplicity bounds
   with equality characterized by `t = 1`.

## Main definitions

* `PaperLib.Bigraded.IsChainDecomposable`: positive rational linear combinations of pure diagrams
  along strictly increasing finite chains of degree sequences.
* `PaperLib.Bigraded.momentFunctional`: the normalized `c`-th alternating shifted moment
  functional `RatSeries →ₗ[ℚ] ℚ` anchored at an internal degree `d₀ : ℤ`.

## Main results

* `PaperLib.Bigraded.linearIndependent_pureDiagram_of_isChain`,
  `PaperLib.Bigraded.linearIndependent_pureDiagram_of_strictMono`: `ℚ`-linear independence of pure
  diagrams along arbitrary chains and strictly monotone families.
* `PaperLib.Bigraded.greedy_first_len`, `PaperLib.Bigraded.greedy_first_deg`,
  `PaperLib.Bigraded.greedy_first_weight`, `PaperLib.Bigraded.chain_decomposition_unique`,
  `PaperLib.Bigraded.span_nnrat_pureDiagram_inf`: greedy minimal-shift extraction, uniqueness of
  positive chain decompositions, and simplicial `ℚ≥0`-cone intersection.
* `PaperLib.Bigraded.momentFunctional_pureDiagram_of_lt`,
  `PaperLib.Bigraded.momentFunctional_pureDiagram_self`,
  `PaperLib.Bigraded.momentFunctional_le_of_chain_upper_bound`,
  `PaperLib.Bigraded.momentFunctional_bounds_of_const_len`,
  `PaperLib.Bigraded.momentFunctional_eq_lower_bound_iff`,
  `PaperLib.Bigraded.momentFunctional_eq_upper_bound_iff`: moment evaluations and Huneke–Miller /
  Boij–Söderberg multiplicity bounds with sharpness characterizations.

## References

* M. Boij and J. Söderberg, *Graded Betti numbers of Cohen–Macaulay modules and the multiplicity
  conjecture*, J. Lond. Math. Soc. (2) **78** (2008), no. 1, 85–106, `doi:10.1112/jlms/jdn013`.
* D. Eisenbud and F.-O. Schreyer, *Betti numbers of graded modules and cohomology of vector
  bundles*, J. Amer. Math. Soc. **22** (2009), no. 3, 859–888,
  `doi:10.1090/s0894-0347-08-00620-6`.
* J. Herzog and M. Kühl, *On the Betti numbers of finite pure and linear resolutions*, Comm.
  Algebra **12** (1984), no. 13–14, 1627–1646, `doi:10.1080/00927878408823070`.
* D. Eisenbud, *The Geometry of Syzygies*, Graduate Texts in Mathematics **229**, Springer, 2005,
  `doi:10.1007/b137572`.
* I. Peeva, *Graded Syzygies*, Algebra and Applications **14**, Springer, 2011,
  `doi:10.1007/978-0-85729-177-6`.

## Tags

Boij–Söderberg theory, Betti table, pure diagram, simplicial cone, multiplicity bound
-/

public section

namespace PaperLib.Bigraded

open AddMonoidAlgebra TauCeti.Bigraded

/-! ### Chain linear independence, unique greedy extraction, and simplicial cone intersection -/

private lemma exists_min_of_isChain {α : Type*} [PartialOrder α] {C : Set α}
    (hC : IsChain (· ≤ ·) C) {s : Finset α} (hs : s.Nonempty) (hsC : (s : Set α) ⊆ C) :
    ∃ m ∈ s, ∀ x ∈ s, m ≤ x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦ (Finset.mem_singleton.mp hx).symm.le⟩
    · obtain ⟨m, hmt, hmin⟩ := ih ht (Set.Subset.trans (by simp) hsC)
      rcases hC.total (hsC (Finset.mem_insert_self a t)) (hsC (Finset.mem_insert_of_mem hmt)) with
        ham | hma
      · exact ⟨a, Finset.mem_insert_self a t, fun x hx ↦
          (Finset.mem_insert.mp hx).elim (fun h ↦ h.symm.le) (fun hxt ↦ ham.trans (hmin x hxt))⟩
      · exact ⟨m, Finset.mem_insert_of_mem hmt, fun x hx ↦
          (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hma) (hmin x)⟩

/-- Pure diagrams indexed by any chain `C : Set DegreeSeq` are `ℚ`-linearly independent. -/
theorem linearIndependent_pureDiagram_of_isChain {C : Set DegreeSeq} (hC : IsChain (· ≤ ·) C) :
    LinearIndependent ℚ (fun d : C ↦ pureDiagram d.1) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum m hm
  by_contra hgm
  let s' : Finset C := s.filter (fun x ↦ g x ≠ 0)
  have hm' : m ∈ s' := Finset.mem_filter.mpr ⟨hm, hgm⟩
  have hsum' : ∑ x ∈ s', g x • pureDiagram x.1 = 0 := by
    rw [← hsum]
    refine Finset.sum_subset (Finset.filter_subset (fun x ↦ g x ≠ 0) s) fun x hxs hxnot ↦ ?_
    have hgx : g x = 0 := by
      by_contra hgx; exact hxnot (Finset.mem_filter.mpr ⟨hxs, hgx⟩)
    simp [hgx]
  have sub_C : ∀ u : Finset C, ((u.image Subtype.val : Finset DegreeSeq) : Set DegreeSeq) ⊆ C :=
    fun u _ hd ↦ let ⟨x, _, hx⟩ := Finset.mem_image.mp hd; hx ▸ x.2
  obtain ⟨d₀, hd₀_m, hd₀_min⟩ := exists_min_of_isChain hC ⟨m.1, Finset.mem_image_of_mem _ hm'⟩
    (sub_C s')
  rcases Finset.mem_image.mp hd₀_m with ⟨x₀, hx₀_m, hval₀⟩
  have hgx₀ : g x₀ ≠ 0 := (Finset.mem_filter.mp hx₀_m).2
  rcases (s'.erase x₀).eq_empty_or_nonempty with he | hne
  · have hs'_eq : s' = {x₀} := Finset.ext fun y ↦
      ⟨fun hy ↦ by
        by_cases hyx : y = x₀
        · simp [hyx]
        · exact absurd (Finset.mem_erase.mpr ⟨hyx, hy⟩) (by simp [he]),
      fun hy ↦ (Finset.mem_singleton.mp hy) ▸ hx₀_m⟩
    rw [hs'_eq, Finset.sum_singleton, smul_eq_zero] at hsum'
    exact hsum'.elim hgx₀ (pureDiagram_ne_zero x₀.1)
  · obtain ⟨d₁, hd₁_m, hd₁_min⟩ := exists_min_of_isChain hC (hne.image _) (sub_C (s'.erase x₀))
    rcases Finset.mem_image.mp hd₁_m with ⟨x₁, hx₁_m, hval₁⟩
    have hx₀_lt_x₁ : x₀.1 < x₁.1 := lt_of_le_of_ne
      (hval₀ ▸ hd₀_min x₁.1 (Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hx₁_m)))
      (fun h ↦ (Finset.mem_erase.mp hx₁_m).1 (Subtype.ext h.symm))
    obtain ⟨i, hpos, hzero⟩ := exists_bidegree_coeff_pos_and_zero_of_lt hx₀_lt_x₁
    have hcoeff := congrArg (fun P : RatSeries ↦ P.coeff ((i : ℤ), x₀.1.deg i)) hsum'
    rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, ← Finset.add_sum_erase _ _ hx₀_m] at hcoeff
    have hrest : ∑ x ∈ s'.erase x₀, (g x • pureDiagram x.1).coeff ((i : ℤ), x₀.1.deg i) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
          hzero x.1 (hval₁ ▸ hd₁_min x.1 (Finset.mem_image_of_mem _ hx)), mul_zero]
    rw [hrest, add_zero, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_eq_zero] at hcoeff
    exact hcoeff.elim hgx₀ (ne_of_gt hpos)

/-- Pure diagrams along any strictly monotone family `chain : ι → DegreeSeq` over a linearly
ordered index type `ι` are `ℚ`-linearly independent. -/
theorem linearIndependent_pureDiagram_of_strictMono {ι : Type*} [LinearOrder ι]
    {chain : ι → DegreeSeq} (hchain : StrictMono chain) :
    LinearIndependent ℚ (fun m ↦ pureDiagram (chain m)) := by
  have hC : IsChain (· ≤ ·) (Set.range chain) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact (lt_or_gt_of_ne fun h : i = j ↦ hij (congrArg chain h)).imp
      (fun h ↦ (hchain h).le) (fun h ↦ (hchain h).le)
  exact (linearIndependent_pureDiagram_of_isChain hC).comp
    (fun m ↦ ⟨chain m, Set.mem_range_self m⟩) fun _ _ hij ↦
      hchain.injective (congrArg Subtype.val hij)

/-- A rational bigraded table `β ∈ RatSeries` is **chain-decomposable** if it is a strictly
positive `ℚ`-linear combination of pure diagrams along a strictly increasing finite chain. -/
def IsChainDecomposable (β : RatSeries) : Prop :=
  ∃ (t : ℕ) (chain : Fin t → DegreeSeq) (w : Fin t → ℚ),
    StrictMono chain ∧ (∀ m, 0 < w m) ∧ β = ∑ m, w m • pureDiagram (chain m)

/-- Definitional equation for `IsChainDecomposable`. -/
theorem isChainDecomposable_def (β : RatSeries) :
    IsChainDecomposable β =
      ∃ (t : ℕ) (chain : Fin t → DegreeSeq) (w : Fin t → ℚ),
        StrictMono chain ∧ (∀ m, 0 < w m) ∧ β = ∑ m, w m • pureDiagram (chain m) := by rfl

/-- Characterization of `IsChainDecomposable β` as a strictly positive linear combination of pure
diagrams along a strictly increasing finite chain. -/
@[grind =]
theorem isChainDecomposable_iff (β : RatSeries) :
    IsChainDecomposable β ↔
      ∃ (t : ℕ) (chain : Fin t → DegreeSeq) (w : Fin t → ℚ),
        StrictMono chain ∧ (∀ m, 0 < w m) ∧ β = ∑ m, w m • pureDiagram (chain m) := by
  exact Iff.rfl

/-- The zero Betti table is chain-decomposable via the empty chain. -/
@[simp]
theorem isChainDecomposable_zero : IsChainDecomposable 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp⟩

/-- Every canonical rational pure diagram `pureDiagram d` is chain-decomposable. -/
theorem isChainDecomposable_pureDiagram (d : DegreeSeq) : IsChainDecomposable (pureDiagram d) :=
  ⟨1, fun _ ↦ d, fun _ ↦ 1, fun i j hij ↦ absurd hij (by simp [Fin.eq_zero i, Fin.eq_zero j]),
    fun _ ↦ one_pos, by simp⟩

/-- There exists a nonzero chain-decomposable rational bigraded series. -/
theorem exists_ne_zero_and_isChainDecomposable :
    ∃ β : RatSeries, β ≠ 0 ∧ IsChainDecomposable β :=
  let d := DegreeSeq.ofStrictMono (c := 1) (fun i : Fin 2 ↦ (i : ℤ)) fun _ _ h ↦
    Int.ofNat_lt.mpr h
  ⟨pureDiagram d, pureDiagram_ne_zero d, isChainDecomposable_pureDiagram d⟩

/-- A table supported exclusively in homological degree `1` cannot be chain-decomposable. -/
theorem not_isChainDecomposable_single_one_zero :
    ¬ IsChainDecomposable (single (1, 0) (1 : ℚ)) := by
  rintro ⟨t, chain, w, _, hw, hβ⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have h1 := congrArg (fun P : RatSeries ↦ P.coeff (1, 0)) hβ; simp at h1
  · let m₀ : Fin t := ⟨0, ht⟩
    have h0 := congrArg (fun P : RatSeries ↦ P.coeff (0, (chain m₀).deg 0)) hβ
    have hne : ((1 : ℤ), (0 : ℤ)) ≠ (0, (chain m₀).deg 0) := by simp
    simp only [coeff_single, Finsupp.single_apply, hne, ↓reduceIte, AddMonoidAlgebra.coeff_sum,
      Finset.sum_apply', AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at h0
    have hpos : 0 < ∑ m : Fin t, w m * (pureDiagram (chain m)).coeff (0, (chain m₀).deg 0) :=
      Finset.sum_pos' (fun m _ ↦ mul_nonneg (hw m).le (coeff_pureDiagram_nonneg _ _))
        ⟨m₀, Finset.mem_univ m₀, mul_pos (hw m₀) (coeff_pureDiagram_pos (chain m₀) 0)⟩
    linarith

/-- There exists a rational bigraded series that is not chain-decomposable. -/
theorem exists_not_isChainDecomposable : ∃ β : RatSeries, ¬ IsChainDecomposable β :=
  ⟨single (1, 0) 1, not_isChainDecomposable_single_one_zero⟩

section GreedyAndUniqueness

/-- For any positive-weight combination `β = ∑ m, w m • pureDiagram (chain m)`, the support of `β`
is the union of the supports of the summand pure diagrams. -/
theorem support_coeff_chain_sum {t : ℕ} {chain : Fin t → DegreeSeq} {w : Fin t → ℚ}
    (hw : ∀ m, 0 < w m) :
    (∑ m : Fin t, w m • pureDiagram (chain m)).coeff.support =
      Finset.univ.biUnion (fun m : Fin t ↦ (pureDiagram (chain m)).coeff.support) := by
  ext g
  simp only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun hne ↦ by
      by_contra! hall
      exact hne (Finset.sum_eq_zero fun m _ ↦ by simp [hall m]),
    fun ⟨m₀, hm₀⟩ ↦ ne_of_gt (Finset.sum_pos'
      (fun m _ ↦ mul_nonneg (hw m).le (coeff_pureDiagram_nonneg _ _))
      ⟨m₀, Finset.mem_univ m₀,
        mul_pos (hw m₀) (lt_of_le_of_ne (coeff_pureDiagram_nonneg _ _) (Ne.symm hm₀))⟩)⟩

/-- The set of homological degrees appearing in the support of a nonempty positive chain sum is
nonempty. -/
theorem chain_sum_support_nonempty {t : ℕ} (ht : 0 < t) {chain : Fin t → DegreeSeq}
    {w : Fin t → ℚ} (hw : ∀ m, 0 < w m) :
    ((∑ m : Fin t, w m • pureDiagram (chain m)).coeff.support.image Prod.fst).Nonempty := by
  refine Finset.Nonempty.image ⟨(0, (chain ⟨0, ht⟩).deg 0), ?_⟩ Prod.fst
  rw [support_coeff_chain_sum hw, Finset.mem_biUnion]
  refine ⟨⟨0, ht⟩, Finset.mem_univ _, ?_⟩
  rw [support_coeff_pureDiagram]; exact Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩

/-- **Greedy First-Step Length Extraction**: in any nonempty positive chain combination
`β = ∑ m, w m • pureDiagram (chain m)`, `(chain 0).len` is the maximum homological degree in
`β.coeff.support`. -/
theorem greedy_first_len {t : ℕ} (ht : 0 < t) {chain : Fin t → DegreeSeq}
    (hchain : StrictMono chain) {w : Fin t → ℚ} (hw : ∀ m, 0 < w m) :
    (((chain ⟨0, ht⟩).len : ℤ)) =
      ((∑ m : Fin t, w m • pureDiagram (chain m)).coeff.support.image Prod.fst).max'
        (chain_sum_support_nonempty ht hw) := by
  let m₀ : Fin t := ⟨0, ht⟩
  apply le_antisymm
  · refine Finset.le_max' _ _ (Finset.mem_image (f := Prod.fst) |>.mpr
      ⟨(((chain m₀).len : ℤ), (chain m₀).deg (Fin.last _)), ?_, rfl⟩)
    rw [support_coeff_chain_sum hw, Finset.mem_biUnion]
    refine ⟨m₀, Finset.mem_univ m₀, ?_⟩
    rw [support_coeff_pureDiagram]; exact Finset.mem_image.mpr ⟨Fin.last _, Finset.mem_univ _, rfl⟩
  · refine Finset.max'_le _ _ _ fun x hx ↦ ?_
    rcases Finset.mem_image.mp hx with ⟨g, hg, rfl⟩
    rw [support_coeff_chain_sum hw, Finset.mem_biUnion] at hg
    rcases hg with ⟨m, _, hgm⟩
    rw [support_coeff_pureDiagram, Finset.mem_image] at hgm
    rcases hgm with ⟨j, _, rfl⟩
    have hm₀_le : m₀ ≤ m := Fin.mk_le_mk.mpr (Nat.zero_le m.val)
    dsimp only
    exact_mod_cast le_trans (Nat.le_of_lt_succ j.isLt)
      (DegreeSeq.len_le_of_le (hchain.monotone hm₀_le))

/-- For each homological index `i` of `chain 0`, the internal degrees appearing in column `i` of
the support of a nonempty positive chain sum form a nonempty finite set. -/
theorem chain_sum_col_support_nonempty {t : ℕ} (ht : 0 < t) {chain : Fin t → DegreeSeq}
    {w : Fin t → ℚ} (hw : ∀ m, 0 < w m) (i : Fin ((chain ⟨0, ht⟩).len + 1)) :
    ((((∑ m : Fin t, w m • pureDiagram (chain m)).coeff.support.filter
        (fun g ↦ g.1 = (i : ℤ))).image Prod.snd)).Nonempty := by
  refine Finset.Nonempty.image ⟨((i : ℤ), (chain ⟨0, ht⟩).deg i), ?_⟩ Prod.snd
  rw [Finset.mem_filter, support_coeff_chain_sum hw, Finset.mem_biUnion]
  refine ⟨⟨⟨0, ht⟩, Finset.mem_univ _, ?_⟩, rfl⟩
  rw [support_coeff_pureDiagram]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

/-- **Greedy First-Step Shift Extraction**: in any nonempty positive chain combination
`β = ∑ m, w m • pureDiagram (chain m)`, `(chain 0).deg i` is the minimum internal degree in column
`i` of `β.coeff.support`. -/
theorem greedy_first_deg {t : ℕ} (ht : 0 < t) {chain : Fin t → DegreeSeq}
    (hchain : StrictMono chain) {w : Fin t → ℚ} (hw : ∀ m, 0 < w m)
    (i : Fin ((chain ⟨0, ht⟩).len + 1)) :
    (chain ⟨0, ht⟩).deg i =
      ((((∑ m : Fin t, w m • pureDiagram (chain m)).coeff.support.filter
          (fun g ↦ g.1 = (i : ℤ))).image Prod.snd)).min'
        (chain_sum_col_support_nonempty ht hw i) := by
  let m₀ : Fin t := ⟨0, ht⟩
  apply le_antisymm
  · refine Finset.le_min' _ _ _ fun a ha ↦ ?_
    rcases Finset.mem_image.mp ha with ⟨g, hg, rfl⟩
    rcases Finset.mem_filter.mp hg with ⟨hg_supp, hg1⟩
    rw [support_coeff_chain_sum hw, Finset.mem_biUnion] at hg_supp
    rcases hg_supp with ⟨m, _, hgm⟩
    rw [support_coeff_pureDiagram, Finset.mem_image] at hgm
    rcases hgm with ⟨j, _, rfl⟩
    have hm₀_m : m₀ ≤ m := Fin.mk_le_mk.mpr (Nat.zero_le m.val)
    have hm₀_le : chain m₀ ≤ chain m := hchain.monotone hm₀_m
    have hcast : Fin.castLE (Nat.add_le_add_right (DegreeSeq.len_le_of_le hm₀_le) 1) j = i :=
      Fin.ext (Int.ofNat.inj hg1)
    have hle_j := DegreeSeq.deg_castLE_le_of_le hm₀_le j
    rwa [hcast] at hle_j
  · refine Finset.min'_le _ _ (Finset.mem_image.mpr
      ⟨((i : ℤ), (chain m₀).deg i), ?_, rfl⟩)
    rw [Finset.mem_filter, support_coeff_chain_sum hw, Finset.mem_biUnion]
    refine ⟨⟨m₀, Finset.mem_univ m₀, ?_⟩, rfl⟩
    rw [support_coeff_pureDiagram]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

/-- **Greedy First-Step Weight Extraction**: in any nonempty positive chain combination
`β = ∑ m, w m • pureDiagram (chain m)`, `w 0` equals
`min_{0 ≤ i ≤ (chain 0).len} β_{i, d^{(0)}_i} / π(chain 0)_{i, d^{(0)}_i}`. -/
theorem greedy_first_weight {t : ℕ} (ht : 0 < t) {chain : Fin t → DegreeSeq}
    (hchain : StrictMono chain) {w : Fin t → ℚ} (hw : ∀ m, 0 < w m) :
    w ⟨0, ht⟩ =
      Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin ((chain ⟨0, ht⟩).len + 1) ↦
          (∑ m : Fin t, w m • pureDiagram (chain m)).coeff ((i : ℤ), (chain ⟨0, ht⟩).deg i) /
            (pureDiagram (chain ⟨0, ht⟩)).coeff ((i : ℤ), (chain ⟨0, ht⟩).deg i)) := by
  let m₀ : Fin t := ⟨0, ht⟩
  set β := ∑ m : Fin t, w m • pureDiagram (chain m)
  apply le_antisymm
  · refine (Finset.le_inf'_iff _ _).mpr fun i _ ↦ ?_
    rw [le_div_iff₀ (coeff_pureDiagram_pos (chain m₀) i)]
    have hβ : β.coeff ((i : ℤ), (chain m₀).deg i) =
        w m₀ * (pureDiagram (chain m₀)).coeff ((i : ℤ), (chain m₀).deg i) +
          ∑ m ∈ Finset.univ.erase m₀,
            w m * (pureDiagram (chain m)).coeff ((i : ℤ), (chain m₀).deg i) := by
      simp only [β, AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
        AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m₀)]
    have hrest : 0 ≤ ∑ m ∈ Finset.univ.erase m₀,
        w m * (pureDiagram (chain m)).coeff ((i : ℤ), (chain m₀).deg i) :=
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (hw m).le (coeff_pureDiagram_nonneg _ _)
    linarith
  · by_cases ht1 : t = 1
    · subst ht1
      let z0 : Fin ((chain m₀).len + 1) := 0
      have hden : (pureDiagram (chain m₀)).coeff ((z0 : ℤ), (chain m₀).deg z0) ≠ 0 :=
        ne_of_gt (coeff_pureDiagram_pos (chain m₀) z0)
      have h0 : β.coeff ((z0 : ℤ), (chain m₀).deg z0) /
          (pureDiagram (chain m₀)).coeff ((z0 : ℤ), (chain m₀).deg z0) = w m₀ := by
        have hβ0 : β.coeff ((z0 : ℤ), (chain m₀).deg z0) =
            w m₀ * (pureDiagram (chain m₀)).coeff ((z0 : ℤ), (chain m₀).deg z0) := by
          simp [β, Fin.sum_univ_one, m₀, z0]
        rw [hβ0, mul_div_cancel_right₀ _ hden]
      exact h0 ▸ Finset.inf'_le _ (Finset.mem_univ z0)
    · let m₁ : Fin t := ⟨1, by omega⟩
      obtain ⟨i₀, hpos₀, hzero⟩ :=
        exists_bidegree_coeff_pos_and_zero_of_lt (hchain (Fin.mk_lt_mk.mpr zero_lt_one : m₀ < m₁))
      have hβ_i₀ : β.coeff ((i₀ : ℤ), (chain m₀).deg i₀) /
          (pureDiagram (chain m₀)).coeff ((i₀ : ℤ), (chain m₀).deg i₀) = w m₀ := by
        have hβ_sum : β.coeff ((i₀ : ℤ), (chain m₀).deg i₀) =
            w m₀ * (pureDiagram (chain m₀)).coeff ((i₀ : ℤ), (chain m₀).deg i₀) := by
          simp only [β, AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
            AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m₀), add_eq_left]
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hm₁_le : m₁ ≤ m := by
            change 1 ≤ m.val
            have : m.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hm).1 (Fin.ext h)
            omega
          rw [hzero (chain m) (hchain.monotone hm₁_le), mul_zero]
        rw [hβ_sum, mul_div_cancel_right₀ _ (ne_of_gt hpos₀)]
      exact hβ_i₀ ▸ Finset.inf'_le _ (Finset.mem_univ i₀)

private lemma finset_max'_congr {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α}
    (h : s₁ = s₂) (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty) : s₁.max' h₁ = s₂.max' h₂ := by
  subst h; rfl

private lemma finset_min'_congr {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α}
    (h : s₁ = s₂) (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty) : s₁.min' h₁ = s₂.min' h₂ := by
  subst h; rfl

/-- **Uniqueness of Positive Simplicial Chain Decomposition**: if two strictly increasing chains of
degree sequences with strictly positive rational weights sum to the same Betti table, then they have
equal length and identical chain vertices and weights. -/
theorem chain_decomposition_unique {t₁ t₂ : ℕ}
    {chain₁ : Fin t₁ → DegreeSeq} {chain₂ : Fin t₂ → DegreeSeq}
    {w₁ : Fin t₁ → ℚ} {w₂ : Fin t₂ → ℚ}
    (hchain₁ : StrictMono chain₁) (hchain₂ : StrictMono chain₂)
    (hw₁ : ∀ m, 0 < w₁ m) (hw₂ : ∀ m, 0 < w₂ m)
    (hsum : ∑ m : Fin t₁, w₁ m • pureDiagram (chain₁ m) =
      ∑ m : Fin t₂, w₂ m • pureDiagram (chain₂ m)) :
    ∃ h : t₁ = t₂,
      (∀ m : Fin t₁, chain₁ m = chain₂ (m.cast h)) ∧
        (∀ m : Fin t₁, w₁ m = w₂ (m.cast h)) := by
  induction t₁ generalizing t₂ with
  | zero =>
    rcases Nat.eq_zero_or_pos t₂ with rfl | ht₂
    · exact ⟨rfl, fun m ↦ Fin.elim0 m, fun m ↦ Fin.elim0 m⟩
    · have hne := (chain_sum_support_nonempty ht₂ (chain := chain₂) hw₂).ne_empty
      simp [← hsum] at hne
  | succ k₁ ih =>
    rcases t₂ with _ | k₂
    · have hne := (chain_sum_support_nonempty (Nat.succ_pos k₁) (chain := chain₁) hw₁).ne_empty
      simp [hsum] at hne
    · have ht₁ : 0 < k₁ + 1 := Nat.succ_pos k₁
      have ht₂ : 0 < k₂ + 1 := Nat.succ_pos k₂
      have hlen0 : (chain₁ 0).len = (chain₂ 0).len := by
        have hmax := finset_max'_congr
          (congrArg (fun P : RatSeries ↦ P.coeff.support.image Prod.fst) hsum)
          (chain_sum_support_nonempty ht₁ hw₁) (chain_sum_support_nonempty ht₂ hw₂)
        exact Int.ofNat.inj ((greedy_first_len ht₁ hchain₁ hw₁).trans
          (hmax.trans (greedy_first_len ht₂ hchain₂ hw₂).symm))
      have hchain0 : chain₁ 0 = chain₂ 0 := by
        refine DegreeSeq.eq_of_len_eq hlen0 fun i ↦ ?_
        let i' : Fin ((chain₂ 0).len + 1) := i.cast (congrArg (· + 1) hlen0)
        have hset : ((∑ m : Fin (k₁ + 1), w₁ m • pureDiagram (chain₁ m)).coeff.support.filter
            (fun g ↦ g.1 = (i : ℤ))).image Prod.snd =
          ((∑ m : Fin (k₂ + 1), w₂ m • pureDiagram (chain₂ m)).coeff.support.filter
            (fun g ↦ g.1 = (i' : ℤ))).image Prod.snd := by
          rw [hsum]; rfl
        have hmin := finset_min'_congr hset
          (chain_sum_col_support_nonempty ht₁ hw₁ i) (chain_sum_col_support_nonempty ht₂ hw₂ i')
        exact (greedy_first_deg ht₁ hchain₁ hw₁ i).trans
          (hmin.trans (greedy_first_deg ht₂ hchain₂ hw₂ i').symm)
      have hw0 : w₁ 0 = w₂ 0 := by
        have hg₁ := greedy_first_weight ht₁ hchain₁ hw₁
        have hg₂ := greedy_first_weight ht₂ hchain₂ hw₂
        change w₁ 0 = _ at hg₁; change w₂ 0 = _ at hg₂
        rw [hg₁, hg₂]
        have h01 : (⟨0, ht₁⟩ : Fin (k₁ + 1)) = 0 := rfl
        have h02 : (⟨0, ht₂⟩ : Fin (k₂ + 1)) = 0 := rfl
        rw [h01, h02]
        rcases h1 : chain₁ 0 with ⟨⟨c₁, d₁⟩⟩; rcases h2 : chain₂ 0 with ⟨⟨c₂, d₂⟩⟩
        have hc12 : (⟨⟨c₁, d₁⟩⟩ : DegreeSeq) = ⟨⟨c₂, d₂⟩⟩ := h1 ▸ h2 ▸ hchain0
        cases hc12
        rw [hsum]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, hchain0, hw0, add_right_inj] at hsum
      obtain ⟨hk, hc_tail, hw_tail⟩ := ih (hchain₁.comp Fin.strictMono_succ)
        (hchain₂.comp Fin.strictMono_succ) (fun m ↦ hw₁ m.succ) (fun m ↦ hw₂ m.succ) hsum
      subst hk
      exact ⟨rfl, fun m ↦ Fin.cases hchain0 (fun j ↦ by simpa using hc_tail j) m,
        fun m ↦ Fin.cases hw0 (fun j ↦ by simpa using hw_tail j) m⟩

private lemma exists_strictMono_fin_of_finset_isChain {C : Set DegreeSeq}
    (hC : IsChain (· ≤ ·) C) (s : Finset DegreeSeq) (hsC : (s : Set DegreeSeq) ⊆ C) :
    ∃ f : Fin s.card → DegreeSeq, StrictMono f ∧ ∀ d, d ∈ s ↔ ∃ m, f m = d := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, s.card = k := ⟨s.card, rfl⟩
  induction k generalizing s with
  | zero =>
    have hs0 : s = ∅ := Finset.card_eq_zero.mp hk
    subst hs0; exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun _ ↦ by simp⟩
  | succ k ih =>
    obtain ⟨d₀, hd₀_m, hd₀_min⟩ :=
      exists_min_of_isChain hC (Finset.card_pos.mp (hk ▸ Nat.succ_pos k)) hsC
    let s' := s.erase d₀
    have hs'_card : s'.card = k := by rw [Finset.card_erase_of_mem hd₀_m, hk, Nat.add_sub_cancel]
    obtain ⟨f', hf'_mono, hf'_mem⟩ :=
      ih s' (Set.Subset.trans (fun _ hx ↦ Finset.mem_of_mem_erase hx) hsC) hs'_card
    let f : Fin (k + 1) → DegreeSeq
      | ⟨0, _⟩ => d₀
      | ⟨j + 1, hj⟩ => f' ⟨j, hs'_card ▸ Nat.lt_of_succ_lt_succ hj⟩
    have hf_strict : StrictMono f := by
      rintro ⟨_ | i, hi⟩ ⟨_ | j, hj⟩ hij
      · exact absurd hij (lt_irrefl _)
      · have hj' : f' ⟨j, hs'_card ▸ Nat.lt_of_succ_lt_succ hj⟩ ∈ s' := (hf'_mem _).mpr ⟨_, rfl⟩
        exact lt_of_le_of_ne (hd₀_min _ (Finset.mem_of_mem_erase hj'))
          (Finset.mem_erase.mp hj').1.symm
      · exact absurd (Fin.lt_def.mp hij) (Nat.not_lt_zero _)
      · exact hf'_mono (Fin.mk_lt_mk.mpr (Nat.lt_of_succ_lt_succ (Fin.lt_def.mp hij)))
    refine ⟨fun m ↦ f (m.cast hk),
      hf_strict.comp (Fin.castOrderIso hk).strictMono, fun d ↦ ⟨?_, ?_⟩⟩
    · intro hd
      by_cases hdd₀ : d = d₀
      · exact hdd₀ ▸ ⟨⟨0, hk ▸ Nat.succ_pos k⟩, rfl⟩
      · obtain ⟨⟨j, hj⟩, rfl⟩ := (hf'_mem d).mp (Finset.mem_erase.mpr ⟨hdd₀, hd⟩)
        exact ⟨⟨j + 1, hk ▸ Nat.succ_lt_succ (hs'_card ▸ hj)⟩, rfl⟩
    · rintro ⟨m, rfl⟩
      change f (m.cast hk) ∈ s
      rcases m.cast hk with ⟨_ | j, _⟩
      · exact hd₀_m
      · exact Finset.mem_of_mem_erase ((hf'_mem _).mpr ⟨_, rfl⟩)

private lemma exists_positive_chain_rep_of_mem_span_nnrat {C : Set DegreeSeq}
    (hC : IsChain (· ≤ ·) C) {β : RatSeries}
    (hβ : β ∈ Submodule.span NNRat (pureDiagram '' C)) :
    ∃ (t : ℕ) (chain : Fin t → DegreeSeq) (u : Fin t → NNRat),
      StrictMono chain ∧ (∀ m, 0 < u m) ∧ (∀ m, chain m ∈ C) ∧
        β = ∑ m, (u m : ℚ) • pureDiagram (chain m) := by
  classical
  rw [Submodule.mem_span_image_iff_exists_fun] at hβ
  obtain ⟨s, hsC, c, hc⟩ := hβ
  let s_pos : Finset DegreeSeq := s.attach.filter (fun x ↦ 0 < c x) |>.image Subtype.val
  have hs_pos_C : (s_pos : Set DegreeSeq) ⊆ C := fun d hd ↦
    let ⟨x, _, hx⟩ := Finset.mem_image.mp hd; hx ▸ hsC x.2
  let w_map : DegreeSeq → NNRat := fun d ↦ if hd : d ∈ s then c ⟨d, hd⟩ else 0
  have hβ_sum : β = ∑ d ∈ s_pos, (w_map d : ℚ) • pureDiagram d := by
    rw [← hc]
    have h1 : (∑ x : s, c x • pureDiagram x.1) = ∑ x ∈ s.attach, (c x : ℚ) • pureDiagram x.1 :=
      Finset.sum_congr rfl fun x _ ↦ (NNRat.cast_smul_eq_nnqsmul ℚ (c x) (pureDiagram x.1)).symm
    have h2 : (∑ x ∈ s.attach, (c x : ℚ) • pureDiagram x.1) =
        ∑ x ∈ s.attach.filter (fun x ↦ 0 < c x), (c x : ℚ) • pureDiagram x.1 :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun x _ hxnot ↦ by
        have hcx : c x = 0 := le_antisymm (not_lt.mp (by simpa using hxnot)) zero_le
        simp [hcx]).symm
    rw [h1, h2, Finset.sum_image fun _ _ _ _ hxy ↦ Subtype.ext hxy]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [w_map, x.2]
  obtain ⟨chain, hchain, hmem⟩ := exists_strictMono_fin_of_finset_isChain hC s_pos hs_pos_C
  refine ⟨s_pos.card, chain, fun m ↦ w_map (chain m), hchain, fun m ↦ ?_,
    fun m ↦ hs_pos_C ((hmem (chain m)).mpr ⟨m, rfl⟩), ?_⟩
  · rcases Finset.mem_image.mp ((hmem (chain m)).mpr ⟨m, rfl⟩) with ⟨x, hx_f, hval⟩
    simpa [w_map, ← hval, x.2] using (Finset.mem_filter.mp hx_f).2
  · rw [hβ_sum]
    exact (Finset.sum_nbij chain (fun m _ ↦ (hmem _).mpr ⟨m, rfl⟩)
      (fun _ _ _ _ hij ↦ hchain.injective hij)
      (fun d hd ↦ let ⟨m, hm⟩ := (hmem d).mp hd; ⟨m, Finset.mem_univ m, hm⟩)
      (fun _ _ ↦ rfl)).symm

/-- **Simplicial Cone Intersection**: for any two chains `C₁, C₂ : Set DegreeSeq`,
`cone_{ℚ≥0}(π(C₁)) ⊓ cone_{ℚ≥0}(π(C₂)) = cone_{ℚ≥0}(π(C₁ ∩ C₂))`. -/
theorem span_nnrat_pureDiagram_inf {C₁ C₂ : Set DegreeSeq}
    (hC₁ : IsChain (· ≤ ·) C₁) (hC₂ : IsChain (· ≤ ·) C₂) :
    Submodule.span NNRat (pureDiagram '' C₁) ⊓ Submodule.span NNRat (pureDiagram '' C₂) =
      Submodule.span NNRat (pureDiagram '' (C₁ ∩ C₂)) := by
  refine le_antisymm (fun β ⟨hβ₁, hβ₂⟩ ↦ ?_)
    (le_inf (Submodule.span_mono (Set.image_mono Set.inter_subset_left))
      (Submodule.span_mono (Set.image_mono Set.inter_subset_right)))
  obtain ⟨t₁, chain₁, u₁, hmono₁, hu₁, hmem₁, hsum₁⟩ :=
    exists_positive_chain_rep_of_mem_span_nnrat hC₁ hβ₁
  obtain ⟨t₂, chain₂, u₂, hmono₂, hu₂, hmem₂, hsum₂⟩ :=
    exists_positive_chain_rep_of_mem_span_nnrat hC₂ hβ₂
  obtain ⟨ht, hchain_eq, _⟩ := chain_decomposition_unique hmono₁ hmono₂
    (fun m ↦ by exact_mod_cast hu₁ m) (fun m ↦ by exact_mod_cast hu₂ m) (hsum₁.symm.trans hsum₂)
  rw [hsum₁]
  refine sum_mem fun m _ ↦ ?_
  rw [NNRat.cast_smul_eq_nnqsmul ℚ]
  exact Submodule.smul_mem _ (u₁ m)
    (Submodule.subset_span ⟨chain₁ m, ⟨hmem₁ m, hchain_eq m ▸ hmem₂ (m.cast ht)⟩, rfl⟩)

end GreedyAndUniqueness

/-! ### Normalized alternating moment functional and multiplicity bounds -/

section MultiplicityBounds

/-- The normalized `c`-th alternating shifted moment functional `Λ_c : RatSeries →ₗ[ℚ] ℚ` anchored
at internal degree `d₀ : ℤ`. -/
noncomputable def momentFunctional (c : ℕ) (d₀ : ℤ) : RatSeries →ₗ[ℚ] ℚ :=
  ((-1 : ℚ) ^ c / c.factorial) •
    (Finsupp.lsum ℚ fun g : ℤ × ℤ ↦
      LinearMap.smulRight (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
        ((-1 : ℚ) ^ g.1.natAbs * ((g.2 - d₀ : ℚ) ^ c))) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

/-- Definitional equation for `momentFunctional`. -/
theorem momentFunctional_def (c : ℕ) (d₀ : ℤ) :
    momentFunctional c d₀ =
      ((-1 : ℚ) ^ c / c.factorial) •
        (Finsupp.lsum ℚ fun g : ℤ × ℤ ↦
          LinearMap.smulRight (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
            ((-1 : ℚ) ^ g.1.natAbs * ((g.2 - d₀ : ℚ) ^ c))) ∘ₗ
          (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap := by rfl

/-- Evaluates `momentFunctional c d₀` on a single bigraded monomial `single g q`. -/
@[simp, grind =]
theorem momentFunctional_single (c : ℕ) (d₀ : ℤ) (g : ℤ × ℤ) (q : ℚ) :
    momentFunctional c d₀ (single g q) =
      ((-1 : ℚ) ^ c / c.factorial) * ((-1 : ℚ) ^ g.1.natAbs * ((g.2 - d₀ : ℚ) ^ c) * q) := by
  simp [momentFunctional, mul_comm q, mul_assoc]

/-- Explicit summation formula for `momentFunctional c d₀ β` over `β.coeff.support`. -/
theorem momentFunctional_apply (c : ℕ) (d₀ : ℤ) (β : RatSeries) :
    momentFunctional c d₀ β =
      ((-1 : ℚ) ^ c / c.factorial) *
        ∑ g ∈ β.coeff.support, (-1 : ℚ) ^ g.1.natAbs * ((g.2 - d₀ : ℚ) ^ c) * β.coeff g := by
  simp only [momentFunctional, LinearMap.smul_apply, LinearMap.comp_apply,
    Finsupp.lsum_apply, LinearMap.smulRight_apply, LinearMap.id_apply, smul_eq_mul, Finsupp.sum]
  refine congrArg _ (Finset.sum_congr rfl fun g _ ↦ ?_)
  change β.coeff g * ((-1 : ℚ) ^ g.1.natAbs * ((g.2 - d₀ : ℚ) ^ c)) =
    (-1 : ℚ) ^ g.1.natAbs * ((g.2 - d₀ : ℚ) ^ c) * β.coeff g
  ring

private lemma sum_shifted_pow_pureDiagram (c : ℕ) (d₀ : ℤ) (d : DegreeSeq) (hc : c ≤ d.len) :
    ∑ i : Fin (d.len + 1),
        (-1 : ℚ) ^ ((i : ℤ)).natAbs * ((d.deg i - d₀ : ℚ) ^ c) * pureDiagramWeight d.deg i =
      if c = d.len then (-1 : ℚ) ^ d.len else 0 := by
  let P : Polynomial ℚ := (Polynomial.X - Polynomial.C (d₀ : ℚ)) ^ c
  have hP_monic : P.Monic := (Polynomial.monic_X_sub_C (d₀ : ℚ)).pow c
  have hP_deg_eq : P.degree = (c : WithBot ℕ) := by
    rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C]; simp
  have hP_natDeg : P.natDegree = c := Polynomial.natDegree_eq_of_degree_eq_some hP_deg_eq
  have hP_deg : P.degree < (d.len + 1 : ℕ) := by
    rw [hP_deg_eq]; exact_mod_cast Nat.lt_succ_of_le hc
  have hsum := sum_eval_mul_coeff_pureDiagram d hP_deg
  have hmatch : (∑ i : Fin (d.len + 1),
      (-1 : ℚ) ^ ((i : ℤ)).natAbs * ((d.deg i - d₀ : ℚ) ^ c) * pureDiagramWeight d.deg i) =
    ∑ i : Fin (d.len + 1),
      (-1 : ℚ) ^ (i : ℕ) * P.eval (d.deg i : ℚ) * (pureDiagram d).coeff ((i : ℤ), d.deg i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp [P, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
  rw [hmatch, hsum]
  rcases lt_or_eq_of_le hc with hlt | rfl
  · simp [ne_of_lt hlt, Polynomial.coeff_eq_zero_of_natDegree_lt (hP_natDeg ▸ hlt)]
  · simp [← hP_natDeg, hP_monic.coeff_natDegree]

/-- On any pure diagram of length strictly greater than `c`, `momentFunctional c d₀` vanishes. -/
theorem momentFunctional_pureDiagram_of_lt {c : ℕ} (d₀ : ℤ) {d : DegreeSeq} (hc : c < d.len) :
    momentFunctional c d₀ (pureDiagram d) = 0 := by
  rw [pureDiagram_def, map_sum]
  simp only [momentFunctional_single, ← Finset.mul_sum,
    sum_shifted_pow_pureDiagram c d₀ d hc.le, ne_of_lt hc, ↓reduceIte, mul_zero]

/-- On any pure diagram of length `c`, `momentFunctional c d₀` evaluates to `1 / c!`. -/
@[simp, grind =]
theorem momentFunctional_pureDiagram_self (d₀ : ℤ) (d : DegreeSeq) :
    momentFunctional d.len d₀ (pureDiagram d) = 1 / (d.len.factorial : ℚ) := by
  rw [pureDiagram_def, map_sum]
  simp only [momentFunctional_single, ← Finset.mul_sum,
    sum_shifted_pow_pureDiagram d.len d₀ d le_rfl, ↓reduceIte]
  have hsq : (-1 : ℚ) ^ d.len * (-1 : ℚ) ^ d.len = 1 := by rw [← mul_pow]; norm_num
  calc
    (-1 : ℚ) ^ d.len / d.len.factorial * (-1 : ℚ) ^ d.len
      = ((-1 : ℚ) ^ d.len * (-1 : ℚ) ^ d.len) / d.len.factorial := by ring
    _ = 1 / d.len.factorial := by rw [hsq]

/-- When `d_0 = d₀`, `(pureDiagram d).coeff (0, d₀) = (∏_{i = 1}^{d.len} (d_i - d₀))⁻¹`. -/
theorem coeff_pureDiagram_zero_eq_inv_prod_succ {d : DegreeSeq} {d₀ : ℤ} (hd₀ : d.deg 0 = d₀) :
    (pureDiagram d).coeff (0, d₀) = (∏ i : Fin d.len, ((d.deg i.succ : ℚ) - d₀))⁻¹ := by
  have h0 : ((0 : ℤ), d.deg 0) = (((0 : Fin (d.len + 1)) : ℤ), d.deg 0) := rfl
  rw [← hd₀, h0, coeff_pureDiagram_at, pureDiagramWeight_def, Finset.prod_inv_distrib]
  congr 1
  have hmap : (Finset.univ : Finset (Fin (d.len + 1))).erase 0 =
      (Finset.univ : Finset (Fin d.len)).map ⟨Fin.succ, Fin.succ_injective d.len⟩ := by
    ext r; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hr0 ↦ by obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hr0; exact ⟨j, trivial, rfl⟩,
      fun ⟨j, _, hj⟩ ↦ hj ▸ Fin.succ_ne_zero j⟩
  rw [hmap, Finset.prod_map]
  exact Finset.prod_congr rfl fun j _ ↦
    abs_of_pos (sub_pos.mpr (by exact_mod_cast d.deg.lt_iff_lt.mpr (Fin.succ_pos j)))

/-- **Huneke–Miller / Boij–Söderberg Multiplicity Upper Bound**: for any positive chain combination
`β = ∑ m, w m • pureDiagram (chain m)` (`t ≥ 1`) anchored at `d^{(m)}_0 = d₀` with minimum chain
length `c = (chain (t - 1)).len`, if `M : Fin c → ℤ` bounds `(chain m).degAt hm i.succ ≤ M i` for
every length-`c` vertex, then `Λ_c(β) ≤ (β_{0, d₀} / c!) ∏_{i = 0}^{c - 1} (M_i - d₀)`. -/
theorem momentFunctional_le_of_chain_upper_bound {t : ℕ} (ht : 0 < t)
    {chain : Fin t → DegreeSeq} (hchain : StrictMono chain)
    {w : Fin t → ℚ} (hw : ∀ m, 0 < w m)
    {d₀ : ℤ} (hd₀ : ∀ m, (chain m).deg 0 = d₀)
    {M : Fin (chain ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩).len → ℤ}
    (hM : ∀ (m : Fin t)
      (hm : (chain m).len = (chain ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩).len)
      (i : Fin (chain ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩).len),
      (chain m).degAt hm i.succ ≤ M i) :
    let c := (chain ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩).len
    let β := ∑ m : Fin t, w m • pureDiagram (chain m)
    momentFunctional c d₀ β ≤ (β.coeff (0, d₀) / c.factorial) * ∏ i : Fin c, (M i - d₀ : ℚ) := by
  intro c β
  let m_last : Fin t := ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩
  have hM_pos : 0 < ∏ i : Fin c, (M i - d₀ : ℚ) := by
    refine Finset.prod_pos fun i _ ↦ sub_pos.mpr ?_
    have hlt : d₀ < (chain m_last).deg i.succ :=
      hd₀ m_last ▸ (chain m_last).deg.lt_iff_lt.mpr (Fin.succ_pos i)
    have hle : (chain m_last).deg i.succ ≤ M i := hM m_last rfl i
    exact_mod_cast hlt.trans_le hle
  have hfac_pos : (0 : ℚ) < c.factorial := by exact_mod_cast Nat.factorial_pos c
  simp only [β, map_sum, map_smul, AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hc_le_m : c ≤ (chain m).len :=
    DegreeSeq.len_le_of_le (hchain.monotone (by change m.val ≤ t - 1; omega))
  rcases lt_or_eq_of_le hc_le_m with hc_lt | hc_eq
  · rw [momentFunctional_pureDiagram_of_lt d₀ hc_lt, mul_zero]
    have h0_pos : 0 < (pureDiagram (chain m)).coeff (0, d₀) :=
      hd₀ m ▸ coeff_pureDiagram_pos (chain m) 0
    exact mul_nonneg (div_nonneg (mul_nonneg (hw m).le h0_pos.le) hfac_pos.le) hM_pos.le
  · have hmom : momentFunctional c d₀ (pureDiagram (chain m)) = 1 / (c.factorial : ℚ) := by
      rw [hc_eq]; exact momentFunctional_pureDiagram_self d₀ (chain m)
    rw [hmom, coeff_pureDiagram_zero_eq_inv_prod_succ (hd₀ m)]
    let f : Fin c → ℚ := fun i ↦ ((chain m).degAt hc_eq.symm i.succ : ℚ) - d₀
    have hreindex : (∏ j : Fin (chain m).len, (((chain m).deg j.succ : ℚ) - d₀)) =
        ∏ i : Fin c, f i := by
      refine ((Fin.castOrderIso hc_eq).toEquiv.prod_comp
        (fun j : Fin (chain m).len ↦ (((chain m).deg j.succ : ℚ) - d₀))).symm.trans ?_
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [f, DegreeSeq.degAt_def]
      congr 2
    rw [hreindex]
    have hf_pos : ∀ i ∈ (Finset.univ : Finset (Fin c)), 0 < f i := fun i _ ↦ by
      simp only [f, DegreeSeq.degAt_def]
      have hlt : d₀ < (chain m).deg (Fin.cast (congrArg (· + 1) hc_eq) i.succ) :=
        hd₀ m ▸ (chain m).deg.lt_iff_lt.mpr (by simp)
      exact sub_pos.mpr (by exact_mod_cast hlt)
    have hf_le : ∀ i ∈ (Finset.univ : Finset (Fin c)), f i ≤ (M i - d₀ : ℚ) := fun i _ ↦
      sub_le_sub_right (by exact_mod_cast hM m hc_eq.symm i) _
    have hratio : 1 ≤ (∏ i : Fin c, f i)⁻¹ * ∏ i : Fin c, (M i - d₀ : ℚ) :=
      (le_inv_mul_iff₀ (Finset.prod_pos hf_pos)).mpr
        (by simpa using Finset.prod_le_prod₀ (fun i hi ↦ (hf_pos i hi).le) hf_le)
    calc
      w m * (1 / (c.factorial : ℚ)) = (w m / c.factorial) * 1 := by ring
      _ ≤ (w m / c.factorial) * ((∏ i : Fin c, f i)⁻¹ * ∏ i : Fin c, (M i - d₀ : ℚ)) :=
        mul_le_mul_of_nonneg_left hratio (div_nonneg (hw m).le hfac_pos.le)
      _ = (w m * (∏ i : Fin c, f i)⁻¹ / c.factorial) * ∏ i : Fin c, (M i - d₀ : ℚ) := by ring

private lemma degAt_succ_sub_pos {c : ℕ} {d : DegreeSeq} {d₀ : ℤ}
    (hd₀ : d.deg 0 = d₀) (hd : d.len = c) (i : Fin c) :
    (0 : ℚ) < (d.degAt hd i.succ : ℚ) - d₀ := by
  have hlt : d₀ < d.degAt hd i.succ := hd₀ ▸ d.deg.lt_iff_lt.mpr (by simp)
  exact sub_pos.mpr (by exact_mod_cast hlt)

private lemma degAt_succ_sub_mono {c : ℕ} {d₁ d₂ : DegreeSeq} {d₀ : ℤ}
    (hle : d₁ ≤ d₂) (h₁ : d₁.len = c) (h₂ : d₂.len = c) (i : Fin c) :
    ((d₁.degAt h₁ i.succ : ℚ) - d₀) ≤ ((d₂.degAt h₂ i.succ : ℚ) - d₀) := by
  have hdeg := DegreeSeq.deg_castLE_le_of_le hle (Fin.cast (congrArg (· + 1) h₂.symm) i.succ)
  have hidx : Fin.castLE (Nat.add_le_add_right (DegreeSeq.len_le_of_le hle) 1)
      (Fin.cast (congrArg (· + 1) h₂.symm) i.succ) =
      Fin.cast (congrArg (· + 1) h₁.symm) i.succ := by ext; simp
  rw [hidx] at hdeg
  exact sub_le_sub_right (by exact_mod_cast hdeg) _

private lemma const_len_term_lower_le {c : ℕ} {d₀ : ℤ} {d_min d : DegreeSeq} {w : ℚ}
    (hw : 0 < w) (hd₀_min : d_min.deg 0 = d₀) (hle : d_min ≤ d)
    (hmin : d_min.len = c) (hlen : d.len = c) :
    (w * (∏ i : Fin c, ((d.degAt hlen i.succ : ℚ) - d₀))⁻¹ / c.factorial) *
      (∏ i : Fin c, ((d_min.degAt hmin i.succ : ℚ) - d₀)) ≤ w / c.factorial := by
  have hfac : (0 : ℚ) < c.factorial := by exact_mod_cast Nat.factorial_pos c
  have hpos : ∀ i ∈ (Finset.univ : Finset (Fin c)), 0 < ((d_min.degAt hmin i.succ : ℚ) - d₀) :=
    fun i _ ↦ degAt_succ_sub_pos hd₀_min hmin i
  have hmono : ∀ i ∈ (Finset.univ : Finset (Fin c)),
      ((d_min.degAt hmin i.succ : ℚ) - d₀) ≤ ((d.degAt hlen i.succ : ℚ) - d₀) :=
    fun i _ ↦ degAt_succ_sub_mono hle hmin hlen i
  have hf_pos : ∀ i ∈ (Finset.univ : Finset (Fin c)), 0 < ((d.degAt hlen i.succ : ℚ) - d₀) :=
    fun i hi ↦ (hpos i hi).trans_le (hmono i hi)
  have hratio : (∏ i : Fin c, ((d.degAt hlen i.succ : ℚ) - d₀))⁻¹ *
      (∏ i : Fin c, ((d_min.degAt hmin i.succ : ℚ) - d₀)) ≤ 1 :=
    (inv_mul_le_iff₀ (Finset.prod_pos hf_pos)).mpr
      (by simpa using Finset.prod_le_prod₀ (fun i hi ↦ (hpos i hi).le) hmono)
  calc
    (w * (∏ i : Fin c, ((d.degAt hlen i.succ : ℚ) - d₀))⁻¹ / c.factorial) *
        (∏ i : Fin c, ((d_min.degAt hmin i.succ : ℚ) - d₀))
      = (w / c.factorial) * ((∏ i : Fin c, ((d.degAt hlen i.succ : ℚ) - d₀))⁻¹ *
          ∏ i : Fin c, ((d_min.degAt hmin i.succ : ℚ) - d₀)) := by ring
    _ ≤ (w / c.factorial) * 1 := mul_le_mul_of_nonneg_left hratio (div_nonneg hw.le hfac.le)
    _ = w / c.factorial := mul_one _

private lemma const_len_term_upper_le {c : ℕ} {d₀ : ℤ} {d d_max : DegreeSeq} {w : ℚ}
    (hw : 0 < w) (hd₀ : d.deg 0 = d₀) (hle : d ≤ d_max)
    (hlen : d.len = c) (hmax : d_max.len = c) :
    w / c.factorial ≤
      (w * (∏ i : Fin c, ((d.degAt hlen i.succ : ℚ) - d₀))⁻¹ / c.factorial) *
        (∏ i : Fin c, ((d_max.degAt hmax i.succ : ℚ) - d₀)) := by
  have hfac : (0 : ℚ) < c.factorial := by exact_mod_cast Nat.factorial_pos c
  have hf_pos : ∀ i ∈ (Finset.univ : Finset (Fin c)), 0 < ((d.degAt hlen i.succ : ℚ) - d₀) :=
    fun i _ ↦ degAt_succ_sub_pos hd₀ hlen i
  have hmono : ∀ i ∈ (Finset.univ : Finset (Fin c)),
      ((d.degAt hlen i.succ : ℚ) - d₀) ≤ ((d_max.degAt hmax i.succ : ℚ) - d₀) :=
    fun i _ ↦ degAt_succ_sub_mono hle hlen hmax i
  have hratio : 1 ≤ (∏ i : Fin c, ((d.degAt hlen i.succ : ℚ) - d₀))⁻¹ *
      (∏ i : Fin c, ((d_max.degAt hmax i.succ : ℚ) - d₀)) :=
    (le_inv_mul_iff₀ (Finset.prod_pos hf_pos)).mpr
      (by simpa using Finset.prod_le_prod₀ (fun i hi ↦ (hf_pos i hi).le) hmono)
  calc
    w / c.factorial = (w / c.factorial) * 1 := (mul_one _).symm
    _ ≤ (w / c.factorial) * ((∏ i : Fin c, ((d.degAt hlen i.succ : ℚ) - d₀))⁻¹ *
          ∏ i : Fin c, ((d_max.degAt hmax i.succ : ℚ) - d₀)) :=
      mul_le_mul_of_nonneg_left hratio (div_nonneg hw.le hfac.le)
    _ = (w * (∏ i : Fin c, ((d.degAt hlen i.succ : ℚ) - d₀))⁻¹ / c.factorial) *
          (∏ i : Fin c, ((d_max.degAt hmax i.succ : ℚ) - d₀)) := by ring

private lemma const_len_sum_moment {t c : ℕ} {chain : Fin t → DegreeSeq} {w : Fin t → ℚ}
    (d₀ : ℤ) (hlen : ∀ m, (chain m).len = c) :
    momentFunctional c d₀ (∑ m : Fin t, w m • pureDiagram (chain m)) =
      ∑ m : Fin t, w m / (c.factorial : ℚ) := by
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmom : momentFunctional c d₀ (pureDiagram (chain m)) = 1 / (c.factorial : ℚ) := by
    simpa [hlen m] using momentFunctional_pureDiagram_self d₀ (chain m)
  rw [hmom]; ring

private lemma const_len_sum_coeff_zero {t c : ℕ} {chain : Fin t → DegreeSeq} {w : Fin t → ℚ}
    {d₀ : ℤ} (hd₀ : ∀ m, (chain m).deg 0 = d₀) (hlen : ∀ m, (chain m).len = c) :
    (∑ m : Fin t, w m • pureDiagram (chain m)).coeff (0, d₀) =
      ∑ m : Fin t, w m * (∏ i : Fin c, (((chain m).degAt (hlen m) i.succ : ℚ) - d₀))⁻¹ := by
  simp only [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [coeff_pureDiagram_zero_eq_inv_prod_succ (hd₀ m)]; congr 2
  refine ((Fin.castOrderIso (hlen m).symm).toEquiv.prod_comp
    (fun j : Fin (chain m).len ↦ (((chain m).deg j.succ : ℚ) - d₀))).symm.trans ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [DegreeSeq.degAt_def]; congr 2

private lemma exists_succ_lt_of_const_len_lt {c : ℕ} {d₁ d₂ : DegreeSeq} {d₀ : ℤ}
    (hlt : d₁ < d₂) (hd₀₁ : d₁.deg 0 = d₀) (hd₀₂ : d₂.deg 0 = d₀)
    (h₁ : d₁.len = c) (h₂ : d₂.len = c) :
    ∃ i₀ : Fin c, d₁.degAt h₁ i₀.succ < d₂.degAt h₂ i₀.succ := by
  obtain ⟨hlen_le, _, hcases⟩ := DegreeSeq.lt_iff_exists.mp hlt
  rcases hcases with hlen_lt | ⟨j, hj_lt⟩
  · rw [h₁, h₂] at hlen_lt; exact absurd hlen_lt (lt_irrefl c)
  · have hj_ne0 : j ≠ 0 := fun hj0 ↦ by
      subst hj0
      have hcast0 : Fin.castLE (Nat.add_le_add_right hlen_le 1) 0 = 0 := rfl
      rw [hcast0, hd₀₁, hd₀₂] at hj_lt; exact lt_irrefl d₀ hj_lt
    obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj_ne0
    let i₀ : Fin c := j'.cast h₂
    have hidx₁ : Fin.castLE (Nat.add_le_add_right hlen_le 1) j'.succ =
        Fin.cast (congrArg (· + 1) h₁.symm) i₀.succ := by ext; simp [i₀]
    have hidx₂ : j'.succ = Fin.cast (congrArg (· + 1) h₂.symm) i₀.succ := by ext; simp [i₀]
    exact ⟨i₀, by simpa [DegreeSeq.degAt_def, hidx₁, ← hidx₂] using hj_lt⟩

/-- **Two-Sided Boij–Söderberg Multiplicity Bounds**: when every vertex of a nonempty positive chain
decomposition `β = ∑ m, w m • pureDiagram (chain m)` has common length `c` and initial degree `d₀`,
`Λ_c(β)` lies between `(r₀ / c!) ∏ (m_min_i - d₀)` and `(r₀ / c!) ∏ (M_max_i - d₀)`. -/
theorem momentFunctional_bounds_of_const_len {t c : ℕ} (ht : 0 < t)
    {chain : Fin t → DegreeSeq} (hchain : StrictMono chain)
    {w : Fin t → ℚ} (hw : ∀ m, 0 < w m)
    {d₀ : ℤ} (hd₀ : ∀ m, (chain m).deg 0 = d₀)
    (hlen : ∀ m, (chain m).len = c) :
    let β := ∑ m : Fin t, w m • pureDiagram (chain m)
    let m_min : Fin c → ℤ := fun i ↦ (chain ⟨0, ht⟩).degAt (hlen ⟨0, ht⟩) i.succ
    let M_max : Fin c → ℤ := fun i ↦
      (chain ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩).degAt
        (hlen ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩) i.succ
    (β.coeff (0, d₀) / c.factorial) * (∏ i : Fin c, (m_min i - d₀ : ℚ)) ≤
        momentFunctional c d₀ β ∧
      momentFunctional c d₀ β ≤
        (β.coeff (0, d₀) / c.factorial) * (∏ i : Fin c, (M_max i - d₀ : ℚ)) := by
  intro β m_min M_max
  rw [const_len_sum_moment d₀ hlen, const_len_sum_coeff_zero hd₀ hlen,
    Finset.sum_div, Finset.sum_mul, Finset.sum_mul]
  exact ⟨Finset.sum_le_sum fun m _ ↦ const_len_term_lower_le (hw m) (hd₀ ⟨0, ht⟩)
      (hchain.monotone (Fin.mk_le_mk.mpr (Nat.zero_le m.val))) (hlen ⟨0, ht⟩) (hlen m),
    Finset.sum_le_sum fun m _ ↦ const_len_term_upper_le (hw m) (hd₀ m)
      (hchain.monotone (by change m.val ≤ t - 1; omega)) (hlen m) (hlen _)⟩

private lemma const_len_sum_eq_of_one {c : ℕ} {chain : Fin 1 → DegreeSeq} {w : Fin 1 → ℚ}
    {d₀ : ℤ} (hd₀ : ∀ m, (chain m).deg 0 = d₀) (hlen : ∀ m, (chain m).len = c) :
    momentFunctional c d₀ (∑ m : Fin 1, w m • pureDiagram (chain m)) =
      ((∑ m : Fin 1, w m • pureDiagram (chain m)).coeff (0, d₀) / c.factorial) *
        ∏ i : Fin c, (((chain 0).degAt (hlen 0) i.succ : ℚ) - d₀) := by
  rw [const_len_sum_moment d₀ hlen, const_len_sum_coeff_zero hd₀ hlen,
    Fin.sum_univ_one, Fin.sum_univ_one]
  have hprod_ne : (∏ i : Fin c, (((chain 0).degAt (hlen 0) i.succ : ℚ) - d₀)) ≠ 0 :=
    ne_of_gt (Finset.prod_pos fun i _ ↦ degAt_succ_sub_pos (hd₀ 0) (hlen 0) i)
  rw [div_mul_eq_mul_div, mul_assoc, inv_mul_cancel₀ hprod_ne, mul_one]

/-- Equality holds in the Boij–Söderberg lower multiplicity bound for a constant-length chain
decomposition if and only if `t = 1`. -/
theorem momentFunctional_eq_lower_bound_iff {t c : ℕ} (ht : 0 < t)
    {chain : Fin t → DegreeSeq} (hchain : StrictMono chain)
    {w : Fin t → ℚ} (hw : ∀ m, 0 < w m)
    {d₀ : ℤ} (hd₀ : ∀ m, (chain m).deg 0 = d₀)
    (hlen : ∀ m, (chain m).len = c) :
    let β := ∑ m : Fin t, w m • pureDiagram (chain m)
    let m_min : Fin c → ℤ := fun i ↦ (chain ⟨0, ht⟩).degAt (hlen ⟨0, ht⟩) i.succ
    momentFunctional c d₀ β =
      (β.coeff (0, d₀) / c.factorial) * (∏ i : Fin c, (m_min i - d₀ : ℚ)) ↔ t = 1 := by
  intro β m_min
  let m₀ : Fin t := ⟨0, ht⟩
  let m_last : Fin t := ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩
  have hfac : (0 : ℚ) < c.factorial := by exact_mod_cast Nat.factorial_pos c
  constructor
  · intro heq
    by_contra ht_ne
    have hm₀_lt : m₀ < m_last := by change 0 < t - 1; omega
    obtain ⟨i₀, hi₀_lt⟩ := exists_succ_lt_of_const_len_lt (hchain hm₀_lt)
      (hd₀ m₀) (hd₀ m_last) (hlen m₀) (hlen m_last)
    rw [const_len_sum_moment d₀ hlen, const_len_sum_coeff_zero hd₀ hlen,
      Finset.sum_div, Finset.sum_mul] at heq
    have hpos : ∀ i ∈ (Finset.univ : Finset (Fin c)), 0 < (m_min i - d₀ : ℚ) :=
      fun i _ ↦ degAt_succ_sub_pos (hd₀ m₀) (hlen m₀) i
    have hmono : ∀ i ∈ (Finset.univ : Finset (Fin c)),
        (m_min i - d₀ : ℚ) ≤ (((chain m_last).degAt (hlen m_last) i.succ : ℚ) - d₀) :=
      fun i _ ↦ degAt_succ_sub_mono (hchain hm₀_lt).le (hlen m₀) (hlen m_last) i
    have hf_pos : ∀ i ∈ (Finset.univ : Finset (Fin c)),
        0 < (((chain m_last).degAt (hlen m_last) i.succ : ℚ) - d₀) :=
      fun i hi ↦ (hpos i hi).trans_le (hmono i hi)
    have hratio : (∏ i : Fin c, (((chain m_last).degAt (hlen m_last) i.succ : ℚ) - d₀))⁻¹ *
        (∏ i : Fin c, (m_min i - d₀ : ℚ)) < 1 :=
      (inv_mul_lt_iff₀ (Finset.prod_pos hf_pos)).mpr (by
        simpa using Finset.prod_lt_prod₀ hpos hmono
          ⟨i₀, Finset.mem_univ i₀, sub_lt_sub_right (by exact_mod_cast hi₀_lt) _⟩)
    have hlt_last : (w m_last *
        (∏ i : Fin c, (((chain m_last).degAt (hlen m_last) i.succ : ℚ) - d₀))⁻¹ / c.factorial) *
        (∏ i : Fin c, (m_min i - d₀ : ℚ)) < w m_last / c.factorial := by
      calc
        (w m_last * (∏ i : Fin c, (((chain m_last).degAt (hlen m_last) i.succ : ℚ) - d₀))⁻¹ /
            c.factorial) * (∏ i : Fin c, (m_min i - d₀ : ℚ))
          = (w m_last / c.factorial) *
              ((∏ i : Fin c, (((chain m_last).degAt (hlen m_last) i.succ : ℚ) - d₀))⁻¹ *
                ∏ i : Fin c, (m_min i - d₀ : ℚ)) := by ring
        _ < (w m_last / c.factorial) * 1 := mul_lt_mul_of_pos_left hratio (div_pos (hw m_last) hfac)
        _ = w m_last / c.factorial := mul_one _
    exact lt_irrefl _ (heq ▸ Finset.sum_lt_sum
      (fun m _ ↦ const_len_term_lower_le (hw m) (hd₀ m₀)
        (hchain.monotone (Fin.mk_le_mk.mpr (Nat.zero_le m.val))) (hlen m₀) (hlen m))
      ⟨m_last, Finset.mem_univ m_last, hlt_last⟩)
  · rintro rfl
    exact const_len_sum_eq_of_one hd₀ hlen

/-- Equality holds in the Boij–Söderberg upper multiplicity bound for a constant-length chain
decomposition if and only if `t = 1`. -/
theorem momentFunctional_eq_upper_bound_iff {t c : ℕ} (ht : 0 < t)
    {chain : Fin t → DegreeSeq} (hchain : StrictMono chain)
    {w : Fin t → ℚ} (hw : ∀ m, 0 < w m)
    {d₀ : ℤ} (hd₀ : ∀ m, (chain m).deg 0 = d₀)
    (hlen : ∀ m, (chain m).len = c) :
    let β := ∑ m : Fin t, w m • pureDiagram (chain m)
    let M_max : Fin c → ℤ := fun i ↦
      (chain ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩).degAt
        (hlen ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩) i.succ
    momentFunctional c d₀ β =
      (β.coeff (0, d₀) / c.factorial) * (∏ i : Fin c, (M_max i - d₀ : ℚ)) ↔ t = 1 := by
  intro β M_max
  let m₀ : Fin t := ⟨0, ht⟩
  let m_last : Fin t := ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩
  have hfac : (0 : ℚ) < c.factorial := by exact_mod_cast Nat.factorial_pos c
  constructor
  · intro heq
    by_contra ht_ne
    have hm₀_lt : m₀ < m_last := by change 0 < t - 1; omega
    obtain ⟨i₀, hi₀_lt⟩ := exists_succ_lt_of_const_len_lt (hchain hm₀_lt)
      (hd₀ m₀) (hd₀ m_last) (hlen m₀) (hlen m_last)
    rw [const_len_sum_moment d₀ hlen, const_len_sum_coeff_zero hd₀ hlen,
      Finset.sum_div, Finset.sum_mul] at heq
    have hf_pos : ∀ i ∈ (Finset.univ : Finset (Fin c)),
        0 < (((chain m₀).degAt (hlen m₀) i.succ : ℚ) - d₀) :=
      fun i _ ↦ degAt_succ_sub_pos (hd₀ m₀) (hlen m₀) i
    have hmono : ∀ i ∈ (Finset.univ : Finset (Fin c)),
        (((chain m₀).degAt (hlen m₀) i.succ : ℚ) - d₀) ≤ (M_max i - d₀ : ℚ) :=
      fun i _ ↦ degAt_succ_sub_mono (hchain hm₀_lt).le (hlen m₀) (hlen m_last) i
    have hratio : 1 < (∏ i : Fin c, (((chain m₀).degAt (hlen m₀) i.succ : ℚ) - d₀))⁻¹ *
        (∏ i : Fin c, (M_max i - d₀ : ℚ)) :=
      (lt_inv_mul_iff₀ (Finset.prod_pos hf_pos)).mpr (by
        simpa using Finset.prod_lt_prod₀ hf_pos hmono
          ⟨i₀, Finset.mem_univ i₀, sub_lt_sub_right (by exact_mod_cast hi₀_lt) _⟩)
    have hlt_0 : w m₀ / c.factorial <
        (w m₀ * (∏ i : Fin c, (((chain m₀).degAt (hlen m₀) i.succ : ℚ) - d₀))⁻¹ / c.factorial) *
          (∏ i : Fin c, (M_max i - d₀ : ℚ)) := by
      calc
        w m₀ / c.factorial = (w m₀ / c.factorial) * 1 := (mul_one _).symm
        _ < (w m₀ / c.factorial) *
              ((∏ i : Fin c, (((chain m₀).degAt (hlen m₀) i.succ : ℚ) - d₀))⁻¹ *
                ∏ i : Fin c, (M_max i - d₀ : ℚ)) :=
          mul_lt_mul_of_pos_left hratio (div_pos (hw m₀) hfac)
        _ = (w m₀ * (∏ i : Fin c, (((chain m₀).degAt (hlen m₀) i.succ : ℚ) - d₀))⁻¹ / c.factorial) *
              (∏ i : Fin c, (M_max i - d₀ : ℚ)) := by ring
    exact lt_irrefl _ (heq ▸ Finset.sum_lt_sum
      (fun m _ ↦ const_len_term_upper_le (hw m) (hd₀ m)
        (hchain.monotone (by change m.val ≤ t - 1; omega)) (hlen m) (hlen m_last))
      ⟨m₀, Finset.mem_univ m₀, hlt_0⟩)
  · rintro rfl
    exact const_len_sum_eq_of_one hd₀ hlen

end MultiplicityBounds

end PaperLib.Bigraded
