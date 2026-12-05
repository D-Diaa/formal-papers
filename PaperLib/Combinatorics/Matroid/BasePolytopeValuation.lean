/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.BasePolytopeEhrhart
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Finsupp.Defs

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Groemer's Indicator Theorem and Matroid Base Polytope Valuativity

This module proves **Groemer's compact-convex indicator theorem** on finite-dimensional real
vector spaces `α → ℝ` (`[Finite α]`) with its closed-convex intersection corollary, and applies
it to establish **valuativity of matroid base polytope invariants** (rank functions, rank sums,
and basis indicators) under standard Lean axioms, with a concrete `Δ(2, 4)` non-valuativity
witness.

## Main declarations

- Groemer's theorem: `Convex.groemer_indicator_sum_eq_zero`,
  `Convex.indicator_sum_eq_zero_of_equiv`, `Convex.indicator_sum_eq_zero`,
  `Convex.indicator_sum_inter_eq_zero`.
- Valuativity: `Matroid.basePolytope_inter_finset_sum_ge_nonempty_iff`, `Matroid.IsValuative`,
  `Matroid.isValuative_iff_fin`, algebraic closure, `Matroid.isValuative_of_rk_sum`,
  `Matroid.isValuative_rk`, `Matroid.isValuative_isBase_indicator`.
- `Δ(2, 4)` witness: `Matroid.basePolytope_subdivision_fin4_witness`,
  `Matroid.not_isValuative_pair_isBase_fin4`, `Matroid.exists_not_isValuative_fin4`.
-/

public section

open Set Function

/-! ### 1. Groemer's Compact-Convex Indicator Theorem -/

namespace Convex

section Groemer

private lemma sum_eq_zero_of_Icc_indicator_sum_eq_zero {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) (c : ι → ℤ) (hab : ∀ i ∈ s, a i ≤ b i)
    (hφ : ∀ t : ℝ, ∑ i ∈ s, Set.indicator (Set.Icc (a i) (b i)) (fun _ ↦ c i) t = 0) :
    ∑ i ∈ s, c i = 0 := by
  classical
  let P : Finset ℝ := s.image a ∪ s.image b
  have hright : ∀ r : ℝ, ∑ i ∈ s, (if b i = r then c i else 0) = 0 := by
    intro r
    let Pgt : Finset ℝ := P.filter (r < ·)
    let u : ℝ := if h : Pgt.Nonempty then (r + Pgt.min' h) / 2 else r + 1
    have hru : r < u := by
      dsimp [u]; split_ifs with h <;>
        first | linarith [(Finset.mem_filter.mp (Pgt.min'_mem h)).2] | linarith
    have hlt_P : ∀ p ∈ P, r < p → u < p := fun p hp hrp ↦ by
      have hp_gt : p ∈ Pgt := Finset.mem_filter.mpr ⟨hp, hrp⟩
      dsimp [u]; split_ifs with h
      · linarith [Pgt.min'_le p hp_gt, (Finset.mem_filter.mp (Pgt.min'_mem h)).2]
      · exact absurd ⟨p, hp_gt⟩ h
    have hterm : ∀ i ∈ s, (if b i = r then c i else 0) =
        Set.indicator (Set.Icc (a i) (b i)) (fun _ ↦ c i) r -
          Set.indicator (Set.Icc (a i) (b i)) (fun _ ↦ c i) u := fun i hi ↦ by
      rcases lt_trichotomy (b i) r with hlt | heq | hgt
      · simp [show ¬ r ≤ b i by linarith, show ¬ u ≤ b i by linarith, hlt.ne]
      · simp [heq, heq ▸ hab i hi, show ¬ u ≤ r by linarith]
      · have hub := hlt_P (b i) (Finset.mem_union_right _ (Finset.mem_image_of_mem b hi)) hgt
        have ha_iff : a i ≤ u ↔ a i ≤ r := ⟨fun hau ↦ by_contra fun h ↦ by
          push Not at h
          linarith [hlt_P (a i) (Finset.mem_union_left _ (Finset.mem_image_of_mem a hi)) h],
          fun har ↦ har.trans hru.le⟩
        simp [Set.indicator_apply, ha_iff, hgt.le, hub.le, hgt.ne']
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, hφ r, hφ u, sub_zero]
  have hfiber : ∑ r ∈ s.image b, ∑ i ∈ s, (if b i = r then c i else 0) = ∑ i ∈ s, c i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [eq_comm, Finset.mem_image_of_mem b hi]
  exact hfiber ▸ Finset.sum_eq_zero fun r _ ↦ hright r

private lemma isCompact_cons_preimage {d : ℕ} {K : Set (Fin (d + 1) → ℝ)} (hK : IsCompact K)
    (t : ℝ) : IsCompact ((@Fin.cons d (fun _ ↦ ℝ) t) ⁻¹' K) := by
  have heq : (@Fin.cons d (fun _ ↦ ℝ) t) ⁻¹' K =
      Fin.tail '' (K ∩ {x : Fin (d + 1) → ℝ | x 0 = t}) := by
    ext y; simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hy ↦ ⟨_, ⟨hy, by simp⟩, by simp⟩,
      fun ⟨x, ⟨hxK, hx0⟩, hx⟩ ↦ by rwa [← hx, ← hx0, Fin.cons_self_tail]⟩
  exact heq ▸ (hK.inter_right (isClosed_singleton.preimage (continuous_apply 0))).image
    (continuous_pi fun j ↦ continuous_apply j.succ)

private lemma convex_cons_preimage {d : ℕ} {K : Set (Fin (d + 1) → ℝ)} (hK : Convex ℝ K)
    (t : ℝ) : Convex ℝ ((@Fin.cons d (fun _ ↦ ℝ) t) ⁻¹' K) := by
  intro u hu v hv a b ha hb hab
  have hcons : (Fin.cons t (a • u + b • v) : Fin (d + 1) → ℝ) =
      a • Fin.cons t u + b • Fin.cons t v := by
    ext k; refine Fin.cases ?_ (fun j ↦ by simp [Fin.cons_succ]) k
    simp only [Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← add_mul, hab, one_mul]
  exact (hcons.symm ▸ hK hu hv ha hb hab : Fin.cons t (a • u + b • v) ∈ K)

/-- **Groemer's compact-convex indicator theorem** on `Fin d → ℝ`: if finitely many nonempty
compact convex sets `K i` (`i ∈ s`) and integer weights `c i` satisfy
`∑ i ∈ s, Set.indicator (K i) (fun _ ↦ c i) x = 0` for all `x : Fin d → ℝ`, then
`∑ i ∈ s, c i = 0`. -/
theorem groemer_indicator_sum_eq_zero {ι : Type*} {d : ℕ} (s : Finset ι)
    (K : ι → Set (Fin d → ℝ)) (c : ι → ℤ) (hKne : ∀ i ∈ s, (K i).Nonempty)
    (hKcomp : ∀ i ∈ s, IsCompact (K i)) (hKconv : ∀ i ∈ s, Convex ℝ (K i))
    (hsum : ∀ x : Fin d → ℝ, ∑ i ∈ s, Set.indicator (K i) (fun _ ↦ c i) x = 0) :
    ∑ i ∈ s, c i = 0 := by
  classical
  induction d generalizing s c with
  | zero =>
    refine (Finset.sum_congr rfl fun i hi ↦ Set.indicator_of_mem
      (?_ : (0 : Fin 0 → ℝ) ∈ K i) (fun _ ↦ c i)).symm.trans (hsum 0)
    obtain ⟨y, hy⟩ := hKne i hi; exact Subsingleton.elim (0 : Fin 0 → ℝ) y ▸ hy
  | succ d ih =>
    let I : ι → Set ℝ := fun i ↦ (fun x : Fin (d + 1) → ℝ ↦ x 0) '' K i
    let a : ι → ℝ := fun i ↦ sInf (I i)
    let b : ι → ℝ := fun i ↦ sSup (I i)
    have hI_eq : ∀ i ∈ s, I i = Set.Icc (a i) (b i) ∧ a i ≤ b i := fun i hi ↦ by
      have hIne := (hKne i hi).image (fun x : Fin (d + 1) → ℝ ↦ x 0)
      have hIcomp := (hKcomp i hi).image (continuous_apply (0 : Fin (d + 1)))
      have hIconv := (hKconv i hi).linear_image (LinearMap.proj (R := ℝ) (0 : Fin (d + 1)))
      exact ⟨Subset.antisymm
        (fun t ht ↦ ⟨csInf_le hIcomp.bddBelow ht, le_csSup hIcomp.bddAbove ht⟩)
        ((hIconv.isConnected hIne).Icc_subset (hIcomp.sInf_mem hIne) (hIcomp.sSup_mem hIne)),
        le_csSup hIcomp.bddAbove (hIcomp.sInf_mem hIne)⟩
    have hslice_ne : ∀ i ∈ s, ∀ t : ℝ,
        ((@Fin.cons d (fun _ ↦ ℝ) t) ⁻¹' K i).Nonempty ↔ t ∈ Set.Icc (a i) (b i) := by
      intro i hi t; rw [← (hI_eq i hi).1]
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨_, hy, by simp⟩, fun ⟨x, hxK, hx0⟩ ↦
        ⟨Fin.tail x, show Fin.cons t (Fin.tail x) ∈ K i by rwa [← hx0, Fin.cons_self_tail]⟩⟩
    have hφ : ∀ t : ℝ, ∑ i ∈ s, Set.indicator (Set.Icc (a i) (b i)) (fun _ ↦ c i) t = 0 := by
      intro t
      have hih := ih (s.filter fun i ↦ t ∈ Set.Icc (a i) (b i))
        (fun i ↦ (@Fin.cons d (fun _ ↦ ℝ) t) ⁻¹' K i) c
        (fun i hi ↦ (hslice_ne i (Finset.mem_filter.mp hi).1 t).mpr (Finset.mem_filter.mp hi).2)
        (fun i hi ↦ isCompact_cons_preimage (hKcomp i (Finset.mem_filter.mp hi).1) t)
        (fun i hi ↦ convex_cons_preimage (hKconv i (Finset.mem_filter.mp hi).1) t) fun y ↦ by
          rw [Finset.sum_filter]
          refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans (hsum (Fin.cons t y))
          by_cases ht : t ∈ Set.Icc (a i) (b i)
          · simp only [ht, ↓reduceIte]; rfl
          · simp [ht, show Fin.cons t y ∉ K i from fun h ↦ ht ((hslice_ne i hi t).mp ⟨y, h⟩)]
      simpa only [Set.indicator_apply, ← Finset.sum_filter] using hih
    exact sum_eq_zero_of_Icc_indicator_sum_eq_zero s a b c (fun i hi ↦ (hI_eq i hi).2) hφ

/-- Groemer's compact-convex indicator theorem transferred along an equivalence `e : α ≃ Fin d`
to `α → ℝ`. -/
theorem indicator_sum_eq_zero_of_equiv {ι α : Type*} {d : ℕ} (e : α ≃ Fin d)
    (s : Finset ι) (K : ι → Set (α → ℝ)) (c : ι → ℤ)
    (hKne : ∀ i ∈ s, (K i).Nonempty) (hKcomp : ∀ i ∈ s, IsCompact (K i))
    (hKconv : ∀ i ∈ s, Convex ℝ (K i))
    (hsum : ∀ x : α → ℝ, ∑ i ∈ s, Set.indicator (K i) (fun _ ↦ c i) x = 0) :
    ∑ i ∈ s, c i = 0 := by
  let ψ : (α → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun x k ↦ x (e.symm k), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let φ : (Fin d → ℝ) → (α → ℝ) := fun y a ↦ y (e a)
  have hmem : ∀ i (y : Fin d → ℝ), y ∈ ψ '' K i ↔ φ y ∈ K i := fun i y ↦
    ⟨fun ⟨x, hx, hxy⟩ ↦ by convert hx using 1; ext a; simp [← hxy, ψ, φ],
      fun hy ↦ ⟨φ y, hy, by ext k; simp [ψ, φ]⟩⟩
  refine groemer_indicator_sum_eq_zero s (fun i ↦ ψ '' K i) c
    (fun i hi ↦ (hKne i hi).image ψ)
    (fun i hi ↦ (hKcomp i hi).image (continuous_pi fun k ↦ continuous_apply (e.symm k)))
    (fun i hi ↦ (hKconv i hi).linear_image ψ) fun y ↦
    (Finset.sum_congr rfl fun i _ ↦ by
      classical simp [Set.indicator_apply, hmem i y]).trans (hsum (φ y))

/-- Groemer's compact-convex indicator theorem on `α → ℝ` for any `[Finite α]`. -/
theorem indicator_sum_eq_zero {ι α : Type*} [Finite α]
    (s : Finset ι) (K : ι → Set (α → ℝ)) (c : ι → ℤ)
    (hKne : ∀ i ∈ s, (K i).Nonempty) (hKcomp : ∀ i ∈ s, IsCompact (K i))
    (hKconv : ∀ i ∈ s, Convex ℝ (K i))
    (hsum : ∀ x : α → ℝ, ∑ i ∈ s, Set.indicator (K i) (fun _ ↦ c i) x = 0) :
    ∑ i ∈ s, c i = 0 := by
  obtain ⟨d, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  exact indicator_sum_eq_zero_of_equiv e s K c hKne hKcomp hKconv hsum

/-- Intersection corollary of Groemer's theorem: if `K i` (`i ∈ s`) are compact convex subsets of
`α → ℝ` (`[Finite α]`) satisfying `∑ i ∈ s, Set.indicator (K i) (fun _ ↦ c i) x = 0` for all `x`,
and `H` is closed and convex, then the sum of `c i` over those `i ∈ s` for which `K i ∩ H` is
nonempty also vanishes. -/
theorem indicator_sum_inter_eq_zero {ι α : Type*} [Finite α]
    (s : Finset ι) (K : ι → Set (α → ℝ)) (c : ι → ℤ) {H : Set (α → ℝ)}
    [DecidablePred fun i ↦ (K i ∩ H).Nonempty]
    (hKcomp : ∀ i ∈ s, IsCompact (K i)) (hKconv : ∀ i ∈ s, Convex ℝ (K i))
    (hHclosed : IsClosed H) (hHconv : Convex ℝ H)
    (hsum : ∀ x : α → ℝ, ∑ i ∈ s, Set.indicator (K i) (fun _ ↦ c i) x = 0) :
    ∑ i ∈ s with (K i ∩ H).Nonempty, c i = 0 := by
  refine indicator_sum_eq_zero (s.filter fun i ↦ (K i ∩ H).Nonempty) (fun i ↦ K i ∩ H) c
    (fun i hi ↦ (Finset.mem_filter.mp hi).2)
    (fun i hi ↦ (hKcomp i (Finset.mem_filter.mp hi).1).inter_right hHclosed)
    (fun i hi ↦ (hKconv i (Finset.mem_filter.mp hi).1).inter hHconv) fun x ↦ ?_
  by_cases hxH : x ∈ H
  · rw [Finset.sum_filter]; refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (hsum x)
    by_cases hne : (K i ∩ H).Nonempty
    · by_cases hxK : x ∈ K i
      · classical simp [hne, hxH, hxK]
      · classical simp [hne, hxK]
    · classical simp [hne, show x ∉ K i from fun h ↦ hne ⟨x, h, hxH⟩]
  · exact Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (fun (h : x ∈ K i ∩ H) ↦ hxH h.2) _

end Groemer

end Convex

/-! ### 2. Half-Space Intersection and Matroid Base Polytope Valuativity -/

namespace Matroid

section HalfSpaceAndValuative

/-- The base polytope `M.basePolytope` meets the half-space `{x | k ≤ ∑ i ∈ S, x i}` if and
only if `k ≤ M.rk S`. -/
theorem basePolytope_inter_finset_sum_ge_nonempty_iff {α : Type*}
    (M : Matroid α) (S : Finset α) (k : ℕ) :
    (M.basePolytope ∩ {x : α → ℝ | (k : ℝ) ≤ ∑ i ∈ S, x i}).Nonempty ↔
      k ≤ M.rk (S : Set α) := by
  refine ⟨fun ⟨x, _, hkx⟩ ↦
      by exact_mod_cast hkx.trans (sum_subset_le_rk_of_mem_basePolytope S ‹_›),
    fun hk ↦ ?_⟩
  obtain ⟨I, hI⟩ := M.exists_isBasis' (S : Set α)
  obtain ⟨B, hB, hIB⟩ := hI.indep.exists_isBase_superset
  refine ⟨baseIndicator B, baseIndicator_mem_basePolytope hB, ?_⟩
  rw [Set.mem_ofPred_eq, sum_baseIndicator_finset]
  have hcard : I.ncard ≤ (B ∩ (S : Set α)).ncard := Set.ncard_le_ncard
    (Set.subset_inter hIB hI.subset) (S.finite_toSet.subset Set.inter_subset_right)
  rw [← hI.rk_eq_ncard] at hcard; exact_mod_cast hk.trans hcard

/-- A function `f : Matroid α → G` into an additive commutative group is **valuative** on rank-`r`
matroids with ground set `E` if whenever an integer combination `c : Matroid α →₀ ℤ` supported on
matroids with `M.E = E` and `M.rank = r` has identically zero base-polytope indicator sum, one
also has `c.sum (fun M z ↦ z • f M) = 0`. -/
@[expose] def IsValuative {α G : Type*} [AddCommGroup G]
    (E : Set α) (r : ℕ) (f : Matroid α → G) : Prop :=
  ∀ c : Matroid α →₀ ℤ, (∀ M ∈ c.support, M.E = E ∧ M.rank = r) →
    (∀ x : α → ℝ, c.sum (fun M z ↦ Set.indicator M.basePolytope (fun _ ↦ z) x) = 0) →
    c.sum (fun M z ↦ z • f M) = 0

/-- Unfolded definition of `Matroid.IsValuative`. -/
theorem isValuative_def {α G : Type*} [AddCommGroup G] (E : Set α) (r : ℕ) (f : Matroid α → G) :
    IsValuative E r f =
      (∀ c : Matroid α →₀ ℤ, (∀ M ∈ c.support, M.E = E ∧ M.rank = r) →
        (∀ x : α → ℝ, c.sum (fun M z ↦ Set.indicator M.basePolytope (fun _ ↦ z) x) = 0) →
        c.sum (fun M z ↦ z • f M) = 0) := rfl

/-- Finite-family characterization of `Matroid.IsValuative`. -/
theorem isValuative_iff_fin {α G : Type*} [AddCommGroup G]
    (E : Set α) (r : ℕ) (f : Matroid α → G) :
    IsValuative E r f ↔
      ∀ (n : ℕ) (M : Fin n → Matroid α) (z : Fin n → ℤ),
        (∀ i, (M i).E = E ∧ (M i).rank = r) →
        (∀ x : α → ℝ, ∑ i : Fin n, Set.indicator (M i).basePolytope (fun _ ↦ z i) x = 0) →
        ∑ i : Fin n, z i • f (M i) = 0 := by
  classical
  constructor
  · intro hf n M z hMr hsum
    let c : Matroid α →₀ ℤ := ∑ i : Fin n, Finsupp.single (M i) (z i)
    have hsupp : ∀ N ∈ c.support, N.E = E ∧ N.rank = r := fun N hN ↦ by
      rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at hN
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hN
      obtain rfl := Finset.mem_singleton.mp
        (Finsupp.support_single_subset (Finsupp.mem_support_iff.mpr hi))
      exact hMr i
    have hsum_f : c.sum (fun N w ↦ w • f N) = ∑ i : Fin n, z i • f (M i) := by
      rw [Finsupp.sum_finsetSum _ _ _ (fun N ↦ zero_smul ℤ (f N)) (fun N a b ↦ add_smul a b _)]
      exact Finset.sum_congr rfl fun i _ ↦ Finsupp.sum_single_index (zero_smul ℤ (f (M i)))
    refine hsum_f ▸ hf c hsupp fun x ↦ ?_
    rw [Finsupp.sum_finsetSum _ _ _ (fun _ ↦ by simp)
      (fun _ _ _ ↦ by simp only [Set.indicator_apply]; split_ifs <;> simp)]
    exact (Finset.sum_congr rfl fun i _ ↦ Finsupp.sum_single_index (by simp)).trans (hsum x)
  · intro hf c hsupp hsum
    let e : Fin (Fintype.card c.support) ≃ c.support := (Fintype.equivFin c.support).symm
    have h0 := hf _ (fun i ↦ (e i).1) (fun i ↦ c (e i).1) (fun i ↦ hsupp _ (e i).2) fun x ↦ by
      rw [e.sum_comp (fun N : c.support ↦ Set.indicator N.1.basePolytope (fun _ ↦ c N.1) x),
        Finset.sum_coe_sort c.support (fun a ↦ Set.indicator a.basePolytope (fun _ ↦ c a) x)]
      exact hsum x
    rwa [e.sum_comp (fun N : c.support ↦ c N.1 • f N.1),
      Finset.sum_coe_sort c.support (fun a ↦ c a • f a)] at h0

section AlgebraicClosure

variable {α G : Type*} [AddCommGroup G] {E : Set α} {r : ℕ}

/-- The zero function on matroids is valuative. -/
@[simp] theorem isValuative_zero (E : Set α) (r : ℕ) : IsValuative E r (0 : Matroid α → G) :=
  fun c _ _ ↦ by simp [Finsupp.sum]

/-- Pointwise sum of two valuative invariants is valuative. -/
theorem IsValuative.add {f g : Matroid α → G} (hf : IsValuative E r f) (hg : IsValuative E r g) :
    IsValuative E r (f + g) := fun c hsupp hsum ↦ by
  simp only [Pi.add_apply, smul_add, Finsupp.sum_add, hf c hsupp hsum, hg c hsupp hsum, add_zero]

/-- Pointwise negation of a valuative invariant is valuative. -/
theorem IsValuative.neg {f : Matroid α → G} (hf : IsValuative E r f) : IsValuative E r (-f) :=
  fun c hsupp hsum ↦ by
    simp only [Pi.neg_apply, smul_neg, Finsupp.sum_neg, hf c hsupp hsum, neg_zero]

/-- Pointwise difference of two valuative invariants is valuative. -/
theorem IsValuative.sub {f g : Matroid α → G} (hf : IsValuative E r f) (hg : IsValuative E r g) :
    IsValuative E r (f - g) := by rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- Scalar multiple of a valuative invariant is valuative. -/
theorem IsValuative.smul {R : Type*} [Monoid R] [DistribMulAction R G] (a : R)
    {f : Matroid α → G} (hf : IsValuative E r f) : IsValuative E r (fun M ↦ a • f M) :=
  fun c hsupp hsum ↦ by
    let φ : G →+ G := ⟨⟨(a • ·), smul_zero a⟩, smul_add a⟩
    simpa [Finsupp.sum, map_sum, map_zsmul, φ] using congrArg φ (hf c hsupp hsum)

/-- Finite sum of valuative invariants is valuative. -/
theorem IsValuative.sum {ι : Type*} (s : Finset ι) {f : ι → Matroid α → G}
    (hf : ∀ i ∈ s, IsValuative E r (f i)) : IsValuative E r (fun M ↦ ∑ i ∈ s, f i M) :=
  fun c hsupp hsum ↦ by
    simp only [Finsupp.sum, Finset.smul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i hi ↦ hf i hi c hsupp hsum

/-- On a finite ambient type `α`, every constant function is valuative. -/
theorem isValuative_const [Finite α] (E : Set α) (r : ℕ) (g : G) :
    IsValuative E r (fun _ ↦ g) := fun c _ hsum ↦ by
  have hcoeff : ∑ M ∈ c.support, c M = 0 :=
    Convex.indicator_sum_eq_zero c.support (fun M ↦ M.basePolytope) (fun M ↦ c M)
      (fun M _ ↦ basePolytope_nonempty M) (fun M _ ↦ isCompact_basePolytope M)
      (fun M _ ↦ convex_basePolytope M) (fun x ↦ by simpa [Finsupp.sum] using hsum x)
  rw [Finsupp.sum, ← Finset.sum_smul, hcoeff, zero_smul]

end AlgebraicClosure

/-- If `[Finite α]` and `c : Matroid α →₀ ℤ` has vanishing base-polytope indicator sum, then
for every `S : Finset α` and `k : ℕ`, the sum of `c M` over matroids with `M.rk S = k` vanishes. -/
theorem sum_eq_zero_of_rk_eq_of_indicator_sum_eq_zero {α : Type*} [Finite α]
    (c : Matroid α →₀ ℤ) (S : Finset α) (k : ℕ)
    (hsum : ∀ x : α → ℝ,
      c.sum (fun M z ↦ Set.indicator M.basePolytope (fun _ ↦ z) x) = 0) :
    c.sum (fun M z ↦ if M.rk (S : Set α) = k then z else 0) = 0 := by
  classical
  have hge : ∀ m : ℕ, c.sum (fun M z ↦ if m ≤ M.rk (S : Set α) then z else 0) = 0 := fun m ↦ by
    let fS : (α → ℝ) →ₗ[ℝ] ℝ := ⟨⟨fun x ↦ ∑ i ∈ S, x i, fun _ _ ↦ Finset.sum_add_distrib⟩,
      fun _ _ ↦ by simp [Finset.mul_sum]⟩
    have hgro := Convex.indicator_sum_inter_eq_zero c.support (fun M ↦ M.basePolytope)
      (fun M ↦ c M) (H := {x : α → ℝ | (m : ℝ) ≤ ∑ i ∈ S, x i})
      (fun M _ ↦ isCompact_basePolytope M) (fun M _ ↦ convex_basePolytope M)
      (isClosed_le continuous_const (by fun_prop)) (convex_halfSpace_ge fS.isLinear (m : ℝ))
      (fun x ↦ by simpa [Finsupp.sum] using hsum x)
    simpa only [Finsupp.sum, ← Finset.sum_filter,
      basePolytope_inter_finset_sum_ge_nonempty_iff] using hgro
  rw [Finsupp.sum, show ∑ M ∈ c.support, (if M.rk (S : Set α) = k then c M else 0) =
      c.sum (fun M z ↦ if k ≤ M.rk (S : Set α) then z else 0) -
        c.sum (fun M z ↦ if k + 1 ≤ M.rk (S : Set α) then z else 0) by
    rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun M _ ↦ by split_ifs <;> omega, hge k, hge (k + 1), sub_zero]

/-- Any function of `M.rk S` for a fixed finite subset `S : Finset α` is valuative
(`[Finite α]`). -/
theorem isValuative_of_rk {α G : Type*} [Finite α] [AddCommGroup G]
    (E : Set α) (r : ℕ) (S : Finset α) (g : ℕ → G) :
    IsValuative E r (fun M ↦ g (M.rk (S : Set α))) := fun c _ hsum ↦ by
  classical
  rw [Finsupp.sum, ← Finset.sum_fiberwise_of_maps_to (s := c.support)
    (t := c.support.image (fun M ↦ M.rk (S : Set α))) (g := fun M ↦ M.rk (S : Set α))
    (fun _ ↦ Finset.mem_image_of_mem _) (fun M ↦ c M • g (M.rk (S : Set α)))]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [show ∑ M ∈ c.support with M.rk (S : Set α) = k, c M • g (M.rk (S : Set α)) =
      (c.sum fun M z ↦ if M.rk (S : Set α) = k then z else 0) • g k by
    rw [Finsupp.sum, Finset.sum_filter, Finset.sum_smul]
    exact Finset.sum_congr rfl fun M _ ↦ by by_cases hk : M.rk (S : Set α) = k <;> simp [hk],
    sum_eq_zero_of_rk_eq_of_indicator_sum_eq_zero c S k hsum, zero_smul]

/-- Any finite sum `∑ S ∈ ℱ, g S (M.rk S)` is valuative (`[Finite α]`). -/
theorem isValuative_of_rk_finset_sum {α G : Type*} [Finite α] [AddCommGroup G]
    (E : Set α) (r : ℕ) (ℱ : Finset (Finset α)) (g : Finset α → ℕ → G) :
    IsValuative E r (fun M ↦ ∑ S ∈ ℱ, g S (M.rk (S : Set α))) :=
  IsValuative.sum ℱ fun S _ ↦ isValuative_of_rk E r S (g S)

/-- Any sum `∑ S : Finset α, g S (M.rk S)` over all subsets of a finite type `α` is valuative. -/
theorem isValuative_of_rk_sum {α G : Type*} [Fintype α] [AddCommGroup G]
    (E : Set α) (r : ℕ) (g : Finset α → ℕ → G) :
    IsValuative E r (fun M ↦ ∑ S : Finset α, g S (M.rk (S : Set α))) :=
  isValuative_of_rk_finset_sum E r Finset.univ g

/-- The rank function `M ↦ (M.rk S : ℤ)` is valuative (`[Finite α]`). -/
theorem isValuative_rk {α : Type*} [Finite α] (E : Set α) (r : ℕ) (S : Finset α) :
    IsValuative E r (fun M ↦ (M.rk (S : Set α) : ℤ)) :=
  isValuative_of_rk E r S (fun k ↦ (k : ℤ))

/-- The basis indicator `M ↦ Set.indicator {N | N.IsBase B} (fun _ ↦ g) M` is valuative on
rank-`r` matroids with ground set `E` (`[Finite α]`). -/
theorem isValuative_isBase_indicator {α G : Type*} [Finite α] [AddCommGroup G]
    (E : Set α) (r : ℕ) (B : Finset α) (g : G) :
    IsValuative E r
      (fun M ↦ Set.indicator {N : Matroid α | N.IsBase (B : Set α)} (fun _ ↦ g) M) := by
  classical
  by_cases hBr : (B : Set α) ⊆ E ∧ B.card = r
  · refine fun c hsupp hsum ↦ ?_
    have hcongr :
        c.sum (fun M z ↦ z • Set.indicator {N | N.IsBase (B : Set α)} (fun _ ↦ g) M) =
          c.sum (fun M z ↦ z • (if M.rk (B : Set α) = r then g else 0)) := by
      rw [Finsupp.sum, Finsupp.sum]; refine Finset.sum_congr rfl fun M hM ↦ ?_
      obtain ⟨hME, hMr⟩ := hsupp M hM
      have hiff : M.IsBase (B : Set α) ↔ M.rk (B : Set α) = r := by
        refine ⟨fun hB ↦ by rw [hB.indep.rk_eq_ncard, hB.ncard_eq_rank, hMr], fun hrk ↦ ?_⟩
        have : M.Finite := ⟨hME.symm ▸ Set.toFinite E⟩
        obtain ⟨I, hI⟩ := M.exists_isBasis (B : Set α) (hME.symm ▸ hBr.1)
        obtain ⟨B', hB', hBB'⟩ := ((Set.eq_of_subset_of_ncard_le hI.subset
          (by rw [← hI.rk_eq_ncard, hrk, ← hBr.2, Set.ncard_coe_finset])
          B.finite_toSet) ▸ hI.indep).exists_isBase_superset
        rwa [Set.eq_of_subset_of_ncard_le hBB'
          (by rw [hB'.ncard_eq_rank, hMr, ← hBr.2, Set.ncard_coe_finset]) hB'.finite]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hiff]
    exact hcongr.trans (isValuative_of_rk E r B (fun k ↦ if k = r then g else 0) c hsupp hsum)
  · intro c hsupp _; rw [Finsupp.sum]; refine Finset.sum_eq_zero fun M hM ↦ ?_
    obtain ⟨hME, hMr⟩ := hsupp M hM
    dsimp only
    rw [Set.indicator_of_notMem (fun (hB : M.IsBase (B : Set α)) ↦
      hBr ⟨hME ▸ hB.subset_ground, by rw [← Set.ncard_coe_finset B, hB.ncard_eq_rank, hMr]⟩),
      smul_zero]

end HalfSpaceAndValuative

/-! ### 3. Octahedron Subdivision and Non-Valuative Invariants -/

section Fin4Subdivision

private def pair01 : Finset (Fin 4) := {0, 1}

private def pair23 : Finset (Fin 4) := {2, 3}

private lemma disjoint_pair01_pair23 : Disjoint (pair01 : Set (Fin 4)) pair23 := by
  rw [Set.disjoint_left]; intro x; fin_cases x <;> simp [pair01, pair23]

private lemma union_pair01_pair23 : pair01 ∪ pair23 = Finset.univ := by
  ext x; fin_cases x <;> simp [pair01, pair23]

private noncomputable def fin4Split (A B : Finset (Fin 4))
    (hAB : Disjoint (A : Set (Fin 4)) B) : Matroid (Fin 4) :=
  (unifOn (A : Set (Fin 4)) 1).disjointSum (unifOn (B : Set (Fin 4)) 1)
    (by rw [unifOn_ground, unifOn_ground]; exact hAB)

private lemma fin4Split_comm (A B : Finset (Fin 4)) (hAB : Disjoint (A : Set (Fin 4)) B) :
    fin4Split A B hAB = fin4Split B A hAB.symm := by
  refine ext_indep (by simp [fin4Split, Set.union_comm]) fun I _ ↦ ?_
  simp only [fin4Split, disjointSum_indep_iff, unifOn_ground]
  rw [Set.union_comm (A : Set (Fin 4)) B]; tauto

private lemma fin4Split_ground {A B : Finset (Fin 4)} {hAB : Disjoint (A : Set (Fin 4)) B}
    (huniv : A ∪ B = Finset.univ) : (fin4Split A B hAB).E = Set.univ := by
  rw [fin4Split, disjointSum_ground_eq, unifOn_ground, unifOn_ground, ← Finset.coe_union, huniv,
    Finset.coe_univ]

private lemma fin4Split_indep_iff {A B : Finset (Fin 4)} {hAB : Disjoint (A : Set (Fin 4)) B}
    (huniv : A ∪ B = Finset.univ) {I : Set (Fin 4)} :
    (fin4Split A B hAB).Indep I ↔ (I ∩ A).ncard ≤ 1 ∧ (I ∩ B).ncard ≤ 1 := by
  rw [fin4Split, disjointSum_indep_iff, unifOn_indep_iff, unifOn_indep_iff, unifOn_ground,
    unifOn_ground, ← (I ∩ A).toFinite.cast_ncard_eq, ← (I ∩ B).toFinite.cast_ncard_eq]
  norm_cast
  have hIU : I ⊆ ((A ∪ B : Finset (Fin 4)) : Set (Fin 4)) := by rw [huniv]; simp
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1.2, h2.2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨Set.inter_subset_right, h1⟩, ⟨Set.inter_subset_right, h2⟩, hIU⟩⟩

private lemma fin4Split_rk_eq {A B : Finset (Fin 4)} {hAB : Disjoint (A : Set (Fin 4)) B}
    (X : Set (Fin 4)) : (fin4Split A B hAB).rk X =
      min (X ∩ (A : Set (Fin 4))).ncard 1 + min (X ∩ (B : Set (Fin 4))).ncard 1 := by
  rw [fin4Split, disjointSum_rk _ ((unifOn _ 1).isRkFinite_of_finite X.toFinite)
    ((unifOn _ 1).isRkFinite_of_finite X.toFinite), unifOn_rk_eq A.finite_toSet,
    unifOn_rk_eq B.finite_toSet]

private lemma fin4Split_rank {A B : Finset (Fin 4)} {hAB : Disjoint (A : Set (Fin 4)) B}
    (hA : A.card = 2) (hB : B.card = 2) : (fin4Split A B hAB).rank = 2 := by
  have hr1 : ∀ S : Finset (Fin 4), S.card = 2 → (unifOn (S : Set (Fin 4)) 1).rank = 1 :=
    fun S hS ↦ by simp [← rk_ground, unifOn_rk_eq S.finite_toSet, hS]
  rw [fin4Split, disjointSum_rank, hr1 A hA, hr1 B hB]

private lemma fin4Split_isCircuitHyperplane_left {A B : Finset (Fin 4)}
    {hAB : Disjoint (A : Set (Fin 4)) B} (huniv : A ∪ B = Finset.univ)
    (hA : A.card = 2) (hB : B.card = 2) :
    (fin4Split A B hAB).IsCircuitHyperplane (A : Set (Fin 4)) := by
  have hE : (fin4Split A B hAB).E = Set.univ := fin4Split_ground huniv
  have hAnc : (A : Set (Fin 4)).ncard = 2 := by rw [Set.ncard_coe_finset, hA]
  refine ⟨isCircuit_iff_dep_forall_sdiff_singleton_indep.mpr
    ⟨⟨fun hind ↦ by rw [fin4Split_indep_iff huniv, Set.inter_self, hAnc] at hind; omega,
      hE ▸ Set.subset_univ _⟩, fun e he ↦ ?_⟩,
    isHyperplane_iff_rk_add_one_eq_rank.mpr ⟨isFlat_iff_closure_eq.mpr ?_, ?_⟩⟩
  · rw [fin4Split_indep_iff huniv, Set.inter_eq_self_of_subset_left Set.sdiff_subset,
      (hAB.mono_left Set.sdiff_subset).inter_eq, Set.ncard_empty,
      Set.ncard_sdiff_singleton_of_mem he, hAnc]; omega
  · refine Subset.antisymm (fun e he ↦ by_contra fun heA ↦ ?_)
      ((fin4Split A B hAB).subset_closure _ (hE ▸ Set.subset_univ _))
    have heB : e ∈ (B : Set (Fin 4)) :=
      (Finset.mem_union.mp (huniv.symm ▸ Finset.mem_univ e)).resolve_left heA
    have hrk := (mem_closure_iff_rk_insert_eq ((fin4Split _ _ _).isRkFinite_of_finite
      A.finite_toSet) (hE ▸ Set.mem_univ e)).mp he
    have h2 : insert e (A : Set (Fin 4)) ∩ B = {e} := Set.ext fun x ↦
      ⟨fun ⟨hx, hxB⟩ ↦ hx.elim id (fun h ↦ absurd hxB (hAB.notMem_of_mem_left h)),
        fun hx ↦ ⟨Or.inl hx, hx ▸ heB⟩⟩
    simp only [fin4Split_rk_eq, Set.inter_self, hAB.inter_eq, Set.ncard_empty, hAnc,
      Set.inter_eq_self_of_subset_right (Set.subset_insert _ _), h2, Set.ncard_singleton] at hrk
    omega
  · simp [fin4Split_rank hA hB, fin4Split_rk_eq, hAB.inter_eq, hAnc]

private lemma fin4Split_isBase_iff {A B : Finset (Fin 4)} {hAB : Disjoint (A : Set (Fin 4)) B}
    (huniv : A ∪ B = Finset.univ) (hA : A.card = 2) (hB : B.card = 2) {X : Set (Fin 4)} :
    (fin4Split A B hAB).IsBase X ↔ X.ncard = 2 ∧ X ≠ A ∧ X ≠ B := by
  have hle : ∀ S : Finset (Fin 4), S.card = 2 → ((1 : ℕ) : ℕ∞) ≤ (S : Set (Fin 4)).encard :=
    fun S hS ↦ by rw [← S.finite_toSet.cast_ncard_eq, Set.ncard_coe_finset, hS]; norm_cast
  rw [fin4Split, disjointSum_isBase_iff, unifOn_ground, unifOn_ground,
    unifOn_isBase_iff_of_le (hle A hA), unifOn_isBase_iff_of_le (hle B hB),
    ← (X ∩ A).toFinite.cast_ncard_eq, ← (X ∩ B).toFinite.cast_ncard_eq, Nat.cast_inj, Nat.cast_inj]
  have hcard : X.ncard = (X ∩ A).ncard + (X ∩ B).ncard :=
    (congrArg Set.ncard (by rw [← Set.inter_union_distrib_left, ← Finset.coe_union, huniv,
      Finset.coe_univ, Set.inter_univ] : X = (X ∩ A) ∪ (X ∩ B))).trans (Set.ncard_union_eq
      (hAB.mono Set.inter_subset_right Set.inter_subset_right) (X ∩ A).toFinite (X ∩ B).toFinite)
  refine ⟨fun ⟨⟨_, hXA⟩, ⟨_, hXB⟩, _⟩ ↦ ⟨by omega,
      fun h ↦ by subst h; simp [hAB.inter_eq] at hXB,
      fun h ↦ by subst h; simp [hAB.symm.inter_eq] at hXA⟩, fun ⟨hX, hneA, hneB⟩ ↦ ?_⟩
  have ne2 : ∀ S : Finset (Fin 4), S.card = 2 → X ≠ S → (X ∩ S).ncard ≠ 2 := fun S hS hne h ↦
    hne (Set.eq_of_subset_of_ncard_le ((Set.eq_of_subset_of_ncard_le Set.inter_subset_right
      (by rw [Set.ncard_coe_finset, hS, h]) S.finite_toSet) ▸ Set.inter_subset_left)
      (by rw [Set.ncard_coe_finset, hS, hX]) X.toFinite).symm
  have := ne2 A hA hneA; have := ne2 B hB hneB
  exact ⟨⟨Set.inter_subset_right, by omega⟩, ⟨Set.inter_subset_right, by omega⟩,
    by rw [← Finset.coe_union, huniv]; simp⟩

private lemma fin4Split_relax_mem_basePolytope_iff {A B : Finset (Fin 4)}
    {hAB : Disjoint (A : Set (Fin 4)) B} (huniv : A ∪ B = Finset.univ)
    (hA : A.card = 2) (hB : B.card = 2) {x : Fin 4 → ℝ} :
    x ∈ ((fin4Split A B hAB).relax (A : Set (Fin 4))).basePolytope ↔
      x ∈ (unif 2 4).basePolytope ∧ ∑ i ∈ B, x i ≤ 1 := by
  let M := fin4Split A B hAB
  let N := M.relax (A : Set (Fin 4))
  have hch : M.IsCircuitHyperplane (A : Set (Fin 4)) :=
    fin4Split_isCircuitHyperplane_left huniv hA hB
  have hAneB : (A : Set (Fin 4)) ≠ B := fun hEq ↦ by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    exact hAB.notMem_of_mem_left ha (hEq ▸ ha)
  have hNB : ∀ X : Set (Fin 4), N.IsBase X ↔ X.ncard = 2 ∧ X ≠ B := fun X ↦ by
    rw [hch.relax_isBase_iff, fin4Split_isBase_iff huniv hA hB]
    exact ⟨fun h ↦ h.elim (fun ⟨hc, _, hb⟩ ↦ ⟨hc, hb⟩) fun hEq ↦
        ⟨by rw [hEq, Set.ncard_coe_finset, hA], hEq ▸ hAneB⟩,
      fun ⟨hc, hb⟩ ↦ (em (X = A)).elim Or.inr fun ha ↦ Or.inl ⟨hc, ha, hb⟩⟩
  have hInd_le1 : ∀ S : Finset (Fin 4), S.card ≤ 1 → N.Indep (S : Set (Fin 4)) := fun S hS ↦
    hch.relax_indep_iff.mpr <| Or.inl <| (fin4Split_indep_iff huniv).mpr
      ⟨(Set.ncard_inter_le_ncard_left _ _ S.finite_toSet).trans (by simpa),
       (Set.ncard_inter_le_ncard_left _ _ S.finite_toSet).trans (by simpa)⟩
  have hNrkB : N.rk (B : Set (Fin 4)) = 1 := by
    have hle : N.rk (B : Set (Fin 4)) ≤ 1 := by
      obtain ⟨I, hI⟩ := N.exists_isBasis' (B : Set (Fin 4))
      rw [hI.rk_eq_ncard]
      rcases hch.relax_indep_iff.mp hI.indep with hIm | rfl
      · rw [fin4Split_indep_iff huniv, Set.inter_eq_self_of_subset_left hI.subset] at hIm
        exact hIm.2
      · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        exact absurd (hI.subset ha) (hAB.notMem_of_mem_left ha)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    have hge : 1 ≤ N.rk (B : Set (Fin 4)) := by
      have h1 : N.rk ({b} : Set (Fin 4)) = 1 := by
        simpa using (hInd_le1 {b} (by simp)).rk_eq_ncard
      exact h1 ▸ N.rk_mono_of_isRkFinite (N.isRkFinite_of_finite B.finite_toSet)
        (Set.singleton_subset_iff.mpr hb)
    omega
  constructor
  · intro hx
    have hsub : N.basePolytope ⊆ (unif 2 4).basePolytope :=
      convexHull_mono (Set.image_mono fun X hX ↦ (unif_isBase_iff (by decide)).mpr
        (by rw [← X.toFinite.cast_ncard_eq, ((hNB X).mp hX).1]))
    have hle := sum_subset_le_rk_of_mem_basePolytope (M := N) B hx
    rw [hNrkB] at hle; exact ⟨hsub hx, by exact_mod_cast hle⟩
  · rintro ⟨hxU, hxB⟩
    refine mem_basePolytope_iff.mpr ⟨mem_basePolytope_nonneg hxU, ?_, fun S ↦ ?_⟩
    · rw [hch.relax_rank, fin4Split_rank hA hB]; simpa using sum_eq_rank_of_mem_basePolytope hxU
    · by_cases hS1 : S.card ≤ 1
      · rw [(hInd_le1 S hS1).rk_eq_ncard, Set.ncard_coe_finset]
        have hle := sum_subset_le_rk_of_mem_basePolytope S hxU
        rwa [unif_rk_eq, Set.ncard_coe_finset, min_eq_left (by omega)] at hle
      · by_cases hSB : (S : Set (Fin 4)) = B
        · rw [hSB, hNrkB, Finset.coe_inj.mp hSB]; exact_mod_cast hxB
        · obtain ⟨T, hTS, hTb⟩ : ∃ T : Finset (Fin 4), T ⊆ S ∧ N.IsBase (T : Set (Fin 4)) := by
            rcases eq_or_lt_of_le (by omega : 2 ≤ S.card) with hEq | hLt
            · exact ⟨S, Subset.rfl, (hNB _).mpr ⟨by rw [Set.ncard_coe_finset, ← hEq], hSB⟩⟩
            · obtain ⟨s, hs⟩ := Finset.not_subset.mp fun (h : S ⊆ B) ↦ by
                have := (Finset.card_le_card h).trans_eq hB; omega
              obtain ⟨t, ht⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hs.1]; omega)
              refine ⟨{s, t}, by simp [Finset.insert_subset_iff, hs.1, (Finset.mem_erase.mp ht).2],
                (hNB _).mpr ⟨by rw [Set.ncard_coe_finset,
                  Finset.card_pair (Finset.mem_erase.mp ht).1.symm],
                  fun hEq ↦ hs.2 (Finset.mem_coe.mp (hEq ▸ by simp))⟩⟩
          have hNr : N.rank = 2 := by
            rw [show N = M.relax (A : Set (Fin 4)) from rfl, hch.relax_rank]
            exact fin4Split_rank hA hB
          have hrk2 : 2 ≤ N.rk (S : Set (Fin 4)) := by
            have hT : N.rk (T : Set (Fin 4)) = 2 := by
              rw [hTb.indep.rk_eq_ncard, hTb.ncard_eq_rank, hNr]
            exact hT ▸ N.rk_mono_of_isRkFinite
              (N.isRkFinite_of_finite S.finite_toSet) (Finset.coe_subset.mpr hTS)
          have hle := sum_subset_le_rk_of_mem_basePolytope S hxU
          rw [unif_rk_eq, Set.ncard_coe_finset] at hle
          exact hle.trans (by exact_mod_cast (min_le_right S.card 2).trans hrk2)

private noncomputable def fin4N₀ : Matroid (Fin 4) :=
  fin4Split pair01 pair23 disjoint_pair01_pair23

private noncomputable def fin4N₁ : Matroid (Fin 4) := fin4N₀.relax (pair01 : Set (Fin 4))

private noncomputable def fin4N₂ : Matroid (Fin 4) := fin4N₀.relax (pair23 : Set (Fin 4))

private lemma fin4N₀_ch1 : fin4N₀.IsCircuitHyperplane (pair01 : Set (Fin 4)) :=
  fin4Split_isCircuitHyperplane_left union_pair01_pair23 (by decide) (by decide)

private lemma fin4N₀_ch2 : fin4N₀.IsCircuitHyperplane (pair23 : Set (Fin 4)) := by
  dsimp [fin4N₀]; rw [fin4Split_comm]
  exact fin4Split_isCircuitHyperplane_left (Finset.union_comm pair01 pair23 ▸ union_pair01_pair23)
    (by decide) (by decide)

private lemma fin4N₀_ground : fin4N₀.E = Set.univ := fin4Split_ground union_pair01_pair23

private lemma fin4N₀_rank : fin4N₀.rank = 2 := fin4Split_rank (by decide) (by decide)

private lemma fin4N₁_ground : fin4N₁.E = Set.univ := by rw [fin4N₁, relax_ground, fin4N₀_ground]

private lemma fin4N₂_ground : fin4N₂.E = Set.univ := by rw [fin4N₂, relax_ground, fin4N₀_ground]

private lemma fin4N₁_rank : fin4N₁.rank = 2 := by rw [fin4N₁, fin4N₀_ch1.relax_rank, fin4N₀_rank]

private lemma fin4N₂_rank : fin4N₂.rank = 2 := by rw [fin4N₂, fin4N₀_ch2.relax_rank, fin4N₀_rank]

private lemma fin4N₁_mem_iff (x : Fin 4 → ℝ) :
    x ∈ fin4N₁.basePolytope ↔ x ∈ (unif 2 4).basePolytope ∧ ∑ i ∈ pair23, x i ≤ 1 :=
  fin4Split_relax_mem_basePolytope_iff union_pair01_pair23 (by decide) (by decide)

private lemma fin4N₂_mem_iff (x : Fin 4 → ℝ) :
    x ∈ fin4N₂.basePolytope ↔ x ∈ (unif 2 4).basePolytope ∧ ∑ i ∈ pair01, x i ≤ 1 := by
  dsimp [fin4N₂, fin4N₀]; rw [fin4Split_comm]
  exact fin4Split_relax_mem_basePolytope_iff
    (Finset.union_comm pair01 pair23 ▸ union_pair01_pair23) (by decide) (by decide)

private lemma fin4_sum_pairs {x : Fin 4 → ℝ} (hx : x ∈ (unif 2 4).basePolytope) :
    ∑ i ∈ pair01, x i + ∑ i ∈ pair23, x i = 2 := by
  rw [← Finset.sum_union (Finset.disjoint_coe.mp disjoint_pair01_pair23), union_pair01_pair23]
  simpa using (sum_eq_rank_of_mem_basePolytope hx).trans (by simp)

private lemma fin4_basePolytope_union :
    (unif 2 4).basePolytope = fin4N₁.basePolytope ∪ fin4N₂.basePolytope := by
  ext x; simp only [Set.mem_union, fin4N₁_mem_iff, fin4N₂_mem_iff]; refine ⟨fun hx ↦ ?_, ?_⟩
  · have hsum := fin4_sum_pairs hx
    exact (le_total (∑ i ∈ pair23, x i) 1).elim (fun h ↦ Or.inl ⟨hx, h⟩)
      fun h ↦ Or.inr ⟨hx, by linarith⟩
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx

private lemma fin4_basePolytope_inter :
    fin4N₁.basePolytope ∩ fin4N₂.basePolytope = fin4N₀.basePolytope := by
  refine Subset.antisymm ?_ (Set.subset_inter (basePolytope_subset_of_relax fin4N₀_ch1)
    (basePolytope_subset_of_relax fin4N₀_ch2))
  intro x ⟨hx1, hx2⟩
  obtain ⟨hxU, hle23⟩ := (fin4N₁_mem_iff x).mp hx1
  obtain ⟨_, hle01⟩ := (fin4N₂_mem_iff x).mp hx2
  have hsum := fin4_sum_pairs hxU
  have hmem : ∀ A : Finset (Fin 4), A.card = 2 → ∑ i ∈ A, x i = 1 →
      Set.indicator (A : Set (Fin 4)) x ∈ (unifOn (A : Set (Fin 4)) 1).basePolytope :=
    fun A hA hsumA ↦ by
      rw [basePolytope_unifOn_eq (r := 1) (by rw [Set.ncard_coe_finset, hA]; omega)]
      exact ⟨fun i ↦ by by_cases hi : i ∈ A <;> simp [hi, mem_basePolytope_nonneg hxU i],
         fun i ↦ by by_cases hi : i ∈ A <;> simp [hi, mem_basePolytope_le_one hxU i],
         fun _ hi ↦ Set.indicator_of_notMem hi x,
         by simp_rw [Set.indicator_apply, Finset.mem_coe, Finset.sum_ite_mem, Finset.univ_inter]
            exact_mod_cast hsumA⟩
  rw [fin4N₀, fin4Split, basePolytope_disjointSum, unifOn_ground, unifOn_ground]
  exact ⟨hmem pair01 (by decide) (by linarith), hmem pair23 (by decide) (by linarith),
    fun e he ↦ by simp [← Finset.coe_union, union_pair01_pair23] at he⟩

private lemma fin4_indicator_sum (x : Fin 4 → ℝ) :
    Set.indicator (unif 2 4).basePolytope (fun _ ↦ (1 : ℤ)) x -
      Set.indicator fin4N₁.basePolytope (fun _ ↦ (1 : ℤ)) x -
      Set.indicator fin4N₂.basePolytope (fun _ ↦ (1 : ℤ)) x +
      Set.indicator fin4N₀.basePolytope (fun _ ↦ (1 : ℤ)) x = 0 := by
  classical
  by_cases h1 : x ∈ fin4N₁.basePolytope <;> by_cases h2 : x ∈ fin4N₂.basePolytope <;>
    simp [fin4_basePolytope_union, ← fin4_basePolytope_inter, h1, h2]

private lemma fin4N₀_not_isBase_01 : ¬ fin4N₀.IsBase (pair01 : Set (Fin 4)) := by
  rw [fin4N₀, fin4Split_isBase_iff union_pair01_pair23 (by decide) (by decide)]; simp

private lemma fin4N₀_not_isBase_23 : ¬ fin4N₀.IsBase (pair23 : Set (Fin 4)) := by
  rw [fin4N₀, fin4Split_isBase_iff union_pair01_pair23 (by decide) (by decide)]; simp

private lemma fin4N₁_not_isBase_23 : ¬ fin4N₁.IsBase (pair23 : Set (Fin 4)) := fun h ↦
  (fin4N₀_ch1.relax_isBase_iff.mp h).elim fin4N₀_not_isBase_23 fun hEq ↦
    absurd (Finset.coe_inj.mp hEq) (by decide)

private lemma fin4N₂_not_isBase_01 : ¬ fin4N₂.IsBase (pair01 : Set (Fin 4)) := fun h ↦
  (fin4N₀_ch2.relax_isBase_iff.mp h).elim fin4N₀_not_isBase_01 fun hEq ↦
    absurd (Finset.coe_inj.mp hEq) (by decide)

private lemma fin4_unif_isBase {S : Finset (Fin 4)} (hS : S.card = 2) :
    (unif 2 4).IsBase (S : Set (Fin 4)) :=
  (unif_isBase_iff (by decide)).mpr
    (by rw [← S.finite_toSet.cast_ncard_eq, Set.ncard_coe_finset, hS])

/-- Concrete matroid base polytope subdivision on `Fin 4`: the hypersimplex
`(unif 2 4).basePolytope` splits into two pyramids `N₁.basePolytope ∪ N₂.basePolytope` meeting
along `N₀.basePolytope`, yielding a nontrivial zero-sum indicator relation among four distinct
rank-`2` matroids on `Set.univ : Set (Fin 4)`. -/
theorem basePolytope_subdivision_fin4_witness :
    ∃ M₀ N₀ N₁ N₂ : Matroid (Fin 4),
      M₀.E = Set.univ ∧ N₀.E = Set.univ ∧ N₁.E = Set.univ ∧ N₂.E = Set.univ ∧
      M₀.rank = 2 ∧ N₀.rank = 2 ∧ N₁.rank = 2 ∧ N₂.rank = 2 ∧
      M₀ ≠ N₁ ∧ M₀ ≠ N₂ ∧ M₀ ≠ N₀ ∧ N₁ ≠ N₂ ∧ N₁ ≠ N₀ ∧ N₂ ≠ N₀ ∧
      M₀.basePolytope = N₁.basePolytope ∪ N₂.basePolytope ∧
      N₁.basePolytope ∩ N₂.basePolytope = N₀.basePolytope ∧
      (∀ x : Fin 4 → ℝ,
        Set.indicator M₀.basePolytope (fun _ ↦ (1 : ℤ)) x -
          Set.indicator N₁.basePolytope (fun _ ↦ (1 : ℤ)) x -
          Set.indicator N₂.basePolytope (fun _ ↦ (1 : ℤ)) x +
          Set.indicator N₀.basePolytope (fun _ ↦ (1 : ℤ)) x = 0) :=
  let hM01 := fin4_unif_isBase (S := pair01) (by decide)
  let hM23 := fin4_unif_isBase (S := pair23) (by decide)
  ⟨unif 2 4, fin4N₀, fin4N₁, fin4N₂, by simp, fin4N₀_ground, fin4N₁_ground, fin4N₂_ground,
    by simp, fin4N₀_rank, fin4N₁_rank, fin4N₂_rank, fun h ↦ fin4N₁_not_isBase_23 (h ▸ hM23),
    fun h ↦ fin4N₂_not_isBase_01 (h ▸ hM01), fun h ↦ fin4N₀_not_isBase_01 (h ▸ hM01),
    fun h ↦ fin4N₂_not_isBase_01 (h ▸ fin4N₀_ch1.relax_isBase),
    fun h ↦ fin4N₀_not_isBase_01 (h ▸ fin4N₀_ch1.relax_isBase),
    fun h ↦ fin4N₀_not_isBase_23 (h ▸ fin4N₀_ch2.relax_isBase),
    fin4_basePolytope_union, fin4_basePolytope_inter, fin4_indicator_sum⟩

/-- Non-valuativity witness on `Fin 4`: the joint basis indicator of `{0, 1}` and `{2, 3}` is
not valuative on rank-`2` matroids on `Set.univ : Set (Fin 4)` (in contrast to single-basis
indicators). -/
theorem not_isValuative_pair_isBase_fin4 :
    ¬ IsValuative (Set.univ : Set (Fin 4)) 2
      (Set.indicator {M : Matroid (Fin 4) |
        M.IsBase ({0, 1} : Set (Fin 4)) ∧ M.IsBase ({2, 3} : Set (Fin 4))} (fun _ ↦ (1 : ℤ))) := by
  classical
  rw [isValuative_iff_fin]
  intro hval
  let Mv : Fin 4 → Matroid (Fin 4) := fun i ↦
    if i = 0 then unif 2 4 else if i = 1 then fin4N₁ else if i = 2 then fin4N₂ else fin4N₀
  let zv : Fin 4 → ℤ := fun i ↦ if i = 0 ∨ i = 3 then 1 else -1
  have hzero := hval 4 Mv zv
    (fun i ↦ by fin_cases i <;> simp [Mv, fin4N₁_ground, fin4N₁_rank, fin4N₂_ground, fin4N₂_rank,
      fin4N₀_ground, fin4N₀_rank])
    fun x ↦ by
      rw [Fin.sum_univ_four]
      have hneg : ∀ S : Set (Fin 4 → ℝ),
          Set.indicator S (fun _ ↦ (-1 : ℤ)) x = -Set.indicator S (fun _ ↦ (1 : ℤ)) x :=
        fun S ↦ by by_cases hx : x ∈ S <;> simp [hx]
      simp only [Mv, zv, Fin.isValue, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte, hneg]
      linarith [fin4_indicator_sum x]
  rw [Fin.sum_univ_four] at hzero
  simp only [Mv, zv, Fin.isValue, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
    one_smul, neg_smul] at hzero
  have h01 : ({0, 1} : Set (Fin 4)) = (pair01 : Set (Fin 4)) := by simp [pair01]
  have h23 : ({2, 3} : Set (Fin 4)) = (pair23 : Set (Fin 4)) := by simp [pair23]
  have hmem : unif 2 4 ∈ {M : Matroid (Fin 4) |
      M.IsBase ({0, 1} : Set (Fin 4)) ∧ M.IsBase ({2, 3} : Set (Fin 4))} :=
    ⟨h01 ▸ fin4_unif_isBase (by decide), h23 ▸ fin4_unif_isBase (by decide)⟩
  have hnot1 : fin4N₁ ∉ {M : Matroid (Fin 4) |
      M.IsBase ({0, 1} : Set (Fin 4)) ∧ M.IsBase ({2, 3} : Set (Fin 4))} :=
    fun h ↦ fin4N₁_not_isBase_23 (h23 ▸ h.2)
  have hnot2 : fin4N₂ ∉ {M : Matroid (Fin 4) |
      M.IsBase ({0, 1} : Set (Fin 4)) ∧ M.IsBase ({2, 3} : Set (Fin 4))} :=
    fun h ↦ fin4N₂_not_isBase_01 (h01 ▸ h.1)
  have hnot0 : fin4N₀ ∉ {M : Matroid (Fin 4) |
      M.IsBase ({0, 1} : Set (Fin 4)) ∧ M.IsBase ({2, 3} : Set (Fin 4))} :=
    fun h ↦ fin4N₀_not_isBase_01 (h01 ▸ h.1)
  rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot1,
    Set.indicator_of_notMem hnot2, Set.indicator_of_notMem hnot0] at hzero
  norm_num at hzero

/-- There exists a non-valuative `ℤ`-valued matroid invariant on rank-`2` matroids on `Fin 4`. -/
theorem exists_not_isValuative_fin4 :
    ∃ f : Matroid (Fin 4) → ℤ, ¬ IsValuative (Set.univ : Set (Fin 4)) 2 f :=
  ⟨_, not_isValuative_pair_isBase_fin4⟩

end Fin4Subdivision

end Matroid
