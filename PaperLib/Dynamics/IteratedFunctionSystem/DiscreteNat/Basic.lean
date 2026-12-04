/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.IteratedFunctionSystem.InfiniteProjection

import PaperLib.Topology.FixedPoint.Ostrowski

/-!
# 1-Indexed Baire Code Space, Discrete Natural Numbers, and IIFS Lipschitz Criteria

This module develops four foundations supporting possibly infinite iterated function systems
(IIFS) and Hausdorff-Pompeiu hyperspace analysis, all proved under standard Lean axioms:

1. **Generalized pigeonhole principle** (`Dynamics.pigeonhole_fin_sum`,
   `Dynamics.pigeonhole_floor_succ`): floor-plus-one lower bounds for finite-sum partitions and
   fiber cardinalities of maps `Fin N → Fin k`.
2. **1-indexed Baire code space** (`Dynamics.BaireCodeSpace`, `Dynamics.BaireCodeSpace.prefixWord`,
   `Dynamics.BaireCodeSpace.concatWord`, `Dynamics.BaireCodeSpace.prepend`,
   `Dynamics.BaireCodeSpace.baireDist1`, `Dynamics.BaireCodeSpace.instMetricSpace`): the infinite
   sequence space `ℕ → I` equipped with the 1-indexed dyadic Baire metric
   `baireDist1 α β = 2 ^ (-(firstDiff α β + 1))` (`0` for `α = β`), its exact scaling identity
   `baireDist1_eq_half_mul_piNatDist` relative to `PiNat.metricSpace`, and continuity of the
   coercion into `PiNat.metricSpace`.
3. **Complete discrete natural numbers and Hausdorff-Pompeiu convergence**
   (`Dynamics.DiscreteNat`, `Dynamics.DiscreteNat.instMetricSpace`,
   `Dynamics.DiscreteNat.instDiscreteTopology`, `Dynamics.DiscreteNat.instCompleteSpace`,
   `Dynamics.hausdorffDist_eq_max_asymmHausdorffDist_of_nonempty_isBounded`,
   `Dynamics.mem_iff_exists_strictMono_tendsto_of_tendsto`,
   `Dynamics.exists_tendsto_and_mem_iff_of_cauchySeq`,
   `Dynamics.exists_antitone_closedBoundeds_discreteNat_not_tendsto`,
   `Dynamics.not_forall_complete_antitone_closedBoundeds_tendsto_hausdorffDist`): the complete
   bounded discrete metric space `DiscreteNat` with unit distances between distinct points,
   subsequential limit membership in `Metric.ClosedBoundeds X`, and the canonical counterexample
   showing that antitone sequences in `Metric.ClosedBoundeds X` over complete metric spaces need
   not converge in Hausdorff distance to their intersection.
4. **Lipschitz seminorm hyperbolicity criteria and 1-indexed IIFS coding**
   (`Dynamics.isBoundedIFS_iff_nonempty`,
   `Dynamics.isLipschitz_closedBoundedHutchinsonOp_of_lipschitzSeminorm`,
   `Dynamics.lipschitzSeminorm_closedBoundedHutchinsonOp_le`,
   `Dynamics.isLipschitz_of_iSup_eLipschitzConst_lt_one`,
   `Dynamics.isHyperbolicIFSWith_of_iSup_eLipschitzConst_lt_one`,
   `Dynamics.iSup_eLipschitzConst_lt_one_iff_isHyperbolicIFS`,
   `Dynamics.iSup_lipschitzSeminorm_lt_one_iff`,
   `Dynamics.iSup_eLipschitzConst_lt_one_of_lipschitzSeminorm`,
   `Dynamics.iSup_eLipschitzConst_lt_one_of_isHyperbolicIFSWith`,
   `Dynamics.iInter_closure_wordMap_iifsAttractor_succ`,
   `Dynamics.continuous_iifsProject_baireCodeSpace`,
   `Dynamics.continuous_iifsProject_baireCodeSpace_subtype`): equivalences between extended
   Lipschitz constants, real Lipschitz seminorms, and uniform hyperbolicity for bounded infinite
   iterated function systems, together with positive-index nested closed-image characterization and
   continuity of `Dynamics.iifsProject` on `BaireCodeSpace`.

## Main definitions

- `Dynamics.BaireCodeSpace`, `Dynamics.BaireCodeSpace.toSeq`, `Dynamics.BaireCodeSpace.ofSeq`,
  `Dynamics.BaireCodeSpace.prefixWord`, `Dynamics.BaireCodeSpace.concatWord`,
  `Dynamics.BaireCodeSpace.prepend`, `Dynamics.BaireCodeSpace.baireDist1`,
  `Dynamics.BaireCodeSpace.instMetricSpace`.
- `Dynamics.DiscreteNat`, `Dynamics.DiscreteNat.instZero`, `Dynamics.DiscreteNat.instMetricSpace`,
  `Dynamics.DiscreteNat.instDiscreteTopology`, `Dynamics.DiscreteNat.instCompleteSpace`.

## Main results

- `Dynamics.pigeonhole_fin_sum`, `Dynamics.pigeonhole_floor_succ`: generalized pigeonhole bounds.
- `Dynamics.BaireCodeSpace.firstDiff_add_one_eq_sInf`,
  `Dynamics.BaireCodeSpace.baireDist1_eq_half_mul_piNatDist`,
  `Dynamics.BaireCodeSpace.continuous_toSeq_piNat`: 1-indexed Baire metric properties.
- `Dynamics.hausdorffDist_eq_max_asymmHausdorffDist_of_nonempty_isBounded`,
  `Dynamics.mem_iff_exists_strictMono_tendsto_of_tendsto`,
  `Dynamics.exists_tendsto_and_mem_iff_of_cauchySeq`,
  `Dynamics.exists_antitone_closedBoundeds_discreteNat_not_tendsto`,
  `Dynamics.not_forall_complete_antitone_closedBoundeds_tendsto_hausdorffDist`: Hausdorff
  subsequential membership and the complete-space decreasing-intersection counterexample.
- `Dynamics.isBoundedIFS_iff_nonempty`,
  `Dynamics.isLipschitz_closedBoundedHutchinsonOp_of_lipschitzSeminorm`,
  `Dynamics.lipschitzSeminorm_closedBoundedHutchinsonOp_le`,
  `Dynamics.isLipschitz_of_iSup_eLipschitzConst_lt_one`,
  `Dynamics.isHyperbolicIFSWith_of_iSup_eLipschitzConst_lt_one`,
  `Dynamics.iSup_eLipschitzConst_lt_one_iff_isHyperbolicIFS`,
  `Dynamics.iSup_lipschitzSeminorm_lt_one_iff`,
  `Dynamics.iSup_eLipschitzConst_lt_one_of_lipschitzSeminorm`,
  `Dynamics.iSup_eLipschitzConst_lt_one_of_isHyperbolicIFSWith`,
  `Dynamics.iInter_closure_wordMap_iifsAttractor_succ`,
  `Dynamics.continuous_iifsProject_baireCodeSpace`,
  `Dynamics.continuous_iifsProject_baireCodeSpace_subtype`: Lipschitz seminorm criteria and
  1-indexed symbolic coding continuity for bounded infinite IFSs.

## References

- J. E. Hutchinson, *Fractals and Self Similarity*, Indiana University Mathematics Journal **30**
  (1981), no. 5, 713–747, Section 3, doi:10.1512/iumj.1981.30.30055.
- M. F. Barnsley, *Fractals Everywhere*, 2nd ed., Academic Press, 1993, Chapters III–IV,
  ISBN 978-0-12-079061-6.
- K. J. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 3rd ed.,
  John Wiley & Sons, 2014, Chapter 9, ISBN 978-1-119-94239-9.
- R. Engelking, *General Topology*, 2nd ed., Sigma Series in Pure Mathematics, vol. 6,
  Heldermann Verlag, 1989, ISBN 3-88538-006-4.
-/

public section

namespace Dynamics

/-! ### 1. Generalized Pigeonhole Principle -/

section Pigeonhole

/-- Generalized pigeonhole principle for `Fin`-indexed sums: if `∑ i : Fin k, a i = S` with
`1 ≤ k` and `1 ≤ S`, then some summand satisfies `(S - 1) / k + 1 ≤ a i`. -/
theorem pigeonhole_fin_sum {k S : ℕ} (hk : 1 ≤ k) (hS : 1 ≤ S) (a : Fin k → ℕ)
    (hsum : ∑ i : Fin k, a i = S) : ∃ i : Fin k, (S - 1) / k + 1 ≤ a i := by
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_max_image Finset.univ a ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hle : S ≤ a i₀ * k := by
    calc S = ∑ i : Fin k, a i := hsum.symm
      _ ≤ ∑ _i : Fin k, a i₀ := Finset.sum_le_sum fun i _ ↦ hi₀ i (Finset.mem_univ i)
      _ = a i₀ * k := by simp [mul_comm]
  have hlt : S - 1 < a i₀ * k := (Nat.sub_lt hS Nat.one_pos).trans_le hle
  exact ⟨i₀, (Nat.div_lt_iff_lt_mul hk).mpr hlt⟩

/-- Generalized pigeonhole principle: if `N ≥ 1` objects are placed into `k ≥ 1` boxes via
`f : Fin N → Fin k`, then some box `i : Fin k` contains at least `(N - 1) / k + 1` objects. -/
theorem pigeonhole_floor_succ {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (f : Fin N → Fin k) :
    ∃ i : Fin k, (N - 1) / k + 1 ≤ (Finset.univ.filter fun x : Fin N ↦ f x = i).card := by
  refine pigeonhole_fin_sum hk hN
    (fun i ↦ (Finset.univ.filter fun x : Fin N ↦ f x = i).card) ?_
  simpa using (Finset.card_eq_sum_card_fiberwise
    (f := f) (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset (Fin k)))
    (fun x _ ↦ Finset.mem_univ (f x))).symm

end Pigeonhole

/-! ### 2. 1-Indexed Baire Code Space -/

section BaireCodeSpace

open Set Filter
open scoped Topology

/-- The infinite code space `ℕ → I` over an alphabet `I`, equipped with the 1-indexed dyadic Baire
metric `baireDist1 α β = 2 ^ (-(firstDiff α β + 1))` for `α ≠ β`. -/
@[expose] def BaireCodeSpace (I : Type*) : Type _ := ℕ → I

namespace BaireCodeSpace

/-- View an element of `BaireCodeSpace I` as a sequence `ℕ → I`. -/
@[expose] def toSeq {I : Type*} (α : BaireCodeSpace I) : ℕ → I := α

/-- View a sequence `ℕ → I` as an element of `BaireCodeSpace I`. -/
@[expose] def ofSeq {I : Type*} (α : ℕ → I) : BaireCodeSpace I := α

/-- Round-trip of `BaireCodeSpace.toSeq` after `BaireCodeSpace.ofSeq`. -/
@[simp, grind =]
lemma toSeq_ofSeq {I : Type*} (α : ℕ → I) : (ofSeq α).toSeq = α := rfl

/-- Round-trip of `BaireCodeSpace.ofSeq` after `BaireCodeSpace.toSeq`. -/
@[simp, grind =]
lemma ofSeq_toSeq {I : Type*} (α : BaireCodeSpace I) : ofSeq α.toSeq = α := rfl

/-- `BaireCodeSpace.toSeq` is injective. -/
lemma toSeq_injective {I : Type*} :
    Function.Injective (toSeq (I := I)) :=
  fun _ _ h ↦ h

/-- Equality of codes is equivalent to equality of their underlying sequences. -/
@[simp, grind =]
lemma toSeq_inj {I : Type*} {α β : BaireCodeSpace I} :
    α.toSeq = β.toSeq ↔ α = β :=
  toSeq_injective.eq_iff

/-- Prefix truncation of an infinite code `α : BaireCodeSpace I` to its first `m` letters. -/
@[expose] def prefixWord {I : Type*} (α : BaireCodeSpace I) (m : ℕ) : Word I :=
  seqRestrict α m

/-- Definitional unfolding of `BaireCodeSpace.prefixWord`. -/
lemma prefixWord_def {I : Type*} (α : BaireCodeSpace I) (m : ℕ) :
    prefixWord α m = seqRestrict α m := rfl

/-- The length-`0` prefix of an infinite code is the empty word. -/
@[simp, grind =]
lemma prefixWord_zero {I : Type*} (α : BaireCodeSpace I) : prefixWord α 0 = [] := rfl

/-- Length of `prefixWord α m`. -/
@[simp, grind =]
lemma length_prefixWord {I : Type*} (α : BaireCodeSpace I) (m : ℕ) :
    (prefixWord α m).length = m :=
  length_seqRestrict α m

/-- `prefixWord α m` belongs to the set of length-`m` finite words. -/
lemma prefixWord_mem_wordsOfLength {I : Type*} (α : BaireCodeSpace I) (m : ℕ) :
    prefixWord α m ∈ wordsOfLength I m :=
  seqRestrict_mem_wordsOfLength α m

/-- Appending the next letter extends `prefixWord α n` to `prefixWord α (n + 1)`. -/
lemma prefixWord_succ_append {I : Type*} (α : BaireCodeSpace I) (n : ℕ) :
    prefixWord α (n + 1) = prefixWord α n ++ [α n] :=
  seqRestrict_succ_append α n

/-- Concatenation of a finite word `w : Word I` with an infinite code `β : BaireCodeSpace I`. -/
@[expose] def concatWord {I : Type*} (w : Word I) (β : BaireCodeSpace I) : BaireCodeSpace I :=
  seqAppendWord w β

/-- Definitional unfolding of `BaireCodeSpace.concatWord`. -/
lemma concatWord_def {I : Type*} (w : Word I) (β : BaireCodeSpace I) :
    concatWord w β = seqAppendWord w β := rfl

/-- Concatenating the empty word on the left leaves `β` unchanged. -/
@[simp, grind =]
lemma concatWord_nil {I : Type*} (β : BaireCodeSpace I) : concatWord [] β = β := rfl

/-- Concatenating `i :: w` on the left prepends `i` to `concatWord w β`. -/
@[simp, grind =]
lemma concatWord_cons {I : Type*} (i : I) (w : Word I) (β : BaireCodeSpace I) :
    concatWord (i :: w) β = seqPrepend i (concatWord w β) :=
  seqAppendWord_cons i w β

/-- Associativity of word concatenation onto an infinite code. -/
@[simp, grind =]
lemma concatWord_append {I : Type*} (w₁ w₂ : Word I) (β : BaireCodeSpace I) :
    concatWord (w₁ ++ w₂) β = concatWord w₁ (concatWord w₂ β) :=
  seqAppendWord_append w₁ w₂ β

/-- Prefix truncation of `concatWord w β` at length `w.length` recovers `w`. -/
@[simp, grind =]
lemma prefixWord_concatWord {I : Type*} (w : Word I) (β : BaireCodeSpace I) :
    prefixWord (concatWord w β) w.length = w :=
  seqRestrict_seqAppendWord w β

/-- Prepending a single symbol `i : I` to an infinite code `α : BaireCodeSpace I`. -/
@[expose] def prepend {I : Type*} (i : I) (α : BaireCodeSpace I) : BaireCodeSpace I :=
  seqPrepend i α

/-- Definitional unfolding of `BaireCodeSpace.prepend`. -/
lemma prepend_def {I : Type*} (i : I) (α : BaireCodeSpace I) :
    prepend i α = seqPrepend i α := rfl

/-- Coordinate `0` of `prepend i α` equals `i`. -/
@[simp, grind =]
lemma prepend_zero {I : Type*} (i : I) (α : BaireCodeSpace I) : prepend i α 0 = i := rfl

/-- Shifted coordinates of `prepend i α` recover `α`. -/
@[simp, grind =]
lemma prepend_succ {I : Type*} (i : I) (α : BaireCodeSpace I) (n : ℕ) :
    prepend i α (n + 1) = α n := rfl

/-- Prefix truncation of `prepend i α` at length `n + 1` prepends `i` to `prefixWord α n`. -/
@[simp, grind =]
lemma prefixWord_prepend_succ {I : Type*} (i : I) (α : BaireCodeSpace I) (n : ℕ) :
    prefixWord (prepend i α) (n + 1) = i :: prefixWord α n :=
  seqRestrict_seqPrepend_succ i α n

/-- `prepend i α` coincides with concatenating the singleton word `[i]` onto `α`. -/
lemma prepend_eq_concatWord_singleton {I : Type*} (i : I) (α : BaireCodeSpace I) :
    prepend i α = concatWord [i] α := rfl

/-- The 1-indexed Baire metric on `BaireCodeSpace I`: `0` when `α = β`, and
`2 ^ (-(PiNat.firstDiff α.toSeq β.toSeq + 1))` when `α ≠ β`. Under the 1-indexed convention,
the exponent `PiNat.firstDiff α.toSeq β.toSeq + 1` equals
`min {k ≥ 1 | α_{k-1} ≠ β_{k-1}}`. -/
@[expose] noncomputable def baireDist1 {I : Type*} (α β : BaireCodeSpace I) : ℝ :=
  @ite _ (α = β) (Classical.propDecidable _) 0
    ((1 / 2 : ℝ) ^ (PiNat.firstDiff (E := fun _ ↦ I) α.toSeq β.toSeq + 1))

/-- Definitional unfolding of `BaireCodeSpace.baireDist1`. -/
lemma baireDist1_def {I : Type*} (α β : BaireCodeSpace I) :
    baireDist1 α β = @ite _ (α = β) (Classical.propDecidable _) 0
      ((1 / 2 : ℝ) ^ (PiNat.firstDiff (E := fun _ ↦ I) α.toSeq β.toSeq + 1)) :=
  rfl

/-- `baireDist1` vanishes on identical codes. -/
@[simp, grind =]
lemma baireDist1_self {I : Type*} (α : BaireCodeSpace I) : baireDist1 α α = 0 := by
  rw [baireDist1_def, ite_eq_left rfl]

/-- Explicit formula for `baireDist1 α β` on distinct codes `α ≠ β`. -/
lemma baireDist1_of_ne {I : Type*} {α β : BaireCodeSpace I} (h : α ≠ β) :
    baireDist1 α β = (1 / 2 : ℝ) ^ (PiNat.firstDiff (E := fun _ ↦ I) α.toSeq β.toSeq + 1) := by
  rw [baireDist1_def, ite_eq_right fun heq ↦ h heq]

/-- Under 1-indexing, `PiNat.firstDiff α.toSeq β.toSeq + 1` equals the smallest index `k ≥ 1`
where the `k`-th entries of `α` and `β` differ. -/
theorem firstDiff_add_one_eq_sInf {I : Type*} {α β : BaireCodeSpace I} (h : α ≠ β) :
    PiNat.firstDiff (E := fun _ ↦ I) α.toSeq β.toSeq + 1 =
      sInf {k : ℕ | 1 ≤ k ∧ α.toSeq (k - 1) ≠ β.toSeq (k - 1)} := by
  let S : Set ℕ := {k : ℕ | 1 ≤ k ∧ α.toSeq (k - 1) ≠ β.toSeq (k - 1)}
  have h' : α.toSeq ≠ β.toSeq := mt toSeq_inj.mp h
  have hmem : PiNat.firstDiff (E := fun _ ↦ I) α.toSeq β.toSeq + 1 ∈ S :=
    ⟨Nat.le_add_left 1 _, PiNat.apply_firstDiff_ne h'⟩
  refine le_antisymm
    (le_csInf ⟨_, hmem⟩ fun k ⟨hk1, hk⟩ ↦ ?_) (Nat.sInf_le hmem)
  by_contra! hlt
  exact hk (PiNat.apply_eq_of_lt_firstDiff (by omega))

/-- Exact scaling identity between the 1-indexed Baire metric `baireDist1` and Mathlib's
0-indexed `PiNat.metricSpace` distance. -/
theorem baireDist1_eq_half_mul_piNatDist {I : Type*} (α β : BaireCodeSpace I) :
    baireDist1 α β = (1 / 2 : ℝ) *
      @dist (ℕ → I)
        (@PiNat.metricSpace (fun _ ↦ I) (fun _ ↦ ⊥)
          (fun _ ↦ discreteTopology_bot _)).toDist
        α.toSeq β.toSeq := by
  let _ : TopologicalSpace I := ⊥
  let _ : DiscreteTopology I := discreteTopology_bot I
  let _ : MetricSpace (ℕ → I) := PiNat.metricSpace
  rcases eq_or_ne α β with rfl | hne
  · change baireDist1 α α = (1 / 2 : ℝ) * dist α.toSeq α.toSeq
    simp [baireDist1_self]
  · have hne' : α.toSeq ≠ β.toSeq := mt toSeq_inj.mp hne
    change baireDist1 α β = (1 / 2 : ℝ) * dist α.toSeq β.toSeq
    rw [baireDist1_of_ne hne, PiNat.dist_eq_of_ne hne', pow_succ']

/-- `MetricSpace` instance on `BaireCodeSpace I` induced by the 1-indexed Baire metric
`baireDist1`, compatible with the product topology of discrete `I`. -/
noncomputable instance instMetricSpace (I : Type*) : MetricSpace (BaireCodeSpace I) :=
  let _ : TopologicalSpace I := ⊥
  let _ : DiscreteTopology I := discreteTopology_bot I
  let _ : TopologicalSpace (BaireCodeSpace I) :=
    TopologicalSpace.induced toSeq Pi.topologicalSpace
  MetricSpace.ofDistTopology baireDist1
    baireDist1_self
    (fun α β ↦ by
      let _ : MetricSpace (ℕ → I) := PiNat.metricSpace
      rw [baireDist1_eq_half_mul_piNatDist, baireDist1_eq_half_mul_piNatDist]
      change (1 / 2 : ℝ) * dist α.toSeq β.toSeq = (1 / 2 : ℝ) * dist β.toSeq α.toSeq
      rw [dist_comm])
    (fun α β γ ↦ by
      let _ : MetricSpace (ℕ → I) := PiNat.metricSpace
      rw [baireDist1_eq_half_mul_piNatDist, baireDist1_eq_half_mul_piNatDist,
        baireDist1_eq_half_mul_piNatDist, ← mul_add]
      change (1 / 2 : ℝ) * dist α.toSeq γ.toSeq ≤
        (1 / 2 : ℝ) * (dist α.toSeq β.toSeq + dist β.toSeq γ.toSeq)
      exact mul_le_mul_of_nonneg_left (dist_triangle α.toSeq β.toSeq γ.toSeq) (by positivity))
    (fun s ↦ by
      rw [isOpen_induced_iff]
      constructor
      · rintro ⟨t, ht, rfl⟩ α hα
        rw [PiNat.isOpen_iff_dist] at ht
        obtain ⟨ε, hε, hball⟩ := ht α.toSeq hα
        refine ⟨ε / 2, half_pos hε, fun β hβ ↦ hball β.toSeq ?_⟩
        rw [baireDist1_eq_half_mul_piNatDist] at hβ
        change @dist (ℕ → I) PiNat.dist α.toSeq β.toSeq < ε
        linarith
      · intro hs
        refine ⟨{u : ℕ → I | ofSeq u ∈ s}, ?_, rfl⟩
        rw [PiNat.isOpen_iff_dist]
        intro u hu
        obtain ⟨ε, hε, hball⟩ := hs (ofSeq u) hu
        refine ⟨2 * ε, by positivity, fun v hv ↦ hball (ofSeq v) ?_⟩
        rw [baireDist1_eq_half_mul_piNatDist, toSeq_ofSeq, toSeq_ofSeq]
        change (1 / 2 : ℝ) * @dist (ℕ → I) PiNat.dist u v < ε
        linarith)
    (fun α β h ↦ by
      let _ : MetricSpace (ℕ → I) := PiNat.metricSpace
      rw [baireDist1_eq_half_mul_piNatDist] at h
      have h0 : dist α.toSeq β.toSeq = 0 := by
        change @dist (ℕ → I) PiNat.dist α.toSeq β.toSeq = 0
        change (1 / 2 : ℝ) * @dist (ℕ → I) PiNat.dist α.toSeq β.toSeq = 0 at h
        linarith
      exact toSeq_injective (eq_of_dist_eq_zero h0))

/-- The distance on `BaireCodeSpace I` coincides definitionally with `baireDist1`. -/
@[simp, grind =]
lemma dist_eq {I : Type*} (α β : BaireCodeSpace I) :
    dist α β = baireDist1 α β := rfl

/-- The sequence coercion from `BaireCodeSpace I` (equipped with the 1-indexed Baire metric) to
`ℕ → I` (equipped with `PiNat.metricSpace`) is continuous. -/
theorem continuous_toSeq_piNat {I : Type*} :
    @Continuous (BaireCodeSpace I) (ℕ → I) _
      (@PiNat.metricSpace (fun _ ↦ I) (fun _ ↦ ⊥)
        (fun _ ↦ discreteTopology_bot _)).toUniformSpace.toTopologicalSpace
      toSeq := by
  let _ : TopologicalSpace I := ⊥
  let _ : DiscreteTopology I := discreteTopology_bot I
  let _ : MetricSpace (ℕ → I) := PiNat.metricSpace
  rw [Metric.continuous_iff]
  intro α ε hε
  refine ⟨ε / 2, half_pos hε, fun β hβ ↦ ?_⟩
  rw [dist_eq, baireDist1_eq_half_mul_piNatDist] at hβ
  linarith

end BaireCodeSpace

end BaireCodeSpace

/-! ### 3. Discrete Natural Numbers and Hausdorff-Pompeiu Convergence -/

section HausdorffDiscreteNat

open Set Filter
open scoped Topology

/-- For nonempty bounded subsets `A, B ⊆ X`, `Metric.hausdorffDist A B` equals the maximum of the
two asymmetric Hausdorff distances `Metric.asymmHausdorffDist A B` and
`Metric.asymmHausdorffDist B A`. -/
theorem hausdorffDist_eq_max_asymmHausdorffDist_of_nonempty_isBounded {X : Type*} [MetricSpace X]
    {A B : Set X} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAbdd : Bornology.IsBounded A) (hBbdd : Bornology.IsBounded B) :
    Metric.hausdorffDist A B =
      max (Metric.asymmHausdorffDist A B) (Metric.asymmHausdorffDist B A) :=
  Metric.hausdorffDist_eq_max_asymmHausdorffDist
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hAne hBne hAbdd hBbdd)

/-- Sequential limit membership characterization in `Metric.ClosedBoundeds X`: if `A n → L`
with respect to the Hausdorff metric, then `x ∈ L` if and only if `x` is the limit of points
`y k ∈ A (n k)` along a strictly increasing index subsequence `n`. -/
theorem mem_iff_exists_strictMono_tendsto_of_tendsto {X : Type*} [MetricSpace X]
    {A : ℕ → Metric.ClosedBoundeds X} {L : Metric.ClosedBoundeds X}
    (hL : Tendsto A atTop (𝓝 L)) (x : X) :
    x ∈ L ↔ ∃ (n : ℕ → ℕ) (y : ℕ → X),
      StrictMono n ∧ (∀ k : ℕ, y k ∈ A (n k)) ∧ Tendsto y atTop (𝓝 x) := by
  constructor
  · intro hx
    obtain ⟨y, hy_mem, hy_tend⟩ :=
      (Metric.ClosedBoundeds.mem_iff_exists_tendsto_of_tendsto hL).mp hx
    exact ⟨id, y, strictMono_id, hy_mem, hy_tend⟩
  · rintro ⟨n, y, hn, hy_mem, hy_tend⟩
    have hcomp : Tendsto (fun k ↦ A (n k)) atTop (𝓝 L) := hL.comp hn.tendsto_atTop
    exact (Metric.ClosedBoundeds.mem_iff_exists_tendsto_of_tendsto hcomp).mpr ⟨y, hy_mem, hy_tend⟩

/-- Completeness and sequential limit characterization for Cauchy sequences in
`Metric.ClosedBoundeds X` over a complete metric space. -/
theorem exists_tendsto_and_mem_iff_of_cauchySeq {X : Type*} [MetricSpace X] [CompleteSpace X]
    {A : ℕ → Metric.ClosedBoundeds X} (hA : CauchySeq A) :
    ∃ L : Metric.ClosedBoundeds X, Tendsto A atTop (𝓝 L) ∧
      ∀ x : X, x ∈ L ↔ ∃ (n : ℕ → ℕ) (y : ℕ → X),
        StrictMono n ∧ (∀ k : ℕ, y k ∈ A (n k)) ∧ Tendsto y atTop (𝓝 x) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hA
  exact ⟨L, hL, fun x ↦ mem_iff_exists_strictMono_tendsto_of_tendsto hL x⟩

/-- Wrapper around `ℕ` equipped with the complete discrete unit metric
`dist m n = if m = n then 0 else 1`. -/
@[ext]
structure DiscreteNat where
  /-- Underlying natural number. -/
  val : ℕ
  deriving DecidableEq

namespace DiscreteNat

/-- Zero element `⟨0⟩` of `DiscreteNat`. -/
instance instZero : Zero DiscreteNat where
  zero := ⟨0⟩

/-- Complete discrete metric space structure on `DiscreteNat` with unit distances between
distinct points. -/
noncomputable instance instMetricSpace : MetricSpace DiscreteNat :=
  let _ : TopologicalSpace DiscreteNat := ⊥
  let _ : DiscreteTopology DiscreteNat := discreteTopology_bot DiscreteNat
  MetricSpace.ofDistTopology
    (fun m n ↦ if m = n then (0 : ℝ) else 1)
    (fun m ↦ by simp)
    (fun m n ↦ by by_cases h : m = n <;> simp [h, eq_comm])
    (fun m n p ↦ by
      by_cases h1 : m = p <;> by_cases h2 : m = n <;> by_cases h3 : n = p <;> simp_all)
    (fun s ↦ by
      refine ⟨fun _ m hm ↦ ⟨1 / 2, by norm_num, fun n hn ↦ ?_⟩,
        fun _ ↦ isOpen_discrete s⟩
      by_cases hmn : m = n
      · subst hmn; exact hm
      · rw [ite_eq_right fun h ↦ hmn h] at hn
        norm_num at hn)
    (fun m n h ↦ by by_cases hmn : m = n <;> simp_all)

/-- Explicit distance formula on `DiscreteNat`. -/
@[simp, grind =]
lemma dist_eq (m n : DiscreteNat) :
    dist m n = if m = n then (0 : ℝ) else 1 := rfl

/-- `DiscreteNat` carries the discrete topology. -/
instance instDiscreteTopology : DiscreteTopology DiscreteNat :=
  discreteTopology_bot DiscreteNat

/-- `DiscreteNat` is a complete metric space. -/
instance instCompleteSpace : CompleteSpace DiscreteNat := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (1 / 2) (by norm_num)
  refine ⟨u N, tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)⟩
  have hlt := hN N le_rfl n hn
  rw [dist_eq] at hlt
  split_ifs at hlt with h
  · exact h
  · norm_num at hlt

end DiscreteNat

/-- Counterexample showing that decreasing closed-bounded sequences need not converge in Hausdorff
distance to their intersection: on complete `DiscreteNat`, the antitone sequence
`A n = {0} ∪ {k | n ≤ k}` in `Metric.ClosedBoundeds DiscreteNat` satisfies `⋂ k, A k = {0}` while
`hausdorffDist (A n) {0} = 1` for every `n`, so the Hausdorff distance does not tend to `0`. -/
theorem exists_antitone_closedBoundeds_discreteNat_not_tendsto :
    ∃ A : ℕ → Metric.ClosedBoundeds DiscreteNat,
      Antitone A ∧
      (⋂ n : ℕ, (A n : Set DiscreteNat)) = {0} ∧
      (∀ n : ℕ, Metric.hausdorffDist (A n : Set DiscreteNat)
        (⋂ k : ℕ, (A k : Set DiscreteNat)) = 1) ∧
      ¬ Tendsto (fun n ↦ Metric.hausdorffDist (A n : Set DiscreteNat)
          (⋂ k : ℕ, (A k : Set DiscreteNat)))
          atTop (𝓝 0) := by
  let S : ℕ → Set DiscreteNat := fun n ↦ {0} ∪ {k : DiscreteNat | n ≤ k.val}
  have hS_ne : ∀ n, (S n).Nonempty := fun n ↦ ⟨0, Or.inl rfl⟩
  have hS_cl : ∀ n, IsClosed (S n) := fun n ↦ isClosed_discrete (S n)
  have hS_bdd : ∀ n, Bornology.IsBounded (S n) := fun n ↦
    Metric.isBounded_iff.mpr ⟨1, fun x _ y _ ↦ by
      rw [DiscreteNat.dist_eq]; split_ifs <;> norm_num⟩
  let A : ℕ → Metric.ClosedBoundeds DiscreteNat := fun n ↦
    ⟨S n, Metric.isClosedBounded_iff.mpr ⟨hS_ne n, hS_cl n, hS_bdd n⟩⟩
  have hanti : Antitone A := fun m n hmn k hk ↦ by
    rcases hk with rfl | hk
    · exact Or.inl rfl
    · exact Or.inr (le_trans hmn hk)
  have hinter : (⋂ n : ℕ, (A n : Set DiscreteNat)) = {0} := by
    ext k
    simp only [mem_iInter, mem_singleton_iff]
    refine ⟨fun hk ↦ ?_, fun hk n ↦ Or.inl hk⟩
    rcases hk (k.val + 1) with h0 | hle
    · exact h0
    · exfalso; change k.val + 1 ≤ k.val at hle; omega
  have hdist : ∀ n : ℕ, Metric.hausdorffDist (A n : Set DiscreteNat)
      (⋂ k : ℕ, (A k : Set DiscreteNat)) = 1 := fun n ↦ by
    rw [hinter]
    refine le_antisymm (Metric.hausdorffDist_le_of_mem_dist zero_le_one ?_ ?_) ?_
    · intro x _
      exact ⟨0, rfl, by rw [DiscreteNat.dist_eq]; split_ifs <;> norm_num⟩
    · intro y hy
      rw [mem_singleton_iff.mp hy]
      exact ⟨0, Or.inl rfl, by simp⟩
    · have hfin : Metric.hausdorffEDist (A n : Set DiscreteNat) ({0} : Set DiscreteNat) ≠ ⊤ :=
        Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (A n).nonempty
          (singleton_nonempty 0) (A n).isBounded Bornology.isBounded_singleton
      let p : DiscreteNat := ⟨n + 1⟩
      have hp_mem : p ∈ (A n : Set DiscreteNat) := Or.inr (by change n ≤ n + 1; omega)
      have hp_ne : p ≠ 0 := by intro h; exact absurd (congrArg DiscreteNat.val h) (by simp [p])
      have hinf := Metric.infDist_le_hausdorffDist_of_mem hp_mem hfin
      rwa [Metric.infDist_singleton, DiscreteNat.dist_eq, ite_eq_right hp_ne] at hinf
  refine ⟨A, hanti, hinter, hdist, fun htend ↦ ?_⟩
  have h01 : (1 : ℝ) = 0 :=
    tendsto_nhds_unique ((tendsto_const_nhds (x := (1 : ℝ))).congr fun n ↦ (hdist n).symm) htend
  norm_num at h01

/-- Negation of the unguarded decreasing-intersection Hausdorff convergence statement across every
universe `u`, even over complete metric spaces. -/
theorem not_forall_complete_antitone_closedBoundeds_tendsto_hausdorffDist.{u} :
    ¬ (∀ (X : Type u) [MetricSpace X] [CompleteSpace X] (A : ℕ → Metric.ClosedBoundeds X),
      Antitone A →
      Tendsto (fun n ↦ Metric.hausdorffDist (A n : Set X) (⋂ k : ℕ, (A k : Set X)))
        atTop (𝓝 0)) := by
  intro h
  obtain ⟨A, hanti, _, _, hnot⟩ := exists_antitone_closedBoundeds_discreteNat_not_tendsto
  let _ : MetricSpace (ULift.{u} DiscreteNat) :=
    MetricSpace.induced ULift.down ULift.down_injective inferInstance
  have hisom : Isometry (ULift.up : DiscreteNat → ULift.{u} DiscreteNat) :=
    Isometry.of_dist_eq fun _ _ ↦ rfl
  let _ : CompleteSpace (ULift.{u} DiscreteNat) := by
    refine Metric.complete_of_cauchySeq_tendsto fun s hs ↦ ?_
    have hs' : CauchySeq (fun n ↦ (s n).down) := by
      rw [Metric.cauchySeq_iff] at hs ⊢
      exact hs
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hs'
    exact ⟨ULift.up x, hisom.continuous.continuousAt.tendsto.comp hx⟩
  let B : ℕ → Metric.ClosedBoundeds (ULift.{u} DiscreteNat) := fun n ↦
    ⟨ULift.up '' (A n : Set DiscreteNat),
      Metric.isClosedBounded_iff.mpr
        ⟨(A n).nonempty.image ULift.up,
         hisom.isClosedEmbedding.isClosedMap _ (A n).isClosed,
         hisom.lipschitzWith.isBounded_image (A n).isBounded⟩⟩
  have hBanti : Antitone B := fun m n hmn ↦ image_mono (hanti hmn)
  have hBinter :
      (⋂ k : ℕ, (B k : Set (ULift.{u} DiscreteNat))) =
        ULift.up '' (⋂ k : ℕ, (A k : Set DiscreteNat)) := by
    ext ⟨x⟩
    simp [B]
  have htend := h (ULift.{u} DiscreteNat) B hBanti
  refine hnot (htend.congr fun n ↦ ?_)
  change Metric.hausdorffDist (ULift.up '' (A n : Set DiscreteNat))
      (⋂ k : ℕ, (B k : Set (ULift.{u} DiscreteNat))) =
    Metric.hausdorffDist (A n : Set DiscreteNat) (⋂ k : ℕ, (A k : Set DiscreteNat))
  rw [hBinter]
  exact Metric.hausdorffDist_image hisom

end HausdorffDiscreteNat

/-! ### 4. Lipschitz Seminorm Criteria and 1-Indexed Coding for Infinite IFSs -/

section IIFSLipschitzCriteria

open Set Filter
open scoped NNReal ENNReal Topology

/-- Over a nonempty index type `I`, `IsBoundedIFS f` is equivalent to continuity of every `f i`
together with `⋃ i, f i '' B` being nonempty and bounded for every nonempty bounded `B`. -/
theorem isBoundedIFS_iff_nonempty {I X : Type*} [MetricSpace X] [Nonempty I] {f : I → X → X} :
    IsBoundedIFS f ↔ (∀ i : I, Continuous (f i)) ∧
      ∀ B : Set X, B.Nonempty → Bornology.IsBounded B →
        (⋃ i : I, f i '' B).Nonempty ∧ Bornology.IsBounded (⋃ i : I, f i '' B) := by
  rw [isBoundedIFS_iff]
  refine ⟨fun ⟨hcont, hbdd⟩ ↦ ⟨hcont, fun B hBne hB ↦ ?_⟩,
    fun ⟨hcont, hpb⟩ ↦ ⟨hcont, fun B hB ↦ ?_⟩⟩
  · obtain ⟨i₀⟩ := ‹Nonempty I›
    obtain ⟨x, hx⟩ := hBne
    exact ⟨⟨f i₀ x, mem_iUnion.mpr ⟨i₀, x, hx, rfl⟩⟩, hbdd B hB⟩
  · rcases B.eq_empty_or_nonempty with rfl | hBne
    · simp [Bornology.isBounded_empty]
    · exact (hpb B hBne hB).2

private lemma lipschitzWith_closedBoundedHutchinsonOp_of_lipschitzSeminorm {I X : Type*}
    [MetricSpace X] [Nonempty I] {f : I → X → X} (hf : IsBoundedIFS f)
    (hLip : ∀ i : I, Metric.IsLipschitz (f i))
    (hbdd : BddAbove (Set.range fun i : I ↦ Metric.lipschitzSeminorm (f i))) :
    LipschitzWith (⨆ i : I, Metric.lipschitzSeminorm (f i)).toNNReal
      (closedBoundedHutchinsonOp f hf) := by
  refine Metric.eLipschitzConst_le_coe_iff.mp
    ((eLipschitzConst_closedBoundedHutchinsonOp_le hf hLip).trans (iSup_le fun i ↦ ?_))
  rw [(hLip i).eLipschitzConst_eq_ofReal_lipschitzSeminorm]
  exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd i)

/-- When every branch of a bounded IFS is globally Lipschitz and the family of Lipschitz seminorms
is bounded above, the closed-bounded Hutchinson operator is globally Lipschitz. -/
theorem isLipschitz_closedBoundedHutchinsonOp_of_lipschitzSeminorm {I X : Type*} [MetricSpace X]
    [Nonempty I] {f : I → X → X} (hf : IsBoundedIFS f) (hLip : ∀ i : I, Metric.IsLipschitz (f i))
    (hbdd : BddAbove (Set.range fun i : I ↦ Metric.lipschitzSeminorm (f i))) :
    Metric.IsLipschitz (closedBoundedHutchinsonOp f hf) :=
  (lipschitzWith_closedBoundedHutchinsonOp_of_lipschitzSeminorm hf hLip hbdd).isLipschitz

/-- Real-valued optimal Lipschitz seminorm bound for the closed-bounded Hutchinson operator,
guarded by global Lipschitzness of every branch and `BddAbove` on the branch Lipschitz seminorms. -/
theorem lipschitzSeminorm_closedBoundedHutchinsonOp_le {I X : Type*} [MetricSpace X] [Nonempty I]
    {f : I → X → X} (hf : IsBoundedIFS f) (hLip : ∀ i : I, Metric.IsLipschitz (f i))
    (hbdd : BddAbove (Set.range fun i : I ↦ Metric.lipschitzSeminorm (f i))) :
    Metric.lipschitzSeminorm (closedBoundedHutchinsonOp f hf) ≤
      ⨆ i : I, Metric.lipschitzSeminorm (f i) := by
  have hnonneg : 0 ≤ ⨆ i : I, Metric.lipschitzSeminorm (f i) :=
    (Metric.lipschitzSeminorm_nonneg (f (Classical.arbitrary I))).trans
      (le_ciSup hbdd (Classical.arbitrary I))
  exact (Metric.lipschitzSeminorm_le_coe
    (lipschitzWith_closedBoundedHutchinsonOp_of_lipschitzSeminorm hf hLip hbdd)).trans_eq
    (Real.coe_toNNReal _ hnonneg)

/-- Every branch `f i` is globally Lipschitz whenever `⨆ i, Metric.eLipschitzConst (f i) < 1`. -/
lemma isLipschitz_of_iSup_eLipschitzConst_lt_one {I X : Type*} [MetricSpace X] {f : I → X → X}
    (hsup : (⨆ i : I, Metric.eLipschitzConst (f i)) < 1) (i : I) :
    Metric.IsLipschitz (f i) :=
  Metric.eLipschitzConst_lt_top_iff_isLipschitz.mp
    ((le_iSup (fun j ↦ Metric.eLipschitzConst (f j)) i).trans_lt (hsup.trans ENNReal.one_lt_top))

/-- Construct `IsHyperbolicIFSWith` from `⨆ i, Metric.eLipschitzConst (f i) < 1`. -/
theorem isHyperbolicIFSWith_of_iSup_eLipschitzConst_lt_one {I X : Type*} [MetricSpace X]
    {f : I → X → X} (hsup : (⨆ i : I, Metric.eLipschitzConst (f i)) < 1) :
    IsHyperbolicIFSWith (⨆ i : I, Metric.eLipschitzConst (f i)).toNNReal f := by
  have hne_top : (⨆ i : I, Metric.eLipschitzConst (f i)) ≠ ⊤ :=
    (hsup.trans ENNReal.one_lt_top).ne
  have hcoe : ((⨆ i : I, Metric.eLipschitzConst (f i)).toNNReal : ℝ≥0∞) =
      ⨆ i : I, Metric.eLipschitzConst (f i) :=
    ENNReal.coe_toNNReal hne_top
  refine isHyperbolicIFSWith_iff.mpr ⟨?_, fun i ↦ ?_⟩
  · exact ENNReal.coe_lt_one_iff.mp (hcoe.symm ▸ hsup)
  · refine Metric.eLipschitzConst_le_coe_iff.mp ?_
    rw [hcoe]
    exact le_iSup (fun j ↦ Metric.eLipschitzConst (f j)) i

/-- Equivalence between `⨆ i, Metric.eLipschitzConst (f i) < 1` and uniform hyperbolicity
`IsHyperbolicIFS f`. -/
theorem iSup_eLipschitzConst_lt_one_iff_isHyperbolicIFS {I X : Type*} [MetricSpace X]
    {f : I → X → X} :
    (⨆ i : I, Metric.eLipschitzConst (f i)) < 1 ↔ IsHyperbolicIFS f := by
  refine ⟨fun h ↦ (isHyperbolicIFSWith_of_iSup_eLipschitzConst_lt_one h).isHyperbolicIFS, ?_⟩
  rintro ⟨r, hr1, hLip⟩
  refine (iSup_le fun i ↦ (hLip i).eLipschitzConst_le).trans_lt ?_
  exact ENNReal.coe_lt_one_iff.mpr hr1

/-- Equivalence between the guarded real Lipschitz seminorm condition
`(⨆ i, Metric.lipschitzSeminorm (f i)) < 1` and `(⨆ i, Metric.eLipschitzConst (f i)) < 1`
when all branches are Lipschitz and their seminorms are bounded above. -/
theorem iSup_lipschitzSeminorm_lt_one_iff {I X : Type*} [MetricSpace X] [Nonempty I]
    {f : I → X → X} (hLip : ∀ i : I, Metric.IsLipschitz (f i))
    (hbdd : BddAbove (Set.range fun i : I ↦ Metric.lipschitzSeminorm (f i))) :
    (⨆ i : I, Metric.lipschitzSeminorm (f i)) < 1 ↔
      (⨆ i : I, Metric.eLipschitzConst (f i)) < 1 := by
  let S : ℝ := ⨆ i : I, Metric.lipschitzSeminorm (f i)
  have hS_nonneg : 0 ≤ S :=
    (Metric.lipschitzSeminorm_nonneg (f (Classical.arbitrary I))).trans
      (le_ciSup hbdd (Classical.arbitrary I))
  constructor
  · intro hS1
    let r : ℝ≥0 := ⟨S, hS_nonneg⟩
    have hr1 : r < 1 := NNReal.coe_lt_one.mp hS1
    refine (iSup_le fun i ↦ ?_).trans_lt (ENNReal.coe_lt_one_iff.mpr hr1)
    rw [(hLip i).eLipschitzConst_eq_ofReal_lipschitzSeminorm,
      ENNReal.ofReal_eq_coe_nnreal (Metric.lipschitzSeminorm_nonneg (f i)), ENNReal.coe_le_coe]
    exact NNReal.coe_le_coe.mp (le_ciSup hbdd i)
  · intro hsup
    obtain ⟨r, hr1, hLip_r⟩ := iSup_eLipschitzConst_lt_one_iff_isHyperbolicIFS.mp hsup
    have hle_r : S ≤ r := ciSup_le fun i ↦ Metric.lipschitzSeminorm_le_coe (hLip_r i)
    exact hle_r.trans_lt (NNReal.coe_lt_one.mpr hr1)

/-- Convert guarded real Lipschitz seminorm hyperbolicity into `⨆ i, eLipschitzConst (f i) < 1`.
-/
theorem iSup_eLipschitzConst_lt_one_of_lipschitzSeminorm {I X : Type*} [MetricSpace X] [Nonempty I]
    {f : I → X → X} (hLip : ∀ i : I, Metric.IsLipschitz (f i))
    (hbdd : BddAbove (Set.range fun i : I ↦ Metric.lipschitzSeminorm (f i)))
    (hS : (⨆ i : I, Metric.lipschitzSeminorm (f i)) < 1) :
    (⨆ i : I, Metric.eLipschitzConst (f i)) < 1 :=
  (iSup_lipschitzSeminorm_lt_one_iff hLip hbdd).mp hS

/-- Convert `IsHyperbolicIFSWith r f` into `⨆ i, Metric.eLipschitzConst (f i) < 1`. -/
theorem iSup_eLipschitzConst_lt_one_of_isHyperbolicIFSWith {I X : Type*} [MetricSpace X]
    {r : ℝ≥0} {f : I → X → X} (hr : IsHyperbolicIFSWith r f) :
    (⨆ i : I, Metric.eLipschitzConst (f i)) < 1 :=
  iSup_eLipschitzConst_lt_one_iff_isHyperbolicIFS.mpr hr.isHyperbolicIFS

/-- Positive-index (`n + 1`) version of the nested closed-image singleton characterization for
`iifsProject`. -/
theorem iInter_closure_wordMap_iifsAttractor_succ {I X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [Nonempty I] {r : ℝ≥0} {f : I → X → X} (hf : IsBoundedIFS f)
    (hr : IsHyperbolicIFSWith r f) (α : ℕ → I) :
    (⋂ n : ℕ, closure (wordMap f (seqRestrict α (n + 1)) '' (iifsAttractor hf hr : Set X))) =
      {iifsProject hf hr α} := by
  have hinter0 := iInter_closure_wordMap_iifsAttractor hf hr α
  refine Subset.antisymm ?_ ?_
  · intro x hx
    rw [← hinter0]
    refine mem_iInter.mpr fun n ↦ ?_
    cases n with
    | zero =>
      have hx1 : x ∈ closure (wordMap f (seqRestrict α 1) '' (iifsAttractor hf hr : Set X)) :=
        mem_iInter.mp hx 0
      have hsub10 :
          closure (wordMap f (seqRestrict α 1) '' (iifsAttractor hf hr : Set X)) ⊆
            closure (wordMap f (seqRestrict α 0) '' (iifsAttractor hf hr : Set X)) := by
        refine closure_mono (ifsCell_seqRestrict_antitone (fun i ↦ ?_) α (Nat.le_succ 0))
        have hsub := image_subset_closedBoundedHutchinsonOp f hf (iifsAttractor hf hr) i
        rwa [closedBoundedHutchinsonOp_iifsAttractor hf hr] at hsub
      exact hsub10 hx1
    | succ m => exact mem_iInter.mp hx m
  · intro x hx
    rw [← hinter0] at hx
    exact mem_iInter.mpr fun n ↦ mem_iInter.mp hx (n + 1)

/-- Continuity of `iifsProject` viewed as a map `BaireCodeSpace I → X` equipped with the
1-indexed Baire metric. -/
theorem continuous_iifsProject_baireCodeSpace {I X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [Nonempty I] {r : ℝ≥0} {f : I → X → X} (hf : IsBoundedIFS f)
    (hr : IsHyperbolicIFSWith r f) :
    Continuous (fun α : BaireCodeSpace I ↦ iifsProject hf hr α.toSeq) := by
  let _ : TopologicalSpace (ℕ → I) :=
    (@PiNat.metricSpace (fun _ ↦ I) (fun _ ↦ ⊥)
      (fun _ ↦ discreteTopology_bot _)).toUniformSpace.toTopologicalSpace
  exact (continuous_iifsProject_piNat hf hr).comp BaireCodeSpace.continuous_toSeq_piNat

/-- Continuity of `iifsProject` viewed as a map `BaireCodeSpace I → (iifsAttractor hf hr : Set X)`
equipped with the 1-indexed Baire metric. -/
theorem continuous_iifsProject_baireCodeSpace_subtype {I X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] [Nonempty I] {r : ℝ≥0} {f : I → X → X} (hf : IsBoundedIFS f)
    (hr : IsHyperbolicIFSWith r f) :
    Continuous (fun α : BaireCodeSpace I ↦
      (⟨iifsProject hf hr α.toSeq, iifsProject_mem_iifsAttractor hf hr α.toSeq⟩ :
        (iifsAttractor hf hr : Set X))) :=
  (continuous_iifsProject_baireCodeSpace hf hr).subtype_mk _

end IIFSLipschitzCriteria

end Dynamics
