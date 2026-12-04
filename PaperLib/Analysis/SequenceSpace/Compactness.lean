/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace

import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Equi-Summability and M. Riesz Relative Compactness in `ℓ¹`

This module develops uniform `ℓ¹` equi-summability (`SequenceSpace.IsEquiSummableOne`) and the
M. Riesz / Fréchet–Kolmogorov characterization of totally bounded and relatively compact subsets of
`lp E 1` over an arbitrary index type `ι` when every coordinate normed group `E i` is a proper
metric space, together with sequential Bolzano–Weierstrass forms, the `ℕ`-indexed uniform tail
supremum limit criterion, and nontrivial positive and negative sharpness witnesses.

## Main declarations

* **Uniform `ℓ¹` equi-summability and finite-projection remainders**:
  `SequenceSpace.IsEquiSummableOne`, `SequenceSpace.isEquiSummableOne_def`,
  `SequenceSpace.isEquiSummableOne_iff`, `SequenceSpace.tsum_ite_notMem_norm_eq`,
  `SequenceSpace.isEquiSummableOne_iff_norm_sub_sum`,
  `SequenceSpace.norm_sub_sum_single_eq`, `SequenceSpace.isEquiSummableOne_empty`,
  `SequenceSpace.isEquiSummableOne_singleton`, `SequenceSpace.IsEquiSummableOne.mono`,
  `SequenceSpace.IsEquiSummableOne.union`, `SequenceSpace.isEquiSummableOne_union_iff`,
  `Set.Finite.isEquiSummableOne`, `SequenceSpace.IsEquiSummableOne.closure`,
  `SequenceSpace.isEquiSummableOne_closure_iff`, `TotallyBounded.isEquiSummableOne`,
  `SequenceSpace.isEquiSummableOne_nat_iff`, `SequenceSpace.isEquiSummableOne_range_nat_iff`.
* **M. Riesz / Fréchet–Kolmogorov relative compactness in `lp E 1`**:
  `lp.norm_eq_tsum_one`, `lp.totallyBounded_one_iff`, `lp.isCompact_closure_one_iff`,
  `lp.forall_subseq_exists_tendsto_one_iff`.
* **`ℕ`-indexed tail supremum characterization**:
  `lp.tsum_subtype_gt_norm_eq`, `lp.bddAbove_range_tsum_subtype_gt`,
  `lp.forall_subseq_exists_tendsto_nat_one_iff`.
* **Nontrivial positive and negative sharpness witnesses**:
  `SequenceSpace.isBounded_range_inv_two_pow_smul_single`,
  `SequenceSpace.isEquiSummableOne_range_inv_two_pow_smul_single`,
  `SequenceSpace.isCompact_closure_range_inv_two_pow_smul_single`,
  `SequenceSpace.exists_infinite_isBounded_isEquiSummableOne_isCompact_closure`,
  `SequenceSpace.isBounded_range_single_one`,
  `SequenceSpace.not_isEquiSummableOne_range_single_one`,
  `SequenceSpace.not_isCompact_closure_range_single_one`,
  `SequenceSpace.exists_isBounded_not_isEquiSummableOne_not_isCompact_closure`.
-/

public section

open Filter Topology
open scoped ENNReal

namespace lp

/-- The `ℓ¹` norm of any `v : lp E 1` equals the unconditional sum `∑' i, ‖v i‖` of its coordinate
norms. -/
theorem norm_eq_tsum_one {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    (v : lp E 1) : ‖v‖ = ∑' i : ι, ‖v i‖ :=
  (lp.hasSum_norm_one v).tsum_eq.symm

end lp

namespace SequenceSpace

/-! ### Section 1: Uniform `ℓ¹` equi-summability and finite-projection remainders -/

section EquiSummable

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]

/-- A subset `S` of `lp E 1` is **uniformly `ℓ¹`-equi-summable** if for every `ε > 0` there exists
a finite index set `F : Finset ι` outside which the coordinate norm tail of every `v ∈ S` is
strictly less than `ε`. -/
def IsEquiSummableOne (S : Set (lp E 1)) : Prop := by
  classical
  exact ∀ ε > 0, ∃ F : Finset ι, ∀ v ∈ S, (∑' i : ι, if i ∈ F then (0 : ℝ) else ‖v i‖) < ε

/-- Unfolding characterization of `IsEquiSummableOne` via `if i ∈ F then 0 else ‖v i‖`. -/
theorem isEquiSummableOne_def [DecidableEq ι] (S : Set (lp E 1)) :
    IsEquiSummableOne S ↔
      ∀ ε > 0, ∃ F : Finset ι, ∀ v ∈ S, (∑' i : ι, if i ∈ F then (0 : ℝ) else ‖v i‖) < ε := by
  unfold IsEquiSummableOne
  exact forall₂_congr fun _ _ ↦ exists_congr fun F ↦ forall₂_congr fun v _ ↦ by
    congr! 3 with i
    by_cases hi : i ∈ F <;> simp [hi]

/-- Equivalence between `IsEquiSummableOne S` and uniform vanishing of indicator tails outside
finite subsets of `ι`. -/
@[grind =]
theorem isEquiSummableOne_iff [DecidableEq ι] {S : Set (lp E 1)} :
    IsEquiSummableOne S ↔
      ∀ ε > 0, ∃ F : Finset ι, ∀ v ∈ S, (∑' i : ι, if i ∈ F then (0 : ℝ) else ‖v i‖) < ε :=
  isEquiSummableOne_def S

private lemma hasSum_ite_notMem_norm_one (v : lp E 1) (F : Finset ι)
    [DecidablePred (· ∈ F)] :
    HasSum (fun i : ι ↦ if i ∈ F then (0 : ℝ) else ‖v i‖) (‖v‖ - ∑ i ∈ F, ‖v i‖) := by
  have hfin : HasSum (fun i : ι ↦ if i ∈ F then ‖v i‖ else (0 : ℝ)) (∑ i ∈ F, ‖v i‖) := by
    have h0 : HasSum (fun i : ι ↦ if i ∈ F then ‖v i‖ else (0 : ℝ))
        (∑ i ∈ F, if i ∈ F then ‖v i‖ else (0 : ℝ)) :=
      hasSum_sum_of_ne_finset_zero fun i hi ↦ ite_eq_right hi
    rwa [Finset.sum_congr rfl (fun i hi ↦ ite_eq_left hi)] at h0
  refine ((lp.hasSum_norm_one v).sub hfin).congr_fun fun i ↦ ?_
  by_cases hi : i ∈ F <;> simp [hi]

/-- For every `v : lp E 1` and finite index set `F : Finset ι`, the tail sum of coordinate norms
outside `F` equals `‖v‖ - ∑ i ∈ F, ‖v i‖`. -/
theorem tsum_ite_notMem_norm_eq (v : lp E 1) (F : Finset ι) [DecidablePred (· ∈ F)] :
    (∑' i : ι, if i ∈ F then (0 : ℝ) else ‖v i‖) = ‖v‖ - ∑ i ∈ F, ‖v i‖ :=
  (hasSum_ite_notMem_norm_one v F).tsum_eq

/-- Decidability-free characterization of `IsEquiSummableOne` in terms of finite partial sums
`‖v‖ - ∑ i ∈ F, ‖v i‖`. -/
theorem isEquiSummableOne_iff_norm_sub_sum {S : Set (lp E 1)} :
    IsEquiSummableOne S ↔ ∀ ε > 0, ∃ F : Finset ι, ∀ v ∈ S, ‖v‖ - ∑ i ∈ F, ‖v i‖ < ε := by
  classical
  rw [isEquiSummableOne_def]
  exact forall₂_congr fun _ _ ↦ exists_congr fun F ↦ forall₂_congr fun v _ ↦ by
    rw [tsum_ite_notMem_norm_eq v F]

/-- The `ℓ¹` norm of the remainder after subtracting the finite coordinate projection onto `F`
equals the tail sum of coordinate norms outside `F`. -/
theorem norm_sub_sum_single_eq [DecidableEq ι] (v : lp E 1) (F : Finset ι) :
    ‖v - ∑ i ∈ F, lp.single 1 i (v i)‖ = ∑' i : ι, if i ∈ F then (0 : ℝ) else ‖v i‖ := by
  have hp : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  have hcompl := lp.norm_compl_sum_single hp v F
  simp only [ENNReal.toReal_one, Real.rpow_one] at hcompl
  rw [hcompl, (tsum_ite_notMem_norm_eq v F).symm]

private lemma norm_sub_sum_le_norm_sub_add (v w : lp E 1) (F : Finset ι) :
    ‖v‖ - ∑ i ∈ F, ‖v i‖ ≤ ‖v - w‖ + (‖w‖ - ∑ i ∈ F, ‖w i‖) := by
  classical
  have hle : HasSum (fun i : ι ↦ if i ∈ F then (0 : ℝ) else ‖v i‖)
      (‖v‖ - ∑ i ∈ F, ‖v i‖) := hasSum_ite_notMem_norm_one v F
  have hrhs : HasSum
      (fun i : ι ↦ (if i ∈ F then (0 : ℝ) else ‖(v - w) i‖) +
        (if i ∈ F then (0 : ℝ) else ‖w i‖))
      ((‖v - w‖ - ∑ i ∈ F, ‖(v - w) i‖) + (‖w‖ - ∑ i ∈ F, ‖w i‖)) :=
    (hasSum_ite_notMem_norm_one (v - w) F).add (hasSum_ite_notMem_norm_one w F)
  have h1 : ‖v‖ - ∑ i ∈ F, ‖v i‖ ≤
      (‖v - w‖ - ∑ i ∈ F, ‖(v - w) i‖) + (‖w‖ - ∑ i ∈ F, ‖w i‖) := by
    refine hasSum_le (fun i ↦ ?_) hle hrhs
    by_cases hi : i ∈ F
    · simp only [hi, ↓reduceIte, add_zero, le_rfl]
    · simp only [hi, ↓reduceIte, lp.coeFn_sub, Pi.sub_apply]
      exact norm_le_norm_sub_add (v i) (w i)
  have hsum_nonneg : 0 ≤ ∑ i ∈ F, ‖(v - w) i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  linarith

/-- The empty set is uniformly `ℓ¹`-equi-summable. -/
@[simp]
theorem isEquiSummableOne_empty : IsEquiSummableOne (∅ : Set (lp E 1)) :=
  isEquiSummableOne_iff_norm_sub_sum.mpr fun _ _ ↦ ⟨∅, fun _ hv ↦ hv.elim⟩

/-- Every singleton in `lp E 1` is uniformly `ℓ¹`-equi-summable. -/
@[simp]
theorem isEquiSummableOne_singleton (v : lp E 1) : IsEquiSummableOne ({v} : Set (lp E 1)) := by
  rw [isEquiSummableOne_iff_norm_sub_sum]
  intro ε hε
  obtain ⟨F, hF⟩ :=
    ((lp.hasSum_norm_one v).eventually (Ioi_mem_nhds (sub_lt_self ‖v‖ hε))).exists
  refine ⟨F, fun w hw ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hw]
  have hmem : ‖v‖ - ε < ∑ i ∈ F, ‖v i‖ := hF
  linarith

/-- Uniform `ℓ¹` equi-summability is monotone with respect to set inclusion. -/
theorem IsEquiSummableOne.mono {S T : Set (lp E 1)} (hT : IsEquiSummableOne T) (hST : S ⊆ T) :
    IsEquiSummableOne S := by
  rw [isEquiSummableOne_iff_norm_sub_sum] at hT ⊢
  exact fun ε hε ↦ let ⟨F, hF⟩ := hT ε hε; ⟨F, fun v hv ↦ hF v (hST hv)⟩

/-- The union of two uniformly `ℓ¹`-equi-summable sets is uniformly `ℓ¹`-equi-summable. -/
theorem IsEquiSummableOne.union {S T : Set (lp E 1)}
    (hS : IsEquiSummableOne S) (hT : IsEquiSummableOne T) :
    IsEquiSummableOne (S ∪ T) := by
  classical
  rw [isEquiSummableOne_iff_norm_sub_sum] at hS hT ⊢
  intro ε hε
  obtain ⟨F₁, hF₁⟩ := hS ε hε
  obtain ⟨F₂, hF₂⟩ := hT ε hε
  refine ⟨F₁ ∪ F₂, fun v hv ↦ ?_⟩
  rcases hv with hvS | hvT
  · have hle : ∑ i ∈ F₁, ‖v i‖ ≤ ∑ i ∈ F₁ ∪ F₂, ‖v i‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦ norm_nonneg _
    linarith [hF₁ v hvS]
  · have hle : ∑ i ∈ F₂, ‖v i‖ ≤ ∑ i ∈ F₁ ∪ F₂, ‖v i‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun _ _ _ ↦ norm_nonneg _
    linarith [hF₂ v hvT]

/-- A union `S ∪ T` is uniformly `ℓ¹`-equi-summable if and only if both `S` and `T` are. -/
@[simp, grind =]
theorem isEquiSummableOne_union_iff {S T : Set (lp E 1)} :
    IsEquiSummableOne (S ∪ T) ↔ IsEquiSummableOne S ∧ IsEquiSummableOne T :=
  ⟨fun h ↦ ⟨h.mono Set.subset_union_left, h.mono Set.subset_union_right⟩,
    fun ⟨hS, hT⟩ ↦ hS.union hT⟩

private lemma isEquiSummableOne_coe_finset (t : Finset (lp E 1)) :
    IsEquiSummableOne (t : Set (lp E 1)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert v s _ ih =>
    rw [Finset.coe_insert, Set.insert_eq]
    exact (isEquiSummableOne_singleton v).union ih

/-- Every finite subset of `lp E 1` is uniformly `ℓ¹`-equi-summable. -/
theorem _root_.Set.Finite.isEquiSummableOne {S : Set (lp E 1)} (hS : S.Finite) :
    IsEquiSummableOne S := by
  rcases hS.exists_finset_coe with ⟨t, rfl⟩
  exact isEquiSummableOne_coe_finset t

/-- Uniform `ℓ¹` equi-summability is preserved by taking the topological closure in `lp E 1`. -/
theorem IsEquiSummableOne.closure {S : Set (lp E 1)} (hS : IsEquiSummableOne S) :
    IsEquiSummableOne (_root_.closure S) := by
  rw [isEquiSummableOne_iff_norm_sub_sum] at hS ⊢
  intro ε hε
  obtain ⟨F, hF⟩ := hS (ε / 2) (half_pos hε)
  refine ⟨F, fun v hv ↦ ?_⟩
  obtain ⟨w, hwS, hvw⟩ := Metric.mem_closure_iff.mp hv (ε / 2) (half_pos hε)
  rw [dist_eq_norm] at hvw
  linarith [norm_sub_sum_le_norm_sub_add v w F, hF w hwS]

/-- The closure of `S` in `lp E 1` is uniformly `ℓ¹`-equi-summable if and only if `S` is. -/
@[simp, grind =]
theorem isEquiSummableOne_closure_iff {S : Set (lp E 1)} :
    IsEquiSummableOne (closure S) ↔ IsEquiSummableOne S :=
  ⟨fun h ↦ h.mono subset_closure, IsEquiSummableOne.closure⟩

/-- Every totally bounded subset of `lp E 1` is uniformly `ℓ¹`-equi-summable. -/
theorem _root_.TotallyBounded.isEquiSummableOne {S : Set (lp E 1)} (hS : TotallyBounded S) :
    IsEquiSummableOne S := by
  rw [isEquiSummableOne_iff_norm_sub_sum]
  intro ε hε
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hS (ε / 2) (half_pos hε)
  obtain ⟨F, hF⟩ := isEquiSummableOne_iff_norm_sub_sum.mp ht_fin.isEquiSummableOne
    (ε / 2) (half_pos hε)
  refine ⟨F, fun v hv ↦ ?_⟩
  obtain ⟨w, hwt, hvw⟩ := Set.mem_iUnion₂.mp (ht_cov hv)
  rw [Metric.mem_ball, dist_eq_norm] at hvw
  linarith [norm_sub_sum_le_norm_sub_add v w F, hF w hwt]

end EquiSummable

end SequenceSpace

/-! ### Section 2: M. Riesz / Fréchet–Kolmogorov relative compactness in `lp E 1` -/

namespace lp

section RieszCompactness

private lemma totallyBounded_range_of_forall_subseq_exists_tendsto {X : Type*}
    [PseudoMetricSpace X] {V : ℕ → X}
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ (l : X) (ψ : ℕ → ℕ), StrictMono ψ ∧ Tendsto (V ∘ φ ∘ ψ) atTop (𝓝 l)) :
    TotallyBounded (Set.range V) := by
  by_contra hnot
  rw [Metric.totallyBounded_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hcov⟩ := hnot
  have hstep (s : Finset ℕ) (N : ℕ) : ∃ m > N, ∀ k ∈ s, ε ≤ dist (V m) (V k) := by
    by_contra! hall
    let S' : Finset ℕ := s ∪ Finset.range (N + 1)
    refine hcov (V '' (S' : Set ℕ)) (S'.finite_toSet.image V) ?_
    rintro _ ⟨m, rfl⟩
    by_cases hm : m ≤ N
    · refine Set.mem_iUnion₂.mpr ⟨V m, ⟨m, ?_, rfl⟩, by simp [hε]⟩
      exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_range.mpr (by omega)))
    · obtain ⟨k, hks, hmk⟩ := hall m (not_le.mp hm)
      refine Set.mem_iUnion₂.mpr ⟨V k, ⟨k, ?_, rfl⟩, hmk⟩
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ hks)
  choose next hnext_gt hnext_dist using hstep
  let step : Finset ℕ × ℕ → Finset ℕ × ℕ := fun p ↦
    let m := next p.1 p.2
    (insert m p.1, m)
  let S : ℕ → Finset ℕ := fun r ↦ (step^[r] (∅, 0)).1
  let φ : ℕ → ℕ := fun r ↦ (step^[r + 1] (∅, 0)).2
  have hS_succ (r : ℕ) : S (r + 1) = insert (φ r) (S r) := by
    simp only [S, φ, Function.iterate_succ_apply', step]
  have hφ_eq (r : ℕ) : φ r = next (S r) (step^[r] (∅, 0)).2 := by
    simp only [φ, S, Function.iterate_succ_apply', step]
  have hS_mono : Monotone S := monotone_nat_of_le_succ fun r ↦ by
    rw [hS_succ]; exact Finset.subset_insert _ _
  have hφ_mem {i j : ℕ} (hij : i < j) : φ i ∈ S j :=
    hS_mono (Nat.succ_le_of_lt hij) (by rw [hS_succ]; exact Finset.mem_insert_self _ _)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun r ↦ by
    rw [hφ_eq (r + 1)]
    exact hnext_gt (S (r + 1)) (φ r)
  obtain ⟨l, ψ, hψ, hlim⟩ := hsub φ hφ_mono
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
  have hlt : dist (V (φ (ψ K))) (V (φ (ψ (K + 1)))) < ε := hK K le_rfl (K + 1) K.le_succ
  have hge : ε ≤ dist (V (φ (ψ (K + 1)))) (V (φ (ψ K))) := by
    have hmem : φ (ψ K) ∈ S (ψ (K + 1)) := hφ_mem (hψ K.lt_succ_self)
    rw [hφ_eq (ψ (K + 1))]
    exact hnext_dist _ _ _ hmem
  rw [dist_comm] at hlt
  linarith

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, ProperSpace (E i)]

/-- **M. Riesz / Fréchet–Kolmogorov total boundedness theorem in `lp E 1`**: when every coordinate
space `E i` is a proper normed additive group, a subset `S ⊆ lp E 1` is totally bounded if and
only if `S` is norm-bounded and uniformly `ℓ¹`-equi-summable. -/
theorem totallyBounded_one_iff {S : Set (lp E 1)} :
    TotallyBounded S ↔ Bornology.IsBounded S ∧ SequenceSpace.IsEquiSummableOne S := by
  refine ⟨fun hS ↦ ⟨hS.isBounded, hS.isEquiSummableOne⟩, ?_⟩
  rintro ⟨hbdd, hequi⟩
  classical
  refine Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let R : ℝ := max M 0
  have hR0 : 0 ≤ R := le_max_right M 0
  obtain ⟨F, hF⟩ := SequenceSpace.isEquiSummableOne_iff_norm_sub_sum.mp hequi
    (ε / 2) (half_pos hε)
  let Φ : (∀ i : F, E i) → lp E 1 := fun u ↦ ∑ i : F, lp.single 1 i.1 (u i)
  have hΦ_cont : Continuous Φ :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (lp.isometry_single i.1).continuous.comp (continuous_apply i)
  have hK_tb : TotallyBounded (Φ '' Metric.closedBall (0 : ∀ i : F, E i) R) :=
    ((isCompact_closedBall (0 : ∀ i : F, E i) R).image hΦ_cont).totallyBounded
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hK_tb (ε / 2) (half_pos hε)
  refine ⟨t, ht_fin, fun v hv ↦ ?_⟩
  let res : ∀ i : F, E i := fun i ↦ v i.1
  have hres_ball : res ∈ Metric.closedBall (0 : ∀ i : F, E i) R := by
    rw [Metric.mem_closedBall, dist_pi_le_iff hR0]
    intro i
    rw [Pi.zero_apply, dist_zero_right]
    exact (lp.norm_apply_le_norm one_ne_zero v i.1).trans ((hM v hv).trans (le_max_left M 0))
  have hΦ_res : Φ res = ∑ i ∈ F, lp.single 1 i (v i) :=
    Finset.sum_coe_sort F fun i ↦ lp.single 1 i (v i)
  obtain ⟨y, hyt, hy_dist⟩ := Set.mem_iUnion₂.mp (ht_cov ⟨res, hres_ball, rfl⟩)
  rw [Metric.mem_ball] at hy_dist
  have hv_approx : dist v (Φ res) < ε / 2 := by
    rw [dist_eq_norm, hΦ_res, SequenceSpace.norm_sub_sum_single_eq,
      SequenceSpace.tsum_ite_notMem_norm_eq]
    exact hF v hv
  exact Set.mem_iUnion₂.mpr
    ⟨y, hyt, (dist_triangle v (Φ res) y).trans_lt (add_lt_add hv_approx hy_dist |>.trans_eq
      (add_halves ε))⟩

/-- **M. Riesz / Fréchet–Kolmogorov relative compactness theorem in `lp E 1`**: when every
coordinate space `E i` is a proper normed additive group, the closure of `S ⊆ lp E 1` is compact
if and only if `S` is norm-bounded and uniformly `ℓ¹`-equi-summable. -/
theorem isCompact_closure_one_iff {S : Set (lp E 1)} :
    IsCompact (closure S) ↔ Bornology.IsBounded S ∧ SequenceSpace.IsEquiSummableOne S := by
  rw [← totallyBounded_one_iff]
  exact ⟨fun h ↦ totallyBounded_closure.mp h.totallyBounded,
    fun h ↦ (totallyBounded_closure.mpr h).isCompact_of_isClosed isClosed_closure⟩

/-- **Sequential M. Riesz / Bolzano–Weierstrass characterization in `lp E 1`**: when every
coordinate space `E i` is proper, every subsequence of `V : ℕ → lp E 1` admits a norm-convergent
further subsequence if and only if `V` is uniformly norm-bounded and `Set.range V` is uniformly
`ℓ¹`-equi-summable. -/
theorem forall_subseq_exists_tendsto_one_iff (V : ℕ → lp E 1) :
    (∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ (l : lp E 1) (ψ : ℕ → ℕ), StrictMono ψ ∧ Tendsto (V ∘ φ ∘ ψ) atTop (𝓝 l)) ↔
      (∃ M : ℝ, ∀ n : ℕ, ‖V n‖ ≤ M) ∧ SequenceSpace.IsEquiSummableOne (Set.range V) := by
  have hbdd_iff : Bornology.IsBounded (Set.range V) ↔ ∃ M : ℝ, ∀ n : ℕ, ‖V n‖ ≤ M := by
    rw [isBounded_iff_forall_norm_le]
    exact ⟨fun ⟨M, hM⟩ ↦ ⟨M, fun n ↦ hM (V n) ⟨n, rfl⟩⟩,
      fun ⟨M, hM⟩ ↦ ⟨M, Set.forall_mem_range.mpr hM⟩⟩
  rw [← hbdd_iff, ← isCompact_closure_one_iff]
  constructor
  · intro hsub
    exact (totallyBounded_closure.mpr
      (totallyBounded_range_of_forall_subseq_exists_tendsto hsub)).isCompact_of_isClosed
      isClosed_closure
  · intro hc φ _
    obtain ⟨l, -, ψ, hψ, hlim⟩ := hc.isSeqCompact fun n ↦ subset_closure ⟨φ n, rfl⟩
    exact ⟨l, ψ, hψ, hlim⟩

end RieszCompactness

end lp

/-! ### Section 3: `ℕ`-indexed tail supremum characterization -/

namespace lp

section NatTail

variable {G : Type*} [NormedAddCommGroup G]

/-- For `v : lp (fun _ : ℕ ↦ G) 1` and `N : ℕ`, the subtype tail sum
`∑' k : {k : ℕ // N < k}, ‖v k‖` equals `‖v‖ - ∑ k ∈ Finset.range (N + 1), ‖v k‖`. -/
theorem tsum_subtype_gt_norm_eq (v : lp (fun _ : ℕ ↦ G) 1) (N : ℕ) :
    (∑' k : {k : ℕ // N < k}, ‖v k‖) = ‖v‖ - ∑ k ∈ Finset.range (N + 1), ‖v k‖ := by
  let f : ℕ → ℝ := fun k ↦ ‖v k‖
  change (∑' k : ↑{k : ℕ | N < k}, f k) = ‖v‖ - ∑ k ∈ Finset.range (N + 1), f k
  rw [tsum_subtype {k : ℕ | N < k} f,
    ← SequenceSpace.tsum_ite_notMem_norm_eq v (Finset.range (N + 1))]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : N < k
  · have hnot : k ∉ Finset.range (N + 1) := by simp [Finset.mem_range]; omega
    simp [f, Set.indicator, hk, hnot]
  · have hmem : k ∈ Finset.range (N + 1) := by simp [Finset.mem_range]; omega
    simp [f, Set.indicator, hk, hmem]

private lemma tsum_subtype_gt_norm_antitone (v : lp (fun _ : ℕ ↦ G) 1) :
    Antitone (fun N : ℕ ↦ ∑' k : {k : ℕ // N < k}, ‖v k‖) := by
  intro N₁ N₂ hN
  dsimp only
  rw [tsum_subtype_gt_norm_eq, tsum_subtype_gt_norm_eq]
  have hle : ∑ k ∈ Finset.range (N₁ + 1), ‖v k‖ ≤ ∑ k ∈ Finset.range (N₂ + 1), ‖v k‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ norm_nonneg _
  linarith

/-- Uniform `ℓ¹`-norm boundedness of `V : ℕ → lp (fun _ : ℕ ↦ G) 1` ensures that for each cutoff
`N : ℕ` the family of tail sums `n ↦ ∑' k : {k : ℕ // N < k}, ‖V n k‖` is bounded above in `ℝ`. -/
theorem bddAbove_range_tsum_subtype_gt {V : ℕ → lp (fun _ : ℕ ↦ G) 1}
    (hM : ∃ M : ℝ, ∀ n : ℕ, (∑' k : ℕ, ‖V n k‖) ≤ M) (N : ℕ) :
    BddAbove (Set.range fun n : ℕ ↦ ∑' k : {k : ℕ // N < k}, ‖V n k‖) := by
  obtain ⟨M, hM⟩ := hM
  refine ⟨M, Set.forall_mem_range.mpr fun n ↦ ?_⟩
  rw [tsum_subtype_gt_norm_eq, lp.norm_eq_tsum_one]
  have hnonneg : 0 ≤ ∑ k ∈ Finset.range (N + 1), ‖V n k‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  linarith [hM n]

end NatTail

end lp

namespace SequenceSpace

section NatEquiSummable

variable {G : Type*} [NormedAddCommGroup G]

/-- On `ℕ`-indexed `ℓ¹`, uniform equi-summability of a set `S` is equivalent to uniform vanishing
of the cutoff tails `∑' k : {k : ℕ // N < k}, ‖v k‖`. -/
theorem isEquiSummableOne_nat_iff (S : Set (lp (fun _ : ℕ ↦ G) 1)) :
    IsEquiSummableOne S ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ v ∈ S, (∑' k : {k : ℕ // N < k}, ‖v k‖) < ε := by
  rw [isEquiSummableOne_iff_norm_sub_sum]
  constructor
  · intro hS ε hε
    obtain ⟨F, hF⟩ := hS ε hε
    refine ⟨F.sup id, fun v hv ↦ ?_⟩
    have hsub : F ⊆ Finset.range (F.sup id + 1) := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
    have hle : ∑ k ∈ F, ‖v k‖ ≤ ∑ k ∈ Finset.range (F.sup id + 1), ‖v k‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
    rw [lp.tsum_subtype_gt_norm_eq]
    linarith [hF v hv]
  · intro htail ε hε
    obtain ⟨N, hN⟩ := htail ε hε
    refine ⟨Finset.range (N + 1), fun v hv ↦ ?_⟩
    rw [← lp.tsum_subtype_gt_norm_eq]
    exact hN v hv

/-- On `ℕ`-indexed `ℓ¹`, uniform equi-summability of the range of `V : ℕ → lp (fun _ : ℕ ↦ G) 1` is
equivalent to `∀ ε > 0, ∃ N : ℕ, ∀ n : ℕ, (∑' k : {k : ℕ // N < k}, ‖V n k‖) < ε`. -/
theorem isEquiSummableOne_range_nat_iff (V : ℕ → lp (fun _ : ℕ ↦ G) 1) :
    IsEquiSummableOne (Set.range V) ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ n : ℕ, (∑' k : {k : ℕ // N < k}, ‖V n k‖) < ε := by
  rw [isEquiSummableOne_nat_iff]
  simp only [Set.forall_mem_range]

end NatEquiSummable

end SequenceSpace

namespace lp

/-- **`ℕ`-indexed sequential M. Riesz theorem via uniform tail suprema**: when `G` is a proper
normed additive group, every subsequence of `V : ℕ → lp (fun _ : ℕ ↦ G) 1` admits a norm-convergent
further subsequence if and only if `V` has uniformly bounded `ℓ¹` sums and the uniform tail
supremum `⨆ n : ℕ, ∑' k : {k : ℕ // N < k}, ‖V n k‖` tends to `0` as `N → ∞`. -/
theorem forall_subseq_exists_tendsto_nat_one_iff {G : Type*}
    [NormedAddCommGroup G] [ProperSpace G] (V : ℕ → lp (fun _ : ℕ ↦ G) 1) :
    (∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ (l : lp (fun _ : ℕ ↦ G) 1) (ψ : ℕ → ℕ),
        StrictMono ψ ∧ Tendsto (V ∘ φ ∘ ψ) atTop (𝓝 l)) ↔
      (∃ M : ℝ, ∀ n : ℕ, (∑' k : ℕ, ‖V n k‖) ≤ M) ∧
        Tendsto (fun N : ℕ ↦ ⨆ n : ℕ, ∑' k : {k : ℕ // N < k}, ‖V n k‖) atTop (𝓝 0) := by
  rw [forall_subseq_exists_tendsto_one_iff]
  have hnorm_iff :
      (∃ M : ℝ, ∀ n : ℕ, ‖V n‖ ≤ M) ↔ ∃ M : ℝ, ∀ n : ℕ, (∑' k : ℕ, ‖V n k‖) ≤ M := by
    simp_rw [lp.norm_eq_tsum_one]
  rw [hnorm_iff]
  refine and_congr_right fun hbdd ↦ ?_
  rw [SequenceSpace.isEquiSummableOne_range_nat_iff]
  constructor
  · intro hequi
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hequi (ε / 2) (half_pos hε)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hnonneg : 0 ≤ ⨆ n : ℕ, ∑' k : {k : ℕ // N < k}, ‖V n k‖ :=
      Real.iSup_nonneg fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _
    have hle : (⨆ n : ℕ, ∑' k : {k : ℕ // N < k}, ‖V n k‖) ≤ ε / 2 :=
      ciSup_le fun n ↦ (tsum_subtype_gt_norm_antitone (V n) hN).trans (hN₀ n).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    linarith
  · intro htend ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend ε hε)
    have hSN : dist (⨆ n : ℕ, ∑' k : {k : ℕ // N < k}, ‖V n k‖) 0 < ε := hN N le_rfl
    rw [Real.dist_eq, sub_zero] at hSN
    refine ⟨N, fun n ↦ ?_⟩
    exact (le_ciSup (bddAbove_range_tsum_subtype_gt hbdd N) n).trans_lt (lt_of_abs_lt hSN)

end lp

/-! ### Section 4: `[Nontrivial]` positive and negative sharpness witnesses -/

namespace SequenceSpace

section Witnesses

/-- Positive witness: the geometrically damped coordinate sequence
`n ↦ (2⁻¹)^n • lp.single 1 n v` is norm-bounded in `lp (fun _ : ℕ ↦ G) 1`. -/
theorem isBounded_range_inv_two_pow_smul_single {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (v : G) :
    Bornology.IsBounded
      (Set.range fun n : ℕ ↦ ((2 : ℝ)⁻¹ ^ n) • lp.single (E := fun _ : ℕ ↦ G) 1 n v) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨‖v‖, Set.forall_mem_range.mpr fun n ↦ ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity), lp.norm_single zero_lt_one]
  exact mul_le_of_le_one_left (norm_nonneg v) (pow_le_one₀ (by positivity) (by norm_num))

/-- Positive witness: the geometrically damped coordinate sequence
`n ↦ (2⁻¹)^n • lp.single 1 n v` is uniformly `ℓ¹`-equi-summable. -/
theorem isEquiSummableOne_range_inv_two_pow_smul_single {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (v : G) :
    IsEquiSummableOne
      (Set.range fun n : ℕ ↦ ((2 : ℝ)⁻¹ ^ n) • lp.single (E := fun _ : ℕ ↦ G) 1 n v) := by
  let V : ℕ → lp (fun _ : ℕ ↦ G) 1 :=
    fun n ↦ ((2 : ℝ)⁻¹ ^ n) • lp.single (E := fun _ : ℕ ↦ G) 1 n v
  rw [isEquiSummableOne_range_nat_iff]
  intro ε hε
  have hlim : Tendsto (fun N : ℕ ↦ (2 : ℝ)⁻¹ ^ N * ‖v‖) atTop (𝓝 0) := by
    simpa only [ zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_const ‖v‖
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨N, fun n ↦ ?_⟩
  by_cases hn : n ≤ N
  · have hzero : (∑' k : {k : ℕ // N < k}, ‖V n k‖) = 0 := by
      have hterm : ∀ k : {k : ℕ // N < k}, ‖V n k‖ = 0 := fun k ↦ by
        have hkn : (k : ℕ) ≠ n := by have := k.2; omega
        simp [V, Pi.single_eq_of_ne hkn]
      simp_rw [hterm, tsum_zero]
    rwa [hzero]
  · have hle_norm : (∑' k : {k : ℕ // N < k}, ‖V n k‖) ≤ ‖V n‖ := by
      rw [lp.tsum_subtype_gt_norm_eq]
      linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range (N + 1)) ↦ norm_nonneg (V n k)]
    have hpow : (2 : ℝ)⁻¹ ^ n * ‖v‖ ≤ (2 : ℝ)⁻¹ ^ N * ‖v‖ :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (not_le.mp hn).le) (norm_nonneg v)
    have hVnorm : ‖V n‖ = (2 : ℝ)⁻¹ ^ n * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), lp.norm_single zero_lt_one]
    exact (hle_norm.trans_eq hVnorm).trans_lt (hpow.trans_lt hN)

/-- Positive witness: over a proper real normed space `G`, the geometrically damped coordinate
sequence `n ↦ (2⁻¹)^n • lp.single 1 n v` has compact closure in `lp (fun _ : ℕ ↦ G) 1`. -/
theorem isCompact_closure_range_inv_two_pow_smul_single {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [ProperSpace G] (v : G) :
    IsCompact
      (closure (Set.range fun n : ℕ ↦ ((2 : ℝ)⁻¹ ^ n) • lp.single (E := fun _ : ℕ ↦ G) 1 n v)) :=
  lp.isCompact_closure_one_iff.mpr
    ⟨isBounded_range_inv_two_pow_smul_single v,
      isEquiSummableOne_range_inv_two_pow_smul_single v⟩

/-- Non-vacuity witness on any nontrivial proper real normed space `G`: there exists an infinite,
norm-bounded, uniformly `ℓ¹`-equi-summable subset of `lp (fun _ : ℕ ↦ G) 1` whose closure is
compact. -/
theorem exists_infinite_isBounded_isEquiSummableOne_isCompact_closure {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [ProperSpace G] [Nontrivial G] :
    ∃ S : Set (lp (fun _ : ℕ ↦ G) 1),
      S.Infinite ∧ Bornology.IsBounded S ∧ IsEquiSummableOne S ∧ IsCompact (closure S) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : G)
  let V : ℕ → lp (fun _ : ℕ ↦ G) 1 :=
    fun n ↦ ((2 : ℝ)⁻¹ ^ n) • lp.single (E := fun _ : ℕ ↦ G) 1 n v
  have hinj : Function.Injective V := by
    intro m n hmn
    by_contra hne
    have hval := congrArg (fun x : lp (fun _ : ℕ ↦ G) 1 ↦ x m) hmn
    simp only [V, lp.coeFn_smul, Pi.smul_apply, lp.single_apply_self,
      lp.single_apply_ne (E := fun _ : ℕ ↦ G) 1 n v hne, smul_zero] at hval
    exact smul_ne_zero (pow_ne_zero m (by norm_num)) hv hval
  exact ⟨Set.range V, Set.infinite_range_of_injective hinj,
    isBounded_range_inv_two_pow_smul_single v,
    isEquiSummableOne_range_inv_two_pow_smul_single v,
    isCompact_closure_range_inv_two_pow_smul_single v⟩

/-- The sequence of coordinate vectors `n ↦ lp.single 1 n v` is uniformly norm-bounded in
`lp (fun _ : ℕ ↦ G) 1` (every term has norm `‖v‖`). -/
theorem isBounded_range_single_one {G : Type*} [NormedAddCommGroup G] (v : G) :
    Bornology.IsBounded (Set.range fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ G) 1 n v) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨‖v‖, Set.forall_mem_range.mpr fun n ↦ ?_⟩
  rw [lp.norm_single zero_lt_one]

/-- Sharpness witness: for any nonzero `v : G`, the bounded coordinate sequence
`n ↦ lp.single 1 n v` fails to be uniformly `ℓ¹`-equi-summable. -/
theorem not_isEquiSummableOne_range_single_one {G : Type*} [NormedAddCommGroup G]
    {v : G} (hv : v ≠ 0) :
    ¬ IsEquiSummableOne (Set.range fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ G) 1 n v) := by
  intro hequi
  obtain ⟨N, hN⟩ :=
    (isEquiSummableOne_range_nat_iff _).mp hequi ‖v‖ (norm_pos_iff.mpr hv)
  have hlt := hN (N + 1)
  rw [lp.tsum_subtype_gt_norm_eq, lp.norm_single zero_lt_one] at hlt
  have hsum_zero :
      ∑ k ∈ Finset.range (N + 1), ‖lp.single (E := fun _ : ℕ ↦ G) 1 (N + 1) v k‖ = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hne : k ≠ N + 1 := by rw [Finset.mem_range] at hk; omega
    simp [Pi.single_eq_of_ne hne]
  rw [hsum_zero, sub_zero] at hlt
  exact lt_irrefl ‖v‖ hlt

/-- Sharpness witness: for any nonzero `v : G`, the closure of `{lp.single 1 n v | n : ℕ}` in
`lp (fun _ : ℕ ↦ G) 1` is not compact. -/
theorem not_isCompact_closure_range_single_one {G : Type*} [NormedAddCommGroup G]
    {v : G} (hv : v ≠ 0) :
    ¬ IsCompact (closure (Set.range fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ G) 1 n v)) :=
  fun hc ↦ not_isEquiSummableOne_range_single_one hv
    (totallyBounded_closure.mp hc.totallyBounded).isEquiSummableOne

/-- Non-tautology and sharpness witness on any nontrivial normed additive group `G`: there exists
a norm-bounded subset of `lp (fun _ : ℕ ↦ G) 1` that is neither uniformly `ℓ¹`-equi-summable nor
relatively compact. -/
theorem exists_isBounded_not_isEquiSummableOne_not_isCompact_closure {G : Type*}
    [NormedAddCommGroup G] [Nontrivial G] :
    ∃ S : Set (lp (fun _ : ℕ ↦ G) 1),
      Bornology.IsBounded S ∧ ¬ IsEquiSummableOne S ∧ ¬ IsCompact (closure S) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : G)
  exact ⟨Set.range fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ G) 1 n v,
    isBounded_range_single_one v,
    not_isEquiSummableOne_range_single_one hv,
    not_isCompact_closure_range_single_one hv⟩

end Witnesses

end SequenceSpace
