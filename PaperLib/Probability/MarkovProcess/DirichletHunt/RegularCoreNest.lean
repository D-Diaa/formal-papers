/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.DirichletHunt.ExcessiveDomination
public import PaperLib.Probability.MarkovProcess.DirichletHunt.OnePointTopology
public import PaperLib.Probability.MarkovProcess.DirichletHunt.SemigroupRegularity
public import PaperLib.Probability.MarkovProcess.FukushimaDirichlet
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Pairing

/-!
# Quasi-Continuous Algebra, Countable Regular Cores, and Simultaneous Nests

This module develops potential-theoretic and approximation foundations for regular symmetric
Dirichlet forms `ProbabilityTheory.SymmetricDirichletForm`:

1. **Quasi-continuous algebra, polar supersets, and capacity Chebyshev**: closure of
   `ℰ.IsQuasiContinuous` under algebraic and lattice operations, quasi-everywhere order
   comparison from almost-everywhere inequalities, open and Borel polar supersets, nullity of
   polar sets, the capacity Chebyshev inequality for quasi-continuous representatives, and
   existence of antitone open nests with geometric capacity decay `ℰ.cap (U k) < 8⁻¹ ^ k` on
   whose complements in `OnePoint E` countable families of domain elements are continuous or
   converge quasi-uniformly along subsequences.
2. **Countable regular core**: `L²`-membership of compactly supported continuous functions,
   closure of `C_c(E, ℝ) ∩ ℰ.domain` under algebraic, lattice, positive-shift, and `[0, 1]`-clamp
   operations, and construction of a countable uniformly dense regular core `B₀ ⊆ C_c(E, ℝ)`.
3. **Simultaneous regular core nest**: given a countable regular core `B₀`, packaging
   quasi-continuous modifications of rational resolvents and semigroups, simultaneous sequences
   `alphaSeq → ∞`, `qSeq → 0⁺`, and `riemannSeq` strictly increasing, and a single antitone open
   nest `nest` on whose one-point complements all modifications are continuous and all three
   approximations converge uniformly.

All results are proved under standard Lean axioms with zero external axioms.
-/

public section

universe u

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal InnerProductSpace MeasureTheory NNReal Topology

open ProbabilityTheory ProbabilityTheory.SymmetricDirichletForm

namespace PaperLib.ProbabilityTheory.SymmetricDirichletForm

/-! ### Private Helpers -/

section Helpers

variable {E : Type u} [TopologicalSpace E] [MeasurableSpace E] {m : Measure E}

private abbrev E1 (ℰ : SymmetricDirichletForm m) :=
  Analysis.DirichletEnergyVec ℰ.isBeurlingDeny zero_lt_one

private lemma ofReal_one_eighth_pow (k : ℕ) :
    ENNReal.ofReal ((1 / 8 : ℝ) ^ k) = (8 : ℝ≥0∞)⁻¹ ^ k := by
  rw [ENNReal.ofReal_pow (by positivity), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

private lemma exists_open_superset_cap_lt_of_cap_lt (ℰ : SymmetricDirichletForm m)
    {A : Set E} {c : ℝ≥0∞} (hA : ℰ.cap A < c) :
    ∃ G : Set E, IsOpen G ∧ A ⊆ G ∧ ℰ.cap G < c := by
  rw [ℰ.cap_apply] at hA
  obtain ⟨G, hG⟩ := iInf_lt_iff.mp hA
  obtain ⟨⟨hGo, hAG⟩, hGc⟩ := iInf_lt_iff.mp hG
  exact ⟨G, hGo, hAG, (ℰ.cap_eq_openCap hGo).symm ▸ hGc⟩

private lemma cap_tail_iUnion_lt (ℰ : SymmetricDirichletForm m) (O : ℕ → Set E)
    (hO_cap : ∀ r, ℰ.cap (O r) ≤ ENNReal.ofReal ((1 / 2 : ℝ) * (1 / 8 : ℝ) ^ r)) (k : ℕ) :
    ℰ.cap (⋃ m : ℕ, O (k + m)) < (8 : ℝ≥0∞)⁻¹ ^ k := by
  have hsum : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (k + m)) := by
    simpa only [pow_add, ← mul_assoc] using
      (summable_geometric_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num) (by norm_num)).mul_left
        ((1 / 2 : ℝ) * (1 / 8 : ℝ) ^ k)
  have htsum : ∑' m : ℕ, (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (k + m) = (4 / 7 : ℝ) * (1 / 8 : ℝ) ^ k := by
    simp_rw [pow_add, ← mul_assoc]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num; ring
  calc ℰ.cap (⋃ m : ℕ, O (k + m))
      ≤ ∑' m : ℕ, ℰ.cap (O (k + m)) := ℰ.cap_countable_subadditive (fun m ↦ O (k + m))
    _ ≤ ∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (k + m)) :=
        tsum_le_tsum fun m ↦ hO_cap (k + m)
    _ = ENNReal.ofReal (∑' m : ℕ, (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (k + m)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum).symm
    _ = ENNReal.ofReal ((4 / 7 : ℝ) * (1 / 8 : ℝ) ^ k) := by rw [htsum]
    _ < ENNReal.ofReal ((1 / 8 : ℝ) ^ k) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
          (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 8) k])
    _ = (8 : ℝ≥0∞)⁻¹ ^ k := ofReal_one_eighth_pow k

private lemma cap_shift_iUnion_lt (ℰ : SymmetricDirichletForm m) (W : ℕ → ℕ → Set E)
    (hW_cap : ∀ i k, ℰ.cap (W i k) < (8 : ℝ≥0∞)⁻¹ ^ k) (k : ℕ) :
    ℰ.cap (⋃ i : ℕ, W i (k + i + 1)) < (8 : ℝ≥0∞)⁻¹ ^ k := by
  have heq : (fun i : ℕ ↦ (1 / 8 : ℝ) ^ (k + i + 1)) =
      fun i : ℕ ↦ (1 / 8 : ℝ) ^ (k + 1) * (1 / 8 : ℝ) ^ i := by
    ext i; rw [show k + i + 1 = (k + 1) + i by omega, pow_add]
  have hsum : Summable (fun i : ℕ ↦ (1 / 8 : ℝ) ^ (k + i + 1)) := by
    rw [heq]
    exact (summable_geometric_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num) (by norm_num)).mul_left _
  have htsum : ∑' i : ℕ, (1 / 8 : ℝ) ^ (k + i + 1) = (1 / 7 : ℝ) * (1 / 8 : ℝ) ^ k := by
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ']
    norm_num; ring
  calc ℰ.cap (⋃ i : ℕ, W i (k + i + 1))
      ≤ ∑' i : ℕ, ℰ.cap (W i (k + i + 1)) := ℰ.cap_countable_subadditive _
    _ ≤ ∑' i : ℕ, ENNReal.ofReal ((1 / 8 : ℝ) ^ (k + i + 1)) :=
        tsum_le_tsum fun i ↦ (hW_cap i (k + i + 1)).le.trans_eq (ofReal_one_eighth_pow _).symm
    _ = ENNReal.ofReal (∑' i : ℕ, (1 / 8 : ℝ) ^ (k + i + 1)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum).symm
    _ = ENNReal.ofReal ((1 / 7 : ℝ) * (1 / 8 : ℝ) ^ k) := by rw [htsum]
    _ < ENNReal.ofReal ((1 / 8 : ℝ) ^ k) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
          (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 8) k])
    _ = (8 : ℝ≥0∞)⁻¹ ^ k := ofReal_one_eighth_pow k

omit [TopologicalSpace E] [MeasurableSpace E] in
private lemma antitone_tail_iUnion (O : ℕ → Set E) :
    Antitone (fun k : ℕ ↦ ⋃ m : ℕ, O (k + m)) := fun k₁ k₂ hle x hx ↦ by
  obtain ⟨m, hm⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨(k₂ - k₁) + m, by rwa [show k₁ + ((k₂ - k₁) + m) = k₂ + m by omega]⟩

omit [TopologicalSpace E] [MeasurableSpace E] in
private lemma antitone_shift_iUnion {W : ℕ → ℕ → Set E} (hW : ∀ i, Antitone (W i)) :
    Antitone (fun k : ℕ ↦ ⋃ i : ℕ, W i (k + i + 1)) := fun k₁ k₂ hle x hx ↦ by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨i, hW i (by omega) hi⟩

omit [TopologicalSpace E] in
private lemma innerOne_abs_le (ℰ : SymmetricDirichletForm m) (u : ℰ.domain) :
    ℰ.innerOne ⟨|(u : Lp ℝ 2 m)|, ℰ.isBeurlingDeny.abs_mem u⟩
      ⟨|(u : Lp ℝ 2 m)|, ℰ.isBeurlingDeny.abs_mem u⟩ ≤ ℰ.innerOne u u := by
  have hu_abs_lp : ‖|(u : Lp ℝ 2 m)|‖ ^ 2 = ‖(u : Lp ℝ 2 m)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ((Lp.coeFn_abs (u : Lp ℝ 2 m)).mono fun x habs ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, habs, abs_mul_abs_self]
  simp only [innerOne_apply, real_inner_self_eq_norm_sq, hu_abs_lp]
  exact add_le_add (ℰ.isBeurlingDeny.energy_abs_le u) le_rfl

private lemma comp_continuous_isQuasiContinuous {ℰ : SymmetricDirichletForm m}
    {u : E → ℝ} (hu : ℰ.IsQuasiContinuous u) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ℰ.IsQuasiContinuous (fun x ↦ φ (u x)) := by
  rw [isQuasiContinuous_iff] at hu ⊢
  intro ε hε
  obtain ⟨G, hGo, hGc, hGu⟩ := hu ε hε
  exact ⟨G, hGo, hGc, hφ.comp_continuousOn hGu⟩

private lemma comp₂_continuous_isQuasiContinuous {ℰ : SymmetricDirichletForm m}
    {u v : E → ℝ} (hu : ℰ.IsQuasiContinuous u) (hv : ℰ.IsQuasiContinuous v)
    {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) :
    ℰ.IsQuasiContinuous (fun x ↦ φ (u x, v x)) := by
  rw [isQuasiContinuous_iff] at hu hv ⊢
  intro ε hε
  let δ : ℝ≥0∞ := min ε 1
  have hδ0 : 0 < δ := lt_min hε zero_lt_one
  obtain ⟨G₁, hG₁o, hG₁c, hG₁u⟩ := hu (δ / 2) (ENNReal.half_pos hδ0.ne')
  obtain ⟨G₂, hG₂o, hG₂c, hG₂v⟩ := hv (δ / 2) (ENNReal.half_pos hδ0.ne')
  refine ⟨G₁ ∪ G₂, hG₁o.union hG₂o,
    (ℰ.cap_union_le hG₁o hG₂o).trans_lt
      (((ENNReal.add_lt_add hG₁c hG₂c).trans_eq (ENNReal.add_halves δ)).trans_le (min_le_left _ _)),
    hφ.comp_continuousOn ((hG₁u.mono (compl_subset_compl.mpr subset_union_left)).prodMk
      (hG₂v.mono (compl_subset_compl.mpr subset_union_right)))⟩

private lemma isQuasiContinuous_finset_sum {ι : Type*} (ℰ : SymmetricDirichletForm m)
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ℰ.IsQuasiContinuous (f i)) :
    ℰ.IsQuasiContinuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using IsQuasiContinuous.of_continuous (ℰ := ℰ) continuous_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact comp₂_continuous_isQuasiContinuous (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) continuous_add

omit [TopologicalSpace E] in
private lemma coeFn_finset_sum_domain {ι : Type*} (ℰ : SymmetricDirichletForm m)
    (s : Finset ι) (g : ι → ℰ.domain) (g_tilde : ι → E → ℝ)
    (hg : ∀ i ∈ s, g_tilde i =ᵐ[m] (g i : E → ℝ)) :
    (fun x ↦ ∑ i ∈ s, g_tilde i x) =ᵐ[m] ((∑ i ∈ s, g i : ℰ.domain) : E → ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, ZeroMemClass.coe_zero]
    exact (Lp.coeFn_zero ℝ 2 m).symm
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Submodule.coe_add]
    filter_upwards [hg a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi),
      Lp.coeFn_add (g a : Lp ℝ 2 m) ((∑ i ∈ s, g i : ℰ.domain) : Lp ℝ 2 m)] with x ha' hs' hadd
    rw [Finset.sum_insert ha, hadd, Pi.add_apply, ha', hs']

private lemma exists_strictMono_subseq_lt {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (b : ℕ → ℝ) (hb : ∀ r, 0 < b r) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ r, a (σ r) < b r := by
  have hstep : ∀ (r k : ℕ), ∃ n : ℕ, k ≤ n ∧ a n < b r := fun r k ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ha.eventually (gt_mem_nhds (hb r)))
    exact ⟨max k N, le_max_left k N, hN _ (le_max_right k N)⟩
  let σ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0 0))
    fun r prev ↦ Classical.choose (hstep (r + 1) (prev + 1))
  refine ⟨σ, strictMono_nat_of_lt_succ fun r ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hstep (r + 1) (σ r + 1))).1, fun r ↦ ?_⟩
  cases r with
  | zero => exact (Classical.choose_spec (hstep 0 0)).2
  | succ r => exact (Classical.choose_spec (hstep (r + 1) (σ r + 1))).2

end Helpers

/-! ### Section 1: Quasi-Continuous Algebra, Order, Polar Supersets, and Capacity Chebyshev -/

section QuasiContinuousAlgebra

variable {E : Type u} [TopologicalSpace E] [MeasurableSpace E] {m : Measure E}

/-- Constant functions are `ℰ`-quasi-continuous. -/
theorem IsQuasiContinuous.const (ℰ : SymmetricDirichletForm m) (c : ℝ) :
    ℰ.IsQuasiContinuous (fun _ ↦ c) :=
  IsQuasiContinuous.of_continuous continuous_const

/-- The sum of two `ℰ`-quasi-continuous functions is `ℰ`-quasi-continuous. -/
theorem IsQuasiContinuous.add {ℰ : SymmetricDirichletForm m} {u v : E → ℝ}
    (hu : ℰ.IsQuasiContinuous u) (hv : ℰ.IsQuasiContinuous v) :
    ℰ.IsQuasiContinuous (fun x ↦ u x + v x) :=
  comp₂_continuous_isQuasiContinuous hu hv continuous_add

/-- The difference of two `ℰ`-quasi-continuous functions is `ℰ`-quasi-continuous. -/
theorem IsQuasiContinuous.sub {ℰ : SymmetricDirichletForm m} {u v : E → ℝ}
    (hu : ℰ.IsQuasiContinuous u) (hv : ℰ.IsQuasiContinuous v) :
    ℰ.IsQuasiContinuous (fun x ↦ u x - v x) :=
  comp₂_continuous_isQuasiContinuous hu hv continuous_sub

/-- The negation of an `ℰ`-quasi-continuous function is `ℰ`-quasi-continuous. -/
theorem IsQuasiContinuous.neg {ℰ : SymmetricDirichletForm m} {u : E → ℝ}
    (hu : ℰ.IsQuasiContinuous u) :
    ℰ.IsQuasiContinuous (fun x ↦ -u x) :=
  comp_continuous_isQuasiContinuous hu continuous_neg

/-- Scalar multiples of an `ℰ`-quasi-continuous function are `ℰ`-quasi-continuous. -/
theorem IsQuasiContinuous.smul {ℰ : SymmetricDirichletForm m} {u : E → ℝ}
    (c : ℝ) (hu : ℰ.IsQuasiContinuous u) :
    ℰ.IsQuasiContinuous (fun x ↦ c * u x) :=
  comp_continuous_isQuasiContinuous hu (continuous_const.mul continuous_id)

/-- The product of two `ℰ`-quasi-continuous functions is `ℰ`-quasi-continuous. -/
theorem IsQuasiContinuous.mul {ℰ : SymmetricDirichletForm m} {u v : E → ℝ}
    (hu : ℰ.IsQuasiContinuous u) (hv : ℰ.IsQuasiContinuous v) :
    ℰ.IsQuasiContinuous (fun x ↦ u x * v x) :=
  comp₂_continuous_isQuasiContinuous hu hv continuous_mul

/-- The absolute value of an `ℰ`-quasi-continuous function is `ℰ`-quasi-continuous. -/
theorem IsQuasiContinuous.abs {ℰ : SymmetricDirichletForm m} {u : E → ℝ}
    (hu : ℰ.IsQuasiContinuous u) :
    ℰ.IsQuasiContinuous (fun x ↦ |u x|) :=
  comp_continuous_isQuasiContinuous hu continuous_abs

/-- The pointwise supremum of two `ℰ`-quasi-continuous functions is `ℰ`-quasi-continuous. -/
theorem IsQuasiContinuous.sup {ℰ : SymmetricDirichletForm m} {u v : E → ℝ}
    (hu : ℰ.IsQuasiContinuous u) (hv : ℰ.IsQuasiContinuous v) :
    ℰ.IsQuasiContinuous (fun x ↦ u x ⊔ v x) :=
  comp₂_continuous_isQuasiContinuous hu hv continuous_sup

/-- The pointwise infimum of two `ℰ`-quasi-continuous functions is `ℰ`-quasi-continuous. -/
theorem IsQuasiContinuous.inf {ℰ : SymmetricDirichletForm m} {u v : E → ℝ}
    (hu : ℰ.IsQuasiContinuous u) (hv : ℰ.IsQuasiContinuous v) :
    ℰ.IsQuasiContinuous (fun x ↦ u x ⊓ v x) :=
  comp₂_continuous_isQuasiContinuous hu hv continuous_inf

/-- If two `ℰ`-quasi-continuous functions satisfy `u ≤ᵐ[m] v`, then `{x | v x < u x}` is polar. -/
theorem IsQuasiContinuous.isPolarZero_lt_of_ae_le {ℰ : SymmetricDirichletForm m}
    {u v : E → ℝ} (hu : ℰ.IsQuasiContinuous u) (hv : ℰ.IsQuasiContinuous v)
    (hle : u ≤ᵐ[m] v) :
    ℰ.IsPolarZero {x | v x < u x} := by
  have hset : {x | v x < u x} = {x | ((u x - v x) ⊔ 0) ≠ (0 : ℝ)} := by
    ext x; simp only [mem_ofPred_eq, ne_eq, sup_eq_right, sub_nonpos, not_le]
  rw [hset]
  exact ℰ.isPolarZero_eq_of_ae_eq
    (IsQuasiContinuous.sup (IsQuasiContinuous.sub hu hv) (IsQuasiContinuous.const ℰ 0))
    (IsQuasiContinuous.const ℰ 0) (hle.mono fun x hx ↦ max_eq_right (sub_nonpos.mpr hx))

/-- Every polar set admits open supersets of arbitrarily small positive capacity. -/
theorem exists_open_superset_cap_lt_of_isPolarZero (ℰ : SymmetricDirichletForm m)
    {A : Set E} (hA : ℰ.IsPolarZero A) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ G : Set E, IsOpen G ∧ A ⊆ G ∧ ℰ.cap G < ε :=
  (exists_open_superset_cap_lt_of_cap_lt ℰ) ((ℰ.isPolarZero_iff A).mp hA ▸ hε)

/-- Every polar set is contained in a measurable polar set. -/
theorem exists_borel_isPolarZero_superset [OpensMeasurableSpace E]
    (ℰ : SymmetricDirichletForm m) {A : Set E} (hA : ℰ.IsPolarZero A) :
    ∃ B : Set E, MeasurableSet B ∧ A ⊆ B ∧ ℰ.IsPolarZero B := by
  choose G hGo hAG hGc using fun n : ℕ ↦
    (exists_open_superset_cap_lt_of_isPolarZero ℰ) hA
      (show (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ n from
        ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) n)
  refine ⟨⋂ n, G n, MeasurableSet.iInter fun n ↦ (hGo n).measurableSet, subset_iInter hAG, ?_⟩
  rw [isPolarZero_iff]
  exact le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
      fun n ↦ (ℰ.cap_mono (iInter_subset G n)).trans (hGc n).le)
    bot_le

/-- Every polar set has `m`-measure zero. -/
theorem measure_eq_zero_of_isPolarZero [OpensMeasurableSpace E]
    (ℰ : SymmetricDirichletForm m) {A : Set E} (hA : ℰ.IsPolarZero A) :
    m A = 0 := by
  by_contra hne
  obtain ⟨G, hGo, hAG, hGc⟩ :=
    (exists_open_superset_cap_lt_of_isPolarZero ℰ) hA (lt_min (pos_iff_ne_zero.mpr hne) zero_lt_one)
  exact (((measure_mono hAG).trans (ℰ.measure_le_cap hGo)).trans_lt
    (hGc.trans_le (min_le_left _ _))).false

/-- **Capacity Chebyshev inequality for quasi-continuous representatives**: if `u ∈ ℰ.domain` has
quasi-continuous modification `u_tilde`, then for every `λ > 0`,
`Cap({x | λ < |u_tilde x|}) ≤ ENNReal.ofReal (ℰ₁(u, u) / λ²)`. -/
theorem chebyshev_cap_le_of_isQuasiContinuous (ℰ : SymmetricDirichletForm m)
    {u : ℰ.domain} {u_tilde : E → ℝ}
    (hu_qc : ℰ.IsQuasiContinuous u_tilde) (hu_ae : u_tilde =ᵐ[m] (u : E → ℝ))
    {lam : ℝ} (hlam : 0 < lam) :
    ℰ.cap {x | lam < |u_tilde x|} ≤ ENNReal.ofReal (ℰ.innerOne u u / lam ^ 2) := by
  classical
  let a : ℝ := Real.sqrt (ℰ.innerOne u u) / lam
  have ha_sq : a ^ 2 = ℰ.innerOne u u / lam ^ 2 := by
    dsimp only [a]; rw [div_pow, Real.sq_sqrt (ℰ.innerOne_nonneg u)]
  have hbound : ∀ δ : ℝ, 0 < δ →
      ℰ.cap {x | lam < |u_tilde x|} ≤ ENNReal.ofReal ((Real.sqrt δ + a) ^ 2) := by
    intro δ hδ
    obtain ⟨G, hGo, hGc, hGu⟩ :=
      (ℰ.isQuasiContinuous_iff u_tilde).mp hu_qc (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
    have hG_lt : ℰ.openCap G < ⊤ :=
      ((ℰ.cap_eq_openCap hGo).symm ▸ hGc).trans ENNReal.ofReal_lt_top
    let eG : ℰ.domain := ℰ.equilibriumPotential hG_lt
    have heG_en : ℰ.innerOne eG eG ≤ δ := by
      rw [ℰ.equilibriumPotential_innerOne hG_lt]
      have hle : (ℰ.openCap G).toReal ≤ (ENNReal.ofReal δ).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top ((ℰ.cap_eq_openCap hGo).symm ▸ hGc.le)
      rwa [ENNReal.toReal_ofReal hδ.le] at hle
    obtain ⟨V, hVo, hVeq⟩ := isOpen_induced_iff.mp
      ((continuous_abs.comp_continuousOn hGu).domRestrict.isOpen_preimage (Ioi lam) isOpen_Ioi)
    have hVG {x : E} (hxG : x ∉ G) : x ∈ V ↔ lam < |u_tilde x| := by
      simpa [Set.mem_Ioi] using Set.ext_iff.mp hVeq ⟨x, hxG⟩
    let u_abs : ℰ.domain := ⟨|(u : Lp ℝ 2 m)|, ℰ.isBeurlingDeny.abs_mem u⟩
    let w : ℰ.domain := eG + lam⁻¹ • u_abs
    have hw_adm : ∀ᵐ x ∂m, x ∈ G ∪ V → 1 ≤ (w : E → ℝ) x := by
      filter_upwards [(ℰ.equilibriumPotential_ae_properties hG_lt).1,
        (ℰ.equilibriumPotential_ae_properties hG_lt).2.2, hu_ae,
        Lp.coeFn_add (eG : Lp ℝ 2 m) (lam⁻¹ • (u_abs : Lp ℝ 2 m)),
        Lp.coeFn_smul lam⁻¹ (u_abs : Lp ℝ 2 m), Lp.coeFn_abs (u : Lp ℝ 2 m)]
        with x he0 he1 hu_eq hadd hsm habs hxW
      change 1 ≤ (eG.1 + lam⁻¹ • u_abs.1) x
      rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul]
      change 1 ≤ (eG : E → ℝ) x + lam⁻¹ * (|(u : Lp ℝ 2 m)|) x
      rw [habs, ← hu_eq]
      have hterm_nn : 0 ≤ lam⁻¹ * |u_tilde x| := mul_nonneg (inv_nonneg.mpr hlam.le) (abs_nonneg _)
      by_cases hxG : x ∈ G
      · rw [he1 hxG]; linarith
      · have hge1 : 1 ≤ lam⁻¹ * |u_tilde x| := by
          rw [← div_eq_inv_mul, one_le_div hlam]
          exact ((hVG hxG).mp (hxW.resolve_left hxG)).le
        have he0' : (0 : ℝ) ≤ (eG : E → ℝ) x := he0
        linarith
    have hsubW : {x | lam < |u_tilde x|} ⊆ G ∪ V := fun x hx ↦
      if hxG : x ∈ G then Or.inl hxG else Or.inr ((hVG hxG).mpr hx)
    refine ((ℰ.cap_mono hsubW).trans
      ((ℰ.cap_eq_openCap (hGo.union hVo)).symm ▸ ℰ.openCap_le_of_ae hw_adm)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hw_vec : (⟨w⟩ : (E1 ℰ)) = (⟨eG⟩ : (E1 ℰ)) + lam⁻¹ • (⟨u_abs⟩ : (E1 ℰ)) := by ext1; rfl
    have heG_norm : ‖(⟨eG⟩ : (E1 ℰ))‖ ≤ Real.sqrt δ :=
      Real.le_sqrt_of_sq_le ((ℰ.innerOne_self_eq_energyOneVec_norm_sq eG).symm ▸ heG_en)
    have hu_abs_norm : ‖(⟨u_abs⟩ : (E1 ℰ))‖ ≤ Real.sqrt (ℰ.innerOne u u) :=
      Real.le_sqrt_of_sq_le
        ((ℰ.innerOne_self_eq_energyOneVec_norm_sq u_abs).symm ▸ (innerOne_abs_le ℰ) u)
    have hw_norm : ‖(⟨w⟩ : (E1 ℰ))‖ ≤ Real.sqrt δ + a := by
      rw [hw_vec]
      calc ‖(⟨eG⟩ : (E1 ℰ)) + lam⁻¹ • (⟨u_abs⟩ : (E1 ℰ))‖
          ≤ ‖(⟨eG⟩ : (E1 ℰ))‖ + ‖lam⁻¹ • (⟨u_abs⟩ : (E1 ℰ))‖ := norm_add_le _ _
        _ = ‖(⟨eG⟩ : (E1 ℰ))‖ + lam⁻¹ * ‖(⟨u_abs⟩ : (E1 ℰ))‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
        _ ≤ Real.sqrt δ + lam⁻¹ * Real.sqrt (ℰ.innerOne u u) :=
            add_le_add heG_norm (mul_le_mul_of_nonneg_left hu_abs_norm (inv_nonneg.mpr hlam.le))
        _ = Real.sqrt δ + a := by dsimp only [a]; rw [div_eq_inv_mul]
    rw [ℰ.innerOne_self_eq_energyOneVec_norm_sq w]
    exact pow_le_pow_left₀ (norm_nonneg _) hw_norm 2
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((Real.sqrt (1 / ((n : ℝ) + 1)) + a) ^ 2))
      atTop (𝓝 (ENNReal.ofReal (ℰ.innerOne u u / lam ^ 2))) := by
    rw [← ha_sq]
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero, Function.comp_def] using
        Real.continuous_sqrt.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [zero_add] using (hsqrt.add tendsto_const_nhds).pow 2
  exact ge_of_tendsto hlim (Eventually.of_forall fun n : ℕ ↦
    hbound (1 / ((n : ℝ) + 1)) (div_pos zero_lt_one (Nat.cast_add_one_pos n)))

private lemma exists_nest_of_chebyshev_tail (ℰ : SymmetricDirichletForm m)
    {u : ℕ → ℰ.domain} {v : ℰ.domain} {u_tilde : ℕ → E → ℝ} {v_tilde : E → ℝ}
    (hu : ∀ r, ℰ.IsQuasiContinuous (u_tilde r) ∧ u_tilde r =ᵐ[m] (u r : E → ℝ))
    (hv : ℰ.IsQuasiContinuous v_tilde ∧ v_tilde =ᵐ[m] (v : E → ℝ))
    {i₀ : ℕ}
    (hsmall : ∀ r ≥ i₀, ℰ.innerOne (u r - v) (u r - v) <
      ((1 / 2 : ℝ) ^ (r + 1)) ^ 2 * ((1 / 2 : ℝ) * (1 / 8 : ℝ) ^ r)) :
    ∃ W : ℕ → Set E,
      (∀ k, IsOpen (W k)) ∧ Antitone W ∧ (∀ k, ℰ.cap (W k) < (8 : ℝ≥0∞)⁻¹ ^ k) ∧
      (∀ k, TendstoUniformlyOn
        (fun r (y : OnePoint E) ↦ Option.elim y 0 (u_tilde r))
        (fun (y : OnePoint E) ↦ Option.elim y 0 v_tilde)
        atTop (OnePoint.some '' W k)ᶜ) := by
  have hO : ∀ r : ℕ, ∃ O : Set E, IsOpen O ∧
      (i₀ ≤ r → {x : E | (1 / 2 : ℝ) ^ (r + 1) < |u_tilde r x - v_tilde x|} ⊆ O) ∧
      ℰ.cap O < ENNReal.ofReal ((1 / 2 : ℝ) * (1 / 8 : ℝ) ^ r) := by
    intro r
    by_cases hr : i₀ ≤ r
    · have hae : (fun x ↦ u_tilde r x - v_tilde x) =ᵐ[m] ((u r - v : ℰ.domain) : E → ℝ) := by
        filter_upwards [(hu r).2, hv.2, Lp.coeFn_sub (u r : Lp ℝ 2 m) (v : Lp ℝ 2 m)]
          with x hux hvx hsub
        change u_tilde r x - v_tilde x = ((u r : Lp ℝ 2 m) - (v : Lp ℝ 2 m)) x
        rw [hsub, Pi.sub_apply, hux, hvx]
      have hcheb := chebyshev_cap_le_of_isQuasiContinuous (ℰ := ℰ)
        (IsQuasiContinuous.sub (hu r).1 hv.1) hae
        (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (r + 1))
      have hlt : ℰ.innerOne (u r - v) (u r - v) / ((1 / 2 : ℝ) ^ (r + 1)) ^ 2 <
          (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ r := by
        rw [div_lt_iff₀ (by positivity)]; linarith [hsmall r hr]
      obtain ⟨O, hOo, hOsub, hOc⟩ := (exists_open_superset_cap_lt_of_cap_lt ℰ)
        (hcheb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt))
      exact ⟨O, hOo, fun _ ↦ hOsub, hOc⟩
    · exact ⟨∅, isOpen_empty, fun h ↦ (hr h).elim,
        by rw [ℰ.cap_empty]; exact ENNReal.ofReal_pos.mpr (by positivity)⟩
  choose O hOo hOsub hOc using hO
  let W : ℕ → Set E := fun k ↦ ⋃ r : ℕ, O (k + r)
  refine ⟨W, fun k ↦ isOpen_iUnion fun r ↦ hOo (k + r), antitone_tail_iUnion O,
    fun k ↦ (cap_tail_iUnion_lt ℰ) O (fun r ↦ (hOc r).le) k, fun k ↦ ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine eventually_atTop.mpr ⟨max (max k i₀) N, fun r hr y hy ↦ ?_⟩
  cases y with
  | infty => simpa [OnePoint.infty] using hε
  | coe x =>
    rw [Real.dist_eq, abs_sub_comm]
    have hxW : x ∉ W k := fun hx ↦ hy ⟨x, hx, rfl⟩
    have hxO : x ∉ O r := fun hx ↦
      hxW (mem_iUnion.mpr ⟨r - k, by rwa [show k + (r - k) = r by omega]⟩)
    have hle : |u_tilde r x - v_tilde x| ≤ (1 / 2 : ℝ) ^ (r + 1) :=
      le_of_not_gt fun hgt ↦ hxO (hOsub r (by omega) hgt)
    exact hle.trans_lt ((pow_le_pow_of_le_one (by positivity) (by norm_num)
      (by omega : N ≤ r + 1)).trans_lt hN)

/-- Any countable family of `ℰ`-quasi-continuous functions is simultaneously continuous on the
complements of an antitone open nest `U` with `ℰ.cap (U k) < 8⁻¹ ^ k`. -/
theorem exists_open_nest_of_countable_isQuasiContinuous (ℰ : SymmetricDirichletForm m)
    (u : ℕ → E → ℝ) (hu : ∀ n, ℰ.IsQuasiContinuous (u n)) :
    ∃ U : ℕ → Set E,
      (∀ k, IsOpen (U k)) ∧ Antitone U ∧ (∀ k, ℰ.cap (U k) < (8 : ℝ≥0∞)⁻¹ ^ k) ∧
      (∀ n k, ContinuousOn (u n) (U k)ᶜ) := by
  have hsingle : ∀ n : ℕ, ∃ W : ℕ → Set E,
      (∀ k, IsOpen (W k)) ∧ Antitone W ∧ (∀ k, ℰ.cap (W k) < (8 : ℝ≥0∞)⁻¹ ^ k) ∧
      (∀ k, ContinuousOn (u n) (W k)ᶜ) := fun n ↦ by
    choose O hOo hOc hOu using fun r : ℕ ↦
      (ℰ.isQuasiContinuous_iff (u n)).mp (hu n)
        (ENNReal.ofReal ((1 / 2 : ℝ) * (1 / 8 : ℝ) ^ r)) (ENNReal.ofReal_pos.mpr (by positivity))
    exact ⟨fun k ↦ ⋃ r : ℕ, O (k + r), fun k ↦ isOpen_iUnion fun r ↦ hOo (k + r),
      antitone_tail_iUnion O, fun k ↦ (cap_tail_iUnion_lt ℰ) O (fun r ↦ (hOc r).le) k,
      fun k ↦ (hOu k).mono (compl_subset_compl.mpr (subset_iUnion_of_subset 0 (by simp)))⟩
  choose W hWo hWanti hWcap hWcont using hsingle
  exact ⟨fun k ↦ ⋃ i : ℕ, W i (k + i + 1),
    fun k ↦ isOpen_iUnion fun i ↦ hWo i (k + i + 1), antitone_shift_iUnion hWanti,
    fun k ↦ (cap_shift_iUnion_lt ℰ) W hWcap k,
    fun n k ↦ (hWcont n (k + n + 1)).mono
      (compl_subset_compl.mpr (subset_iUnion_of_subset n subset_rfl))⟩

/-- For a regular symmetric Dirichlet form, every countable family of quasi-continuous
modifications of elements of `ℰ.domain` extends by `0` at `OnePoint.infty` to functions continuous
on `(OnePoint.some '' U k)ᶜ` along an antitone open nest `U` with `ℰ.cap (U k) < 8⁻¹ ^ k`. -/
theorem exists_open_nest_continuousOn_onePoint_of_domain (ℰ : SymmetricDirichletForm m)
    (hReg : ℰ.IsRegular) (u : ℕ → ℰ.domain) (u_tilde : ℕ → E → ℝ)
    (hu : ∀ n, ℰ.IsQuasiContinuous (u_tilde n) ∧ u_tilde n =ᵐ[m] (u n : E → ℝ)) :
    ∃ U : ℕ → Set E,
      (∀ k, IsOpen (U k)) ∧ Antitone U ∧ (∀ k, ℰ.cap (U k) < (8 : ℝ≥0∞)⁻¹ ^ k) ∧
      (∀ n k, ContinuousOn (fun y : OnePoint E ↦ Option.elim y 0 (u_tilde n))
        (OnePoint.some '' U k)ᶜ) := by
  have hsingle : ∀ n : ℕ, ∃ W : ℕ → Set E,
      (∀ k, IsOpen (W k)) ∧ Antitone W ∧ (∀ k, ℰ.cap (W k) < (8 : ℝ≥0∞)⁻¹ ^ k) ∧
      (∀ k, ContinuousOn (fun y : OnePoint E ↦ Option.elim y 0 (u_tilde n))
        (OnePoint.some '' W k)ᶜ) := fun n ↦ by
    choose v g hvg_ae hvu_en using fun r : ℕ ↦
      ((ℰ.isRegular_iff).mp hReg).1 (u n)
        (((1 / 2 : ℝ) ^ (r + 1)) ^ 2 * ((1 / 2 : ℝ) * (1 / 8 : ℝ) ^ r)) (by positivity)
    obtain ⟨W, hWo, hWanti, hWc, hWunif⟩ := exists_nest_of_chebyshev_tail (ℰ := ℰ)
      (u := v) (v := u n) (u_tilde := fun r ↦ (g r : E → ℝ)) (v_tilde := u_tilde n)
      (hu := fun r ↦ ⟨IsQuasiContinuous.of_continuous (g r).continuous, (hvg_ae r).symm⟩)
      (hv := hu n) (i₀ := 0) (hsmall := fun r _ ↦ hvu_en r)
    refine ⟨W, hWo, hWanti, hWc, fun k ↦ ?_⟩
    refine (hWunif k).continuousOn (Frequently.of_forall fun r ↦ ?_)
    have heq : (fun y : OnePoint E ↦ Option.elim y 0 (g r)) =
        (onePointExtendCc (g r) : OnePoint E → ℝ) := (onePointExtendCc_def (g r)).symm
    rw [heq]
    exact (onePointExtendCc (g r)).continuous.continuousOn
  choose W hWo hWanti hWcap hWcont using hsingle
  exact ⟨fun k ↦ ⋃ i : ℕ, W i (k + i + 1),
    fun k ↦ isOpen_iUnion fun i ↦ hWo i (k + i + 1), antitone_shift_iUnion hWanti,
    fun k ↦ (cap_shift_iUnion_lt ℰ) W hWcap k,
    fun n k ↦ (hWcont n (k + n + 1)).mono
      (compl_subset_compl.mpr (image_mono (subset_iUnion_of_subset n subset_rfl)))⟩

/-- Every `ℰ₁`-convergent sequence in `ℰ.domain` has a subsequence whose quasi-continuous
modifications (extended by `0` at `OnePoint.infty`) converge uniformly on `(OnePoint.some '' U k)ᶜ`
for an antitone open nest `U` with `ℰ.cap (U k) < 8⁻¹ ^ k`. -/
theorem exists_subseq_tendstoUniformlyOn_onePoint_of_tendsto_innerOne
    (ℰ : SymmetricDirichletForm m)
    (u : ℕ → ℰ.domain) (v : ℰ.domain) (u_tilde : ℕ → E → ℝ) (v_tilde : E → ℝ)
    (hu : ∀ n, ℰ.IsQuasiContinuous (u_tilde n) ∧ u_tilde n =ᵐ[m] (u n : E → ℝ))
    (hv : ℰ.IsQuasiContinuous v_tilde ∧ v_tilde =ᵐ[m] (v : E → ℝ))
    (htend : Tendsto (fun n ↦ ℰ.innerOne (u n - v) (u n - v)) atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (U : ℕ → Set E),
      StrictMono σ ∧ (∀ k, IsOpen (U k)) ∧ Antitone U ∧
      (∀ k, ℰ.cap (U k) < (8 : ℝ≥0∞)⁻¹ ^ k) ∧
      (∀ k, TendstoUniformlyOn
        (fun r (y : OnePoint E) ↦ Option.elim y 0 (u_tilde (σ r)))
        (fun (y : OnePoint E) ↦ Option.elim y 0 v_tilde)
        atTop (OnePoint.some '' U k)ᶜ) := by
  obtain ⟨σ, hσ_mono, hσ_lt⟩ := exists_strictMono_subseq_lt htend
    (fun r ↦ ((1 / 2 : ℝ) ^ (r + 1)) ^ 2 * ((1 / 2 : ℝ) * (1 / 8 : ℝ) ^ r))
    (fun _ ↦ by positivity)
  obtain ⟨U, hUo, hUanti, hUc, hUunif⟩ := exists_nest_of_chebyshev_tail (ℰ := ℰ)
    (u := fun r ↦ u (σ r)) (v := v) (u_tilde := fun r ↦ u_tilde (σ r)) (v_tilde := v_tilde)
    (hu := fun r ↦ hu (σ r)) (hv := hv) (i₀ := 0) (hsmall := fun r _ ↦ hσ_lt r)
  exact ⟨σ, U, hσ_mono, hUo, hUanti, hUc, hUunif⟩

end QuasiContinuousAlgebra

/-! ### Section 2: Countable Regular Core `B₀ ⊆ C_c(E, ℝ) ∩ ℰ.domain` -/

section CountableRegularCore

variable {E : Type u} [TopologicalSpace E] [MeasurableSpace E] {m : Measure E}

/-- Every compactly supported continuous function belongs to `L²(m)` when `m` is finite on
compacts. -/
theorem memLp_two_of_cc [BorelSpace E] [IsFiniteMeasureOnCompacts m] (f : C_c(E, ℝ)) :
    MemLp (f : E → ℝ) 2 m := by
  have hK : IsCompact (tsupport f) := f.hasCompactSupport
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn f.continuous.continuousOn
  let M : ℝ := max C 0
  have hmem_ind : MemLp ((tsupport f).indicator (fun _ ↦ M)) 2 m :=
    memLp_indicator_const 2 (isClosed_tsupport f).measurableSet.nullMeasurableSet M
      (Or.inr hK.measure_lt_top.ne)
  refine hmem_ind.mono' f.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ tsupport f
  · rw [indicator_of_mem hx]
    exact (hC x hx).trans (le_max_left C 0)
  · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, norm_zero]

omit [MeasurableSpace E] in
private lemma cc_bdd (f : C_c(E, ℝ)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E, |f x| ≤ M := by
  obtain ⟨C, hC⟩ := f.hasCompactSupport.exists_bound_of_continuousOn f.continuous.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · have h1 : |f x| ≤ C := by simpa [Real.norm_eq_abs] using hC x hx
    exact h1.trans (le_max_left C 0)
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_right C 0

private lemma isNormalContraction_shiftPos {c : ℝ} (hc : 0 < c) :
    IsNormalContraction (fun t : ℝ ↦ max (t - c) 0) := by
  refine ⟨by change max (0 - c) 0 = 0; rw [zero_sub]; exact max_eq_right (by linarith),
    LipschitzWith.of_dist_le_mul fun s t ↦ ?_⟩
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  simpa only [sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (s - c) (t - c) 0

private lemma isNormalContraction_minOne :
    IsNormalContraction (fun t : ℝ ↦ min (max t 0) 1) := by
  refine ⟨by simp, LipschitzWith.of_dist_le_mul fun s t ↦ ?_⟩
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have h1 := abs_min_sub_min_le_max (max s 0) 1 (max t 0) 1
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg (max s 0 - max t 0))] at h1
  exact h1.trans (abs_max_sub_max_le_abs s t 0)

/-- The zero function in `C_c(E, ℝ)` lies in `ℰ.domain`. -/
theorem cc_zero_mem_domain [BorelSpace E] [IsFiniteMeasureOnCompacts m]
    (ℰ : SymmetricDirichletForm m) :
    (memLp_two_of_cc (m := m) (0 : C_c(E, ℝ))).toLp ((0 : C_c(E, ℝ)) : E → ℝ) ∈ ℰ.domain := by
  rw [show (memLp_two_of_cc (m := m) (0 : C_c(E, ℝ))).toLp ((0 : C_c(E, ℝ)) : E → ℝ) = 0 from
    Lp.ext (by filter_upwards [(memLp_two_of_cc (m := m) (0 : C_c(E, ℝ))).coeFn_toLp,
      Lp.coeFn_zero ℝ 2 m] with x h1 h2; rw [h1, h2]; rfl)]
  exact ℰ.domain.zero_mem

/-- `C_c(E, ℝ) ∩ ℰ.domain` is closed under addition. -/
theorem cc_add_mem_domain [BorelSpace E] [IsFiniteMeasureOnCompacts m]
    (ℰ : SymmetricDirichletForm m) {f g : C_c(E, ℝ)}
    (hf : (memLp_two_of_cc (m := m) f).toLp (f : E → ℝ) ∈ ℰ.domain)
    (hg : (memLp_two_of_cc (m := m) g).toLp (g : E → ℝ) ∈ ℰ.domain) :
    (memLp_two_of_cc (m := m) (f + g)).toLp ((f + g : C_c(E, ℝ)) : E → ℝ) ∈ ℰ.domain := by
  rw [show (memLp_two_of_cc (m := m) (f + g)).toLp ((f + g : C_c(E, ℝ)) : E → ℝ) =
      (memLp_two_of_cc (m := m) f).toLp (f : E → ℝ) +
      (memLp_two_of_cc (m := m) g).toLp (g : E → ℝ) from Lp.ext (by
    filter_upwards [(memLp_two_of_cc (m := m) (f + g)).coeFn_toLp,
      (memLp_two_of_cc (m := m) f).coeFn_toLp, (memLp_two_of_cc (m := m) g).coeFn_toLp,
      Lp.coeFn_add ((memLp_two_of_cc (m := m) f).toLp (f : E → ℝ))
        ((memLp_two_of_cc (m := m) g).toLp (g : E → ℝ))] with x hfg hf' hg' hadd
    rw [hfg, hadd, Pi.add_apply, hf', hg']; rfl)]
  exact ℰ.domain.add_mem hf hg

/-- `C_c(E, ℝ) ∩ ℰ.domain` is closed under subtraction. -/
theorem cc_sub_mem_domain [BorelSpace E] [IsFiniteMeasureOnCompacts m]
    (ℰ : SymmetricDirichletForm m) {f g : C_c(E, ℝ)}
    (hf : (memLp_two_of_cc (m := m) f).toLp (f : E → ℝ) ∈ ℰ.domain)
    (hg : (memLp_two_of_cc (m := m) g).toLp (g : E → ℝ) ∈ ℰ.domain) :
    (memLp_two_of_cc (m := m) (f - g)).toLp ((f - g : C_c(E, ℝ)) : E → ℝ) ∈ ℰ.domain := by
  rw [show (memLp_two_of_cc (m := m) (f - g)).toLp ((f - g : C_c(E, ℝ)) : E → ℝ) =
      (memLp_two_of_cc (m := m) f).toLp (f : E → ℝ) -
      (memLp_two_of_cc (m := m) g).toLp (g : E → ℝ) from Lp.ext (by
    filter_upwards [(memLp_two_of_cc (m := m) (f - g)).coeFn_toLp,
      (memLp_two_of_cc (m := m) f).coeFn_toLp, (memLp_two_of_cc (m := m) g).coeFn_toLp,
      Lp.coeFn_sub ((memLp_two_of_cc (m := m) f).toLp (f : E → ℝ))
        ((memLp_two_of_cc (m := m) g).toLp (g : E → ℝ))] with x hfg hf' hg' hsub
    rw [hfg, hsub, Pi.sub_apply, hf', hg']; rfl)]
  exact ℰ.domain.sub_mem hf hg

/-- `C_c(E, ℝ) ∩ ℰ.domain` is closed under scalar multiplication. -/
theorem cc_smul_mem_domain [BorelSpace E] [IsFiniteMeasureOnCompacts m]
    (ℰ : SymmetricDirichletForm m) (c : ℝ) {f : C_c(E, ℝ)}
    (hf : (memLp_two_of_cc (m := m) f).toLp (f : E → ℝ) ∈ ℰ.domain) :
    (memLp_two_of_cc (m := m) (c • f)).toLp ((c • f : C_c(E, ℝ)) : E → ℝ) ∈ ℰ.domain := by
  rw [show (memLp_two_of_cc (m := m) (c • f)).toLp ((c • f : C_c(E, ℝ)) : E → ℝ) =
      c • (memLp_two_of_cc (m := m) f).toLp (f : E → ℝ) from Lp.ext (by
    filter_upwards [(memLp_two_of_cc (m := m) (c • f)).coeFn_toLp,
      (memLp_two_of_cc (m := m) f).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_two_of_cc (m := m) f).toLp (f : E → ℝ))] with x hcf hf' hsm
    rw [hcf, hsm, Pi.smul_apply, hf']; rfl)]
  exact ℰ.domain.smul_mem c hf

/-- `C_c(E, ℝ) ∩ ℰ.domain` is closed under pointwise multiplication. -/
theorem cc_mul_mem_domain [BorelSpace E] [IsFiniteMeasureOnCompacts m]
    (ℰ : SymmetricDirichletForm m) {f g : C_c(E, ℝ)}
    (hf : (memLp_two_of_cc (m := m) f).toLp (f : E → ℝ) ∈ ℰ.domain)
    (hg : (memLp_two_of_cc (m := m) g).toLp (g : E → ℝ) ∈ ℰ.domain) :
    (memLp_two_of_cc (m := m) (f * g)).toLp ((f * g : C_c(E, ℝ)) : E → ℝ) ∈ ℰ.domain := by
  obtain ⟨M₁, hM₁, hbf⟩ := cc_bdd f
  obtain ⟨M₂, _, hbg⟩ := cc_bdd g
  let u : ℰ.domain := ⟨(memLp_two_of_cc (m := m) f).toLp (f : E → ℝ), hf⟩
  let v : ℰ.domain := ⟨(memLp_two_of_cc (m := m) g).toLp (g : E → ℝ), hg⟩
  refine mul_mem_domain_of_bdd (ℰ := ℰ) (u := u) (v := v) (M := max M₁ M₂)
    (le_trans hM₁ (le_max_left _ _)) ?_ ?_ ?_
  · filter_upwards [(memLp_two_of_cc (m := m) f).coeFn_toLp] with x hfx
    change |((memLp_two_of_cc (m := m) f).toLp (f : E → ℝ)) x| ≤ max M₁ M₂
    rw [hfx]; exact (hbf x).trans (le_max_left _ _)
  · filter_upwards [(memLp_two_of_cc (m := m) g).coeFn_toLp] with x hgx
    change |((memLp_two_of_cc (m := m) g).toLp (g : E → ℝ)) x| ≤ max M₁ M₂
    rw [hgx]; exact (hbg x).trans (le_max_right _ _)
  · filter_upwards [(memLp_two_of_cc (m := m) (f * g)).coeFn_toLp,
      (memLp_two_of_cc (m := m) f).coeFn_toLp,
      (memLp_two_of_cc (m := m) g).coeFn_toLp] with x hfg hfx hgx
    rw [hfg]
    change f x * g x = ((memLp_two_of_cc (m := m) f).toLp (f : E → ℝ)) x *
      ((memLp_two_of_cc (m := m) g).toLp (g : E → ℝ)) x
    rw [hfx, hgx]

/-- `C_c(E, ℝ) ∩ ℰ.domain` is closed under pointwise supremum. -/
theorem cc_sup_mem_domain [BorelSpace E] [IsFiniteMeasureOnCompacts m]
    (ℰ : SymmetricDirichletForm m) {f g : C_c(E, ℝ)}
    (hf : (memLp_two_of_cc (m := m) f).toLp (f : E → ℝ) ∈ ℰ.domain)
    (hg : (memLp_two_of_cc (m := m) g).toLp (g : E → ℝ) ∈ ℰ.domain) :
    (memLp_two_of_cc (m := m) (f ⊔ g)).toLp ((f ⊔ g : C_c(E, ℝ)) : E → ℝ) ∈ ℰ.domain := by
  rw [show (memLp_two_of_cc (m := m) (f ⊔ g)).toLp ((f ⊔ g : C_c(E, ℝ)) : E → ℝ) =
      (memLp_two_of_cc (m := m) f).toLp (f : E → ℝ) ⊔
      (memLp_two_of_cc (m := m) g).toLp (g : E → ℝ) from Lp.ext (by
    filter_upwards [(memLp_two_of_cc (m := m) (f ⊔ g)).coeFn_toLp,
      (memLp_two_of_cc (m := m) f).coeFn_toLp, (memLp_two_of_cc (m := m) g).coeFn_toLp,
      Lp.coeFn_sup ((memLp_two_of_cc (m := m) f).toLp (f : E → ℝ))
        ((memLp_two_of_cc (m := m) g).toLp (g : E → ℝ))] with x hfg hf' hg' hsup
    rw [hfg, hsup, Pi.sup_apply, hf', hg']; rfl)]
  exact ℰ.isBeurlingDeny.sup_mem ⟨_, hf⟩ ⟨_, hg⟩

/-- `C_c(E, ℝ) ∩ ℰ.domain` is closed under pointwise infimum. -/
theorem cc_inf_mem_domain [BorelSpace E] [IsFiniteMeasureOnCompacts m]
    (ℰ : SymmetricDirichletForm m) {f g : C_c(E, ℝ)}
    (hf : (memLp_two_of_cc (m := m) f).toLp (f : E → ℝ) ∈ ℰ.domain)
    (hg : (memLp_two_of_cc (m := m) g).toLp (g : E → ℝ) ∈ ℰ.domain) :
    (memLp_two_of_cc (m := m) (f ⊓ g)).toLp ((f ⊓ g : C_c(E, ℝ)) : E → ℝ) ∈ ℰ.domain := by
  rw [show (memLp_two_of_cc (m := m) (f ⊓ g)).toLp ((f ⊓ g : C_c(E, ℝ)) : E → ℝ) =
      (memLp_two_of_cc (m := m) f).toLp (f : E → ℝ) ⊓
      (memLp_two_of_cc (m := m) g).toLp (g : E → ℝ) from Lp.ext (by
    filter_upwards [(memLp_two_of_cc (m := m) (f ⊓ g)).coeFn_toLp,
      (memLp_two_of_cc (m := m) f).coeFn_toLp, (memLp_two_of_cc (m := m) g).coeFn_toLp,
      Lp.coeFn_inf ((memLp_two_of_cc (m := m) f).toLp (f : E → ℝ))
        ((memLp_two_of_cc (m := m) g).toLp (g : E → ℝ))] with x hfg hf' hg' hinf
    rw [hfg, hinf, Pi.inf_apply, hf', hg']; rfl)]
  exact ℰ.isBeurlingDeny.inf_mem ⟨_, hf⟩ ⟨_, hg⟩

/-- `C_c(E, ℝ) ∩ ℰ.domain` is closed under positive downward shift `x ↦ max (f x - c) 0`. -/
theorem cc_shiftPos_mem_domain [BorelSpace E] [IsFiniteMeasureOnCompacts m]
    (ℰ : SymmetricDirichletForm m) {f : C_c(E, ℝ)} {c : ℝ} (hc : 0 < c)
    (hf : (memLp_two_of_cc (m := m) f).toLp (f : E → ℝ) ∈ ℰ.domain) :
    (memLp_two_of_cc (m := m) (compactlySupportedShiftPos f c hc)).toLp
      ((compactlySupportedShiftPos f c hc : C_c(E, ℝ)) : E → ℝ) ∈ ℰ.domain := by
  obtain ⟨v, hv_ae, -⟩ := ℰ.normalContraction_le (isNormalContraction_shiftPos hc) ⟨_, hf⟩
  rw [show (memLp_two_of_cc (m := m) (compactlySupportedShiftPos f c hc)).toLp
      ((compactlySupportedShiftPos f c hc : C_c(E, ℝ)) : E → ℝ) = (v : Lp ℝ 2 m) from Lp.ext (by
    filter_upwards [(memLp_two_of_cc (m := m) (compactlySupportedShiftPos f c hc)).coeFn_toLp,
      (memLp_two_of_cc (m := m) f).coeFn_toLp, hv_ae] with x h1 h2 h3
    rw [h1, compactlySupportedShiftPos_apply, h3, ← h2])]
  exact v.2

/-- `C_c(E, ℝ) ∩ ℰ.domain` is closed under `[0, 1]`-clamping `x ↦ min (max (f x) 0) 1`. -/
theorem cc_minOne_mem_domain [BorelSpace E] [IsFiniteMeasureOnCompacts m]
    (ℰ : SymmetricDirichletForm m) {f : C_c(E, ℝ)}
    (hf : (memLp_two_of_cc (m := m) f).toLp (f : E → ℝ) ∈ ℰ.domain) :
    (memLp_two_of_cc (m := m) (compactlySupportedMinOne f)).toLp
      ((compactlySupportedMinOne f : C_c(E, ℝ)) : E → ℝ) ∈ ℰ.domain := by
  obtain ⟨v, hv_ae, -⟩ := ℰ.normalContraction_le isNormalContraction_minOne ⟨_, hf⟩
  rw [show (memLp_two_of_cc (m := m) (compactlySupportedMinOne f)).toLp
      ((compactlySupportedMinOne f : C_c(E, ℝ)) : E → ℝ) = (v : Lp ℝ 2 m) from Lp.ext (by
    filter_upwards [(memLp_two_of_cc (m := m) (compactlySupportedMinOne f)).coeFn_toLp,
      (memLp_two_of_cc (m := m) f).coeFn_toLp, hv_ae] with x h1 h2 h3
    rw [h1, compactlySupportedMinOne_apply, h3, ← h2])]
  exact v.2

/-- Every regular symmetric Dirichlet form on a locally compact, Hausdorff, second-countable space
with a Radon-finite measure `m` admits a countable uniformly dense core `B₀ ⊆ C_c(E, ℝ) ∩ ℰ.domain`
closed under `0`, `+`, `-`, `*`, `⊔`, `⊓`, rational scaling, positive rational downward shifts,
and `[0, 1]`-clamping. -/
theorem exists_countable_regularCore
    [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E]
    [BorelSpace E] [IsFiniteMeasureOnCompacts m]
    (ℰ : SymmetricDirichletForm m) (hReg : ℰ.IsRegular) :
    ∃ B₀ : Set C_c(E, ℝ),
      B₀.Countable ∧
      (0 : C_c(E, ℝ)) ∈ B₀ ∧
      (∀ f ∈ B₀, (memLp_two_of_cc (m := m) f).toLp (f : E → ℝ) ∈ ℰ.domain) ∧
      (∀ (g : C_c(E, ℝ)) (ε : ℝ), 0 < ε → ∃ f ∈ B₀, ∀ x : E, |f x - g x| < ε) ∧
      (∀ f ∈ B₀, ∀ g ∈ B₀,
        f + g ∈ B₀ ∧ f - g ∈ B₀ ∧ f * g ∈ B₀ ∧ f ⊔ g ∈ B₀ ∧ f ⊓ g ∈ B₀) ∧
      (∀ (q : ℚ) (f : C_c(E, ℝ)), f ∈ B₀ → (q : ℝ) • f ∈ B₀) ∧
      (∀ (q : ℚ) (hq : 0 < q) (f : C_c(E, ℝ)), f ∈ B₀ →
        compactlySupportedShiftPos f (q : ℝ) (Rat.cast_pos.mpr hq) ∈ B₀) ∧
      (∀ f ∈ B₀, compactlySupportedMinOne f ∈ B₀) := by
  obtain ⟨D, hD_count, hD_dense⟩ := exists_countable_uniformlyDense_cc (E := E)
  have : Countable D := hD_count.to_subtype
  have happrox : ∀ (d : D) (n : ℕ), ∃ g : C_c(E, ℝ),
      (memLp_two_of_cc (m := m) g).toLp (g : E → ℝ) ∈ ℰ.domain ∧
      ∀ x : E, |g x - d.1 x| < 1 / ((n : ℝ) + 1) := fun d n ↦ by
    obtain ⟨v, g, hvg_ae, hgd⟩ :=
      ((ℰ.isRegular_iff).mp hReg).2 d.1 (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨g, ?_, hgd⟩
    rw [show (memLp_two_of_cc (m := m) g).toLp (g : E → ℝ) = (v : Lp ℝ 2 m) from Lp.ext (by
      filter_upwards [(memLp_two_of_cc (m := m) g).coeFn_toLp, hvg_ae] with x h1 h2; rw [h1, h2])]
    exact v.2
  choose g₀ hg₀_dom hg₀_close using happrox
  let S₀ : Set C_c(E, ℝ) := {0} ∪ range (fun p : D × ℕ ↦ g₀ p.1 p.2)
  let step : Set C_c(E, ℝ) → Set C_c(E, ℝ) := fun A ↦
    A ∪
    ((fun p : C_c(E, ℝ) × C_c(E, ℝ) ↦ p.1 + p.2) '' (A ×ˢ A)) ∪
    ((fun p : C_c(E, ℝ) × C_c(E, ℝ) ↦ p.1 - p.2) '' (A ×ˢ A)) ∪
    ((fun p : C_c(E, ℝ) × C_c(E, ℝ) ↦ p.1 * p.2) '' (A ×ˢ A)) ∪
    ((fun p : C_c(E, ℝ) × C_c(E, ℝ) ↦ p.1 ⊔ p.2) '' (A ×ˢ A)) ∪
    ((fun p : C_c(E, ℝ) × C_c(E, ℝ) ↦ p.1 ⊓ p.2) '' (A ×ˢ A)) ∪
    ((fun p : ℚ × C_c(E, ℝ) ↦ (p.1 : ℝ) • p.2) '' (Set.univ ×ˢ A)) ∪
    ((fun p : {q : ℚ // 0 < q} × C_c(E, ℝ) ↦
        compactlySupportedShiftPos p.2 (p.1.1 : ℝ) (Rat.cast_pos.mpr p.1.2)) ''
      (Set.univ ×ˢ A)) ∪
    (compactlySupportedMinOne '' A)
  let S : ℕ → Set C_c(E, ℝ) := Nat.rec S₀ (fun _ A ↦ step A)
  have hS_mono : Monotone S := monotone_nat_of_le_succ fun k x hx ↦
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))))
  have hS_count : ∀ k, (S k).Countable := fun k ↦ by
    induction k with
    | zero => exact (countable_singleton 0).union (countable_range _)
    | succ k ih =>
      have hprod : (S k ×ˢ S k).Countable := ih.prod ih
      have hQ : (Set.univ ×ˢ S k : Set (ℚ × C_c(E, ℝ))).Countable := (Set.to_countable _).prod ih
      have hQp : (Set.univ ×ˢ S k : Set ({q : ℚ // 0 < q} × C_c(E, ℝ))).Countable :=
        (Set.to_countable _).prod ih
      exact ((((((((ih.union (hprod.image _)).union (hprod.image _)).union
        (hprod.image _)).union (hprod.image _)).union (hprod.image _)).union
        (hQ.image _)).union (hQp.image _)).union (ih.image _))
  have hS_dom : ∀ k, ∀ f ∈ S k, (memLp_two_of_cc (m := m) f).toLp (f : E → ℝ) ∈ ℰ.domain := by
    intro k
    induction k with
    | zero =>
      rintro f (rfl | ⟨⟨d, n⟩, rfl⟩)
      · exact (cc_zero_mem_domain ℰ)
      · exact hg₀_dom d n
    | succ k ih =>
      intro f hf
      rcases hf with (((((((hf | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩) | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩) |
        ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩) | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩) | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩) |
        ⟨⟨q, a⟩, ⟨_, ha⟩, rfl⟩) | ⟨⟨q, a⟩, ⟨_, ha⟩, rfl⟩) | ⟨a, ha, rfl⟩
      · exact ih f hf
      · exact (cc_add_mem_domain ℰ) (ih a ha) (ih b hb)
      · exact (cc_sub_mem_domain ℰ) (ih a ha) (ih b hb)
      · exact (cc_mul_mem_domain ℰ) (ih a ha) (ih b hb)
      · exact (cc_sup_mem_domain ℰ) (ih a ha) (ih b hb)
      · exact (cc_inf_mem_domain ℰ) (ih a ha) (ih b hb)
      · exact (cc_smul_mem_domain ℰ) (q : ℝ) (ih a ha)
      · exact (cc_shiftPos_mem_domain ℰ) (Rat.cast_pos.mpr q.2) (ih a ha)
      · exact (cc_minOne_mem_domain ℰ) (ih a ha)
  let B₀ : Set C_c(E, ℝ) := ⋃ k : ℕ, S k
  refine ⟨B₀, countable_iUnion hS_count, mem_iUnion.mpr ⟨0, Or.inl rfl⟩,
    fun f hf ↦ by obtain ⟨k, hk⟩ := mem_iUnion.mp hf; exact hS_dom k f hk,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro g ε hε
    obtain ⟨d, hdD, hdg⟩ := hD_dense g (half_pos hε)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨g₀ ⟨d, hdD⟩ n, mem_iUnion.mpr ⟨0, Or.inr ⟨(⟨d, hdD⟩, n), rfl⟩⟩, fun x ↦ ?_⟩
    have htri := abs_sub_le (g₀ ⟨d, hdD⟩ n x) (d x) (g x)
    linarith [hg₀_close ⟨d, hdD⟩ n x, hdg x, hn]
  · intro f hf g hg
    obtain ⟨k₁, hk₁⟩ := mem_iUnion.mp hf
    obtain ⟨k₂, hk₂⟩ := mem_iUnion.mp hg
    have hf' : f ∈ S (max k₁ k₂) := hS_mono (le_max_left k₁ k₂) hk₁
    have hg' : g ∈ S (max k₁ k₂) := hS_mono (le_max_right k₁ k₂) hk₂
    refine ⟨mem_iUnion.mpr ⟨max k₁ k₂ + 1, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (Or.inr ⟨(f, g), ⟨hf', hg'⟩, rfl⟩)))))))⟩,
      mem_iUnion.mpr ⟨max k₁ k₂ + 1, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨(f, g), ⟨hf', hg'⟩, rfl⟩))))))⟩,
      mem_iUnion.mpr ⟨max k₁ k₂ + 1, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨(f, g), ⟨hf', hg'⟩, rfl⟩)))))⟩,
      mem_iUnion.mpr ⟨max k₁ k₂ + 1, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨(f, g), ⟨hf', hg'⟩, rfl⟩))))⟩,
      mem_iUnion.mpr ⟨max k₁ k₂ + 1, Or.inl (Or.inl (Or.inl (Or.inr
        ⟨(f, g), ⟨hf', hg'⟩, rfl⟩)))⟩⟩
  · intro q f hf
    obtain ⟨k, hk⟩ := mem_iUnion.mp hf
    exact mem_iUnion.mpr ⟨k + 1, Or.inl (Or.inl (Or.inr ⟨(q, f), ⟨trivial, hk⟩, rfl⟩))⟩
  · intro q hq f hf
    obtain ⟨k, hk⟩ := mem_iUnion.mp hf
    exact mem_iUnion.mpr ⟨k + 1, Or.inl (Or.inr ⟨(⟨q, hq⟩, f), ⟨trivial, hk⟩, rfl⟩)⟩
  · intro f hf
    obtain ⟨k, hk⟩ := mem_iUnion.mp hf
    exact mem_iUnion.mpr ⟨k + 1, Or.inr ⟨f, hk, rfl⟩⟩

end CountableRegularCore

/-! ### Section 3: Simultaneous Regular Core Nest & Quasi-Uniform Subsequences -/

section SimultaneousRegularCoreNest

variable {E : Type u} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  {m : Measure E} [IsFiniteMeasureOnCompacts m]

/-- Simultaneous regular core nest packaging quasi-continuous modifications of rational resolvents
and semigroups on a countable regular core `B₀`, together with simultaneous sequences
`alphaSeq → ∞`, `qSeq → 0⁺`, `riemannSeq` strictly increasing, and an antitone open nest `nest`
with `ℰ.cap (nest k) < 8⁻¹ ^ k` on whose one-point complements all modifications are continuous
and all three approximations converge uniformly. -/
structure RegularCoreNest (ℰ : SymmetricDirichletForm m) (B₀ : Set C_c(E, ℝ)) where
  /-- Quasi-continuous modification of `ℰ.resolvent α f` for positive rational `α` and `f ∈ B₀`. -/
  resMod : {q : ℚ // 0 < q} → B₀ → E → ℝ
  /-- Quasi-continuous modification of `semigroup ℰ q f` for positive rational `q` and `f ∈ B₀`. -/
  sgMod : {q : ℚ // 0 < q} → B₀ → E → ℝ
  /-- Each `resMod α f` is `ℰ`-quasi-continuous. -/
  resMod_qc : ∀ (α : {q : ℚ // 0 < q}) (f : B₀), ℰ.IsQuasiContinuous (resMod α f)
  /-- Each `resMod α f` is an `m`-a.e. representative of `ℰ.resolvent α f`. -/
  resMod_ae : ∀ (α : {q : ℚ // 0 < q}) (f : B₀),
    resMod α f =ᵐ[m]
      ((ℰ.resolvent (Rat.cast_pos.mpr α.2)
        ((memLp_two_of_cc (m := m) f.1).toLp (f.1 : E → ℝ)) : ℰ.domain) : E → ℝ)
  /-- Each `sgMod q f` is `ℰ`-quasi-continuous. -/
  sgMod_qc : ∀ (q : {q : ℚ // 0 < q}) (f : B₀), ℰ.IsQuasiContinuous (sgMod q f)
  /-- Each `sgMod q f` is an `m`-a.e. representative of `(semigroup ℰ) q f`. -/
  sgMod_ae : ∀ (q : {q : ℚ // 0 < q}) (f : B₀),
    sgMod q f =ᵐ[m]
      (((semigroup ℰ) ⟨(q.1 : ℝ), (Rat.cast_pos.mpr q.2).le⟩
        ((memLp_two_of_cc (m := m) f.1).toLp (f.1 : E → ℝ)) : Lp ℝ 2 m) : E → ℝ)
  /-- Simultaneous sequence of positive rational resolvent parameters diverging to `∞`. -/
  alphaSeq : ℕ → {q : ℚ // 0 < q}
  /-- Divergence `alphaSeq r → ∞`. -/
  tendsto_alphaSeq : Tendsto (fun r ↦ ((alphaSeq r).1 : ℝ)) atTop atTop
  /-- Simultaneous sequence of positive rational semigroup times converging to `0`. -/
  qSeq : ℕ → {q : ℚ // 0 < q}
  /-- Convergence `qSeq r → 0`. -/
  tendsto_qSeq : Tendsto (fun r ↦ ((qSeq r).1 : ℝ)) atTop (𝓝 0)
  /-- Strictly increasing sequence of dyadic refinement levels for resolvent Riemann sums. -/
  riemannSeq : ℕ → ℕ
  /-- Strict monotonicity of `riemannSeq`. -/
  strictMono_riemannSeq : StrictMono riemannSeq
  /-- Antitone nest of open sets with geometric capacity decay `ℰ.cap (nest k) < 8⁻¹ ^ k`. -/
  nest : ℕ → Set E
  /-- Each `nest k` is open. -/
  isOpen_nest : ∀ k, IsOpen (nest k)
  /-- The open nest is antitone. -/
  antitone_nest : Antitone nest
  /-- Geometric capacity bound `ℰ.cap (nest k) < 8⁻¹ ^ k`. -/
  cap_nest_lt : ∀ k, ℰ.cap (nest k) < (8 : ℝ≥0∞)⁻¹ ^ k
  /-- Continuity on `(OnePoint.some '' nest k)ᶜ` of the zero-at-infinity extension of `resMod`. -/
  continuousOn_resMod : ∀ (k : ℕ) (α : {q : ℚ // 0 < q}) (f : B₀),
    ContinuousOn (fun y : OnePoint E ↦ Option.elim y 0 (resMod α f))
      (OnePoint.some '' nest k)ᶜ
  /-- Continuity on `(OnePoint.some '' nest k)ᶜ` of the zero-at-infinity extension of `sgMod`. -/
  continuousOn_sgMod : ∀ (k : ℕ) (q : {q : ℚ // 0 < q}) (f : B₀),
    ContinuousOn (fun y : OnePoint E ↦ Option.elim y 0 (sgMod q f))
      (OnePoint.some '' nest k)ᶜ
  /-- Quasi-uniform convergence `α_r G_{α_r} f → f` on `(OnePoint.some '' nest k)ᶜ`. -/
  tendstoUniformlyOn_resMod : ∀ (k : ℕ) (f : B₀),
    TendstoUniformlyOn
      (fun r (y : OnePoint E) ↦ ((alphaSeq r).1 : ℝ) * Option.elim y 0 (resMod (alphaSeq r) f))
      (onePointExtendCc f.1) atTop (OnePoint.some '' nest k)ᶜ
  /-- Quasi-uniform convergence `T_{q_r} f → f` on `(OnePoint.some '' nest k)ᶜ`. -/
  tendstoUniformlyOn_sgMod : ∀ (k : ℕ) (f : B₀),
    TendstoUniformlyOn
      (fun r (y : OnePoint E) ↦ Option.elim y 0 (sgMod (qSeq r) f))
      (onePointExtendCc f.1) atTop (OnePoint.some '' nest k)ᶜ
  /-- Quasi-uniform convergence of dyadic resolvent Riemann sums to `resMod α f` on
  `(OnePoint.some '' nest k)ᶜ`. -/
  tendstoUniformlyOn_riemannSum : ∀ (k : ℕ) (α : {q : ℚ // 0 < q}) (f : B₀),
    TendstoUniformlyOn
      (fun r (y : OnePoint E) ↦
        ∑ j ∈ Finset.Icc 1 (riemannSeq r * 2 ^ riemannSeq r),
          if hj : 0 < j then
            ((2 : ℝ)⁻¹ ^ riemannSeq r *
              Real.exp (-((α.1 : ℝ) * ((j : ℝ) / (2 : ℝ) ^ riemannSeq r)))) *
              Option.elim y 0
                (sgMod ⟨(j : ℚ) / 2 ^ riemannSeq r,
                  div_pos (Nat.cast_pos.mpr hj) (by positivity)⟩ f)
          else 0)
      (fun (y : OnePoint E) ↦ Option.elim y 0 (resMod α f)) atTop (OnePoint.some '' nest k)ᶜ

omit [BorelSpace E] [IsFiniteMeasureOnCompacts m] in
private lemma cap_union_five_lt (ℰ : SymmetricDirichletForm m)
    {W₁ W₂ W₃ W₄ W₅ : ℕ → Set E}
    (h1o : ∀ k, IsOpen (W₁ k)) (h2o : ∀ k, IsOpen (W₂ k)) (h3o : ∀ k, IsOpen (W₃ k))
    (h4o : ∀ k, IsOpen (W₄ k)) (h5o : ∀ k, IsOpen (W₅ k))
    (h1c : ∀ k, ℰ.cap (W₁ k) < (8 : ℝ≥0∞)⁻¹ ^ k) (h2c : ∀ k, ℰ.cap (W₂ k) < (8 : ℝ≥0∞)⁻¹ ^ k)
    (h3c : ∀ k, ℰ.cap (W₃ k) < (8 : ℝ≥0∞)⁻¹ ^ k) (h4c : ∀ k, ℰ.cap (W₄ k) < (8 : ℝ≥0∞)⁻¹ ^ k)
    (h5c : ∀ k, ℰ.cap (W₅ k) < (8 : ℝ≥0∞)⁻¹ ^ k) (k : ℕ) :
    ℰ.cap (W₁ (k + 1) ∪ W₂ (k + 1) ∪ W₃ (k + 1) ∪ W₄ (k + 1) ∪ W₅ (k + 1)) <
      (8 : ℝ≥0∞)⁻¹ ^ k := by
  have hle1 := ℰ.cap_union_le
    ((((h1o (k + 1)).union (h2o (k + 1))).union (h3o (k + 1))).union (h4o (k + 1))) (h5o (k + 1))
  have hle2 := ℰ.cap_union_le
    (((h1o (k + 1)).union (h2o (k + 1))).union (h3o (k + 1))) (h4o (k + 1))
  have hle3 := ℰ.cap_union_le ((h1o (k + 1)).union (h2o (k + 1))) (h3o (k + 1))
  have hle4 := ℰ.cap_union_le (h1o (k + 1)) (h2o (k + 1))
  have hsum : ℰ.cap (W₁ (k + 1) ∪ W₂ (k + 1) ∪ W₃ (k + 1) ∪ W₄ (k + 1) ∪ W₅ (k + 1)) ≤
      ℰ.cap (W₁ (k + 1)) + ℰ.cap (W₂ (k + 1)) + ℰ.cap (W₃ (k + 1)) +
        ℰ.cap (W₄ (k + 1)) + ℰ.cap (W₅ (k + 1)) :=
    hle1.trans ((add_le_add hle2 le_rfl).trans
      ((add_le_add (add_le_add hle3 le_rfl) le_rfl).trans
        (add_le_add (add_le_add (add_le_add hle4 le_rfl) le_rfl) le_rfl)))
  have h' : ∀ {a : ℝ≥0∞}, a < (8 : ℝ≥0∞)⁻¹ ^ (k + 1) →
      a ≤ ENNReal.ofReal ((1 / 8 : ℝ) ^ (k + 1)) := fun h ↦
    h.le.trans_eq (ofReal_one_eighth_pow (k + 1)).symm
  calc ℰ.cap (W₁ (k + 1) ∪ W₂ (k + 1) ∪ W₃ (k + 1) ∪ W₄ (k + 1) ∪ W₅ (k + 1))
      ≤ ENNReal.ofReal ((1 / 8 : ℝ) ^ (k + 1)) + ENNReal.ofReal ((1 / 8 : ℝ) ^ (k + 1)) +
        ENNReal.ofReal ((1 / 8 : ℝ) ^ (k + 1)) + ENNReal.ofReal ((1 / 8 : ℝ) ^ (k + 1)) +
        ENNReal.ofReal ((1 / 8 : ℝ) ^ (k + 1)) :=
        hsum.trans (add_le_add (add_le_add (add_le_add (add_le_add
          (h' (h1c (k + 1))) (h' (h2c (k + 1)))) (h' (h3c (k + 1)))) (h' (h4c (k + 1))))
          (h' (h5c (k + 1))))
    _ = ENNReal.ofReal ((5 / 8 : ℝ) * (1 / 8 : ℝ) ^ k) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; rw [pow_succ']; ring
    _ < ENNReal.ofReal ((1 / 8 : ℝ) ^ k) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
          (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 8) k])
    _ = (8 : ℝ≥0∞)⁻¹ ^ k := ofReal_one_eighth_pow k

omit [TopologicalSpace E] [BorelSpace E] [IsFiniteMeasureOnCompacts m] in
private lemma exists_alphaSeq_for_enum (ℰ : SymmetricDirichletForm m)
    (u : ℕ → ℰ.domain) :
    ∃ alphaSeq : ℕ → {q : ℚ // 0 < q},
      Tendsto (fun r ↦ ((alphaSeq r).1 : ℝ)) atTop atTop ∧
      ∀ (i r : ℕ), i ≤ r →
        ℰ.innerOne
          (((alphaSeq r).1 : ℝ) • ℰ.resolvent (Rat.cast_pos.mpr (alphaSeq r).2) (u i : Lp ℝ 2 m) -
            u i)
          (((alphaSeq r).1 : ℝ) • ℰ.resolvent (Rat.cast_pos.mpr (alphaSeq r).2) (u i : Lp ℝ 2 m) -
            u i) < ((1 / 2 : ℝ) ^ (r + 1)) ^ 2 * ((1 / 2 : ℝ) * (1 / 8 : ℝ) ^ r) := by
  let thresh : ℕ → ℝ := fun r ↦ ((1 / 2 : ℝ) ^ (r + 1)) ^ 2 * ((1 / 2 : ℝ) * (1 / 8 : ℝ) ^ r)
  have hstep : ∀ r : ℕ, ∃ α : {q : ℚ // 0 < q}, (r + 1 : ℝ) ≤ (α.1 : ℝ) ∧
      ∀ i ≤ r, ℰ.innerOne
        ((α.1 : ℝ) • ℰ.resolvent (Rat.cast_pos.mpr α.2) (u i : Lp ℝ 2 m) - u i)
        ((α.1 : ℝ) • ℰ.resolvent (Rat.cast_pos.mpr α.2) (u i : Lp ℝ 2 m) - u i) < thresh r := by
    intro r
    have hev : ∀ i : Fin (r + 1), ∃ B : ℝ, ∀ α : ℝ, B ≤ α → ∀ hα0 : 0 < α,
        ℰ.innerOne (α • ℰ.resolvent hα0 (u i.1 : Lp ℝ 2 m) - u i.1)
          (α • ℰ.resolvent hα0 (u i.1 : Lp ℝ 2 m) - u i.1) < thresh r := fun i ↦ by
      obtain ⟨B, hB⟩ := eventually_atTop.mp
        (((tendsto_resolvent_innerOne ℰ) (u i.1)).eventually
          (gt_mem_nhds (by positivity : 0 < thresh r)))
      exact ⟨B, fun α hαB hα0 ↦ by simpa only [hα0, ↓reduceDIte] using hB α hαB⟩
    choose B hB using hev
    let Bmax : ℝ := max ((r + 1 : ℕ) : ℝ)
      ((Finset.univ : Finset (Fin (r + 1))).sup' Finset.univ_nonempty B)
    obtain ⟨M, hM⟩ := exists_nat_gt Bmax
    have hMpos : 0 < M := by
      have : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans hM.le)
      exact_mod_cast this
    refine ⟨⟨(M : ℚ), Nat.cast_pos.mpr hMpos⟩, ?_, fun i hi ↦ ?_⟩
    · rw [Rat.cast_natCast]; exact ((by push_cast; rfl : (r + 1 : ℝ) = ((r + 1 : ℕ) : ℝ)).trans_le
        ((le_max_left _ _).trans hM.le))
    · have hBi : B ⟨i, Nat.lt_succ_of_le hi⟩ ≤ ((M : ℚ) : ℝ) := by
        rw [Rat.cast_natCast]
        exact ((Finset.le_sup' B (Finset.mem_univ ⟨i, Nat.lt_succ_of_le hi⟩)).trans
          (le_max_right _ _)).trans hM.le
      exact hB ⟨i, Nat.lt_succ_of_le hi⟩
        ((M : ℚ) : ℝ) hBi (Rat.cast_pos.mpr (Nat.cast_pos.mpr hMpos))
  choose alphaSeq hge hlt using hstep
  exact ⟨alphaSeq, tendsto_atTop_mono (fun r ↦ (le_add_of_nonneg_right zero_le_one).trans (hge r))
    tendsto_natCast_atTop_atTop, fun i r hr ↦ hlt r i hr⟩

omit [TopologicalSpace E] [BorelSpace E] [IsFiniteMeasureOnCompacts m] in
private lemma exists_qSeq_for_enum (ℰ : SymmetricDirichletForm m)
    (u : ℕ → ℰ.domain) :
    ∃ qSeq : ℕ → {q : ℚ // 0 < q},
      Tendsto (fun r ↦ ((qSeq r).1 : ℝ)) atTop (𝓝 0) ∧
      ∀ (i r : ℕ), i ≤ r →
        ℰ.innerOne
          (⟨(semigroup ℰ) ⟨((qSeq r).1 : ℝ), (Rat.cast_pos.mpr (qSeq r).2).le⟩ (u i : Lp ℝ 2 m),
            (semigroup_mem_domain ℰ) _ (u i)⟩ - u i)
          (⟨(semigroup ℰ) ⟨((qSeq r).1 : ℝ), (Rat.cast_pos.mpr (qSeq r).2).le⟩ (u i : Lp ℝ 2 m),
            (semigroup_mem_domain ℰ) _ (u i)⟩ - u i) <
          ((1 / 2 : ℝ) ^ (r + 1)) ^ 2 * ((1 / 2 : ℝ) * (1 / 8 : ℝ) ^ r) := by
  let thresh : ℕ → ℝ := fun r ↦ ((1 / 2 : ℝ) ^ (r + 1)) ^ 2 * ((1 / 2 : ℝ) * (1 / 8 : ℝ) ^ r)
  have hstep : ∀ r : ℕ, ∃ q : {q : ℚ // 0 < q}, (q.1 : ℝ) ≤ 1 / ((r : ℝ) + 1) ∧
      ∀ i ≤ r, ℰ.innerOne
        (⟨(semigroup ℰ) ⟨(q.1 : ℝ), (Rat.cast_pos.mpr q.2).le⟩ (u i : Lp ℝ 2 m),
          (semigroup_mem_domain ℰ) _ (u i)⟩ - u i)
        (⟨(semigroup ℰ) ⟨(q.1 : ℝ), (Rat.cast_pos.mpr q.2).le⟩ (u i : Lp ℝ 2 m),
          (semigroup_mem_domain ℰ) _ (u i)⟩ - u i) < thresh r := by
    intro r
    have hev : ∀ i : Fin (r + 1), ∃ δ : ℝ, 0 < δ ∧
        ∀ t : ℝ≥0, (t : ℝ) < δ →
          ℰ.innerOne (⟨(semigroup ℰ) t (u i.1 : Lp ℝ 2 m),
            (semigroup_mem_domain ℰ) t (u i.1)⟩ - u i.1)
          (⟨(semigroup ℰ) t (u i.1 : Lp ℝ 2 m),
            (semigroup_mem_domain ℰ) t (u i.1)⟩ - u i.1) < thresh r := fun i ↦ by
      obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhds_nhds.mp
        ((tendsto_semigroup_innerOne ℰ) (u i.1)) (thresh r) (by positivity)
      refine ⟨δ, hδ0, fun t ht ↦ ?_⟩
      have hres := hδ (x := t) (by rwa [NNReal.dist_eq, NNReal.coe_zero, sub_zero,
        abs_of_nonneg t.coe_nonneg])
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (ℰ.innerOne_nonneg _)] at hres
    choose δ hδ0 hδ using hev
    let δmin : ℝ := (Finset.univ : Finset (Fin (r + 1))).inf' Finset.univ_nonempty δ
    have hδmin_pos : 0 < δmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδ0 i
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδmin_pos
    let N : ℕ := max (r + 1) (N₀ + 1)
    have hNpos : 0 < N := lt_of_lt_of_le (Nat.succ_pos r) (le_max_left _ _)
    let q : {q : ℚ // 0 < q} := ⟨1 / (N : ℚ), div_pos zero_lt_one (Nat.cast_pos.mpr hNpos)⟩
    have hq_val : (q.1 : ℝ) = 1 / (N : ℝ) := by simp [q]
    refine ⟨q, ?_, fun i hi ↦ ?_⟩
    · rw [hq_val]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le_max_left (r + 1) (N₀ +
        1))
    · have hlt : (q.1 : ℝ) < δ ⟨i, Nat.lt_succ_of_le hi⟩ := by
        rw [hq_val]
        calc 1 / (N : ℝ) ≤ 1 / ((N₀ : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le_max_right (r + 1) (N₀ +
                1))
          _ < δmin := hN₀
          _ ≤ δ ⟨i, Nat.lt_succ_of_le hi⟩ := Finset.inf'_le δ (Finset.mem_univ _)
      exact hδ ⟨i, Nat.lt_succ_of_le hi⟩ ⟨(q.1 : ℝ), (Rat.cast_pos.mpr q.2).le⟩ hlt
  choose qSeq hle hlt using hstep
  exact ⟨qSeq, squeeze_zero (fun r ↦ (Rat.cast_pos.mpr (qSeq r).2).le) hle
    tendsto_one_div_add_atTop_nhds_zero_nat, fun i r hr ↦ hlt r i hr⟩

omit [TopologicalSpace E] [BorelSpace E] [IsFiniteMeasureOnCompacts m] in
private lemma exists_riemannSeq_for_enum (ℰ : SymmetricDirichletForm m)
    (u : ℕ → ℰ.domain) (qEnum : ℕ → {q : ℚ // 0 < q}) :
    ∃ riemannSeq : ℕ → ℕ,
      StrictMono riemannSeq ∧
      ∀ (i j r : ℕ), i ≤ r → j ≤ r →
        ℰ.innerOne
          ((resolventRiemannSum ℰ) ((qEnum j).1 : ℝ) (riemannSeq r) (u i) -
            ℰ.resolvent (Rat.cast_pos.mpr (qEnum j).2) (u i : Lp ℝ 2 m))
          ((resolventRiemannSum ℰ) ((qEnum j).1 : ℝ) (riemannSeq r) (u i) -
            ℰ.resolvent (Rat.cast_pos.mpr (qEnum j).2) (u i : Lp ℝ 2 m)) <
          ((1 / 2 : ℝ) ^ (r + 1)) ^ 2 * ((1 / 2 : ℝ) * (1 / 8 : ℝ) ^ r) := by
  let thresh : ℕ → ℝ := fun r ↦ ((1 / 2 : ℝ) ^ (r + 1)) ^ 2 * ((1 / 2 : ℝ) * (1 / 8 : ℝ) ^ r)
  have hstep : ∀ r : ℕ, ∃ M : ℕ, ∀ i ≤ r, ∀ j ≤ r, ∀ N ≥ M,
      ℰ.innerOne
        ((resolventRiemannSum ℰ) ((qEnum j).1 : ℝ) N (u i) -
          ℰ.resolvent (Rat.cast_pos.mpr (qEnum j).2) (u i : Lp ℝ 2 m))
        ((resolventRiemannSum ℰ) ((qEnum j).1 : ℝ) N (u i) -
          ℰ.resolvent (Rat.cast_pos.mpr (qEnum j).2) (u i : Lp ℝ 2 m)) < thresh r := fun r ↦ by
    choose N₀ hN₀ using fun p : Fin (r + 1) × Fin (r + 1) ↦
      eventually_atTop.mp
        (((tendsto_resolventRiemannSum_innerOne ℰ) (Rat.cast_pos.mpr (qEnum p.2.1).2)
          (u p.1.1)).eventually
          (gt_mem_nhds (by positivity : 0 < thresh r)))
    exact ⟨(Finset.univ : Finset (Fin (r + 1) × Fin (r + 1))).sup N₀, fun i hi j hj N hN ↦
      hN₀ (⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩) N
        ((Finset.le_sup (f := N₀) (Finset.mem_univ _)).trans hN)⟩
  choose M hM using hstep
  let seq : ℕ → ℕ := Nat.rec (M 0) fun r prev ↦ max (prev + 1) (M (r + 1))
  refine ⟨seq, strictMono_nat_of_lt_succ fun r ↦ Nat.lt_of_succ_le (le_max_left _ _),
    fun i j r hi hj ↦ hM r i hi j hj (seq r)
      (by cases r with | zero => exact le_rfl | succ r => exact le_max_right _ _)⟩

/-- Existence of a simultaneous regular core nest and quasi-uniformly convergent sequences
(`RegularCoreNest`) for any regular symmetric Dirichlet form and countable subset
`B₀ ⊆ C_c(E, ℝ) ∩ ℰ.domain`. -/
theorem exists_regularCoreNest
    (ℰ : SymmetricDirichletForm m) (hReg : ℰ.IsRegular)
    {B₀ : Set C_c(E, ℝ)} (hB₀_count : B₀.Countable)
    (hB₀_dom : ∀ f ∈ B₀, (memLp_two_of_cc (m := m) f).toLp (f : E → ℝ) ∈ ℰ.domain) :
    Nonempty (RegularCoreNest ℰ B₀) := by
  by_cases hB₀_ne : B₀.Nonempty
  · have : Nonempty B₀ := hB₀_ne.to_subtype
    have : Countable B₀ := hB₀_count.to_subtype
    have : Nonempty {q : ℚ // 0 < q} := ⟨⟨1, zero_lt_one⟩⟩
    obtain ⟨fEnum, hfEnum_surj⟩ := exists_surjective_nat B₀
    obtain ⟨qEnum, hqEnum_surj⟩ := exists_surjective_nat {q : ℚ // 0 < q}
    let toDom : B₀ → ℰ.domain := fun f ↦
      ⟨(memLp_two_of_cc (m := m) f.1).toLp (f.1 : E → ℝ), hB₀_dom f.1 f.2⟩
    let resDom : {q : ℚ // 0 < q} → B₀ → ℰ.domain := fun α f ↦
      ℰ.resolvent (Rat.cast_pos.mpr α.2) (toDom f : Lp ℝ 2 m)
    let sgDom : {q : ℚ // 0 < q} → B₀ → ℰ.domain := fun q f ↦
      ⟨(semigroup ℰ) ⟨(q.1 : ℝ), (Rat.cast_pos.mpr q.2).le⟩ (toDom f : Lp ℝ 2 m),
        (semigroup_mem_domain ℰ) _ (toDom f)⟩
    choose resMod hresMod_qc hresMod_ae using fun α f ↦
      ℰ.exists_quasiContinuous_modification hReg (resDom α f)
    choose sgMod hsgMod_qc hsgMod_ae using fun q f ↦
      ℰ.exists_quasiContinuous_modification hReg (sgDom q f)
    obtain ⟨W₁, hW₁o, hW₁anti, hW₁c, hW₁cont⟩ :=
      (exists_open_nest_continuousOn_onePoint_of_domain ℰ) hReg
        (fun n ↦ resDom (qEnum (Nat.unpair n).1) (fEnum (Nat.unpair n).2))
        (fun n ↦ resMod (qEnum (Nat.unpair n).1) (fEnum (Nat.unpair n).2))
        (fun n ↦ ⟨hresMod_qc _ _, hresMod_ae _ _⟩)
    obtain ⟨W₂, hW₂o, hW₂anti, hW₂c, hW₂cont⟩ :=
      (exists_open_nest_continuousOn_onePoint_of_domain ℰ) hReg
        (fun n ↦ sgDom (qEnum (Nat.unpair n).1) (fEnum (Nat.unpair n).2))
        (fun n ↦ sgMod (qEnum (Nat.unpair n).1) (fEnum (Nat.unpair n).2))
        (fun n ↦ ⟨hsgMod_qc _ _, hsgMod_ae _ _⟩)
    obtain ⟨alphaSeq, htend_alphaSeq, halpha_lt⟩ :=
      (exists_alphaSeq_for_enum ℰ) (fun i ↦ toDom (fEnum i))
    obtain ⟨qSeq, htend_qSeq, hq_lt⟩ :=
      (exists_qSeq_for_enum ℰ) (fun i ↦ toDom (fEnum i))
    obtain ⟨riemannSeq, hriem_mono, hriem_lt⟩ :=
      (exists_riemannSeq_for_enum ℰ) (fun i ↦ toDom (fEnum i)) qEnum
    have hW₃_each : ∀ i : ℕ, ∃ W : ℕ → Set E,
        (∀ k, IsOpen (W k)) ∧ Antitone W ∧ (∀ k, ℰ.cap (W k) < (8 : ℝ≥0∞)⁻¹ ^ k) ∧
        (∀ k, TendstoUniformlyOn
          (fun r (y : OnePoint E) ↦
            ((alphaSeq r).1 : ℝ) * Option.elim y 0 (resMod (alphaSeq r) (fEnum i)))
          (onePointExtendCc (fEnum i).1) atTop (OnePoint.some '' W k)ᶜ) := fun i ↦ by
      obtain ⟨W, hWo, hWanti, hWc, hWunif⟩ := exists_nest_of_chebyshev_tail (ℰ := ℰ)
        (u := fun r ↦ ((alphaSeq r).1 : ℝ) • resDom (alphaSeq r) (fEnum i))
        (v := toDom (fEnum i))
        (u_tilde := fun r x ↦ ((alphaSeq r).1 : ℝ) * resMod (alphaSeq r) (fEnum i) x)
        (v_tilde := ((fEnum i).1 : E → ℝ))
        (hu := fun r ↦ ⟨IsQuasiContinuous.smul _ (hresMod_qc (alphaSeq r) (fEnum i)), by
          filter_upwards [hresMod_ae (alphaSeq r) (fEnum i),
            Lp.coeFn_smul ((alphaSeq r).1 : ℝ) (resDom (alphaSeq r) (fEnum i) : Lp ℝ 2 m)]
            with x hx hsm
          change ((alphaSeq r).1 : ℝ) * resMod (alphaSeq r) (fEnum i) x =
            (((alphaSeq r).1 : ℝ) • (resDom (alphaSeq r) (fEnum i) : Lp ℝ 2 m)) x
          rw [hsm, Pi.smul_apply, smul_eq_mul, hx]⟩)
        (hv := ⟨IsQuasiContinuous.of_continuous (fEnum i).1.continuous,
          (memLp_two_of_cc (m := m) (fEnum i).1).coeFn_toLp.symm⟩)
        (i₀ := i) (hsmall := fun r hr ↦ halpha_lt i r hr)
      refine ⟨W, hWo, hWanti, hWc, fun k ↦ ?_⟩
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hWunif k) ε hε] with r hr y hy
      have hl : onePointExtendCc (fEnum i).1 y = Option.elim y 0 (fEnum i).1 :=
        onePointExtendCc_eq_option_elim (fEnum i).1 y
      have hmul : ((alphaSeq r).1 : ℝ) * Option.elim y 0 (resMod (alphaSeq r) (fEnum i)) =
          Option.elim y 0 (fun x ↦ ((alphaSeq r).1 : ℝ) * resMod (alphaSeq r) (fEnum i) x) :=
        Option.casesOn y (by simp) (fun _ ↦ rfl)
      rw [hl, hmul]
      exact hr y hy
    choose W₃i hW₃io hW₃ianti hW₃ic hW₃iunif using hW₃_each
    let W₃ : ℕ → Set E := fun k ↦ ⋃ i : ℕ, W₃i i (k + i + 1)
    have hW₄_each : ∀ i : ℕ, ∃ W : ℕ → Set E,
        (∀ k, IsOpen (W k)) ∧ Antitone W ∧ (∀ k, ℰ.cap (W k) < (8 : ℝ≥0∞)⁻¹ ^ k) ∧
        (∀ k, TendstoUniformlyOn
          (fun r (y : OnePoint E) ↦ Option.elim y 0 (sgMod (qSeq r) (fEnum i)))
          (onePointExtendCc (fEnum i).1) atTop (OnePoint.some '' W k)ᶜ) := fun i ↦ by
      obtain ⟨W, hWo, hWanti, hWc, hWunif⟩ := exists_nest_of_chebyshev_tail (ℰ := ℰ)
        (u := fun r ↦ sgDom (qSeq r) (fEnum i)) (v := toDom (fEnum i))
        (u_tilde := fun r ↦ sgMod (qSeq r) (fEnum i)) (v_tilde := ((fEnum i).1 : E → ℝ))
        (hu := fun r ↦ ⟨hsgMod_qc (qSeq r) (fEnum i), hsgMod_ae (qSeq r) (fEnum i)⟩)
        (hv := ⟨IsQuasiContinuous.of_continuous (fEnum i).1.continuous,
          (memLp_two_of_cc (m := m) (fEnum i).1).coeFn_toLp.symm⟩)
        (i₀ := i) (hsmall := fun r hr ↦ hq_lt i r hr)
      exact ⟨W, hWo, hWanti, hWc, fun k ↦ by rw [onePointExtendCc_def]; exact hWunif k⟩
    choose W₄i hW₄io hW₄ianti hW₄ic hW₄iunif using hW₄_each
    let W₄ : ℕ → Set E := fun k ↦ ⋃ i : ℕ, W₄i i (k + i + 1)
    have hW₅_each : ∀ p : ℕ, ∃ W : ℕ → Set E,
        (∀ k, IsOpen (W k)) ∧ Antitone W ∧ (∀ k, ℰ.cap (W k) < (8 : ℝ≥0∞)⁻¹ ^ k) ∧
        (∀ k, TendstoUniformlyOn
          (fun r (y : OnePoint E) ↦
            ∑ j ∈ Finset.Icc 1 (riemannSeq r * 2 ^ riemannSeq r),
              if hj : 0 < j then
                ((2 : ℝ)⁻¹ ^ riemannSeq r *
                  Real.exp (-(((qEnum (Nat.unpair p).2).1 : ℝ) *
                    ((j : ℝ) / (2 : ℝ) ^ riemannSeq r)))) *
                  Option.elim y 0
                    (sgMod ⟨(j : ℚ) / 2 ^ riemannSeq r,
                      div_pos (Nat.cast_pos.mpr hj) (by positivity)⟩ (fEnum (Nat.unpair p).1))
              else 0)
          (fun (y : OnePoint E) ↦
            Option.elim y 0 (resMod (qEnum (Nat.unpair p).2) (fEnum (Nat.unpair p).1)))
          atTop (OnePoint.some '' W k)ᶜ) := fun p ↦ by
      let i : ℕ := (Nat.unpair p).1
      let j₀ : ℕ := (Nat.unpair p).2
      let α : {q : ℚ // 0 < q} := qEnum j₀
      let f : B₀ := fEnum i
      let rsumMod : ℕ → E → ℝ := fun r x ↦
        ∑ j ∈ Finset.Icc 1 (riemannSeq r * 2 ^ riemannSeq r),
          if hj : 0 < j then
            ((2 : ℝ)⁻¹ ^ riemannSeq r *
              Real.exp (-((α.1 : ℝ) * ((j : ℝ) / (2 : ℝ) ^ riemannSeq r)))) *
              sgMod ⟨(j : ℚ) / 2 ^ riemannSeq r,
                div_pos (Nat.cast_pos.mpr hj) (by positivity)⟩ f x
          else 0
      obtain ⟨W, hWo, hWanti, hWc, hWunif⟩ := exists_nest_of_chebyshev_tail (ℰ := ℰ)
        (u := fun r ↦ (resolventRiemannSum ℰ) (α.1 : ℝ) (riemannSeq r) (toDom f))
        (v := resDom α f) (u_tilde := rsumMod) (v_tilde := resMod α f)
        (hu := fun r ↦ by
          refine ⟨isQuasiContinuous_finset_sum ℰ _ _ fun j _ ↦ ?_, ?_⟩
          · by_cases hj : 0 < j
            · simp only [hj, ↓reduceDIte]; exact IsQuasiContinuous.smul _ (hsgMod_qc _ f)
            · simp only [hj, ↓reduceDIte]; exact IsQuasiContinuous.const ℰ 0
          · rw [(resolventRiemannSum_apply ℰ)]
            refine coeFn_finset_sum_domain ℰ _ _ _ fun j hj ↦ ?_
            have hj0 : 0 < j := (Finset.mem_Icc.mp hj).1
            have hqeq : (⟨(((j : ℚ) / 2 ^ riemannSeq r : ℚ) : ℝ),
                (Rat.cast_pos.mpr (div_pos (Nat.cast_pos.mpr hj0) (by positivity))).le⟩ : ℝ≥0) =
                (j : ℝ≥0) / (2 : ℝ≥0) ^ riemannSeq r := by ext; simp
            have hcoeff : ((2 : ℝ)⁻¹ ^ riemannSeq r *
                Real.exp (-((α.1 : ℝ) * ((j : ℝ) / (2 : ℝ) ^ riemannSeq r)))) =
                ((2 : ℝ)⁻¹ ^ riemannSeq r *
                  Real.exp (-(α.1 : ℝ) * ((j : ℝ) / (2 : ℝ) ^ riemannSeq r))) := by rw [neg_mul]
            filter_upwards [hsgMod_ae ⟨(j : ℚ) / 2 ^ riemannSeq r,
                div_pos (Nat.cast_pos.mpr hj0) (by positivity)⟩ f,
              Lp.coeFn_smul ((2 : ℝ)⁻¹ ^ riemannSeq r *
                Real.exp (-(α.1 : ℝ) * ((j : ℝ) / (2 : ℝ) ^ riemannSeq r)))
                ((semigroup ℰ) ((j : ℝ≥0) / (2 : ℝ≥0) ^ riemannSeq r) (toDom f : Lp ℝ 2 m))]
              with x hsg hsm
            simp only [hj0, ↓reduceDIte, hcoeff]
            change ((2 : ℝ)⁻¹ ^ riemannSeq r *
              Real.exp (-(α.1 : ℝ) * ((j : ℝ) / (2 : ℝ) ^ riemannSeq r))) *
              sgMod ⟨(j : ℚ) / 2 ^ riemannSeq r,
                div_pos (Nat.cast_pos.mpr hj0) (by positivity)⟩ f x =
              (((2 : ℝ)⁻¹ ^ riemannSeq r *
                Real.exp (-(α.1 : ℝ) * ((j : ℝ) / (2 : ℝ) ^ riemannSeq r))) •
                (semigroup ℰ) ((j : ℝ≥0) / (2 : ℝ≥0) ^ riemannSeq r) (toDom f : Lp ℝ 2 m)) x
            rw [hsm, Pi.smul_apply, smul_eq_mul, hsg]; simp only [sgDom, hqeq])
        (hv := ⟨hresMod_qc α f, hresMod_ae α f⟩) (i₀ := max i j₀)
        (hsmall := fun r hr ↦
          hriem_lt i j₀ r (le_trans (le_max_left i j₀) hr) (le_trans (le_max_right i j₀) hr))
      refine ⟨W, hWo, hWanti, hWc, fun k ↦ ?_⟩
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hWunif k) ε hε] with r hr y hy
      have hsum_eq :
          (∑ j ∈ Finset.Icc 1 (riemannSeq r * 2 ^ riemannSeq r),
            if hj : 0 < j then
              ((2 : ℝ)⁻¹ ^ riemannSeq r *
                Real.exp (-((α.1 : ℝ) * ((j : ℝ) / (2 : ℝ) ^ riemannSeq r)))) *
                Option.elim y 0 (sgMod ⟨(j : ℚ) / 2 ^ riemannSeq r,
                  div_pos (Nat.cast_pos.mpr hj) (by positivity)⟩ f)
            else 0) = Option.elim y 0 (rsumMod r) :=
        Option.casesOn y (by simp) (fun _ ↦ rfl)
      change dist (Option.elim y 0 (resMod α f)) _ < ε
      rw [hsum_eq]
      exact hr y hy
    choose W₅p hW₅po hW₅panti hW₅pc hW₅punif using hW₅_each
    let W₅ : ℕ → Set E := fun k ↦ ⋃ p : ℕ, W₅p p (k + p + 1)
    let nest : ℕ → Set E := fun k ↦
      W₁ (k + 1) ∪ W₂ (k + 1) ∪ W₃ (k + 1) ∪ W₄ (k + 1) ∪ W₅ (k + 1)
    have hW₃o : ∀ k, IsOpen (W₃ k) := fun k ↦ isOpen_iUnion fun i ↦ hW₃io i (k + i + 1)
    have hW₄o : ∀ k, IsOpen (W₄ k) := fun k ↦ isOpen_iUnion fun i ↦ hW₄io i (k + i + 1)
    have hW₅o : ∀ k, IsOpen (W₅ k) := fun k ↦ isOpen_iUnion fun p ↦ hW₅po p (k + p + 1)
    refine ⟨{
      resMod := resMod, sgMod := sgMod, resMod_qc := hresMod_qc, resMod_ae := hresMod_ae
      sgMod_qc := hsgMod_qc, sgMod_ae := hsgMod_ae
      alphaSeq := alphaSeq, tendsto_alphaSeq := htend_alphaSeq
      qSeq := qSeq, tendsto_qSeq := htend_qSeq
      riemannSeq := riemannSeq, strictMono_riemannSeq := hriem_mono
      nest := nest
      isOpen_nest := fun k ↦
        ((((hW₁o (k + 1)).union (hW₂o (k + 1))).union (hW₃o (k + 1))).union
          (hW₄o (k + 1))).union (hW₅o (k + 1))
      antitone_nest := fun k₁ k₂ hle ↦
        union_subset_union
          (union_subset_union
            (union_subset_union
              (union_subset_union (hW₁anti (Nat.succ_le_succ hle)) (hW₂anti (Nat.succ_le_succ hle)))
              (antitone_shift_iUnion hW₃ianti (Nat.succ_le_succ hle)))
            (antitone_shift_iUnion hW₄ianti (Nat.succ_le_succ hle)))
          (antitone_shift_iUnion hW₅panti (Nat.succ_le_succ hle))
      cap_nest_lt := fun k ↦
        (cap_union_five_lt ℰ) hW₁o hW₂o hW₃o hW₄o hW₅o hW₁c hW₂c
          (fun n ↦ (cap_shift_iUnion_lt ℰ) W₃i hW₃ic n)
          (fun n ↦ (cap_shift_iUnion_lt ℰ) W₄i hW₄ic n)
          (fun n ↦ (cap_shift_iUnion_lt ℰ) W₅p hW₅pc n) k
      continuousOn_resMod := fun k α f ↦ by
        obtain ⟨j, rfl⟩ := hqEnum_surj α; obtain ⟨i, rfl⟩ := hfEnum_surj f
        have hsub : W₁ (k + 1) ⊆ nest k := fun x hx ↦ Or.inl (Or.inl (Or.inl (Or.inl hx)))
        simpa only [Nat.unpair_pair] using
          (hW₁cont (Nat.pair j i) (k + 1)).mono (compl_subset_compl.mpr (image_mono hsub))
      continuousOn_sgMod := fun k q f ↦ by
        obtain ⟨j, rfl⟩ := hqEnum_surj q; obtain ⟨i, rfl⟩ := hfEnum_surj f
        have hsub : W₂ (k + 1) ⊆ nest k := fun x hx ↦ Or.inl (Or.inl (Or.inl (Or.inr hx)))
        simpa only [Nat.unpair_pair] using
          (hW₂cont (Nat.pair j i) (k + 1)).mono (compl_subset_compl.mpr (image_mono hsub))
      tendstoUniformlyOn_resMod := fun k f ↦ by
        obtain ⟨i, rfl⟩ := hfEnum_surj f
        have hsub : W₃i i (k + 1 + i + 1) ⊆ nest k :=
          fun x hx ↦ Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, hx⟩)))
        exact (hW₃iunif i (k + 1 + i + 1)).mono (compl_subset_compl.mpr (image_mono hsub))
      tendstoUniformlyOn_sgMod := fun k f ↦ by
        obtain ⟨i, rfl⟩ := hfEnum_surj f
        have hsub : W₄i i (k + 1 + i + 1) ⊆ nest k :=
          fun x hx ↦ Or.inl (Or.inr (mem_iUnion.mpr ⟨i, hx⟩))
        exact (hW₄iunif i (k + 1 + i + 1)).mono (compl_subset_compl.mpr (image_mono hsub))
      tendstoUniformlyOn_riemannSum := fun k α f ↦ by
        obtain ⟨j, rfl⟩ := hqEnum_surj α; obtain ⟨i, rfl⟩ := hfEnum_surj f
        let p : ℕ := Nat.pair i j
        have hsub : W₅p p (k + 1 + p + 1) ⊆ nest k :=
          fun x hx ↦ Or.inr (mem_iUnion.mpr ⟨p, hx⟩)
        simpa only [p, Nat.unpair_pair] using
          (hW₅punif p (k + 1 + p + 1)).mono (compl_subset_compl.mpr (image_mono hsub))
    }⟩
  · have hEmpty : ∀ f : B₀, False := fun f ↦ hB₀_ne ⟨f.1, f.2⟩
    refine ⟨{
      resMod := fun _ f ↦ (hEmpty f).elim, sgMod := fun _ f ↦ (hEmpty f).elim
      resMod_qc := fun _ f ↦ (hEmpty f).elim, resMod_ae := fun _ f ↦ (hEmpty f).elim
      sgMod_qc := fun _ f ↦ (hEmpty f).elim, sgMod_ae := fun _ f ↦ (hEmpty f).elim
      alphaSeq := fun r ↦ ⟨(r + 1 : ℚ), by positivity⟩
      tendsto_alphaSeq := by
        simpa only [Rat.cast_add, Rat.cast_natCast, Rat.cast_one] using
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      qSeq := fun r ↦ ⟨1 / ((r : ℚ) + 1), by positivity⟩
      tendsto_qSeq := by
        simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast] using
          tendsto_one_div_add_atTop_nhds_zero_nat
      riemannSeq := id, strictMono_riemannSeq := strictMono_id
      nest := fun _ ↦ ∅, isOpen_nest := fun _ ↦ isOpen_empty, antitone_nest := antitone_const
      cap_nest_lt := fun k ↦ by
        rw [ℰ.cap_empty, ← ofReal_one_eighth_pow]; exact ENNReal.ofReal_pos.mpr (by positivity)
      continuousOn_resMod := fun _ _ f ↦ (hEmpty f).elim
      continuousOn_sgMod := fun _ _ f ↦ (hEmpty f).elim
      tendstoUniformlyOn_resMod := fun _ f ↦ (hEmpty f).elim
      tendstoUniformlyOn_sgMod := fun _ f ↦ (hEmpty f).elim
      tendstoUniformlyOn_riemannSum := fun _ _ f ↦ (hEmpty f).elim
    }⟩

end SimultaneousRegularCoreNest

end PaperLib.ProbabilityTheory.SymmetricDirichletForm
