module

public import PaperLib.Dynamics.IteratedFunctionSystem.ExponentialSeparation
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.MeasureTheory.Geometric.MeasureDimension

import PaperLib.Dynamics.IteratedFunctionSystem.SignedSimilarity
import Mathlib.Analysis.Convex.Jensen

/-!
# Multiscale Dyadic Shannon Entropy and Self-Similar Measure Disintegration

Multiscale dyadic Shannon entropy and self-similar IFS cylinder disintegration under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.MeasureTheory.dyadicCellIndex`, `PaperLib.MeasureTheory.dyadicSupportFinset`,
  `PaperLib.MeasureTheory.dyadicClampedIndex`: scale-$m$ dyadic partition indices.
- `PaperLib.MeasureTheory.dyadicEntropy`, `PaperLib.MeasureTheory.dyadicCondEntropy`,
  `PaperLib.MeasureTheory.normalizedDyadicCondEntropy`: multiscale dyadic Shannon entropy.

## Main results

- `PaperLib.MeasureTheory.dyadicEntropy_eq_shannonEntropyReal_of_compl_eq_zero`,
  `PaperLib.MeasureTheory.dyadicEntropy_mono`, `PaperLib.MeasureTheory.dyadicEntropy_add_le`,
  `PaperLib.MeasureTheory.dyadicEntropy_convex_combo_summable`,
  `PaperLib.MeasureTheory.renyi_dyadic_le_dyadicEntropy`,
  `PaperLib.MeasureTheory.lqDim_le_liminf_dyadicEntropy`,
  `PaperLib.MeasureTheory.lowerMeasureHausdorffDim_le_liminf_dyadicEntropy`.
- `PaperLib.MeasureTheory.dyadicEntropy_map_affine_le`,
  `PaperLib.MeasureTheory.le_dyadicEntropy_map_affine`,
  `PaperLib.MeasureTheory.abs_normalizedDyadicEntropy_sub_avg_condEntropy_le`.
- `PaperLib.Dynamics.AvilaHochmanCore.eq_sum_fin_wordMap_of_isAffineSelfSimilarMeasure`,
  `PaperLib.Dynamics.AvilaHochmanCore.sum_mul_dyadicEntropy_scale_sub_log_two_le`,
  `PaperLib.Dynamics.AvilaHochmanCore.selfSimilar_multiscale_cylinder_avg_bound`.

## References

- M. Hochman, *On self-similar sets with overlaps and inverse theorems for entropy*,
  Ann. of Math. (2) **180** (2014), no. 2, 773–822.
- P. Shmerkin, *On Furstenberg's intersection conjecture, self-similar measures, and the $L^q$
  norms of convolutions*, Ann. of Math. (2) **189** (2019), no. 2, 319–391.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

private lemma finset_sum_measure_apply {α β : Type*} [MeasurableSpace β]
    (s : Finset α) (m : α → Measure β) (A : Set β) :
    (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

namespace PaperLib.MeasureTheory

/-! ### Section 1: Scale-$m$ Dyadic Partition and Multiscale Entropy -/

section DyadicPartition

/-- The scale-$m$ dyadic cell index $\lfloor x \cdot 2^m \rfloor \in \mathbb{Z}$ containing $x$. -/
@[expose] def dyadicCellIndex (m : ℕ) (x : ℝ) : ℤ := ⌊x * (2 : ℝ) ^ m⌋

/-- Definitional unfolding of `PaperLib.MeasureTheory.dyadicCellIndex`. -/
lemma dyadicCellIndex_def : dyadicCellIndex = fun (m : ℕ) (x : ℝ) ↦ ⌊x * (2 : ℝ) ^ m⌋ := rfl

/-- Pointwise evaluation of `PaperLib.MeasureTheory.dyadicCellIndex`. -/
@[grind =] lemma dyadicCellIndex_apply (m : ℕ) (x : ℝ) :
    dyadicCellIndex m x = ⌊x * (2 : ℝ) ^ m⌋ := rfl

/-- Every point $x \in \mathbb{R}$ belongs to its scale-$m$ dyadic cell. -/
theorem mem_dyadicInterval_dyadicCellIndex (m : ℕ) (x : ℝ) :
    x ∈ dyadicInterval m (dyadicCellIndex m x) := by
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
  have hc : (x * (2 : ℝ) ^ m) * (2 : ℝ)⁻¹ ^ m = x := by
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one]
  exact mem_dyadicInterval_iff.mpr
    ⟨(mul_le_mul_of_nonneg_right (Int.floor_le _) hpos.le).trans_eq hc,
      hc.symm.trans_lt (mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) hpos)⟩

/-- Uniqueness of the scale-$m$ dyadic cell index containing $x$. -/
theorem dyadicCellIndex_eq_iff {m : ℕ} {k : ℤ} {x : ℝ} :
    dyadicCellIndex m x = k ↔ x ∈ dyadicInterval m k := by
  refine ⟨fun h ↦ h ▸ mem_dyadicInterval_dyadicCellIndex m x, fun hx ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (pairwise_disjoint_dyadicInterval m hne)
    (mem_dyadicInterval_dyadicCellIndex m x) hx

/-- If $x \in I_{m, k}$, then $k = \mathrm{dyadicCellIndex}\, m\, x$. -/
theorem eq_dyadicCellIndex_of_mem_dyadicInterval {m : ℕ} {k : ℤ} {x : ℝ}
    (hx : x ∈ dyadicInterval m k) : k = dyadicCellIndex m x :=
  (dyadicCellIndex_eq_iff.mpr hx).symm

/-- The preimage of `{k}` under `dyadicCellIndex m` is `dyadicInterval m k`. -/
@[simp] theorem preimage_dyadicCellIndex_singleton (m : ℕ) (k : ℤ) :
    dyadicCellIndex m ⁻¹' {k} = dyadicInterval m k := by
  ext x; simp only [mem_preimage, mem_singleton_iff, dyadicCellIndex_eq_iff]

/-- Borel measurability of `PaperLib.MeasureTheory.dyadicCellIndex m`. -/
theorem measurable_dyadicCellIndex (m : ℕ) : Measurable (dyadicCellIndex m) := by
  intro s _
  have hpre : dyadicCellIndex m ⁻¹' s = ⋃ k ∈ s, dyadicInterval m k := by
    ext x; simp only [mem_preimage, mem_iUnion, exists_prop]
    exact ⟨fun hx ↦ ⟨dyadicCellIndex m x, hx, mem_dyadicInterval_dyadicCellIndex m x⟩,
      fun ⟨k, hks, hxk⟩ ↦ (dyadicCellIndex_eq_iff.mpr hxk).symm ▸ hks⟩
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ measurableSet_dyadicInterval m k

/-- Nested parent identity:
$\lfloor x \cdot 2^m \rfloor = \lfloor x \cdot 2^{m+n} \rfloor / 2^n$. -/
theorem dyadicCellIndex_add (m n : ℕ) (x : ℝ) :
    dyadicCellIndex m x = dyadicCellIndex (m + n) x / (2 ^ n : ℤ) := by
  have h2n_pos : (0 : ℤ) < (2 ^ n : ℤ) := pow_pos (by decide) n
  have h2n_rpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  set q : ℤ := dyadicCellIndex m x
  have hpow : (2 : ℝ) ^ (m + n) = (2 : ℝ) ^ m * (2 : ℝ) ^ n := pow_add 2 m n
  have hk_lo : q * (2 ^ n : ℤ) ≤ dyadicCellIndex (m + n) x := Int.le_floor.mpr <| by
    push_cast; rw [hpow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Int.floor_le _) h2n_rpos.le
  have hk_hi : dyadicCellIndex (m + n) x < (q + 1) * (2 ^ n : ℤ) := Int.floor_lt.mpr <| by
    push_cast; rw [hpow, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) h2n_rpos
  exact le_antisymm ((Int.le_ediv_iff_mul_le h2n_pos).mpr hk_lo)
    (Int.lt_add_one_iff.mp ((Int.ediv_lt_iff_lt_mul h2n_pos).mpr hk_hi))

/-- Nested inclusion of dyadic intervals: $I_{m+n, k} \subseteq I_{m, k / 2^n}$. -/
theorem dyadicInterval_subset_parent {m n : ℕ} {k : ℤ} :
    dyadicInterval (m + n) k ⊆ dyadicInterval m (k / (2 ^ n : ℤ)) := fun x hx ↦ by
  rw [← dyadicCellIndex_eq_iff, dyadicCellIndex_add m n x, dyadicCellIndex_eq_iff.mpr hx]

private lemma ediv_pow_two_eq_of_add {k : ℤ} {n : ℕ} (r : Fin (2 ^ n)) :
    (k * (2 ^ n : ℤ) + (r : ℤ)) / (2 ^ n : ℤ) = k := by
  have hpos : (0 : ℤ) < (2 ^ n : ℤ) := pow_pos (by decide) n
  have hr : (r : ℤ) < (2 ^ n : ℤ) := by exact_mod_cast r.isLt
  exact le_antisymm
    (Int.lt_add_one_iff.mp ((Int.ediv_lt_iff_lt_mul hpos).mpr (by linarith)))
    ((Int.le_ediv_iff_mul_le hpos).mpr (by linarith [r.isLt]))

private def dyadicChildEquiv (n : ℕ) : ℤ × Fin (2 ^ n) ≃ ℤ where
  toFun p := p.1 * (2 ^ n : ℤ) + (p.2 : ℤ)
  invFun j :=
    ⟨j / (2 ^ n : ℤ), ⟨(j % (2 ^ n : ℤ)).toNat, by
      have hpos : (0 : ℤ) < (2 ^ n : ℤ) := pow_pos (by decide) n
      exact_mod_cast (Int.toNat_lt (Int.emod_nonneg j hpos.ne')).mpr (Int.emod_lt_of_pos j hpos)⟩⟩
  left_inv p := by
    ext
    · exact ediv_pow_two_eq_of_add p.2
    · have hmod : (p.1 * (2 ^ n : ℤ) + (p.2 : ℤ)) % (2 ^ n : ℤ) = (p.2 : ℤ) := by
        rw [Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod]
        exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast p.2.isLt)
      dsimp only; rw [hmod, Int.toNat_natCast]
  right_inv j := by
    have hpos : (0 : ℤ) < (2 ^ n : ℤ) := pow_pos (by decide) n
    dsimp only; rw [Int.toNat_of_nonneg (Int.emod_nonneg j hpos.ne'), mul_comm,
      Int.mul_ediv_add_emod]

/-- Decomposition of a scale-$m$ dyadic interval into $2^n$ scale-$(m+n)$ children. -/
theorem dyadicInterval_eq_iUnion_children (m n : ℕ) (k : ℤ) :
    dyadicInterval m k =
      ⋃ r : Fin (2 ^ n), dyadicInterval (m + n) (k * (2 ^ n : ℤ) + (r : ℤ)) := by
  ext x; simp only [mem_iUnion, ← dyadicCellIndex_eq_iff]
  refine ⟨fun h ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · let p := (dyadicChildEquiv n).symm (dyadicCellIndex (m + n) x)
    have heq : p.1 * (2 ^ n : ℤ) + (p.2 : ℤ) = dyadicCellIndex (m + n) x :=
      (dyadicChildEquiv n).apply_symm_apply _
    have hp1 : p.1 = dyadicCellIndex m x := (dyadicCellIndex_add m n x).symm
    refine ⟨p.2, ?_⟩
    rw [← heq, hp1, h]
  · rw [dyadicCellIndex_add m n x, hr, ediv_pow_two_eq_of_add r]

/-- Additivity of measure over the $2^n$ scale-$(m+n)$ children of a scale-$m$ dyadic cell. -/
theorem measure_dyadicInterval_eq_sum_children (μ : Measure ℝ) (m n : ℕ) (k : ℤ) :
    μ (dyadicInterval m k) =
      ∑ r : Fin (2 ^ n), μ (dyadicInterval (m + n) (k * (2 ^ n : ℤ) + (r : ℤ))) := by
  rw [dyadicInterval_eq_iUnion_children m n k, measure_iUnion]
  · simp [tsum_fintype]
  · intro r₁ r₂ hr; refine pairwise_disjoint_dyadicInterval (m + n) fun heq ↦ hr (Fin.ext ?_)
    exact_mod_cast (by linarith : (r₁ : ℤ) = (r₂ : ℤ))
  · intro r; exact measurableSet_dyadicInterval (m + n) _

/-- Real-valued additivity over the $2^n$ scale-$(m+n)$ children of a scale-$m$ dyadic cell. -/
theorem measureReal_dyadicInterval_eq_sum_children (μ : Measure ℝ) [IsFiniteMeasure μ]
    (m n : ℕ) (k : ℤ) :
    μ.real (dyadicInterval m k) =
      ∑ r : Fin (2 ^ n), μ.real (dyadicInterval (m + n) (k * (2 ^ n : ℤ) + (r : ℤ))) := by
  simp only [Measure.real, measure_dyadicInterval_eq_sum_children μ m n k]
  rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]

end DyadicPartition

section DyadicEntropyDefs

/-- Scale-$m$ dyadic Shannon entropy
$H_m(\mu) = \sum_{k \in \mathbb{Z}} \mathrm{negMulLog}(\mu(I_{m,k}))$ of a measure on
$\mathbb{R}$. -/
@[expose] def dyadicEntropy (μ : Measure ℝ) (m : ℕ) : ℝ :=
  ∑' k : ℤ, Real.negMulLog (μ.real (dyadicInterval m k))

/-- Definitional unfolding of `PaperLib.MeasureTheory.dyadicEntropy`. -/
lemma dyadicEntropy_def (μ : Measure ℝ) (m : ℕ) :
    dyadicEntropy μ m = ∑' k : ℤ, Real.negMulLog (μ.real (dyadicInterval m k)) := rfl

/-- Scale-$m$ dyadic entropy of the zero measure vanishes. -/
@[simp, grind =] theorem dyadicEntropy_zero_measure (m : ℕ) :
    dyadicEntropy (0 : Measure ℝ) m = 0 := by
  simp [dyadicEntropy_def]

/-- Scale-$m$ dyadic entropy of a Dirac measure vanishes. -/
@[simp, grind =] theorem dyadicEntropy_dirac (x : ℝ) (m : ℕ) :
    dyadicEntropy (Measure.dirac x) m = 0 := by
  rw [dyadicEntropy_def]
  refine (tsum_congr fun k ↦ ?_).trans tsum_zero
  rw [Measure.real, Measure.dirac_apply' x (measurableSet_dyadicInterval m k)]
  by_cases hx : x ∈ dyadicInterval m k
  · rw [Set.indicator_of_mem hx]; simp
  · rw [Set.indicator_of_notMem hx]; simp

private lemma measureReal_dyadicInterval_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (m : ℕ) (k : ℤ) : μ.real (dyadicInterval m k) ≤ 1 := by
  have h := measureReal_mono (μ := μ) (Set.subset_univ (dyadicInterval m k))
  rwa [probReal_univ] at h

/-- Scale-$m$ dyadic entropy of any probability measure on $\mathbb{R}$ is nonnegative. -/
theorem dyadicEntropy_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) :
    0 ≤ dyadicEntropy μ m :=
  tsum_nonneg fun k ↦
    Real.negMulLog_nonneg measureReal_nonneg (measureReal_dyadicInterval_le_one μ m k)

/-- Conditional scale dyadic entropy $H_m^n(\mu) := H_{m+n}(\mu) - H_m(\mu)$. -/
@[expose] def dyadicCondEntropy (μ : Measure ℝ) (m n : ℕ) : ℝ :=
  dyadicEntropy μ (m + n) - dyadicEntropy μ m

/-- Definitional unfolding of `PaperLib.MeasureTheory.dyadicCondEntropy`. -/
lemma dyadicCondEntropy_def :
    dyadicCondEntropy = fun (μ : Measure ℝ) (m n : ℕ) ↦
      dyadicEntropy μ (m + n) - dyadicEntropy μ m := rfl

/-- Pointwise evaluation of `PaperLib.MeasureTheory.dyadicCondEntropy`. -/
@[grind =] lemma dyadicCondEntropy_apply (μ : Measure ℝ) (m n : ℕ) :
    dyadicCondEntropy μ m n = dyadicEntropy μ (m + n) - dyadicEntropy μ m := rfl

/-- Normalized conditional scale dyadic entropy $(H_{m+n}(\mu) - H_m(\mu)) / (n \log 2)$. -/
@[expose] def normalizedDyadicCondEntropy (μ : Measure ℝ) (m n : ℕ) : ℝ :=
  (dyadicEntropy μ (m + n) - dyadicEntropy μ m) / ((n : ℝ) * Real.log 2)

/-- Definitional unfolding of `PaperLib.MeasureTheory.normalizedDyadicCondEntropy`. -/
lemma normalizedDyadicCondEntropy_def :
    normalizedDyadicCondEntropy = fun (μ : Measure ℝ) (m n : ℕ) ↦
      (dyadicEntropy μ (m + n) - dyadicEntropy μ m) / ((n : ℝ) * Real.log 2) := rfl

/-- Pointwise evaluation of `PaperLib.MeasureTheory.normalizedDyadicCondEntropy`. -/
@[grind =] lemma normalizedDyadicCondEntropy_apply (μ : Measure ℝ) (m n : ℕ) :
    normalizedDyadicCondEntropy μ m n =
      (dyadicEntropy μ (m + n) - dyadicEntropy μ m) / ((n : ℝ) * Real.log 2) := rfl

/-- Finite set of scale-$m$ dyadic cell indices intersecting $[a, b]$. -/
@[expose] def dyadicSupportFinset (a b : ℝ) (m : ℕ) : Finset ℤ :=
  Finset.Icc ⌊a * (2 : ℝ) ^ m⌋ ⌊b * (2 : ℝ) ^ m⌋

/-- Definitional unfolding of `PaperLib.MeasureTheory.dyadicSupportFinset`. -/
lemma dyadicSupportFinset_def (a b : ℝ) (m : ℕ) :
    dyadicSupportFinset a b m = Finset.Icc ⌊a * (2 : ℝ) ^ m⌋ ⌊b * (2 : ℝ) ^ m⌋ := rfl

/-- Membership characterization for `PaperLib.MeasureTheory.dyadicSupportFinset`. -/
@[grind =] lemma mem_dyadicSupportFinset_iff {a b : ℝ} {m : ℕ} {k : ℤ} :
    k ∈ dyadicSupportFinset a b m ↔ ⌊a * (2 : ℝ) ^ m⌋ ≤ k ∧ k ≤ ⌊b * (2 : ℝ) ^ m⌋ :=
  Finset.mem_Icc

/-- Every $x \in [a, b]$ has `dyadicCellIndex m x ∈ dyadicSupportFinset a b m`. -/
theorem dyadicCellIndex_mem_dyadicSupportFinset {a b x : ℝ} {m : ℕ} (hx : x ∈ Set.Icc a b) :
    dyadicCellIndex m x ∈ dyadicSupportFinset a b m := by
  have h2m : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
  exact mem_dyadicSupportFinset_iff.mpr
    ⟨Int.floor_mono (mul_le_mul_of_nonneg_right hx.1 h2m),
      Int.floor_mono (mul_le_mul_of_nonneg_right hx.2 h2m)⟩

/-- Any scale-$m$ dyadic interval outside `dyadicSupportFinset a b m` is disjoint from $[a, b]$. -/
theorem disjoint_dyadicInterval_Icc_of_notMem {a b : ℝ} {m : ℕ} {k : ℤ}
    (hk : k ∉ dyadicSupportFinset a b m) : Disjoint (dyadicInterval m k) (Set.Icc a b) := by
  rw [Set.disjoint_left]; intro x hxk hxab
  exact hk (dyadicCellIndex_eq_iff.mpr hxk ▸ dyadicCellIndex_mem_dyadicSupportFinset hxab)

/-- For $\mu$ supported on $[a, b]$, dyadic cells outside `dyadicSupportFinset a b m` have zero
measure. -/
theorem measure_dyadicInterval_eq_zero_of_notMem_dyadicSupportFinset {μ : Measure ℝ} {a b : ℝ}
    (hsupp : μ (Set.Icc a b)ᶜ = 0) {m : ℕ} {k : ℤ} (hk : k ∉ dyadicSupportFinset a b m) :
    μ (dyadicInterval m k) = 0 :=
  measure_mono_null (Set.subset_compl_iff_disjoint_right.mpr
    (disjoint_dyadicInterval_Icc_of_notMem hk)) hsupp

/-- Compactly supported measures have finitely supported, hence summable, dyadic entropy series. -/
theorem summable_dyadicEntropy_of_compl_eq_zero {μ : Measure ℝ} {a b : ℝ}
    (hsupp : μ (Set.Icc a b)ᶜ = 0) (m : ℕ) :
    Summable fun k : ℤ ↦ Real.negMulLog (μ.real (dyadicInterval m k)) := by
  refine summable_of_ne_finset_zero (s := dyadicSupportFinset a b m) fun k hk ↦ ?_
  rw [Measure.real, measure_dyadicInterval_eq_zero_of_notMem_dyadicSupportFinset hsupp hk]; simp

/-- Finite-sum formula for `dyadicEntropy` when $\mu$ is supported on $[a, b]$. -/
theorem dyadicEntropy_eq_sum_of_compl_eq_zero {μ : Measure ℝ} {a b : ℝ}
    (hsupp : μ (Set.Icc a b)ᶜ = 0) (m : ℕ) :
    dyadicEntropy μ m =
      ∑ k ∈ dyadicSupportFinset a b m, Real.negMulLog (μ.real (dyadicInterval m k)) := by
  rw [dyadicEntropy_def]
  refine tsum_eq_sum fun k hk ↦ ?_
  rw [Measure.real, measure_dyadicInterval_eq_zero_of_notMem_dyadicSupportFinset hsupp hk]; simp

/-- Agreement with extended discrete Shannon entropy of `μ.map (dyadicCellIndex m)`. -/
theorem shannonEntropy_map_dyadicCellIndex (μ : Measure ℝ) (m : ℕ) :
    InformationTheory.shannonEntropy (μ.map (dyadicCellIndex m)) =
      ∑' k : ℤ, ENNReal.ofReal (Real.negMulLog (μ.real (dyadicInterval m k))) := by
  rw [InformationTheory.shannonEntropy_def]
  refine tsum_congr fun k ↦ ?_
  rw [Measure.real, Measure.real,
    Measure.map_apply (measurable_dyadicCellIndex m) (measurableSet_singleton k),
    preimage_dyadicCellIndex_singleton]

/-- Agreement of `ENNReal.ofReal (dyadicEntropy μ m)` with
`shannonEntropy (μ.map (dyadicCellIndex m))` under summability. -/
theorem shannonEntropy_map_dyadicCellIndex_of_summable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {m : ℕ} (hs : Summable fun k : ℤ ↦ Real.negMulLog (μ.real (dyadicInterval m k))) :
    InformationTheory.shannonEntropy (μ.map (dyadicCellIndex m)) =
      ENNReal.ofReal (dyadicEntropy μ m) := by
  rw [shannonEntropy_map_dyadicCellIndex, dyadicEntropy_def, ENNReal.ofReal_tsum_of_nonneg]
  · intro k
    exact Real.negMulLog_nonneg measureReal_nonneg (measureReal_dyadicInterval_le_one μ m k)
  · exact hs

/-- Clamped scale-$m$ dyadic cell index into the finite index subtype
`dyadicSupportFinset a b m`. -/
@[expose] def dyadicClampedIndex (a b : ℝ) (hab : a ≤ b) (m : ℕ) (x : ℝ) :
    dyadicSupportFinset a b m :=
  ⟨max ⌊a * (2 : ℝ) ^ m⌋ (min ⌊b * (2 : ℝ) ^ m⌋ (dyadicCellIndex m x)), by
    have hfl : ⌊a * (2 : ℝ) ^ m⌋ ≤ ⌊b * (2 : ℝ) ^ m⌋ :=
      Int.floor_mono (mul_le_mul_of_nonneg_right hab (by positivity))
    exact mem_dyadicSupportFinset_iff.mpr ⟨le_max_left _ _, max_le hfl (min_le_left _ _)⟩⟩

/-- Definitional unfolding of `PaperLib.MeasureTheory.dyadicClampedIndex`. -/
lemma dyadicClampedIndex_def (a b : ℝ) (hab : a ≤ b) (m : ℕ) (x : ℝ) :
    (dyadicClampedIndex a b hab m x : ℤ) =
      max ⌊a * (2 : ℝ) ^ m⌋ (min ⌊b * (2 : ℝ) ^ m⌋ (dyadicCellIndex m x)) := rfl

/-- Value of `dyadicClampedIndex` for points inside $[a, b]$. -/
theorem dyadicClampedIndex_eq_of_mem_Icc {a b x : ℝ} (hab : a ≤ b) (m : ℕ) (hx : x ∈ Set.Icc a b) :
    (dyadicClampedIndex a b hab m x : ℤ) = dyadicCellIndex m x := by
  have hm := mem_dyadicSupportFinset_iff.mp (dyadicCellIndex_mem_dyadicSupportFinset (m := m) hx)
  rw [dyadicClampedIndex_def, min_eq_right hm.2, max_eq_right hm.1]

/-- Measurability of `PaperLib.MeasureTheory.dyadicClampedIndex a b hab m`. -/
theorem measurable_dyadicClampedIndex (a b : ℝ) (hab : a ≤ b) (m : ℕ) :
    Measurable (dyadicClampedIndex a b hab m) :=
  (measurable_const.max (measurable_const.min (measurable_dyadicCellIndex m))).subtype_mk

/-- For $\mu$ supported on $[a, b]$, `dyadicEntropy μ m` equals
`InformationTheory.shannonEntropyReal` of the pushforward under `dyadicClampedIndex a b hab m`. -/
theorem dyadicEntropy_eq_shannonEntropyReal_of_compl_eq_zero {μ : Measure ℝ}
    {a b : ℝ} (hab : a ≤ b) (hsupp : μ (Set.Icc a b)ᶜ = 0) (m : ℕ) :
    dyadicEntropy μ m =
      InformationTheory.shannonEntropyReal (μ.map (dyadicClampedIndex a b hab m)) := by
  rw [dyadicEntropy_eq_sum_of_compl_eq_zero hsupp m, InformationTheory.shannonEntropyReal_def,
    ← Finset.sum_attach (dyadicSupportFinset a b m)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmeas : Measurable (dyadicClampedIndex a b hab m) := measurable_dyadicClampedIndex a b hab m
  have heq : μ (dyadicClampedIndex a b hab m ⁻¹' {k}) = μ (dyadicInterval m k.1) := by
    refine measure_congr (ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) hsupp))
    intro hxab; apply hx
    rw [mem_preimage, mem_singleton_iff, Subtype.ext_iff,
      dyadicClampedIndex_eq_of_mem_Icc hab m hxab, dyadicCellIndex_eq_iff]
  rw [Measure.real, Measure.real, Measure.map_apply hmeas (measurableSet_singleton k), heq]

/-- Symmetric-interval specialization of `dyadicEntropy_eq_shannonEntropyReal_of_compl_eq_zero`. -/
theorem dyadicEntropy_eq_shannonEntropyReal_Icc_symm {μ : Measure ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) (m : ℕ) :
    dyadicEntropy μ m = InformationTheory.shannonEntropyReal
      (μ.map (dyadicClampedIndex (-R) R (by linarith) m)) :=
  dyadicEntropy_eq_shannonEntropyReal_of_compl_eq_zero (by linarith) hsupp m

end DyadicEntropyDefs

/-! ### Section 2: Core Information-Theoretic Inequalities, Convexity, and Dimension Bounds -/

section CoreBounds

private lemma negMulLog_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a + b) ≤ Real.negMulLog a + Real.negMulLog b := by
  rcases ha.eq_or_lt with rfl | ha'; · simp [Real.negMulLog_zero]
  rcases hb.eq_or_lt with rfl | hb'; · simp [Real.negMulLog_zero]
  simp only [Real.negMulLog]
  nlinarith [Real.log_le_log ha' (by linarith : a ≤ a + b),
    Real.log_le_log hb' (by linarith : b ≤ a + b)]

private lemma negMulLog_sum_le_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.negMulLog (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.negMulLog (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.negMulLog_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (negMulLog_add_le (hf a (Finset.mem_insert_self a s))
      (Finset.sum_nonneg hfs)).trans (add_le_add le_rfl (ih hfs))

private lemma sum_negMulLog_le_add_mul_log {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, Real.negMulLog (f i) ≤
      Real.negMulLog (∑ i ∈ s, f i) + (∑ i ∈ s, f i) * Real.log (s.card : ℝ) := by
  set S : ℝ := ∑ i ∈ s, f i
  rcases (Finset.sum_nonneg hf).eq_or_lt with hS0 | hS_pos
  · have hf0 : ∀ i ∈ s, f i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hf).mp hS0.symm
    rw [show S = 0 from hS0.symm, Real.negMulLog_zero, zero_mul, add_zero]
    exact (Finset.sum_eq_zero fun i hi ↦ by rw [hf0 i hi, Real.negMulLog_zero]).le
  · have hcard_pos : 0 < s.card := by
      by_contra h0
      obtain rfl : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
      simp at hS_pos
    have hcard_rpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hcard_pos
    have hjensen := Real.concaveOn_negMulLog.le_map_sum (t := s)
      (w := fun _ ↦ (s.card : ℝ)⁻¹) (p := fun i ↦ f i / S)
      (fun _ _ ↦ inv_nonneg.mpr hcard_rpos.le) (by simp [hcard_rpos.ne'])
      (fun i hi ↦ div_nonneg (hf i hi) hS_pos.le)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
    rw [← Finset.sum_div, div_self hS_pos.ne', mul_one] at hjensen
    have hscaled : ∑ i ∈ s, Real.negMulLog (f i / S) ≤ Real.log (s.card : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hjensen hcard_rpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hcard_rpos.ne', one_mul] at h1
      have h2 : (s.card : ℝ) * Real.negMulLog (s.card : ℝ)⁻¹ = Real.log (s.card : ℝ) := by
        rw [Real.negMulLog, Real.log_inv]; field_simp [hcard_rpos.ne']
      linarith
    have hident : ∑ i ∈ s, Real.negMulLog (f i) =
        Real.negMulLog S + S * ∑ i ∈ s, Real.negMulLog (f i / S) := by
      have hS_term : -S * Real.log S = ∑ i ∈ s, -(f i * Real.log S) := by
        simp [S, Finset.sum_neg_distrib, Finset.sum_mul]
      rw [Finset.mul_sum, Real.negMulLog, hS_term, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hid : f i = S * (f i / S) := (mul_div_cancel₀ (f i) hS_pos.ne').symm
      conv_lhs => rw [hid, Real.negMulLog_mul]
      rw [show f i / S * Real.negMulLog S = -(f i * Real.log S) by
        rw [Real.negMulLog]
        calc f i / S * (-S * Real.log S) = -(f i / S * S * Real.log S) := by ring
          _ = -(f i * Real.log S) := by rw [div_mul_cancel₀ _ hS_pos.ne']]
    rw [hident]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hscaled hS_pos.le)

/-- Compact-support cardinality bound with floor endpoint. -/
theorem dyadicEntropy_le_log_card_floor {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a ≤ b) (hsupp : μ (Set.Icc a b)ᶜ = 0) (m : ℕ) :
    dyadicEntropy μ m ≤ Real.log ((⌊b * (2 : ℝ) ^ m⌋ - ⌊a * (2 : ℝ) ^ m⌋ + 1 : ℤ) : ℝ) := by
  have _ : IsProbabilityMeasure (μ.map (dyadicClampedIndex a b hab m)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_dyadicClampedIndex a b hab m).aemeasurable).mpr inferInstance
  rw [dyadicEntropy_eq_shannonEntropyReal_of_compl_eq_zero hab hsupp m]
  refine (InformationTheory.shannonEntropyReal_le_log_card _).trans_eq ?_
  have hfl : ⌊a * (2 : ℝ) ^ m⌋ ≤ ⌊b * (2 : ℝ) ^ m⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_right hab (by positivity))
  have hnn : 0 ≤ ⌊b * (2 : ℝ) ^ m⌋ + 1 - ⌊a * (2 : ℝ) ^ m⌋ := by omega
  rw [Fintype.card_coe, dyadicSupportFinset_def, Int.card_Icc]; congr 1
  exact_mod_cast (by rw [Int.toNat_of_nonneg hnn]; ring :
    ((⌊b * (2 : ℝ) ^ m⌋ + 1 - ⌊a * (2 : ℝ) ^ m⌋).toNat : ℤ) =
      ⌊b * (2 : ℝ) ^ m⌋ - ⌊a * (2 : ℝ) ^ m⌋ + 1)

/-- Compact-support cardinality bound: if $\mu([a, b]^c) = 0$ with $a \le b$, then
$H_m(\mu) \le \log (\lceil b \cdot 2^m \rceil - \lfloor a \cdot 2^m \rfloor + 1)$. -/
theorem dyadicEntropy_le_log_card {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a ≤ b) (hsupp : μ (Set.Icc a b)ᶜ = 0) (m : ℕ) :
    dyadicEntropy μ m ≤ Real.log ((⌈b * (2 : ℝ) ^ m⌉ - ⌊a * (2 : ℝ) ^ m⌋ + 1 : ℤ) : ℝ) := by
  have hfl : ⌊a * (2 : ℝ) ^ m⌋ ≤ ⌊b * (2 : ℝ) ^ m⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_right hab (by positivity))
  have hfc : ⌊b * (2 : ℝ) ^ m⌋ ≤ ⌈b * (2 : ℝ) ^ m⌉ := Int.floor_le_ceil _
  have hpos : (0 : ℝ) < ((⌊b * (2 : ℝ) ^ m⌋ - ⌊a * (2 : ℝ) ^ m⌋ + 1 : ℤ) : ℝ) := by
    exact_mod_cast show (0 : ℤ) < ⌊b * (2 : ℝ) ^ m⌋ - ⌊a * (2 : ℝ) ^ m⌋ + 1 by omega
  refine (dyadicEntropy_le_log_card_floor hab hsupp m).trans (Real.log_le_log hpos ?_)
  exact_mod_cast show ⌊b * (2 : ℝ) ^ m⌋ - ⌊a * (2 : ℝ) ^ m⌋ + 1 ≤
    ⌈b * (2 : ℝ) ^ m⌉ - ⌊a * (2 : ℝ) ^ m⌋ + 1 by omega

private lemma summable_measureReal_dyadicInterval (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (m : ℕ) : Summable fun k : ℤ ↦ μ.real (dyadicInterval m k) :=
  ENNReal.summable_toReal <| by
    rw [← measure_iUnion (pairwise_disjoint_dyadicInterval m) (measurableSet_dyadicInterval m),
      iUnion_dyadicInterval, measure_univ]; exact ENNReal.one_ne_top

private lemma tsum_measureReal_dyadicInterval (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) :
    ∑' k : ℤ, μ.real (dyadicInterval m k) = 1 := by
  have huniv : ∑' k : ℤ, μ (dyadicInterval m k) = 1 := by
    rw [← measure_iUnion (pairwise_disjoint_dyadicInterval m) (measurableSet_dyadicInterval m),
      iUnion_dyadicInterval, measure_univ]
  rw [← ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ ↦ measureReal_nonneg) zero_le_one,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg)
      (summable_measureReal_dyadicInterval μ m), ENNReal.ofReal_one]
  simpa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)] using huniv

private lemma tsum_dyadicChildren_eq (f : ℤ → ℝ) (n : ℕ) :
    (∑' j : ℤ, ENNReal.ofReal (f j)) =
      ∑' k : ℤ, ∑ r : Fin (2 ^ n), ENNReal.ofReal (f (k * (2 ^ n : ℤ) + (r : ℤ))) := by
  rw [← (dyadicChildEquiv n).tsum_eq fun j ↦ ENNReal.ofReal (f j), tsum_prod']
  exact tsum_congr fun k ↦ tsum_fintype _

private lemma negMulLog_dyadicInterval_le_children (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (m n : ℕ) (k : ℤ) :
    ENNReal.ofReal (Real.negMulLog (μ.real (dyadicInterval m k))) ≤
      ∑ r : Fin (2 ^ n), ENNReal.ofReal
        (Real.negMulLog (μ.real (dyadicInterval (m + n) (k * (2 ^ n : ℤ) + r)))) := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun r _ ↦
    Real.negMulLog_nonneg measureReal_nonneg (measureReal_dyadicInterval_le_one μ (m + n) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [measureReal_dyadicInterval_eq_sum_children μ m n k]
  exact negMulLog_sum_le_sum Finset.univ fun _ _ ↦ measureReal_nonneg

private lemma children_negMulLog_le_add (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (m n : ℕ) (k : ℤ) :
    (∑ r : Fin (2 ^ n), ENNReal.ofReal
        (Real.negMulLog (μ.real (dyadicInterval (m + n) (k * (2 ^ n : ℤ) + r))))) ≤
      ENNReal.ofReal (Real.negMulLog (μ.real (dyadicInterval m k))) +
        ENNReal.ofReal (μ.real (dyadicInterval m k) * ((n : ℝ) * Real.log 2)) := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun r _ ↦
      Real.negMulLog_nonneg measureReal_nonneg (measureReal_dyadicInterval_le_one μ (m + n) _),
    ← ENNReal.ofReal_add
      (Real.negMulLog_nonneg measureReal_nonneg (measureReal_dyadicInterval_le_one μ m k))
      (mul_nonneg measureReal_nonneg (by positivity))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcard : Real.log ((Finset.univ : Finset (Fin (2 ^ n))).card : ℝ) = (n : ℝ) * Real.log 2 := by
    simp [Real.log_pow]
  have hbound := sum_negMulLog_le_add_mul_log (Finset.univ : Finset (Fin (2 ^ n)))
    (f := fun r ↦ μ.real (dyadicInterval (m + n) (k * (2 ^ n : ℤ) + (r : ℤ))))
    fun _ _ ↦ measureReal_nonneg
  rwa [← measureReal_dyadicInterval_eq_sum_children μ m n k, hcard] at hbound

/-- Summability of the dyadic entropy series is invariant under scale shifts $m \mapsto m + n$. -/
theorem summable_dyadicEntropy_iff_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (m n : ℕ) :
    (Summable fun k : ℤ ↦ Real.negMulLog (μ.real (dyadicInterval m k))) ↔
      (Summable fun j : ℤ ↦ Real.negMulLog (μ.real (dyadicInterval (m + n) j))) := by
  set f : ℤ → ℝ := fun k ↦ Real.negMulLog (μ.real (dyadicInterval m k))
  set g : ℤ → ℝ := fun j ↦ Real.negMulLog (μ.real (dyadicInterval (m + n) j))
  have hf_nn : ∀ k, 0 ≤ f k := fun k ↦
    Real.negMulLog_nonneg measureReal_nonneg (measureReal_dyadicInterval_le_one μ m k)
  have hg_nn : ∀ j, 0 ≤ g j := fun j ↦
    Real.negMulLog_nonneg measureReal_nonneg (measureReal_dyadicInterval_le_one μ (m + n) j)
  constructor
  · intro hf_sum
    have hlog_sum := (summable_measureReal_dyadicInterval μ m).mul_right ((n : ℝ) * Real.log 2)
    have hle : ∑' j : ℤ, ENNReal.ofReal (g j) ≤ ENNReal.ofReal (∑' k : ℤ, f k) +
        ENNReal.ofReal (∑' k : ℤ, μ.real (dyadicInterval m k) * ((n : ℝ) * Real.log 2)) := by
      rw [tsum_dyadicChildren_eq g n]
      refine (tsum_le_tsum (children_negMulLog_le_add μ m n)).trans ?_
      rw [tsum_add, ← ENNReal.ofReal_tsum_of_nonneg hf_nn hf_sum,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg measureReal_nonneg (by positivity))
          hlog_sum]
    have hbound : ∑' j : ℤ, ENNReal.ofReal (g j) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
        ENNReal.ofReal_ne_top⟩) hle
    simpa [ENNReal.toReal_ofReal (hg_nn _)] using ENNReal.summable_toReal hbound
  · intro hg_sum
    have hbound : ∑' k : ℤ, ENNReal.ofReal (f k) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((tsum_le_tsum (negMulLog_dyadicInterval_le_children μ m n)).trans <| by
          rw [← tsum_dyadicChildren_eq g n, ← ENNReal.ofReal_tsum_of_nonneg hg_nn hg_sum])
    simpa [ENNReal.toReal_ofReal (hf_nn _)] using ENNReal.summable_toReal hbound

/-- Monotonicity of dyadic Shannon entropy across scales: $H_m(\mu) \le H_{m+n}(\mu)$. -/
theorem dyadicEntropy_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] (m n : ℕ) :
    dyadicEntropy μ m ≤ dyadicEntropy μ (m + n) := by
  by_cases hsum : Summable fun k : ℤ ↦ Real.negMulLog (μ.real (dyadicInterval m k))
  · have hsum' := (summable_dyadicEntropy_iff_add μ m n).mp hsum
    have hf_nn : ∀ k : ℤ, 0 ≤ Real.negMulLog (μ.real (dyadicInterval m k)) := fun k ↦
      Real.negMulLog_nonneg measureReal_nonneg (measureReal_dyadicInterval_le_one μ m k)
    have hg_nn : ∀ j : ℤ, 0 ≤ Real.negMulLog (μ.real (dyadicInterval (m + n) j)) := fun j ↦
      Real.negMulLog_nonneg measureReal_nonneg (measureReal_dyadicInterval_le_one μ (m + n) j)
    refine (ENNReal.ofReal_le_ofReal_iff (dyadicEntropy_nonneg μ (m + n))).mp ?_
    rw [dyadicEntropy_def, dyadicEntropy_def, ENNReal.ofReal_tsum_of_nonneg hf_nn hsum,
      ENNReal.ofReal_tsum_of_nonneg hg_nn hsum']
    conv_rhs => rw [tsum_dyadicChildren_eq _ n]
    exact tsum_le_tsum (negMulLog_dyadicInterval_le_children μ m n)
  · have hsum' : ¬ Summable fun j : ℤ ↦ Real.negMulLog (μ.real (dyadicInterval (m + n) j)) :=
      fun h ↦ hsum ((summable_dyadicEntropy_iff_add μ m n).mpr h)
    rw [dyadicEntropy_def, dyadicEntropy_def, tsum_eq_zero_of_not_summable hsum,
      tsum_eq_zero_of_not_summable hsum']

/-- Multi-step scale upper bound: $H_{m+n}(\mu) \le H_m(\mu) + n \log 2$. -/
theorem dyadicEntropy_add_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (m n : ℕ) :
    dyadicEntropy μ (m + n) ≤ dyadicEntropy μ m + (n : ℝ) * Real.log 2 := by
  by_cases hsum : Summable fun k : ℤ ↦ Real.negMulLog (μ.real (dyadicInterval m k))
  · have hsum' := (summable_dyadicEntropy_iff_add μ m n).mp hsum
    have hf_nn : ∀ k : ℤ, 0 ≤ Real.negMulLog (μ.real (dyadicInterval m k)) := fun k ↦
      Real.negMulLog_nonneg measureReal_nonneg (measureReal_dyadicInterval_le_one μ m k)
    have hg_nn : ∀ j : ℤ, 0 ≤ Real.negMulLog (μ.real (dyadicInterval (m + n) j)) := fun j ↦
      Real.negMulLog_nonneg measureReal_nonneg (measureReal_dyadicInterval_le_one μ (m + n) j)
    have hlog_sum := (summable_measureReal_dyadicInterval μ m).mul_right ((n : ℝ) * Real.log 2)
    have htsum_log : ∑' k : ℤ, μ.real (dyadicInterval m k) * ((n : ℝ) * Real.log 2) =
        (n : ℝ) * Real.log 2 := by
      rw [tsum_mul_right, tsum_measureReal_dyadicInterval μ m, one_mul]
    refine (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (dyadicEntropy_nonneg μ m) (by positivity))).mp ?_
    rw [ENNReal.ofReal_add (dyadicEntropy_nonneg μ m) (by positivity), dyadicEntropy_def,
      dyadicEntropy_def, ENNReal.ofReal_tsum_of_nonneg hf_nn hsum,
      ENNReal.ofReal_tsum_of_nonneg hg_nn hsum', tsum_dyadicChildren_eq _ n, ← htsum_log,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg measureReal_nonneg (by positivity))
        hlog_sum, ← tsum_add]
    exact tsum_le_tsum (children_negMulLog_le_add μ m n)
  · have hsum' : ¬ Summable fun j : ℤ ↦ Real.negMulLog (μ.real (dyadicInterval (m + n) j)) :=
      fun h ↦ hsum ((summable_dyadicEntropy_iff_add μ m n).mpr h)
    rw [dyadicEntropy_def, dyadicEntropy_def, tsum_eq_zero_of_not_summable hsum,
      tsum_eq_zero_of_not_summable hsum', zero_add]; positivity

/-- Nonnegativity of conditional scale dyadic entropy: $0 \le H_m^n(\mu)$. -/
theorem dyadicCondEntropy_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (m n : ℕ) :
    0 ≤ dyadicCondEntropy μ m n := sub_nonneg.mpr (dyadicEntropy_mono μ m n)

/-- Cardinality upper bound on conditional scale dyadic entropy: $H_m^n(\mu) \le n \log 2$. -/
theorem dyadicCondEntropy_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (m n : ℕ) :
    dyadicCondEntropy μ m n ≤ (n : ℝ) * Real.log 2 :=
  sub_le_iff_le_add'.mpr (dyadicEntropy_add_le μ m n)

/-- Nonnegativity of normalized conditional scale dyadic entropy. -/
theorem normalizedDyadicCondEntropy_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (m n : ℕ) :
    0 ≤ normalizedDyadicCondEntropy μ m n :=
  div_nonneg (dyadicCondEntropy_nonneg μ m n) (by positivity)

/-- Unit upper bound on normalized conditional scale dyadic entropy:
$H_m^n(\mu) / (n \log 2) \le 1$. -/
theorem normalizedDyadicCondEntropy_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (m n : ℕ) :
    normalizedDyadicCondEntropy μ m n ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; simp [normalizedDyadicCondEntropy_apply]
  exact (div_le_one (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
    (Real.log_pos one_lt_two))).mpr (dyadicCondEntropy_le μ m n)

/-- A finite convex combination of probability measures is a probability measure. -/
theorem isProbabilityMeasure_sum_smul {ι : Type*} [Fintype ι] {lam : ι → ℝ}
    (hlam0 : ∀ j, 0 ≤ lam j) (hlam1 : ∑ j, lam j = 1) {ν : ι → Measure ℝ}
    [∀ j, IsProbabilityMeasure (ν j)] :
    IsProbabilityMeasure (∑ j : ι, ENNReal.ofReal (lam j) • ν j) :=
  ⟨by rw [finset_sum_measure_apply]
      simp only [smul_apply, smul_eq_mul, measure_univ, mul_one,
        ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hlam0 j), hlam1, ENNReal.ofReal_one]⟩

private lemma measureReal_sum_smul {ι : Type*} [Fintype ι] {lam : ι → ℝ}
    (hlam0 : ∀ j, 0 ≤ lam j) {ν : ι → Measure ℝ} [∀ j, IsFiniteMeasure (ν j)] (A : Set ℝ) :
    (∑ j : ι, ENNReal.ofReal (lam j) • ν j).real A = ∑ j : ι, lam j * (ν j).real A := by
  rw [Measure.real, finset_sum_measure_apply]; simp only [smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum fun j _ ↦
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (ν j) A)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hlam0 j), Measure.real]

/-- Concavity and mixing upper bound for `dyadicEntropy` under finite convex combinations of
probability measures with summable dyadic entropies. -/
theorem dyadicEntropy_convex_combo_summable {ι : Type*} [Fintype ι] {lam : ι → ℝ}
    (hlam0 : ∀ j, 0 ≤ lam j) (hlam1 : ∑ j, lam j = 1) {ν : ι → Measure ℝ}
    [∀ j, IsProbabilityMeasure (ν j)] {m : ℕ}
    (hsum : ∀ j, Summable fun k : ℤ ↦ Real.negMulLog ((ν j).real (dyadicInterval m k))) :
    (∑ j, lam j * dyadicEntropy (ν j) m ≤
        dyadicEntropy (∑ j, ENNReal.ofReal (lam j) • ν j) m) ∧
      (dyadicEntropy (∑ j, ENNReal.ofReal (lam j) • ν j) m ≤
        (∑ j, lam j * dyadicEntropy (ν j) m) + ∑ j, Real.negMulLog (lam j)) := by
  set μ := ∑ j : ι, ENNReal.ofReal (lam j) • ν j
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_sum_smul hlam0 hlam1
  have hconc : ∀ k : ℤ, ∑ j : ι, lam j * Real.negMulLog ((ν j).real (dyadicInterval m k)) ≤
      Real.negMulLog (μ.real (dyadicInterval m k)) := fun k ↦ by
    have hj := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := lam)
      (p := fun j ↦ (ν j).real (dyadicInterval m k)) (fun j _ ↦ hlam0 j) hlam1
      (fun _ _ ↦ measureReal_nonneg)
    simp only [smul_eq_mul] at hj; rwa [← measureReal_sum_smul hlam0] at hj
  have hsub : ∀ k : ℤ, Real.negMulLog (μ.real (dyadicInterval m k)) ≤
      ∑ j : ι, (lam j * Real.negMulLog ((ν j).real (dyadicInterval m k)) +
        (ν j).real (dyadicInterval m k) * Real.negMulLog (lam j)) := fun k ↦ by
    rw [measureReal_sum_smul hlam0]
    refine (negMulLog_sum_le_sum Finset.univ fun j _ ↦
      mul_nonneg (hlam0 j) measureReal_nonneg).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [Real.negMulLog_mul]; ring
  have hterm := fun j ↦ (hsum j).mul_left (lam j)
  have hrem := fun j ↦
    (summable_measureReal_dyadicInterval (ν j) m).mul_right (Real.negMulLog (lam j))
  have hsum_rhs := summable_sum fun j (_ : j ∈ Finset.univ) ↦ (hterm j).add (hrem j)
  have hsum_μ : Summable fun k : ℤ ↦ Real.negMulLog (μ.real (dyadicInterval m k)) :=
    Summable.of_nonneg_of_le
      (fun k ↦ Real.negMulLog_nonneg measureReal_nonneg (measureReal_dyadicInterval_le_one μ m k))
      hsub hsum_rhs
  have hsum_lhs := summable_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
  have htsum_lhs : ∑' k : ℤ, ∑ j : ι, lam j * Real.negMulLog ((ν j).real (dyadicInterval m k)) =
      ∑ j : ι, lam j * dyadicEntropy (ν j) m := by
    rw [Summable.tsum_finsetSum fun j _ ↦ hterm j]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [tsum_mul_left, dyadicEntropy_def]
  have htsum_rhs : (∑' k : ℤ, ∑ j : ι, (lam j * Real.negMulLog ((ν j).real (dyadicInterval m k)) +
        (ν j).real (dyadicInterval m k) * Real.negMulLog (lam j))) =
      (∑ j : ι, lam j * dyadicEntropy (ν j) m) + ∑ j : ι, Real.negMulLog (lam j) := by
    rw [Summable.tsum_finsetSum (fun j _ ↦ (hterm j).add (hrem j)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hterm j).tsum_add (hrem j), tsum_mul_left, dyadicEntropy_def, tsum_mul_right,
      tsum_measureReal_dyadicInterval (ν j) m, one_mul]
  exact ⟨by rw [← htsum_lhs, dyadicEntropy_def]; exact hsum_lhs.tsum_le_tsum hconc hsum_μ,
    by rw [← htsum_rhs, dyadicEntropy_def]; exact hsum_μ.tsum_le_tsum hsub hsum_rhs⟩

/-- Entropy concavity for convex combinations of compactly supported probability measures. -/
theorem sum_mul_dyadicEntropy_le_sum_of_compl_eq_zero {ι : Type*} [Fintype ι] {lam : ι → ℝ}
    (hlam0 : ∀ j, 0 ≤ lam j) (hlam1 : ∑ j, lam j = 1) {ν : ι → Measure ℝ}
    [∀ j, IsProbabilityMeasure (ν j)] {a b : ι → ℝ}
    (hsupp : ∀ j, ν j (Set.Icc (a j) (b j))ᶜ = 0) (m : ℕ) :
    ∑ j, lam j * dyadicEntropy (ν j) m ≤ dyadicEntropy (∑ j, ENNReal.ofReal (lam j) • ν j) m :=
  (dyadicEntropy_convex_combo_summable hlam0 hlam1
    fun j ↦ summable_dyadicEntropy_of_compl_eq_zero (hsupp j) m).1

private def dyadicPMF (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) : PMF ℤ :=
  ⟨fun k : ℤ ↦ μ (dyadicInterval m k), CompleteLattice.summable.hasSum_iff.2 <| by
    rw [← measure_iUnion (pairwise_disjoint_dyadicInterval m) (measurableSet_dyadicInterval m),
      iUnion_dyadicInterval, measure_univ]⟩

private lemma dyadicLqSum_pos_local (μ : Measure ℝ) [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 < q)
    (m : ℕ) : 0 < (dyadicLqSum μ q m).toReal := by
  refine ENNReal.toReal_pos (fun h0 ↦ ?_)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (dyadicLqSum_le_one μ hq.le m))
  rw [dyadicLqSum_def, tsum_eq_zero_iff] at h0
  have hall0 : ∀ k : ℤ, μ (dyadicInterval m k) = 0 := fun k ↦ by
    by_contra hne
    exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hne) (measure_ne_top μ _)).ne' (h0 k)
  have huniv : μ (⋃ k : ℤ, dyadicInterval m k) = 1 := by rw [iUnion_dyadicInterval, measure_univ]
  rw [measure_iUnion (pairwise_disjoint_dyadicInterval m) (measurableSet_dyadicInterval m)] at huniv
  simp [hall0] at huniv

/-- Rényi $q$-entropy comparison at scale $m$: for $q > 1$ and summable `dyadicEntropy μ m`,
$\frac{1}{1 - q} \log \sum_k \mu(I_{m,k})^q \le H_m(\mu)$. -/
theorem renyi_dyadic_le_dyadicEntropy (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {q : ℝ} (hq : 1 < q) {m : ℕ}
    (hsum : Summable fun k : ℤ ↦ Real.negMulLog (μ.real (dyadicInterval m k))) :
    -Real.log (dyadicLqSum μ q m).toReal / (q - 1) ≤ dyadicEntropy μ m := by
  let p := dyadicPMF μ m
  have hanti : InformationTheory.pmfRenyiEntropy (ENNReal.ofReal q) p ≤
      InformationTheory.pmfRenyiEntropy 1 p :=
    InformationTheory.pmfRenyiEntropy_anti p (ENNReal.one_lt_ofReal.mpr hq).le
  rw [InformationTheory.pmfRenyiEntropy_one] at hanti
  have hp_sh : InformationTheory.pmfShannonEntropy p = ENNReal.ofReal (dyadicEntropy μ m) := by
    rw [InformationTheory.pmfShannonEntropy_def, dyadicEntropy_def, ENNReal.ofReal_tsum_of_nonneg]
    · exact tsum_congr fun k ↦ by
        have hp_eq : p k = μ (dyadicInterval m k) := rfl; rw [hp_eq, Measure.real, Real.negMulLog]
    · exact fun k ↦
        Real.negMulLog_nonneg measureReal_nonneg (measureReal_dyadicInterval_le_one μ m k)
    · exact hsum
  have h1_lt : (1 : ℝ≥0∞) < ENNReal.ofReal q := ENNReal.one_lt_ofReal.mpr hq
  have hpos_sum : dyadicLqSum μ q m ≠ 0 := fun h0 ↦
    (dyadicLqSum_pos_local μ hq m).ne' (by rw [h0, ENNReal.toReal_zero])
  have hp_ren : InformationTheory.pmfRenyiEntropy (ENNReal.ofReal q) p =
      ENNReal.ofReal (-Real.log (dyadicLqSum μ q m).toReal / (q - 1)) := by
    rw [InformationTheory.pmfRenyiEntropy_of_ne (zero_lt_one.trans h1_lt).ne' h1_lt.ne'
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (zero_lt_one.trans hq).le]
    have htsum_eq : ∑' x : ℤ, p x ^ q = dyadicLqSum μ q m := by rw [dyadicLqSum_def]; rfl
    rw [htsum_eq, ENNReal.log_pos_real hpos_sum
      (ne_top_of_le_ne_top ENNReal.one_ne_top (dyadicLqSum_le_one μ hq.le m)),
      ← EReal.coe_mul, EReal.real_coe_toENNReal]
    congr 1; rw [show 1 - q = -(q - 1) by ring, inv_neg, div_eq_inv_mul]; ring
  rw [hp_sh, hp_ren] at hanti
  exact (ENNReal.ofReal_le_ofReal_iff (dyadicEntropy_nonneg μ m)).mp hanti

/-- Compactly supported Rényi $q$-entropy comparison at scale $m$. -/
theorem renyi_dyadic_le_dyadicEntropy_of_compl_eq_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} (hsupp : μ (Set.Icc a b)ᶜ = 0) {q : ℝ} (hq : 1 < q) (m : ℕ) :
    -Real.log (dyadicLqSum μ q m).toReal / (q - 1) ≤ dyadicEntropy μ m :=
  renyi_dyadic_le_dyadicEntropy μ hq (summable_dyadicEntropy_of_compl_eq_zero hsupp m)

/-- Upper bound on $L^q$-dimension by the lower multiscale dyadic entropy rate:
$D_q(\mu) \le \liminf_{m \to \infty} \frac{H_m(\mu)}{m \log 2}$. -/
theorem lqDim_le_liminf_dyadicEntropy (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} (hsupp : μ (Set.Icc a b)ᶜ = 0) {q : ℝ} (hq : 1 < q) :
    lqDim μ q ≤
      Filter.liminf (fun m : ℕ ↦ ENNReal.ofReal (dyadicEntropy μ m / ((m : ℝ) * Real.log 2)))
        Filter.atTop := by
  rw [lqDim_def]
  refine Filter.liminf_le_liminf (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
  have hden : 0 < (m : ℝ) * Real.log 2 := mul_pos (Nat.cast_pos.mpr hm) (Real.log_pos one_lt_two)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show -Real.log (dyadicLqSum μ q m).toReal / ((q - 1) * (m : ℝ) * Real.log 2) =
      (-Real.log (dyadicLqSum μ q m).toReal / (q - 1)) / ((m : ℝ) * Real.log 2) by
    rw [mul_assoc, div_mul_eq_div_div]]
  exact div_le_div_of_nonneg_right
    (renyi_dyadic_le_dyadicEntropy_of_compl_eq_zero μ hsupp hq m) hden.le

private lemma dyadicInterval_subset_ball_of_mem {m : ℕ} {k : ℤ} {x : ℝ}
    (hx : x ∈ dyadicInterval m k) :
    dyadicInterval m k ⊆ Metric.ball x ((2 : ℝ)⁻¹ ^ m) := fun y hy ↦ by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]; rw [mem_dyadicInterval_iff] at hx hy
  exact ⟨by linarith, by linarith⟩

private lemma lowerPointwiseDim_le_liminf_dyadic (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    lowerPointwiseDim μ x ≤
      Filter.liminf (fun m : ℕ ↦
        if μ (dyadicInterval m (dyadicCellIndex m x)) = 0 then (⊤ : ℝ≥0∞)
        else ENNReal.ofReal (-Real.log (μ.real (dyadicInterval m (dyadicCellIndex m x))) /
          ((m : ℝ) * Real.log 2))) Filter.atTop := by
  have htend : Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (Eventually.of_forall fun m ↦ pow_pos (by norm_num) m)
  refine (htend.liminf_le_liminf_comp (u := pointwiseDimRatio μ x)).trans
    (Filter.liminf_le_liminf (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩))
  dsimp only [Function.comp_def]
  by_cases h0 : μ (dyadicInterval m (dyadicCellIndex m x)) = 0
  · simp only [h0, ↓reduceIte, le_top]
  have hsub : dyadicInterval m (dyadicCellIndex m x) ⊆ Metric.ball x ((2 : ℝ)⁻¹ ^ m) :=
    dyadicInterval_subset_ball_of_mem (mem_dyadicInterval_dyadicCellIndex m x)
  have hball0 : μ (Metric.ball x ((2 : ℝ)⁻¹ ^ m)) ≠ 0 :=
    fun h ↦ h0 (le_antisymm ((measure_mono hsub).trans_eq h) zero_le)
  rw [pointwiseDimRatio_of_ne_zero_of_ne_top hball0 (measure_ne_top μ _),
    show (if μ (dyadicInterval m (dyadicCellIndex m x)) = 0 then (⊤ : ℝ≥0∞) else _) = _ from
      ite_eq_right_iff.mpr fun h ↦ absurd h h0]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_eq : Real.log ((2 : ℝ)⁻¹ ^ m) = -((m : ℝ) * Real.log 2) := by
    rw [Real.log_pow, Real.log_inv]; ring
  rw [hlog_eq, div_neg, neg_div]
  refine ENNReal.ofReal_le_ofReal
    (neg_le_neg (div_le_div_of_nonneg_right ?_ (mul_pos hm_pos hlog2).le))
  exact Real.log_le_log (ENNReal.toReal_pos h0 (measure_ne_top μ _))
    (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub))

/-- Upper bound on lower Hausdorff dimension by the lower multiscale dyadic entropy rate:
$\underline{\dim}_{\mathrm{H}}(\mu) \le \liminf_{m \to \infty} \frac{H_m(\mu)}{m \log 2}$. -/
theorem lowerMeasureHausdorffDim_le_liminf_dyadicEntropy (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} (hsupp : μ (Set.Icc a b)ᶜ = 0) :
    lowerMeasureHausdorffDim μ ≤
      Filter.liminf (fun m : ℕ ↦ ENNReal.ofReal (dyadicEntropy μ m / ((m : ℝ) * Real.log 2)))
        Filter.atTop := by
  let hfn : ℕ → ℤ → ℝ≥0∞ := fun m k ↦
    if μ (dyadicInterval m k) = 0 then (⊤ : ℝ≥0∞)
    else ENNReal.ofReal (-Real.log (μ.real (dyadicInterval m k)) / ((m : ℝ) * Real.log 2))
  let g : ℕ → ℝ → ℝ≥0∞ := fun m x ↦ hfn m (dyadicCellIndex m x)
  have hg_meas : ∀ m : ℕ, Measurable (g m) := fun m ↦
    (Measurable.of_discrete (f := hfn m)).comp (measurable_dyadicCellIndex m)
  have hg_int : ∀ m ≥ 1,
      ∫⁻ x, g m x ∂μ = ENNReal.ofReal (dyadicEntropy μ m / ((m : ℝ) * Real.log 2)) := by
    intro m hm
    have hm_pos : 0 < (m : ℝ) * Real.log 2 :=
      mul_pos (Nat.cast_pos.mpr hm) (Real.log_pos one_lt_two)
    conv_lhs =>
      rw [← Measure.restrict_univ (μ := μ), ← iUnion_dyadicInterval m,
        lintegral_iUnion (measurableSet_dyadicInterval m) (pairwise_disjoint_dyadicInterval m)]
    have hpiece : ∀ k : ℤ, ∫⁻ x in dyadicInterval m k, g m x ∂μ =
        ENNReal.ofReal (Real.negMulLog (μ.real (dyadicInterval m k)) /
          ((m : ℝ) * Real.log 2)) := fun k ↦ by
      by_cases h0 : μ (dyadicInterval m k) = 0
      · rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]; simp [Measure.real, h0]
      · have hconst : Set.EqOn (g m) (fun _ ↦ ENNReal.ofReal
            (-Real.log (μ.real (dyadicInterval m k)) / ((m : ℝ) * Real.log 2)))
            (dyadicInterval m k) := fun x hx ↦ by
          dsimp only [g, hfn]; rw [← eq_dyadicCellIndex_of_mem_dyadicInterval hx]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h h0
        rw [setLIntegral_congr_fun (measurableSet_dyadicInterval m k) hconst, setLIntegral_const,
          ← ENNReal.ofReal_toReal (measure_ne_top μ _), ← ENNReal.ofReal_mul' ENNReal.toReal_nonneg]
        congr 1; simp only [Measure.real, Real.negMulLog]; ring
    simp_rw [hpiece]
    rw [dyadicEntropy_def, ← tsum_div_const, ENNReal.ofReal_tsum_of_nonneg]
    · exact fun k ↦ div_nonneg
        (Real.negMulLog_nonneg measureReal_nonneg (measureReal_dyadicInterval_le_one μ m k))
        hm_pos.le
    · exact (summable_dyadicEntropy_of_compl_eq_zero hsupp m).div_const _
  have hle_lint : lowerMeasureHausdorffDim μ ≤ ∫⁻ x, lowerPointwiseDim μ x ∂μ := by
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    have hctop : c ≠ ⊤ := ne_top_of_lt hc
    have hae : ∀ᵐ x ∂μ, c ≤ lowerPointwiseDim μ x := by
      rw [← ENNReal.ofReal_toReal hctop]
      exact (ofReal_le_lowerMeasureHausdorffDim_iff ENNReal.toReal_nonneg).mp
        (by simpa [ENNReal.ofReal_toReal hctop] using hc.le)
    calc c = ∫⁻ _ : ℝ, c ∂μ := by simp
      _ ≤ ∫⁻ x : ℝ, lowerPointwiseDim μ x ∂μ := lintegral_mono_ae hae
  exact hle_lint.trans ((lintegral_mono fun x ↦ lowerPointwiseDim_le_liminf_dyadic μ x).trans
    ((lintegral_liminf_le (μ := μ) (u := Filter.atTop) hg_meas).trans
      (Filter.liminf_le_liminf (eventually_atTop.mpr ⟨1, fun m hm ↦ (hg_int m hm).le⟩))))

/-- For an exact-dimensional compactly supported probability measure, upper Hausdorff dimension is
bounded above by the lower multiscale dyadic entropy rate. -/
theorem HasMeasureHausdorffDim.upperMeasureHausdorffDim_le_liminf_dyadicEntropy
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {d : ℝ≥0∞} (hd : HasMeasureHausdorffDim μ d)
    {a b : ℝ} (hsupp : μ (Set.Icc a b)ᶜ = 0) :
    upperMeasureHausdorffDim μ ≤
      Filter.liminf (fun m : ℕ ↦ ENNReal.ofReal (dyadicEntropy μ m / ((m : ℝ) * Real.log 2)))
        Filter.atTop := by
  rw [hd.2, ← hd.1]; exact lowerMeasureHausdorffDim_le_liminf_dyadicEntropy μ hsupp

end CoreBounds

/-! ### Section 3: Affine Scaling, Multiscale Average Decomposition, and Witnesses -/

section ScalingAndWitnesses

private lemma measureReal_eq_sum_inter_of_finset (μ : Measure ℝ) [IsFiniteMeasure μ]
    {S : Set ℝ} (hSm : MeasurableSet S) {T : ℤ → Set ℝ} (hTm : ∀ l, MeasurableSet (T l))
    (hTd : Pairwise fun l₁ l₂ ↦ Disjoint (T l₁) (T l₂)) (hTu : (⋃ l, T l) = Set.univ)
    (F : Finset ℤ) (hF : ∀ l, l ∉ F → S ∩ T l = ∅) :
    μ.real S = ∑ l ∈ F, μ.real (S ∩ T l) := by
  have hun : S = ⋃ l ∈ F, (S ∩ T l) := by
    ext x; simp only [mem_iUnion, mem_inter_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx, _⟩ ↦ hx⟩
    obtain ⟨l, hxl⟩ := mem_iUnion.mp (hTu.symm ▸ mem_univ x)
    exact ⟨l, by by_contra hn; exact (Set.eq_empty_iff_forall_notMem.mp (hF l hn) x) ⟨hx, hxl⟩,
      hx, hxl⟩
  have hdec : μ S = ∑ l ∈ F, μ (S ∩ T l) := by
    conv_lhs => rw [hun]
    exact measure_biUnion_finset
      (fun l₁ _ l₂ _ hne ↦ (hTd hne).mono inter_subset_right inter_subset_right)
      fun l _ ↦ hSm.inter (hTm l)
  rw [Measure.real, hdec, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]; rfl

private lemma partition_entropy_le_of_pair (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {S T : ℤ → Set ℝ} (hSm : ∀ j, MeasurableSet (S j))
    (hSd : Pairwise fun j₁ j₂ ↦ Disjoint (S j₁) (S j₂)) (hSu : (⋃ j, S j) = Set.univ)
    (hTm : ∀ l, MeasurableSet (T l))
    (hTd : Pairwise fun l₁ l₂ ↦ Disjoint (T l₁) (T l₂)) (hTu : (⋃ l, T l) = Set.univ)
    (F : ℤ → Finset ℤ) (hF : ∀ j l, l ∉ F j → S j ∩ T l = ∅)
    (G : ℤ → Finset ℤ) (hG : ∀ l j, j ∉ G l → S j ∩ T l = ∅)
    {M : ℕ} (hM : 1 ≤ M) (hGcard : ∀ l, (G l).card ≤ M)
    (hsumT : Summable fun l : ℤ ↦ Real.negMulLog (μ.real (T l))) :
    (Summable fun j : ℤ ↦ Real.negMulLog (μ.real (S j))) ∧
      (∑' j : ℤ, Real.negMulLog (μ.real (S j))) ≤
        (∑' l : ℤ, Real.negMulLog (μ.real (T l))) + Real.log (M : ℝ) := by
  have hS_le1 : ∀ j, μ.real (S j) ≤ 1 := fun j ↦
    (measureReal_mono (Set.subset_univ (S j))).trans_eq probReal_univ
  have hT_le1 : ∀ l, μ.real (T l) ≤ 1 := fun l ↦
    (measureReal_mono (Set.subset_univ (T l))).trans_eq probReal_univ
  have hTu_sum : ∑' l : ℤ, μ (T l) = 1 := by rw [← measure_iUnion hTd hTm, hTu, measure_univ]
  have hT_summ : Summable fun l : ℤ ↦ μ.real (T l) :=
    ENNReal.summable_toReal (hTu_sum.symm ▸ ENNReal.one_ne_top)
  have hT_sum1 : ∑' l : ℤ, μ.real (T l) = 1 := by
    rw [← ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ ↦ measureReal_nonneg) zero_le_one,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hT_summ, ENNReal.ofReal_one]
    simpa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)] using hTu_sum
  let term : ℤ → ℤ → ℝ≥0∞ := fun j l ↦ ENNReal.ofReal (Real.negMulLog (μ.real (S j ∩ T l)))
  have hrow : ∀ j : ℤ, ENNReal.ofReal (Real.negMulLog (μ.real (S j))) ≤ ∑' l : ℤ, term j l :=
    fun j ↦ by
    have hfin : ∑' l : ℤ, term j l = ∑ l ∈ F j, term j l :=
      tsum_eq_sum fun l hl ↦ by simp [term, hF j l hl, Measure.real]
    have hreal := measureReal_eq_sum_inter_of_finset μ (hSm j) hTm hTd hTu (F j) (hF j)
    rw [hfin, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.negMulLog_nonneg measureReal_nonneg
      ((measureReal_mono inter_subset_left).trans (hS_le1 j))]
    exact ENNReal.ofReal_le_ofReal (hreal ▸ negMulLog_sum_le_sum (F j) fun _ _ ↦ measureReal_nonneg)
  have hcol : ∀ l : ℤ, ∑' j : ℤ, term j l ≤
      ENNReal.ofReal (Real.negMulLog (μ.real (T l)) + μ.real (T l) * Real.log (M : ℝ)) := fun l ↦ by
    have hfin : ∑' j : ℤ, term j l = ∑ j ∈ G l, term j l :=
      tsum_eq_sum fun j hj ↦ by simp [term, hG l j hj, Measure.real]
    have hreal := measureReal_eq_sum_inter_of_finset μ (hTm l) hSm hSd hSu (G l)
      (fun j hj ↦ by rw [inter_comm]; exact hG l j hj)
    simp_rw [inter_comm (T l)] at hreal
    rw [hfin, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.negMulLog_nonneg measureReal_nonneg
      ((measureReal_mono inter_subset_right).trans (hT_le1 l))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard_log : Real.log ((G l).card : ℝ) ≤ Real.log (M : ℝ) := by
      rcases eq_or_lt_of_le (Nat.zero_le (G l).card) with hc0 | hcp
      · rw [← hc0]; simp only [Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (Nat.one_le_cast.mpr hM)
      · exact Real.log_le_log (Nat.cast_pos.mpr hcp) (by exact_mod_cast hGcard l)
    have hbd := sum_negMulLog_le_add_mul_log (G l) (f := fun j ↦ μ.real (S j ∩ T l))
      fun _ _ ↦ measureReal_nonneg
    rw [← hreal] at hbd
    exact hbd.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcard_log measureReal_nonneg))
  have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hM)
  have hsum_T_nn : 0 ≤ ∑' l : ℤ, Real.negMulLog (μ.real (T l)) :=
    tsum_nonneg fun l ↦ Real.negMulLog_nonneg measureReal_nonneg (hT_le1 l)
  have hrhs_eq : ∑' l : ℤ, ENNReal.ofReal (Real.negMulLog (μ.real (T l)) +
      μ.real (T l) * Real.log (M : ℝ)) =
      ENNReal.ofReal ((∑' l : ℤ, Real.negMulLog (μ.real (T l))) + Real.log (M : ℝ)) := by
    have hsum_m := hT_summ.mul_right (Real.log (M : ℝ))
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun l ↦ add_nonneg (Real.negMulLog_nonneg measureReal_nonneg (hT_le1 l))
        (mul_nonneg measureReal_nonneg hlogM)) (hsumT.add hsum_m),
      hsumT.tsum_add hsum_m, tsum_mul_right, hT_sum1, one_mul]
  have hchain : ∑' j : ℤ, ENNReal.ofReal (Real.negMulLog (μ.real (S j))) ≤
      ENNReal.ofReal ((∑' l : ℤ, Real.negMulLog (μ.real (T l))) + Real.log (M : ℝ)) :=
    calc ∑' j : ℤ, ENNReal.ofReal (Real.negMulLog (μ.real (S j)))
        ≤ ∑' j : ℤ, ∑' l : ℤ, term j l := tsum_le_tsum hrow
      _ = ∑' l : ℤ, ∑' j : ℤ, term j l := tsum_comm
      _ ≤ ∑' l : ℤ, ENNReal.ofReal (Real.negMulLog (μ.real (T l)) +
        μ.real (T l) * Real.log (M : ℝ)) := tsum_le_tsum hcol
      _ = ENNReal.ofReal ((∑' l : ℤ, Real.negMulLog (μ.real (T l))) + Real.log (M : ℝ)) := hrhs_eq
  have hsumS : Summable fun j : ℤ ↦ Real.negMulLog (μ.real (S j)) := by
    simpa [ENNReal.toReal_ofReal (Real.negMulLog_nonneg measureReal_nonneg (hS_le1 _))] using
      ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hchain)
  refine ⟨hsumS, (ENNReal.ofReal_le_ofReal_iff (add_nonneg hsum_T_nn hlogM)).mp ?_⟩
  rwa [ENNReal.ofReal_tsum_of_nonneg
    (fun j ↦ Real.negMulLog_nonneg measureReal_nonneg (hS_le1 j)) hsumS]

private lemma affine_preimage_Icc {a b : ℝ} (ha : a ≠ 0) (m : ℕ) (j : ℤ) :
    let xlo := min (((j : ℝ) * (2 : ℝ)⁻¹ ^ m - b) / a) ((((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m - b) / a)
    let xhi := max (((j : ℝ) * (2 : ℝ)⁻¹ ^ m - b) / a) ((((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m - b) / a)
    (fun x ↦ a * x + b) ⁻¹' dyadicInterval m j ⊆ Set.Icc xlo xhi := by
  intro xlo xhi x hx; rw [mem_preimage, mem_dyadicInterval_iff] at hx
  rcases lt_or_gt_of_ne ha with haneg | hapos
  · exact ⟨(min_le_right _ _).trans ((div_lt_iff_of_neg haneg).mpr (by linarith [hx.2])).le,
      ((le_div_iff_of_neg haneg).mpr (by linarith [hx.1])).trans (le_max_left _ _)⟩
  · exact ⟨(min_le_left _ _).trans ((div_le_iff₀ hapos).mpr (by linarith [hx.1])),
      ((lt_div_iff₀ hapos).mpr (by linarith [hx.2])).le.trans (le_max_right _ _)⟩

private lemma affine_image_Icc (a b : ℝ) (n : ℕ) (l : ℤ) :
    let ylo := min (a * ((l : ℝ) * (2 : ℝ)⁻¹ ^ n) + b) (a * (((l : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n) + b)
    let yhi := max (a * ((l : ℝ) * (2 : ℝ)⁻¹ ^ n) + b) (a * (((l : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n) + b)
    ∀ x ∈ dyadicInterval n l, a * x + b ∈ Set.Icc ylo yhi := by
  intro ylo yhi x hx; rw [mem_dyadicInterval_iff] at hx
  rcases le_total a 0 with haneg | hapos
  · exact ⟨(min_le_right _ _).trans (show _ ≤ _ by nlinarith [hx.2]),
      (show _ ≤ _ by nlinarith [hx.1]).trans (le_max_left _ _)⟩
  · exact ⟨(min_le_left _ _).trans (show _ ≤ _ by nlinarith [hx.1]),
      (show _ ≤ _ by nlinarith [hx.2]).trans (le_max_right _ _)⟩

private lemma dyadic_pair_mem_of_Icc_len {xlo xhi : ℝ} {n : ℕ} (hlen : xhi ≤ xlo + (2 : ℝ)⁻¹ ^ n)
    {x : ℝ} (hx : x ∈ Set.Icc xlo xhi) :
    dyadicCellIndex n x ∈ ({dyadicCellIndex n xlo, dyadicCellIndex n xlo + 1} : Finset ℤ) := by
  set l0 := dyadicCellIndex n xlo
  have hm := mem_dyadicInterval_dyadicCellIndex n xlo
  rw [mem_dyadicInterval_iff] at hm
  have hlo : (l0 : ℝ) * (2 : ℝ)⁻¹ ^ n ≤ x := hm.1.trans hx.1
  have hhi : x < (((l0 + 1 : ℤ) : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n := by
    push_cast; linarith [hm.2, hx.2, hlen]
  by_cases hmid : x < ((l0 : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n
  · rw [eq_dyadicCellIndex_of_mem_dyadicInterval (mem_dyadicInterval_iff.mpr ⟨hlo, hmid⟩)]
    exact Finset.mem_insert_self _ _
  · rw [eq_dyadicCellIndex_of_mem_dyadicInterval
      (mem_dyadicInterval_iff.mpr ⟨by push_cast; linarith [not_lt.mp hmid], hhi⟩)]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- Affine scaling upper bound on dyadic entropy: if $|a| \cdot 2^{-n} \le 2^{-m}$ with $a \ne 0$
and $H_n(\mu)$ is summable, then $H_m((a \cdot + b)_* \mu) \le H_n(\mu) + \log 2$. -/
theorem dyadicEntropy_map_affine_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b : ℝ}
    (ha : a ≠ 0) {m n : ℕ} (hle : |a| * (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ m)
    (hsum : Summable fun l : ℤ ↦ Real.negMulLog (μ.real (dyadicInterval n l))) :
    (Summable fun j : ℤ ↦
        Real.negMulLog (((μ.map fun x ↦ a * x + b)).real (dyadicInterval m j))) ∧
      dyadicEntropy (μ.map fun x ↦ a * x + b) m ≤ dyadicEntropy μ n + Real.log 2 := by
  let g : ℝ → ℝ := fun x ↦ a * x + b
  have hg : Measurable g := (continuous_const.mul continuous_id |>.add continuous_const).measurable
  let S : ℤ → Set ℝ := fun j ↦ g ⁻¹' dyadicInterval m j
  let F : ℤ → Finset ℤ := fun j ↦ dyadicSupportFinset
    (min (((j : ℝ) * (2 : ℝ)⁻¹ ^ m - b) / a) ((((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m - b) / a))
    (max (((j : ℝ) * (2 : ℝ)⁻¹ ^ m - b) / a) ((((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m - b) / a)) n
  let G : ℤ → Finset ℤ := fun l ↦
    let ylo := min (a * ((l : ℝ) * (2 : ℝ)⁻¹ ^ n) + b) (a * (((l : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n) + b)
    {dyadicCellIndex m ylo, dyadicCellIndex m ylo + 1}
  have hF : ∀ j l, l ∉ F j → S j ∩ dyadicInterval n l = ∅ := fun j l hl ↦
    Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxS, hxl⟩ ↦
      Set.disjoint_left.mp (disjoint_dyadicInterval_Icc_of_notMem hl) hxl
        (affine_preimage_Icc ha m j hxS)
  have hG : ∀ l j, j ∉ G l → S j ∩ dyadicInterval n l = ∅ := fun l j hj ↦ by
    rw [Set.eq_empty_iff_forall_notMem]; rintro x ⟨hxS, hxl⟩
    set ylo := min (a * ((l : ℝ) * (2 : ℝ)⁻¹ ^ n) + b) (a * (((l : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n) + b)
    set yhi := max (a * ((l : ℝ) * (2 : ℝ)⁻¹ ^ n) + b) (a * (((l : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n) + b)
    have hy_len : yhi ≤ ylo + (2 : ℝ)⁻¹ ^ m := by
      have h2n : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
      have hdiff : yhi - ylo = |a| * (2 : ℝ)⁻¹ ^ n := by
        rcases le_total a 0 with haneg | hapos
        · dsimp [ylo, yhi]; rw [min_eq_right (by nlinarith), max_eq_left (by nlinarith),
            abs_of_nonpos haneg]; ring
        · dsimp [ylo, yhi]; rw [min_eq_left (by nlinarith), max_eq_right (by nlinarith),
            abs_of_nonneg hapos]; ring
      linarith
    rw [eq_dyadicCellIndex_of_mem_dyadicInterval hxS] at hj
    exact hj (dyadic_pair_mem_of_Icc_len hy_len (affine_image_Icc a b n l x hxl))
  have hres := partition_entropy_le_of_pair μ
    (fun j ↦ (measurableSet_dyadicInterval m j).preimage hg)
    (fun j₁ j₂ hj ↦ (pairwise_disjoint_dyadicInterval m hj).preimage g)
    (by rw [← preimage_iUnion, iUnion_dyadicInterval, preimage_univ])
    (measurableSet_dyadicInterval n) (pairwise_disjoint_dyadicInterval n)
    (iUnion_dyadicInterval n) F hF G hG (M := 2) (by norm_num) (fun _ ↦ Finset.card_le_two) hsum
  have hcongr : ∀ j : ℤ, ((μ.map g).real (dyadicInterval m j)) = μ.real (S j) := fun j ↦ by
    simp only [Measure.real, Measure.map_apply hg (measurableSet_dyadicInterval m j), S]
  rw [dyadicEntropy_def (μ.map fun x ↦ a * x + b) m, dyadicEntropy_def μ n]
  change (Summable fun j : ℤ ↦ Real.negMulLog ((μ.map g).real (dyadicInterval m j))) ∧
    (∑' j : ℤ, Real.negMulLog ((μ.map g).real (dyadicInterval m j))) ≤
      (∑' l : ℤ, Real.negMulLog (μ.real (dyadicInterval n l))) + Real.log 2
  simp_rw [hcongr]
  have hlog : Real.log ((2 : ℕ) : ℝ) = Real.log 2 := by norm_num
  exact ⟨hres.1, hres.2.trans_eq (by rw [hlog])⟩

/-- Affine scaling lower bound on dyadic entropy: if $2^{-m} \le |a| \cdot 2^{-n}$ with $a \ne 0$
and $H_m((a \cdot + b)_* \mu)$ is summable, then
$H_n(\mu) - \log 2 \le H_m((a \cdot + b)_* \mu)$. -/
theorem le_dyadicEntropy_map_affine (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b : ℝ}
    (ha : a ≠ 0) {m n : ℕ} (hle : (2 : ℝ)⁻¹ ^ m ≤ |a| * (2 : ℝ)⁻¹ ^ n)
    (hsum : Summable fun j : ℤ ↦
      Real.negMulLog (((μ.map fun x ↦ a * x + b)).real (dyadicInterval m j))) :
    (Summable fun l : ℤ ↦ Real.negMulLog (μ.real (dyadicInterval n l))) ∧
      dyadicEntropy μ n - Real.log 2 ≤ dyadicEntropy (μ.map fun x ↦ a * x + b) m := by
  let g : ℝ → ℝ := fun x ↦ a * x + b
  let ginv : ℝ → ℝ := fun y ↦ a⁻¹ * y + (-b / a)
  have hg : Measurable g := (continuous_const.mul continuous_id |>.add continuous_const).measurable
  have hginv : Measurable ginv :=
    (continuous_const.mul continuous_id |>.add continuous_const).measurable
  have _ : IsProbabilityMeasure (μ.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have hcomp : ginv ∘ g = id := funext fun x ↦ by
    dsimp only [Function.comp_def, ginv, g, id_eq]
    calc a⁻¹ * (a * x + b) + -b / a = (a⁻¹ * a) * x := by ring
      _ = x := by rw [inv_mul_cancel₀ ha, one_mul]
  have hle' : |a⁻¹| * (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ n := by
    have ha_pos : 0 < |a| := abs_pos.mpr ha
    rw [abs_inv]
    exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ha_pos.le)).trans_eq <| by
      rw [← mul_assoc, inv_mul_cancel₀ ha_pos.ne', one_mul]
  have hres := dyadicEntropy_map_affine_le (μ.map g) (b := -b / a) (inv_ne_zero ha) hle' hsum
  rw [Measure.map_map hginv hg, hcomp, Measure.map_id] at hres
  exact ⟨hres.1, sub_le_iff_le_add.mpr hres.2⟩

/-- Telescoping multiscale decomposition along stride $k$:
$H_{m + n k}(\mu) - H_m(\mu) = \sum_{j < n} H_{m + j k}^k(\mu)$. -/
theorem dyadicEntropy_sub_eq_sum_condEntropy (μ : Measure ℝ) (m n k : ℕ) :
    dyadicEntropy μ (m + n * k) - dyadicEntropy μ m =
      ∑ j ∈ Finset.range n, dyadicCondEntropy μ (m + j * k) k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, dyadicCondEntropy_apply, Nat.succ_mul, ← add_assoc]; ring

/-- Hochman's phase-averaged multiscale entropy decomposition:
for any probability measure $\mu$ on $\mathbb{R}$ and $N, k \ge 1$,
$\left|\frac{H_N(\mu) - H_0(\mu)}{N \log 2} - \frac{1}{N}\sum_{i < N}
\frac{H_i^k(\mu)}{k \log 2}\right| \le \frac{k - 1}{2 N}$. -/
theorem abs_normalizedDyadicEntropy_sub_avg_condEntropy_le (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    |(dyadicEntropy μ N - dyadicEntropy μ 0) / ((N : ℝ) * Real.log 2) -
        (∑ i ∈ Finset.range N, normalizedDyadicCondEntropy μ i k) / (N : ℝ)| ≤
      ((k : ℝ) - 1) / (2 * (N : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsum_eq : ∑ i ∈ Finset.range N, (dyadicEntropy μ (i + k) - dyadicEntropy μ i) =
      ∑ j ∈ Finset.range k, (dyadicEntropy μ (N + j) - dyadicEntropy μ j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hshift : ∑ i ∈ Finset.range N, dyadicEntropy μ (i + k) =
        ∑ r ∈ Finset.Ico k (N + k), dyadicEntropy μ r :=
      Finset.sum_nbij (· + k) (fun i hi ↦ Finset.mem_Ico.mpr
        ⟨Nat.le_add_left k i, Nat.add_lt_add_right (Finset.mem_range.mp hi) k⟩)
        (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
        (fun r hr ↦ ⟨r - k, Finset.mem_range.mpr (by
          have h1 := (Finset.mem_Ico.mp hr).1; have h2 := (Finset.mem_Ico.mp hr).2; omega),
          Nat.sub_add_cancel (Finset.mem_Ico.mp hr).1⟩)
        fun _ _ ↦ rfl
    have hNk := Finset.sum_range_add_sum_Ico (fun r ↦ dyadicEntropy μ r) (by omega : k ≤ N + k)
    have h0k := Finset.sum_range_add (fun r ↦ dyadicEntropy μ r) N k
    rw [hshift]
    linarith [Finset.sum_sub_distrib (s := Finset.range k)
      (f := fun j ↦ dyadicEntropy μ (N + j)) (g := fun j ↦ dyadicEntropy μ j)]
  have hdiff_le : ∀ j ∈ Finset.range k,
      |(dyadicEntropy μ (N + j) - dyadicEntropy μ j) -
          (dyadicEntropy μ N - dyadicEntropy μ 0)| ≤ (j : ℝ) * Real.log 2 := fun j _ ↦ by
    have h1 := dyadicCondEntropy_nonneg μ N j; have h2 := dyadicCondEntropy_le μ N j
    have h3 := dyadicCondEntropy_nonneg μ 0 j; have h4 := dyadicCondEntropy_le μ 0 j
    rw [dyadicCondEntropy_apply] at h1 h2 h3 h4; rw [zero_add] at h3 h4
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum_diff : |∑ i ∈ Finset.range N, (dyadicEntropy μ (i + k) - dyadicEntropy μ i) -
      (k : ℝ) * (dyadicEntropy μ N - dyadicEntropy μ 0)| ≤
      (k : ℝ) * ((k : ℝ) - 1) / 2 * Real.log 2 := by
    rw [hsum_eq, show (k : ℝ) * (dyadicEntropy μ N - dyadicEntropy μ 0) =
        ∑ _j ∈ Finset.range k, (dyadicEntropy μ N - dyadicEntropy μ 0) by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul], ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hdiff_le).trans_eq ?_)
    have hreal : (∑ j ∈ Finset.range k, (j : ℝ)) * 2 = (k : ℝ) * ((k : ℝ) - 1) := by
      have h1 : ((∑ j ∈ Finset.range k, j : ℕ) : ℝ) * 2 = ((k * (k - 1) : ℕ) : ℝ) := by
        exact_mod_cast Finset.sum_range_id_mul_two k
      push_cast [Nat.cast_sub hk] at h1; exact h1
    rw [← Finset.sum_mul, show (∑ j ∈ Finset.range k, (j : ℝ)) = (k : ℝ) * ((k : ℝ) - 1) / 2 by
      linarith]
  have hden : 0 < (k : ℝ) * (N : ℝ) * Real.log 2 := mul_pos (mul_pos hk_pos hN_pos) hlog2
  have hquot : (dyadicEntropy μ N - dyadicEntropy μ 0) / ((N : ℝ) * Real.log 2) -
      (∑ i ∈ Finset.range N, normalizedDyadicCondEntropy μ i k) / (N : ℝ) =
      -((∑ i ∈ Finset.range N, (dyadicEntropy μ (i + k) - dyadicEntropy μ i) -
          (k : ℝ) * (dyadicEntropy μ N - dyadicEntropy μ 0)) /
        ((k : ℝ) * (N : ℝ) * Real.log 2)) := by
    simp only [normalizedDyadicCondEntropy_apply, ← Finset.sum_div]
    field_simp [hk_pos.ne', hN_pos.ne', hlog2.ne']; ring
  rw [hquot, abs_neg, abs_div, abs_of_pos hden]
  exact (div_le_div_of_nonneg_right hsum_diff hden.le).trans_eq <| by
    field_simp [hk_pos.ne', hN_pos.ne', hlog2.ne']

/-- Witness: restricted Lebesgue measure on $[0, 1]$ has $H_m(\lambda|_{[0,1]}) = m \log 2$. -/
theorem dyadicEntropy_volume_restrict_Icc_unit (m : ℕ) :
    dyadicEntropy (volume.restrict (Set.Icc (0 : ℝ) 1)) m = (m : ℝ) * Real.log 2 := by
  let μ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have h2m_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
  have hpow : (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  have hval : ∀ k : ℤ, μ.real (dyadicInterval m k) =
      if 0 ≤ k ∧ k < (2 ^ m : ℤ) then (2 : ℝ)⁻¹ ^ m else 0 := fun k ↦ by
    split_ifs with hk
    · have hsub : dyadicInterval m k ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦ by
        rw [mem_dyadicInterval_iff] at hx
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
        have hk1 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast hk.2
        exact ⟨(mul_nonneg hk0 h2m_pos.le).trans hx.1,
          hx.2.le.trans ((mul_le_mul_of_nonneg_right hk1 h2m_pos.le).trans_eq hpow)⟩
      rw [Measure.real, Measure.restrict_apply (measurableSet_dyadicInterval m k),
        inter_eq_left.mpr hsub, dyadicInterval_def, Real.volume_Ico,
        show ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m - (k : ℝ) * (2 : ℝ)⁻¹ ^ m = (2 : ℝ)⁻¹ ^ m by ring,
        ENNReal.toReal_ofReal h2m_pos.le]
    · have hnull : μ (dyadicInterval m k) = 0 := by
        rw [Measure.restrict_apply (measurableSet_dyadicInterval m k)]
        rcases lt_or_ge k 0 with hk0 | hk0
        · have hk1 : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast show k + 1 ≤ 0 by omega
          have hsub : dyadicInterval m k ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
            ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
            intro hx1 hx2; rw [mem_dyadicInterval_iff] at hx1
            linarith [mul_nonpos_of_nonpos_of_nonneg hk1 h2m_pos.le, hx1.2, hx2.1]
          rw [hsub, measure_empty]
        · have hk2r : (2 : ℝ) ^ m ≤ (k : ℝ) := by exact_mod_cast show (2 ^ m : ℤ) ≤ k by omega
          have h1 : (1 : ℝ) ≤ (k : ℝ) * (2 : ℝ)⁻¹ ^ m :=
            hpow.symm.trans_le (mul_le_mul_of_nonneg_right hk2r h2m_pos.le)
          have hsub : dyadicInterval m k ∩ Set.Icc (0 : ℝ) 1 ⊆ {(1 : ℝ)} := fun x ⟨hx1, hx2⟩ ↦ by
            rw [mem_dyadicInterval_iff] at hx1
            exact mem_singleton_iff.mpr (le_antisymm hx2.2 (h1.trans hx1.1))
          exact measure_mono_null hsub (by simp)
      rw [Measure.real, hnull, ENNReal.toReal_zero]
  rw [dyadicEntropy_def]
  have hfin : ∑' k : ℤ, Real.negMulLog (μ.real (dyadicInterval m k)) =
      ∑ k ∈ Finset.Ico (0 : ℤ) (2 ^ m : ℤ), Real.negMulLog ((2 : ℝ)⁻¹ ^ m) := by
    rw [tsum_eq_sum (s := Finset.Ico (0 : ℤ) (2 ^ m : ℤ))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hval k, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mp hk) h]
    · intro k hk
      rw [hval k, ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mpr h) hk,
        Real.negMulLog_zero]
  rw [hfin, Finset.sum_const, Int.card_Ico, sub_zero, nsmul_eq_mul,
    show ((2 ^ m : ℤ).toNat : ℝ) = (2 : ℝ) ^ m by
      rw [show (2 ^ m : ℤ) = ((2 ^ m : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
      push_cast; rfl,
    Real.negMulLog, Real.log_pow, Real.log_inv]
  rw [show (2 : ℝ) ^ m * (-((2 : ℝ)⁻¹ ^ m) * ((m : ℝ) * -Real.log 2)) =
      ((2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m) * ((m : ℝ) * Real.log 2) by ring, hpow, one_mul]

/-- Witness: conditional dyadic entropy of restricted Lebesgue measure on $[0, 1]$ is
$n \log 2$. -/
theorem dyadicCondEntropy_volume_restrict_Icc_unit (m n : ℕ) :
    dyadicCondEntropy (volume.restrict (Set.Icc (0 : ℝ) 1)) m n = (n : ℝ) * Real.log 2 := by
  rw [dyadicCondEntropy_apply, dyadicEntropy_volume_restrict_Icc_unit,
    dyadicEntropy_volume_restrict_Icc_unit]; push_cast; ring

/-- Witness: normalized conditional dyadic entropy of $\lambda|_{[0,1]}$ is $1$ for $n \ne 0$. -/
theorem normalizedDyadicCondEntropy_volume_restrict_Icc_unit (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    normalizedDyadicCondEntropy (volume.restrict (Set.Icc (0 : ℝ) 1)) m n = 1 := by
  rw [normalizedDyadicCondEntropy_apply, ← dyadicCondEntropy_apply,
    dyadicCondEntropy_volume_restrict_Icc_unit]
  exact div_self (mul_ne_zero (Nat.cast_ne_zero.mpr hn) (Real.log_pos one_lt_two).ne')

/-- Witness: conditional dyadic entropy of a Dirac measure vanishes. -/
@[grind =] theorem dyadicCondEntropy_dirac (x : ℝ) (m n : ℕ) :
    dyadicCondEntropy (Measure.dirac x) m n = 0 := by simp [dyadicCondEntropy_apply]

/-- Witness: normalized conditional dyadic entropy of a Dirac measure vanishes. -/
@[grind =] theorem normalizedDyadicCondEntropy_dirac (x : ℝ) (m n : ℕ) :
    normalizedDyadicCondEntropy (Measure.dirac x) m n = 0 := by
      simp [normalizedDyadicCondEntropy_apply]

end ScalingAndWitnesses

end PaperLib.MeasureTheory

/-! ### Section 4: Self-Similar IFS Cylinder Disintegration and Multiscale Entropy -/

open Dynamics

namespace PaperLib.Dynamics.AvilaHochmanCore

open PaperLib.MeasureTheory

/-- Exact depth-$n$ cylinder disintegration for any measure solving
$\mu = \sum_i p_i (f_i)_* \mu$. -/
theorem eq_sum_fin_wordMap_of_eq_sum_map {ι : Type*} [Fintype ι] {r t p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) {μ : Measure ℝ}
    (hμ : μ = ∑ i : ι, ENNReal.ofReal (p i) • μ.map (affineSimIFS r t i)) (n : ℕ) :
    μ = ∑ w : Fin n → ι, ENNReal.ofReal (∏ j : Fin n, p (w j)) •
      μ.map (wordMap (affineSimIFS r t) (List.ofFn w)) := by
  have hcont : ∀ i : ι, Continuous (affineSimIFS r t i) := fun i ↦ by
    simp only [affineSimIFS_def]; fun_prop
  induction n with
  | zero =>
    rw [Fintype.sum_unique, show wordMap (affineSimIFS r t) (List.ofFn (default : Fin 0 → ι)) =
      id by simp [List.ofFn_zero], Measure.map_id]; simp
  | succ n ih =>
    conv_lhs => rw [hμ]
    have hstep : ∀ i : ι, ENNReal.ofReal (p i) • μ.map (affineSimIFS r t i) =
        ∑ u : Fin n → ι, ENNReal.ofReal (p i * ∏ j : Fin n, p (u j)) •
          μ.map (wordMap (affineSimIFS r t) (i :: List.ofFn u)) := fun i ↦ by
      conv_lhs => rw [ih]
      ext A hA
      have hi : Measurable (affineSimIFS r t i) := (hcont i).measurable
      simp only [smul_apply, smul_eq_mul, Measure.map_apply hi hA,
        Dynamics.finset_sum_measure_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Measure.map_apply (continuous_wordMap hcont _).measurable (hi hA),
        Measure.map_apply (continuous_wordMap hcont _).measurable hA,
        ENNReal.ofReal_mul (hp0 i), mul_assoc,
        show wordMap (affineSimIFS r t) (List.ofFn u) ⁻¹' (affineSimIFS r t i ⁻¹' A) =
          wordMap (affineSimIFS r t) (i :: List.ofFn u) ⁻¹' A by ext x; simp [wordMap_cons]]
    simp_rw [hstep, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv (n := n) (fun _ ↦ ι)) _ _ fun ⟨i, u⟩ ↦ ?_
    change ENNReal.ofReal (p i * ∏ j : Fin n, p (u j)) •
        μ.map (wordMap (affineSimIFS r t) (i :: List.ofFn u)) =
      ENNReal.ofReal (∏ j : Fin (n + 1), p (Fin.cons (α := fun _ ↦ ι) i u j)) •
        μ.map (wordMap (affineSimIFS r t) (List.ofFn (Fin.cons (α := fun _ ↦ ι) i u)))
    rw [Fin.prod_univ_succ, List.ofFn_succ]; rfl

/-- Exact depth-$n$ cylinder disintegration for `Dynamics.IsAffineSelfSimilarMeasure`. -/
theorem eq_sum_fin_wordMap_of_isAffineSelfSimilarMeasure {ι : Type*} [Fintype ι] {r t p : ι → ℝ}
    {μ : Measure ℝ} (hμ : IsAffineSelfSimilarMeasure r t p μ) (n : ℕ) :
    μ = ∑ w : Fin n → ι, ENNReal.ofReal (∏ j : Fin n, p (w j)) •
      μ.map (wordMap (affineSimIFS r t) (List.ofFn w)) :=
  eq_sum_fin_wordMap_of_eq_sum_map (fun i ↦ (hμ.pos i).le) hμ.eq_sum_map n

private lemma bernoulliSymMeasure_eq_sum_map_seqPrepend_local {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    bernoulliSymMeasure p =
      ∑ i : ι, ENNReal.ofReal (p i) • (bernoulliSymMeasure p).map (seqPrepend i) := by
  have hne : Nonempty ι := by by_contra h; rw [not_nonempty_iff] at h; simp at hp1
  conv_lhs => rw [bernoulliSymMeasure_eq_sum_wordsOfLength hp0 hp1 1]
  refine Finset.sum_nbij (fun (w : Word ι) ↦ match w with | i :: _ => i | [] => hne.some)
    (fun _ _ ↦ Finset.mem_univ _) (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_) (fun i _ ↦ ⟨[i], by simp, rfl⟩)
    fun w hw ↦ ?_
  · rw [Finset.mem_coe, mem_wordsOfLengthFinset_iff, List.length_eq_one_iff] at hw₁ hw₂
    rcases hw₁ with ⟨a, rfl⟩; rcases hw₂ with ⟨b, rfl⟩; simp_all
  · rw [mem_wordsOfLengthFinset_iff, List.length_eq_one_iff] at hw
    rcases hw with ⟨i, rfl⟩; simp only [wordProd_cons, wordProd_nil, mul_one]; congr 2

private lemma isProbabilityMeasure_bernoulliSelfSimilarMeasure_local {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {r t p : ι → ℝ}
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    IsProbabilityMeasure (bernoulliSelfSimilarMeasure r t p) := by
  have _ : IsProbabilityMeasure (∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i) :=
    ⟨by simp [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hp1]⟩
  rw [bernoulliSelfSimilarMeasure_def]
  refine (Measure.isProbabilityMeasure_map_iff
    (measurable_affineSimCodingMap_abs hr0 hr1).aemeasurable).mpr ?_
  rw [bernoulliSymMeasure_def]; infer_instance

/-- Self-similarity equation for `Dynamics.bernoulliSelfSimilarMeasure` with nonnegative
weights. -/
theorem bernoulliSelfSimilarMeasure_eq_sum_map_abs {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r t p : ι → ℝ} (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    bernoulliSelfSimilarMeasure r t p =
      ∑ i : ι, ENNReal.ofReal (p i) •
        (bernoulliSelfSimilarMeasure r t p).map (affineSimIFS r t i) := by
  have hmeas : Measurable (affineSimCodingMap r t) := measurable_affineSimCodingMap_abs hr0 hr1
  ext s hs
  rw [bernoulliSelfSimilarMeasure_def, Measure.map_apply hmeas hs]
  conv_lhs => rw [bernoulliSymMeasure_eq_sum_map_seqPrepend_local hp0 hp1]
  rw [Dynamics.finset_sum_measure_apply, Dynamics.finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hf : Measurable (affineSimIFS r t i) :=
    (isContractingSimilarity_abs_affineSimIFS hr0 hr1 i).continuous.measurable
  have hprep : Measurable (seqPrepend i : (ℕ → ι) → ℕ → ι) := measurable_seqAppendWord [i]
  simp only [smul_apply, smul_eq_mul]
  rw [Measure.map_apply hprep (hmeas hs), Measure.map_apply hf hs, Measure.map_apply hmeas (hf hs)]
  congr 2; ext ω; simp only [mem_preimage, affineSimCodingMap_seqPrepend_abs hr0 hr1 i ω]

/-- Exact depth-$n$ cylinder disintegration for `Dynamics.bernoulliSelfSimilarMeasure`. -/
theorem bernoulliSelfSimilarMeasure_eq_sum_fin_wordMap {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r t p : ι → ℝ} (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (n : ℕ) :
    bernoulliSelfSimilarMeasure r t p =
      ∑ w : Fin n → ι, ENNReal.ofReal (∏ j : Fin n, p (w j)) •
        (bernoulliSelfSimilarMeasure r t p).map (wordMap (affineSimIFS r t) (List.ofFn w)) :=
  eq_sum_fin_wordMap_of_eq_sum_map hp0
    (bernoulliSelfSimilarMeasure_eq_sum_map_abs hr0 hr1 hp0 hp1) n

/-- Compact interval support for `Dynamics.bernoulliSelfSimilarMeasure` when $0 < |r_i| < 1$. -/
theorem exists_Icc_compl_eq_zero_bernoulliSelfSimilarMeasure {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {r t p : ι → ℝ}
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) :
    ∃ a b : ℝ, a ≤ b ∧ bernoulliSelfSimilarMeasure r t p (Set.Icc a b)ᶜ = 0 := by
  obtain ⟨R, hR⟩ := (isCompact_range_affineSimCodingMap_abs (t :=
    t) hr0 hr1).isBounded.subset_closedBall
    (0 : ℝ)
  have hsub : Set.range (affineSimCodingMap r t) ⊆ Set.Icc (-|R|) |R| := fun x hxr ↦ by
    have hxball := abs_le.mp (by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hxr)
    exact ⟨by linarith [hxball.1, le_abs_self R], by linarith [hxball.2, le_abs_self R]⟩
  exact ⟨-|R|, |R|, by linarith [abs_nonneg R], measure_mono_null
    (Set.compl_subset_compl.mpr hsub) (bernoulliSelfSimilarMeasure_support_abs (p := p) hr0 hr1)⟩

/-- Pushforward of a compactly supported measure under an IFS word map is compactly supported. -/
theorem exists_Icc_compl_eq_zero_map_wordMap {ι : Type*} {r t : ι → ℝ} (w : Word ι)
    {μ : Measure ℝ} {a b : ℝ} (hsupp : μ (Set.Icc a b)ᶜ = 0) :
    ∃ a' b' : ℝ, a' ≤ b' ∧ (μ.map (wordMap (affineSimIFS r t) w)) (Set.Icc a' b')ᶜ = 0 := by
  let M : ℝ := |wordProd r w| * max |a| |b| + |wordMap (affineSimIFS r t) w 0|
  refine ⟨-M, M, by linarith [show 0 ≤ M by positivity], ?_⟩
  have hcont : Continuous (wordMap (affineSimIFS r t) w) :=
    continuous_wordMap (fun i ↦ by simp only [affineSimIFS_def]; fun_prop) w
  rw [Measure.map_apply hcont.measurable measurableSet_Icc.compl]
  refine measure_mono_null (fun x hx ↦ by
    by_contra hxab; apply hx; have hx' : x ∈ Set.Icc a b := not_not.mp hxab
    rw [wordMap_affineSimIFS]
    have hxabs : |x| ≤ max |a| |b| := abs_le.mpr
      ⟨by linarith [hx'.1, neg_le_abs a, le_max_left |a| |b|],
        by linarith [hx'.2, le_abs_self b, le_max_right |a| |b|]⟩
    exact abs_le.mp ((abs_add_le _ _).trans (by
      rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hxabs (abs_nonneg _)) le_rfl))) hsupp

/-- **Hochman's cylinder entropy lower bound**: averaging scale-$m$ dyadic entropy over depth-$n$
IFS cylinders yields at most $H_m(\mu)$. -/
theorem sum_mul_dyadicEntropy_cylinder_le {ι : Type*} [Fintype ι] {r t p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = ∑ i : ι, ENNReal.ofReal (p i) • μ.map (affineSimIFS r t i))
    {a b : ℝ} (hsupp : μ (Set.Icc a b)ᶜ = 0) (m n : ℕ) :
    ∑ w : Fin n → ι, (∏ j : Fin n, p (w j)) *
        dyadicEntropy (μ.map (wordMap (affineSimIFS r t) (List.ofFn w))) m ≤
      dyadicEntropy μ m := by
  have hcont : ∀ w : Fin n → ι, Continuous (wordMap (affineSimIFS r t) (List.ofFn w)) := fun w ↦
    continuous_wordMap (fun i ↦ by simp only [affineSimIFS_def]; fun_prop) _
  have _ : ∀ w : Fin n → ι,
      IsProbabilityMeasure (μ.map (wordMap (affineSimIFS r t) (List.ofFn w))) := fun w ↦
    (Measure.isProbabilityMeasure_map_iff (hcont w).measurable.aemeasurable).mpr inferInstance
  have hlam1 : ∑ w : Fin n → ι, ∏ j : Fin n, p (w j) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (i : ι) ↦ p i)]; simp [hp1]
  have hsum_w : ∀ w : Fin n → ι, Summable fun k : ℤ ↦ Real.negMulLog
      ((μ.map (wordMap (affineSimIFS r t) (List.ofFn w))).real (dyadicInterval m k)) := fun w ↦
    let ⟨_, _, _, hsp⟩ := exists_Icc_compl_eq_zero_map_wordMap (r := r) (t := t) (List.ofFn w) hsupp
    summable_dyadicEntropy_of_compl_eq_zero hsp m
  conv_rhs => rw [eq_sum_fin_wordMap_of_eq_sum_map hp0 hμ n]
  exact (dyadicEntropy_convex_combo_summable (fun w ↦ Finset.prod_nonneg fun j _ ↦ hp0 (w j))
    hlam1 hsum_w).1

/-- Cylinder entropy lower bound for `Dynamics.bernoulliSelfSimilarMeasure`. -/
theorem sum_mul_dyadicEntropy_cylinder_le_bernoulli {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r t p : ι → ℝ} (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (m n : ℕ) :
    ∑ w : Fin n → ι, (∏ j : Fin n, p (w j)) *
        dyadicEntropy ((bernoulliSelfSimilarMeasure r t p).map
          (wordMap (affineSimIFS r t) (List.ofFn w))) m ≤
      dyadicEntropy (bernoulliSelfSimilarMeasure r t p) m := by
  have _ := isProbabilityMeasure_bernoulliSelfSimilarMeasure_local (t := t) hr0 hr1 hp0 hp1
  obtain ⟨_, _, _, hsupp⟩ := exists_Icc_compl_eq_zero_bernoulliSelfSimilarMeasure (p := p) hr0 hr1
  exact sum_mul_dyadicEntropy_cylinder_le hp0 hp1
    (bernoulliSelfSimilarMeasure_eq_sum_map_abs hr0 hr1 hp0 hp1) hsupp m n

private lemma wordProd_ofFn_eq {ι : Type*} {r : ι → ℝ} {n : ℕ} (w : Fin n → ι) :
    wordProd r (List.ofFn w) = ∏ j : Fin n, r (w j) := by
  induction n with
  | zero => simp [List.ofFn_zero]
  | succ n ih => rw [List.ofFn_succ, wordProd_cons, Fin.prod_univ_succ, ih (fun j ↦ w j.succ)]

/-- **Hochman's scaled cylinder entropy lower bound**: if each depth-$n$ cylinder word $w$ satisfies
$2^{-m} \le |r_w| \cdot 2^{-\ell(w)}$, then $\sum_w p_w H_{\ell(w)}(\mu) - \log 2 \le H_m(\mu)$. -/
theorem sum_mul_dyadicEntropy_scale_sub_log_two_le {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r t p : ι → ℝ} (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {m n : ℕ} (ℓ : (Fin n → ι) → ℕ)
    (hle : ∀ w : Fin n → ι, (2 : ℝ)⁻¹ ^ m ≤ |∏ j : Fin n, r (w j)| * (2 : ℝ)⁻¹ ^ (ℓ w)) :
    (∑ w : Fin n → ι, (∏ j : Fin n, p (w j)) *
        dyadicEntropy (bernoulliSelfSimilarMeasure r t p) (ℓ w)) - Real.log 2 ≤
      dyadicEntropy (bernoulliSelfSimilarMeasure r t p) m := by
  let μ := bernoulliSelfSimilarMeasure r t p
  have _ := isProbabilityMeasure_bernoulliSelfSimilarMeasure_local (t := t) hr0 hr1 hp0 hp1
  obtain ⟨_, _, _, hsupp⟩ := exists_Icc_compl_eq_zero_bernoulliSelfSimilarMeasure (p := p) hr0 hr1
  have hlam1 : ∑ w : Fin n → ι, ∏ j : Fin n, p (w j) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (i : ι) ↦ p i)]; simp [hp1]
  have hscale : ∀ w : Fin n → ι, dyadicEntropy μ (ℓ w) - Real.log 2 ≤
      dyadicEntropy (μ.map (wordMap (affineSimIFS r t) (List.ofFn w))) m := fun w ↦ by
    have hmap_eq : wordMap (affineSimIFS r t) (List.ofFn w) =
        fun x ↦ wordProd r (List.ofFn w) * x + wordMap (affineSimIFS r t) (List.ofFn w) 0 :=
      funext fun x ↦ wordMap_affineSimIFS r t (List.ofFn w) x
    have ha_ne : wordProd r (List.ofFn w) ≠ 0 := by
      rw [wordProd_ofFn_eq w]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ abs_pos.mp (hr0 (w j))
    obtain ⟨_, _, _, hsp⟩ := exists_Icc_compl_eq_zero_map_wordMap (r := r) (t :=
      t) (List.ofFn w) hsupp
    rw [hmap_eq]
    exact (le_dyadicEntropy_map_affine μ ha_ne (wordProd_ofFn_eq w ▸ hle w)
      (by simpa only [← hmap_eq] using summable_dyadicEntropy_of_compl_eq_zero hsp m)).2
  refine le_trans ?_ (sum_mul_dyadicEntropy_cylinder_le_bernoulli hr0 hr1 hp0 hp1 m n)
  rw [show (∑ w : Fin n → ι, (∏ j : Fin n, p (w j)) * dyadicEntropy μ (ℓ w)) - Real.log 2 =
      ∑ w : Fin n → ι, (∏ j : Fin n, p (w j)) * (dyadicEntropy μ (ℓ w) - Real.log 2) by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hlam1, one_mul]]
  exact Finset.sum_le_sum fun w _ ↦
    mul_le_mul_of_nonneg_left (hscale w) (Finset.prod_nonneg fun j _ ↦ hp0 (w j))

/-- Multiscale average entropy decomposition combined with self-similar cylinder
disintegration. -/
theorem selfSimilar_multiscale_cylinder_avg_bound {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r t p : ι → ℝ} (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {N k n : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    (ℓ : (Fin n → ι) → ℕ)
    (hle : ∀ w : Fin n → ι, (2 : ℝ)⁻¹ ^ N ≤ |∏ j : Fin n, r (w j)| * (2 : ℝ)⁻¹ ^ (ℓ w)) :
    (∑ w : Fin n → ι, (∏ j : Fin n, p (w j)) *
        dyadicEntropy (bernoulliSelfSimilarMeasure r t p) (ℓ w) - Real.log 2 -
        dyadicEntropy (bernoulliSelfSimilarMeasure r t p) 0) / ((N : ℝ) * Real.log 2) ≤
      (∑ i ∈ Finset.range N,
          normalizedDyadicCondEntropy (bernoulliSelfSimilarMeasure r t p) i k) / (N : ℝ) +
        ((k : ℝ) - 1) / (2 * (N : ℝ)) := by
  let μ := bernoulliSelfSimilarMeasure r t p
  have _ := isProbabilityMeasure_bernoulliSelfSimilarMeasure_local (t := t) hr0 hr1 hp0 hp1
  have hden : 0 < (N : ℝ) * Real.log 2 := mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos one_lt_two)
  have hcyl := div_le_div_of_nonneg_right (sub_le_sub_right
    (sum_mul_dyadicEntropy_scale_sub_log_two_le (t := t) hr0 hr1 hp0 hp1 ℓ hle)
    (dyadicEntropy μ 0)) hden.le
  linarith [(abs_le.mp (abs_normalizedDyadicEntropy_sub_avg_condEntropy_le μ hN hk)).2]

end PaperLib.Dynamics.AvilaHochmanCore

end
