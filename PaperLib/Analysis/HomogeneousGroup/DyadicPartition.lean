module

public import PaperLib.Analysis.HomogeneousGroup.RocklandSpectral

/-!
# General Dyadic Spectral Partitions and Finite-Overlap PVM Orthogonality

General dyadic spectral partitions of unity (`IsDyadicPartition`) adapted to homogeneous Rockland
degree $\nu > 0$, canonical `dyadicBump` witness, missing-degree unscaled counterexamples,
finite-overlap stride estimates, closed dyadic projection-valued-measure orthogonality bounds, and
cross-overlap finite-band symbol expansions.

## Main declarations

- `HomogeneousGroup.IsDyadicPartition`, `HomogeneousGroup.isDyadicPartition_def`,
  `HomogeneousGroup.isDyadicPartition_iff`, `HomogeneousGroup.isDyadicPartition_dyadicBump`,
  `HomogeneousGroup.dyadicPartitionSymbol`, `HomogeneousGroup.dyadicPartitionSymbol_def`,
  `HomogeneousGroup.dyadicPartitionSymbol_apply`, `HomogeneousGroup.not_isDyadicPartition_zero`,
  `HomogeneousGroup.not_isDyadicPartition_nonpos_left`,
  `HomogeneousGroup.tsum_dyadicBump_two_unscaled_eq_two`,
  `HomogeneousGroup.tsum_dyadicBump_two_unscaled_ne_one`: general continuous compactly supported
  dyadic partition of unity predicate, canonical witness, and unscaled/degenerate counterexamples.
- `HomogeneousGroup.dyadicOverlapStride`, `HomogeneousGroup.dyadicOverlapStride_def`,
  `HomogeneousGroup.dyadicOverlapStride_pos`, `HomogeneousGroup.dyadicClosedInterval`,
  `HomogeneousGroup.dyadicClosedInterval_def`, `HomogeneousGroup.mem_dyadicClosedInterval`,
  `HomogeneousGroup.measurableSet_dyadicClosedInterval`,
  `HomogeneousGroup.dyadic_dilate_eq_zero_of_notMem_dyadicClosedInterval`,
  `HomogeneousGroup.tsum_diag_dyadicClosedInterval_le`,
  `HomogeneousGroup.sum_norm_sq_dyadicClosedProj_le`,
  `HomogeneousGroup.tsum_hilbertSchmidtNorm_sq_comp_dyadicClosedInterval_le`,
  `HomogeneousGroup.proj_dyadicClosedInterval_comp_integral`,
  `HomogeneousGroup.integral_comp_proj_dyadicClosedInterval`: finite-overlap stride, containment,
  and closed-interval PVM square-function orthogonality.
- `HomogeneousGroup.dyadicCrossOverlap`, `HomogeneousGroup.dyadicCrossOverlap_def`,
  `HomogeneousGroup.dyadicCrossOverlap_pos`,
  `HomogeneousGroup.dyadic_mul_eq_zero_of_dyadicCrossOverlap_le`,
  `HomogeneousGroup.dyadic_eq_sum_Icc_mul_partition`,
  `HomogeneousGroup.dyadicPartitionSymbol_eq_sum_Icc_mul`: cross-overlap disjointness and
  finite-band symbol truncation identities.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open ContinuousLinearMap (adjoint adjoint_comp)
open TauCeti (ProjValMeasure BoundedBorelFunction)
open scoped ENNReal NNReal Topology

namespace HomogeneousGroup

/-! ### General Dyadic Partitions of Unity (`IsDyadicPartition`) -/

section GeneralDyadicPartition

/-- A continuous nonnegative function $\eta : \mathbb{R} \to \mathbb{R}$ supported in
$[c, d] \subset (0, \infty)$ is a **dyadic spectral partition of unity** of degree $\nu > 0$ if
$\sum_{j \in \mathbb{Z}} \eta(2^{-(j+1)\nu} t) = 1$ for all $t > 0$. -/
def IsDyadicPartition (ν c d : ℝ) (η : ℝ → ℝ) : Prop :=
  0 < ν ∧ 0 < c ∧ c < d ∧ Continuous η ∧ (∀ t : ℝ, 0 ≤ η t) ∧
    (∀ t : ℝ, t ∉ Set.Icc c d → η t = 0) ∧
    ∀ t : ℝ, 0 < t → ∑' j : ℤ, η ((2 : ℝ) ^ (-((j : ℝ) + 1) * ν) * t) = 1

/-- Definitional unfolding of `HomogeneousGroup.IsDyadicPartition`. -/
theorem isDyadicPartition_def (ν c d : ℝ) (η : ℝ → ℝ) :
    IsDyadicPartition ν c d η =
      (0 < ν ∧ 0 < c ∧ c < d ∧ Continuous η ∧ (∀ t : ℝ, 0 ≤ η t) ∧
        (∀ t : ℝ, t ∉ Set.Icc c d → η t = 0) ∧
        ∀ t : ℝ, 0 < t → ∑' j : ℤ, η ((2 : ℝ) ^ (-((j : ℝ) + 1) * ν) * t) = 1) := rfl

/-- Characterization of `HomogeneousGroup.IsDyadicPartition`. -/
@[simp, grind =]
theorem isDyadicPartition_iff (ν c d : ℝ) (η : ℝ → ℝ) :
    IsDyadicPartition ν c d η ↔
      0 < ν ∧ 0 < c ∧ c < d ∧ Continuous η ∧ (∀ t : ℝ, 0 ≤ η t) ∧
        (∀ t : ℝ, t ∉ Set.Icc c d → η t = 0) ∧
        ∀ t : ℝ, 0 < t → ∑' j : ℤ, η ((2 : ℝ) ^ (-((j : ℝ) + 1) * ν) * t) = 1 := Iff.rfl

namespace IsDyadicPartition

variable {ν c d : ℝ} {η : ℝ → ℝ}

/-- Positivity of the homogeneous degree $\nu$. -/
theorem nu_pos (hη : IsDyadicPartition ν c d η) : 0 < ν := hη.1

/-- Positivity of the lower support endpoint $c$. -/
theorem c_pos (hη : IsDyadicPartition ν c d η) : 0 < c := hη.2.1

/-- Strict ordering $c < d$ of the support endpoints. -/
theorem c_lt_d (hη : IsDyadicPartition ν c d η) : c < d := hη.2.2.1

/-- Continuity of a dyadic partition function $\eta$. -/
theorem continuous (hη : IsDyadicPartition ν c d η) : Continuous η := hη.2.2.2.1

/-- Pointwise nonnegativity of a dyadic partition function $\eta$. -/
theorem nonneg (hη : IsDyadicPartition ν c d η) (t : ℝ) : 0 ≤ η t := hη.2.2.2.2.1 t

/-- Vanishing of $\eta$ outside $[c, d]$. -/
theorem eq_zero_of_notMem (hη : IsDyadicPartition ν c d η) {t : ℝ} (ht : t ∉ Set.Icc c d) :
    η t = 0 := hη.2.2.2.2.2.1 t ht

/-- Partition-of-unity sum identity for $t > 0$. -/
theorem tsum_eq_one (hη : IsDyadicPartition ν c d η) {t : ℝ} (ht : 0 < t) :
    ∑' j : ℤ, η ((2 : ℝ) ^ (-((j : ℝ) + 1) * ν) * t) = 1 := hη.2.2.2.2.2.2 t ht

/-- Containment of the topological support of $\eta$ inside $[c, d]$. -/
theorem tsupport_subset (hη : IsDyadicPartition ν c d η) : tsupport η ⊆ Set.Icc c d :=
  closure_minimal (fun _ ht ↦ by_contra fun hnot ↦ ht (hη.eq_zero_of_notMem hnot)) isClosed_Icc

/-- Containment of the topological support of $\eta$ inside $(0, \infty)$. -/
theorem tsupport_subset_Ioi (hη : IsDyadicPartition ν c d η) : tsupport η ⊆ Set.Ioi (0 : ℝ) :=
  hη.tsupport_subset.trans fun _ ht ↦ hη.c_pos.trans_le ht.1

/-- Compact support of a dyadic partition function $\eta$. -/
theorem hasCompactSupport (hη : IsDyadicPartition ν c d η) : HasCompactSupport η :=
  isCompact_Icc.of_isClosed_subset isClosed_closure hη.tsupport_subset

/-- Finite support in the dyadic scale index $j \in \mathbb{Z}$ for every $t \in \mathbb{R}$. -/
theorem exists_finset_support_dilate (hη : IsDyadicPartition ν c d η) (t : ℝ) :
    ∃ F : Finset ℤ, ∀ j : ℤ, j ∉ F → η ((2 : ℝ) ^ (-((j : ℝ) + 1) * ν) * t) = 0 := by
  by_cases ht : 0 < t
  · have hden : 0 < ν * Real.log 2 := mul_pos hη.nu_pos (Real.log_pos one_lt_two)
    refine ⟨Finset.Icc ⌊-Real.log (d / t) / (ν * Real.log 2) - 1⌋
        ⌈-Real.log (c / t) / (ν * Real.log 2) - 1⌉, fun j hj ↦ ?_⟩
    refine hη.eq_zero_of_notMem fun hmem ↦ hj (Finset.mem_Icc.mpr ?_)
    have hl1 := (Real.log_le_log (div_pos hη.c_pos ht) ((div_le_iff₀ ht).mpr hmem.1)).trans_eq
      (Real.log_rpow zero_lt_two _)
    have hl2 := (Real.log_rpow zero_lt_two _).symm.trans_le
      (Real.log_le_log (Real.rpow_pos_of_pos zero_lt_two _) ((le_div_iff₀ ht).mpr hmem.2))
    rw [show -((j : ℝ) + 1) * ν * Real.log 2 = -((j : ℝ) + 1) * (ν * Real.log 2) by ring,
      neg_mul] at hl1 hl2
    have hle1 : -Real.log (d / t) / (ν * Real.log 2) - 1 ≤ (j : ℝ) := by
      have : -Real.log (d / t) / (ν * Real.log 2) ≤ (j : ℝ) + 1 :=
        (div_le_iff₀ hden).mpr (by linarith)
      linarith
    have hle2 : (j : ℝ) ≤ -Real.log (c / t) / (ν * Real.log 2) - 1 := by
      have : (j : ℝ) + 1 ≤ -Real.log (c / t) / (ν * Real.log 2) :=
        (le_div_iff₀ hden).mpr (by linarith)
      linarith
    exact ⟨Int.floor_le_iff.mpr (by linarith),
      by exact_mod_cast hle2.trans (Int.le_ceil _)⟩
  · refine ⟨∅, fun j _ ↦ hη.eq_zero_of_notMem fun hmem ↦ ?_⟩
    have hle : (2 : ℝ) ^ (-((j : ℝ) + 1) * ν) * t ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg zero_le_two _) (not_lt.mp ht)
    linarith [hη.c_pos, hmem.1, hle]

/-- Summability over $j \in \mathbb{Z}$ of dilated partition values at any $t \in \mathbb{R}$. -/
theorem summable_dilate (hη : IsDyadicPartition ν c d η) (t : ℝ) :
    Summable (fun j : ℤ ↦ η ((2 : ℝ) ^ (-((j : ℝ) + 1) * ν) * t)) := by
  obtain ⟨F, hF⟩ := hη.exists_finset_support_dilate t
  exact summable_of_ne_finset_zero hF

/-- Any finite sum of dilated partition values is bounded above by $1$. -/
theorem sum_le_one (hη : IsDyadicPartition ν c d η) (F : Finset ℤ) (t : ℝ) :
    ∑ j ∈ F, η ((2 : ℝ) ^ (-((j : ℝ) + 1) * ν) * t) ≤ 1 := by
  by_cases ht : 0 < t
  · exact ((hη.summable_dilate t).sum_le_tsum F fun _ _ ↦ hη.nonneg _).trans_eq
      (hη.tsum_eq_one ht)
  · have hzero : ∀ j : ℤ, η ((2 : ℝ) ^ (-((j : ℝ) + 1) * ν) * t) = 0 := fun j ↦
      hη.eq_zero_of_notMem fun hmem ↦ by
        have hle : (2 : ℝ) ^ (-((j : ℝ) + 1) * ν) * t ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg zero_le_two _) (not_lt.mp ht)
        linarith [hη.c_pos, hmem.1, hle]
    rw [Finset.sum_eq_zero fun j _ ↦ hzero j]
    norm_num

/-- Pointwise upper bound $\eta(t) \le 1$. -/
theorem le_one (hη : IsDyadicPartition ν c d η) (t : ℝ) : η t ≤ 1 := by
  simpa using hη.sum_le_one {(-1 : ℤ)} t

/-- Symmetric partial sums $\sum_{|j| \le N} \eta(2^{-(j+1)\nu} t)$ equal $1$ for large $N$
when $t > 0$. -/
theorem exists_sum_Icc_eq_one (hη : IsDyadicPartition ν c d η) {t : ℝ} (ht : 0 < t) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), η ((2 : ℝ) ^ (-((j : ℝ) + 1) * ν) * t) = 1 := by
  obtain ⟨F, hF⟩ := hη.exists_finset_support_dilate t
  refine ⟨F.sup Int.natAbs, fun N hN ↦ ?_⟩
  refine (tsum_eq_sum (L := .unconditional ℤ) (s := Finset.Icc (-(N : ℤ)) (N : ℤ))
    fun j hj ↦ hF j fun hjF ↦ hj (Finset.mem_Icc.mpr ?_)).symm.trans (hη.tsum_eq_one ht)
  have hab : (j.natAbs : ℤ) ≤ N := by
    exact_mod_cast (Finset.le_sup (f := Int.natAbs) hjF).trans hN
  have h1 : -((j.natAbs : ℤ)) ≤ j := neg_le.mp (by omega)
  have h2 : j ≤ (j.natAbs : ℤ) := Int.le_natAbs
  omega

end IsDyadicPartition

/-- The canonical smooth dyadic bump `dyadicBump ν` satisfies `IsDyadicPartition` on
$[2^{-\nu}, 2^\nu]$ for every $\nu > 0$. -/
theorem isDyadicPartition_dyadicBump {ν : ℝ} (hν : 0 < ν) :
    IsDyadicPartition ν ((2 : ℝ) ^ (-ν)) ((2 : ℝ) ^ ν) (dyadicBump ν) := by
  refine ⟨hν, Real.rpow_pos_of_pos zero_lt_two _,
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith),
    (contDiff_dyadicBump hν).continuous, dyadicBump_nonneg ν,
    fun t ht ↦ dyadicBump_eq_zero_of_notMem_Ioo hν (fun h ↦ ht (Set.Ioo_subset_Icc_self h)),
    fun t ht ↦ ?_⟩
  let e : ℤ ≃ ℤ :=
    { toFun := fun j ↦ -(j + 1), invFun := fun m ↦ -(m + 1),
      left_inv := fun j ↦ by ring, right_inv := fun m ↦ by ring }
  rw [show (fun j : ℤ ↦ dyadicBump ν ((2 : ℝ) ^ (-((j : ℝ) + 1) * ν) * t)) =
      fun j : ℤ ↦ dyadicBump ν ((2 : ℝ) ^ ((e j : ℝ) * ν) * t) by ext j; simp [e],
    e.tsum_eq (fun m : ℤ ↦ dyadicBump ν ((2 : ℝ) ^ ((m : ℝ) * ν) * t))]
  exact tsum_dyadicBump_eq_one hν ht

/-- Bounded Borel symbol $t \mapsto \eta(2^{-(j+1)\nu} t)$ associated to a compactly supported
continuous function $\eta$ at dyadic index $j \in \mathbb{Z}$. -/
noncomputable def dyadicPartitionSymbol (ν : ℝ) (η : ℝ → ℝ) (hcont : Continuous η)
    (hsupp : HasCompactSupport η) (j : ℤ) : BoundedBorelFunction ℝ :=
  dilateSymbol ((2 : ℝ) ^ (-((j : ℝ) + 1) * ν))
    (boundedBorelOfCompactContinuous η hcont hsupp)

/-- Definitional unfolding of `HomogeneousGroup.dyadicPartitionSymbol`. -/
theorem dyadicPartitionSymbol_def (ν : ℝ) (η : ℝ → ℝ) (hcont : Continuous η)
    (hsupp : HasCompactSupport η) (j : ℤ) :
    dyadicPartitionSymbol ν η hcont hsupp j =
      dilateSymbol ((2 : ℝ) ^ (-((j : ℝ) + 1) * ν))
        (boundedBorelOfCompactContinuous η hcont hsupp) := rfl

/-- Pointwise evaluation of `HomogeneousGroup.dyadicPartitionSymbol`. -/
@[simp, grind =]
theorem dyadicPartitionSymbol_apply (ν : ℝ) (η : ℝ → ℝ) (hcont : Continuous η)
    (hsupp : HasCompactSupport η) (j : ℤ) (t : ℝ) :
    dyadicPartitionSymbol ν η hcont hsupp j t =
      (η ((2 : ℝ) ^ (-((j : ℝ) + 1) * ν) * t) : ℂ) := by
  simp [dyadicPartitionSymbol_def]

/-- Negative witness: the zero function is not a dyadic partition of unity. -/
theorem not_isDyadicPartition_zero : ¬ IsDyadicPartition 1 1 2 0 := fun h ↦ by
  have h1 := h.tsum_eq_one zero_lt_one; simp at h1

/-- Negative witness: nonpositive left support endpoint violates `IsDyadicPartition`. -/
theorem not_isDyadicPartition_nonpos_left :
    ¬ IsDyadicPartition 1 (-1) 2 (dyadicBump 1) := fun h ↦ by linarith [h.c_pos]

private theorem dyadicBump_two_eval {m : ℤ} (hm : m ∈ ({-1, 0, 1} : Finset ℤ)) :
    dyadicBump 2 ((2 : ℝ) ^ (m : ℝ)) = if m = 0 then 1 else 1 / 2 := by
  have hpos : 0 < (2 : ℝ) ^ (m : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
  simp only [dyadicBump_def, hpos, ↓reduceIte]
  set b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [show Real.log ((2 : ℝ) ^ (m : ℝ)) / (2 * Real.log 2) = (m : ℝ) / 2 by
    rw [Real.log_rpow zero_lt_two]; field_simp]
  have hb1 : ∀ x : ℝ, |x| ≤ 1 / 2 → b x = 1 := fun x hx ↦
    b.one_of_mem_closedBall (by simpa [b, Real.norm_eq_abs] using hx)
  have hb0 : ∀ x : ℝ, 1 ≤ |x| → b x = 0 := fun x hx ↦ by
    by_contra hne
    have hmem : x ∈ Metric.ball (0 : ℝ) 1 := by simpa [b, ← b.support_eq] using hne
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem; linarith
  have hhalf : (∑' j : ℤ, b ((1 : ℝ) / 2 - (j : ℝ))) = 2 := by
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℤ)) fun j hj ↦ hb0 _ ?_]
    · rw [Finset.sum_pair (by decide), hb1 _ (by norm_num), hb1 _ (by norm_num)]; norm_num
    · have hj0 : j ≠ 0 := fun h ↦ by subst h; simp at hj
      have hj1 : j ≠ 1 := fun h ↦ by subst h; simp at hj
      rcases lt_or_gt_of_ne hj0 with _ | _
      · have : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
        rw [abs_of_nonneg (by linarith)]; linarith
      · have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 2 ≤ j)
        rw [abs_of_neg (by linarith)]; linarith
  rcases Finset.mem_insert.mp hm with rfl | hm'
  · have hden : (∑' j : ℤ, b ((-1 : ℝ) / 2 - (j : ℝ))) = 2 := by
      rw [← (Equiv.subRight (1 : ℤ)).tsum_eq (fun j ↦ b ((-1 : ℝ) / 2 - (j : ℝ)))]
      simpa only [Equiv.subRight_apply, Int.cast_sub, Int.cast_one, sub_sub_sub_cancel_right]
        using (tsum_congr fun j : ℤ ↦ by congr 1; ring).trans hhalf
    have hnum : b ((-1 : ℝ) / 2) = 1 := hb1 _ (by norm_num)
    push_cast at hnum hden ⊢; rw [hnum, hden]
  · rcases Finset.mem_insert.mp hm' with rfl | hm''
    · have hden : (∑' j : ℤ, b (0 - (j : ℝ))) = 1 := by
        rw [tsum_eq_single (0 : ℤ) fun j hj ↦ hb0 _ ?_]
        · simpa using hb1 0 (by norm_num)
        · have h1 : (1 : ℝ) ≤ |-(j : ℝ)| := by rw [abs_neg]; exact_mod_cast Int.one_le_abs hj
          simpa using h1
      have hnum : b 0 = 1 := hb1 0 (by norm_num)
      simp only [Int.cast_zero, zero_div, ↓reduceIte] at hnum hden ⊢; rw [hnum, hden, div_one]
    · obtain rfl := Finset.mem_singleton.mp hm''
      have hnum : b ((1 : ℝ) / 2) = 1 := hb1 _ (by norm_num)
      push_cast at hnum hhalf ⊢; rw [hnum, hhalf]

/-- Exact value $2$ of the unscaled dyadic sum for $\nu = 2$ at $t = 1$, witnessing the necessity
of the homogeneous degree factor $\nu$ in `IsDyadicPartition`. -/
theorem tsum_dyadicBump_two_unscaled_eq_two :
    ∑' j : ℤ, dyadicBump 2 ((2 : ℝ) ^ (-((j : ℝ) + 1)) * 1) = 2 := by
  let e : ℤ ≃ ℤ :=
    { toFun := fun j ↦ -(j + 1), invFun := fun m ↦ -(m + 1),
      left_inv := fun j ↦ by ring, right_inv := fun m ↦ by ring }
  rw [show (fun j : ℤ ↦ dyadicBump 2 ((2 : ℝ) ^ (-((j : ℝ) + 1)) * 1)) =
      fun j : ℤ ↦ dyadicBump 2 ((2 : ℝ) ^ (e j : ℝ)) by ext j; simp [e],
    e.tsum_eq (fun m : ℤ ↦ dyadicBump 2 ((2 : ℝ) ^ (m : ℝ)))]
  rw [tsum_eq_sum (s := ({-1, 0, 1} : Finset ℤ)) fun m hm ↦ ?_]
  · rw [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
      Finset.sum_pair (by decide : (0 : ℤ) ≠ 1),
      dyadicBump_two_eval (by decide), dyadicBump_two_eval (by decide),
      dyadicBump_two_eval (by decide)]
    norm_num
  · refine dyadicBump_eq_zero_of_notMem_Ioo (by norm_num) fun hmem ↦ ?_
    have h0 : m ≠ 0 := fun h ↦ hm (by simp [h])
    have h1 : m ≠ -1 := fun h ↦ hm (by simp [h])
    have h2 : m ≠ 1 := fun h ↦ hm (by simp [h])
    rcases lt_or_gt_of_ne h0 with _ | _
    · have : (m : ℝ) ≤ -2 := by exact_mod_cast (by omega : m ≤ -2)
      linarith [hmem.1, Real.rpow_le_rpow_of_exponent_le one_le_two this]
    · have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
      linarith [hmem.2, Real.rpow_le_rpow_of_exponent_le one_le_two this]

/-- Missing $\nu$ witness: for $\nu = 2$ at $t = 1$, omitting $\nu$ from the dyadic exponent gives
$2 \neq 1$. -/
theorem tsum_dyadicBump_two_unscaled_ne_one :
    ∑' j : ℤ, dyadicBump 2 ((2 : ℝ) ^ (-((j : ℝ) + 1)) * 1) ≠ 1 := by
  rw [tsum_dyadicBump_two_unscaled_eq_two]; norm_num

end GeneralDyadicPartition

/-! ### Finite-Overlap Stride, Closed Dyadic PVM Orthogonality, and Cross-Overlap -/

section FiniteOverlapOrthogonality

/-- Stride $K = \lceil \log(d / c) / (\nu \log 2) \rceil_+ + 2$ guaranteeing disjointness of closed
dyadic spectral intervals $I_m$ and $I_{m'}$ whenever $m \equiv m' \pmod K$ and $m \neq m'$. -/
noncomputable def dyadicOverlapStride (ν c d : ℝ) : ℕ :=
  ⌈Real.log (d / c) / (ν * Real.log 2)⌉₊ + 2

/-- Definitional unfolding of `HomogeneousGroup.dyadicOverlapStride`. -/
theorem dyadicOverlapStride_def (ν c d : ℝ) :
    dyadicOverlapStride ν c d = ⌈Real.log (d / c) / (ν * Real.log 2)⌉₊ + 2 := rfl

/-- `dyadicOverlapStride` is strictly positive. -/
theorem dyadicOverlapStride_pos (ν c d : ℝ) : 0 < dyadicOverlapStride ν c d := by
  rw [dyadicOverlapStride_def]; omega

/-- Closed dyadic spectral interval $[c \cdot 2^{m\nu}, d \cdot 2^{(m+1)\nu}]$ of degree $\nu$. -/
noncomputable def dyadicClosedInterval (ν c d : ℝ) (m : ℤ) : Set ℝ :=
  Set.Icc (c * (2 : ℝ) ^ ((m : ℝ) * ν)) (d * (2 : ℝ) ^ (((m : ℝ) + 1) * ν))

/-- Definitional unfolding of `HomogeneousGroup.dyadicClosedInterval`. -/
theorem dyadicClosedInterval_def (ν c d : ℝ) (m : ℤ) :
    dyadicClosedInterval ν c d m =
      Set.Icc (c * (2 : ℝ) ^ ((m : ℝ) * ν)) (d * (2 : ℝ) ^ (((m : ℝ) + 1) * ν)) := rfl

/-- Membership characterization for `HomogeneousGroup.dyadicClosedInterval`. -/
@[simp, grind =]
theorem mem_dyadicClosedInterval (ν c d : ℝ) (m : ℤ) (t : ℝ) :
    t ∈ dyadicClosedInterval ν c d m ↔
      c * (2 : ℝ) ^ ((m : ℝ) * ν) ≤ t ∧ t ≤ d * (2 : ℝ) ^ (((m : ℝ) + 1) * ν) :=
  Set.mem_Icc

/-- Every closed dyadic spectral interval is Borel measurable. -/
theorem measurableSet_dyadicClosedInterval (ν c d : ℝ) (m : ℤ) :
    MeasurableSet (dyadicClosedInterval ν c d m) :=
  measurableSet_Icc

/-- **Containment lemma**: if $\eta$ vanishes outside $[c, d]$ ($c, d \ge 0$), $\nu > 0$,
$2^\ell \le s \le 2^{\ell+1}$, and $\lambda \notin I_{j - \ell}$, then
$\eta(2^{-(j+1)\nu} s^\nu \lambda) = 0$. -/
theorem dyadic_dilate_eq_zero_of_notMem_dyadicClosedInterval
    {ν c d : ℝ} (hν : 0 < ν) (hc : 0 ≤ c) (hd : 0 ≤ d) {η : ℝ → ℝ}
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc c d → η t = 0) {ℓ j : ℤ} {s t : ℝ}
    (hs1 : (2 : ℝ) ^ ℓ ≤ s) (hs2 : s ≤ (2 : ℝ) ^ (ℓ + 1))
    (ht : t ∉ dyadicClosedInterval ν c d (j - ℓ)) :
    η ((2 : ℝ) ^ (-((j : ℝ) + 1) * ν) * s ^ ν * t) = 0 := by
  refine hsupp _ fun hmem ↦ ht ?_
  have h2l_pos : 0 < (2 : ℝ) ^ ℓ := zpow_pos zero_lt_two ℓ
  have hs_pos : 0 < s := h2l_pos.trans_le hs1
  let a : ℝ := (2 : ℝ) ^ (-((j : ℝ) + 1) * ν) * s ^ ν
  have ha_pos : 0 < a :=
    mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos hs_pos ν)
  have hs_lo : (2 : ℝ) ^ ((ℓ : ℝ) * ν) ≤ s ^ ν := by
    rw [Real.rpow_mul zero_le_two, Real.rpow_intCast]
    exact Real.rpow_le_rpow h2l_pos.le hs1 hν.le
  have hs_hi : s ^ ν ≤ (2 : ℝ) ^ (((ℓ : ℝ) + 1) * ν) := by
    refine (Real.rpow_le_rpow hs_pos.le hs2 hν.le).trans_eq ?_
    rw [← Real.rpow_intCast (2 : ℝ) (ℓ + 1), ← Real.rpow_mul zero_le_two]; push_cast; rfl
  have hlo : (2 : ℝ) ^ (((j - ℓ : ℤ) : ℝ) * ν) * a ≤ 1 := by
    have hmul : (2 : ℝ) ^ (((j - ℓ : ℤ) : ℝ) * ν) * (2 : ℝ) ^ (-((j : ℝ) + 1) * ν) =
        (2 : ℝ) ^ (-(((ℓ : ℝ) + 1) * ν)) := by
      rw [← Real.rpow_add zero_lt_two]; congr 1; push_cast; ring
    rw [← mul_assoc, hmul]
    calc (2 : ℝ) ^ (-(((ℓ : ℝ) + 1) * ν)) * s ^ ν
      _ ≤ (2 : ℝ) ^ (-(((ℓ : ℝ) + 1) * ν)) * (2 : ℝ) ^ (((ℓ : ℝ) + 1) * ν) :=
          mul_le_mul_of_nonneg_left hs_hi (Real.rpow_nonneg zero_le_two _)
      _ = 1 := by rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]
  have hhi : 1 ≤ (2 : ℝ) ^ ((((j - ℓ : ℤ) : ℝ) + 1) * ν) * a := by
    have hmul : (2 : ℝ) ^ ((((j - ℓ : ℤ) : ℝ) + 1) * ν) * (2 : ℝ) ^ (-((j : ℝ) + 1) * ν) =
        (2 : ℝ) ^ (-((ℓ : ℝ) * ν)) := by rw [← Real.rpow_add zero_lt_two]; congr 1; push_cast; ring
    rw [← mul_assoc, hmul]
    calc (1 : ℝ) = (2 : ℝ) ^ (-((ℓ : ℝ) * ν)) * (2 : ℝ) ^ ((ℓ : ℝ) * ν) := by
          rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]
      _ ≤ (2 : ℝ) ^ (-((ℓ : ℝ) * ν)) * s ^ ν :=
          mul_le_mul_of_nonneg_left hs_lo (Real.rpow_nonneg zero_le_two _)
  refine ⟨le_of_mul_le_mul_left ?_ ha_pos, le_of_mul_le_mul_left ?_ ha_pos⟩
  · calc a * (c * (2 : ℝ) ^ (((j - ℓ : ℤ) : ℝ) * ν))
      _ = c * ((2 : ℝ) ^ (((j - ℓ : ℤ) : ℝ) * ν) * a) := by ring
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left hlo hc
      _ ≤ a * t := by simpa [a, mul_assoc, mul_one] using hmem.1
  · calc a * t ≤ d * 1 := by simpa [a, mul_assoc, mul_one] using hmem.2
      _ ≤ d * ((2 : ℝ) ^ ((((j - ℓ : ℤ) : ℝ) + 1) * ν) * a) := mul_le_mul_of_nonneg_left hhi hd
      _ = a * (d * (2 : ℝ) ^ ((((j - ℓ : ℤ) : ℝ) + 1) * ν)) := by ring

private theorem pairwise_disjoint_dyadicClosedInterval_mod {ν c d : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (hcd : c < d) (p : Fin (dyadicOverlapStride ν c d)) :
    Pairwise (Disjoint on fun m : ℤ ↦ if m % (dyadicOverlapStride ν c d : ℤ) = (p : ℤ) then
        dyadicClosedInterval ν c d m else ∅) := by
  let K : ℕ := dyadicOverlapStride ν c d
  have hK_pos : 0 < K := dyadicOverlapStride_pos ν c d
  have hlt : ∀ {m₁ m₂ : ℤ}, m₁ < m₂ → m₁ % (K : ℤ) = (p : ℤ) → m₂ % (K : ℤ) = (p : ℤ) →
      Disjoint (dyadicClosedInterval ν c d m₁) (dyadicClosedInterval ν c d m₂) := by
    intro m₁ m₂ hm h1 h2
    refine Set.disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
    obtain ⟨q, hq⟩ : (K : ℤ) ∣ m₂ - m₁ := Int.dvd_iff_emod_eq_zero.mpr (by
      rw [Int.sub_emod, h2, h1, sub_self, Int.zero_emod])
    have hq_pos : 0 < q := by nlinarith [show (0 : ℤ) < K by exact_mod_cast hK_pos]
    have hdiff : (K : ℝ) ≤ (m₂ : ℝ) - (m₁ : ℝ) := by
      exact_mod_cast (by nlinarith : (K : ℤ) ≤ m₂ - m₁)
    have hden : 0 < ν * Real.log 2 := mul_pos hν (Real.log_pos one_lt_two)
    have hK_real : (K : ℝ) = (⌈Real.log (d / c) / (ν * Real.log 2)⌉₊ : ℝ) + 2 := by
      simp [K, dyadicOverlapStride_def]
    have hceil : Real.log (d / c) / (ν * Real.log 2) < ((m₂ : ℝ) - (m₁ : ℝ) - 1) := by
      linarith [Nat.le_ceil (Real.log (d / c) / (ν * Real.log 2))]
    have hlog_lt : Real.log (d / c) < Real.log 2 * (((m₂ : ℝ) - (m₁ : ℝ) - 1) * ν) := by
      linarith [(div_lt_iff₀ hden).mp hceil]
    have hexp_lt : d / c < (2 : ℝ) ^ (((m₂ : ℝ) - (m₁ : ℝ) - 1) * ν) := by
      have h2 := Real.exp_lt_exp.mpr hlog_lt
      rwa [Real.exp_log (div_pos (hc.trans hcd) hc), ← Real.rpow_def_of_pos zero_lt_two] at h2
    have hpow_pos : 0 < (2 : ℝ) ^ (((m₁ : ℝ) + 1) * ν) := Real.rpow_pos_of_pos zero_lt_two _
    have hmul := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hexp_lt) hpow_pos
    have hexp : (2 : ℝ) ^ (((m₂ : ℝ) - (m₁ : ℝ) - 1) * ν) * (2 : ℝ) ^ (((m₁ : ℝ) + 1) * ν) =
        (2 : ℝ) ^ ((m₂ : ℝ) * ν) := by rw [← Real.rpow_add zero_lt_two]; congr 1; ring
    have hmul' : d * (2 : ℝ) ^ (((m₁ : ℝ) + 1) * ν) < c * (2 : ℝ) ^ ((m₂ : ℝ) * ν) := by
      calc d * (2 : ℝ) ^ (((m₁ : ℝ) + 1) * ν)
        _ < (2 : ℝ) ^ (((m₂ : ℝ) - (m₁ : ℝ) - 1) * ν) * c * (2 : ℝ) ^ (((m₁ : ℝ) + 1) * ν) :=
            hmul
        _ = c * ((2 : ℝ) ^ (((m₂ : ℝ) - (m₁ : ℝ) - 1) * ν) *
              (2 : ℝ) ^ (((m₁ : ℝ) + 1) * ν)) := by ring
        _ = c * (2 : ℝ) ^ ((m₂ : ℝ) * ν) := by rw [hexp]
    linarith [ht₁.2, ht₂.1, hmul']
  intro m₁ m₂ hne; dsimp only [Function.onFun]; split_ifs with h1 h2
  · rcases lt_or_gt_of_ne hne with h | h
    · exact hlt h h1 h2
    · exact (hlt h h2 h1).symm
  all_goals simp

section SingleHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Orthogonal square-function diagonal bound for closed dyadic spectral intervals:
$\sum_{m \in \mathbb{Z}} \langle w, E(I_m) w \rangle \le K \|w\|^2$, where
$K = \mathrm{dyadicOverlapStride}\ \nu\ c\ d$. -/
theorem tsum_diag_dyadicClosedInterval_le (P : ProjValMeasure ℝ H) {ν c d : ℝ} (hν : 0 < ν)
    (hc : 0 < c) (hcd : c < d) (w : H) :
    ∑' m : ℤ, P.diag w (dyadicClosedInterval ν c d m) ≤
      (dyadicOverlapStride ν c d : ℝ≥0∞) * ‖w‖ₑ ^ 2 := by
  let K : ℕ := dyadicOverlapStride ν c d
  have hK_pos : 0 < K := dyadicOverlapStride_pos ν c d
  have hp : ∀ p : Fin K, ∑' m : ℤ, P.diag w
      (if m % (K : ℤ) = (p : ℤ) then dyadicClosedInterval ν c d m else ∅) ≤ ‖w‖ₑ ^ 2 :=
    fun p ↦ by
      rw [← measure_iUnion (pairwise_disjoint_dyadicClosedInterval_mod hν hc hcd p) fun m ↦ by
        split_ifs <;> [exact measurableSet_dyadicClosedInterval ν c d m; exact .empty],
        ← P.diag_univ w]
      exact measure_mono (Set.subset_univ _)
  have hsplit : ∀ m : ℤ, P.diag w (dyadicClosedInterval ν c d m) =
      ∑ p : Fin K, P.diag w
        (if m % (K : ℤ) = (p : ℤ) then dyadicClosedInterval ν c d m else ∅) := fun m ↦ by
    have hnn : 0 ≤ m % (K : ℤ) := Int.emod_nonneg m (by exact_mod_cast hK_pos.ne')
    have hlt : (m % (K : ℤ)).toNat < K := by
      have := Int.emod_lt_of_pos m (by exact_mod_cast hK_pos : (0 : ℤ) < K); omega
    let p₀ : Fin K := ⟨(m % (K : ℤ)).toNat, hlt⟩
    rw [Finset.sum_eq_single p₀]
    · simp [p₀, Int.toNat_of_nonneg hnn]
    · intro p _ hne
      have hp_ne : m % (K : ℤ) ≠ (p : ℤ) := fun heq ↦ hne <| Fin.ext <| by
        have htoNat : ((m % (K : ℤ)).toNat : ℤ) = m % (K : ℤ) := Int.toNat_of_nonneg hnn
        dsimp only [p₀]; omega
      simp [hp_ne]
    · intro hp; exact (hp (Finset.mem_univ p₀)).elim
  simp_rw [hsplit]
  have hcomm :
      (∑' m : ℤ, ∑ p : Fin K, P.diag w
        (if m % (K : ℤ) = (p : ℤ) then dyadicClosedInterval ν c d m else ∅)) =
      ∑ p : Fin K, ∑' m : ℤ, P.diag w
        (if m % (K : ℤ) = (p : ℤ) then dyadicClosedInterval ν c d m else ∅) :=
    Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable
  rw [hcomm]
  exact (Finset.sum_le_sum fun p _ ↦ hp p).trans_eq (by simp [K])

/-- Finite-sum projection norm bound on closed dyadic intervals:
$\sum_{m \in F} \|E(I_m) w\|^2 \le K \|w\|^2$. -/
theorem sum_norm_sq_dyadicClosedProj_le (P : ProjValMeasure ℝ H) {ν c d : ℝ} (hν : 0 < ν)
    (hc : 0 < c) (hcd : c < d) (F : Finset ℤ) (w : H) :
    ∑ m ∈ F, ‖P.proj (dyadicClosedInterval ν c d m)
        (measurableSet_dyadicClosedInterval ν c d m) w‖ ^ 2 ≤
      (dyadicOverlapStride ν c d : ℝ) * ‖w‖ ^ 2 := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [fun m ↦ show ENNReal.ofReal (‖P.proj (dyadicClosedInterval ν c d m)
        (measurableSet_dyadicClosedInterval ν c d m) w‖ ^ 2) =
      P.diag w (dyadicClosedInterval ν c d m) by
    rw [P.norm_sq_proj_apply, ENNReal.ofReal_toReal (measure_ne_top _ _)]]
  exact (sum_le_tsum F).trans (tsum_diag_dyadicClosedInterval_le P hν hc hcd w)

/-- **Closed dyadic PVM orthogonality bound** for Hilbert–Schmidt operators:
$\sum_{m \in \mathbb{Z}} \|T \circ E(I_m)\|_{\mathrm{HS}}^2 \le K \|T\|_{\mathrm{HS}}^2$, where
$K = \mathrm{dyadicOverlapStride}\ \nu\ c\ d$. -/
theorem tsum_hilbertSchmidtNorm_sq_comp_dyadicClosedInterval_le (P : ProjValMeasure ℝ H)
    {ν c d : ℝ} (hν : 0 < ν) (hc : 0 < c) (hcd : c < d) {T : H →L[ℂ] H}
    (hT : T.IsHilbertSchmidt) :
    Summable (fun m : ℤ ↦ (T.comp (P.proj (dyadicClosedInterval ν c d m)
        (measurableSet_dyadicClosedInterval ν c d m))).hilbertSchmidtNorm ^ 2) ∧
    ∑' m : ℤ, (T.comp (P.proj (dyadicClosedInterval ν c d m)
        (measurableSet_dyadicClosedInterval ν c d m))).hilbertSchmidtNorm ^ 2 ≤
      (dyadicOverlapStride ν c d : ℝ) * T.hilbertSchmidtNorm ^ 2 := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ H
  let Pm (m : ℤ) := P.proj (dyadicClosedInterval ν c d m)
    (measurableSet_dyadicClosedInterval ν c d m)
  have hterm : ∀ m : ℤ, (T.comp (Pm m)).hilbertSchmidtEnergy b =
      ∑' i : ι, P.diag (adjoint T (b i)) (dyadicClosedInterval ν c d m) := fun m ↦ by
    rw [← ContinuousLinearMap.hilbertSchmidtEnergy_adjoint _ b b, adjoint_comp,
      (P.isSelfAdjoint_proj _ _).adjoint_eq, ContinuousLinearMap.hilbertSchmidtEnergy_def]
    exact tsum_congr fun i ↦ by
      rw [ContinuousLinearMap.comp_apply, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        P.norm_sq_proj_apply, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hfin : ∑' m : ℤ, ENNReal.ofReal ((T.comp (Pm m)).hilbertSchmidtNorm ^ 2) ≤
      ENNReal.ofReal ((dyadicOverlapStride ν c d : ℝ) * T.hilbertSchmidtNorm ^ 2) := by
    simp_rw [fun m ↦ ContinuousLinearMap.ofReal_sq_hilbertSchmidtNorm _ b
      ((hT.comp_right _).hilbertSchmidtEnergy_ne_top b), hterm]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ContinuousLinearMap.ofReal_sq_hilbertSchmidtNorm T b (hT.hilbertSchmidtEnergy_ne_top b),
      tsum_comm]
    exact (tsum_le_tsum fun i ↦ tsum_diag_dyadicClosedInterval_le P hν hc hcd _).trans_eq (by
      rw [ENNReal.tsum_mul_left, ← ContinuousLinearMap.hilbertSchmidtEnergy_def,
        ContinuousLinearMap.hilbertSchmidtEnergy_adjoint T b b])
  have hs : Summable (fun m : ℤ ↦ (T.comp (Pm m)).hilbertSchmidtNorm ^ 2) :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) fun s ↦ (ENNReal.ofReal_le_ofReal_iff
      (by positivity)).mp <| (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _).symm ▸
        (sum_le_tsum s).trans hfin
  exact ⟨hs, (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp <|
    (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs).symm ▸ hfin⟩

/-- Left PVM absorption for any symbol vanishing outside `dyadicClosedInterval ν c d m`. -/
theorem proj_dyadicClosedInterval_comp_integral (P : ProjValMeasure ℝ H) (ν c d : ℝ) (m : ℤ)
    {g : BoundedBorelFunction ℝ} (hg : ∀ t : ℝ, t ∉ dyadicClosedInterval ν c d m → g t = 0) :
    (P.proj (dyadicClosedInterval ν c d m)
        (measurableSet_dyadicClosedInterval ν c d m)).comp (P.integral g) = P.integral g := by
  rw [← P.integral_indicator (measurableSet_dyadicClosedInterval ν c d m),
    ← ContinuousLinearMap.mul_def, ← map_mul]
  congr 1; ext t; by_cases ht : t ∈ dyadicClosedInterval ν c d m <;> simp [ht, hg t]

/-- Right PVM absorption for any symbol vanishing outside `dyadicClosedInterval ν c d m`. -/
theorem integral_comp_proj_dyadicClosedInterval (P : ProjValMeasure ℝ H) (ν c d : ℝ) (m : ℤ)
    {g : BoundedBorelFunction ℝ} (hg : ∀ t : ℝ, t ∉ dyadicClosedInterval ν c d m → g t = 0) :
    (P.integral g).comp (P.proj (dyadicClosedInterval ν c d m)
        (measurableSet_dyadicClosedInterval ν c d m)) = P.integral g := by
  rw [← P.integral_indicator (measurableSet_dyadicClosedInterval ν c d m),
    ← ContinuousLinearMap.mul_def, ← map_mul, mul_comm, map_mul, ContinuousLinearMap.mul_def,
    P.integral_indicator]
  exact proj_dyadicClosedInterval_comp_integral P ν c d m hg

end SingleHilbert

/-- Cross-overlap radius $M = \lceil \max(\log(d_2 / c_1), \log(d_1 / c_2)) / (\nu \log 2) \rceil_+
+ 1$ beyond which two compactly supported dyadic functions on $[c_1, d_1]$ and $[c_2, d_2]$ have
disjoint dilated supports. -/
noncomputable def dyadicCrossOverlap (ν c₁ d₁ c₂ d₂ : ℝ) : ℕ :=
  ⌈max (Real.log (d₂ / c₁)) (Real.log (d₁ / c₂)) / (ν * Real.log 2)⌉₊ + 1

/-- Definitional unfolding of `HomogeneousGroup.dyadicCrossOverlap`. -/
theorem dyadicCrossOverlap_def (ν c₁ d₁ c₂ d₂ : ℝ) :
    dyadicCrossOverlap ν c₁ d₁ c₂ d₂ =
      ⌈max (Real.log (d₂ / c₁)) (Real.log (d₁ / c₂)) / (ν * Real.log 2)⌉₊ + 1 := rfl

/-- `dyadicCrossOverlap` is strictly positive. -/
theorem dyadicCrossOverlap_pos (ν c₁ d₁ c₂ d₂ : ℝ) : 0 < dyadicCrossOverlap ν c₁ d₁ c₂ d₂ := by
  rw [dyadicCrossOverlap_def]; omega

private theorem sub_le_log_div_of_dyadic_overlap {ν c d t : ℝ} {k j : ℤ}
    (hν : 0 < ν) (hc : 0 < c) (hd : 0 < d) (ht1 : c ≤ (2 : ℝ) ^ (-((k : ℝ) + 1) * ν) * t)
    (ht2 : (2 : ℝ) ^ (-((j : ℝ) + 1) * ν) * t ≤ d) :
    (k : ℝ) - (j : ℝ) ≤ Real.log (d / c) / (ν * Real.log 2) := by
  have hk_pos : 0 < (2 : ℝ) ^ (((k : ℝ) + 1) * ν) := Real.rpow_pos_of_pos zero_lt_two _
  have hj_pos : 0 < (2 : ℝ) ^ (((j : ℝ) + 1) * ν) := Real.rpow_pos_of_pos zero_lt_two _
  have h1 : c * (2 : ℝ) ^ (((k : ℝ) + 1) * ν) ≤ t := by
    have := mul_le_mul_of_nonneg_right ht1 hk_pos.le
    calc c * (2 : ℝ) ^ (((k : ℝ) + 1) * ν)
      _ ≤ t * ((2 : ℝ) ^ (-((k : ℝ) + 1) * ν) * (2 : ℝ) ^ (((k : ℝ) + 1) * ν)) := by linarith
      _ = t := by
          rw [← Real.rpow_add zero_lt_two,
            show -((k : ℝ) + 1) * ν + ((k : ℝ) + 1) * ν = 0 by ring, Real.rpow_zero, mul_one]
  have h2 : t ≤ d * (2 : ℝ) ^ (((j : ℝ) + 1) * ν) := by
    have := mul_le_mul_of_nonneg_right ht2 hj_pos.le
    calc t = t * ((2 : ℝ) ^ (-((j : ℝ) + 1) * ν) * (2 : ℝ) ^ (((j : ℝ) + 1) * ν)) := by
          rw [← Real.rpow_add zero_lt_two,
            show -((j : ℝ) + 1) * ν + ((j : ℝ) + 1) * ν = 0 by ring, Real.rpow_zero, mul_one]
      _ ≤ d * (2 : ℝ) ^ (((j : ℝ) + 1) * ν) := by linarith
  have hl := Real.log_le_log (mul_pos hc hk_pos) (h1.trans h2)
  rw [Real.log_mul hc.ne' hk_pos.ne', Real.log_mul hd.ne' hj_pos.ne',
    Real.log_rpow zero_lt_two, Real.log_rpow zero_lt_two] at hl
  rw [Real.log_div hd.ne' hc.ne', le_div_iff₀ (mul_pos hν (Real.log_pos one_lt_two))]; linarith

/-- Disjointness of dilated multipliers whenever $|k - j| \ge \mathrm{dyadicCrossOverlap}$. -/
theorem dyadic_mul_eq_zero_of_dyadicCrossOverlap_le
    {ν c₁ d₁ c₂ d₂ : ℝ} (hν : 0 < ν) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {φ ψ : ℝ → ℝ} (hφ : ∀ t : ℝ, t ∉ Set.Icc c₁ d₁ → φ t = 0)
    (hψ : ∀ t : ℝ, t ∉ Set.Icc c₂ d₂ → ψ t = 0)
    {k j : ℤ} (hkj : (dyadicCrossOverlap ν c₁ d₁ c₂ d₂ : ℤ) ≤ |k - j|) (t : ℝ) :
    φ ((2 : ℝ) ^ (-((k : ℝ) + 1) * ν) * t) * ψ ((2 : ℝ) ^ (-((j : ℝ) + 1) * ν) * t) = 0 := by
  by_contra hne
  have hm1 : (2 : ℝ) ^ (-((k : ℝ) + 1) * ν) * t ∈ Set.Icc c₁ d₁ :=
    by_contra fun hnot ↦ left_ne_zero_of_mul hne (hφ _ hnot)
  have hm2 : (2 : ℝ) ^ (-((j : ℝ) + 1) * ν) * t ∈ Set.Icc c₂ d₂ :=
    by_contra fun hnot ↦ right_ne_zero_of_mul hne (hψ _ hnot)
  have hk1 := sub_le_log_div_of_dyadic_overlap hν hc₁ (hc₂.trans_le (hm2.1.trans hm2.2)) hm1.1 hm2.2
  have hk2 := sub_le_log_div_of_dyadic_overlap hν hc₂ (hc₁.trans_le (hm1.1.trans hm1.2)) hm2.1 hm1.2
  have hden : 0 < ν * Real.log 2 := mul_pos hν (Real.log_pos one_lt_two)
  have hmax : |(k : ℝ) - (j : ℝ)| ≤
      max (Real.log (d₂ / c₁)) (Real.log (d₁ / c₂)) / (ν * Real.log 2) :=
    abs_le.mpr ⟨by
      have hright := div_le_div_of_nonneg_right (neg_le_neg (le_max_right (Real.log (d₂ / c₁))
        (Real.log (d₁ / c₂)))) hden.le
      simp_rw [neg_div] at hright
      linarith [hright, hk2],
      hk1.trans (div_le_div_of_nonneg_right (le_max_left _ _) hden.le)⟩
  have hlt_real : (dyadicCrossOverlap ν c₁ d₁ c₂ d₂ : ℝ) ≤ |(k : ℝ) - (j : ℝ)| := by
    exact_mod_cast hkj
  rw [dyadicCrossOverlap_def] at hlt_real; push_cast at hlt_real
  linarith [Nat.le_ceil (max (Real.log (d₂ / c₁)) (Real.log (d₁ / c₂)) / (ν * Real.log 2))]

/-- Finite-band expansion of a compactly supported dyadic multiplier against a dyadic partition of
unity: $\psi(2^{-(j+1)\nu} t) = \sum_{k = j - M}^{j + M} \psi(2^{-(j+1)\nu} t)
\varphi(2^{-(k+1)\nu} t)$ for all $j \in \mathbb{Z}$ and $t \in \mathbb{R}$. -/
theorem dyadic_eq_sum_Icc_mul_partition
    {ν c₁ d₁ c₂ d₂ : ℝ} {φ ψ : ℝ → ℝ} (hφ : IsDyadicPartition ν c₁ d₁ φ) (hc₂ : 0 < c₂)
    (hψ : ∀ t : ℝ, t ∉ Set.Icc c₂ d₂ → ψ t = 0) (j : ℤ) (t : ℝ) :
    let M : ℤ := dyadicCrossOverlap ν c₁ d₁ c₂ d₂
    ψ ((2 : ℝ) ^ (-((j : ℝ) + 1) * ν) * t) =
      ∑ k ∈ Finset.Icc (j - M) (j + M),
        ψ ((2 : ℝ) ^ (-((j : ℝ) + 1) * ν) * t) * φ ((2 : ℝ) ^ (-((k : ℝ) + 1) * ν) * t) := by
  intro M
  by_cases ht : 0 < t
  · conv_lhs =>
      rw [← mul_one (ψ ((2 : ℝ) ^ (-((j : ℝ) + 1) * ν) * t))]
      arg 2
      rw [← hφ.tsum_eq_one ht]
    rw [← (hφ.summable_dilate t).tsum_mul_left (ψ ((2 : ℝ) ^ (-((j : ℝ) + 1) * ν) * t))]
    refine tsum_eq_sum fun k hk ↦ ?_
    have hkj : (M : ℤ) ≤ |k - j| := by
      rw [Finset.mem_Icc] at hk
      rcases lt_or_ge k (j - M) with h1 | h2
      · rw [abs_of_neg (by omega)]; omega
      · have : j + M < k := by omega
        rw [abs_of_nonneg (by omega)]; omega
    rw [mul_comm, dyadic_mul_eq_zero_of_dyadicCrossOverlap_le hφ.nu_pos hφ.c_pos hc₂
      (fun _ ↦ hφ.eq_zero_of_notMem) hψ hkj t]
  · have hzero : ψ ((2 : ℝ) ^ (-((j : ℝ) + 1) * ν) * t) = 0 :=
      hψ _ fun hmem ↦ by
        have hle : (2 : ℝ) ^ (-((j : ℝ) + 1) * ν) * t ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg zero_le_two _) (not_lt.mp ht)
        linarith [hc₂, hmem.1, hle]
    rw [hzero]; simp

/-- Bounded Borel symbol version of `HomogeneousGroup.dyadic_eq_sum_Icc_mul_partition`. -/
theorem dyadicPartitionSymbol_eq_sum_Icc_mul
    {ν c₁ d₁ c₂ d₂ : ℝ} {φ ψ : ℝ → ℝ} (hφ : IsDyadicPartition ν c₁ d₁ φ) (hc₂ : 0 < c₂)
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ)
    (hψ : ∀ t : ℝ, t ∉ Set.Icc c₂ d₂ → ψ t = 0) (j : ℤ) :
    let M : ℤ := dyadicCrossOverlap ν c₁ d₁ c₂ d₂
    dyadicPartitionSymbol ν ψ hψ_cont hψ_supp j =
      ∑ k ∈ Finset.Icc (j - M) (j + M),
        dyadicPartitionSymbol ν ψ hψ_cont hψ_supp j *
          dyadicPartitionSymbol ν φ hφ.continuous hφ.hasCompactSupport k := by
  intro M; ext t
  have hsum : ∀ (F : Finset ℤ) (g : ℤ → BoundedBorelFunction ℝ),
      (∑ k ∈ F, g k) t = ∑ k ∈ F, g k t := fun F g ↦ by
    classical induction F using Finset.induction_on with
      | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum, dyadicPartitionSymbol_apply]
  have hpt := congrArg (fun r : ℝ ↦ (r : ℂ)) (dyadic_eq_sum_Icc_mul_partition hφ hc₂ hψ j t)
  push_cast at hpt
  refine hpt.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  simp [dyadicPartitionSymbol_apply]

end FiniteOverlapOrthogonality

end HomogeneousGroup
