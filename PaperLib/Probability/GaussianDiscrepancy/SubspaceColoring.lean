module

public import PaperLib.Probability.GaussianDiscrepancy.EllipsoidRounding
public import PaperLib.Probability.GaussianDiscrepancy.TranslatedProjection

/-!
# Iterated Axis-Parallel Subspace Coloring, Spencer's Theorem, and Vector Balancing

Building on `PaperLib.Probability.GaussianDiscrepancy.TranslatedProjection` and
`PaperLib.Probability.GaussianDiscrepancy.EllipsoidRounding`, this module establishes:

1. **Axis-parallel subspaces (`ProbabilityTheory.axisParallelSubspace`,
   `ProbabilityTheory.axisParallelEquiv`)**: isometric identification of
   $U_J = \{x \in \mathbb{R}^n : \forall i \in J,\, x_i = 0\}$ with $\mathbb{R}^{n - |J|}$.
2. **Iterated logarithmic-blowup and constant-blowup full colorings
   (`ProbabilityTheory.exists_signVector_mem_log_smul`,
   `ProbabilityTheory.exists_signVector_mem_const_smul`)**: turning translated cube projections
   on shrinking axis-parallel subspaces into full sign vectors
   $y \in \{-1, 1\}^n$ in $O(\log n) \cdot K$ or $c_\alpha \cdot K$.
3. **Constructive Spencer $O(\sqrt{n})$ set-system discrepancy and vector balancing
   (`ProbabilityTheory.exists_signVector_spencer_discrepancy_le`,
   `ProbabilityTheory.setDiscrepancy_le_spencerConst_mul_sqrt`,
   `ProbabilityTheory.SeparationOracle.linearCombo`,
   `ProbabilityTheory.exists_vectorBalancing_partialColoring`)**: $O(\sqrt{n})$ discrepancy for any
   $n$ sets on $n$ elements via $\alpha = 1 / 5$ shrinking-body Gaussian measure bounds, together
   with partial vector balancing via Gaussian linear pullbacks.

## Main declarations

- `ProbabilityTheory.axisParallelSubspace`, `ProbabilityTheory.axisParallelEquiv`,
  `ProbabilityTheory.finrank_axisParallelSubspace`: axis-parallel subspaces and isometric
  coordinate equivalences.
- `ProbabilityTheory.logColoringSteps`, `ProbabilityTheory.exists_signVector_mem_log_smul`:
  $O(\log n)$-blowup iterated full sign coloring.
- `ProbabilityTheory.constColoringBlowup`, `ProbabilityTheory.exists_signVector_mem_const_smul`:
  $O_\alpha(1)$-blowup shrinking-body full sign coloring.
- `ProbabilityTheory.spencerPolytope`, `ProbabilityTheory.spencerConst`,
  `ProbabilityTheory.stdGaussian_axisParallel_spencerPolytope_ge`,
  `ProbabilityTheory.exists_signVector_spencer_discrepancy_le`,
  `ProbabilityTheory.setDiscrepancy_le_spencerConst_mul_sqrt`: Spencer's $O(\sqrt{n})$ discrepancy
  theorem via iterated Gaussian projection.
- `ProbabilityTheory.SeparationOracle.linearCombo`,
  `ProbabilityTheory.stdGaussian_vectorBalancing_pullback_ge`,
  `ProbabilityTheory.exists_vectorBalancing_partialColoring`: fractional partial vector
  balancing via Gaussian linear pullbacks.
-/

public section

open Discrepancy MeasureTheory Metric Real Set Pointwise
open scoped RealInnerProductSpace ENNReal

namespace ProbabilityTheory

/-! ### Section 1: Axis-Parallel Subspaces and Isometric Coordinate Identification -/

section AxisParallel

/-- Axis-parallel subspace $U_J = \{x \in \mathbb{R}^n : \forall i \in J,\, x_i = 0\}$. -/
def axisParallelSubspace {n : ℕ} (J : Finset (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | ∀ i ∈ J, x.ofLp i = 0}
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' _ _ := rfl
  smul_mem' c x hx i hi := by simp [hx i hi]

/-- Membership characterization of `axisParallelSubspace J`. -/
@[simp]
theorem mem_axisParallelSubspace_iff {n : ℕ} {J : Finset (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ axisParallelSubspace J ↔ ∀ i ∈ J, x.ofLp i = 0 := Iff.rfl

/-- Canonical linear isometry equivalence between $\mathbb{R}^{|\mathrm{univ} \setminus J|}$ and
`axisParallelSubspace J`. -/
noncomputable def axisParallelEquiv {n : ℕ} (J : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin (Finset.univ \ J).card) ≃ₗᵢ[ℝ] axisParallelSubspace J := by
  classical
  let S : Finset (Fin n) := Finset.univ \ J
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let fwdFun : EuclideanSpace ℝ (Fin S.card) → axisParallelSubspace J := fun w ↦
    ⟨WithLp.toLp 2 (fun i : Fin n ↦ if hi : i ∈ S then w.ofLp (eS.symm ⟨i, hi⟩) else 0),
      fun i hiJ ↦ by
        have hnot : i ∉ S := fun hs ↦ (Finset.mem_sdiff.mp hs).2 hiJ
        simp [hnot]⟩
  have hnorm_fwd : ∀ w : EuclideanSpace ℝ (Fin S.card), ‖fwdFun w‖ = ‖w‖ := fun w ↦ by
    have hsq : ‖(fwdFun w : EuclideanSpace ℝ (Fin n))‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hsplit : (∑ i : Fin n,
          ‖(if hi : i ∈ S then w.ofLp (eS.symm ⟨i, hi⟩) else 0 : ℝ)‖ ^ 2) =
          ∑ x : S, ‖w.ofLp (eS.symm x)‖ ^ 2 := by
        calc (∑ i : Fin n, ‖(if hi : i ∈ S then w.ofLp (eS.symm ⟨i, hi⟩) else 0 : ℝ)‖ ^ 2)
            = ∑ i ∈ S, ‖(if hi : i ∈ S then w.ofLp (eS.symm ⟨i, hi⟩) else 0 : ℝ)‖ ^ 2 := by
                refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ ?_).symm
                simp [hiS]
          _ = ∑ x : S, ‖w.ofLp (eS.symm x)‖ ^ 2 := by
                rw [← Finset.sum_coe_sort S]
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                simp [x.2]
      rw [hsplit]
      exact Equiv.sum_comp eS.symm (fun k ↦ ‖w.ofLp k‖ ^ 2)
    change ‖(fwdFun w : EuclideanSpace ℝ (Fin n))‖ = ‖w‖
    nlinarith [norm_nonneg (fwdFun w : EuclideanSpace ℝ (Fin n)), norm_nonneg w]
  refine LinearIsometryEquiv.ofBounds
    { toFun := fwdFun
      map_add' := fun u v ↦ by
        ext i; simp only [Submodule.coe_add, PiLp.add_apply, fwdFun]
        split_ifs <;> simp
      map_smul' := fun c u ↦ by
        ext i; simp only [SetLike.val_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, fwdFun]
        split_ifs <;> simp
      invFun := fun u ↦ WithLp.toLp 2 (fun k : Fin S.card ↦ u.1.ofLp (eS k).1)
      left_inv := fun w ↦ by
        ext k
        simp only [fwdFun, (eS k).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun u ↦ by
        ext i
        simp only [fwdFun]
        split_ifs with hi
        · simp
        · have hiJ : i ∈ J := by
            by_contra hnotJ
            exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnotJ⟩)
          exact (u.2 i hiJ).symm }
    (fun w ↦ (hnorm_fwd w).le)
    (fun u ↦ by
      let w : EuclideanSpace ℝ (Fin S.card) :=
        WithLp.toLp 2 (fun k : Fin S.card ↦ u.1.ofLp (eS k).1)
      have hfw : fwdFun w = u := by
        ext i; simp only [fwdFun, w]
        split_ifs with hi
        · simp
        · have hiJ : i ∈ J := by
            by_contra hnotJ
            exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnotJ⟩)
          exact (u.2 i hiJ).symm
      change ‖w‖ ≤ ‖u‖
      rw [← hfw]
      exact (hnorm_fwd w).symm.le)

/-- Forward coordinate evaluation of `axisParallelEquiv J w` in $\mathbb{R}^n$. -/
@[simp]
theorem axisParallelEquiv_coe_apply {n : ℕ} (J : Finset (Fin n))
    (w : EuclideanSpace ℝ (Fin (Finset.univ \ J).card)) (i : Fin n) :
    ((axisParallelEquiv J w : axisParallelSubspace J) : EuclideanSpace ℝ (Fin n)).ofLp i =
      if hi : i ∈ Finset.univ \ J then
        w.ofLp ((Finset.univ \ J).equivFin ⟨i, hi⟩)
      else 0 := by
  change (if hi : i ∈ Finset.univ \ J then
    w.ofLp ((Finset.univ \ J).equivFin.symm.symm ⟨i, hi⟩) else 0) = _
  split_ifs <;> rfl

/-- Inverse coordinate evaluation of `(axisParallelEquiv J).symm u`. -/
@[simp]
theorem axisParallelEquiv_symm_apply {n : ℕ} (J : Finset (Fin n))
    (u : axisParallelSubspace J) (k : Fin (Finset.univ \ J).card) :
    ((axisParallelEquiv J).symm u).ofLp k =
      u.1.ofLp ((Finset.univ \ J).equivFin.symm k).1 := by rfl

/-- Dimension formula $\dim(\mathrm{axisParallelSubspace}\,J) = n - |J|$. -/
theorem finrank_axisParallelSubspace {n : ℕ} (J : Finset (Fin n)) :
    Module.finrank ℝ (axisParallelSubspace J) = (Finset.univ \ J).card := by
  rw [← (axisParallelEquiv J).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]

private lemma exists_axisParallel_coloring_step {n : ℕ}
    {y : EuclideanSpace ℝ (Fin n)} (hy_cube : y ∈ stdCube n)
    (hm_pos : 0 < (Finset.univ \ tightCubeCoords y).card)
    {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM_closed : IsClosed M) (hM_conv : Convex ℝ M) (hM_sym : ∀ x ∈ M, -x ∈ M)
    (hM_gauss :
      Real.exp (-(Module.finrank ℝ (axisParallelSubspace (tightCubeCoords y)) : ℝ) / 500) ≤
        (stdGaussian (axisParallelSubspace (tightCubeCoords y))).real
          ((Subtype.val : axisParallelSubspace (tightCubeCoords y) → _) ⁻¹' M)) :
    ∃ y' ∈ stdCube n,
      y' - y ∈ M ∧
      tightCubeCoords y ⊆ tightCubeCoords y' ∧
      (Finset.univ \ tightCubeCoords y').card < (Finset.univ \ tightCubeCoords y).card ∧
      ((Finset.univ \ tightCubeCoords y').card : ℝ) ≤
        (17999 / 18000 : ℝ) * ((Finset.univ \ tightCubeCoords y).card : ℝ) := by
  classical
  let J := tightCubeCoords y
  let S := Finset.univ \ J
  let m := S.card
  let eU := axisParallelEquiv J
  let eS : Fin m ≃ S := S.equivFin.symm
  let MS : Set (EuclideanSpace ℝ (Fin m)) :=
    ((Subtype.val : axisParallelSubspace J → _) ∘ eU) ⁻¹' M
  have hMS_closed : IsClosed MS :=
    hM_closed.preimage (continuous_subtype_val.comp eU.continuous)
  have hMS_conv : Convex ℝ MS :=
    hM_conv.linear_preimage ((axisParallelSubspace J).subtype.comp eU.toLinearMap)
  have hMS_sym : ∀ w ∈ MS, -w ∈ MS := fun w hw ↦ by
    change ((eU (-w) : axisParallelSubspace J) : EuclideanSpace ℝ (Fin n)) ∈ M
    rw [map_neg, Submodule.coe_neg]
    exact hM_sym _ hw
  obtain ⟨_, _, _, hδ_9000⟩ := rothvossDelta_bounds_9000 (by norm_num : (0 : ℝ) < 1 / 9000) le_rfl
  have hMS_gauss : Real.exp (-rothvossDelta (1 / 9000) * (m : ℝ)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin m))).real MS := by
    have heq : (stdGaussian (axisParallelSubspace J)).real
        ((Subtype.val : axisParallelSubspace J → _) ⁻¹' M) =
        (stdGaussian (EuclideanSpace ℝ (Fin m))).real MS := by
      rw [← map_linearIsometryEquiv_stdGaussian eU, measureReal_def, measureReal_def,
        Measure.map_apply eU.continuous.measurable
          (hM_closed.measurableSet.preimage continuous_subtype_val.measurable)]
      rfl
    rw [← heq]
    have hfr : (Module.finrank ℝ (axisParallelSubspace J) : ℝ) = (m : ℝ) := by
      rw [finrank_axisParallelSubspace]
    have hexp_le : Real.exp (-rothvossDelta (1 / 9000) * (m : ℝ)) ≤
        Real.exp (-(Module.finrank ℝ (axisParallelSubspace J) : ℝ) / 500) := by
      rw [hfr]
      refine Real.exp_le_exp.mpr ?_
      have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    exact hexp_le.trans hM_gauss
  let cS : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun k : Fin m ↦ y.ofLp (eS k).1)
  have hcS_lt1 : ∀ k : Fin m, |cS.ofLp k| < 1 := fun k ↦ by
    have hle1 : |y.ofLp (eS k).1| ≤ 1 := mem_stdCube_iff.mp hy_cube (eS k).1
    have hne1 : |y.ofLp (eS k).1| ≠ 1 := by
      intro heq1
      have hmemJ : (eS k).1 ∈ J := abs_eq_one_iff_mem_tightCubeCoords.mp heq1
      exact (Finset.mem_sdiff.mp (eS k).2).2 hmemJ
    exact lt_of_le_of_ne hle1 hne1
  obtain ⟨w, ⟨⟨dS, hdS_M, rfl⟩, hw_cube⟩, hw_tight⟩ :=
    exists_vadd_full_mem_inter_stdCube_tightCubeCoords_ge (by norm_num : (0 : ℝ) < 1 / 9000)
      le_rfl hMS_closed hMS_conv hMS_sym hMS_gauss hcS_lt1
  dsimp only at hw_cube hw_tight
  rw [vadd_eq_add] at hw_cube hw_tight
  let d : EuclideanSpace ℝ (Fin n) := (eU dS).1
  let y' : EuclideanSpace ℝ (Fin n) := y + d
  have hd_J : ∀ i ∈ J, d.ofLp i = 0 := (eU dS).2
  have hd_S : ∀ k : Fin m, y'.ofLp (eS k).1 = (cS + dS).ofLp k := fun k ↦ by
    have hinv : (WithLp.toLp 2 (fun k : Fin m ↦ (eU dS).1.ofLp (eS k).1) :
        EuclideanSpace ℝ (Fin m)) = dS := eU.symm_apply_apply dS
    have hk : d.ofLp (eS k).1 = dS.ofLp k := congrArg (fun v ↦ v.ofLp k) hinv
    simp [y', cS, hk]
  have hy'_cube : y' ∈ stdCube n := mem_stdCube_iff.mpr fun i ↦ by
    by_cases hiJ : i ∈ J
    · simp [y', hd_J i hiJ, mem_stdCube_iff.mp hy_cube i]
    · have hiS : i ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiJ⟩
      let k : Fin m := eS.symm ⟨i, hiS⟩
      have hik : (eS k).1 = i := by simp [k]
      rw [← hik, hd_S k]
      exact mem_stdCube_iff.mp hw_cube k
  have hJ_sub : J ⊆ tightCubeCoords y' := fun i hiJ ↦ by
    rw [← abs_eq_one_iff_mem_tightCubeCoords] at hiJ ⊢
    simp [y', hd_J i (abs_eq_one_iff_mem_tightCubeCoords.mp hiJ), hiJ]
  let newTight : Finset (Fin n) :=
    (tightCubeCoords (cS + dS)).map
      ⟨fun k ↦ (eS k).1, fun k₁ k₂ h ↦ eS.injective (Subtype.ext h)⟩
  have hnew_sub_S : newTight ⊆ S := by
    rintro i hi; obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hi; exact (eS k).2
  have hnew_sub_y' : newTight ⊆ tightCubeCoords y' := by
    rintro i hi; obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
    rw [← abs_eq_one_iff_mem_tightCubeCoords] at hk ⊢
    change |y'.ofLp (eS k).1| = 1
    rwa [hd_S k]
  have hsdiff_sub : Finset.univ \ tightCubeCoords y' ⊆ S \ newTight := fun i hi ↦ by
    have hnot_y' : i ∉ tightCubeCoords y' := (Finset.mem_sdiff.mp hi).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hiJ ↦
      hnot_y' (hJ_sub hiJ)⟩, fun hnew ↦ hnot_y' (hnew_sub_y' hnew)⟩
  have hcard_le : (Finset.univ \ tightCubeCoords y').card ≤
      m - (tightCubeCoords (cS + dS)).card := by
    calc (Finset.univ \ tightCubeCoords y').card
        ≤ (S \ newTight).card := Finset.card_le_card hsdiff_sub
      _ = S.card - newTight.card := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hnew_sub_S]
      _ = m - (tightCubeCoords (cS + dS)).card := by rw [Finset.card_map]
  have hw_pos : 0 < (tightCubeCoords (cS + dS)).card := by
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hposR : (0 : ℝ) < ((tightCubeCoords (cS + dS)).card : ℝ) := by linarith
    exact_mod_cast hposR
  have hle_m : (tightCubeCoords (cS + dS)).card ≤ m :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  have hgeom : ((Finset.univ \ tightCubeCoords y').card : ℝ) ≤ (17999 / 18000 : ℝ) * (m : ℝ) := by
    have hcast : ((m - (tightCubeCoords (cS + dS)).card : ℕ) : ℝ) =
        (m : ℝ) - ((tightCubeCoords (cS + dS)).card : ℝ) := Nat.cast_sub hle_m
    have hcR : ((Finset.univ \ tightCubeCoords y').card : ℝ) ≤
        ((m - (tightCubeCoords (cS + dS)).card : ℕ) : ℝ) := by exact_mod_cast hcard_le
    linarith
  have hdy'_M : y' - y ∈ M := by rw [show y' - y = d from add_sub_cancel_left y d]; exact hdS_M
  exact ⟨y', hy'_cube, hdy'_M, hJ_sub, hcard_le.trans_lt (Nat.sub_lt hm_pos hw_pos), hgeom⟩

end AxisParallel

/-! ### Section 2: Logarithmic-Blowup and Constant-Blowup Iterated Colorings -/

section IteratedColoring

/-- Explicit $O(\log n)$ iteration bound $\lceil 18000 \log(n + 1) \rceil + 1$ for iterated
subspace coloring. -/
noncomputable def logColoringSteps (n : ℕ) : ℕ :=
  Nat.ceil (18000 * Real.log ((n : ℝ) + 1)) + 1

/-- Definitional formula for `logColoringSteps`. -/
theorem logColoringSteps_def (n : ℕ) :
    logColoringSteps n = Nat.ceil (18000 * Real.log ((n : ℝ) + 1)) + 1 := by rfl

private lemma log_step_loop {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_sub : ∀ J : Finset (Fin n),
      Real.exp (-(Module.finrank ℝ (axisParallelSubspace J) : ℝ) / 500) ≤
        (stdGaussian (axisParallelSubspace J)).real
          ((Subtype.val : axisParallelSubspace J → _) ⁻¹' K)) :
    ∀ (t : ℕ) {y : EuclideanSpace ℝ (Fin n)},
      y ∈ stdCube n →
      ∃ (yF : EuclideanSpace ℝ (Fin n)) (d : Fin t → EuclideanSpace ℝ (Fin n)),
        yF ∈ stdCube n ∧
        (∀ s : Fin t, d s ∈ K) ∧
        yF = y + ∑ s : Fin t, d s ∧
        ((Finset.univ \ tightCubeCoords yF).card : ℝ) ≤
          (17999 / 18000 : ℝ) ^ t * ((Finset.univ \ tightCubeCoords y).card : ℝ)
  | 0, y, hy =>
      ⟨y, Fin.elim0, hy, fun s ↦ s.elim0, by simp, by simp⟩
  | t + 1, y, hy => by
      classical
      by_cases hm0 : (Finset.univ \ tightCubeCoords y).card = 0
      · refine ⟨y, fun _ ↦ 0, hy, fun _ ↦ h0K, by simp, ?_⟩
        simp [hm0]
      · have hm_pos : 0 < (Finset.univ \ tightCubeCoords y).card := Nat.pos_of_ne_zero hm0
        obtain ⟨y', hy'_C, hdy', _, _, hgeom1⟩ :=
          exists_axisParallel_coloring_step hy hm_pos hK_closed hK_conv hK_sym
            (hK_sub (tightCubeCoords y))
        obtain ⟨yF, d_rest, hyF_C, hd_K, hyF_eq, hgeom_t⟩ :=
          log_step_loop h0K hK_closed hK_conv hK_sym hK_sub t hy'_C
        let d_all : Fin (t + 1) → EuclideanSpace ℝ (Fin n) :=
          Fin.cons (y' - y) d_rest
        refine ⟨yF, d_all, hyF_C, ?_, ?_, ?_⟩
        · intro s; exact Fin.cases hdy' hd_K s
        · rw [Fin.sum_univ_succ, hyF_eq]
          simp only [d_all, Fin.cons_zero, Fin.cons_succ]
          abel
        · calc ((Finset.univ \ tightCubeCoords yF).card : ℝ)
              ≤ (17999 / 18000 : ℝ) ^ t * ((Finset.univ \ tightCubeCoords y').card : ℝ) := hgeom_t
            _ ≤ (17999 / 18000 : ℝ) ^ t *
                  ((17999 / 18000 : ℝ) * ((Finset.univ \ tightCubeCoords y).card : ℝ)) :=
                mul_le_mul_of_nonneg_left hgeom1 (by positivity)
            _ = (17999 / 18000 : ℝ) ^ (t + 1) * ((Finset.univ \ tightCubeCoords y).card : ℝ) := by
                rw [pow_succ']; ring

/-- **Logarithmic-Blowup Iterated Full Coloring**:
if $K \subseteq \mathbb{R}^n$ is closed, convex, and origin-symmetric with
$\gamma_U(K \cap U) \ge e^{-\dim(U) / 500}$ for every axis-parallel subspace
$U \subseteq \mathbb{R}^n$, then there exists a sign vector $y \in \{-1, 1\}^n$ with
$y \in T \cdot K$ where $T = \mathrm{logColoringSteps}\,n = O(\log n)$. -/
theorem exists_signVector_mem_log_smul {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_sub : ∀ J : Finset (Fin n),
      Real.exp (-(Module.finrank ℝ (axisParallelSubspace J) : ℝ) / 500) ≤
        (stdGaussian (axisParallelSubspace J)).real
          ((Subtype.val : axisParallelSubspace J → _) ⁻¹' K)) :
    ∃ y : EuclideanSpace ℝ (Fin n),
      IsSignVector y.ofLp ∧ y ∈ (logColoringSteps n : ℝ) • K := by
  have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := by
    have hU := hK_sub ∅
    let U0 := axisParallelSubspace (∅ : Finset (Fin n))
    have hne : ((Subtype.val : U0 → _) ⁻¹' K).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hU
      linarith [Real.exp_pos (-(Module.finrank ℝ U0 : ℝ) / 500)]
    obtain ⟨z₀, hz₀⟩ := hne
    simpa using hK_conv hz₀ (hK_sym z₀.1 hz₀) (a := 1 / 2) (b := 1 / 2)
      (by positivity) (by positivity) (by ring)
  let T := logColoringSteps n
  have hT_pos : 0 < T := Nat.succ_pos _
  obtain ⟨yF, d, hyF_C, hd_K, hyF_eq, hrem⟩ :=
    log_step_loop h0K hK_closed hK_conv hK_sym hK_sub T (zero_mem_stdCube n)
  have hcard0_le : ((Finset.univ \ tightCubeCoords (0 : EuclideanSpace ℝ (Fin n))).card : ℝ) ≤
      (n : ℝ) := by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hrem_lt1 : ((Finset.univ \ tightCubeCoords yF).card : ℝ) < 1 := by
    have hρ_exp : (17999 / 18000 : ℝ) ^ T ≤ Real.exp (-(T : ℝ) / 18000) := by
      have h1 : (17999 / 18000 : ℝ) ≤ Real.exp (-1 / 18000 : ℝ) := by
        linarith [Real.add_one_le_exp (-1 / 18000 : ℝ)]
      exact (pow_le_pow_left₀ (by positivity) h1 T).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring)
    have hT_gt : 18000 * Real.log ((n : ℝ) + 1) < (T : ℝ) := by
      dsimp [T, logColoringSteps]; push_cast
      linarith [Nat.le_ceil (18000 * Real.log ((n : ℝ) + 1))]
    have hexp_lt : Real.exp (-(T : ℝ) / 18000) * ((n : ℝ) + 1) < 1 :=
      (mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (by linarith : -(T : ℝ) / 18000 <
        -Real.log ((n : ℝ) + 1))) (by positivity)).trans_eq
        (by rw [Real.exp_neg, Real.exp_log (by positivity), inv_mul_cancel₀ (by positivity)])
    exact (hrem.trans (mul_le_mul_of_nonneg_left hcard0_le (by positivity))).trans_lt
      ((mul_le_mul hρ_exp (by linarith) (Nat.cast_nonneg n) (Real.exp_pos _).le).trans_lt hexp_lt)
  have hrem_zero : (Finset.univ \ tightCubeCoords yF).card = 0 := by
    have : (Finset.univ \ tightCubeCoords yF).card < 1 := by exact_mod_cast hrem_lt1
    omega
  have hyF_sign : IsSignVector yF.ofLp := fun i ↦ mem_tightCubeCoords_iff.mp <| by
    by_contra hnot
    have := Finset.card_pos.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩⟩; omega
  have hyF_mem : yF ∈ (T : ℝ) • K := by
    have hTR_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
    let avg : EuclideanSpace ℝ (Fin n) := ∑ s : Fin T, ((T : ℝ)⁻¹) • d s
    have havg_K : avg ∈ K := by
      refine hK_conv.sum_mem (fun _ _ ↦ by positivity) ?_ (fun s _ ↦ hd_K s)
      simp [mul_inv_cancel₀ hTR_pos.ne']
    refine ⟨avg, havg_K, ?_⟩
    dsimp [avg]; rw [Finset.smul_sum]
    have hsum_eq : (∑ x : Fin T, (T : ℝ) • ((T : ℝ)⁻¹ • d x)) = ∑ s : Fin T, d s :=
      Finset.sum_congr rfl fun s _ ↦ smul_inv_smul₀ hTR_pos.ne' (d s)
    rw [hsum_eq, hyF_eq, zero_add]
  exact ⟨yF, hyF_sign, hyF_mem⟩

/-- Constant blowup factor $c_\alpha = (1 - (17999 / 18000)^\alpha)^{-1} > 0$ for
shrinking-body coloring. -/
noncomputable def constColoringBlowup (α : ℝ) : ℝ :=
  (1 - (17999 / 18000 : ℝ) ^ α)⁻¹

/-- Definitional formula for `constColoringBlowup`. -/
theorem constColoringBlowup_def (α : ℝ) :
    constColoringBlowup α = (1 - (17999 / 18000 : ℝ) ^ α)⁻¹ := by rfl

/-- Strict positivity of `constColoringBlowup α` for $\alpha > 0$. -/
theorem constColoringBlowup_pos {α : ℝ} (hα : 0 < α) : 0 < constColoringBlowup α := by
  have hrpow_lt : (17999 / 18000 : ℝ) ^ α < 1 :=
    Real.rpow_lt_one (by positivity) (by norm_num) hα
  exact inv_pos.mpr (sub_pos.mpr hrpow_lt)

private lemma const_step_loop {n : ℕ} (hn_pos : 0 < n) {α : ℝ} (hα : 0 < α)
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_sub : ∀ J : Finset (Fin n),
      0 < Module.finrank ℝ (axisParallelSubspace J) →
      Real.exp (-(Module.finrank ℝ (axisParallelSubspace J) : ℝ) / 500) ≤
        (stdGaussian (axisParallelSubspace J)).real
          ((Subtype.val : axisParallelSubspace J → _) ⁻¹'
            (((Module.finrank ℝ (axisParallelSubspace J) : ℝ) / (n : ℝ)) ^ α • K))) :
    ∀ (rem : ℕ) {y : EuclideanSpace ℝ (Fin n)},
      y ∈ stdCube n →
      (Finset.univ \ tightCubeCoords y).card ≤ rem →
      ∃ (yF : EuclideanSpace ℝ (Fin n)) (k : ℕ) (w : Fin k → ℝ)
        (z : Fin k → EuclideanSpace ℝ (Fin n)),
        IsSignVector yF.ofLp ∧
        (∀ s : Fin k, 0 ≤ w s) ∧
        (∀ s : Fin k, z s ∈ K) ∧
        yF = y + ∑ s : Fin k, w s • z s ∧
        (∑ s : Fin k, w s) ≤
          ∑ j ∈ Finset.range rem,
            (((Finset.univ \ tightCubeCoords y).card : ℝ) / (n : ℝ)) ^ α *
              ((17999 / 18000 : ℝ) ^ α) ^ j
  | 0, y, _, hrem0 => by
      have hz : (Finset.univ \ tightCubeCoords y).card = 0 := Nat.eq_zero_of_le_zero hrem0
      have hsign : IsSignVector y.ofLp := fun i ↦ by
        have hi : i ∈ tightCubeCoords y := by
          by_contra hnot
          have hpos : 0 < (Finset.univ \ tightCubeCoords y).card :=
            Finset.card_pos.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩⟩
          omega
        exact mem_tightCubeCoords_iff.mp hi
      exact ⟨y, 0, Fin.elim0, Fin.elim0, hsign, fun s ↦ s.elim0, fun s ↦ s.elim0,
        by simp, by simp⟩
  | rem + 1, y, hy, hrem => by
      classical
      by_cases hm0 : (Finset.univ \ tightCubeCoords y).card = 0
      · have hsign : IsSignVector y.ofLp := fun i ↦ by
          have hi : i ∈ tightCubeCoords y := by
            by_contra hnot
            have hpos : 0 < (Finset.univ \ tightCubeCoords y).card :=
              Finset.card_pos.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩⟩
            omega
          exact mem_tightCubeCoords_iff.mp hi
        exact ⟨y, 0, Fin.elim0, Fin.elim0, hsign, fun s ↦ s.elim0, fun s ↦ s.elim0,
          by simp, Finset.sum_nonneg fun _ _ ↦ by positivity⟩
      · have hm_pos : 0 < (Finset.univ \ tightCubeCoords y).card := Nat.pos_of_ne_zero hm0
        let J := tightCubeCoords y
        let m := (Finset.univ \ J).card
        have hdim_eq : Module.finrank ℝ (axisParallelSubspace J) = m :=
          finrank_axisParallelSubspace J
        have hdim_pos : 0 < Module.finrank ℝ (axisParallelSubspace J) := hdim_eq ▸ hm_pos
        let sc : ℝ := ((m : ℝ) / (n : ℝ)) ^ α
        have hsc_pos : 0 < sc :=
          Real.rpow_pos_of_pos (div_pos (by exact_mod_cast hm_pos) (by exact_mod_cast hn_pos)) α
        let M : Set (EuclideanSpace ℝ (Fin n)) := sc • K
        have hM_closed : IsClosed M := by
          have heq : M = (fun x : EuclideanSpace ℝ (Fin n) ↦ sc⁻¹ • x) ⁻¹' K := by
            ext x; simp only [M, mem_preimage]
            exact ⟨fun ⟨z, hzK, hzx⟩ ↦ by rw [← hzx, inv_smul_smul₀ hsc_pos.ne']; exact hzK,
              fun hx ↦ ⟨sc⁻¹ • x, hx, smul_inv_smul₀ hsc_pos.ne' x⟩⟩
          rw [heq]; exact hK_closed.preimage (continuous_const_smul sc⁻¹)
        have hM_conv : Convex ℝ M := hK_conv.smul sc
        have hM_sym : ∀ x ∈ M, -x ∈ M := by
          rintro _ ⟨z, hzK, rfl⟩
          exact ⟨-z, hK_sym z hzK, smul_neg sc z⟩
        have hM_gauss : Real.exp (-(Module.finrank ℝ (axisParallelSubspace J) : ℝ) / 500) ≤
            (stdGaussian (axisParallelSubspace J)).real
              ((Subtype.val : axisParallelSubspace J → _) ⁻¹' M) := by
          have hraw := hK_sub J hdim_pos
          have hM_eq :
              (((Module.finrank ℝ (axisParallelSubspace J) : ℝ) / (n : ℝ)) ^ α • K) = M := by
            dsimp [M, sc]; rw [hdim_eq]
          rwa [hM_eq] at hraw
        obtain ⟨y', hy'_C, hdy', _, hlt_m, hgeom1⟩ :=
          exists_axisParallel_coloring_step hy hm_pos hM_closed hM_conv hM_sym hM_gauss
        rcases hdy' with ⟨z₀, hz₀K, hz₀_eq⟩
        obtain ⟨yF, k, w_rest, z_rest, hyF_sign, hw_nn, hz_K, hyF_eq, hsum_le⟩ :=
          const_step_loop hn_pos hα h0K hK_closed hK_conv hK_sym hK_sub rem hy'_C (by omega)
        refine ⟨yF, k + 1, Fin.cons sc w_rest, Fin.cons z₀ z_rest, hyF_sign,
          fun s ↦ Fin.cases hsc_pos.le hw_nn s, fun s ↦ Fin.cases hz₀K hz_K s, ?_, ?_⟩
        · rw [Fin.sum_univ_succ, hyF_eq]
          simp only [Fin.cons_zero, Fin.cons_succ]
          dsimp only at hz₀_eq
          rw [hz₀_eq]; abel
        · rw [Fin.sum_univ_succ, Finset.sum_range_succ']
          simp only [Fin.cons_zero, Fin.cons_succ, pow_zero, mul_one]
          have hstep_rpow : (((Finset.univ \ tightCubeCoords y').card : ℝ) / (n : ℝ)) ^ α ≤
              sc * (17999 / 18000 : ℝ) ^ α := by
            have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
            have hdiv_le : ((Finset.univ \ tightCubeCoords y').card : ℝ) / (n : ℝ) ≤
                (17999 / 18000 : ℝ) * ((m : ℝ) / (n : ℝ)) := by
              rw [div_le_iff₀ hnR]
              have h1 : (17999 / 18000 : ℝ) * ((m : ℝ) / (n : ℝ)) * (n : ℝ) =
                  (17999 / 18000 : ℝ) * (m : ℝ) := by field_simp [hnR.ne']
              linarith
            calc (((Finset.univ \ tightCubeCoords y').card : ℝ) / (n : ℝ)) ^ α
                ≤ ((17999 / 18000 : ℝ) * ((m : ℝ) / (n : ℝ))) ^ α :=
                  Real.rpow_le_rpow (by positivity) hdiv_le hα.le
              _ = sc * (17999 / 18000 : ℝ) ^ α := by
                  rw [Real.mul_rpow (by positivity) (by positivity), mul_comm]
          have htail : (∑ j ∈ Finset.range rem,
              (((Finset.univ \ tightCubeCoords y').card : ℝ) / (n : ℝ)) ^ α *
                ((17999 / 18000 : ℝ) ^ α) ^ j) ≤
              ∑ j ∈ Finset.range rem, sc * ((17999 / 18000 : ℝ) ^ α) ^ (j + 1) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            calc (((Finset.univ \ tightCubeCoords y').card : ℝ) / (n : ℝ)) ^ α *
                  ((17999 / 18000 : ℝ) ^ α) ^ j
                ≤ (sc * (17999 / 18000 : ℝ) ^ α) * ((17999 / 18000 : ℝ) ^ α) ^ j :=
                  mul_le_mul_of_nonneg_right hstep_rpow (by positivity)
              _ = sc * ((17999 / 18000 : ℝ) ^ α) ^ (j + 1) := by rw [pow_succ', mul_assoc]
          linarith

/-- **Constant-Blowup Shrinking-Body Full Coloring**:
if $\alpha > 0$ and $K \subseteq \mathbb{R}^n$ is closed, convex, and origin-symmetric with
$\gamma_U\bigl((\dim(U) / n)^\alpha K \cap U\bigr) \ge e^{-\dim(U) / 500}$ for every nonzero
axis-parallel subspace $U \subseteq \mathbb{R}^n$ (and $K$ nonempty), then there exists a sign
vector $y \in \{-1, 1\}^n$ with $y \in \mathrm{constColoringBlowup}\,\alpha \cdot K$. -/
theorem exists_signVector_mem_const_smul {n : ℕ} {α : ℝ} (hα : 0 < α)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_ne : K.Nonempty)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_sub : ∀ J : Finset (Fin n),
      0 < Module.finrank ℝ (axisParallelSubspace J) →
      Real.exp (-(Module.finrank ℝ (axisParallelSubspace J) : ℝ) / 500) ≤
        (stdGaussian (axisParallelSubspace J)).real
          ((Subtype.val : axisParallelSubspace J → _) ⁻¹'
            (((Module.finrank ℝ (axisParallelSubspace J) : ℝ) / (n : ℝ)) ^ α • K))) :
    ∃ y : EuclideanSpace ℝ (Fin n),
      IsSignVector y.ofLp ∧ y ∈ constColoringBlowup α • K := by
  have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := by
    obtain ⟨z₀, hz₀⟩ := hK_ne
    simpa using hK_conv hz₀ (hK_sym z₀ hz₀) (a := 1 / 2) (b := 1 / 2)
      (by positivity) (by positivity) (by ring)
  have hc_pos : 0 < constColoringBlowup α := constColoringBlowup_pos hα
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact ⟨0, fun i ↦ i.elim0, ⟨0, h0K, smul_zero _⟩⟩
  · have hrem0 : (Finset.univ \ tightCubeCoords (0 : EuclideanSpace ℝ (Fin n))).card ≤ n :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    obtain ⟨yF, k, w, z, hyF_sign, hw_nn, hz_K, hyF_eq, hsum_le⟩ :=
      const_step_loop hn_pos hα h0K hK_closed hK_conv hK_sym hK_sub n (zero_mem_stdCube n) hrem0
    let q : ℝ := (17999 / 18000 : ℝ) ^ α
    have hq_pos : 0 < q := by positivity
    have hq_lt1 : q < 1 := Real.rpow_lt_one (by positivity) (by norm_num) hα
    have hsum_c : (∑ s : Fin k, w s) ≤ constColoringBlowup α := by
      have hm_le1 : (((Finset.univ \ tightCubeCoords (0 : EuclideanSpace ℝ (Fin n))).card : ℝ) /
          (n : ℝ)) ^ α ≤ 1 :=
        Real.rpow_le_one (by positivity) ((div_le_one (by exact_mod_cast hn_pos)).mpr
          (by exact_mod_cast hrem0)) hα.le
      have hgeom_sum : (∑ j ∈ Finset.range n, q ^ j) ≤ constColoringBlowup α := by
        rw [geom_sum_eq hq_lt1.ne, constColoringBlowup]
        have h1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq_lt1.ne
        have h2 : 1 - q ≠ 0 := sub_ne_zero.mpr hq_lt1.ne'
        rw [show (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) by field_simp [h1, h2]; ring,
          ← one_div]
        exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hq_pos.le n))
          (sub_pos.mpr hq_lt1).le
      calc (∑ s : Fin k, w s)
          ≤ ∑ j ∈ Finset.range n,
              (((Finset.univ \ tightCubeCoords (0 : EuclideanSpace ℝ (Fin n))).card : ℝ) /
                (n : ℝ)) ^ α * q ^ j := hsum_le
        _ ≤ ∑ j ∈ Finset.range n, 1 * q ^ j :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right hm_le1 (pow_nonneg hq_pos.le j)
        _ ≤ constColoringBlowup α := by simpa using hgeom_sum
    let cα := constColoringBlowup α
    let wPad : Fin (k + 1) → ℝ :=
      Fin.cons (1 - (∑ s : Fin k, w s) / cα) (fun s ↦ w s / cα)
    let zPad : Fin (k + 1) → EuclideanSpace ℝ (Fin n) := Fin.cons 0 z
    have hwPad_nn : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))), 0 ≤ wPad i := by
      intro i _
      refine Fin.cases ?_ (fun s ↦ by
        simp only [wPad, Fin.cons_succ]; exact div_nonneg (hw_nn s) hc_pos.le) i
      simp only [wPad, Fin.cons_zero, sub_nonneg]
      exact (div_le_one hc_pos).mpr hsum_c
    have hwPad_sum : ∑ i : Fin (k + 1), wPad i = 1 := by
      rw [Fin.sum_univ_succ]
      simp only [wPad, Fin.cons_zero, Fin.cons_succ]
      rw [← Finset.sum_div]; ring
    have hzPad_K : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))), zPad i ∈ K := by
      intro i _; exact Fin.cases h0K (fun s ↦ hz_K s) i
    have hcomb_K : (∑ i : Fin (k + 1), wPad i • zPad i) ∈ K :=
      hK_conv.sum_mem hwPad_nn hwPad_sum hzPad_K
    refine ⟨yF, hyF_sign, ∑ i : Fin (k + 1), wPad i • zPad i, hcomb_K, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [wPad, zPad, Fin.cons_zero, Fin.cons_succ, smul_zero, zero_add, Finset.smul_sum]
    have hsum_eq : (∑ x : Fin k, cα • ((w x / cα) • z x)) = ∑ s : Fin k, w s • z s := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [smul_smul, mul_div_cancel₀ _ hc_pos.ne']
    rw [hsum_eq, hyF_eq, zero_add]

end IteratedColoring

/-! ### Section 3: Spencer's $O(\sqrt{n})$ Discrepancy Theorem and Vector Balancing -/

section SpencerAndBalancing

/-- Discrepancy polytope $K(S) = \{x \in \mathbb{R}^n : \forall i,\, |\sum_{j \in S_i} x_j| \le
100\sqrt{n}\}$ for $n$ subsets $S_1, \dots, S_n \subseteq \mathrm{Fin}\,n$. -/
def spencerPolytope {n : ℕ} (S : Fin n → Finset (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, |∑ j ∈ S i, x.ofLp j| ≤ 100 * √(n : ℝ)}

/-- Explicit absolute constant $C_{\mathrm{sp}} = 100 \cdot (1 - (17999 / 18000)^{1 / 5})^{-1}$
in Spencer's $O(\sqrt{n})$ discrepancy bound. -/
noncomputable def spencerConst : ℝ :=
  100 * constColoringBlowup (1 / 5)

/-- Definitional formula for `spencerPolytope`. -/
theorem spencerPolytope_def {n : ℕ} (S : Fin n → Finset (Fin n)) :
    spencerPolytope S = {x | ∀ i : Fin n, |∑ j ∈ S i, x.ofLp j| ≤ 100 * √(n : ℝ)} := by rfl

/-- Coordinate-sum membership characterization of `spencerPolytope S`. -/
@[simp]
theorem mem_spencerPolytope_iff {n : ℕ} {S : Fin n → Finset (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ spencerPolytope S ↔ ∀ i : Fin n, |∑ j ∈ S i, x.ofLp j| ≤ 100 * √(n : ℝ) := Iff.rfl

/-- Definitional formula for `spencerConst`. -/
theorem spencerConst_def : spencerConst = 100 * constColoringBlowup (1 / 5) := by rfl

/-- Strict positivity of `spencerConst`. -/
theorem spencerConst_pos : 0 < spencerConst :=
  mul_pos (by norm_num) (constColoringBlowup_pos (by norm_num))

private lemma spencer_exp_rate_le {n m : ℕ} (hm_pos : 0 < m) (hm_le_n : m ≤ n) :
    -2 * ((n : ℝ) * Real.exp (-((100 * ((n : ℝ) / (m : ℝ)) ^ (3 / 10 : ℝ)) ^ 2 / 2))) ≥
      -(m : ℝ) / 500 := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hq_ge1 : (1 : ℝ) ≤ (n : ℝ) / (m : ℝ) := (one_le_div hmR).mpr (by exact_mod_cast hm_le_n)
  let lam : ℝ := 100 * ((n : ℝ) / (m : ℝ)) ^ (3 / 10 : ℝ)
  let u : ℝ := ((n : ℝ) / (m : ℝ)) ^ (3 / 5 : ℝ)
  have hlam_sq : lam ^ 2 / 2 = 5000 * u := by
    dsimp [lam, u]
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
    norm_num; ring
  have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 5000 * u) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hsum
  have hu2_ge_q : (n : ℝ) / (m : ℝ) ≤ u ^ 2 := by
    have h1 : u ^ 2 = ((n : ℝ) / (m : ℝ)) ^ (6 / 5 : ℝ) := by
      dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [h1]
    calc (n : ℝ) / (m : ℝ) = ((n : ℝ) / (m : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ((n : ℝ) / (m : ℝ)) ^ (6 / 5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hq_ge1 (by norm_num)
  have hexp_ge : 1000 * ((n : ℝ) / (m : ℝ)) ≤ Real.exp (5000 * u) := by nlinarith
  have hprod1 : Real.exp (5000 * u) * Real.exp (-(5000 * u)) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hsmall : 1000 * ((n : ℝ) / (m : ℝ)) * Real.exp (-(lam ^ 2 / 2)) ≤ 1 := by
    rw [hlam_sq]
    have hm := mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos (-(5000 * u))).le
    linarith
  have hm_mul := mul_le_mul_of_nonneg_left hsmall hmR.le
  have hsimp : (m : ℝ) * (1000 * ((n : ℝ) / (m : ℝ)) * Real.exp (-(lam ^ 2 / 2))) =
      1000 * (n : ℝ) * Real.exp (-(lam ^ 2 / 2)) := by
    field_simp [hmR.ne']
  dsimp [lam] at hsimp hm_mul
  linarith

private lemma continuous_sum_coord {n : ℕ} (T : Finset (Fin n)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ j ∈ T, x.ofLp j) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert j₀ s hj₀ ih =>
      have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ j ∈ insert j₀ s, x.ofLp j) =
          fun x ↦ x.ofLp j₀ + ∑ j ∈ s, x.ofLp j := by
        funext x; exact Finset.sum_insert hj₀
      rw [hfun]
      exact (PiLp.continuous_apply 2 _ j₀).add ih

/-- Shrinking-body Gaussian measure bound on every nonzero axis-parallel subspace for
`spencerPolytope S` at exponent $\alpha = 1 / 5$. -/
theorem stdGaussian_axisParallel_spencerPolytope_ge {n : ℕ}
    (S : Fin n → Finset (Fin n)) (J : Finset (Fin n))
    (hdim : 0 < Module.finrank ℝ (axisParallelSubspace J)) :
    Real.exp (-(Module.finrank ℝ (axisParallelSubspace J) : ℝ) / 500) ≤
      (stdGaussian (axisParallelSubspace J)).real
        ((Subtype.val : axisParallelSubspace J → _) ⁻¹'
          (((Module.finrank ℝ (axisParallelSubspace J) : ℝ) / (n : ℝ)) ^ (1 / 5 : ℝ) •
            spencerPolytope S)) := by
  classical
  let U := axisParallelSubspace J
  let A := Finset.univ \ J
  let m := A.card
  have hm_eq : Module.finrank ℝ U = m := finrank_axisParallelSubspace J
  have hm_pos : 0 < m := hm_eq ▸ hdim
  have hm_le_n : m ≤ n := (Finset.card_le_univ A).trans_eq (Fintype.card_fin n)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hm_pos.trans_le hm_le_n
  let eU := axisParallelEquiv J
  let eS : Fin m ≃ A := A.equivFin.symm
  let sc : ℝ := ((m : ℝ) / (n : ℝ)) ^ (1 / 5 : ℝ)
  have hsc_pos : 0 < sc := Real.rpow_pos_of_pos (div_pos hmR hnR) _
  let aVec : Fin n → EuclideanSpace ℝ (Fin m) := fun i ↦
    (√(m : ℝ))⁻¹ • WithLp.toLp 2 (fun k : Fin m ↦ if (eS k).1 ∈ S i then (1 : ℝ) else 0)
  let lam : ℝ := 100 * ((n : ℝ) / (m : ℝ)) ^ (3 / 10 : ℝ)
  have hsqrt_m_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hmR
  have ha_norm : ∀ i ∈ (Finset.univ : Finset (Fin n)), ‖aVec i‖ ≤ 1 := fun i _ ↦ by
    dsimp [aVec]
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hsqrt_m_pos, inv_mul_le_iff₀ hsqrt_m_pos,
      mul_one]
    have hsq : ‖(WithLp.toLp 2 (fun k : Fin m ↦ if (eS k).1 ∈ S i then (1 : ℝ) else 0) :
        EuclideanSpace ℝ (Fin m))‖ ^ 2 ≤ (m : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ k : Fin m, ‖(if (eS k).1 ∈ S i then (1 : ℝ) else 0)‖ ^ 2
          ≤ ∑ _k : Fin m, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by split_ifs <;> norm_num
        _ = (m : ℝ) := by simp
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hq_ge1 : (1 : ℝ) ≤ (n : ℝ) / (m : ℝ) := (one_le_div hmR).mpr (by exact_mod_cast hm_le_n)
  have hlam_ge1 : ∀ _i ∈ (Finset.univ : Finset (Fin n)), 1 ≤ lam := fun _ _ ↦ by
    dsimp [lam]; linarith [Real.one_le_rpow hq_ge1 (by norm_num : (0 : ℝ) ≤ 3 / 10)]
  have hpoly_sub : (⋂ i ∈ (Finset.univ : Finset (Fin n)), gaussianStrip (aVec i) lam) ⊆
      ((Subtype.val : U → _) ∘ eU) ⁻¹' (sc • spencerPolytope S) := by
    intro w hw
    refine ⟨sc⁻¹ • (eU w).1, fun i ↦ ?_, smul_inv_smul₀ hsc_pos.ne' (eU w).1⟩
    have hwi : |⟪aVec i, w⟫| ≤ lam := by
      simpa [mem_gaussianStrip_iff] using Set.mem_iInter₂.mp hw i (Finset.mem_univ i)
    have hsum_eq : ∑ j ∈ S i, ((eU w).1).ofLp j = √(m : ℝ) * ⟪aVec i, w⟫ := by
      have h1 : ∑ j ∈ S i, ((eU w).1).ofLp j = ∑ j ∈ S i ∩ A, ((eU w).1).ofLp j := by
        refine (Finset.sum_subset Finset.inter_subset_left fun j hjSi hjnot ↦ ?_).symm
        have hjJ : j ∈ J := by
          by_contra hnotJ
          exact hjnot
            (Finset.mem_inter.mpr ⟨hjSi, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnotJ⟩⟩)
        exact (eU w).2 j hjJ
      have h2 : √(m : ℝ) * ⟪aVec i, w⟫ =
          ∑ k : Fin m, if (eS k).1 ∈ S i then w.ofLp k else 0 := by
        dsimp [aVec]
        rw [real_inner_smul_left, ← mul_assoc,
          mul_inv_cancel₀ hsqrt_m_pos.ne', one_mul, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [RCLike.inner_apply, RCLike.conj_to_real]
        split_ifs <;> ring
      have h3 : (∑ k : Fin m, if (eS k).1 ∈ S i then w.ofLp k else 0) =
          ∑ j ∈ A, if j ∈ S i then ((eU w).1).ofLp j else 0 := by
        have heq_k : (∑ k : Fin m, if (eS k).1 ∈ S i then w.ofLp k else 0) =
            ∑ k : Fin m, if (eS k).1 ∈ S i then ((eU w).1).ofLp (eS k).1 else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hinv := eU.symm_apply_apply w
          have hk : (eU w).1.ofLp (eS k).1 = w.ofLp k := congrArg (fun v ↦ v.ofLp k) hinv
          rw [hk]
        rw [heq_k, Equiv.sum_comp eS (fun x : A ↦
          if x.1 ∈ S i then ((eU w).1).ofLp x.1 else 0),
          Finset.sum_coe_sort A (fun j ↦ if j ∈ S i then ((eU w).1).ofLp j else 0)]
      rw [h1, h2, h3, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp [Finset.mem_inter, and_comm]) fun _ _ ↦ rfl
    simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, abs_mul,
      abs_inv, abs_of_pos hsc_pos, hsum_eq, abs_of_pos hsqrt_m_pos]
    have hlam_eq : sc⁻¹ * (√(m : ℝ) * lam) = 100 * √(n : ℝ) := by
      dsimp [sc, lam]
      rw [← Real.rpow_neg (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        Real.div_rpow hmR.le hnR.le, Real.div_rpow hnR.le hmR.le]
      have hexp_m :
          (m : ℝ) ^ (-(1 / 5 : ℝ)) * ((m : ℝ) ^ (1 / 2 : ℝ) * ((m : ℝ) ^ (3 / 10 : ℝ))⁻¹) =
          1 := by
        rw [← Real.rpow_neg hmR.le, ← mul_assoc, ← Real.rpow_add hmR, ← Real.rpow_add hmR]
        norm_num
      have hexp_n : ((n : ℝ) ^ (-(1 / 5 : ℝ)))⁻¹ * (n : ℝ) ^ (3 / 10 : ℝ) =
          (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_neg hnR.le, neg_neg, ← Real.rpow_add hnR]; congr 1; norm_num
      calc ((m : ℝ) ^ (-(1 / 5 : ℝ)) / (n : ℝ) ^ (-(1 / 5 : ℝ))) *
            ((m : ℝ) ^ (1 / 2 : ℝ) *
              (100 * ((n : ℝ) ^ (3 / 10 : ℝ) / (m : ℝ) ^ (3 / 10 : ℝ))))
          = 100 * ((m : ℝ) ^ (-(1 / 5 : ℝ)) *
              ((m : ℝ) ^ (1 / 2 : ℝ) * ((m : ℝ) ^ (3 / 10 : ℝ))⁻¹)) *
              (((n : ℝ) ^ (-(1 / 5 : ℝ)))⁻¹ * (n : ℝ) ^ (3 / 10 : ℝ)) := by ring
        _ = 100 * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [hexp_m, hexp_n]; ring
    rw [← hlam_eq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwi hsqrt_m_pos.le)
      (inv_nonneg.mpr hsc_pos.le)
  have hpoly_gauss := stdGaussian_real_polytope_ge (Finset.univ : Finset (Fin n))
    aVec (fun _ ↦ lam) ha_norm hlam_ge1
  have hsp_closed : IsClosed (sc • spencerPolytope S) := by
    have hp : IsClosed (spencerPolytope S) := by
      rw [show spencerPolytope S = ⋂ i : Fin n, {x | |∑ j ∈ S i, x.ofLp j| ≤ 100 * √(n : ℝ)} by
        ext; simp]
      exact isClosed_iInter fun i ↦ isClosed_le (continuous_abs.comp (continuous_sum_coord (S i)))
        continuous_const
    rw [show sc • spencerPolytope S = (fun x ↦ sc⁻¹ • x) ⁻¹' spencerPolytope S by
      ext x; refine ⟨fun ⟨z, hz, hzx⟩ ↦ ?_, fun hx ↦ ⟨sc⁻¹ • x, hx, smul_inv_smul₀ hsc_pos.ne' x⟩⟩
      change sc⁻¹ • x ∈ spencerPolytope S; rwa [← hzx, inv_smul_smul₀ hsc_pos.ne']]
    exact hp.preimage (continuous_const_smul sc⁻¹)
  have hiso_eq : (stdGaussian U).real ((Subtype.val : U → _) ⁻¹' (sc • spencerPolytope S)) =
      (stdGaussian (EuclideanSpace ℝ (Fin m))).real
        (((Subtype.val : U → _) ∘ eU) ⁻¹' (sc • spencerPolytope S)) := by
    rw [← map_linearIsometryEquiv_stdGaussian eU, measureReal_def, measureReal_def,
      Measure.map_apply eU.continuous.measurable
        (hsp_closed.measurableSet.preimage continuous_subtype_val.measurable)]
    rfl
  rw [hm_eq, hiso_eq]
  refine le_trans ?_ (hpoly_gauss.trans (measureReal_mono hpoly_sub))
  refine Real.exp_le_exp.mpr ?_
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, neg_div]
  have hrate := spencer_exp_rate_le hm_pos hm_le_n
  dsimp only [lam]
  linarith

/-- **Spencer's $O(\sqrt{n})$ Discrepancy Theorem via Iterated Gaussian Projection**:
for every $n \in \mathbb{N}$ and $n$ subsets $S_1, \dots, S_n \subseteq \mathrm{Fin}\,n$, there
exists a full sign vector $\chi \colon \mathrm{Fin}\,n \to \mathbb{R}$ (`IsSignVector χ`) such that
$\bigl|\sum_{j \in S_i} \chi_j\bigr| \le \mathrm{spencerConst} \cdot \sqrt{n}$ for all
$i \in \mathrm{Fin}\,n$. -/
theorem exists_signVector_spencer_discrepancy_le {n : ℕ}
    (S : Fin n → Finset (Fin n)) :
    ∃ χ : Fin n → ℝ, IsSignVector χ ∧
      ∀ i : Fin n, |∑ j ∈ S i, χ j| ≤ spencerConst * √(n : ℝ) := by
  have hp_closed : IsClosed (spencerPolytope S) := by
    rw [show spencerPolytope S = ⋂ i : Fin n, {x | |∑ j ∈ S i, x.ofLp j| ≤ 100 * √(n : ℝ)} by
      ext; simp]
    exact isClosed_iInter fun i ↦ isClosed_le (continuous_abs.comp (continuous_sum_coord (S i)))
      continuous_const
  have hp_conv : Convex ℝ (spencerPolytope S) := fun x hx y hy a b ha hb hab i ↦ by
    simp only [mem_spencerPolytope_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hx hy ⊢
    exact (abs_add_le _ _).trans ((by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] :
      _ ≤ a * |∑ j ∈ S i, x.ofLp j| + b * |∑ j ∈ S i, y.ofLp j|).trans
      ((add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
        (mul_le_mul_of_nonneg_left (hy i) hb)).trans_eq (by rw [← add_mul, hab, one_mul])))
  have hp_sym : ∀ x ∈ spencerPolytope S, -x ∈ spencerPolytope S := fun x hx i ↦ by
    simpa [Finset.sum_neg_distrib] using hx i
  have hp_ne : (spencerPolytope S).Nonempty := ⟨0, fun _ ↦ by simp⟩
  obtain ⟨y, hy_sign, z, hz_P, rfl⟩ :=
    exists_signVector_mem_const_smul (by norm_num : (0 : ℝ) < 1 / 5)
      hp_ne hp_closed hp_conv hp_sym (stdGaussian_axisParallel_spencerPolytope_ge S)
  refine ⟨(constColoringBlowup (1 / 5) • z).ofLp, hy_sign, fun i ↦ ?_⟩
  have hc_pos := constColoringBlowup_pos (by norm_num : (0 : ℝ) < 1 / 5)
  simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, abs_mul, abs_of_pos hc_pos,
    spencerConst]
  calc constColoringBlowup (1 / 5) * |∑ j ∈ S i, z.ofLp j|
      ≤ constColoringBlowup (1 / 5) * (100 * √(n : ℝ)) :=
        mul_le_mul_of_nonneg_left (hz_P i) hc_pos.le
    _ = 100 * constColoringBlowup (1 / 5) * √(n : ℝ) := by ring

/-- Finset-family formulation of Spencer's $O(\sqrt{n})$ set-system discrepancy bound:
every family $\mathcal{A}$ of at most $n$ subsets of $\mathrm{Fin}\,n$ satisfies
$\mathrm{setDiscrepancy}(\mathcal{A}) \le \mathrm{spencerConst} \cdot \sqrt{n}$. -/
theorem setDiscrepancy_le_spencerConst_mul_sqrt {n : ℕ}
    (𝒜 : Finset (Finset (Fin n))) (hcard : 𝒜.card ≤ n) :
    setDiscrepancy (𝒜 : Set (Finset (Fin n))) ≤ spencerConst * √(n : ℝ) := by
  classical
  refine setDiscrepancy_le_of_hasSetDiscrepancyAtMost
    (mul_nonneg spencerConst_pos.le (Real.sqrt_nonneg _)) ?_
  rw [hasSetDiscrepancyAtMost_iff]
  rcases 𝒜.eq_empty_or_nonempty with rfl | h𝒜_ne
  · exact ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun _ hA ↦ False.elim (by simp at hA)⟩
  · let e𝒜 : Fin 𝒜.card ≃ 𝒜 := 𝒜.equivFin.symm
    let S : Fin n → Finset (Fin n) := fun i ↦
      if hi : (i : ℕ) < 𝒜.card then (e𝒜 ⟨i, hi⟩).1 else ∅
    obtain ⟨χ, hχ, hdisc⟩ := exists_signVector_spencer_discrepancy_le S
    refine ⟨χ, hχ, fun A hA ↦ ?_⟩
    have hA_mem : A ∈ 𝒜 := by simpa using hA
    let k : Fin 𝒜.card := e𝒜.symm ⟨A, hA_mem⟩
    let i : Fin n := ⟨k.1, k.2.trans_le hcard⟩
    have hSi : S i = A := by
      simp [S, i, k, k.2]
    rw [← hSi]; exact hdisc i

/-- Induced separation oracle on $\mathbb{R}^m$ for the linear-combination pullback
$Q = \{x \in \mathbb{R}^m : \sum_{i=1}^m x_i v_i \in K\}$ when $\overline{B}(0, r) \subseteq K$
($r > 0$), making $1$ query to `orc` per query. -/
noncomputable def SeparationOracle.linearCombo {n m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ} (hr0 : 0 < r)
    (hball : closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ K)
    (orc : SeparationOracle K)
    (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    SeparationOracle (linearComboCLM v ⁻¹' K) where
  query x := (orc.query (linearComboCLM v x)).map fun a ↦
    WithLp.toLp 2 (fun i : Fin m ↦ ⟪a, v i⟫)
  mem_of_none {x} hx := orc.mem_of_none (Option.map_eq_none_iff.mp hx)
  sep_of_some {x g} hx := by
    obtain ⟨a, hq, rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨ha_ne, hsep⟩ := orc.sep_of_some hq
    have hinner_eq : ∀ y : EuclideanSpace ℝ (Fin m),
        ⟪(WithLp.toLp 2 (fun i : Fin m ↦ ⟪a, v i⟫) : EuclideanSpace ℝ (Fin m)), y⟫ =
          ⟪a, linearComboCLM v y⟫ := fun y ↦ by
      rw [linearComboCLM_apply, inner_sum, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [RCLike.inner_apply, RCLike.conj_to_real, inner_smul_right]
    refine ⟨fun hg0 ↦ ?_, fun y hyQ ↦ ?_⟩
    · have h0_in : ⟪a, linearComboCLM v x⟫ = 0 := by
        rw [← hinner_eq x, hg0, inner_zero_left]
      have han : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
      let u : EuclideanSpace ℝ (Fin n) := (r * ‖a‖⁻¹) • a
      have hu_K : u ∈ K := by
        refine hball ?_
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (mul_pos hr0 (inv_pos.mpr han)), mul_assoc,
          inv_mul_cancel₀ han.ne', mul_one]
      have hle := hsep u hu_K
      rw [h0_in, inner_smul_right, real_inner_self_eq_norm_sq] at hle
      have hpos : 0 < r * ‖a‖⁻¹ * ‖a‖ ^ 2 := by positivity
      linarith
    · rw [hinner_eq y, hinner_eq x]
      exact hsep _ hyQ

/-- Query evaluation for the linear-combination pullback oracle `orc.linearCombo`. -/
@[simp]
theorem SeparationOracle.linearCombo_query {n m : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (orc : SeparationOracle K) {r : ℝ} (hr0 : 0 < r)
    (hball : closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ K)
    (v : Fin m → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin m)) :
    (orc.linearCombo hr0 hball v).query x =
      (orc.query (linearComboCLM v x)).map fun a ↦
        WithLp.toLp 2 (fun i : Fin m ↦ ⟪a, v i⟫) := by rfl

/-- Gaussian measure lower bound $\gamma_m(Q) \ge e^{-m / 500}$ for the vector-balancing pullback
$Q = \{x \in \mathbb{R}^m : \sum_{i=1}^m x_i v_i \in K\}$ when $\gamma_n(K) \ge e^{-m / 1000}$ and
$\|v_i\|_2 \le 1 / 40$. -/
theorem stdGaussian_vectorBalancing_pullback_ge {n m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_meas : MeasurableSet K)
    (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_gauss : Real.exp (-(m : ℝ) / 1000) ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real K)
    {v : Fin m → EuclideanSpace ℝ (Fin n)} (hv : ∀ i : Fin m, ‖v i‖ ≤ 1 / 40) :
    Real.exp (-(m : ℝ) / 500) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin m))).real (linearComboCLM v ⁻¹' K) := by
  have hv_sq : ∀ i : Fin m, ‖v i‖ ^ 2 ≤ 1 / 1600 := fun i ↦ by
    have h1 := hv i
    have hnn := norm_nonneg (v i)
    nlinarith
  have hpull := stdGaussian_linearCombo_preimage_ge hK_meas hK_conv hK_sym v hv_sq
  calc Real.exp (-(m : ℝ) / 500)
      ≤ Real.exp (-(m : ℝ) / 1000 + -(1 / 1600 : ℝ) * (m : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
    _ = Real.exp (-(m : ℝ) / 1000) * Real.exp (-(1 / 1600 : ℝ) * (m : ℝ)) := Real.exp_add _ _
    _ ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real K *
          Real.exp (-(1 / 1600 : ℝ) * (m : ℝ)) :=
        mul_le_mul_of_nonneg_right hK_gauss (Real.exp_pos _).le
    _ ≤ (stdGaussian (EuclideanSpace ℝ (Fin m))).real (linearComboCLM v ⁻¹' K) := hpull

/-- **Fractional Partial Vector Balancing via Gaussian Linear Pullback**:
for every closed convex origin-symmetric body $K \subseteq \mathbb{R}^n$ with
$\gamma_n(K) \ge e^{-m / 1000}$ and $v_1, \dots, v_m \in \mathbb{R}^n$ with
$\|v_i\|_2 \le 1 / 40$, there exists $y \in [-1, 1]^m$ satisfying
$\sum_{i=1}^m y_i v_i \in K$ and $|I^*(y)| \ge m / 9000$. -/
theorem exists_vectorBalancing_partialColoring {n m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_gauss : Real.exp (-(m : ℝ) / 1000) ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real K)
    {v : Fin m → EuclideanSpace ℝ (Fin n)} (hv : ∀ i : Fin m, ‖v i‖ ≤ 1 / 40) :
    ∃ y ∈ stdCube m,
      (∑ i : Fin m, y.ofLp i • v i) ∈ K ∧
      (m : ℝ) / 9000 ≤ ((tightCubeCoords y).card : ℝ) := by
  let Q : Set (EuclideanSpace ℝ (Fin m)) := linearComboCLM v ⁻¹' K
  have hQ_closed : IsClosed Q := hK_closed.preimage (linearComboCLM v).continuous
  have hQ_conv : Convex ℝ Q := hK_conv.linear_preimage (linearComboCLM v).toLinearMap
  have hQ_sym : ∀ x ∈ Q, -x ∈ Q := fun x hx ↦ by
    change linearComboCLM v (-x) ∈ K; rw [map_neg]; exact hK_sym _ hx
  have hQ_500 := stdGaussian_vectorBalancing_pullback_ge hK_closed.measurableSet
    hK_conv hK_sym hK_gauss hv
  obtain ⟨_, _, _, hδ_9000⟩ := rothvossDelta_bounds_9000 (by norm_num : (0 : ℝ) < 1 / 9000) le_rfl
  have hQ_gauss : Real.exp (-rothvossDelta (1 / 9000) * (m : ℝ)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin m))).real Q := by
    refine (Real.exp_le_exp.mpr ?_).trans hQ_500
    have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  obtain ⟨y, ⟨hyQ, hyC⟩, hy_tight⟩ := exists_mem_inter_stdCube_tightCubeCoords_ge
    (by norm_num : (0 : ℝ) < 1 / 9000) le_rfl hQ_closed hQ_conv hQ_sym hQ_gauss
  refine ⟨y, hyC, ?_, by linarith⟩
  simpa [Q, linearComboCLM_apply] using hyQ

end SpencerAndBalancing

end ProbabilityTheory

end
