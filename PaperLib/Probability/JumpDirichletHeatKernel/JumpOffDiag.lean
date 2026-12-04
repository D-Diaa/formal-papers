module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpTilting
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpKernelRealize
public import PaperLib.Probability.JumpDirichletHeatKernel.WholeSpaceAnnulus

/-!
# Global Ultracontractivity and Tilted `L¹ → L²` Bound for `pCan`

Establishes for the canonical whole-space density `pCan hadm`:
1. `pCan_le_jumpUltraL1LInfty`: global all-time bound
   `pCan hadm t x y ≤ C * jumpUltraL1LInfty β α d t` for all `t > 0`;
2. `exists_tilted_truncSemigroup_l1_to_l2`: tilted `L¹ → L²` Davies ultracontractivity
   for `truncCanSemigroup hadm hρ` on `↥(dirichletL2Submodule d Set.univ)`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Global All-Time Ultracontractive Bound for `pCan` -/

section GlobalUltracontractivity

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

lemma ballAvgSubmodule_univ_props (x₀ : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) :
    let u := ballAvgSubmodule isOpen_univ x₀ r
    0 < volume.real (Metric.ball x₀ r) ∧
      ((u.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        (Metric.ball x₀ r).indicator (fun _ ↦ (volume.real (Metric.ball x₀ r))⁻¹)) ∧
      ((0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        (u.1 : EuclideanSpace ℝ (Fin d) → ℝ)) ∧
      Integrable (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume ∧
      ∫ w, (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) w = 1 ∧
      ∫ w, |(u.1 : EuclideanSpace ℝ (Fin d) → ℝ) w| = 1 := by
  intro u
  have hVx_pos : 0 < volume.real (Metric.ball x₀ r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne
  have hu_ae : (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      (Metric.ball x₀ r).indicator (fun _ ↦ (volume.real (Metric.ball x₀ r))⁻¹) := by
    filter_upwards [ballAvgSubmodule_ae isOpen_univ x₀ r] with z hz
    simpa only [univ_inter] using hz
  have hu_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
    filter_upwards [hu_ae] with z hz
    change 0 ≤ (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) z
    rw [hz]
    exact Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr ENNReal.toReal_nonneg) z
  have hu_int : Integrable (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume := by
    have hi : Integrable
        ((Metric.ball x₀ r).indicator (fun _ ↦ (volume.real (Metric.ball x₀ r))⁻¹))
        volume :=
      (integrableOn_const measure_ball_lt_top.ne).integrable_indicator
        Metric.isOpen_ball.measurableSet
    exact hi.congr hu_ae.symm
  have hu_int_eq : ∫ w, (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) w = 1 := by
    rw [integral_congr_ae hu_ae, integral_indicator Metric.isOpen_ball.measurableSet,
      setIntegral_const, smul_eq_mul, mul_inv_cancel₀ hVx_pos.ne']
  have hu_l1 : ∫ w, |(u.1 : EuclideanSpace ℝ (Fin d) → ℝ) w| = 1 := by
    have habs : (fun w ↦ |(u.1 : EuclideanSpace ℝ (Fin d) → ℝ) w|) =ᵐ[volume]
        (Metric.ball x₀ r).indicator (fun _ ↦ (volume.real (Metric.ball x₀ r))⁻¹) := by
      filter_upwards [hu_ae] with w hw
      rw [hw]
      by_cases hwb : w ∈ Metric.ball x₀ r
      · simp [hwb, abs_of_nonneg (inv_nonneg.mpr hVx_pos.le)]
      · simp [hwb]
    rw [integral_congr_ae habs, integral_indicator Metric.isOpen_ball.measurableSet,
      setIntegral_const, smul_eq_mul, mul_inv_cancel₀ hVx_pos.ne']
  exact ⟨hVx_pos, hu_ae, hu_nn, hu_int, hu_int_eq, hu_l1⟩

lemma pCan_symm (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : pCan hadm t x y = pCan hadm t y x := by
  simp only [pCan_def]; exact pDCan_symm hadm Set.univ t x y

lemma pCan_le_of_ballAvg_inner_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {t B : ℝ} (ht : 0 < t) {x₀ y₀ : EuclideanSpace ℝ (Fin d)}
    (hinner : ∃ r₀ > 0, ∀ {r : ℝ}, 0 < r → r < r₀ →
      ⟪(dirichletSemigroup hadm isOpen_univ).op t (ballAvgSubmodule isOpen_univ x₀ r),
        ballAvgSubmodule isOpen_univ y₀ r⟫ ≤ B) :
    pCan hadm t x₀ y₀ ≤ B := by
  obtain ⟨r₀, hr₀, hinner_bd⟩ := hinner
  by_contra hlt
  push Not at hlt
  let ε : ℝ := (pCan hadm t x₀ y₀ - B) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
  have hcont_xy :
      ContinuousAt (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        pCan hadm t q.1 q.2) (y₀, x₀) := by
    have hcont3 := (continuousOn_pDCan hadm isOpen_univ (t, y₀, x₀)
      ⟨ht, trivial, trivial⟩).continuousAt
      ((isOpen_Ioi.prod (isOpen_univ.prod isOpen_univ)).mem_nhds ⟨ht, trivial, trivial⟩)
    have hmap : Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (t, q.1, q.2)) := by fun_prop
    exact hcont3.comp hmap.continuousAt
  obtain ⟨δ, hδ, hδ_bd⟩ := Metric.continuousAt_iff.mp hcont_xy ε hε
  let r : ℝ := min (δ / 2) (r₀ / 2)
  have hr : 0 < r := lt_min (half_pos hδ) (half_pos hr₀)
  have hr_lt_r₀ : r < r₀ := (min_le_right _ _).trans_lt (half_lt_self hr₀)
  have hr_lt_δ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  let u := ballAvgSubmodule isOpen_univ x₀ r
  let v := ballAvgSubmodule isOpen_univ y₀ r
  obtain ⟨hVx_pos, hu_ae, _, _, _, _⟩ := ballAvgSubmodule_univ_props x₀ hr
  obtain ⟨hVy_pos, hv_ae, _, _, _, _⟩ := ballAvgSubmodule_univ_props y₀ hr
  have hinner_le : ⟪(dirichletSemigroup hadm isOpen_univ).op t u, v⟫ ≤ B :=
    hinner_bd hr hr_lt_r₀
  have hlow_pt : ∀ z ∈ Metric.ball y₀ r,
      pCan hadm t x₀ y₀ - ε ≤ dirichletSemigroupRep hadm isOpen_univ t u z := by
    intro z hzB
    rw [← integral_pDCan_mul_eq_rep hadm isOpen_univ ht z u]
    have hae_w : (fun w ↦ pCan hadm t z w *
        (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) w) =ᵐ[volume]
        (Metric.ball x₀ r).indicator
          (fun w ↦ pCan hadm t z w * (volume.real (Metric.ball x₀ r))⁻¹) := by
      filter_upwards [hu_ae] with w hw
      rw [hw]
      by_cases hwb : w ∈ Metric.ball x₀ r <;> simp [hwb]
    have heq_w : ∫ w in Set.univ, pDCan hadm Set.univ t z w *
          (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) w =
        ∫ w in Metric.ball x₀ r,
          pCan hadm t z w * (volume.real (Metric.ball x₀ r))⁻¹ := by
      rw [setIntegral_univ, ← pCan_def hadm, integral_congr_ae hae_w,
        integral_indicator Metric.isOpen_ball.measurableSet]
    rw [heq_w]
    have hint_Bx : IntegrableOn (fun w ↦
        pCan hadm t z w * (volume.real (Metric.ball x₀ r))⁻¹)
        (Metric.ball x₀ r) volume := by
      have hloc := ((pDCan_memLp_two hadm isOpen_univ ht z).locallyIntegrable
        one_le_two).integrableOn_isCompact (isCompact_closedBall x₀ r)
        |>.mono_set Metric.ball_subset_closedBall
      exact hloc.mul_const _
    have hconst_le : ∫ _w in Metric.ball x₀ r,
          (pCan hadm t x₀ y₀ - ε) * (volume.real (Metric.ball x₀ r))⁻¹ ≤
        ∫ w in Metric.ball x₀ r,
          pCan hadm t z w * (volume.real (Metric.ball x₀ r))⁻¹ := by
      refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint_Bx
        Metric.isOpen_ball.measurableSet fun w hwB ↦ ?_
      have hdist : dist (z, w) (y₀, x₀) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨lt_trans (Metric.mem_ball.mp hzB) hr_lt_δ,
          lt_trans (Metric.mem_ball.mp hwB) hr_lt_δ⟩
      have hnear := hδ_bd hdist
      dsimp only at hnear
      rw [Real.dist_eq, pCan_symm hadm t y₀ x₀] at hnear
      have hge : pCan hadm t x₀ y₀ - ε ≤ pCan hadm t z w := by linarith [(abs_lt.mp hnear).1]
      exact mul_le_mul_of_nonneg_right hge (inv_nonneg.mpr hVx_pos.le)
    have hconst_eq : ∫ _w in Metric.ball x₀ r,
        (pCan hadm t x₀ y₀ - ε) * (volume.real (Metric.ball x₀ r))⁻¹ =
        pCan hadm t x₀ y₀ - ε := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, mul_assoc,
        inv_mul_cancel₀ hVx_pos.ne', mul_one]
    linarith
  have hinner_ge : pCan hadm t x₀ y₀ - ε ≤
      ⟪(dirichletSemigroup hadm isOpen_univ).op t u, v⟫ := by
    change _ ≤ ⟪((dirichletSemigroup hadm isOpen_univ).op t u).1, v.1⟫
    rw [dirichletL2_inner_eq]
    have hae_z : (fun z ↦ (((dirichletSemigroup hadm isOpen_univ).op t u).1 :
          EuclideanSpace ℝ (Fin d) → ℝ) z *
          (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) z) =ᵐ[volume]
        (Metric.ball y₀ r).indicator (fun z ↦
          dirichletSemigroupRep hadm isOpen_univ t u z *
            (volume.real (Metric.ball y₀ r))⁻¹) := by
      filter_upwards [dirichletSemigroupRep_ae_eq hadm isOpen_univ ht u, hv_ae] with z hz1 hz2
      rw [← hz1, hz2]
      by_cases hzb : z ∈ Metric.ball y₀ r <;> simp [hzb]
    have hint_prod := ((Lp.memLp ((dirichletSemigroup hadm isOpen_univ).op t u).1).integrable_mul
      (Lp.memLp v.1)).congr hae_z
    have hint_By : IntegrableOn (fun z ↦
        dirichletSemigroupRep hadm isOpen_univ t u z *
          (volume.real (Metric.ball y₀ r))⁻¹)
        (Metric.ball y₀ r) volume :=
      (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mp hint_prod
    have hconst_le : ∫ _z in Metric.ball y₀ r,
          (pCan hadm t x₀ y₀ - ε) * (volume.real (Metric.ball y₀ r))⁻¹ ≤
        ∫ z in Metric.ball y₀ r,
          dirichletSemigroupRep hadm isOpen_univ t u z *
            (volume.real (Metric.ball y₀ r))⁻¹ :=
      setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint_By
        Metric.isOpen_ball.measurableSet fun z hzB ↦
        mul_le_mul_of_nonneg_right (hlow_pt z hzB) (inv_nonneg.mpr hVy_pos.le)
    have hconst_eq : ∫ _z in Metric.ball y₀ r,
        (pCan hadm t x₀ y₀ - ε) * (volume.real (Metric.ball y₀ r))⁻¹ =
        pCan hadm t x₀ y₀ - ε := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, mul_assoc,
        inv_mul_cancel₀ hVy_pos.ne', mul_one]
    rw [integral_congr_ae hae_z, integral_indicator Metric.isOpen_ball.measurableSet]
    linarith
  have hcontr := hinner_ge.trans hinner_le
  dsimp only [ε] at hcontr
  linarith

/-- Global all-time ultracontractive upper bound for `pCan hadm`:
there exists `C > 0` such that `pCan hadm t x y ≤ C * jumpUltraL1LInfty β α d t`
for all `t > 0` and `x, y ∈ ℝ^d`. -/
theorem pCan_le_jumpUltraL1LInfty (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ x y : EuclideanSpace ℝ (Fin d),
      pCan hadm t x y ≤ C * jumpUltraL1LInfty β α d t := by
  obtain ⟨C, hC, hl1⟩ := dirichletSemigroup_l1_to_linfty_ae hadm
  refine ⟨C, hC, fun {t} ht x₀ y₀ ↦ ?_⟩
  refine pCan_le_of_ballAvg_inner_le hadm ht ⟨1, zero_lt_one, fun {r} hr _ ↦ ?_⟩
  let u := ballAvgSubmodule isOpen_univ x₀ r
  let v := ballAvgSubmodule isOpen_univ y₀ r
  obtain ⟨_, _, _, hu_int, _, hu_l1⟩ := ballAvgSubmodule_univ_props x₀ hr
  obtain ⟨_, _, hv_nn, hv_int, hv_int_eq, _⟩ := ballAvgSubmodule_univ_props y₀ hr
  have hl1_u := hl1 isOpen_univ ht u hu_int
  rw [hu_l1, mul_one] at hl1_u
  change ⟪((dirichletSemigroup hadm isOpen_univ).op t u).1, v.1⟫ ≤ _
  rw [dirichletL2_inner_eq]
  have hprod_int := (Lp.memLp ((dirichletSemigroup hadm isOpen_univ).op t u).1).integrable_mul
    (Lp.memLp v.1)
  calc ∫ z, (((dirichletSemigroup hadm isOpen_univ).op t u).1 :
          EuclideanSpace ℝ (Fin d) → ℝ) z * (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) z
      ≤ ∫ z, (C * jumpUltraL1LInfty β α d t) *
          (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) z := by
        refine integral_mono_ae hprod_int (hv_int.const_mul _) ?_
        filter_upwards [hl1_u, hv_nn] with z hz1 hz2
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hz1) hz2
    _ = C * jumpUltraL1LInfty β α d t * ∫ z, (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) z :=
        integral_const_mul _ _
    _ = C * jumpUltraL1LInfty β α d t := by rw [hv_int_eq, mul_one]

end GlobalUltracontractivity

/-! ### 2. Tilted `L¹ → L²` Bound for `truncCanSemigroup` -/

section TiltedTruncL1ToL2

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

lemma memLp_mul_bdd_local {w u : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hu : MemLp u 2 volume) (hw : Measurable w) (hB : 0 ≤ B) (hbd : ∀ x, |w x| ≤ B) :
    MemLp (fun x ↦ w x * u x) 2 volume := by
  refine (hu.const_mul B).mono (hw.aestronglyMeasurable.mul hu.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hB]
  exact mul_le_mul_of_nonneg_right (hbd x) (abs_nonneg _)

/-- Bounded multiplication operator by a bounded measurable weight $w$ on $L^2_0(\mathbb{R}^d)$. -/
noncomputable def mulWeightSub {w : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hw : Measurable w) (hB : 0 ≤ B) (hbd : ∀ x, |w x| ≤ B) :
    ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨(memLp_mul_bdd_local (Lp.memLp u.1) hw hB hbd).toLp
          (fun x ↦ w x * (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x), by
        rw [mem_dirichletL2Submodule_iff]
        exact ae_of_all _ fun _ hx ↦ absurd (mem_univ _) hx⟩
      map_add' := fun u v ↦ Subtype.ext (Lp.ext (by
        have hmem_u := memLp_mul_bdd_local (Lp.memLp u.1) hw hB hbd
        have hmem_v := memLp_mul_bdd_local (Lp.memLp v.1) hw hB hbd
        have hmem_uv := memLp_mul_bdd_local (Lp.memLp (u + v).1) hw hB hbd
        filter_upwards [MemLp.coeFn_toLp hmem_uv,
          Lp.coeFn_add (hmem_u.toLp _) (hmem_v.toLp _),
          MemLp.coeFn_toLp hmem_u, MemLp.coeFn_toLp hmem_v,
          Lp.coeFn_add u.1 v.1] with x hx1 hx2 hx3 hx4 hx5
        change (hmem_uv.toLp _ : _) x = _ at hx1
        rw [hx1]
        change _ = (((hmem_u.toLp _ + hmem_v.toLp _ : Lp ℝ 2 volume) : _)) x
        rw [hx2, Pi.add_apply, hx3, hx4]
        change w x * ((u.1 + v.1 : Lp ℝ 2 volume) : _) x = _
        rw [hx5, Pi.add_apply]; ring))
      map_smul' := fun c u ↦ Subtype.ext (Lp.ext (by
        have hmem_u := memLp_mul_bdd_local (Lp.memLp u.1) hw hB hbd
        have hmem_cu := memLp_mul_bdd_local (Lp.memLp (c • u).1) hw hB hbd
        filter_upwards [MemLp.coeFn_toLp hmem_cu,
          Lp.coeFn_smul c (hmem_u.toLp _), MemLp.coeFn_toLp hmem_u,
          Lp.coeFn_smul c u.1] with x hx1 hx2 hx3 hx4
        change (hmem_cu.toLp _ : _) x = _ at hx1
        rw [hx1, RingHom.id_apply]
        change _ = (((c • hmem_u.toLp _ : Lp ℝ 2 volume) : _)) x
        rw [hx2, Pi.smul_apply, smul_eq_mul, hx3]
        change w x * ((c • u.1 : Lp ℝ 2 volume) : _) x = _
        rw [hx4, Pi.smul_apply, smul_eq_mul]; ring)) }
    B
    (fun u ↦ by
      have hmem_u := memLp_mul_bdd_local (Lp.memLp u.1) hw hB hbd
      have hae := MemLp.coeFn_toLp hmem_u
      change ‖hmem_u.toLp (fun x ↦ w x * (u.1 : _) x)‖ ≤ B * ‖u.1‖
      have hle : ‖hmem_u.toLp (fun x ↦ w x * (u.1 : _) x)‖ ≤ ‖B • u.1‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [hae, Lp.coeFn_smul B u.1] with x hx1 hx2
        change ‖(hmem_u.toLp (fun x ↦ w x * (u.1 : _) x) : _) x‖ ≤ ‖(B • u.1 : _) x‖
        rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
          abs_mul, abs_of_nonneg hB]
        exact mul_le_mul_of_nonneg_right (hbd x) (abs_nonneg _)
      exact hle.trans (by rw [norm_smul, Real.norm_of_nonneg hB]))

lemma coeFn_mulWeightSub {w : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hw : Measurable w) (hB : 0 ≤ B) (hbd : ∀ x, |w x| ≤ B)
    (u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) :
    ((mulWeightSub hw hB hbd u).1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun x ↦ w x * (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x :=
  MemLp.coeFn_toLp (memLp_mul_bdd_local (Lp.memLp u.1) hw hB hbd)

private lemma abstract_tilted_l1_to_l2_ode {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (Ts : TauCeti.Semigroups.StronglyContinuousSemigroup H) (W : H →L[ℝ] H)
    (a θ κ_ode t : ℝ) (hθ : 0 < θ) (hκ : 0 < κ_ode) (ht : 0 < t)
    (h : Ts.domain)
    (hdiff : ∀ (s : ℝ), s ∈ Ioo 0 t →
      ∀ hv : Ts.realOperator s h.1 ∈ Ts.generator.domain,
        Real.exp (-a * s) *
            (2 * ⟪W (Ts.generator ⟨Ts.realOperator s h.1, hv⟩),
              W (Ts.realOperator s h.1)⟫ -
            a * ⟪W (Ts.realOperator s h.1), W (Ts.realOperator s h.1)⟫) ≤
          -κ_ode * (Real.exp (-a * s) *
            ⟪W (Ts.realOperator s h.1), W (Ts.realOperator s h.1)⟫) ^ (1 + θ)) :
    ⟪W (Ts.realOperator t h.1), W (Ts.realOperator t h.1)⟫ ≤
      Real.exp (a * t) * (θ * κ_ode * t) ^ (-1 / θ) := by
  let ψh : ℝ → ℝ := fun s ↦
    Real.exp (-a * s) * ⟪W (Ts.realOperator s h.1), W (Ts.realOperator s h.1)⟫
  have hcont : ContinuousOn ψh (Icc 0 t) := by
    have hS_cont : ContinuousOn (fun s ↦ W (Ts.realOperator s h.1)) (Icc 0 t) :=
      W.continuous.comp_continuousOn
        ((Ts.realOperator_continuousOn_Ici h.1).mono Icc_subset_Ici_self)
    have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (-a * s)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    exact hexp_cont.continuousOn.mul (hS_cont.inner hS_cont)
  have hnn : ∀ s ∈ Icc 0 t, 0 ≤ ψh s := fun s _ ↦
    mul_nonneg (Real.exp_nonneg _) real_inner_self_nonneg
  have hderiv : ∀ s ∈ Ioo 0 t,
      ∃ dv, HasDerivAt ψh dv s ∧ dv ≤ -κ_ode * ψh s ^ (1 + θ) := by
    intro s hs
    have hv : Ts.realOperator s h.1 ∈ Ts.generator.domain := by
      rw [Ts.generator_domain]; exact Ts.realOperator_mem_domain h.2
    have hd_u : HasDerivAt (fun r ↦ Ts.realOperator r h.1)
        (Ts.generator ⟨Ts.realOperator s h.1, hv⟩) s :=
      (Ts.realOperator_hasDerivWithinAt_Ici h hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
    have hd_Wu : HasDerivAt (fun r ↦ W (Ts.realOperator r h.1))
        (W (Ts.generator ⟨Ts.realOperator s h.1, hv⟩)) s :=
      W.hasFDerivAt.comp_hasDerivAt s hd_u
    have hd_sq := hd_Wu.inner ℝ hd_Wu
    have hd_exp : HasDerivAt (fun r ↦ Real.exp (-a * r)) (-a * Real.exp (-a * s)) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ -a * r) (-a) s := by
        simpa using (hasDerivAt_id s).const_mul (-a)
      simpa [mul_comm] using h1.exp
    have hd_all : HasDerivAt ψh
        (Real.exp (-a * s) *
          (2 * ⟪W (Ts.generator ⟨Ts.realOperator s h.1, hv⟩),
            W (Ts.realOperator s h.1)⟫ -
          a * ⟪W (Ts.realOperator s h.1), W (Ts.realOperator s h.1)⟫)) s := by
      refine (hd_exp.mul hd_sq).congr_deriv ?_
      have hcomm : ⟪W (Ts.realOperator s h.1),
            W (Ts.generator ⟨Ts.realOperator s h.1, hv⟩)⟫ =
          ⟪W (Ts.generator ⟨Ts.realOperator s h.1, hv⟩),
            W (Ts.realOperator s h.1)⟫ := real_inner_comm _ _
      rw [hcomm]; ring
    exact ⟨_, hd_all, hdiff s hs hv⟩
  have hdecay := power_ode_decay_le hθ hκ hcont hnn (fun s hs _ ↦ hderiv s hs) ht le_rfl
  have hψt : ⟪W (Ts.realOperator t h.1), W (Ts.realOperator t h.1)⟫ =
      Real.exp (a * t) * ψh t := by
    dsimp only [ψh]
    rw [← mul_assoc, ← Real.exp_add, show a * t + -a * t = 0 by ring, Real.exp_zero, one_mul]
  rw [hψt]
  exact mul_le_mul_of_nonneg_left hdecay (Real.exp_nonneg _)

private lemma zero_inner_map {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T W : H →L[ℝ] H) {x : H} (hx : x = 0) :
    ⟪W (T x), W (T x)⟫ = 0 := by
  subst hx; simp

private lemma abstract_tilted_l1_to_l2_dom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (Ts : TauCeti.Semigroups.StronglyContinuousSemigroup H) (W : H →L[ℝ] H)
    {d : ℕ} {α ρ C_N M_Γ M_L1 I₀ t : ℝ}
    (hd_pos : (0 : ℝ) < d) (hα : 0 < α) (hρ : 0 < ρ)
    (hCN_pos : 0 < C_N) (hI₀_pos : 0 < I₀) (ht : 0 < t)
    (h : Ts.domain)
    (hstep : ∀ (s : ℝ), s ∈ Ioo 0 t →
      ∀ hv : Ts.realOperator s h.1 ∈ Ts.generator.domain,
        Real.exp (-(2 * (min 1 ρ) ^ (-α) + M_Γ) * s) *
            (2 * ⟪W (Ts.generator ⟨Ts.realOperator s h.1, hv⟩),
                W (Ts.realOperator s h.1)⟫ -
              (2 * (min 1 ρ) ^ (-α) + M_Γ) *
                ⟪W (Ts.realOperator s h.1), W (Ts.realOperator s h.1)⟫) ≤
          -(2 * C_N⁻¹ * (Real.exp (M_L1 * t) * I₀) ^ (-(2 * α / (d : ℝ)))) *
            (Real.exp (-(2 * (min 1 ρ) ^ (-α) + M_Γ) * s) *
              ⟪W (Ts.realOperator s h.1), W (Ts.realOperator s h.1)⟫) ^ (1 + α / (d : ℝ))) :
    let θ : ℝ := α / (d : ℝ)
    let C₀ : ℝ := (2 * θ / C_N) ^ (-1 / θ)
    ⟪W (Ts.realOperator t h.1), W (Ts.realOperator t h.1)⟫ ≤
      C₀ * t ^ (-(d : ℝ) / α) *
        Real.exp ((2 * (min 1 ρ) ^ (-α) + M_Γ + 2 * M_L1) * t) * I₀ ^ 2 := by
  intro θ C₀
  have _ := hρ
  have hθ_pos : 0 < θ := div_pos hα hd_pos
  let a_ode : ℝ := 2 * (min 1 ρ) ^ (-α) + M_Γ
  let I_max : ℝ := Real.exp (M_L1 * t) * I₀
  have hImax_pos : 0 < I_max := mul_pos (Real.exp_pos _) hI₀_pos
  let κ_ode : ℝ := 2 * C_N⁻¹ * I_max ^ (-(2 * α / (d : ℝ)))
  have hκ_pos : 0 < κ_ode :=
    mul_pos (mul_pos zero_lt_two (inv_pos.mpr hCN_pos)) (Real.rpow_pos_of_pos hImax_pos _)
  have hode := abstract_tilted_l1_to_l2_ode Ts W a_ode θ κ_ode t hθ_pos hκ_pos ht h hstep
  have hrhs : (θ * κ_ode * t) ^ (-1 / θ) = C₀ * t ^ (-(d : ℝ) / α) * I_max ^ 2 := by
    have hfac : θ * κ_ode * t = (2 * θ / C_N) * t * I_max ^ (-(2 * θ)) := by
      dsimp only [κ_ode, θ]
      rw [show 2 * α / (d : ℝ) = 2 * (α / (d : ℝ)) by ring]; ring
    rw [hfac, Real.mul_rpow (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hθ_pos.le)
        hCN_pos.le) ht.le) (Real.rpow_nonneg hImax_pos.le _),
      Real.mul_rpow (div_nonneg (mul_nonneg zero_le_two hθ_pos.le) hCN_pos.le) ht.le,
      ← Real.rpow_mul hImax_pos.le]
    have he1 : -1 / θ = -(d : ℝ) / α := by
      dsimp only [θ]; field_simp [hd_pos.ne', hα.ne']
    have he2 : -(2 * θ) * (-1 / θ) = (2 : ℕ) := by
      push_cast; field_simp [hθ_pos.ne']
    have hC₀_eq : (2 * θ / C_N) ^ (-1 / θ) = C₀ := rfl
    rw [he2, Real.rpow_natCast, hC₀_eq, he1]
  have hImax_sq : I_max ^ 2 = Real.exp (2 * M_L1 * t) * I₀ ^ 2 := by
    dsimp only [I_max]
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  calc ⟪W (Ts.realOperator t h.1), W (Ts.realOperator t h.1)⟫
      ≤ Real.exp (a_ode * t) * (θ * κ_ode * t) ^ (-1 / θ) := hode
    _ = Real.exp (a_ode * t) * (C₀ * t ^ (-(d : ℝ) / α) *
          (Real.exp (2 * M_L1 * t) * I₀ ^ 2)) := by rw [hrhs, hImax_sq]
    _ = C₀ * t ^ (-(d : ℝ) / α) * (Real.exp (a_ode * t) * Real.exp (2 * M_L1 * t)) *
          I₀ ^ 2 := by ring
    _ = C₀ * t ^ (-(d : ℝ) / α) * Real.exp ((a_ode + 2 * M_L1) * t) * I₀ ^ 2 := by
        rw [← Real.exp_add]; congr 3; ring

private lemma neg_truncatedJumpForm_davies_le_local
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ) {φ v₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Mφ Lφ M_Γ : ℝ} (hLφ : 0 ≤ Lφ)
    (hφ_bdd : ∀ x, |φ x| ≤ Mφ)
    (hφ_lip : ∀ x h, |φ (x + h) - φ x| ≤ Lφ * ‖h‖)
    (hM_Γ_bd : ∀ x, ∫ h in Metric.closedBall 0 ρ,
      daviesJumpGauge (φ (x + h) - φ x) * stableLikeJumpKernel β α ψ κ x (x + h) ≤ M_Γ)
    (hv₀_mem2 : MemLp v₀ 2 volume)
    (hv₀_dom : v₀ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    -truncatedJumpForm β α ψ κ ρ v₀
        (fun x ↦ Real.exp (φ x) * (Real.exp (φ x) * v₀ x)) ≤
      -truncatedJumpForm β α ψ κ ρ (fun x ↦ Real.exp (φ x) * v₀ x)
        (fun x ↦ Real.exp (φ x) * v₀ x) +
      M_Γ * ∫ x, (Real.exp (φ x) * v₀ x) ^ 2 := by
  have hψ := hadm.hasTemperingProfile
  have hκ_has := hadm.hasEllipticHolderJumpCoeff
  have hexp_lip := lipschitzWith_exp_comp_aux hLφ hφ_bdd hφ_lip
  have hexp_bdd : ∀ x, |Real.exp (φ x)| ≤ Real.exp Mφ := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hφ_bdd x))
  let u₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (φ x) * v₀ x
  obtain ⟨hu₀_mem2, hu₀_dom⟩ := mem_nonlocalEuclideanDirichletDomain_mul_lip hadm
    (Real.exp_nonneg Mφ) hexp_lip hexp_bdd hv₀_mem2 hv₀_dom
  let w₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (φ x) * u₀ x
  obtain ⟨_, hw₀_dom⟩ := mem_nonlocalEuclideanDirichletDomain_mul_lip hadm
    (Real.exp_nonneg Mφ) hexp_lip hexp_bdd hu₀_mem2 hu₀_dom
  have hJ_nn : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      0 ≤ truncatedJumpKernel β α ψ κ ρ q.1 q.2 := fun q ↦
    truncatedJumpKernel_nonneg hψ hκ_has ρ q.1 q.2
  have hint_vw : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (v₀ q.1 - v₀ q.2) * (w₀ q.1 - w₀ q.2) *
        truncatedJumpKernel β α ψ κ ρ q.1 q.2) (volume.prod volume) := by
    have hfull := integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain
      hψ hκ_has hv₀_dom hw₀_dom
    rw [Set.univ_prod_univ, integrableOn_univ] at hfull
    refine hfull.norm.mono'
      ((((hv₀_dom.1.comp measurable_fst).sub (hv₀_dom.1.comp measurable_snd)).mul
        ((hw₀_dom.1.comp measurable_fst).sub (hw₀_dom.1.comp measurable_snd))).mul
        (measurable_truncatedJumpKernel hψ hκ_has ρ)).aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    dsimp only [w₀, u₀]
    simp_rw [Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (hJ_nn q),
      abs_of_nonneg (stableLikeJumpKernel_nonneg hψ hκ_has q.1 q.2)]
    exact mul_le_mul_of_nonneg_left
      (truncatedJumpKernel_le_full hψ hκ_has ρ q.1 q.2) (by positivity)
  have hint_uu : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u₀ q.1 - u₀ q.2) * (u₀ q.1 - u₀ q.2) *
        truncatedJumpKernel β α ψ κ ρ q.1 q.2) (volume.prod volume) := by
    have hfull := integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain
      hψ hκ_has hu₀_dom hu₀_dom
    rw [Set.univ_prod_univ, integrableOn_univ] at hfull
    refine hfull.norm.mono'
      ((((hu₀_dom.1.comp measurable_fst).sub (hu₀_dom.1.comp measurable_snd)).mul
        ((hu₀_dom.1.comp measurable_fst).sub (hu₀_dom.1.comp measurable_snd))).mul
        (measurable_truncatedJumpKernel hψ hκ_has ρ)).aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    dsimp only [u₀]
    simp_rw [Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (hJ_nn q),
      abs_of_nonneg (stableLikeJumpKernel_nonneg hψ hκ_has q.1 q.2)]
    exact mul_le_mul_of_nonneg_left
      (truncatedJumpKernel_le_full hψ hκ_has ρ q.1 q.2) (by positivity)
  have hgauge_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦
      daviesJumpGauge (φ q.1 - φ q.2) * truncatedJumpKernel β α ψ κ ρ q.1 q.2) :=
    (continuous_daviesJumpGauge.measurable.comp
      (((lipschitzWith_of_diff_bound_aux hLφ hφ_lip).continuous.measurable.comp
          measurable_fst).sub
        ((lipschitzWith_of_diff_bound_aux hLφ hφ_lip).continuous.measurable.comp
          measurable_snd))).mul (measurable_truncatedJumpKernel hψ hκ_has ρ)
  have hslice_le : ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun y ↦ daviesJumpGauge (φ x - φ y) *
        truncatedJumpKernel β α ψ κ ρ x y) volume ∧
      ∫ y, daviesJumpGauge (φ x - φ y) * truncatedJumpKernel β α ψ κ ρ x y ≤ M_Γ := by
    intro x
    have hpre : (fun h : EuclideanSpace ℝ (Fin d) ↦ x + h) ⁻¹' {y | ‖x - y‖ ≤ ρ} =
        Metric.closedBall 0 ρ := by
      ext h
      simp only [Set.mem_preimage, Set.mem_ofPred, Metric.mem_closedBall, dist_zero_right]
      rw [show x - (x + h) = -h by abel, norm_neg]
    have hmeas_set : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | ‖x - y‖ ≤ ρ} :=
      (isClosed_le (continuous_const.sub continuous_id).norm continuous_const).measurableSet
    have hmp := measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin d))) x
    obtain ⟨L₃, _, _, hκ⟩ := (hasEllipticHolderJumpCoeff_iff α κ).mp hκ_has
    obtain ⟨_, _, hball2⟩ := radialProfile_ball_rpow_bound hadm hadm.alpha_lt_two
    have hρ1 : 0 < ρ + 1 := by linarith
    have hb2_int := (hball2 hρ1).1.mono_set
      (Metric.closedBall_subset_ball (by linarith : ρ < ρ + 1))
    let Cg : ℝ := L₃ * (Real.exp (Lφ * ρ) * Lφ) ^ 2
    have hint_B : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
        daviesJumpGauge (φ (x + h) - φ x) * stableLikeJumpKernel β α ψ κ x (x + h))
        (Metric.closedBall 0 ρ) volume := by
      have hmeas_J : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦
          stableLikeJumpKernel β α ψ κ x (x + h)) := by
        have heq : (fun h ↦ stableLikeJumpKernel β α ψ κ x (x + h)) =
            fun h ↦ κ x (x + h) * stableLikeRadialProfile β d α ψ ‖h‖ := by
          ext h; rw [stableLikeJumpKernel_apply, show x - (x + h) = -h by abel, norm_neg]
        rw [heq]
        exact (hκ.measurable_uncurry.comp (measurable_const.prodMk
          (measurable_const.add measurable_id))).mul
          ((measurable_stableLikeRadialProfile d α hψ).comp continuous_norm.measurable)
      have hmeas_h : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦
          daviesJumpGauge (φ (x + h) - φ x) * stableLikeJumpKernel β α ψ κ x (x + h)) :=
        (continuous_daviesJumpGauge.measurable.comp
          (((lipschitzWith_of_diff_bound_aux hLφ hφ_lip).continuous.measurable.comp
            (measurable_const.add measurable_id)).sub measurable_const)).mul hmeas_J
      refine (hb2_int.const_mul Cg).mono' hmeas_h.aestronglyMeasurable ?_
      refine (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).mpr
        (ae_of_all _ fun h hh ↦ ?_)
      have hhρ : ‖h‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hh
      have hJ_le : stableLikeJumpKernel β α ψ κ x (x + h) ≤
          L₃ * stableLikeRadialProfile β d α ψ ‖h‖ := by
        rw [stableLikeJumpKernel_apply, show x - (x + h) = -h by abel, norm_neg]
        exact mul_le_mul_of_nonneg_right (hκ.le_upper _ _)
          (stableLikeRadialProfile_nonneg d α hψ ‖h‖)
      have hg_le : daviesJumpGauge (φ (x + h) - φ x) ≤
          (Real.exp (Lφ * ρ) * Lφ) ^ 2 * ‖h‖ ^ 2 := by
        have h1 : daviesJumpGauge (φ (x + h) - φ x) ≤ (Real.exp (Lφ * ‖h‖) - 1) ^ 2 := by
          calc daviesJumpGauge (φ (x + h) - φ x)
              ≤ daviesJumpGauge (Lφ * ‖h‖) := daviesJumpGauge_mono_abs (by
                rw [abs_of_nonneg (mul_nonneg hLφ (norm_nonneg h))]; exact hφ_lip x h)
            _ = (Real.exp (Lφ * ‖h‖) - 1) ^ 2 := by
                rw [daviesJumpGauge_apply, abs_of_nonneg (mul_nonneg hLφ (norm_nonneg h))]
        have hexp_le : Real.exp (Lφ * ‖h‖) - 1 ≤ Real.exp (Lφ * ρ) * (Lφ * ‖h‖) := by
          let u := Lφ * ‖h‖
          have hu0 : 0 ≤ u := mul_nonneg hLφ (norm_nonneg h)
          have huρ : u ≤ Lφ * ρ := mul_le_mul_of_nonneg_left hhρ hLφ
          rcases eq_or_lt_of_le hu0 with h0 | hu_pos
          · dsimp only [u] at h0; rw [← h0]; simp
          · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hu_pos
              Real.continuous_exp.continuousOn (fun r _ ↦ Real.hasDerivAt_exp r)
            rw [Real.exp_zero, sub_zero, eq_div_iff hu_pos.ne'] at hslope
            have hce : Real.exp c ≤ Real.exp (Lφ * ρ) :=
              Real.exp_le_exp.mpr (hc.2.le.trans huρ)
            dsimp only [u] at hslope hu0 huρ
            nlinarith
        refine h1.trans ?_
        have hsq := pow_le_pow_left₀ (sub_nonneg.mpr (Real.one_le_exp
          (mul_nonneg hLφ (norm_nonneg h)))) hexp_le 2
        linarith [show (Real.exp (Lφ * ρ) * (Lφ * ‖h‖)) ^ 2 =
          (Real.exp (Lφ * ρ) * Lφ) ^ 2 * ‖h‖ ^ 2 by ring]
      rw [Real.norm_of_nonneg (mul_nonneg (daviesJumpGauge_nonneg _)
        (stableLikeJumpKernel_nonneg hψ hκ_has x (x + h))), Real.rpow_two]
      calc daviesJumpGauge (φ (x + h) - φ x) * stableLikeJumpKernel β α ψ κ x (x + h)
          ≤ ((Real.exp (Lφ * ρ) * Lφ) ^ 2 * ‖h‖ ^ 2) *
              (L₃ * stableLikeRadialProfile β d α ψ ‖h‖) :=
            mul_le_mul hg_le hJ_le (stableLikeJumpKernel_nonneg hψ hκ_has _ _)
              (by positivity)
        _ = Cg * (‖h‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖h‖) := by
            dsimp only [Cg]; ring
    have hint_y_on : IntegrableOn (fun y ↦ daviesJumpGauge (φ x - φ y) *
        stableLikeJumpKernel β α ψ κ x y) {y | ‖x - y‖ ≤ ρ} volume := by
      rw [← hpre] at hint_B
      exact (hmp.integrableOn_comp_preimage (measurableEmbedding_addLeft x)).mp
        (hint_B.congr_fun (fun h _ ↦ by
          dsimp only; rw [← daviesJumpGauge_neg (φ (x + h) - φ x)]
          congr 1; congr 1; ring)
        (by rw [hpre]; exact Metric.isClosed_closedBall.measurableSet))
    have hrew_y : (fun y ↦ daviesJumpGauge (φ x - φ y) *
        truncatedJumpKernel β α ψ κ ρ x y) =
        {y | ‖x - y‖ ≤ ρ}.indicator (fun y ↦ daviesJumpGauge (φ x - φ y) *
          stableLikeJumpKernel β α ψ κ x y) := by
      ext y; rw [truncatedJumpKernel_def]
      by_cases hy : ‖x - y‖ ≤ ρ <;> simp [hy]
    refine ⟨?_, ?_⟩
    · rw [hrew_y]; exact hint_y_on.integrable_indicator hmeas_set
    · rw [hrew_y, integral_indicator hmeas_set,
        ← hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft x), hpre]
      have hcongr : ∫ h in Metric.closedBall 0 ρ,
          daviesJumpGauge (φ x - φ (x + h)) * stableLikeJumpKernel β α ψ κ x (x + h) =
          ∫ h in Metric.closedBall 0 ρ,
          daviesJumpGauge (φ (x + h) - φ x) * stableLikeJumpKernel β α ψ κ x (x + h) := by
        refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun h _ ↦ ?_
        rw [← daviesJumpGauge_neg (φ (x + h) - φ x)]
        congr 1; congr 1; ring
      rw [hcongr]; exact hM_Γ_bd x
  have hint_G1 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      u₀ q.1 ^ 2 * (daviesJumpGauge (φ q.1 - φ q.2) *
        truncatedJumpKernel β α ψ κ ρ q.1 q.2)) (volume.prod volume) := by
    refine (integrable_prod_iff ?_).mpr ⟨?_, ?_⟩
    · exact ((hu₀_dom.1.comp measurable_fst).pow_const 2).mul hgauge_meas
        |>.aestronglyMeasurable
    · exact ae_of_all _ fun x ↦ (hslice_le x).1.const_mul (u₀ x ^ 2)
    · have hu₀_sq : Integrable (fun x ↦ u₀ x ^ 2) volume := hu₀_mem2.integrable_sq
      refine (hu₀_sq.const_mul M_Γ).mono' ?_ (ae_of_all _ fun x ↦ ?_)
      · exact ((((hu₀_dom.1.comp measurable_fst).pow_const 2).mul
          hgauge_meas).norm.stronglyMeasurable.integral_prod_right).aestronglyMeasurable
      · have hnn_y : ∀ y, 0 ≤ u₀ x ^ 2 * (daviesJumpGauge (φ x - φ y) *
            truncatedJumpKernel β α ψ κ ρ x y) := fun y ↦
          mul_nonneg (sq_nonneg _) (mul_nonneg (daviesJumpGauge_nonneg _)
            (truncatedJumpKernel_nonneg hψ hκ_has ρ x y))
        have hnorm_eq : ∫ y, ‖u₀ x ^ 2 * (daviesJumpGauge (φ x - φ y) *
            truncatedJumpKernel β α ψ κ ρ x y)‖ =
            u₀ x ^ 2 * ∫ y, daviesJumpGauge (φ x - φ y) *
              truncatedJumpKernel β α ψ κ ρ x y := by
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun y ↦ Real.norm_of_nonneg (hnn_y y))
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm_eq,
          mul_comm M_Γ]
        exact mul_le_mul_of_nonneg_left (hslice_le x).2 (sq_nonneg _)
  have hint_G2 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      u₀ q.2 ^ 2 * (daviesJumpGauge (φ q.1 - φ q.2) *
        truncatedJumpKernel β α ψ κ ρ q.1 q.2)) (volume.prod volume) := by
    have hswap := Measure.measurePreserving_swap
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    have h1 := hswap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding
      (g := fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        u₀ q.1 ^ 2 * (daviesJumpGauge (φ q.1 - φ q.2) *
          truncatedJumpKernel β α ψ κ ρ q.1 q.2))
    have h2 := h1.mpr hint_G1
    exact h2.congr (ae_of_all _ fun q ↦ by
      dsimp only [Function.comp_def, Prod.swap]
      rw [truncatedJumpKernel_symm hκ_has ρ q.2 q.1, ← daviesJumpGauge_neg (φ q.2 - φ q.1)]
      congr 2; congr 1; ring)
  have hG_bound : ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (u₀ q.1 ^ 2 + u₀ q.2 ^ 2) / 2 *
        (daviesJumpGauge (φ q.1 - φ q.2) * truncatedJumpKernel β α ψ κ ρ q.1 q.2)
        ∂(volume.prod volume) ≤ M_Γ * ∫ x, u₀ x ^ 2 := by
    have hG1_le : ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        u₀ q.1 ^ 2 * (daviesJumpGauge (φ q.1 - φ q.2) *
          truncatedJumpKernel β α ψ κ ρ q.1 q.2) ∂(volume.prod volume) ≤
        M_Γ * ∫ x, u₀ x ^ 2 := by
      rw [integral_prod _ hint_G1, ← integral_const_mul]
      refine integral_mono_ae
        hint_G1.integral_prod_left (hu₀_mem2.integrable_sq.const_mul M_Γ)
        (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [integral_const_mul, mul_comm M_Γ]
      exact mul_le_mul_of_nonneg_left (hslice_le x).2 (sq_nonneg _)
    have hG2_eq : ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        u₀ q.2 ^ 2 * (daviesJumpGauge (φ q.1 - φ q.2) *
          truncatedJumpKernel β α ψ κ ρ q.1 q.2) ∂(volume.prod volume) =
        ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        u₀ q.1 ^ 2 * (daviesJumpGauge (φ q.1 - φ q.2) *
          truncatedJumpKernel β α ψ κ ρ q.1 q.2) ∂(volume.prod volume) := by
      have hswap := Measure.measurePreserving_swap
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      rw [← hswap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding]
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      dsimp only [Prod.swap]
      rw [truncatedJumpKernel_symm hκ_has ρ q.2 q.1, ← daviesJumpGauge_neg (φ q.2 - φ q.1)]
      congr 2; congr 1; ring
    have havg : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (u₀ q.1 ^ 2 + u₀ q.2 ^ 2) / 2 *
          (daviesJumpGauge (φ q.1 - φ q.2) * truncatedJumpKernel β α ψ κ ρ q.1 q.2)) =
        fun q ↦ (1 / 2 : ℝ) * (u₀ q.1 ^ 2 * (daviesJumpGauge (φ q.1 - φ q.2) *
            truncatedJumpKernel β α ψ κ ρ q.1 q.2) +
          u₀ q.2 ^ 2 * (daviesJumpGauge (φ q.1 - φ q.2) *
            truncatedJumpKernel β α ψ κ ρ q.1 q.2)) := by
      ext q; ring
    rw [havg, integral_const_mul, integral_add hint_G1 hint_G2, hG2_eq]
    linarith
  have hint_Gavg : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u₀ q.1 ^ 2 + u₀ q.2 ^ 2) / 2 *
        (daviesJumpGauge (φ q.1 - φ q.2) * truncatedJumpKernel β α ψ κ ρ q.1 q.2))
      (volume.prod volume) :=
    ((hint_G1.add hint_G2).const_mul (1 / 2 : ℝ)).congr (ae_of_all _ fun q ↦ by
      dsimp only [Pi.add_apply]; ring)
  rw [truncatedJumpForm_def, truncatedJumpForm_def, ← integral_neg, ← integral_neg]
  have hint_vw_neg : Integrable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        -((v₀ q.1 - v₀ q.2) * (w₀ q.1 - w₀ q.2) *
          truncatedJumpKernel β α ψ κ ρ q.1 q.2))
      (volume.prod volume) := hint_vw.neg
  have hint_uu_neg : Integrable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        -((u₀ q.1 - u₀ q.2) * (u₀ q.1 - u₀ q.2) *
          truncatedJumpKernel β α ψ κ ρ q.1 q.2))
      (volume.prod volume) := hint_uu.neg
  have hmono : ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      -((v₀ q.1 - v₀ q.2) * (w₀ q.1 - w₀ q.2) * truncatedJumpKernel β α ψ κ ρ q.1 q.2)
      ∂(volume.prod volume) ≤
      ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (-((u₀ q.1 - u₀ q.2) * (u₀ q.1 - u₀ q.2) *
          truncatedJumpKernel β α ψ κ ρ q.1 q.2) +
        (u₀ q.1 ^ 2 + u₀ q.2 ^ 2) / 2 *
          (daviesJumpGauge (φ q.1 - φ q.2) * truncatedJumpKernel β α ψ κ ρ q.1 q.2))
      ∂(volume.prod volume) := by
    refine integral_mono_ae hint_vw_neg (hint_uu_neg.add hint_Gavg) (ae_of_all _ fun q ↦ ?_)
    have hv_eq : ∀ z, v₀ z = Real.exp (-φ z) * u₀ z := fun z ↦ by
      dsimp only [u₀]
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hw_eq : ∀ z, w₀ z = Real.exp (φ z) * u₀ z := fun _ ↦ rfl
    have hpt := neg_cks_tilt_le_neg_sub_sq_add (u₀ q.1) (u₀ q.2) (φ q.1) (φ q.2)
    have hmul := mul_le_mul_of_nonneg_right hpt (hJ_nn q)
    have hL : -((v₀ q.1 - v₀ q.2) * (w₀ q.1 - w₀ q.2) *
        truncatedJumpKernel β α ψ κ ρ q.1 q.2) =
        (-(Real.exp (-φ q.1) * u₀ q.1 - Real.exp (-φ q.2) * u₀ q.2) *
          (Real.exp (φ q.1) * u₀ q.1 - Real.exp (φ q.2) * u₀ q.2)) *
          truncatedJumpKernel β α ψ κ ρ q.1 q.2 := by
      rw [hv_eq q.1, hv_eq q.2, hw_eq q.1, hw_eq q.2]; ring
    have hR : -((u₀ q.1 - u₀ q.2) * (u₀ q.1 - u₀ q.2) *
        truncatedJumpKernel β α ψ κ ρ q.1 q.2) +
        (u₀ q.1 ^ 2 + u₀ q.2 ^ 2) / 2 *
          (daviesJumpGauge (φ q.1 - φ q.2) * truncatedJumpKernel β α ψ κ ρ q.1 q.2) =
        (-(u₀ q.1 - u₀ q.2) ^ 2 +
          (u₀ q.1 ^ 2 + u₀ q.2 ^ 2) / 2 * daviesJumpGauge (φ q.1 - φ q.2)) *
          truncatedJumpKernel β α ψ κ ρ q.1 q.2 := by ring
    linarith
  rw [integral_add hint_uu_neg hint_Gavg] at hmono
  linarith

private lemma linearPMap_apply_eq_offdiag {H : Type*} [AddCommGroup H] [Module ℝ H]
    {A B : H →ₗ.[ℝ] H} (hAB : A = B) {x : H} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst hAB; rfl

private lemma inner_mulWeightSub_symm
    {w : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hw : Measurable w) (hB : 0 ≤ B) (hbd : ∀ x, |w x| ≤ B)
    (a b : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪mulWeightSub hw hB hbd a, b⟫ = ⟪a, mulWeightSub hw hB hbd b⟫ := by
  change ⟪(mulWeightSub hw hB hbd a).1, b.1⟫ = ⟪a.1, (mulWeightSub hw hB hbd b).1⟫
  rw [dirichletL2_inner_eq, dirichletL2_inner_eq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulWeightSub hw hB hbd a, coeFn_mulWeightSub hw hB hbd b] with x h1 h2
  rw [h1, h2]; ring

private lemma tilted_trunc_gen_inner_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ)
    (Tρ : TauCeti.Semigroups.StronglyContinuousSemigroup
      (↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))))
    (W : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    (hT_gen : Tρ.generator = truncGenerator hadm hρ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {Mφ Lφ M_Γ : ℝ}
    (hLφ : 0 ≤ Lφ) (hφ_bdd : ∀ x, |φ x| ≤ Mφ)
    (hφ_lip : ∀ x h, |φ (x + h) - φ x| ≤ Lφ * ‖h‖)
    (hM_Γ_bd : ∀ x, ∫ h in Metric.closedBall 0 ρ,
      daviesJumpGauge (φ (x + h) - φ x) * stableLikeJumpKernel β α ψ κ x (x + h) ≤ M_Γ)
    (hW_symm : ∀ a b, ⟪W a, b⟫ = ⟪a, W b⟫)
    (hW_ae : ∀ u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))),
      ((W u).1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        fun x ↦ Real.exp (φ x) * (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x)
    {v : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hv_dom_T : v ∈ Tρ.generator.domain) :
    ∃ u₀ : EuclideanSpace ℝ (Fin d) → ℝ,
      u₀ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
      MemLp u₀ 2 volume ∧
      (u₀ =ᵐ[volume]
        fun x ↦ Real.exp (φ x) * (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) ∧
      (⟪W v, W v⟫ = ∫ x, u₀ x ^ 2) ∧
      2 * ⟪W (Tρ.generator ⟨v, hv_dom_T⟩), W v⟫ ≤
        -truncatedJumpForm β α ψ κ ρ u₀ u₀ + M_Γ * ⟪W v, W v⟫ := by
  have hexp_lip := lipschitzWith_exp_comp_aux hLφ hφ_bdd hφ_lip
  have hexp_meas : Measurable (fun x ↦ Real.exp (φ x)) := hexp_lip.continuous.measurable
  have hexp_bdd : ∀ x, |Real.exp (φ x)| ≤ Real.exp Mφ := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hφ_bdd x))
  have hv_mem : v ∈ (truncGenerator hadm hρ).domain := by
    rw [← hT_gen]; exact hv_dom_T
  have hv_memS : v ∈ (dirichletGenerator hadm isOpen_univ).domain := by
    simpa only [truncGenerator_domain] using hv_mem
  obtain ⟨zv, hzv_fst, _⟩ := dirichletGenerator_variational hadm isOpen_univ ⟨v, hv_memS⟩
  have hv_mem2 : MemLp (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) 2 volume := Lp.memLp v.1
  let v₀ := hv_mem2.aestronglyMeasurable.mk (v.1 : EuclideanSpace ℝ (Fin d) → ℝ)
  have hv₀_meas : Measurable v₀ :=
    hv_mem2.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hv₀_ae : v₀ =ᵐ[volume] (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) :=
    hv_mem2.aestronglyMeasurable.ae_eq_mk.symm
  have hv₀_mem2 : MemLp v₀ 2 volume := hv_mem2.ae_eq hv₀_ae.symm
  have hv₀_dom : v₀ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
    have hv_dom_fst := (dirichletFormSpace_mem_nonlocalDomain hadm zv).1
    have hv_ae' : v₀ =ᵐ[volume] ((dirichletFormFst hadm Set.univ zv).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) := by rwa [hzv_fst]
    exact (mem_nonlocalEuclideanDirichletDomain_of_ae_eq hadm hv_dom_fst hv₀_meas hv_ae').1
  let u₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (φ x) * v₀ x
  have hu₀_meas : Measurable u₀ := hexp_meas.mul hv₀_meas
  have hu₀_pair := mem_nonlocalEuclideanDirichletDomain_mul_lip hadm
    (Real.exp_nonneg Mφ) hexp_lip hexp_bdd hv₀_mem2 hv₀_dom
  have hu₀_mem2 : MemLp u₀ 2 volume := hu₀_pair.1
  have hu₀_dom : u₀ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := hu₀_pair.2
  let w₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (φ x) * u₀ x
  have hw₀_meas : Measurable w₀ := hexp_meas.mul hu₀_meas
  have hw₀_dom : w₀ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    (mem_nonlocalEuclideanDirichletDomain_mul_lip hadm
      (Real.exp_nonneg Mφ) hexp_lip hexp_bdd hu₀_mem2 hu₀_dom).2
  have hu₀_ae_v : u₀ =ᵐ[volume] fun x ↦ Real.exp (φ x) * (v.1 : _) x :=
    hv₀_ae.mono fun x hx ↦ by dsimp only [u₀]; rw [hx]
  have hu₀_ae_Wv : u₀ =ᵐ[volume] ((W v).1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
    filter_upwards [hu₀_ae_v, hW_ae v] with x h1 h2
    rw [h2, h1]
  have hw₀_ae : w₀ =ᵐ[volume] ((W (W v)).1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
    filter_upwards [hu₀_ae_Wv, hW_ae (W v)] with x h1 h2
    dsimp only [w₀]; rw [h2, h1]
  obtain ⟨zw, hzw⟩ :=
    mem_range_dirichletFormFst_univ_of_mem_nonlocalDomain hadm hw₀_dom hw₀_ae
  have hgen_eq : 2 * ⟪W (Tρ.generator ⟨v, hv_dom_T⟩), W v⟫ =
      -truncatedJumpForm β α ψ κ ρ v₀ w₀ := by
    rw [hW_symm, linearPMap_apply_eq_offdiag hT_gen hv_dom_T hv_mem]
    have hw₀_ae' : w₀ =ᵐ[volume] ((dirichletFormFst hadm Set.univ zw).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) := by rwa [hzw]
    rw [← hzw]
    have hform := inner_truncGenerator_eq_neg_half_truncatedJumpForm hadm hρ
      ⟨v, hv_mem⟩ zw hv₀_meas hw₀_meas hv₀_ae hw₀_ae'
    rw [hform]; ring
  have hsq_eq : ⟪W v, W v⟫ = ∫ x, u₀ x ^ 2 := by
    change ⟪(W v).1, (W v).1⟫ = _
    rw [dirichletL2_inner_eq]
    refine integral_congr_ae ?_
    filter_upwards [hu₀_ae_Wv] with x hx
    rw [hx, sq]
  refine ⟨u₀, hu₀_dom, hu₀_mem2, hu₀_ae_v, hsq_eq, ?_⟩
  rw [hgen_eq, hsq_eq]
  exact neg_truncatedJumpForm_davies_le_local hadm hρ hLφ hφ_bdd hφ_lip hM_Γ_bd
    hv₀_mem2 hv₀_dom

private lemma abstract_tilted_ode_diff_step
    {d : ℕ} {α ρ C_N I_max M_Γ s : ℝ} (E_form E_s G_s : ℝ)
    (hd : 0 < (d : ℝ)) (hα : 0 < α) (hρ : 0 < ρ)
    (hCN : 0 < C_N) (hImax : 0 < I_max) (hM_Γ : 0 ≤ M_Γ) (hs0 : 0 ≤ s)
    (hE_form_nn : 0 ≤ E_form) (hE_s_nn : 0 ≤ E_s)
    (hcks : 2 * G_s ≤ -E_form + M_Γ * E_s)
    (hnash : E_s ^ (1 + α / (d : ℝ)) ≤
      C_N * ((1 / 2 : ℝ) * E_form + (min 1 ρ) ^ (-α) * E_s) * I_max ^ (2 * α / (d : ℝ))) :
    Real.exp (-(2 * (min 1 ρ) ^ (-α) + M_Γ) * s) *
        (2 * G_s - (2 * (min 1 ρ) ^ (-α) + M_Γ) * E_s) ≤
      -(2 * C_N⁻¹ * I_max ^ (-(2 * α / (d : ℝ)))) *
        (Real.exp (-(2 * (min 1 ρ) ^ (-α) + M_Γ) * s) * E_s) ^ (1 + α / (d : ℝ)) := by
  let a_ode : ℝ := 2 * (min 1 ρ) ^ (-α) + M_Γ
  let κ_ode : ℝ := 2 * C_N⁻¹ * I_max ^ (-(2 * α / (d : ℝ)))
  change Real.exp (-a_ode * s) * (2 * G_s - a_ode * E_s) ≤
    -κ_ode * (Real.exp (-a_ode * s) * E_s) ^ (1 + α / (d : ℝ))
  have hθ : 0 < α / (d : ℝ) := div_pos hα hd
  have hκ : 0 < κ_ode := by positivity
  have hmin_pos : 0 < min 1 ρ := lt_min zero_lt_one hρ
  have hEs_nn : 0 ≤ (1 / 2 : ℝ) * E_form + (min 1 ρ) ^ (-α) * E_s :=
    add_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg hmin_pos.le _) hE_s_nn)
  have hEs_ge : C_N⁻¹ * I_max ^ (-(2 * α / (d : ℝ))) * E_s ^ (1 + α / (d : ℝ)) ≤
      (1 / 2 : ℝ) * E_form + (min 1 ρ) ^ (-α) * E_s := by
    have hprod_pos : 0 < C_N * I_max ^ (2 * α / (d : ℝ)) := by positivity
    have h1 : E_s ^ (1 + α / (d : ℝ)) ≤
        (C_N * I_max ^ (2 * α / (d : ℝ))) *
          ((1 / 2 : ℝ) * E_form + (min 1 ρ) ^ (-α) * E_s) :=
      hnash.trans_eq (by ring)
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hprod_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hprod_pos.ne', one_mul] at h2
    refine le_trans ?_ h2
    rw [mul_inv, ← Real.rpow_neg hImax.le]
  have ha_nn : 0 ≤ a_ode := by
    dsimp only [a_ode]
    exact add_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hmin_pos.le _)) hM_Γ
  have hexp_ge :
      (Real.exp (-a_ode * s) * E_s) ^ (1 + α / (d : ℝ)) ≤
      Real.exp (-a_ode * s) * E_s ^ (1 + α / (d : ℝ)) := by
    rw [Real.mul_rpow (Real.exp_nonneg _) hE_s_nn, ← Real.exp_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hE_s_nn _)
    have h0 : 0 ≤ a_ode * s := mul_nonneg ha_nn hs0
    exact Real.exp_le_exp.mpr (by nlinarith only [h0, hθ])
  have hstep1 : 2 * G_s - a_ode * E_s ≤
      -2 * ((1 / 2 : ℝ) * E_form + (min 1 ρ) ^ (-α) * E_s) := by
    dsimp only [a_ode]
    exact (sub_le_sub_right hcks _).trans_eq (by ring)
  have halg : κ_ode * (Real.exp (-a_ode * s) * E_s ^ (1 + α / (d : ℝ))) =
      2 * Real.exp (-a_ode * s) *
        (C_N⁻¹ * I_max ^ (-(2 * α / (d : ℝ))) * E_s ^ (1 + α / (d : ℝ))) := by
    dsimp only [κ_ode]; ring
  calc Real.exp (-a_ode * s) * (2 * G_s - a_ode * E_s)
      ≤ Real.exp (-a_ode * s) *
          (-2 * ((1 / 2 : ℝ) * E_form + (min 1 ρ) ^ (-α) * E_s)) :=
        mul_le_mul_of_nonneg_left hstep1 (Real.exp_nonneg _)
    _ = -(2 * Real.exp (-a_ode * s) *
          ((1 / 2 : ℝ) * E_form + (min 1 ρ) ^ (-α) * E_s)) := by ring
    _ ≤ -(2 * Real.exp (-a_ode * s) *
          (C_N⁻¹ * I_max ^ (-(2 * α / (d : ℝ))) * E_s ^ (1 + α / (d : ℝ)))) :=
        neg_le_neg (mul_le_mul_of_nonneg_left hEs_ge
          (mul_nonneg zero_le_two (Real.exp_nonneg _)))
    _ = -(κ_ode * (Real.exp (-a_ode * s) * E_s ^ (1 + α / (d : ℝ)))) := by rw [← halg]
    _ ≤ -(κ_ode * (Real.exp (-a_ode * s) * E_s) ^ (1 + α / (d : ℝ))) :=
        neg_le_neg (mul_le_mul_of_nonneg_left hexp_ge hκ.le)
    _ = -κ_ode * (Real.exp (-a_ode * s) * E_s) ^ (1 + α / (d : ℝ)) := by ring

private lemma tilted_trunc_ode_step_abs (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ)
    (Tρ : TauCeti.Semigroups.StronglyContinuousSemigroup
      (↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))))
    (W : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    (hT_gen : Tρ.generator = truncGenerator hadm hρ)
    (hT_nn : ∀ {r : ℝ}, 0 ≤ r →
      ∀ {u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))},
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) →
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        ((Tρ.realOperator r u).1 : EuclideanSpace ℝ (Fin d) → ℝ))
    {C_N : ℝ} (hCN_pos : 0 < C_N)
    (hNash : ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ),
      u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ →
      MemLp u 2 volume → Integrable u volume →
      (∫ x, u x ^ 2) ^ (1 + α / (d : ℝ)) ≤
        C_N * ((1 / 2 : ℝ) * truncatedJumpForm β α ψ κ ρ u u +
          (min 1 ρ) ^ (-α) * ∫ x, u x ^ 2) * (∫ x, |u x|) ^ (2 * α / (d : ℝ)))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {Mφ Lφ M_Γ M_L1 : ℝ}
    (hLφ : 0 ≤ Lφ) (hM_Γ : 0 ≤ M_Γ) (hM_L1 : 0 ≤ M_L1)
    (hφ_bdd : ∀ x, |φ x| ≤ Mφ)
    (hφ_lip : ∀ x h, |φ (x + h) - φ x| ≤ Lφ * ‖h‖)
    (hM_Γ_bd : ∀ x, ∫ h in Metric.closedBall 0 ρ,
      daviesJumpGauge (φ (x + h) - φ x) * stableLikeJumpKernel β α ψ κ x (x + h) ≤ M_Γ)
    (hW_symm : ∀ a b, ⟪W a, b⟫ = ⟪a, W b⟫)
    (hW_ae : ∀ u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))),
      ((W u).1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        fun x ↦ Real.exp (φ x) * (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x)
    {t : ℝ} {h : Tρ.domain}
    (hT_exp : ∀ {r : ℝ}, 0 ≤ r →
      Integrable (fun x ↦ Real.exp (φ x) *
        ((Tρ.realOperator r h.1).1 : EuclideanSpace ℝ (Fin d) → ℝ) x) volume ∧
      ∫ x, Real.exp (φ x) *
          ((Tρ.realOperator r h.1).1 : EuclideanSpace ℝ (Fin d) → ℝ) x ≤
        Real.exp (M_L1 * r) *
          ∫ x, Real.exp (φ x) * (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x)
    (hh_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hI₀_pos : 0 < ∫ x, Real.exp (φ x) * (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x)
    {s : ℝ} (hs : s ∈ Ioo 0 t)
    (hv : Tρ.realOperator s h.1 ∈ Tρ.generator.domain) :
    Real.exp (-(2 * (min 1 ρ) ^ (-α) + M_Γ) * s) *
        (2 * ⟪W (Tρ.generator ⟨Tρ.realOperator s h.1, hv⟩),
            W (Tρ.realOperator s h.1)⟫ -
          (2 * (min 1 ρ) ^ (-α) + M_Γ) *
            ⟪W (Tρ.realOperator s h.1), W (Tρ.realOperator s h.1)⟫) ≤
      -(2 * C_N⁻¹ * (Real.exp (M_L1 * t) *
          ∫ x, Real.exp (φ x) * (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) ^
            (-(2 * α / (d : ℝ)))) *
        (Real.exp (-(2 * (min 1 ρ) ^ (-α) + M_Γ) * s) *
          ⟪W (Tρ.realOperator s h.1), W (Tρ.realOperator s h.1)⟫) ^ (1 + α / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hadm.one_le_dim
  have hImax_pos : 0 < Real.exp (M_L1 * t) *
      ∫ x, Real.exp (φ x) * (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x :=
    mul_pos (Real.exp_pos _) hI₀_pos
  have hgen := @tilted_trunc_gen_inner_le d β α ψ κ hadm ρ hρ Tρ W hT_gen φ Mφ Lφ M_Γ
    hLφ hφ_bdd hφ_lip hM_Γ_bd hW_symm hW_ae (Tρ.realOperator s h.1) hv
  rcases hgen with ⟨u₀, hu₀_dom, hu₀_mem2, hu₀_ae, hsq_eq, hcks⟩
  have hTs_exp := hT_exp hs.1.le
  have hTs_nn := hT_nn hs.1.le hh_nn
  have hu₀_int : Integrable u₀ volume := hTs_exp.1.congr hu₀_ae.symm
  have hu₀_abs_le : ∫ x, |u₀ x| ≤ Real.exp (M_L1 * t) *
      ∫ x, Real.exp (φ x) * (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    have h1 : ∫ x, |u₀ x| =
        ∫ x, Real.exp (φ x) * ((Tρ.realOperator s h.1).1 : _) x := by
      refine integral_congr_ae ?_
      filter_upwards [hu₀_ae, hTs_nn] with x h1 h2
      rw [h1, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) h2)]
    rw [h1]
    calc ∫ x, Real.exp (φ x) * ((Tρ.realOperator s h.1).1 : _) x
        ≤ Real.exp (M_L1 * s) *
            ∫ x, Real.exp (φ x) * (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := hTs_exp.2
      _ ≤ Real.exp (M_L1 * t) *
            ∫ x, Real.exp (φ x) * (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x :=
          mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hM_L1)) hI₀_pos.le
  have hNash_u := hNash u₀ hu₀_dom hu₀_mem2 hu₀_int
  have hI1_pow : (∫ x, |u₀ x|) ^ (2 * α / (d : ℝ)) ≤
      (Real.exp (M_L1 * t) *
        ∫ x, Real.exp (φ x) *
          (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ (2 * α / (d : ℝ)) :=
    Real.rpow_le_rpow (integral_nonneg fun _ ↦ abs_nonneg _) hu₀_abs_le
      (div_nonneg (mul_nonneg zero_le_two hadm.alpha_pos.le) hd_pos.le)
  have hE_form_nn : 0 ≤ truncatedJumpForm β α ψ κ ρ u₀ u₀ :=
    truncatedJumpForm_self_nonneg hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff ρ u₀
  have hmin_pos : 0 < min 1 ρ := lt_min zero_lt_one hρ
  have hEs_nn : 0 ≤ (1 / 2 : ℝ) * truncatedJumpForm β α ψ κ ρ u₀ u₀ +
      (min 1 ρ) ^ (-α) * ∫ x, u₀ x ^ 2 :=
    add_nonneg (mul_nonneg one_half_pos.le hE_form_nn)
      (mul_nonneg (Real.rpow_nonneg hmin_pos.le _) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hNash_I :
      ⟪W (Tρ.realOperator s h.1), W (Tρ.realOperator s h.1)⟫ ^ (1 + α / (d : ℝ)) ≤
      C_N * ((1 / 2 : ℝ) * truncatedJumpForm β α ψ κ ρ u₀ u₀ +
        (min 1 ρ) ^ (-α) * ⟪W (Tρ.realOperator s h.1), W (Tρ.realOperator s h.1)⟫) *
        (Real.exp (M_L1 * t) *
          ∫ x, Real.exp (φ x) * (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) ^
            (2 * α / (d : ℝ)) := by
    rw [hsq_eq]
    exact hNash_u.trans (mul_le_mul_of_nonneg_left hI1_pow (mul_nonneg hCN_pos.le hEs_nn))
  exact abstract_tilted_ode_diff_step
    (truncatedJumpForm β α ψ κ ρ u₀ u₀)
    ⟪W (Tρ.realOperator s h.1), W (Tρ.realOperator s h.1)⟫
    ⟪W (Tρ.generator ⟨Tρ.realOperator s h.1, hv⟩), W (Tρ.realOperator s h.1)⟫
    hd_pos hadm.alpha_pos hρ hCN_pos hImax_pos hM_Γ hs.1.le
    hE_form_nn real_inner_self_nonneg hcks hNash_I

private lemma tilted_trunc_l1_to_l2_abs
    {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) {ρ : ℝ} (hρ : 0 < ρ)
    (Tρ : TauCeti.Semigroups.StronglyContinuousSemigroup
      (↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))))
    (W : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    {C_N : ℝ} (hCN_pos : 0 < C_N)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {Mφ K₀ Lφ M_Γ M_L1 : ℝ}
    (hLφ : 0 ≤ Lφ)
    (hφ_bdd : ∀ x, |φ x| ≤ Mφ)
    (hφ_supp : ∀ x, K₀ ≤ ‖x‖ → φ x = 0)
    (hφ_lip : ∀ x h, |φ (x + h) - φ x| ≤ Lφ * ‖h‖)
    (hW_ae : ∀ u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))),
      ((W u).1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        fun x ↦ Real.exp (φ x) * (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x)
    {t : ℝ} (ht : 0 < t)
    (hstep : ∀ {h : Tρ.domain},
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) →
      Integrable (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume →
      0 < ∫ x, Real.exp (φ x) * (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x →
      ∀ {s : ℝ}, s ∈ Ioo 0 t →
      ∀ hv : Tρ.realOperator s h.1 ∈ Tρ.generator.domain,
      Real.exp (-(2 * (min 1 ρ) ^ (-α) + M_Γ) * s) *
          (2 * ⟪W (Tρ.generator ⟨Tρ.realOperator s h.1, hv⟩),
              W (Tρ.realOperator s h.1)⟫ -
            (2 * (min 1 ρ) ^ (-α) + M_Γ) *
              ⟪W (Tρ.realOperator s h.1), W (Tρ.realOperator s h.1)⟫) ≤
        -(2 * C_N⁻¹ * (Real.exp (M_L1 * t) *
            ∫ x, Real.exp (φ x) * (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) ^
              (-(2 * α / (d : ℝ)))) *
          (Real.exp (-(2 * (min 1 ρ) ^ (-α) + M_Γ) * s) *
            ⟪W (Tρ.realOperator s h.1), W (Tρ.realOperator s h.1)⟫) ^ (1 + α / (d : ℝ)))
    {g : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hg_int : Integrable (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume)
    (havg_fn : ∀ {ε : ℝ}, 0 < ε →
      let h := (1 / ε) • ∫ s in Ioc 0 ε, Tρ.realOperator s g
      ((0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        (h.1 : EuclideanSpace ℝ (Fin d) → ℝ)) ∧
      Integrable (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume ∧
      ∫ x, (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x ≤
        ∫ x, (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) :
    let θ : ℝ := α / (d : ℝ)
    let C₀ : ℝ := (2 * θ / C_N) ^ (-1 / θ)
    ∫ x, (Real.exp (φ x) *
        ((Tρ.realOperator t g).1 : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 ≤
      C₀ * t ^ (-(d : ℝ) / α) *
        Real.exp ((2 * (min 1 ρ) ^ (-α) + M_Γ + 2 * M_L1) * t) *
        (∫ x, Real.exp (φ x) * (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 := by
  intro θ C₀
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hθ_pos : 0 < θ := div_pos hα hd_pos
  have hexp_lip := lipschitzWith_exp_comp_aux hLφ hφ_bdd hφ_lip
  have hexp_cont : Continuous (fun x ↦ Real.exp (φ x)) := hexp_lip.continuous
  have hexp_bdd : ∀ x, |Real.exp (φ x)| ≤ Real.exp Mφ := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hφ_bdd x))
  have hW_sq :
      ∀ u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))),
      ⟪W u, W u⟫ =
        ∫ x, (Real.exp (φ x) * (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 := by
    intro u
    change ⟪(W u).1, (W u).1⟫ = _
    rw [dirichletL2_inner_eq]
    refine integral_congr_ae ?_
    filter_upwards [hW_ae u] with x hx
    rw [hx, sq]
  rw [← hW_sq (Tρ.realOperator t g)]
  let a_ode : ℝ := 2 * (min 1 ρ) ^ (-α) + M_Γ
  have hC₀_pos : 0 < C₀ :=
    Real.rpow_pos_of_pos (div_pos (mul_pos zero_lt_two hθ_pos) hCN_pos) _
  have hdom : ∀ (h : Tρ.domain),
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) →
      Integrable (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume →
      ⟪W (Tρ.realOperator t h.1), W (Tρ.realOperator t h.1)⟫ ≤
        C₀ * t ^ (-(d : ℝ) / α) * Real.exp ((a_ode + 2 * M_L1) * t) *
          (∫ x, Real.exp (φ x) * (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 := by
    intro h hh_nn hh_int
    let I₀ : ℝ := ∫ x, Real.exp (φ x) * (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x
    have hI₀_nn : 0 ≤ I₀ := integral_nonneg_of_ae (hh_nn.mono fun x hx ↦
      mul_nonneg (Real.exp_nonneg _) hx)
    rcases eq_or_lt_of_le hI₀_nn with hI₀_zero | hI₀_pos
    · have hhe_int : Integrable (fun x ↦ Real.exp (φ x) * (h.1.1 : _) x) volume :=
        hh_int.bdd_mul (c := Real.exp Mφ) hexp_cont.measurable.aestronglyMeasurable
          (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hexp_bdd x)
      have hh_zero : (fun x ↦ Real.exp (φ x) * (h.1.1 : _) x) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (hh_nn.mono fun x hx ↦ mul_nonneg (Real.exp_nonneg _) hx) hhe_int).mp hI₀_zero.symm
      have hh_eq0 : h.1 = 0 := by
        refine Subtype.ext (Lp.ext ?_)
        have h1 : (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] 0 :=
          hh_zero.mono fun x hx ↦ by
            have hne : Real.exp (φ x) ≠ 0 := (Real.exp_pos _).ne'
            exact (mul_eq_zero.mp hx).resolve_left hne
        exact h1.trans (Lp.coeFn_zero ℝ 2 volume).symm
      rw [zero_inner_map (Tρ.realOperator t) W hh_eq0]
      exact mul_nonneg
        (mul_nonneg (mul_nonneg hC₀_pos.le (Real.rpow_nonneg ht.le _)) (Real.exp_nonneg _))
        (sq_nonneg _)
    · exact abstract_tilted_l1_to_l2_dom Tρ W hd_pos hα hρ hCN_pos hI₀_pos ht h
        (fun s hs hv ↦ hstep hh_nn hh_int hI₀_pos hs hv)
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let gSeq : ℕ → ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun n ↦ (1 / ε n) • ∫ s in Ioc 0 (ε n), Tρ.realOperator s g
  have hg_dom : ∀ n, gSeq n ∈ Tρ.domain := fun n ↦
    Tρ.domain.smul_mem (1 / ε n) (Tρ.integral_orbit_mem_domain g (ε n))
  have hg_lim : Tendsto gSeq atTop (nhds g) := by
    have hε_tend : Tendsto ε atTop (nhdsWithin 0 (Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun n ↦ by rw [mem_Ioi]; dsimp only [ε]; positivity)
    exact (Tρ.tendsto_average_orbit_zero g).comp hε_tend
  have hw₀_mem2 : MemLp (fun x ↦ Real.exp (φ x) - 1) 2 volume := by
    have hcont : Continuous (fun x ↦ Real.exp (φ x) - 1) := hexp_cont.sub continuous_const
    have hsupp : HasCompactSupport (fun x ↦ Real.exp (φ x) - 1) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 K₀)
        fun x hx ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt; push Not at hlt
      exact hx (by dsimp only; rw [hφ_supp x hlt.le, Real.exp_zero, sub_self])
    exact hcont.memLp_of_hasCompactSupport hsupp
  let w₀Sub : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨hw₀_mem2.toLp (fun x ↦ Real.exp (φ x) - 1), by
      rw [mem_dirichletL2Submodule_iff]
      exact ae_of_all _ fun _ hx ↦ absurd (mem_univ _) hx⟩
  have hw₀_ae : (fun x ↦ Real.exp (φ x) - 1) =ᵐ[volume]
      (w₀Sub.1 : EuclideanSpace ℝ (Fin d) → ℝ) := (MemLp.coeFn_toLp hw₀_mem2).symm
  have hexp_split :
      ∀ (u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))),
      Integrable (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume →
      ∫ x, Real.exp (φ x) * (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x =
        (∫ x, (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) + ⟪u, w₀Sub⟫ := by
    intro u hu_int
    have h1 : ⟪u, w₀Sub⟫ = ∫ x, (Real.exp (φ x) - 1) * (u.1 : _) x := by
      change ⟪u.1, w₀Sub.1⟫ = _
      rw [dirichletL2_inner_eq]
      refine integral_congr_ae ?_
      filter_upwards [hw₀_ae] with x hx
      rw [← hx, mul_comm]
    have hint_diff : Integrable (fun x ↦ (Real.exp (φ x) - 1) * (u.1 : _) x) volume :=
      hu_int.bdd_mul (c := Real.exp Mφ + 1)
        (hexp_cont.sub continuous_const).measurable.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_sub (Real.exp (φ x)) 1).trans (add_le_add (hexp_bdd x) (by norm_num)))
    rw [h1, ← integral_add hu_int hint_diff]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hbound_n :
      ∀ n, ⟪W (Tρ.realOperator t (gSeq n)), W (Tρ.realOperator t (gSeq n))⟫ ≤
      C₀ * t ^ (-(d : ℝ) / α) * Real.exp ((a_ode + 2 * M_L1) * t) *
        ((∫ x, (g.1 : _) x) + ⟪gSeq n, w₀Sub⟫) ^ 2 := fun n ↦ by
    have hε_pos : 0 < ε n := by dsimp only [ε]; positivity
    obtain ⟨h1, h2, h3⟩ := havg_fn hε_pos
    have hd_n := hdom ⟨gSeq n, hg_dom n⟩ h1 h2
    have hnn_int : 0 ≤ ∫ x, Real.exp (φ x) * ((gSeq n).1 : _) x :=
      integral_nonneg_of_ae (h1.mono fun x hx ↦ mul_nonneg (Real.exp_nonneg _) hx)
    have hle_int : ∫ x, Real.exp (φ x) * ((gSeq n).1 : _) x ≤
        (∫ x, (g.1 : _) x) + ⟪gSeq n, w₀Sub⟫ := by
      rw [hexp_split (gSeq n) h2]; linarith
    have hsq := pow_le_pow_left₀ hnn_int hle_int 2
    exact hd_n.trans (mul_le_mul_of_nonneg_left hsq (mul_nonneg
      (mul_nonneg hC₀_pos.le (Real.rpow_nonneg ht.le _)) (Real.exp_nonneg _)))
  have hLHS_lim : Tendsto (fun n ↦
      ⟪W (Tρ.realOperator t (gSeq n)), W (Tρ.realOperator t (gSeq n))⟫) atTop
      (nhds ⟪W (Tρ.realOperator t g), W (Tρ.realOperator t g)⟫) := by
    have hWT : Tendsto (fun n ↦ W (Tρ.realOperator t (gSeq n))) atTop
        (nhds (W (Tρ.realOperator t g))) :=
      (W.continuous.comp (Tρ.realOperator t).continuous).tendsto g |>.comp hg_lim
    exact hWT.inner hWT
  have hRHS_lim : Tendsto (fun n ↦
      C₀ * t ^ (-(d : ℝ) / α) * Real.exp ((a_ode + 2 * M_L1) * t) *
        ((∫ x, (g.1 : _) x) + ⟪gSeq n, w₀Sub⟫) ^ 2) atTop
      (nhds (C₀ * t ^ (-(d : ℝ) / α) * Real.exp ((a_ode + 2 * M_L1) * t) *
        ((∫ x, (g.1 : _) x) + ⟪g, w₀Sub⟫) ^ 2)) :=
    (((tendsto_const_nhds.add (hg_lim.inner tendsto_const_nhds)).pow 2).const_mul _)
  rw [← hexp_split g hg_int] at hRHS_lim
  exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Eventually.of_forall hbound_n)

/-- **Tilted `L¹ → L²` Davies Bound for `truncCanSemigroup`**:
there exists `C₀ > 0` depending only on `(d, α, κ)` such that for any compactly supported
`C²`-bounded test function `φ` satisfying the truncated `L¹`-growth bound `M_L1` and Davies
gauge bound `M_Γ`, and any nonnegative `g ∈ L¹ ∩ L²`,
`∫ (exp φ * P_t^{(ρ)} g)^2 ≤
  C₀ t^{-d/α} exp((2(min 1 ρ)^{-α} + M_Γ + 2 M_L1) t) (∫ exp φ * g)^2`. -/
theorem exists_tilted_truncSemigroup_l1_to_l2 (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C₀ > 0, ∀ {ρ : ℝ} (hρ : 0 < ρ) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
      {Mφ K₀ Lφ M₂ M_Γ M_L1 : ℝ},
      0 ≤ Mφ → 0 < K₀ → 0 ≤ Lφ → 0 ≤ M₂ → 0 ≤ M_Γ → 0 ≤ M_L1 →
      (∀ x, |φ x| ≤ Mφ) →
      (∀ x, K₀ ≤ ‖x‖ → φ x = 0) →
      (∀ x h, |φ (x + h) - φ x| ≤ Lφ * ‖h‖) →
      (∀ x h, |φ (x + h) + φ (x - h) - 2 * φ x| ≤ M₂ * ‖h‖ ^ 2) →
      (∀ x, ∫ h in Metric.closedBall 0 ρ,
        daviesJumpGauge (φ (x + h) - φ x) *
          stableLikeJumpKernel β α ψ κ x (x + h) ≤ M_Γ) →
      (∀ x, truncatedNonlocalGenerator β α ψ κ ρ (fun y ↦ Real.exp (φ y)) x ≤
        M_L1 * Real.exp (φ x)) →
      ∀ {t : ℝ}, 0 < t →
      ∀ {g : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))},
        (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
          (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) →
        Integrable (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume →
        ∫ x, (Real.exp (φ x) *
            (((truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator t g).1 :
              EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 ≤
          C₀ * t ^ (-(d : ℝ) / α) *
            Real.exp ((2 * (min 1 ρ) ^ (-α) + M_Γ + 2 * M_L1) * t) *
            (∫ x, Real.exp (φ x) * (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hadm.one_le_dim
  have hα_pos : 0 < α := hadm.alpha_pos
  obtain ⟨C_N, hCN_pos, hNash⟩ := exists_nashConst_truncatedJumpForm hadm
  let θ : ℝ := α / (d : ℝ)
  have hθ_pos : 0 < θ := div_pos hα_pos hd_pos
  let C₀ : ℝ := (2 * θ / C_N) ^ (-1 / θ)
  have hC₀_pos : 0 < C₀ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨C₀, hC₀_pos, fun {ρ} hρ {φ} {Mφ K₀ Lφ M₂ M_Γ M_L1} hMφ hK₀ hLφ hM₂
    hM_Γ hM_L1 hφ_bdd hφ_supp hφ_lip hφ_c2 hM_Γ_bd hM_L1_bd {t} ht {g} hg_nn hg_int ↦ ?_⟩
  have hexp_cont : Continuous (fun x ↦ Real.exp (φ x)) :=
    (lipschitzWith_exp_comp_aux hLφ hφ_bdd hφ_lip).continuous
  have hexp_bdd : ∀ x, |Real.exp (φ x)| ≤ Real.exp Mφ := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hφ_bdd x))
  let W := mulWeightSub hexp_cont.measurable (Real.exp_nonneg Mφ) hexp_bdd
  let Tρ := (truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup
  exact tilted_trunc_l1_to_l2_abs hadm.one_le_dim hα_pos hρ Tρ W
    hCN_pos hLφ hφ_bdd hφ_supp hφ_lip
    (coeFn_mulWeightSub hexp_cont.measurable (Real.exp_nonneg Mφ) hexp_bdd)
    ht
    (fun {h} hh_nn hh_int hI₀_pos {s} hs hv ↦
      tilted_trunc_ode_step_abs hadm hρ Tρ W (truncSemigroup_generator hadm hρ)
        (fun hr u hunn ↦ truncSemigroup_nonneg hadm hρ hr hunn)
        hCN_pos (hNash hρ) hLφ hM_Γ hM_L1 hφ_bdd hφ_lip hM_Γ_bd
        (inner_mulWeightSub_symm hexp_cont.measurable (Real.exp_nonneg Mφ) hexp_bdd)
        (coeFn_mulWeightSub hexp_cont.measurable (Real.exp_nonneg Mφ) hexp_bdd)
        (fun {r} hr ↦ tilted_truncSemigroup_l1_growth hadm hρ hMφ hK₀ hLφ hM₂
          hM_L1 hφ_bdd hφ_supp hφ_lip hφ_c2 hM_L1_bd hr hh_nn hh_int)
        hh_nn hI₀_pos hs hv)
    hg_int
    (fun hε ↦ trunc_average_orbit_nonneg_l1 hadm hρ hε hg_nn hg_int)

end TiltedTruncL1ToL2

end ProbabilityTheory
