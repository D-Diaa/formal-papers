module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpTruncSemigroup

import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative

/-!
# One-Step Duhamel Comparison for `truncCanSemigroup`

Establishes the one-step Meyer Duhamel comparison `duhamel_dirichlet_le_trunc` relating
`dirichletSemigroup hadm isOpen_univ` and `truncCanSemigroup hadm hρ` on
`↥(dirichletL2Submodule d Set.univ)`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

namespace ProbabilityTheory

section DuhamelComparison

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma continuousOn_semigroup_comp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (S : TauCeti.Semigroups.ContractionSemigroup H) {t : ℝ} {v : ℝ → H}
    (hv : ContinuousOn v (Icc 0 t)) :
    ContinuousOn (fun s ↦ S.toStronglyContinuousSemigroup.realOperator s (v s)) (Icc 0 t) := by
  intro s hs; rw [Metric.continuousWithinAt_iff]; intro ε hε
  have hS_s :=
    (S.toStronglyContinuousSemigroup.realOperator_continuousOn_Ici (v s)).continuousWithinAt hs.1
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousWithinAt_iff.mp hS_s (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.continuousWithinAt_iff.mp (hv s hs) (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun r hr hdist ↦ ?_⟩
  rw [dist_eq_norm]
  let Op := S.toStronglyContinuousSemigroup.realOperator
  have htri : Op r (v r) - Op s (v s) = Op r (v r - v s) + (Op r (v s) - Op s (v s)) := by
    rw [map_sub]; abel
  rw [htri]
  have hnorm1 : ‖Op r (v r - v s)‖ ≤ ‖v r - v s‖ :=
    ((Op r).le_opNorm _).trans ((mul_le_mul_of_nonneg_right
      (by simpa using S.hasGrowthBound.bound r hr.1) (norm_nonneg _)).trans_eq (one_mul _))
  have h2a : ‖v r - v s‖ < ε / 2 := by
    simpa [dist_eq_norm] using hδ₂ hr (lt_of_lt_of_le hdist (min_le_right _ _))
  have h2b : ‖Op r (v s) - Op s (v s)‖ < ε / 2 := by
    simpa [dist_eq_norm] using hδ₁ hr.1 (lt_of_lt_of_le hdist (min_le_left _ _))
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma semigroupFormBilin_comm_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    (S : TauCeti.Semigroups.ContractionSemigroup H) (u v : H) :
    semigroupFormBilin S u v = semigroupFormBilin S v u := by
  simp only [semigroupFormBilin_def, add_comm]
  have hneg : semigroupForm S (u - v) = semigroupForm S (v - u) := by
    have heq : u - v = (-1 : ℝ) • (v - u) := by rw [neg_one_smul, neg_sub]
    rw [heq, semigroupForm_def, semigroupForm_def]
    congr 1; ext r; simp only [Set.mem_image, semigroupFormApprox_def]
    constructor <;> rintro ⟨s, hs, rfl⟩ <;> refine ⟨s, hs, ?_⟩ <;>
      simp only [map_smul, ← smul_sub, real_inner_smul_left, real_inner_smul_right] <;> ring
  rw [hneg]

private lemma duhamel_inner_eq_abstract_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (S Sρ : TauCeti.Semigroups.ContractionSemigroup H) (B : H →L[ℝ] H)
    (hsymm : ∀ t u v, ⟪S.toStronglyContinuousSemigroup.realOperator t u, v⟫_ℝ =
      ⟪u, S.toStronglyContinuousSemigroup.realOperator t v⟫_ℝ)
    (hsymmρ : ∀ {t : ℝ}, 0 ≤ t → ∀ u v,
      ⟪Sρ.toStronglyContinuousSemigroup.realOperator t u, v⟫_ℝ =
        ⟪u, Sρ.toStronglyContinuousSemigroup.realOperator t v⟫_ℝ)
    (hB_symm : ∀ u v, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ)
    (hdom_eq : Sρ.toStronglyContinuousSemigroup.generator.domain =
      S.toStronglyContinuousSemigroup.generator.domain)
    (hgen_apply : ∀ (x : H) (hxρ : x ∈ Sρ.toStronglyContinuousSemigroup.generator.domain)
      (hx : x ∈ S.toStronglyContinuousSemigroup.generator.domain),
      Sρ.toStronglyContinuousSemigroup.generator ⟨x, hxρ⟩ =
        -B x + S.toStronglyContinuousSemigroup.generator ⟨x, hx⟩)
    {t : ℝ} (ht : 0 ≤ t)
    (f : S.toStronglyContinuousSemigroup.domain) (g : H) :
    ⟪S.toStronglyContinuousSemigroup.realOperator t f.1, g⟫_ℝ -
      ⟪Sρ.toStronglyContinuousSemigroup.realOperator t f.1, g⟫_ℝ =
      ∫ s in Ioc 0 t,
        ⟪Sρ.toStronglyContinuousSemigroup.realOperator s
          (B (S.toStronglyContinuousSemigroup.realOperator (t - s) f.1)), g⟫_ℝ := by
  let Ts := S.toStronglyContinuousSemigroup
  let Tρ := Sρ.toStronglyContinuousSemigroup
  have hcont_S : ContinuousOn (fun s ↦ Ts.realOperator (t - s) f.1) (Icc 0 t) :=
    (Ts.realOperator_continuousOn_Ici f.1).comp (continuous_const.sub continuous_id).continuousOn
      fun s hs ↦ by simp only [mem_Ici]; linarith [hs.2]
  have hvec_cont : ContinuousOn (fun s ↦ Tρ.realOperator s (B (Ts.realOperator (t - s) f.1)))
      (Icc 0 t) :=
    continuousOn_semigroup_comp Sρ (B.continuous.comp_continuousOn hcont_S)
  have hdom_g : ∀ g' : Tρ.domain,
      ⟪Ts.realOperator t f.1, g'.1⟫_ℝ - ⟪Tρ.realOperator t f.1, g'.1⟫_ℝ =
        ∫ s in Ioc 0 t, ⟪Tρ.realOperator s (B (Ts.realOperator (t - s) f.1)), g'.1⟫_ℝ := by
    intro g'
    let ψg : ℝ → ℝ :=
      fun s ↦ ⟪Ts.realOperator (t - s) f.1, Tρ.realOperator s g'.1⟫_ℝ
    let ψg' : ℝ → ℝ :=
      fun s ↦ -⟪Tρ.realOperator s (B (Ts.realOperator (t - s) f.1)), g'.1⟫_ℝ
    have hψg_eq : ∀ s ∈ Icc 0 t,
        ψg s = ⟪Tρ.realOperator s (Ts.realOperator (t - s) f.1), g'.1⟫_ℝ :=
      fun s hs ↦ by dsimp only [ψg]; rw [← hsymmρ hs.1]
    have hderiv : ∀ s ∈ Icc 0 t, HasDerivWithinAt ψg (ψg' s) (Icc 0 t) s := by
      intro s hs
      have hSf_dom : Ts.realOperator (t - s) f.1 ∈ Ts.generator.domain := by
        rw [Ts.generator_domain]; exact Ts.realOperator_mem_domain f.2
      have hSg_dom : Tρ.realOperator s g'.1 ∈ Tρ.generator.domain := by
        rw [Tρ.generator_domain]; exact Tρ.realOperator_mem_domain g'.2
      have hd1_raw := Ts.realOperator_hasDerivWithinAt_Ici f (t := t - s) (by linarith [hs.2])
      have hd_sub : HasDerivWithinAt (fun r : ℝ ↦ t - r) (-1) (Icc 0 t) s :=
        ((hasDerivAt_id s).const_sub t).hasDerivWithinAt
      have hd1 : HasDerivWithinAt (fun r ↦ Ts.realOperator (t - r) f.1)
          (-(Ts.generator ⟨Ts.realOperator (t - s) f.1, hSf_dom⟩)) (Icc 0 t) s := by
        have hcomp := hd1_raw.scomp s hd_sub
          (fun r hr ↦ by simp only [mem_Ici]; linarith [hr.2])
        simpa only [Function.comp_def, neg_one_smul] using hcomp
      have hd2 : HasDerivWithinAt (fun r ↦ Tρ.realOperator r g'.1)
          (Tρ.generator ⟨Tρ.realOperator s g'.1, hSg_dom⟩) (Icc 0 t) s :=
        (Tρ.realOperator_hasDerivWithinAt_Ici g' hs.1).mono fun r hr ↦ hr.1
      refine (hd1.inner ℝ hd2).congr_deriv ?_
      have hSg_domS : Tρ.realOperator s g'.1 ∈ Ts.generator.domain := hdom_eq ▸ hSg_dom
      rw [hgen_apply _ hSg_dom hSg_domS, inner_add_right, inner_neg_right, inner_neg_left]
      have hA_symm : ⟪Ts.generator ⟨Ts.realOperator (t - s) f.1, hSf_dom⟩,
          Tρ.realOperator s g'.1⟫_ℝ =
          ⟪Ts.realOperator (t - s) f.1,
            Ts.generator ⟨Tρ.realOperator s g'.1, hSg_domS⟩⟫_ℝ := by
        have u1 := semigroupFormBilin_eq_neg_inner_generator hsymm
          ⟨Ts.realOperator (t - s) f.1, hSf_dom⟩
          (mem_semigroupFormDom_of_mem_generator hsymm
            ⟨Tρ.realOperator s g'.1, hSg_domS⟩).1
        have u2 := semigroupFormBilin_eq_neg_inner_generator hsymm
          ⟨Tρ.realOperator s g'.1, hSg_domS⟩
          (mem_semigroupFormDom_of_mem_generator hsymm
            ⟨Ts.realOperator (t - s) f.1, hSf_dom⟩).1
        have uc := semigroupFormBilin_comm_local S
          (Ts.realOperator (t - s) f.1) (Tρ.realOperator s g'.1)
        rw [real_inner_comm (Ts.generator _)]
        linarith
      rw [hA_symm]
      have hB_comm : ⟪Ts.realOperator (t - s) f.1, B (Tρ.realOperator s g'.1)⟫_ℝ =
          ⟪Tρ.realOperator s (B (Ts.realOperator (t - s) f.1)), g'.1⟫_ℝ := by
        rw [← hB_symm, ← hsymmρ hs.1]
      rw [hB_comm]; dsimp only [ψg']; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (fun s hs ↦ (hderiv s hs).continuousWithinAt)
      (fun s hs ↦ (hderiv s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      (((hvec_cont.inner continuousOn_const).neg).intervalIntegrable_of_Icc ht)
    rw [intervalIntegral.integral_of_le ht] at hftc
    have hψ0 : ψg 0 = ⟪Ts.realOperator t f.1, g'.1⟫_ℝ := by
      dsimp only [ψg]; rw [sub_zero, Tρ.realOperator_zero, ContinuousLinearMap.id_apply]
    have hψt : ψg t = ⟪Tρ.realOperator t f.1, g'.1⟫_ℝ := by
      rw [hψg_eq t ⟨ht, le_rfl⟩, sub_self, Ts.realOperator_zero, ContinuousLinearMap.id_apply]
    rw [hψ0, hψt] at hftc
    have hneg_int : ∫ s in Ioc 0 t, ψg' s =
        -(∫ s in Ioc 0 t, ⟪Tρ.realOperator s (B (Ts.realOperator (t - s) f.1)), g'.1⟫_ℝ) :=
      integral_neg _
    linarith
  obtain ⟨uSeq, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp (Tρ.dense_domain g)
  have hLHS_lim : Tendsto (fun n ↦ ⟪Ts.realOperator t f.1, uSeq n⟫_ℝ -
      ⟪Tρ.realOperator t f.1, uSeq n⟫_ℝ) atTop
      (nhds (⟪Ts.realOperator t f.1, g⟫_ℝ - ⟪Tρ.realOperator t f.1, g⟫_ℝ)) :=
    (tendsto_const_nhds.inner hu_lim).sub (tendsto_const_nhds.inner hu_lim)
  have hRHS_lim : Tendsto (fun n ↦ ∫ s in Ioc 0 t,
      ⟪Tρ.realOperator s (B (Ts.realOperator (t - s) f.1)), uSeq n⟫_ℝ) atTop
      (nhds (∫ s in Ioc 0 t,
        ⟪Tρ.realOperator s (B (Ts.realOperator (t - s) f.1)), g⟫_ℝ)) := by
    have hvec_int : IntegrableOn (fun s ↦ Tρ.realOperator s (B (Ts.realOperator (t - s) f.1)))
        (Ioc 0 t) volume :=
      (hvec_cont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hcomm : ∀ v : H,
        ∫ s in Ioc 0 t, ⟪Tρ.realOperator s (B (Ts.realOperator (t - s) f.1)), v⟫_ℝ =
          ⟪∫ s in Ioc 0 t, Tρ.realOperator s (B (Ts.realOperator (t - s) f.1)), v⟫_ℝ := by
      intro v
      have hc := (innerSL ℝ v).integral_comp_comm hvec_int
      rw [real_inner_comm, ← innerSL_apply_apply ℝ v, ← hc]
      exact integral_congr_ae (ae_of_all _ fun s ↦ by
        dsimp only; rw [innerSL_apply_apply, real_inner_comm])
    simp_rw [hcomm]
    exact tendsto_const_nhds.inner hu_lim
  have heq_seq :
      (fun n ↦ ⟪Ts.realOperator t f.1, uSeq n⟫_ℝ -
        ⟪Tρ.realOperator t f.1, uSeq n⟫_ℝ) =
        fun n ↦ ∫ s in Ioc 0 t,
          ⟪Tρ.realOperator s (B (Ts.realOperator (t - s) f.1)), uSeq n⟫_ℝ :=
    funext fun n ↦ hdom_g ⟨uSeq n, hu_mem n⟩
  rw [heq_seq] at hLHS_lim
  exact tendsto_nhds_unique hLHS_lim hRHS_lim

private lemma linearPMap_apply_eq_of_eq_local {H : Type*} [AddCommGroup H] [Module ℝ H]
    {A B : H →ₗ.[ℝ] H} (h : A = B) {x : H} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst h; rfl

theorem univSemigroup_nonneg_l1 (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {r : ℝ} (hr : 0 ≤ r)
    {h : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hh_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (h.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hh_int : Integrable (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume) :
    ((0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (((dirichletSemigroup hadm isOpen_univ).op r h).1 : EuclideanSpace ℝ (Fin d) → ℝ)) ∧
    Integrable (((dirichletSemigroup hadm isOpen_univ).op r h).1 :
      EuclideanSpace ℝ (Fin d) → ℝ) volume ∧
    ∫ x, (((dirichletSemigroup hadm isOpen_univ).op r h).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) x ≤
      ∫ x, (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x :=
  ⟨dirichletSemigroup_nonneg hadm isOpen_univ hr hh_nn,
    dirichletSemigroup_l1_integral_le hadm isOpen_univ hr hh_nn hh_int⟩

private lemma univ_average_orbit_nonneg_l1 (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ε : ℝ} (hε : 0 < ε)
    {f : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (f.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hf_int : Integrable (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume) :
    let h := (1 / ε) • ∫ s in Ioc 0 ε,
      (dirichletContractionSemigroup hadm isOpen_univ).toStronglyContinuousSemigroup.realOperator
        s f
    ((0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (h.1 : EuclideanSpace ℝ (Fin d) → ℝ)) ∧
    Integrable (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume ∧
    ∫ x, (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x ≤
      ∫ x, (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  intro h
  let S := (dirichletContractionSemigroup hadm isOpen_univ).toStronglyContinuousSemigroup
  have hboch_int : IntegrableOn (fun s ↦ S.realOperator s f) (Ioc 0 ε) volume :=
    ((S.realOperator_continuousOn_Ici f).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hnn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (h.1 : _) := by
    have hnn_eq := ae_nonneg_of_forall_inner_nonneg (wholeL2Equiv d h) fun v hv ↦ by
      have hv_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
          (((wholeL2Equiv d).symm v).1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
        filter_upwards [hv, wholeL2Equiv_symm_coeFn v] with x h1 h2; rw [h2]; exact h1
      have hrew : ⟪wholeL2Equiv d h, v⟫_ℝ = ⟪h, (wholeL2Equiv d).symm v⟫ := by
        rw [← (wholeL2Equiv d).inner_map_map _ ((wholeL2Equiv d).symm v),
          (wholeL2Equiv d).apply_symm_apply]
      rw [hrew]; dsimp only [h]; rw [real_inner_smul_left]
      refine mul_nonneg (by positivity) ?_
      have hcomm := (innerSL ℝ ((wholeL2Equiv d).symm v)).integral_comp_comm hboch_int
      rw [real_inner_comm, ← innerSL_apply_apply ℝ ((wholeL2Equiv d).symm v), ← hcomm]
      refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
      rw [innerSL_apply_apply, real_inner_comm]
      change 0 ≤ ⟪((S.realOperator s f).1), ((wholeL2Equiv d).symm v).1⟫
      rw [dirichletL2_inner_eq]
      refine integral_nonneg_of_ae ?_
      filter_upwards [(univSemigroup_nonneg_l1 hadm hs.1.le hf_nn hf_int).1, hv_nn] with x h1 h2
      exact mul_nonneg h1 h2
    filter_upwards [hnn_eq, wholeL2Equiv_coeFn h] with x h1 h2; rw [← h2]; exact h1
  have hball_le : ∀ m : ℕ, ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (m + 1),
      (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x ≤
      ∫ x, (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    intro m
    set U : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (m + 1)
    have hU_meas : MeasurableSet U := Metric.isOpen_ball.measurableSet
    have h1_mem : MemLp (U.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))) 2 volume :=
      memLp_indicator_const 2 hU_meas.nullMeasurableSet (1 : ℝ) (Or.inr measure_ball_lt_top.ne)
    let v : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
      ⟨h1_mem.toLp (U.indicator (fun _ ↦ (1 : ℝ))), by
        rw [mem_dirichletL2Submodule_iff]
        exact ae_of_all _ fun _ hx ↦ absurd (mem_univ _) hx⟩
    have hv_ae : U.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[volume] (v.1 : _) :=
      (MemLp.coeFn_toLp h1_mem).symm
    have hLHS : ∫ x in U, (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x = ⟪h, v⟫ := by
      change _ = ⟪h.1, v.1⟫
      rw [dirichletL2_inner_eq, ← integral_indicator hU_meas]
      refine integral_congr_ae ?_
      filter_upwards [hv_ae] with x hx; rw [← hx]; by_cases hxU : x ∈ U <;> simp [hxU]
    rw [hLHS]; dsimp only [h]; rw [real_inner_smul_left]
    have hcomm := (innerSL ℝ v).integral_comp_comm hboch_int
    rw [real_inner_comm, ← innerSL_apply_apply ℝ v, ← hcomm]
    have hpt : ∀ s ∈ Ioc 0 ε, (innerSL ℝ v) (S.realOperator s f) ≤
        ∫ x, (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      intro s hs
      rw [innerSL_apply_apply, real_inner_comm]
      change ⟪((S.realOperator s f).1), v.1⟫ ≤ _
      rw [dirichletL2_inner_eq]
      obtain ⟨hSs_nn, hSs_int, hSs_l1⟩ := univSemigroup_nonneg_l1 hadm hs.1.le hf_nn hf_int
      calc ∫ x, ((S.realOperator s f).1 : _) x * (v.1 : _) x
          ≤ ∫ x, ((S.realOperator s f).1 : _) x := by
            refine integral_mono_ae ((Lp.memLp _).integrable_mul (Lp.memLp _)) hSs_int ?_
            filter_upwards [hv_ae, hSs_nn] with x h1 h2
            rw [← h1]
            by_cases hxU : x ∈ U
            · simp [hxU]
            · simp only [hxU, Set.indicator_of_notMem, not_false_eq_true, mul_zero]
              exact h2
        _ ≤ ∫ x, (f.1 : _) x := hSs_l1
    have hcont_iv : ContinuousOn (fun s ↦ (innerSL ℝ v) (S.realOperator s f)) (Icc 0 ε) :=
      (innerSL ℝ v).continuous.comp_continuousOn
        ((S.realOperator_continuousOn_Ici f).mono Icc_subset_Ici_self)
    have hint_le : ∫ s in Ioc 0 ε, (innerSL ℝ v) (S.realOperator s f) ≤
        ε * ∫ x, (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      calc ∫ s in Ioc 0 ε, (innerSL ℝ v) (S.realOperator s f)
          ≤ ∫ _s in Ioc (0 : ℝ) ε, ∫ x, (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x :=
            setIntegral_mono_on (hcont_iv.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
              (integrableOn_const (by simp)) measurableSet_Ioc hpt
        _ = ε * ∫ x, (f.1 : _) x := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le hε.le, sub_zero, smul_eq_mul]
    calc (1 / ε) * ∫ s in Ioc 0 ε, (innerSL ℝ v) (S.realOperator s f)
        ≤ (1 / ε) * (ε * ∫ x, (f.1 : _) x) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = ∫ x, (f.1 : _) x := by field_simp [hε.ne']
  have hlint : ∫⁻ x, ENNReal.ofReal ((h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) ≤
      ENNReal.ofReal (∫ x, (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) := by
    have hmono : Monotone (fun m : ℕ ↦
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (m + 1)).indicator
          (fun x ↦ ENNReal.ofReal ((h.1 : _) x))) := by
      intro m₁ m₂ hm x; dsimp only
      by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (m₁ + 1)
      · have hx' : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (m₂ + 1) := by
          simp only [Metric.mem_ball, dist_zero_right] at hx ⊢
          linarith [show (m₁ : ℝ) ≤ m₂ from Nat.cast_le.mpr hm]
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
      · rw [Set.indicator_of_notMem hx]; exact bot_le
    have hsup : (fun x ↦ ENNReal.ofReal ((h.1 : _) x)) =
        fun x ↦ ⨆ m : ℕ, (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (m + 1)).indicator
          (fun y ↦ ENNReal.ofReal ((h.1 : _) y)) x := by
      ext x; apply le_antisymm
      · obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
        refine le_iSup_of_le m ?_
        rw [Set.indicator_of_mem (by simp [Metric.mem_ball, dist_zero_right]; linarith)]
      · refine iSup_le fun m ↦ ?_
        by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (m + 1)
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]; exact bot_le
    have hmeas_h : AEMeasurable (fun x ↦ ENNReal.ofReal ((h.1 : _) x)) volume :=
      ENNReal.measurable_ofReal.comp_aemeasurable (Lp.memLp h.1).aemeasurable
    rw [hsup, lintegral_iSup' (fun m ↦ hmeas_h.indicator Metric.isOpen_ball.measurableSet)
      (ae_of_all _ fun x m₁ m₂ hm ↦ hmono hm x)]
    refine iSup_le fun m ↦ ?_
    rw [lintegral_indicator Metric.isOpen_ball.measurableSet]
    have hfinB : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d))
        (m + 1))) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hint_B : IntegrableOn (h.1 : EuclideanSpace ℝ (Fin d) → ℝ)
        (Metric.ball 0 (m + 1)) volume := ((Lp.memLp h.1).restrict _).integrable one_le_two
    rw [← ofReal_integral_eq_lintegral_ofReal hint_B (ae_restrict_of_ae hnn)]
    exact ENNReal.ofReal_le_ofReal (hball_le m)
  have hh_int : Integrable (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume := by
    refine ⟨(Lp.memLp h.1).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hnn, hh_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hf_nn),
    ofReal_integral_eq_lintegral_ofReal hh_int hnn]
  exact hlint

private lemma dirichletContractionSemigroup_symm_all
    (hadm : IsAdmissibleJumpKernel β α ψ κ) (r : ℝ)
    (u v : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪(dirichletContractionSemigroup
          hadm isOpen_univ).toStronglyContinuousSemigroup.realOperator r u, v⟫ =
      ⟪u, (dirichletContractionSemigroup
          hadm isOpen_univ).toStronglyContinuousSemigroup.realOperator r v⟫ := by
  let S := (dirichletContractionSemigroup hadm isOpen_univ).toStronglyContinuousSemigroup
  rcases le_total 0 r with hr | hr
  · exact dirichletContractionSemigroup_symm hadm isOpen_univ hr u v
  · have hop : ∀ w, S.realOperator r w = S.realOperator 0 w := fun w ↦ by
      simp only [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
        Real.toNNReal_of_nonpos hr, Real.toNNReal_zero]
    rw [hop u, hop v]
    exact dirichletContractionSemigroup_symm hadm isOpen_univ le_rfl u v

private lemma truncSemigroup_generator_domain_eq
    (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ) :
    (truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.generator.domain =
      (dirichletContractionSemigroup
        hadm isOpen_univ).toStronglyContinuousSemigroup.generator.domain :=
  (congrArg LinearPMap.domain (truncSemigroup_generator hadm hρ)).trans
    ((truncGenerator_domain hadm hρ).trans
      (congrArg LinearPMap.domain (dirichletGenerator_eq_generator hadm isOpen_univ)).symm)

private lemma truncSemigroup_generator_apply_compat
    (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ)
    (x : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    (hxρ : x ∈ (truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.generator.domain)
    (hx : x ∈ (dirichletContractionSemigroup
        hadm isOpen_univ).toStronglyContinuousSemigroup.generator.domain) :
    (truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.generator ⟨x, hxρ⟩ =
      -(truncTailOp hadm hρ) x +
        (dirichletContractionSemigroup
          hadm isOpen_univ).toStronglyContinuousSemigroup.generator ⟨x, hx⟩ := by
  have hgenT := truncSemigroup_generator hadm hρ
  have hgenD := dirichletGenerator_eq_generator hadm isOpen_univ
  have hxT : x ∈ (truncGenerator hadm hρ).domain :=
    congrArg LinearPMap.domain hgenT ▸ hxρ
  have hxD : x ∈ (dirichletGenerator hadm isOpen_univ).domain :=
    congrArg LinearPMap.domain hgenD ▸ hx
  refine (linearPMap_apply_eq_of_eq_local hgenT hxρ hxT).trans ?_
  refine (truncGenerator_apply hadm hρ ⟨x, hxT⟩).trans ?_
  exact congrArg (-(truncTailOp hadm hρ x) + ·)
    (linearPMap_apply_eq_of_eq_local hgenD hx hxD).symm

private lemma duhamel_truncTail_step_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ M_tail s : ℝ} (hρ : 0 < ρ) (hM_nn : 0 ≤ M_tail) (hs : 0 ≤ s)
    (hM : ∀ x y : EuclideanSpace ℝ (Fin d), ρ < ‖x - y‖ →
      stableLikeJumpKernel β α ψ κ x y ≤ M_tail)
    {u g : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hu_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (u.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hg_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (g.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hu_int : Integrable (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume)
    (hg_int : Integrable (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume) :
    ⟪(truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator s
        (truncTailOp hadm hρ u), g⟫ ≤
      M_tail * (∫ x, (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) *
        (∫ x, (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) := by
  have hSg_nn := truncSemigroup_nonneg hadm hρ hs hg_nn
  obtain ⟨hSg_int, hSg_l1⟩ := truncSemigroup_l1_contraction hadm hρ hs hg_int
  rw [truncSemigroup_inner_comm hadm hρ hs]
  have hBu_le : ∀ᵐ x ∂volume,
      ((truncTailOp hadm hρ u).1 : EuclideanSpace ℝ (Fin d) → ℝ) x ≤
        M_tail * ∫ y, (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) y := by
    filter_upwards [coeFn_truncTailOp hadm hρ u, hu_nn] with x hxB hxu
    rw [hxB]
    have hrate_nn : 0 ≤ tailRate β α ψ κ ρ x * (u.1 : _) x :=
      mul_nonneg (tailRate_nonneg hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff ρ x) hxu
    have hK_le : ∫ y, tailJumpKernel β α ψ κ ρ x y * (u.1 : _) y ≤
        M_tail * ∫ y, (u.1 : _) y := by
      rw [← integral_const_mul]
      have hmeas_y : Measurable (fun y ↦ tailJumpKernel β α ψ κ ρ x y) := by
        have hcomp := (measurable_tailJumpKernel hadm.hasTemperingProfile
          hadm.hasEllipticHolderJumpCoeff ρ).comp (measurable_prodMk_left (x := x))
        simpa only [Function.comp_def, Function.uncurry_apply_pair] using hcomp
      have hint_Ky : Integrable (fun y ↦ tailJumpKernel β α ψ κ ρ x y * (u.1 : _) y)
          volume := by
        refine (hu_int.const_mul M_tail).mono'
          (hmeas_y.aestronglyMeasurable.mul hu_int.aestronglyMeasurable) ?_
        filter_upwards [hu_nn] with y hy
        rw [Real.norm_of_nonneg (mul_nonneg (tailJumpKernel_nonneg
          hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff ρ x y) hy)]
        refine mul_le_mul_of_nonneg_right ?_ hy
        rw [tailJumpKernel_def]
        split_ifs with hgt
        · exact hM x y hgt
        · exact hM_nn
      refine integral_mono_ae hint_Ky (hu_int.const_mul M_tail) ?_
      filter_upwards [hu_nn] with y hy
      refine mul_le_mul_of_nonneg_right ?_ hy
      rw [tailJumpKernel_def]
      split_ifs with hgt
      · exact hM x y hgt
      · exact hM_nn
    linarith
  change ⟪(truncTailOp hadm hρ u).1,
    ((truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator s g).1⟫ ≤ _
  rw [dirichletL2_inner_eq]
  have hstep1 : ∫ x, ((truncTailOp hadm hρ u).1 : _) x *
      (((truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator s g).1 : _) x ≤
      (M_tail * ∫ y, (u.1 : _) y) * ∫ x,
        (((truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator s g).1 : _) x := by
    rw [← integral_const_mul]
    refine integral_mono_ae ((Lp.memLp (truncTailOp hadm hρ u).1).integrable_mul (Lp.memLp _))
      (hSg_int.const_mul _) ?_
    filter_upwards [hBu_le, hSg_nn] with x h1 h2
    exact mul_le_mul_of_nonneg_right h1 h2
  have hSg_eq : ∫ x,
      (((truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator s g).1 : _) x ≤
      ∫ x, (g.1 : _) x := by
    have h1 : ∫ x, (((truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator
          s g).1 : _) x =
        ∫ x, |(((truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator
          s g).1 : _) x| :=
      integral_congr_ae (hSg_nn.mono fun x hx ↦ (abs_of_nonneg hx).symm)
    have h2 : ∫ x, (g.1 : _) x = ∫ x, |(g.1 : _) x| :=
      integral_congr_ae (hg_nn.mono fun x hx ↦ (abs_of_nonneg hx).symm)
    rw [h1, h2]; exact hSg_l1
  calc ∫ x, ((truncTailOp hadm hρ u).1 : _) x *
        (((truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator s g).1 : _) x
      ≤ (M_tail * ∫ y, (u.1 : _) y) * ∫ x,
          (((truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator s g).1 : _) x :=
        hstep1
    _ ≤ (M_tail * ∫ y, (u.1 : _) y) * ∫ x, (g.1 : _) x :=
        mul_le_mul_of_nonneg_left hSg_eq (mul_nonneg hM_nn (integral_nonneg_of_ae hu_nn))
    _ = M_tail * (∫ x, (u.1 : _) x) * (∫ x, (g.1 : _) x) := by ring

private lemma duhamel_dirichlet_le_trunc_dom (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ M_tail : ℝ} (hρ : 0 < ρ) (hM_nn : 0 ≤ M_tail)
    (hM : ∀ x y : EuclideanSpace ℝ (Fin d), ρ < ‖x - y‖ →
      stableLikeJumpKernel β α ψ κ x y ≤ M_tail)
    {t : ℝ} (ht : 0 ≤ t)
    (h : (dirichletContractionSemigroup hadm isOpen_univ).toStronglyContinuousSemigroup.domain)
    (g : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    (hh_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hg_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (g.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hh_int : Integrable (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume)
    (hg_int : Integrable (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume) :
    ⟪(dirichletContractionSemigroup hadm isOpen_univ).toStronglyContinuousSemigroup.realOperator
        t h.1, g⟫ ≤
      ⟪(truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator t h.1, g⟫ +
        t * M_tail * (∫ x, (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) *
          (∫ x, (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) := by
  let S := (dirichletContractionSemigroup hadm isOpen_univ).toStronglyContinuousSemigroup
  let Sρ := (truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup
  let B := truncTailOp hadm hρ
  have hduh := duhamel_inner_eq_abstract_local
    (dirichletContractionSemigroup hadm isOpen_univ) (truncCanSemigroup hadm hρ) B
    (dirichletContractionSemigroup_symm_all hadm)
    (fun ht' u v ↦ truncSemigroup_inner_comm hadm hρ ht' u v)
    (inner_truncTailOp_comm hadm hρ)
    (truncSemigroup_generator_domain_eq hadm hρ)
    (truncSemigroup_generator_apply_compat hadm hρ)
    ht h g
  have hstep : ∀ s ∈ Ioc (0 : ℝ) t,
      ⟪Sρ.realOperator s (B (S.realOperator (t - s) h.1)), g⟫ ≤
        M_tail * (∫ x, (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) *
          (∫ x, (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) := fun s hs ↦ by
    have hts_nn : 0 ≤ t - s := by linarith [hs.2]
    obtain ⟨hSh_nn, hSh_int, hSh_l1⟩ := univSemigroup_nonneg_l1 hadm hts_nn hh_nn hh_int
    have hbd := duhamel_truncTail_step_le hadm hρ hM_nn hs.1.le hM hSh_nn hg_nn hSh_int hg_int
    have hmul := mul_le_mul_of_nonneg_right hSh_l1 hM_nn
    have hbound : M_tail * (∫ x, (((dirichletSemigroup hadm isOpen_univ).op (t - s) h.1).1 :
          EuclideanSpace ℝ (Fin d) → ℝ) x) *
          (∫ x, (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) ≤
        M_tail * (∫ x, (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) *
          (∫ x, (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) := by
      have h1 := mul_le_mul_of_nonneg_right hmul (integral_nonneg_of_ae hg_nn)
      linarith
    exact hbd.trans hbound
  have hcont_int : ContinuousOn (fun s ↦
      ⟪Sρ.realOperator s (B (S.realOperator (t - s) h.1)), g⟫) (Icc 0 t) := by
    have h1 : ContinuousOn (fun s ↦ B (S.realOperator (t - s) h.1)) (Icc 0 t) :=
      B.continuous.comp_continuousOn
        ((S.realOperator_continuousOn_Ici h.1).comp
          (continuous_const.sub continuous_id).continuousOn
          fun s hs ↦ by simp only [mem_Ici]; linarith [hs.2])
    exact (continuousOn_semigroup_comp (truncCanSemigroup hadm hρ) h1).inner continuousOn_const
  have hint_le :
      ∫ s in Ioc 0 t, ⟪Sρ.realOperator s (B (S.realOperator (t - s) h.1)), g⟫ ≤
        t * M_tail * (∫ x, (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) *
          (∫ x, (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) := by
    calc ∫ s in Ioc 0 t, ⟪Sρ.realOperator s (B (S.realOperator (t - s) h.1)), g⟫
        ≤ ∫ _s in Ioc (0 : ℝ) t, M_tail * (∫ x, (h.1.1 : _) x) * (∫ x, (g.1 : _) x) :=
          setIntegral_mono_on (hcont_int.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            (integrableOn_const (by simp)) measurableSet_Ioc hstep
      _ = t * M_tail * (∫ x, (h.1.1 : _) x) * (∫ x, (g.1 : _) x) := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le ht, sub_zero, smul_eq_mul]; ring
  rw [sub_eq_iff_eq_add'.mp hduh]
  exact add_le_add_right hint_le _

/-- **One-Step Duhamel Meyer Comparison** for `dirichletSemigroup hadm isOpen_univ` and
`truncCanSemigroup hadm hρ`:
`⟪P_t f, g⟫ ≤ ⟪P_t^{(ρ)} f, g⟫ + t * M_tail * (∫ f) * (∫ g)`
for nonnegative `f, g ∈ L¹ ∩ L²`.
-/
theorem duhamel_dirichlet_le_trunc (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ M_tail : ℝ} (hρ : 0 < ρ) (hM_nn : 0 ≤ M_tail)
    (hM : ∀ x y : EuclideanSpace ℝ (Fin d), ρ < ‖x - y‖ →
      stableLikeJumpKernel β α ψ κ x y ≤ M_tail)
    {t : ℝ} (ht : 0 ≤ t)
    {f g : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (f.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hg_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (g.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hf_int : Integrable (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume)
    (hg_int : Integrable (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume) :
    ⟪(dirichletSemigroup hadm isOpen_univ).op t f, g⟫ ≤
      ⟪(truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator t f, g⟫ +
        t * M_tail * (∫ x, (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) *
          (∫ x, (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) := by
  let S := (dirichletContractionSemigroup hadm isOpen_univ).toStronglyContinuousSemigroup
  let Sρ := (truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let hSeq : ℕ → ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun n ↦ (1 / ε n) • ∫ s in Ioc 0 (ε n), S.realOperator s f
  have hh_dom : ∀ n, hSeq n ∈ S.domain := fun n ↦
    S.domain.smul_mem (1 / ε n) (S.integral_orbit_mem_domain f (ε n))
  have hh_lim : Tendsto hSeq atTop (nhds f) := by
    have hε_tend : Tendsto ε atTop (nhdsWithin 0 (Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun n ↦ by rw [mem_Ioi]; dsimp only [ε]; positivity)
    exact (S.tendsto_average_orbit_zero f).comp hε_tend
  have hbound_n : ∀ n, ⟪S.realOperator t (hSeq n), g⟫ ≤
      ⟪Sρ.realOperator t (hSeq n), g⟫ +
        t * M_tail * (∫ x, (f.1 : _) x) * (∫ x, (g.1 : _) x) := fun n ↦ by
    have hε_pos : 0 < ε n := by dsimp only [ε]; positivity
    obtain ⟨h1, h2, h3⟩ := univ_average_orbit_nonneg_l1 hadm hε_pos hf_nn hf_int
    have hd := duhamel_dirichlet_le_trunc_dom hadm hρ hM_nn hM ht
      ⟨hSeq n, hh_dom n⟩ g h1 hg_nn h2 hg_int
    have hcoeff : 0 ≤ t * M_tail * (∫ x, (g.1 : _) x) :=
      mul_nonneg (mul_nonneg ht hM_nn) (integral_nonneg_of_ae hg_nn)
    calc ⟪S.realOperator t (hSeq n), g⟫
        ≤ ⟪Sρ.realOperator t (hSeq n), g⟫ +
            t * M_tail * (∫ x, ((hSeq n).1 : _) x) * (∫ x, (g.1 : _) x) := hd
      _ ≤ ⟪Sρ.realOperator t (hSeq n), g⟫ +
            t * M_tail * (∫ x, (f.1 : _) x) * (∫ x, (g.1 : _) x) := by
          have := mul_le_mul_of_nonneg_left h3 hcoeff
          linarith
  have hlim_L : Tendsto (fun n ↦ ⟪S.realOperator t (hSeq n), g⟫) atTop
      (nhds ⟪S.realOperator t f, g⟫) :=
    (((S.realOperator t).continuous.tendsto f).comp hh_lim).inner tendsto_const_nhds
  have hlim_R : Tendsto (fun n ↦ ⟪Sρ.realOperator t (hSeq n), g⟫ +
      t * M_tail * (∫ x, (f.1 : _) x) * (∫ x, (g.1 : _) x)) atTop
      (nhds (⟪Sρ.realOperator t f, g⟫ +
        t * M_tail * (∫ x, (f.1 : _) x) * (∫ x, (g.1 : _) x))) :=
    ((((Sρ.realOperator t).continuous.tendsto f).comp hh_lim).inner tendsto_const_nhds).add
      tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hlim_L hlim_R (Eventually.of_forall hbound_n)

end DuhamelComparison

end ProbabilityTheory
