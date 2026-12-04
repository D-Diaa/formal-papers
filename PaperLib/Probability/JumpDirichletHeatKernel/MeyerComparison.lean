module

public import PaperLib.Probability.JumpDirichletHeatKernel.TruncatedSemigroup

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative

/-!
# One-Step Duhamel Meyer Comparison for Truncated Jump Semigroups

Proves the Duhamel identity on the generator domain $D(A)$ and the one-step Meyer comparison
$\langle P_t f, g\rangle \le \langle P_t^{(\rho)} f, g\rangle +
t\,M_{\mathrm{tail}}\,\|f\|_{L^1}\|g\|_{L^1}$ for nonnegative $f, g \in L^1 \cap L^2$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Nat

namespace ProbabilityTheory

/-! ### 3. One-Step Duhamel Meyer Comparison -/

section DuhamelMeyer

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma integrable_inner_L2
    (u v : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) :
    Integrable (fun x ↦ ⟪(u : EuclideanSpace ℝ (Fin d) → ℝ) x,
      (v : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) volume := by
  have h0 : Integrable ((u : EuclideanSpace ℝ (Fin d) → ℝ) * (v : EuclideanSpace ℝ (Fin d) → ℝ))
      volume := by
    simpa only [Measure.restrict_univ] using (Lp.memLp u).integrable_mul (Lp.memLp v)
  exact h0.congr (ae_of_all _ fun x ↦ by
    simp only [Pi.mul_apply, RCLike.inner_apply, conj_trivial, mul_comm])

private lemma linearPMap_apply_eq_of_eq {H : Type*} [AddCommGroup H] [Module ℝ H]
    {A B : H →ₗ.[ℝ] H} (h : A = B) {x : H} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst h; rfl

private lemma semigroupFormBilin_comm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    (S : TauCeti.Semigroups.ContractionSemigroup H) (u v : H) :
    semigroupFormBilin S u v = semigroupFormBilin S v u := by
  simp only [semigroupFormBilin_def, add_comm]
  have hneg : semigroupForm S (u - v) = semigroupForm S (v - u) := by
    have heq : u - v = (-1 : ℝ) • (v - u) := by rw [neg_one_smul, neg_sub]
    rw [heq, semigroupForm_def, semigroupForm_def]
    congr 1; ext r; simp only [Set.mem_image, semigroupFormApprox_def]
    constructor <;> rintro ⟨s, hs, rfl⟩ <;> refine ⟨s, hs, ?_⟩
    · simp only [map_smul, ← smul_sub, real_inner_smul_left, real_inner_smul_right]
      ring
    · simp only [map_smul, ← smul_sub, real_inner_smul_left, real_inner_smul_right]
      ring
  rw [hneg]

private lemma generator_inner_comm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : TauCeti.Semigroups.ContractionSemigroup H}
    (hsymm : ∀ t u v, ⟪S.toStronglyContinuousSemigroup.realOperator t u, v⟫_ℝ =
      ⟪u, S.toStronglyContinuousSemigroup.realOperator t v⟫_ℝ)
    (u v : S.toStronglyContinuousSemigroup.generator.domain) :
    ⟪S.toStronglyContinuousSemigroup.generator u, v.1⟫_ℝ =
      ⟪u.1, S.toStronglyContinuousSemigroup.generator v⟫_ℝ := by
  have h1 := semigroupFormBilin_eq_neg_inner_generator hsymm u
    (mem_semigroupFormDom_of_mem_generator hsymm v).1
  have h2 := semigroupFormBilin_eq_neg_inner_generator hsymm v
    (mem_semigroupFormDom_of_mem_generator hsymm u).1
  have hc := semigroupFormBilin_comm S u.1 v.1
  rw [real_inner_comm (S.toStronglyContinuousSemigroup.generator v)]
  linarith

private lemma integrable_and_integral_le_of_ball_le
    {u : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))} {C : ℝ}
    (hC : 0 ≤ C)
    (hu_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (u : EuclideanSpace ℝ (Fin d) → ℝ))
    (hball : ∀ m : ℕ, ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (m + 1),
      (u : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ C) :
    Integrable (u : EuclideanSpace ℝ (Fin d) → ℝ) volume ∧
      ∫ x, (u : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ C := by
  have hmem : MemLp (u : EuclideanSpace ℝ (Fin d) → ℝ) 2 volume := by
    simpa only [Measure.restrict_univ] using Lp.memLp u
  have hlint : ∫⁻ x, ENNReal.ofReal ((u : EuclideanSpace ℝ (Fin d) → ℝ) x) ≤ ENNReal.ofReal C := by
    have hmono : Monotone (fun m : ℕ ↦
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (m + 1)).indicator
          (fun x ↦ ENNReal.ofReal ((u : EuclideanSpace ℝ (Fin d) → ℝ) x))) := by
      intro m₁ m₂ hm x
      dsimp only
      by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (m₁ + 1)
      · have hx' : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (m₂ + 1) := by
          simp only [Metric.mem_ball, dist_zero_right] at hx ⊢
          have : (m₁ : ℝ) ≤ m₂ := Nat.cast_le.mpr hm
          linarith
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
      · rw [Set.indicator_of_notMem hx]; exact bot_le
    have hsup : (fun x ↦ ENNReal.ofReal ((u : EuclideanSpace ℝ (Fin d) → ℝ) x)) =
        fun x ↦ ⨆ m : ℕ, (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (m + 1)).indicator
          (fun y ↦ ENNReal.ofReal ((u : EuclideanSpace ℝ (Fin d) → ℝ) y)) x := by
      ext x
      apply le_antisymm
      · obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
        refine le_iSup_of_le m ?_
        rw [Set.indicator_of_mem (by simp [Metric.mem_ball, dist_zero_right]; linarith)]
      · refine iSup_le fun m ↦ ?_
        by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (m + 1)
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]; exact bot_le
    have hmeas_h : AEMeasurable
        (fun x ↦ ENNReal.ofReal ((u : EuclideanSpace ℝ (Fin d) → ℝ) x)) volume :=
      ENNReal.measurable_ofReal.comp_aemeasurable hmem.aemeasurable
    rw [hsup, lintegral_iSup' (fun m ↦ hmeas_h.indicator Metric.isOpen_ball.measurableSet)
      (ae_of_all _ fun x m₁ m₂ hm ↦ hmono hm x)]
    refine iSup_le fun m ↦ ?_
    rw [lintegral_indicator Metric.isOpen_ball.measurableSet]
    have hfinB : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d))
        (m + 1))) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hint_B : IntegrableOn (u : EuclideanSpace ℝ (Fin d) → ℝ)
        (Metric.ball 0 (m + 1)) volume := (hmem.restrict _).integrable one_le_two
    rw [← ofReal_integral_eq_lintegral_ofReal hint_B (ae_restrict_of_ae hu_nn)]
    exact ENNReal.ofReal_le_ofReal (hball m)
  have hu_int : Integrable (u : EuclideanSpace ℝ (Fin d) → ℝ) volume := by
    refine ⟨hmem.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hu_nn]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hu_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hC, ofReal_integral_eq_lintegral_ofReal hu_int hu_nn]
  exact hlint

private lemma continuousOn_semigroup_comp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (S : TauCeti.Semigroups.ContractionSemigroup H) {t : ℝ} {v : ℝ → H}
    (hv : ContinuousOn v (Icc 0 t)) :
    ContinuousOn (fun s ↦ S.toStronglyContinuousSemigroup.realOperator s (v s)) (Icc 0 t) := by
  intro s hs
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hS_s := (S.toStronglyContinuousSemigroup.realOperator_continuousOn_Ici (v s))
    |>.continuousWithinAt hs.1
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp hS_s (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp (hv s hs) (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun r hr hdist ↦ ?_⟩
  rw [dist_eq_norm]
  let Op := S.toStronglyContinuousSemigroup.realOperator
  have htri : Op r (v r) - Op s (v s) = Op r (v r - v s) + (Op r (v s) - Op s (v s)) := by
    rw [map_sub]; abel
  rw [htri]
  have hcontr : ‖Op r‖ ≤ 1 := by
    simpa using S.hasGrowthBound.bound r hr.1
  have hnorm1 : ‖Op r (v r - v s)‖ ≤ ‖v r - v s‖ :=
    ((Op r).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right hcontr (norm_nonneg _)).trans_eq (one_mul _))
  have h2a : ‖v r - v s‖ < ε / 2 := by
    simpa [dist_eq_norm] using hδ₂ hr (lt_of_lt_of_le hdist (min_le_right _ _))
  have h2b : ‖Op r (v s) - Op s (v s)‖ < ε / 2 := by
    simpa [dist_eq_norm] using hδ₁ hr.1 (lt_of_lt_of_le hdist (min_le_left _ _))
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma ae_of_ae_restrict_univ {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (h : f =ᵐ[μ.restrict Set.univ] g) : f =ᵐ[μ] g := by
  rwa [Measure.restrict_univ] at h

/-- Abstract Hilbert-space Duhamel identity on `D(A)` for two symmetric contraction semigroups
related by a bounded symmetric perturbation `A_ρ = -B + A`. -/
private lemma duhamel_inner_eq_abstract {H : Type*} [NormedAddCommGroup H]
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
    let ψg : ℝ → ℝ := fun s ↦ ⟪Ts.realOperator (t - s) f.1, Tρ.realOperator s g'.1⟫_ℝ
    let ψg' : ℝ → ℝ := fun s ↦ -⟪Tρ.realOperator s (B (Ts.realOperator (t - s) f.1)), g'.1⟫_ℝ
    have hψg_eq : ∀ s ∈ Icc 0 t, ψg s = ⟪Tρ.realOperator s (Ts.realOperator (t - s) f.1), g'.1⟫_ℝ :=
      fun s hs ↦ by
        dsimp only [ψg]
        rw [← hsymmρ hs.1]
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
      have hd_in := hd1.inner ℝ hd2
      refine hd_in.congr_deriv ?_
      have hSg_domS : Tρ.realOperator s g'.1 ∈ Ts.generator.domain := hdom_eq ▸ hSg_dom
      rw [hgen_apply _ hSg_dom hSg_domS, inner_add_right, inner_neg_right, inner_neg_left]
      have hA_symm : ⟪Ts.generator ⟨Ts.realOperator (t - s) f.1, hSf_dom⟩,
          Tρ.realOperator s g'.1⟫_ℝ =
          ⟪Ts.realOperator (t - s) f.1, Ts.generator ⟨Tρ.realOperator s g'.1, hSg_domS⟩⟫_ℝ :=
        generator_inner_comm hsymm
          ⟨Ts.realOperator (t - s) f.1, hSf_dom⟩ ⟨Tρ.realOperator s g'.1, hSg_domS⟩
      rw [hA_symm]
      have hB_comm : ⟪Ts.realOperator (t - s) f.1, B (Tρ.realOperator s g'.1)⟫_ℝ =
          ⟪Tρ.realOperator s (B (Ts.realOperator (t - s) f.1)), g'.1⟫_ℝ := by
        rw [← hB_symm, ← hsymmρ hs.1]
      rw [hB_comm]; dsimp only [ψg']; ring
    have hcont_ψg' : ContinuousOn ψg' (Icc 0 t) := (hvec_cont.inner continuousOn_const).neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (fun s hs ↦ (hderiv s hs).continuousWithinAt)
      (fun s hs ↦ (hderiv s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      (hcont_ψg'.intervalIntegrable_of_Icc ht)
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
      (nhds (∫ s in Ioc 0 t, ⟪Tρ.realOperator s (B (Ts.realOperator (t - s) f.1)), g⟫_ℝ)) := by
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
  have heq_seq : (fun n ↦ ⟪Ts.realOperator t f.1, uSeq n⟫_ℝ - ⟪Tρ.realOperator t f.1, uSeq n⟫_ℝ) =
      fun n ↦ ∫ s in Ioc 0 t, ⟪Tρ.realOperator s (B (Ts.realOperator (t - s) f.1)), uSeq n⟫_ℝ :=
    funext fun n ↦ hdom_g ⟨uSeq n, hu_mem n⟩
  rw [heq_seq] at hLHS_lim
  exact tendsto_nhds_unique hLHS_lim hRHS_lim

/-- Pointwise Duhamel identity on `D(A)` for `t ≥ 0`:
`⟪P_t f, g⟫ - ⟪P_t^{(ρ)} f, g⟫ = ∫ s in Ioc 0 t, ⟪P_s^{(ρ)} (B_ρ (P_{t - s} f)), g⟫`. -/
private lemma duhamel_inner_eq_of_mem_domain (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht : 0 ≤ t)
    (f : (killedSemigroup hsys isOpen_univ).toStronglyContinuousSemigroup.domain)
    (g : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪(killedSemigroup hsys isOpen_univ).toStronglyContinuousSemigroup.realOperator t f.1, g⟫_ℝ -
      ⟪(truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup.realOperator t f.1, g⟫_ℝ =
      ∫ s in Ioc 0 t,
        ⟪(truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup.realOperator s
          (tailJumpOp hsys.admissible hρ
            ((killedSemigroup hsys isOpen_univ).toStronglyContinuousSemigroup.realOperator
              (t - s) f.1)), g⟫_ℝ :=
  duhamel_inner_eq_abstract (killedSemigroup hsys isOpen_univ) (truncatedSemigroup hsys hρ)
    (tailJumpOp hsys.admissible hρ)
    (killedSemigroup_inner_comm hsys isOpen_univ)
    (fun ht' u v ↦ truncatedSemigroup_inner_comm hsys hρ ht' u v)
    (inner_tailJumpOp_comm hsys.admissible hρ)
    (by rw [truncatedSemigroup_generator hsys hρ, truncatedGenerator_domain])
    (fun x hxρ hx ↦ by
      have hgen_eq := truncatedSemigroup_generator hsys hρ
      have hxT : x ∈ (truncatedGenerator hsys hρ).domain := by rw [← hgen_eq]; exact hxρ
      rw [linearPMap_apply_eq_of_eq hgen_eq hxρ hxT, truncatedGenerator_apply])
    ht f g

/-- The whole-space semigroup preserves nonnegativity and is an $L^1$-contraction on
$L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$. -/
theorem wholeSpaceSemigroup_nonneg_l1 (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {r : ℝ} (hr : 0 ≤ r)
    {h : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hh_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (h : EuclideanSpace ℝ (Fin d) → ℝ))
    (hh_int : Integrable (h : EuclideanSpace ℝ (Fin d) → ℝ) volume) :
    ((0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      ((killedSemigroup hsys isOpen_univ).toStronglyContinuousSemigroup.realOperator r h :
        EuclideanSpace ℝ (Fin d) → ℝ)) ∧
    Integrable
      ((killedSemigroup hsys isOpen_univ).toStronglyContinuousSemigroup.realOperator r h :
        EuclideanSpace ℝ (Fin d) → ℝ) volume ∧
    ∫ x, ((killedSemigroup hsys isOpen_univ).toStronglyContinuousSemigroup.realOperator r h :
        EuclideanSpace ℝ (Fin d) → ℝ) x ≤
      ∫ x, (h : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  let S := (killedSemigroup hsys isOpen_univ).toStronglyContinuousSemigroup
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity isOpen_univ
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [S.realOperator_zero, ContinuousLinearMap.id_apply]
    exact ⟨hh_nn, hh_int, le_rfl⟩
  · have hr_nn : 0 < (r.toNNReal : ℝ) := by rw [Real.coe_toNNReal r hr]; exact hr_pos
    have hSr_eq : (S.realOperator r h : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        fun x ↦ ∫ y, pD Set.univ r x y * (h : _) y := by
      have hcoe := coeFn_kernelCLM hp hr_nn h
      rw [← killedSemigroup_realOperator hsys isOpen_univ r] at hcoe
      refine (ae_of_ae_restrict_univ hcoe).trans (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [setIntegral_univ, Real.coe_toNNReal r hr]
    have hprod_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        pD Set.univ r q.1 q.2 * (h : _) q.2) (volume.prod volume) := by
      have hmeas_h : AEStronglyMeasurable (h : EuclideanSpace ℝ (Fin d) → ℝ) volume := by
        simpa [Measure.restrict_univ] using (Lp.memLp h).aestronglyMeasurable
      have hmeas_q : AEStronglyMeasurable
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            pD Set.univ r q.1 q.2 * (h : _) q.2) (volume.prod volume) :=
        ((hp.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul
          hmeas_h.comp_snd
      rw [integrable_prod_iff' hmeas_q]
      refine ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
      · have := (hp.integrable hr_pos y).mul_const ((h : _) y)
        exact this.congr (ae_of_all _ fun x ↦ by dsimp only; rw [hp.symm hr_pos x y])
      · have hnorm_eq : (fun y ↦ ∫ x, ‖pD Set.univ r x y * (h : _) y‖) =
            fun y ↦ survivalProb (pD Set.univ) Set.univ r y volume * |(h : _) y| := by
          ext y
          have : (fun x ↦ ‖pD Set.univ r x y * (h : _) y‖) =
              fun x ↦ pD Set.univ r y x * |(h : _) y| := by
            ext x
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp.nonneg hr_pos x y),
              hp.symm hr_pos x y]
          rw [this, integral_mul_const, survivalProb_apply, setIntegral_univ]
        rw [hnorm_eq]
        have hsurv_meas : StronglyMeasurable
            (fun y ↦ survivalProb (pD Set.univ) Set.univ r y volume) := by
          have hp_sm : StronglyMeasurable
              (Function.uncurry fun y x : EuclideanSpace ℝ (Fin d) ↦ pD Set.univ r y x) :=
            (hp.measurable.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
          have hsurv_eq : (fun y ↦ survivalProb (pD Set.univ) Set.univ r y volume) =
              fun y ↦ ∫ x, pD Set.univ r y x := by
            ext y; rw [survivalProb_apply, setIntegral_univ]
          rw [hsurv_eq]
          exact hp_sm.integral_prod_right
        refine hh_int.abs.mono'
          (hsurv_meas.aestronglyMeasurable.mul hh_int.abs.aestronglyMeasurable)
          (ae_of_all _ fun y ↦ ?_)
        have hsurv_nn : 0 ≤ survivalProb (pD Set.univ) Set.univ r y volume :=
          hp.survivalProb_nonneg hr_pos y
        rw [Real.norm_of_nonneg (mul_nonneg hsurv_nn (abs_nonneg _))]
        exact (mul_le_mul_of_nonneg_right (hp.survivalProb_le_one hr_pos y)
          (abs_nonneg _)).trans_eq (one_mul _)
    have hSr_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (S.realOperator r h : _) := by
      filter_upwards [hSr_eq] with x hx
      rw [hx]
      exact integral_nonneg_of_ae (by
        filter_upwards [hh_nn] with y hy; exact mul_nonneg (hp.nonneg hr_pos x y) hy)
    have hSr_int : Integrable (S.realOperator r h : EuclideanSpace ℝ (Fin d) → ℝ) volume :=
      hprod_int.integral_prod_left.congr hSr_eq.symm
    refine ⟨hSr_nn, hSr_int, ?_⟩
    calc ∫ x, (S.realOperator r h : _) x
        = ∫ x, ∫ y, pD Set.univ r x y * (h : _) y := integral_congr_ae hSr_eq
      _ = ∫ y, ∫ x, pD Set.univ r x y * (h : _) y := integral_integral_swap hprod_int
      _ = ∫ y, survivalProb (pD Set.univ) Set.univ r y volume * (h : _) y := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only
          rw [integral_mul_const, survivalProb_apply, setIntegral_univ]
          congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ hp.symm hr_pos x y)
      _ ≤ ∫ y, (h : _) y := by
          have h1 : Integrable (fun y ↦ survivalProb (pD Set.univ) Set.univ r y volume *
              (h : _) y) volume := by
            have hswap := hprod_int.integral_prod_right
            refine hswap.congr (ae_of_all _ fun y ↦ ?_)
            dsimp only
            rw [integral_mul_const, survivalProb_apply, setIntegral_univ]
            congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ hp.symm hr_pos x y)
          refine integral_mono_ae h1 hh_int ?_
          filter_upwards [hh_nn] with y hy
          exact (mul_le_mul_of_nonneg_right (hp.survivalProb_le_one hr_pos y) hy).trans_eq
            (one_mul _)

/-- Orbit averages `(1 / ε) • ∫ s in Ioc 0 ε, P_s f` preserve nonnegativity and $L^1$ norm. -/
theorem average_orbit_nonneg_l1 (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ε : ℝ} (hε : 0 < ε)
    {f : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (f : EuclideanSpace ℝ (Fin d) → ℝ))
    (hf_int : Integrable (f : EuclideanSpace ℝ (Fin d) → ℝ) volume) :
    let h := (1 / ε) • ∫ s in Ioc 0 ε,
      (killedSemigroup hsys isOpen_univ).toStronglyContinuousSemigroup.realOperator s f
    ((0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (h : EuclideanSpace ℝ (Fin d) → ℝ)) ∧
    Integrable (h : EuclideanSpace ℝ (Fin d) → ℝ) volume ∧
    ∫ x, (h : EuclideanSpace ℝ (Fin d) → ℝ) x ≤
      ∫ x, (f : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  intro h
  let S := (killedSemigroup hsys isOpen_univ).toStronglyContinuousSemigroup
  have hboch_int : IntegrableOn (fun s ↦ S.realOperator s f) (Ioc 0 ε) volume :=
    ((S.realOperator_continuousOn_Ici f).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hnn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (h : _) := by
    refine ae_nonneg_of_forall_inner_nonneg _ fun v hv ↦ ?_
    dsimp only [h]
    rw [real_inner_smul_left]
    refine mul_nonneg (by positivity) ?_
    have hcomm := (innerSL ℝ v).integral_comp_comm hboch_int
    rw [real_inner_comm, ← innerSL_apply_apply ℝ v, ← hcomm]
    refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
    rw [innerSL_apply_apply, real_inner_comm, L2.inner_def, setIntegral_univ]
    refine integral_nonneg_of_ae ?_
    filter_upwards [(wholeSpaceSemigroup_nonneg_l1 hsys hs.1.le hf_nn hf_int).1, hv] with x h1 h2
    rw [RCLike.inner_apply, conj_trivial]
    exact mul_nonneg h2 h1
  have hball_le : ∀ m : ℕ, ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (m + 1),
      (h : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ ∫ x, (f : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    intro m
    set U : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (m + 1)
    have hU_meas : MeasurableSet U := Metric.isOpen_ball.measurableSet
    have h1_mem : MemLp (U.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))) 2
        (volume.restrict Set.univ) := by
      rw [Measure.restrict_univ]
      exact memLp_indicator_const 2 hU_meas.nullMeasurableSet (1 : ℝ)
        (Or.inr measure_ball_lt_top.ne)
    let v := h1_mem.toLp (U.indicator (fun _ ↦ (1 : ℝ)))
    have hv_ae : U.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[volume] (v : _) := by
      simpa [Measure.restrict_univ] using h1_mem.coeFn_toLp.symm
    have hLHS : ∫ x in U, (h : EuclideanSpace ℝ (Fin d) → ℝ) x = ⟪h, v⟫_ℝ := by
      rw [L2.inner_def, setIntegral_univ, ← integral_indicator hU_meas]
      refine integral_congr_ae ?_
      filter_upwards [hv_ae] with x hx
      rw [RCLike.inner_apply, conj_trivial, ← hx]
      by_cases hxU : x ∈ U <;> simp [hxU]
    rw [hLHS]; dsimp only [h]
    rw [real_inner_smul_left]
    have hcomm := (innerSL ℝ v).integral_comp_comm hboch_int
    rw [real_inner_comm, ← innerSL_apply_apply ℝ v, ← hcomm]
    have hpt : ∀ s ∈ Ioc 0 ε, (innerSL ℝ v) (S.realOperator s f) ≤
        ∫ x, (f : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      intro s hs
      rw [innerSL_apply_apply, real_inner_comm, L2.inner_def, setIntegral_univ]
      obtain ⟨hSs_nn, hSs_int, hSs_l1⟩ := wholeSpaceSemigroup_nonneg_l1 hsys hs.1.le hf_nn hf_int
      calc ∫ x, ⟪(S.realOperator s f : _) x, (v : _) x⟫_ℝ
          ≤ ∫ x, (S.realOperator s f : _) x := by
            refine integral_mono_ae (integrable_inner_L2 (S.realOperator s f) v) hSs_int ?_
            filter_upwards [hv_ae, hSs_nn] with x h1 h2
            rw [RCLike.inner_apply, conj_trivial, ← h1]
            by_cases hxU : x ∈ U
            · rw [Set.indicator_of_mem hxU, one_mul]
            · rw [Set.indicator_of_notMem hxU, zero_mul]; exact h2
        _ ≤ ∫ x, (f : _) x := hSs_l1
    have hcont_iv : ContinuousOn (fun s ↦ (innerSL ℝ v) (S.realOperator s f)) (Icc 0 ε) :=
      ((innerSL ℝ v).continuous.comp_continuousOn
        ((S.realOperator_continuousOn_Ici f).mono Icc_subset_Ici_self))
    have hint_le : ∫ s in Ioc 0 ε, (innerSL ℝ v) (S.realOperator s f) ≤
        ε * ∫ x, (f : _) x := by
      calc ∫ s in Ioc 0 ε, (innerSL ℝ v) (S.realOperator s f)
          ≤ ∫ _s in Ioc (0 : ℝ) ε, ∫ x, (f : _) x :=
            setIntegral_mono_on (hcont_iv.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
              (integrableOn_const (by simp)) measurableSet_Ioc hpt
        _ = ε * ∫ x, (f : _) x := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le hε.le, sub_zero, smul_eq_mul]
    calc (1 / ε) * ∫ s in Ioc 0 ε, (innerSL ℝ v) (S.realOperator s f)
        ≤ (1 / ε) * (ε * ∫ x, (f : _) x) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = ∫ x, (f : _) x := by field_simp [hε.ne']
  obtain ⟨hh_int, hh_le⟩ := integrable_and_integral_le_of_ball_le
    (integral_nonneg_of_ae hf_nn) hnn hball_le
  exact ⟨hnn, hh_int, hh_le⟩

/-- **One-Step Duhamel Meyer Comparison**: for any $\rho > 0$, any pointwise tail kernel bound
$J(x, y) \le M_{\mathrm{tail}}$ on $\{\|x - y\| > \rho\}$, any $t \ge 0$, and any nonnegative
$f, g \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$,
$$\langle P_t f, g\rangle \le \langle P_t^{(\rho)} f, g\rangle +
t\,M_{\mathrm{tail}}\,\Bigl(\int f\Bigr)\Bigl(\int g\Bigr).$$ -/
theorem duhamel_wholeSpace_le_truncated (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ M_tail : ℝ} (hρ : 0 < ρ) (hM_nn : 0 ≤ M_tail)
    (hM : ∀ x y : EuclideanSpace ℝ (Fin d), ρ < ‖x - y‖ →
      stableLikeJumpKernel β α ψ κ x y ≤ M_tail)
    {t : ℝ} (ht : 0 ≤ t)
    {f g : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (f : EuclideanSpace ℝ (Fin d) → ℝ))
    (hg_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (g : EuclideanSpace ℝ (Fin d) → ℝ))
    (hf_int : Integrable (f : EuclideanSpace ℝ (Fin d) → ℝ) volume)
    (hg_int : Integrable (g : EuclideanSpace ℝ (Fin d) → ℝ) volume) :
    ⟪(killedSemigroup hsys isOpen_univ).toStronglyContinuousSemigroup.realOperator t f, g⟫_ℝ ≤
      ⟪(truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup.realOperator t f, g⟫_ℝ +
        t * M_tail * (∫ x, (f : EuclideanSpace ℝ (Fin d) → ℝ) x) *
          (∫ x, (g : EuclideanSpace ℝ (Fin d) → ℝ) x) := by
  let S := (killedSemigroup hsys isOpen_univ).toStronglyContinuousSemigroup
  let Sρ := (truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup
  let B := tailJumpOp hsys.admissible hρ
  -- Step 1: Prove the bound when `h ∈ S.domain` is nonnegative and integrable.
  have hdom_case : ∀ (h : S.domain),
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (h.1 : _) →
      Integrable (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume →
      ⟪S.realOperator t h.1, g⟫_ℝ ≤
        ⟪Sρ.realOperator t h.1, g⟫_ℝ +
          t * M_tail * (∫ x, (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) *
            (∫ x, (g : EuclideanSpace ℝ (Fin d) → ℝ) x) := by
    intro h hh_nn hh_int
    have hduh := duhamel_inner_eq_of_mem_domain hsys hρ ht h g
    have hstep : ∀ s ∈ Ioc (0 : ℝ) t,
        ⟪Sρ.realOperator s (B (S.realOperator (t - s) h.1)), g⟫_ℝ ≤
          M_tail * (∫ x, (h.1 : _) x) * (∫ x, (g : _) x) := by
      intro s hs
      have hts_nn : 0 ≤ t - s := by linarith [hs.2]
      obtain ⟨hSh_nn, hSh_int, hSh_l1⟩ :=
        wholeSpaceSemigroup_nonneg_l1 hsys hts_nn hh_nn hh_int
      have hSg_nn := truncatedSemigroup_nonneg hsys hρ hs.1.le hg_nn
      obtain ⟨hSg_int, hSg_l1⟩ := truncatedSemigroup_l1_contraction hsys hρ hs.1.le hg_int
      rw [truncatedSemigroup_inner_comm hsys hρ hs.1.le]
      set u := S.realOperator (t - s) h.1
      have hBu_le : ∀ᵐ x ∂volume, (B u : EuclideanSpace ℝ (Fin d) → ℝ) x ≤
          M_tail * ∫ y, (u : EuclideanSpace ℝ (Fin d) → ℝ) y := by
        filter_upwards [coeFn_tailJumpOp hsys.admissible hρ u, hSh_nn] with x hxB hxu
        rw [hxB]
        have hrate_nn : 0 ≤ tailRate β α ψ κ ρ x * (u : _) x :=
          mul_nonneg (tailRate_nonneg hsys.admissible.hasTemperingProfile
            hsys.admissible.hasEllipticHolderJumpCoeff ρ x) hxu
        have hK_le : ∫ y, tailJumpKernel β α ψ κ ρ x y * (u : _) y ≤
            M_tail * ∫ y, (u : _) y := by
          rw [← integral_const_mul]
          have hmeas_y : Measurable (fun y ↦ tailJumpKernel β α ψ κ ρ x y) := by
            have hcomp := (measurable_tailJumpKernel hsys.admissible.hasTemperingProfile
              hsys.admissible.hasEllipticHolderJumpCoeff ρ).comp (measurable_prodMk_left (x := x))
            simpa only [Function.comp_def, Function.uncurry_apply_pair] using hcomp
          have hint_Ky : Integrable (fun y ↦ tailJumpKernel β α ψ κ ρ x y * (u : _) y) volume := by
            refine (hSh_int.const_mul M_tail).mono'
              (hmeas_y.aestronglyMeasurable.mul hSh_int.aestronglyMeasurable) ?_
            filter_upwards [hSh_nn] with y hy
            rw [Real.norm_of_nonneg (mul_nonneg (tailJumpKernel_nonneg
              hsys.admissible.hasTemperingProfile hsys.admissible.hasEllipticHolderJumpCoeff ρ x y)
              hy)]
            refine mul_le_mul_of_nonneg_right ?_ hy
            rw [tailJumpKernel_def]
            split_ifs with hgt
            · exact hM x y hgt
            · exact hM_nn
          refine integral_mono_ae hint_Ky (hSh_int.const_mul M_tail) ?_
          filter_upwards [hSh_nn] with y hy
          refine mul_le_mul_of_nonneg_right ?_ hy
          rw [tailJumpKernel_def]
          split_ifs with hgt
          · exact hM x y hgt
          · exact hM_nn
        linarith
      rw [L2.inner_def, setIntegral_univ]
      have hstep1 : ∫ x, ⟪(B u : _) x, (Sρ.realOperator s g : _) x⟫_ℝ ≤
          (M_tail * ∫ y, (u : _) y) * ∫ x, (Sρ.realOperator s g : _) x := by
        rw [← integral_const_mul]
        refine integral_mono_ae (integrable_inner_L2 (B u) (Sρ.realOperator s g))
          (hSg_int.const_mul _) ?_
        filter_upwards [hBu_le, hSg_nn] with x h1 h2
        rw [RCLike.inner_apply, conj_trivial, mul_comm]
        exact mul_le_mul_of_nonneg_right h1 h2
      have hSg_eq : ∫ x, (Sρ.realOperator s g : _) x ≤ ∫ x, (g : _) x := by
        have h1 : ∫ x, (Sρ.realOperator s g : _) x = ∫ x, |(Sρ.realOperator s g : _) x| :=
          integral_congr_ae (hSg_nn.mono fun x hx ↦ (abs_of_nonneg hx).symm)
        have h2 : ∫ x, (g : _) x = ∫ x, |(g : _) x| :=
          integral_congr_ae (hg_nn.mono fun x hx ↦ (abs_of_nonneg hx).symm)
        rw [h1, h2]; exact hSg_l1
      calc ∫ x, ⟪(B u : _) x, (Sρ.realOperator s g : _) x⟫_ℝ
          ≤ (M_tail * ∫ y, (u : _) y) * ∫ x, (Sρ.realOperator s g : _) x := hstep1
        _ ≤ (M_tail * ∫ y, (h.1 : _) y) * ∫ x, (g : _) x :=
            mul_le_mul (mul_le_mul_of_nonneg_left hSh_l1 hM_nn) hSg_eq
              (integral_nonneg_of_ae hSg_nn)
              (mul_nonneg hM_nn (integral_nonneg_of_ae hh_nn))
        _ = M_tail * (∫ x, (h.1 : _) x) * (∫ x, (g : _) x) := by ring
    have hcont_int : ContinuousOn (fun s ↦
        ⟪Sρ.realOperator s (B (S.realOperator (t - s) h.1)), g⟫_ℝ) (Icc 0 t) := by
      have h1 : ContinuousOn (fun s ↦ B (S.realOperator (t - s) h.1)) (Icc 0 t) :=
        B.continuous.comp_continuousOn
          ((S.realOperator_continuousOn_Ici h.1).comp
            (continuous_const.sub continuous_id).continuousOn
            fun s hs ↦ by simp only [mem_Ici]; linarith [hs.2])
      exact (continuousOn_semigroup_comp (truncatedSemigroup hsys hρ) h1).inner continuousOn_const
    have hint_le : ∫ s in Ioc 0 t, ⟪Sρ.realOperator s (B (S.realOperator (t - s) h.1)), g⟫_ℝ ≤
        t * M_tail * (∫ x, (h.1 : _) x) * (∫ x, (g : _) x) := by
      calc ∫ s in Ioc 0 t, ⟪Sρ.realOperator s (B (S.realOperator (t - s) h.1)), g⟫_ℝ
          ≤ ∫ _s in Ioc (0 : ℝ) t, M_tail * (∫ x, (h.1 : _) x) * (∫ x, (g : _) x) :=
            setIntegral_mono_on (hcont_int.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
              (integrableOn_const (by simp)) measurableSet_Ioc hstep
        _ = t * M_tail * (∫ x, (h.1 : _) x) * (∫ x, (g : _) x) := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le ht, sub_zero, smul_eq_mul]; ring
    linarith
  -- Step 2: Approximate `f` by `h_n = (1 / ε_n) • ∫ s in Ioc 0 ε_n, S s f ∈ D(A)`.
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let hSeq : ℕ → Lp ℝ 2 (volume.restrict Set.univ) := fun n ↦
    (1 / ε n) • ∫ s in Ioc 0 (ε n), S.realOperator s f
  have hh_dom : ∀ n, hSeq n ∈ S.domain := fun n ↦
    S.domain.smul_mem (1 / ε n) (S.integral_orbit_mem_domain f (ε n))
  have hh_lim : Tendsto hSeq atTop (nhds f) := by
    have hε_tend : Tendsto ε atTop (nhdsWithin 0 (Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun n ↦ by rw [mem_Ioi]; dsimp only [ε]; positivity)
    exact (S.tendsto_average_orbit_zero f).comp hε_tend
  have hbound_n : ∀ n, ⟪S.realOperator t (hSeq n), g⟫_ℝ ≤
      ⟪Sρ.realOperator t (hSeq n), g⟫_ℝ +
        t * M_tail * (∫ x, (f : _) x) * (∫ x, (g : _) x) := fun n ↦ by
    have hε_pos : 0 < ε n := by dsimp only [ε]; positivity
    obtain ⟨h1, h2, h3⟩ := average_orbit_nonneg_l1 hsys hε_pos hf_nn hf_int
    have hd := hdom_case ⟨hSeq n, hh_dom n⟩ h1 h2
    have hcoeff : 0 ≤ t * M_tail * (∫ x, (g : _) x) :=
      mul_nonneg (mul_nonneg ht hM_nn) (integral_nonneg_of_ae hg_nn)
    calc ⟪S.realOperator t (hSeq n), g⟫_ℝ
        ≤ ⟪Sρ.realOperator t (hSeq n), g⟫_ℝ +
            t * M_tail * (∫ x, (hSeq n : _) x) * (∫ x, (g : _) x) := hd
      _ ≤ ⟪Sρ.realOperator t (hSeq n), g⟫_ℝ +
            t * M_tail * (∫ x, (f : _) x) * (∫ x, (g : _) x) := by
          have := mul_le_mul_of_nonneg_left h3 hcoeff
          linarith
  have hlim_L : Tendsto (fun n ↦ ⟪S.realOperator t (hSeq n), g⟫_ℝ) atTop
      (nhds ⟪S.realOperator t f, g⟫_ℝ) :=
    (((S.realOperator t).continuous.tendsto f).comp hh_lim).inner tendsto_const_nhds
  have hlim_R : Tendsto (fun n ↦ ⟪Sρ.realOperator t (hSeq n), g⟫_ℝ +
      t * M_tail * (∫ x, (f : _) x) * (∫ x, (g : _) x)) atTop
      (nhds (⟪Sρ.realOperator t f, g⟫_ℝ +
        t * M_tail * (∫ x, (f : _) x) * (∫ x, (g : _) x))) :=
    ((((Sρ.realOperator t).continuous.tendsto f).comp hh_lim).inner tendsto_const_nhds).add
      tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hlim_L hlim_R (Eventually.of_forall hbound_n)

end DuhamelMeyer

end ProbabilityTheory
