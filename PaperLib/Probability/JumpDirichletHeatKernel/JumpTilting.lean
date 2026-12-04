module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpCutoff

import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative

/-!
# Tilted $L^1$ Growth Bound for `truncCanSemigroup`

Proves the exponentially tilted $L^1$ growth bound for `truncCanSemigroup hadm hρ` acting on
`↥(dirichletL2Submodule d Set.univ)`:
- `trunc_average_orbit_nonneg_l1`: nonnegativity and $L^1$-contraction for Steklov orbit
  averages;
- `tilted_truncSemigroup_l1_growth`:
  $\int e^{\varphi} P_t^{(\rho)} g \le e^{M_1 t} \int e^{\varphi} g$
  for compactly supported $C^2$-bounded tilts $\varphi$ and nonnegative $g \in L^1 \cap L^2$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace ProbabilityTheory

section TiltedGrowth

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma linearPMap_apply_eq_local {H : Type*} [AddCommGroup H] [Module ℝ H]
    {A B : H →ₗ.[ℝ] H} (hAB : A = B) {x : H} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst hAB; rfl

private lemma integrable_inner_dirichletL2
    (u v : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) :
    Integrable (fun x ↦ (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
      (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) volume :=
  (Lp.memLp u.1).integrable_mul (Lp.memLp v.1)

private lemma integrable_bdd_mul_local {f g : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hf : Integrable f volume) (hg : Measurable g) (_hB : 0 ≤ B) (hbd : ∀ x, |g x| ≤ B) :
    Integrable (fun x ↦ g x * f x) volume := by
  refine (hf.norm.const_mul B).mono' (hg.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hbd x) (abs_nonneg _)

private lemma integrable_mul_bdd_local {f g : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hf : Integrable f volume) (hg : Measurable g) (_hB : 0 ≤ B) (hbd : ∀ x, |g x| ≤ B) :
    Integrable (fun x ↦ f x * g x) volume := by
  refine (hf.norm.const_mul B).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hbd x) (abs_nonneg _)

private lemma integral_le_of_nonneg_abs_le {f h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] f)
    (hh_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] h)
    (habs : ∫ x, |f x| ≤ ∫ x, |h x|) :
    ∫ x, f x ≤ ∫ x, h x := by
  have h1 : ∫ x, f x = ∫ x, |f x| :=
    integral_congr_ae (hf_nn.mono fun x hx ↦ (abs_of_nonneg hx).symm)
  have h2 : ∫ x, |h x| = ∫ x, h x :=
    integral_congr_ae (hh_nn.mono fun x hx ↦ abs_of_nonneg hx)
  linarith

private lemma integral_mul_le_exp_add_local
    {f expφ truncη : EuclideanSpace ℝ (Fin d) → ℝ} {M_L1 ε I₀ : ℝ}
    (hf_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] f)
    (hf_int : Integrable f volume)
    (hf_l1 : ∫ x, f x ≤ I₀) (hε : 0 ≤ ε)
    (hexp_int : Integrable (fun x ↦ expφ x * f x) volume)
    (hLHS_int : Integrable (fun x ↦ f x * truncη x) volume)
    (hpt : ∀ x, truncη x ≤ M_L1 * expφ x + ε) :
    ∫ x, f x * truncη x ≤ M_L1 * (∫ x, expφ x * f x) + ε * I₀ := by
  have hRHS_int : Integrable (fun x ↦ M_L1 * (expφ x * f x) + ε * f x) volume :=
    (hexp_int.const_mul M_L1).add (hf_int.const_mul ε)
  have h_add_eq : ∫ x, (M_L1 * (expφ x * f x) + ε * f x) =
      M_L1 * (∫ x, expφ x * f x) + ε * ∫ x, f x := by
    rw [integral_add (hexp_int.const_mul M_L1) (hf_int.const_mul ε),
      integral_const_mul, integral_const_mul]
  calc ∫ x, f x * truncη x
      ≤ ∫ x, (M_L1 * (expφ x * f x) + ε * f x) := by
        refine integral_mono_ae hLHS_int hRHS_int ?_
        filter_upwards [hf_nn] with x hx
        have h1 := mul_le_mul_of_nonneg_left (hpt x) hx
        linarith
    _ = M_L1 * (∫ x, expφ x * f x) + ε * ∫ x, f x := h_add_eq
    _ ≤ M_L1 * (∫ x, expφ x * f x) + ε * I₀ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hf_l1 hε)

private lemma inner_le_integral_exp_of_ae_le_local
    (u v : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    {η w : EuclideanSpace ℝ (Fin d) → ℝ} {Mφ : ℝ}
    (hu_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (u.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hu_int : Integrable (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume)
    (hv_ae : η =ᵐ[volume] (v.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hw_meas : Measurable w) (hw_bdd : ∀ x, |w x| ≤ Real.exp Mφ)
    (hη_le : ∀ x, η x ≤ w x) :
    ⟪u, v⟫ ≤ ∫ x, w x * (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  have h0 : ⟪u, v⟫ = ∫ x, (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
      (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    change ⟪u.1, v.1⟫ = _; exact dirichletL2_inner_eq d u.1 v.1
  rw [h0]
  have h1 : ∫ x, (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
        (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) x =
      ∫ x, η x * (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    refine integral_congr_ae ?_
    filter_upwards [hv_ae] with x hx; rw [← hx, mul_comm]
  rw [h1]
  have hR := integrable_bdd_mul_local hu_int hw_meas (Real.exp_nonneg Mφ) hw_bdd
  have hL : Integrable (fun x ↦ η x * (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) volume := by
    refine (integrable_inner_dirichletL2 u v).congr ?_
    filter_upwards [hv_ae] with x hx; rw [← hx, mul_comm]
  refine integral_mono_ae hL hR ?_
  filter_upwards [hu_nn] with x hx
  exact mul_le_mul_of_nonneg_right (hη_le x) hx

private lemma integral_mul_add_const_Ioc_eq {I : ℝ → ℝ} {M_L1 c₀ r : ℝ}
    (hr : 0 ≤ r) (hI_int : IntegrableOn I (Ioc 0 r) volume) :
    ∫ s in Ioc 0 r, (M_L1 * I s + c₀) = M_L1 * (∫ s in Ioc 0 r, I s) + r * c₀ := by
  rw [integral_add (hI_int.const_mul M_L1)
    (integrableOn_const (s := Ioc 0 r) (hs := measure_Ioc_lt_top.ne)),
    integral_const_mul, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioc_of_le hr, sub_zero]

private lemma tendsto_integral_bump_mul_local
    {w f : EuclideanSpace ℝ (Fin d) → ℝ} {ψm : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {rad : ℕ → ℝ} {M : ℝ}
    (hf_int : Integrable f volume)
    (hrad_pos : ∀ m, 0 < rad m)
    (hrad_ge : ∀ x : EuclideanSpace ℝ (Fin d), ∃ N : ℕ, ∀ m ≥ N, ‖x‖ ≤ rad m / 2)
    (hψm_eq : ∀ m x, ψm m x = unitQuinticBump 0 (rad m) x * w x)
    (hψm_meas : ∀ m, Measurable (ψm m))
    (hψm_bdd : ∀ m x, |ψm m x| ≤ M) :
    Tendsto (fun m : ℕ ↦ ∫ x, ψm m x * f x) atTop (nhds (∫ x, w x * f x)) := by
  refine tendsto_integral_of_dominated_convergence
    (fun x ↦ M * |f x|)
    (fun m ↦ (hψm_meas m).aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
    (hf_int.norm.const_mul M)
    (fun m ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hψm_bdd m x) (abs_nonneg _))
    (ae_of_all _ fun x ↦ ?_)
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := hrad_ge x
  filter_upwards [Filter.eventually_ge_atTop N] with m hm
  rw [hψm_eq m x,
    unitQuinticBump_eq_one_of_norm_le (hrad_pos m) (by simpa only [sub_zero] using hN m hm),
    one_mul]

private lemma tendsto_inner_bump_mul_local
    (u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    (ψSub : ℕ → ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    {w : EuclideanSpace ℝ (Fin d) → ℝ} {ψm : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {rad : ℕ → ℝ} {M : ℝ}
    (hu_int : Integrable (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume)
    (hψSub_ae : ∀ m, ψm m =ᵐ[volume] (ψSub m).1)
    (hrad_pos : ∀ m, 0 < rad m)
    (hrad_ge : ∀ x : EuclideanSpace ℝ (Fin d), ∃ N : ℕ, ∀ m ≥ N, ‖x‖ ≤ rad m / 2)
    (hψm_eq : ∀ m x, ψm m x = unitQuinticBump 0 (rad m) x * w x)
    (hψm_meas : ∀ m, Measurable (ψm m))
    (hψm_bdd : ∀ m x, |ψm m x| ≤ M) :
    Tendsto (fun m : ℕ ↦ ⟪u, ψSub m⟫) atTop
      (nhds (∫ x, w x * (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x)) := by
  have heq : ∀ m : ℕ, ⟪u, ψSub m⟫ =
      ∫ x, ψm m x * (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := fun m ↦ by
    change ⟪u.1, (ψSub m).1⟫ = _
    rw [dirichletL2_inner_eq]
    refine integral_congr_ae ?_
    filter_upwards [hψSub_ae m] with x hx
    rw [← hx, mul_comm]
  exact (tendsto_integral_bump_mul_local hu_int hrad_pos hrad_ge hψm_eq hψm_meas hψm_bdd).congr
    (fun m ↦ (heq m).symm)

private lemma inner_semigroup_sub_eq_integral_gen {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (Ts : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (f : Ts.domain) (w : H) {t : ℝ} (ht : 0 ≤ t) :
    ⟪Ts.realOperator t f.1, w⟫_ℝ - ⟪f.1, w⟫_ℝ =
      ∫ s in Ioc 0 t,
        ⟪Ts.generator ⟨Ts.realOperator s f.1, by
            rw [Ts.generator_domain]; exact Ts.realOperator_mem_domain f.2⟩, w⟫_ℝ := by
  let z : H := Ts.generator ⟨f.1, by rw [Ts.generator_domain]; exact f.2⟩
  have hcont : ContinuousOn (fun s ↦ ⟪Ts.realOperator s f.1, w⟫_ℝ) (Icc 0 t) :=
    ((Ts.realOperator_continuousOn_Ici f.1).mono Icc_subset_Ici_self).inner continuousOn_const
  have hcont_z : ContinuousOn (fun s ↦ ⟪Ts.realOperator s z, w⟫_ℝ) (Icc 0 t) :=
    ((Ts.realOperator_continuousOn_Ici z).mono Icc_subset_Ici_self).inner continuousOn_const
  have hz_int : IntervalIntegrable (fun s ↦ ⟪Ts.realOperator s z, w⟫_ℝ) volume 0 t :=
    hcont_z.intervalIntegrable_of_Icc ht
  have hderiv : ∀ s ∈ Ioo 0 t,
      HasDerivWithinAt (fun r ↦ ⟪Ts.realOperator r f.1, w⟫_ℝ)
        ⟪Ts.realOperator s z, w⟫_ℝ (Ioi s) s := fun s hs ↦ by
    have hd := (Ts.realOperator_hasDerivWithinAt_map_generator f hs.1.le).mono Ioi_subset_Ici_self
    have h1 := hd.inner ℝ (hasDerivWithinAt_const s (Ioi s) w)
    simpa only [inner_zero_right, zero_add] using h1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hcont hderiv hz_int
  rw [Ts.realOperator_zero_apply, intervalIntegral.integral_of_le ht] at hftc
  rw [← hftc]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  dsimp only [z]
  rw [Ts.realOperator_generator_map f]

private lemma average_orbit_nonneg_l1_abs
    (Ts : TauCeti.Semigroups.StronglyContinuousSemigroup
      ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    (hTs_nn : ∀ {s : ℝ}
      {u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))},
      0 ≤ s → (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (u.1 : _) →
        (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] ((Ts.realOperator s u).1 : _))
    (hTs_l1 : ∀ {s : ℝ}
      {u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))},
      0 ≤ s → Integrable (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume →
        Integrable ((Ts.realOperator s u).1 : EuclideanSpace ℝ (Fin d) → ℝ) volume ∧
        ∫ x, |((Ts.realOperator s u).1 : EuclideanSpace ℝ (Fin d) → ℝ) x| ≤
          ∫ x, |(u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x|)
    {ε : ℝ} (hε : 0 < ε)
    {f : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (f.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hf_int : Integrable (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume) :
    let h := (1 / ε) • ∫ s in Ioc 0 ε, Ts.realOperator s f
    ((0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (h.1 : EuclideanSpace ℝ (Fin d) → ℝ)) ∧
    Integrable (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume ∧
    ∫ x, (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x ≤
      ∫ x, (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  intro h
  have hboch_int : IntegrableOn (fun s ↦ Ts.realOperator s f) (Ioc 0 ε) volume :=
    ((Ts.realOperator_continuousOn_Ici f).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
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
      change 0 ≤ ⟪((Ts.realOperator s f).1), ((wholeL2Equiv d).symm v).1⟫
      rw [dirichletL2_inner_eq]
      refine integral_nonneg_of_ae ?_
      filter_upwards [hTs_nn hs.1.le hf_nn, hv_nn] with x h1 h2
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
    have hpt : ∀ s ∈ Ioc 0 ε, (innerSL ℝ v) (Ts.realOperator s f) ≤
        ∫ x, (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      intro s hs
      rw [innerSL_apply_apply, real_inner_comm]
      change ⟪((Ts.realOperator s f).1), v.1⟫ ≤ _
      rw [dirichletL2_inner_eq]
      have hSs_nn := hTs_nn hs.1.le hf_nn
      have hSs_c := hTs_l1 hs.1.le hf_int
      have hSs_l1 := integral_le_of_nonneg_abs_le hSs_nn hf_nn hSs_c.2
      calc ∫ x, ((Ts.realOperator s f).1 : _) x * (v.1 : _) x
          ≤ ∫ x, ((Ts.realOperator s f).1 : _) x := by
            refine integral_mono_ae ((Lp.memLp _).integrable_mul (Lp.memLp _)) hSs_c.1 ?_
            filter_upwards [hv_ae, hSs_nn] with x h1 h2
            rw [← h1]
            by_cases hxU : x ∈ U
            · simp [hxU]
            · simp only [hxU, Set.indicator_of_notMem, not_false_eq_true, mul_zero]; exact h2
        _ ≤ ∫ x, (f.1 : _) x := hSs_l1
    have hcont_iv : ContinuousOn (fun s ↦ (innerSL ℝ v) (Ts.realOperator s f)) (Icc 0 ε) :=
      (innerSL ℝ v).continuous.comp_continuousOn
        ((Ts.realOperator_continuousOn_Ici f).mono Icc_subset_Ici_self)
    have hint_le : ∫ s in Ioc 0 ε, (innerSL ℝ v) (Ts.realOperator s f) ≤
        ε * ∫ x, (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      calc ∫ s in Ioc 0 ε, (innerSL ℝ v) (Ts.realOperator s f)
          ≤ ∫ _s in Ioc (0 : ℝ) ε, ∫ x, (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x :=
            setIntegral_mono_on (hcont_iv.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
              (integrableOn_const (by simp)) measurableSet_Ioc hpt
        _ = ε * ∫ x, (f.1 : _) x := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le hε.le, sub_zero, smul_eq_mul]
    calc (1 / ε) * ∫ s in Ioc 0 ε, (innerSL ℝ v) (Ts.realOperator s f)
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
      · let m : ℕ := Nat.floor ‖x‖ + 1
        have hm : ‖x‖ < ((m : ℕ) : ℝ) := by
          push_cast [m]; exact Nat.lt_floor_add_one ‖x‖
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

/-- Steklov orbit average of `truncCanSemigroup hadm hρ` preserves nonnegativity and $L^1$ bound. -/
lemma trunc_average_orbit_nonneg_l1 (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    {f : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (f.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hf_int : Integrable (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume) :
    let h := (1 / ε) • ∫ s in Ioc 0 ε,
      (truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator s f
    ((0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (h.1 : EuclideanSpace ℝ (Fin d) → ℝ)) ∧
    Integrable (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume ∧
    ∫ x, (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x ≤
      ∫ x, (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x :=
  average_orbit_nonneg_l1_abs
    (truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup
    (fun hs hnn ↦ truncSemigroup_nonneg hadm hρ hs hnn)
    (fun hs hint ↦ truncSemigroup_l1_contraction hadm hρ hs hint)
    hε hf_nn hf_int

private lemma inner_gen_tilted_cutoff_le_abs
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ)
    (Ts : TauCeti.Semigroups.StronglyContinuousSemigroup
      ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    (hTs_nn : ∀ {s : ℝ}
      {u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))},
      0 ≤ s → (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (u.1 : _) →
        (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] ((Ts.realOperator s u).1 : _))
    (hTs_l1 : ∀ {s : ℝ}
      {u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))},
      0 ≤ s → Integrable (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume →
        Integrable ((Ts.realOperator s u).1 : EuclideanSpace ℝ (Fin d) → ℝ) volume ∧
        ∫ x, |((Ts.realOperator s u).1 : EuclideanSpace ℝ (Fin d) → ℝ) x| ≤
          ∫ x, |(u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x|)
    (hTs_gen : ∀ (u : Ts.domain),
      Integrable (u.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume →
      ∀ {η : EuclideanSpace ℝ (Fin d) → ℝ}
        {ηSub : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
        {M₀ M₁ M₂ δ : ℝ},
        ηSub ∈ Set.range (dirichletFormFst hadm Set.univ) →
        η ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ →
        η =ᵐ[volume] (ηSub.1 : EuclideanSpace ℝ (Fin d) → ℝ) →
        0 ≤ M₀ → 0 ≤ M₁ → 0 ≤ M₂ → 0 < δ →
        (∀ x, |η x| ≤ M₀) →
        (∀ x h, ‖h‖ < δ → |η (x + h) - η x| ≤ M₁ * ‖h‖) →
        (∀ x h, ‖h‖ < δ → |η (x + h) + η (x - h) - 2 * η x| ≤ M₂ * ‖h‖ ^ 2) →
        ⟪Ts.generator ⟨u.1, by rw [Ts.generator_domain]; exact u.2⟩, ηSub⟫ =
          ∫ x, (u.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
            truncatedNonlocalGenerator β α ψ κ ρ η x)
    {φ η : EuclideanSpace ℝ (Fin d) → ℝ}
    {Mφ M_L1 ε M₁ M₂' δ : ℝ} (hε : 0 ≤ ε)
    (hM₁_nn : 0 ≤ M₁) (hM₂'_nn : 0 ≤ M₂') (hδ_pos : 0 < δ)
    (hexp_cont : Continuous (fun x ↦ Real.exp (φ x)))
    (hexp_bdd : ∀ x, |Real.exp (φ x)| ≤ Real.exp Mφ)
    (hη_dom : η ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hη_bdd : ∀ x, |η x| ≤ Real.exp Mφ)
    (hη_lip : ∀ x h, ‖h‖ < δ → |η (x + h) - η x| ≤ M₁ * ‖h‖)
    (hη_c2 : ∀ x h, ‖h‖ < δ →
      |η (x + h) + η (x - h) - 2 * η x| ≤ M₂' * ‖h‖ ^ 2)
    (hη_gen_le : ∀ x,
      truncatedNonlocalGenerator β α ψ κ ρ η x ≤ M_L1 * Real.exp (φ x) + ε)
    {ηSub : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hηSub_form : ηSub ∈ Set.range (dirichletFormFst hadm Set.univ))
    (hηSub_ae : η =ᵐ[volume] (ηSub.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (h : Ts.domain)
    (hh_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hh_int : Integrable (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume)
    {s : ℝ} (hs : 0 ≤ s) :
    ⟪Ts.generator ⟨Ts.realOperator s h.1, by
        rw [Ts.generator_domain]; exact Ts.realOperator_mem_domain h.2⟩, ηSub⟫ ≤
      M_L1 * (∫ x, Real.exp (φ x) *
        ((Ts.realOperator s h.1).1 : EuclideanSpace ℝ (Fin d) → ℝ) x) +
      ε * ∫ x, (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  have hmb := truncatedNonlocalGenerator_measurable_and_bdd_aux hadm hρ hη_dom.1
    (Real.exp_nonneg Mφ) hM₁_nn hM₂'_nn hδ_pos hη_bdd hη_lip hη_c2
  have hTs_nn := hTs_nn hs hh_nn
  have hTs_c := hTs_l1 hs hh_int
  have hgen := hTs_gen ⟨Ts.realOperator s h.1, Ts.realOperator_mem_domain h.2⟩ hTs_c.1
    hηSub_form hη_dom hηSub_ae (Real.exp_nonneg Mφ) hM₁_nn hM₂'_nn hδ_pos
    hη_bdd hη_lip hη_c2
  have hTs_exp_int :=
    integrable_bdd_mul_local hTs_c.1 hexp_cont.measurable (Real.exp_nonneg Mφ) hexp_bdd
  have hLHS_int :=
    integrable_mul_bdd_local hTs_c.1 hmb.1 hmb.2.choose_spec.1 hmb.2.choose_spec.2
  have hTs_l1' := integral_le_of_nonneg_abs_le hTs_nn hh_nn hTs_c.2
  exact hgen.le.trans (integral_mul_le_exp_add_local hTs_nn hTs_c.1 hTs_l1' hε
    hTs_exp_int hLHS_int hη_gen_le)

private lemma inner_semigroup_le_integral_of_gen_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (Ts : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    {M_L1 ε r I0 I1 c1 : ℝ} (hr : 0 ≤ r)
    {I : ℝ → ℝ} (hI_int : IntegrableOn I (Ioc 0 r) volume)
    (ηSub : H) (h : Ts.domain)
    (hI0_le : ⟪h.1, ηSub⟫_ℝ ≤ I0)
    (hgen_pt : ∀ s ∈ Ioc 0 r,
      ⟪Ts.generator ⟨Ts.realOperator s h.1, by
          rw [Ts.generator_domain]; exact Ts.realOperator_mem_domain h.2⟩, ηSub⟫_ℝ ≤
        M_L1 * I s + ε * I1)
    (hI1_eq : ∫ s in Ioc 0 r, I s = c1) :
    ⟪Ts.realOperator r h.1, ηSub⟫_ℝ ≤ I0 + M_L1 * c1 + r * ε * I1 := by
  have hftc := inner_semigroup_sub_eq_integral_gen Ts h ηSub hr
  have hLHS_int_t : IntegrableOn (fun s ↦
      ⟪Ts.generator ⟨Ts.realOperator s h.1, by
          rw [Ts.generator_domain]; exact Ts.realOperator_mem_domain h.2⟩, ηSub⟫_ℝ)
      (Ioc 0 r) volume := by
    let z := Ts.generator ⟨h.1, by rw [Ts.generator_domain]; exact h.2⟩
    have hc : ContinuousOn (fun s ↦ ⟪Ts.realOperator s z, ηSub⟫_ℝ) (Icc 0 r) :=
      ((Ts.realOperator_continuousOn_Ici z).mono Icc_subset_Ici_self).inner continuousOn_const
    refine (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun (fun s _ ↦ ?_)
      measurableSet_Ioc
    dsimp only [z]; rw [Ts.realOperator_generator_map h]
  let c₀ : ℝ := ε * I1
  have hRHS_int_t : IntegrableOn (fun s ↦ M_L1 * I s + c₀) (Ioc 0 r) volume :=
    (hI_int.const_mul M_L1).add
      (integrableOn_const (s := Ioc 0 r) (hs := measure_Ioc_lt_top.ne))
  have hint_le : ∫ s in Ioc 0 r, ⟪Ts.generator ⟨Ts.realOperator s h.1, by
        rw [Ts.generator_domain]; exact Ts.realOperator_mem_domain h.2⟩, ηSub⟫_ℝ ≤
      M_L1 * (∫ s in Ioc 0 r, I s) + r * c₀ :=
    (setIntegral_mono_on hLHS_int_t hRHS_int_t measurableSet_Ioc hgen_pt).trans_eq
      (integral_mul_add_const_Ioc_eq hr hI_int)
  rw [hI1_eq] at hint_le
  calc ⟪Ts.realOperator r h.1, ηSub⟫_ℝ
      = ⟪h.1, ηSub⟫_ℝ + ∫ s in Ioc 0 r, ⟪Ts.generator ⟨Ts.realOperator s h.1, by
          rw [Ts.generator_domain]; exact Ts.realOperator_mem_domain h.2⟩, ηSub⟫_ℝ := by
        linarith [hftc]
    _ ≤ I0 + (M_L1 * c1 + r * c₀) := add_le_add hI0_le hint_le
    _ = I0 + M_L1 * c1 + r * ε * I1 := by dsimp only [c₀]; ring

private lemma inner_tilted_cutoff_le_integral_bound_abs
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ)
    (Ts : TauCeti.Semigroups.StronglyContinuousSemigroup
      ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    (hTs_nn : ∀ {s : ℝ}
      {u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))},
      0 ≤ s → (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (u.1 : _) →
        (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] ((Ts.realOperator s u).1 : _))
    (hTs_l1 : ∀ {s : ℝ}
      {u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))},
      0 ≤ s → Integrable (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume →
        Integrable ((Ts.realOperator s u).1 : EuclideanSpace ℝ (Fin d) → ℝ) volume ∧
        ∫ x, |((Ts.realOperator s u).1 : EuclideanSpace ℝ (Fin d) → ℝ) x| ≤
          ∫ x, |(u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x|)
    (hTs_gen : ∀ (u : Ts.domain),
      Integrable (u.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume →
      ∀ {η : EuclideanSpace ℝ (Fin d) → ℝ}
        {ηSub : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
        {M₀ M₁ M₂ δ : ℝ},
        ηSub ∈ Set.range (dirichletFormFst hadm Set.univ) →
        η ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ →
        η =ᵐ[volume] (ηSub.1 : EuclideanSpace ℝ (Fin d) → ℝ) →
        0 ≤ M₀ → 0 ≤ M₁ → 0 ≤ M₂ → 0 < δ →
        (∀ x, |η x| ≤ M₀) →
        (∀ x h, ‖h‖ < δ → |η (x + h) - η x| ≤ M₁ * ‖h‖) →
        (∀ x h, ‖h‖ < δ → |η (x + h) + η (x - h) - 2 * η x| ≤ M₂ * ‖h‖ ^ 2) →
        ⟪Ts.generator ⟨u.1, by rw [Ts.generator_domain]; exact u.2⟩, ηSub⟫ =
          ∫ x, (u.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
            truncatedNonlocalGenerator β α ψ κ ρ η x)
    {φ η : EuclideanSpace ℝ (Fin d) → ℝ}
    {Mφ M_L1 ε M₁ M₂' δ r : ℝ} (hε : 0 ≤ ε)
    (hM₁_nn : 0 ≤ M₁) (hM₂'_nn : 0 ≤ M₂') (hδ_pos : 0 < δ) (hr : 0 ≤ r)
    (hexp_cont : Continuous (fun x ↦ Real.exp (φ x)))
    (hexp_bdd : ∀ x, |Real.exp (φ x)| ≤ Real.exp Mφ)
    (hη_dom : η ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hη_bdd : ∀ x, |η x| ≤ Real.exp Mφ)
    (hη_le_exp : ∀ x, η x ≤ Real.exp (φ x))
    (hη_lip : ∀ x h, ‖h‖ < δ → |η (x + h) - η x| ≤ M₁ * ‖h‖)
    (hη_c2 : ∀ x h, ‖h‖ < δ →
      |η (x + h) + η (x - h) - 2 * η x| ≤ M₂' * ‖h‖ ^ 2)
    (hη_gen_le : ∀ x,
      truncatedNonlocalGenerator β α ψ κ ρ η x ≤ M_L1 * Real.exp (φ x) + ε)
    {ηSub : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hηSub_form : ηSub ∈ Set.range (dirichletFormFst hadm Set.univ))
    (hηSub_ae : η =ᵐ[volume] (ηSub.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (h : Ts.domain)
    (hh_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hh_int : Integrable (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume)
    {I : ℝ → ℝ} (hI_int : IntegrableOn I (Ioc 0 r) volume)
    (hI_eq : ∀ s, 0 ≤ s → I s = ∫ x, Real.exp (φ x) *
      ((Ts.realOperator s h.1).1 : EuclideanSpace ℝ (Fin d) → ℝ) x) :
    ⟪Ts.realOperator r h.1, ηSub⟫ ≤
      I 0 + M_L1 * (∫ s in Ioc 0 r, I s) +
        r * ε * (∫ x, (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) := by
  refine inner_semigroup_le_integral_of_gen_le Ts hr hI_int ηSub h ?_ (fun s hs ↦ ?_) rfl
  · have h0 := inner_le_integral_exp_of_ae_le_local h.1 ηSub hh_nn hh_int hηSub_ae
      hexp_cont.measurable hexp_bdd hη_le_exp
    have hI0 := hI_eq 0 le_rfl
    rw [Ts.realOperator_zero_apply] at hI0
    exact h0.trans_eq hI0.symm
  · have hstep := inner_gen_tilted_cutoff_le_abs hadm hρ Ts hTs_nn hTs_l1 hTs_gen
      hε hM₁_nn hM₂'_nn hδ_pos hexp_cont hexp_bdd hη_dom hη_bdd hη_lip hη_c2 hη_gen_le
      hηSub_form hηSub_ae h hh_nn hh_int hs.1.le
    exact hstep.trans_eq (congrArg
      (fun a ↦ M_L1 * a + ε * ∫ x, (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x)
      (hI_eq s hs.1.le).symm)

private lemma tilted_semigroup_l1_growth_domain_abs
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ)
    (Ts : TauCeti.Semigroups.StronglyContinuousSemigroup
      ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    (hTs_nn : ∀ {s : ℝ}
      {u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))},
      0 ≤ s → (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (u.1 : _) →
        (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] ((Ts.realOperator s u).1 : _))
    (hTs_l1 : ∀ {s : ℝ}
      {u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))},
      0 ≤ s → Integrable (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume →
        Integrable ((Ts.realOperator s u).1 : EuclideanSpace ℝ (Fin d) → ℝ) volume ∧
        ∫ x, |((Ts.realOperator s u).1 : EuclideanSpace ℝ (Fin d) → ℝ) x| ≤
          ∫ x, |(u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x|)
    (hTs_gen : ∀ (u : Ts.domain),
      Integrable (u.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume →
      ∀ {η : EuclideanSpace ℝ (Fin d) → ℝ}
        {ηSub : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
        {M₀ M₁ M₂ δ : ℝ},
        ηSub ∈ Set.range (dirichletFormFst hadm Set.univ) →
        η ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ →
        η =ᵐ[volume] (ηSub.1 : EuclideanSpace ℝ (Fin d) → ℝ) →
        0 ≤ M₀ → 0 ≤ M₁ → 0 ≤ M₂ → 0 < δ →
        (∀ x, |η x| ≤ M₀) →
        (∀ x h, ‖h‖ < δ → |η (x + h) - η x| ≤ M₁ * ‖h‖) →
        (∀ x h, ‖h‖ < δ → |η (x + h) + η (x - h) - 2 * η x| ≤ M₂ * ‖h‖ ^ 2) →
        ⟪Ts.generator ⟨u.1, by rw [Ts.generator_domain]; exact u.2⟩, ηSub⟫ =
          ∫ x, (u.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
            truncatedNonlocalGenerator β α ψ κ ρ η x)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Mφ K₀ Lφ M₂ M_L1 C_bump : ℝ} (hK₀ : 0 < K₀) (hLφ : 0 ≤ Lφ)
    (hM₂ : 0 ≤ M₂) (hM_L1 : 0 ≤ M_L1) (hCbump_nn : 0 ≤ C_bump)
    (hφ_bdd : ∀ x, |φ x| ≤ Mφ)
    (hφ_supp : ∀ x, K₀ ≤ ‖x‖ → φ x = 0)
    (hφ_lip : ∀ x h, |φ (x + h) - φ x| ≤ Lφ * ‖h‖)
    (hφ_c2 : ∀ x h, |φ (x + h) + φ (x - h) - 2 * φ x| ≤ M₂ * ‖h‖ ^ 2)
    (hM_L1_bd : ∀ x, truncatedNonlocalGenerator β α ψ κ ρ (fun y ↦ Real.exp (φ y)) x ≤
      M_L1 * Real.exp (φ x))
    (hCbump : ∀ {m : ℝ}, 1 ≤ m → ∀ x,
      |truncatedNonlocalGenerator β α ψ κ ρ (unitQuinticBump 0 m) x| ≤ C_bump / m)
    {t : ℝ} (ht : 0 ≤ t)
    (h : Ts.domain)
    (hh_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hh_int : Integrable (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume) :
    ∫ x, Real.exp (φ x) *
        ((Ts.realOperator t h.1).1 : EuclideanSpace ℝ (Fin d) → ℝ) x ≤
      Real.exp (M_L1 * t) *
        ∫ x, Real.exp (φ x) * (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  have hexp_cont : Continuous (fun x ↦ Real.exp (φ x)) :=
    (lipschitzWith_exp_comp_aux hLφ hφ_bdd hφ_lip).continuous
  have hexp_bdd : ∀ x, |Real.exp (φ x)| ≤ Real.exp Mφ := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hφ_bdd x))
  let rad : ℕ → ℝ := fun m ↦ (m : ℝ) + 4 * (K₀ + ρ + 1)
  have hrad_ge4 : ∀ m : ℕ, 4 * (K₀ + ρ + 1) ≤ rad m := fun m ↦ by
    dsimp only [rad]; linarith
  have hrad_ge1 : ∀ m : ℕ, 1 ≤ rad m := fun m ↦ by linarith [hrad_ge4 m]
  have hrad_pos : ∀ m : ℕ, 0 < rad m := fun m ↦ lt_of_lt_of_le zero_lt_one (hrad_ge1 m)
  let ψm : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun m x ↦
    unitQuinticBump 0 (rad m) x * Real.exp (φ x)
  have hprops : ∀ m, (∀ x, |ψm m x| ≤ Real.exp Mφ) ∧
      HasCompactSupport (ψm m) ∧
      (∃ Kψ : ℝ≥0, LipschitzWith Kψ (ψm m)) ∧
      MemLp (ψm m) 2 volume ∧
      ψm m ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
      (∃ M₁ M₂' δ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂' ∧ 0 < δ ∧
        (∀ x h, ‖h‖ < δ → |ψm m (x + h) - ψm m x| ≤ M₁ * ‖h‖) ∧
        (∀ x h, ‖h‖ < δ →
          |ψm m (x + h) + ψm m (x - h) - 2 * ψm m x| ≤ M₂' * ‖h‖ ^ 2)) ∧
      (∀ x, truncatedNonlocalGenerator β α ψ κ ρ (ψm m) x ≤
        M_L1 * Real.exp (φ x) + C_bump / rad m) := fun m ↦
    tilted_cutoff_properties_aux hadm hρ hK₀ hLφ hM₂ hM_L1 hCbump_nn (hrad_ge4 m)
      hφ_bdd hφ_supp hφ_lip hφ_c2 hM_L1_bd (hCbump (hrad_ge1 m))
  let ψSub : ℕ → ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun m ↦ ⟨(hprops m).2.2.2.1.toLp (ψm m), by
      rw [mem_dirichletL2Submodule_iff]
      exact ae_of_all _ fun _ hx ↦ absurd (mem_univ _) hx⟩
  have hψSub_ae : ∀ m, ψm m =ᵐ[volume] (ψSub m : _).1 := fun m ↦
    (MemLp.coeFn_toLp (hprops m).2.2.2.1).symm
  have hψSub_form : ∀ m, ψSub m ∈ Set.range (dirichletFormFst hadm Set.univ) := fun m ↦ by
    let Kψ := (hprops m).2.2.1.choose
    have hKψ := (hprops m).2.2.1.choose_spec
    refine ⟨⟨toJumpEnergySpace hadm (hprops m).2.2.2.1 (hprops m).2.2.2.2.1,
      Submodule.le_topologicalClosure _
        ⟨Kψ, ψm m, (hprops m).2.1, hKψ, fun _ _ ↦ trivial, rfl⟩⟩, rfl⟩
  let I : ℝ → ℝ := fun r ↦ if 0 ≤ r then
    ∫ x, Real.exp (φ x) *
      ((Ts.realOperator r h.1).1 : EuclideanSpace ℝ (Fin d) → ℝ) x else 0
  have hrad_ge : ∀ x : EuclideanSpace ℝ (Fin d),
      ∃ N : ℕ, ∀ m ≥ N, ‖x‖ ≤ rad m / 2 := fun x ↦ by
    let N : ℕ := Nat.floor (2 * ‖x‖) + 1
    have hN : 2 * ‖x‖ < ((N : ℕ) : ℝ) := by
      push_cast [N]; exact Nat.lt_floor_add_one _
    refine ⟨N, fun m hm ↦ ?_⟩
    dsimp only [rad]
    have hNm : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
    linarith
  have hIm_tend : ∀ r : ℝ, 0 ≤ r →
      Tendsto (fun m : ℕ ↦ ⟪Ts.realOperator r h.1, ψSub m⟫)
        atTop (nhds (I r)) := fun r hr ↦ by
    have ht1 := tendsto_inner_bump_mul_local (Ts.realOperator r h.1) ψSub
      (hTs_l1 hr hh_int).1 hψSub_ae hrad_pos hrad_ge (fun _ _ ↦ rfl)
      (fun m ↦ (hprops m).2.2.2.2.1.1) (fun m ↦ (hprops m).1)
    simpa only [I, hr, ite_true] using ht1
  have hI_meas : Measurable I := by
    have hcont_m : ∀ m : ℕ, Measurable (fun r : ℝ ↦
        if 0 ≤ r then ⟪Ts.realOperator r h.1, ψSub m⟫ else 0) := fun m ↦ by
      have h1 : ContinuousOn (fun r : ℝ ↦ ⟪Ts.realOperator r h.1, ψSub m⟫) (Ici 0) :=
        (Ts.realOperator_continuousOn_Ici h.1).inner continuousOn_const
      have hcont_ext : Continuous (fun r : ℝ ↦ ⟪Ts.realOperator (max r 0) h.1, ψSub m⟫) :=
        continuousOn_univ.mp
          (h1.comp (continuous_id.max continuous_const).continuousOn (fun r _ ↦ le_max_right r 0))
      have h2 : (fun r : ℝ ↦ if 0 ≤ r then ⟪Ts.realOperator r h.1, ψSub m⟫ else 0) =
          (Ici (0 : ℝ)).indicator (fun r ↦ ⟪Ts.realOperator (max r 0) h.1, ψSub m⟫) := by
        ext r; by_cases hr : 0 ≤ r <;> simp [hr]
      rw [h2]
      exact hcont_ext.measurable.indicator measurableSet_Ici
    refine measurable_of_tendsto_metrizable hcont_m (tendsto_pi_nhds.mpr fun r ↦ ?_)
    by_cases hr : 0 ≤ r
    · simpa only [hr, ite_true] using hIm_tend r hr
    · simp [I, hr]
  have hI_nn : ∀ r ∈ Icc 0 t, 0 ≤ I r := fun r hr ↦ by
    simp only [I, hr.1, ite_true]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hTs_nn hr.1 hh_nn] with x hx
    exact mul_nonneg (Real.exp_nonneg _) hx
  let B : ℝ := Real.exp Mφ * ∫ x, (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x
  have hI_bdd : ∀ r ∈ Icc 0 t, I r ≤ B := fun r hr ↦ by
    simp only [I, hr.1, ite_true]
    have hTr_nn := hTs_nn hr.1 hh_nn
    have hTr_c := hTs_l1 hr.1 hh_int
    have hTr_exp_int :=
      integrable_bdd_mul_local hTr_c.1 hexp_cont.measurable (Real.exp_nonneg Mφ) hexp_bdd
    calc ∫ x, Real.exp (φ x) *
            ((Ts.realOperator r h.1).1 : EuclideanSpace ℝ (Fin d) → ℝ) x
        ≤ ∫ x, Real.exp Mφ *
            |((Ts.realOperator r h.1).1 : EuclideanSpace ℝ (Fin d) → ℝ) x| := by
          refine integral_mono_ae hTr_exp_int (hTr_c.1.abs.const_mul (Real.exp Mφ)) ?_
          filter_upwards [hTr_nn] with x hx
          rw [abs_of_nonneg hx]
          exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr ((le_abs_self _).trans (hφ_bdd x))) hx
      _ = Real.exp Mφ *
            ∫ x, |((Ts.realOperator r h.1).1 : EuclideanSpace ℝ (Fin d) → ℝ) x| :=
          integral_const_mul _ _
      _ ≤ Real.exp Mφ * ∫ x, |(h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x| :=
          mul_le_mul_of_nonneg_left hTr_c.2 (Real.exp_nonneg Mφ)
      _ = B := by
          dsimp only [B]; congr 1
          exact integral_congr_ae (hh_nn.mono fun x hx ↦ abs_of_nonneg hx)
  have hI_int_Ioc : ∀ r ∈ Icc 0 t, IntegrableOn I (Ioc 0 r) volume := fun r hr ↦ by
    refine (integrableOn_const (s := Ioc 0 r) (C := B) (hs := measure_Ioc_lt_top.ne)).mono'
      hI_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsm : s ∈ Icc 0 t := ⟨hs.1.le, hs.2.trans hr.2⟩
    rw [Real.norm_of_nonneg (hI_nn s hsm)]
    exact hI_bdd s hsm
  have hgron : ∀ r ∈ Icc 0 t, I r ≤ I 0 + M_L1 * ∫ s in Ioc 0 r, I s := by
    intro r hr
    have hm_le : ∀ m : ℕ, ⟪Ts.realOperator r h.1, ψSub m⟫ ≤
        I 0 + M_L1 * (∫ s in Ioc 0 r, I s) +
          r * (C_bump / rad m) *
            (∫ x, (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) := fun m ↦ by
      have hdiff_m := (hprops m).2.2.2.2.2.1
      let M₁ := hdiff_m.choose
      let M₂' := hdiff_m.choose_spec.choose
      let δ := hdiff_m.choose_spec.choose_spec.choose
      have hdiff_spec := hdiff_m.choose_spec.choose_spec.choose_spec
      refine inner_tilted_cutoff_le_integral_bound_abs hadm hρ Ts hTs_nn hTs_l1 hTs_gen
        (div_nonneg hCbump_nn (hrad_pos m).le) hdiff_spec.1 hdiff_spec.2.1 hdiff_spec.2.2.1
        hr.1 hexp_cont hexp_bdd (hprops m).2.2.2.2.1 (hprops m).1 (fun x ↦ ?_)
        hdiff_spec.2.2.2.1 hdiff_spec.2.2.2.2 (hprops m).2.2.2.2.2.2
        (hψSub_form m) (hψSub_ae m) h hh_nn hh_int (hI_int_Ioc r hr)
        (fun s hs ↦ by simp only [I, hs, ite_true])
      dsimp only [ψm]
      calc unitQuinticBump 0 (rad m) x * Real.exp (φ x)
          ≤ 1 * Real.exp (φ x) := mul_le_mul_of_nonneg_right
            (unitQuinticBump_le_one 0 (rad m) x) (Real.exp_nonneg _)
        _ = Real.exp (φ x) := one_mul _
    have hrad_tend : Tendsto (fun m : ℕ ↦
        I 0 + M_L1 * (∫ s in Ioc 0 r, I s) +
          r * (C_bump / rad m) * (∫ x, (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x)) atTop
        (nhds (I 0 + M_L1 * (∫ s in Ioc 0 r, I s) +
          r * (C_bump * 0) * (∫ x, (h.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x))) := by
      have h1 : Tendsto (fun m : ℕ ↦ (rad m)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun m : ℕ ↦ C_bump / rad m) atTop (nhds (C_bump * 0)) := by
        simpa only [div_eq_mul_inv] using h1.const_mul C_bump
      exact tendsto_const_nhds.add ((h2.const_mul r).mul_const _)
    simp only [mul_zero, zero_mul, add_zero] at hrad_tend
    exact le_of_tendsto_of_tendsto (hIm_tend r hr.1) hrad_tend (Eventually.of_forall hm_le)
  have hres := integral_gronwall_le hM_L1 hI_meas hI_nn hI_bdd hgron ⟨ht, le_rfl⟩
  simpa only [I, ht, le_rfl, ite_true, Ts.realOperator_zero_apply, mul_comm] using hres

private lemma tilted_semigroup_l1_growth_abs (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ)
    (Ts : TauCeti.Semigroups.StronglyContinuousSemigroup
      ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    (hTs_nn : ∀ {s : ℝ}
      {u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))},
      0 ≤ s → (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (u.1 : _) →
        (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] ((Ts.realOperator s u).1 : _))
    (hTs_l1 : ∀ {s : ℝ}
      {u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))},
      0 ≤ s → Integrable (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume →
        Integrable ((Ts.realOperator s u).1 : EuclideanSpace ℝ (Fin d) → ℝ) volume ∧
        ∫ x, |((Ts.realOperator s u).1 : EuclideanSpace ℝ (Fin d) → ℝ) x| ≤
          ∫ x, |(u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x|)
    (hTs_gen : ∀ (u : Ts.domain),
      Integrable (u.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume →
      ∀ {η : EuclideanSpace ℝ (Fin d) → ℝ}
        {ηSub : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
        {M₀ M₁ M₂ δ : ℝ},
        ηSub ∈ Set.range (dirichletFormFst hadm Set.univ) →
        η ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ →
        η =ᵐ[volume] (ηSub.1 : EuclideanSpace ℝ (Fin d) → ℝ) →
        0 ≤ M₀ → 0 ≤ M₁ → 0 ≤ M₂ → 0 < δ →
        (∀ x, |η x| ≤ M₀) →
        (∀ x h, ‖h‖ < δ → |η (x + h) - η x| ≤ M₁ * ‖h‖) →
        (∀ x h, ‖h‖ < δ → |η (x + h) + η (x - h) - 2 * η x| ≤ M₂ * ‖h‖ ^ 2) →
        ⟪Ts.generator ⟨u.1, by rw [Ts.generator_domain]; exact u.2⟩, ηSub⟫ =
          ∫ x, (u.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
            truncatedNonlocalGenerator β α ψ κ ρ η x)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Mφ K₀ Lφ M₂ M_L1 : ℝ} (hMφ : 0 ≤ Mφ) (hK₀ : 0 < K₀) (hLφ : 0 ≤ Lφ)
    (hM₂ : 0 ≤ M₂) (hM_L1 : 0 ≤ M_L1)
    (hφ_bdd : ∀ x, |φ x| ≤ Mφ)
    (hφ_supp : ∀ x, K₀ ≤ ‖x‖ → φ x = 0)
    (hφ_lip : ∀ x h, |φ (x + h) - φ x| ≤ Lφ * ‖h‖)
    (hφ_c2 : ∀ x h, |φ (x + h) + φ (x - h) - 2 * φ x| ≤ M₂ * ‖h‖ ^ 2)
    (hM_L1_bd : ∀ x, truncatedNonlocalGenerator β α ψ κ ρ (fun y ↦ Real.exp (φ y)) x ≤
      M_L1 * Real.exp (φ x))
    {t : ℝ} (ht : 0 ≤ t)
    {g : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hg_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (g.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hg_int : Integrable (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume) :
    Integrable (fun x ↦ Real.exp (φ x) *
        ((Ts.realOperator t g).1 : EuclideanSpace ℝ (Fin d) → ℝ) x) volume ∧
      ∫ x, Real.exp (φ x) *
          ((Ts.realOperator t g).1 : EuclideanSpace ℝ (Fin d) → ℝ) x ≤
        Real.exp (M_L1 * t) *
          ∫ x, Real.exp (φ x) * (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  have _ := hMφ
  have hexp_cont : Continuous (fun x ↦ Real.exp (φ x)) :=
    (lipschitzWith_exp_comp_aux hLφ hφ_bdd hφ_lip).continuous
  have hexp_bdd : ∀ x, |Real.exp (φ x)| ≤ Real.exp Mφ := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hφ_bdd x))
  have hTg_int : Integrable (fun x ↦ Real.exp (φ x) *
      ((Ts.realOperator t g).1 : EuclideanSpace ℝ (Fin d) → ℝ) x) volume :=
    integrable_bdd_mul_local (hTs_l1 ht hg_int).1 hexp_cont.measurable
      (Real.exp_nonneg Mφ) hexp_bdd
  refine ⟨hTg_int, ?_⟩
  have hCbump_ex := truncatedNonlocalGenerator_unitQuinticBump_bound_aux hadm hρ
  let C_bump := hCbump_ex.choose
  have hCbump_nn := hCbump_ex.choose_spec.1
  have hCbump : ∀ {m : ℝ}, 1 ≤ m → ∀ x,
      |truncatedNonlocalGenerator β α ψ κ ρ (unitQuinticBump 0 m) x| ≤ C_bump / m :=
    fun hm x ↦ hCbump_ex.choose_spec.2 hm x
  let rad : ℕ → ℝ := fun m ↦ (m : ℝ) + 4 * (K₀ + ρ + 1)
  have hrad_ge4 : ∀ m : ℕ, 4 * (K₀ + ρ + 1) ≤ rad m := fun m ↦ by
    dsimp only [rad]; linarith
  have hrad_pos : ∀ m : ℕ, 0 < rad m := fun m ↦ by linarith [hrad_ge4 m]
  let ψm : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun m x ↦
    unitQuinticBump 0 (rad m) x * Real.exp (φ x)
  have hψm_cont : ∀ m, Continuous (ψm m) := fun m ↦
    (lipschitzWith_unitQuinticBump 0 (hrad_pos m)).continuous.mul hexp_cont
  have hψm_mem2 : ∀ m, MemLp (ψm m) 2 volume := fun m ↦
    (hψm_cont m).memLp_of_hasCompactSupport
      ((hasCompactSupport_unitQuinticBump 0 (hrad_pos m)).mul_right)
  have hψm_bdd : ∀ m x, |ψm m x| ≤ Real.exp Mφ := fun m x ↦ by
    dsimp only [ψm]; rw [abs_mul]
    calc |unitQuinticBump 0 (rad m) x| * |Real.exp (φ x)|
        ≤ 1 * Real.exp Mφ := mul_le_mul (abs_unitQuinticBump_le_one 0 (rad m) x)
          (hexp_bdd x) (abs_nonneg _) zero_le_one
      _ = Real.exp Mφ := one_mul _
  let ψSub : ℕ → ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun m ↦ ⟨(hψm_mem2 m).toLp (ψm m), by
      rw [mem_dirichletL2Submodule_iff]
      exact ae_of_all _ fun _ hx ↦ absurd (mem_univ _) hx⟩
  have hψSub_ae : ∀ m, ψm m =ᵐ[volume] (ψSub m).1 := fun m ↦
    (MemLp.coeFn_toLp (hψm_mem2 m)).symm
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let gSeq : ℕ → ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun n ↦ (1 / ε n) • ∫ s in Ioc 0 (ε n), Ts.realOperator s g
  have hg_dom : ∀ n, gSeq n ∈ Ts.domain := fun n ↦
    Ts.domain.smul_mem (1 / ε n) (Ts.integral_orbit_mem_domain g (ε n))
  have hg_lim : Tendsto gSeq atTop (nhds g) := by
    have hε_tend : Tendsto ε atTop (nhdsWithin 0 (Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun n ↦ by rw [mem_Ioi]; dsimp only [ε]; positivity)
    exact (Ts.tendsto_average_orbit_zero g).comp hε_tend
  have hw₀_mem2 : MemLp (fun x ↦ Real.exp (φ x) - 1) 2 volume := by
    have hsupp : HasCompactSupport (fun x ↦ Real.exp (φ x) - 1) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 K₀)
        fun x hx ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt; push Not at hlt
      exact hx (by dsimp only; rw [hφ_supp x hlt.le, Real.exp_zero, sub_self])
    exact (hexp_cont.sub continuous_const).memLp_of_hasCompactSupport hsupp
  let w₀Sub : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨hw₀_mem2.toLp (fun x ↦ Real.exp (φ x) - 1), by
      rw [mem_dirichletL2Submodule_iff]
      exact ae_of_all _ fun _ hx ↦ absurd (mem_univ _) hx⟩
  have hw₀_ae : (fun x ↦ Real.exp (φ x) - 1) =ᵐ[volume]
      (w₀Sub.1 : EuclideanSpace ℝ (Fin d) → ℝ) :=
    (MemLp.coeFn_toLp hw₀_mem2).symm
  have hexp_split :
      ∀ (u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))),
      Integrable (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume →
      ∫ x, Real.exp (φ x) * (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x =
        (∫ x, (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) + ⟪u, w₀Sub⟫ := by
    intro u hu_int
    have h1 : ⟪u, w₀Sub⟫ =
        ∫ x, (Real.exp (φ x) - 1) * (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      change ⟪u.1, w₀Sub.1⟫ = _
      rw [dirichletL2_inner_eq]
      refine integral_congr_ae ?_
      filter_upwards [hw₀_ae] with x hx
      rw [← hx, mul_comm]
    have hint_diff : Integrable (fun x ↦
        (Real.exp (φ x) - 1) * (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) volume := by
      refine (integrable_inner_dirichletL2 u w₀Sub).congr ?_
      filter_upwards [hw₀_ae] with x hx
      rw [← hx, mul_comm]
    rw [h1, ← integral_add hu_int hint_diff]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hcutoff_le : ∀ m : ℕ, ⟪Ts.realOperator t g, ψSub m⟫ ≤ Real.exp (M_L1 * t) *
      ∫ x, Real.exp (φ x) * (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    intro m
    have hbound_n : ∀ n : ℕ, ⟪Ts.realOperator t (gSeq n), ψSub m⟫ ≤
        Real.exp (M_L1 * t) * ((∫ x, (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) +
          ⟪gSeq n, w₀Sub⟫) := fun n ↦ by
      have hε_pos : 0 < ε n := by dsimp only [ε]; positivity
      have havg := average_orbit_nonneg_l1_abs Ts hTs_nn hTs_l1 hε_pos hg_nn hg_int
      have h1 := havg.1
      have h2 := havg.2.1
      have h3 := havg.2.2
      have hTn_nn := hTs_nn ht h1
      have hTn_int := (hTs_l1 ht h2).1
      have hdom_n := tilted_semigroup_l1_growth_domain_abs hadm hρ Ts hTs_nn hTs_l1 hTs_gen
        hK₀ hLφ hM₂ hM_L1 hCbump_nn hφ_bdd hφ_supp hφ_lip hφ_c2 hM_L1_bd hCbump ht
        ⟨gSeq n, hg_dom n⟩ h1 h2
      have hinner_le := inner_le_integral_exp_of_ae_le_local
        (Ts.realOperator t (gSeq n)) (ψSub m) hTn_nn hTn_int (hψSub_ae m)
        hexp_cont.measurable hexp_bdd fun x ↦ by
          calc unitQuinticBump 0 (rad m) x * Real.exp (φ x)
              ≤ 1 * Real.exp (φ x) :=
                mul_le_mul_of_nonneg_right (unitQuinticBump_le_one 0 (rad m) x)
                  (Real.exp_nonneg _)
            _ = Real.exp (φ x) := one_mul _
      rw [hexp_split (gSeq n) h2] at hdom_n
      exact hinner_le.trans (hdom_n.trans (mul_le_mul_of_nonneg_left (add_le_add h3 le_rfl)
        (Real.exp_nonneg _)))
    have hLHS_lim : Tendsto (fun n ↦ ⟪Ts.realOperator t (gSeq n), ψSub m⟫) atTop
        (nhds ⟪Ts.realOperator t g, ψSub m⟫) :=
      (((Ts.realOperator t).continuous.tendsto g).comp hg_lim).inner tendsto_const_nhds
    have hRHS_lim : Tendsto (fun n ↦
        Real.exp (M_L1 * t) *
          ((∫ x, (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) + ⟪gSeq n, w₀Sub⟫)) atTop
        (nhds (Real.exp (M_L1 * t) *
          ((∫ x, (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) + ⟪g, w₀Sub⟫))) :=
      (tendsto_const_nhds.add (hg_lim.inner tendsto_const_nhds)).const_mul _
    rw [← hexp_split g hg_int] at hRHS_lim
    exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Eventually.of_forall hbound_n)
  have hrad_ge : ∀ x : EuclideanSpace ℝ (Fin d),
      ∃ N : ℕ, ∀ m ≥ N, ‖x‖ ≤ rad m / 2 := fun x ↦ by
    let N : ℕ := Nat.floor (2 * ‖x‖) + 1
    have hN : 2 * ‖x‖ < ((N : ℕ) : ℝ) := by push_cast [N]; exact Nat.lt_floor_add_one _
    refine ⟨N, fun m hm ↦ ?_⟩
    dsimp only [rad]
    have hNm : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
    linarith
  have hlim_m : Tendsto (fun m : ℕ ↦ ⟪Ts.realOperator t g, ψSub m⟫) atTop
      (nhds (∫ x, Real.exp (φ x) *
        ((Ts.realOperator t g).1 : EuclideanSpace ℝ (Fin d) → ℝ) x)) :=
    tendsto_inner_bump_mul_local (Ts.realOperator t g) ψSub (hTs_l1 ht hg_int).1
      hψSub_ae hrad_pos hrad_ge (fun _ _ ↦ rfl) (fun m ↦ (hψm_cont m).measurable) hψm_bdd
  exact le_of_tendsto hlim_m (Eventually.of_forall hcutoff_le)

/-- **Exponentially Tilted $L^1$ Growth Bound for `truncCanSemigroup hadm hρ`**:
For any compactly supported $C^2$-bounded test function $\varphi$ satisfying
$\mathcal{L}_\rho(e^\varphi) \le M_1 e^\varphi$, and any nonnegative $g \in L^1 \cap L^2$,
$$\int e^{\varphi(x)} (P_t^{(\rho)} g)(x)\,dx \le e^{M_1 t} \int e^{\varphi(x)} g(x)\,dx.$$ -/
theorem tilted_truncSemigroup_l1_growth (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Mφ K₀ Lφ M₂ M_L1 : ℝ} (hMφ : 0 ≤ Mφ) (hK₀ : 0 < K₀) (hLφ : 0 ≤ Lφ)
    (hM₂ : 0 ≤ M₂) (hM_L1 : 0 ≤ M_L1)
    (hφ_bdd : ∀ x, |φ x| ≤ Mφ)
    (hφ_supp : ∀ x, K₀ ≤ ‖x‖ → φ x = 0)
    (hφ_lip : ∀ x h, |φ (x + h) - φ x| ≤ Lφ * ‖h‖)
    (hφ_c2 : ∀ x h, |φ (x + h) + φ (x - h) - 2 * φ x| ≤ M₂ * ‖h‖ ^ 2)
    (hM_L1_bd : ∀ x, truncatedNonlocalGenerator β α ψ κ ρ (fun y ↦ Real.exp (φ y)) x ≤
      M_L1 * Real.exp (φ x))
    {t : ℝ} (ht : 0 ≤ t)
    {g : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hg_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (g.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hg_int : Integrable (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume) :
    Integrable (fun x ↦ Real.exp (φ x) *
        (((truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator t g).1 :
          EuclideanSpace ℝ (Fin d) → ℝ) x) volume ∧
      ∫ x, Real.exp (φ x) *
          (((truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator t g).1 :
            EuclideanSpace ℝ (Fin d) → ℝ) x ≤
        Real.exp (M_L1 * t) *
          ∫ x, Real.exp (φ x) * (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  let Tρ := (truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup
  refine tilted_semigroup_l1_growth_abs hadm hρ Tρ
    (fun hs hnn ↦ truncSemigroup_nonneg hadm hρ hs hnn)
    (fun hs hint ↦ truncSemigroup_l1_contraction hadm hρ hs hint)
    (fun u hu_int {η} {ηSub} {M0 M1 M2 δ} hv_form hη_dom hv_ae hM0 hM1 hM2
      hδ hbdd hlip hc2 ↦ ?_)
    hMφ hK₀ hLφ hM₂ hM_L1 hφ_bdd hφ_supp hφ_lip hφ_c2 hM_L1_bd ht hg_nn hg_int
  have hum : u.1 ∈ (truncGenerator hadm hρ).domain := by
    rw [← truncSemigroup_generator hadm hρ, Tρ.generator_domain]; exact u.2
  have heq := linearPMap_apply_eq_local (truncSemigroup_generator hadm hρ)
    (by rw [Tρ.generator_domain]; exact u.2) hum
  rw [heq]
  exact inner_truncGenerator_eq_integral_truncatedNonlocalGenerator hadm hρ ⟨u.1, hum⟩
    hu_int hv_form hη_dom hv_ae hM0 hM1 hM2 hδ hbdd hlip hc2

end TiltedGrowth

end ProbabilityTheory
