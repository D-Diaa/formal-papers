module

public import PaperLib.Probability.SingularSPDE.KpzColeHopf.RenormBounds
public import PaperLib.Probability.SingularSPDE.KpzColeHopf.FeynmanKac
public import PaperLib.Probability.SingularSPDE.KpzColeHopf.PathMarkovBounds
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Path-Space Kernel and Quadratic Variation Bounds for Mollified SHE

This module establishes the deterministic and Brownian-path moment estimates driving the uniform
Wiener chaos bounds and strong $L^2(\Delta_n)$ convergence of the mollified periodic 1D
multiplicative stochastic heat equation:

* `crossQuad`, `pathQuad_eq_add_add_crossQuad`, `abs_crossQuad_le_min`: exact deterministic
  splitting of `pathQuad` at an intermediate time $s \in [0, t]$ with a simultaneous
  $O(\varepsilon)$ and $O(\sqrt{\min(s, t - s)})$ bound on the boundary cross-term.
* `exists_renormFactor_shift_sq_le`: uniform $L^2$ time-shift estimate
  $\mathbb{E}[(\Phi_\varepsilon(t_2, B) - \Phi_\varepsilon(t_1, \theta_\delta B))^2]
  \le C (t_2 - t_1)$ for $\delta = t_2 - t_1$.
* `integral_pow_torusBM_integral_le`: general inductive Markov moment bound
  $\mathbb{E}[(\int_0^b F(a + u, x + \sqrt{2}B_u)\,\mathrm{d}u)^m]
  \le \sqrt{m!}\,(4(\sqrt{T} + 1) L)^m\,b^{m/2}$.
* `pairCov`, `rectPairCov`, `integral_abs_pairCov_pow_le`, `integral_pairCov_sub_sq_le`,
  `integral_rectPairCov_sq_le`: uniform $m$-th moment, spatial Hölder ($|r|^{1/4}$ in $L^2$), and
  small-interval head ($O(\delta^{1/2})$ in $L^2$) bounds on the two-path covariance functional
  $Y_\varepsilon(h; B^1, B^2)$.
-/

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory.KpzColeHopf

section CrossQuad

/-- Off-diagonal cross-term of `pathQuad` across a split time $s \in [0, t]$:
$$\mathrm{crossQuad}_\varepsilon(s, t, \gamma)
  = \int_0^s \int_s^t K_\varepsilon^{\mathrm{per}}(u - v, \sqrt{2}(\gamma_u - \gamma_v))
    \,\mathrm{d}v\,\mathrm{d}u.$$ -/
public noncomputable def crossQuad (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε s t : ℝ)
    (γ : C(ℝ≥0, ℝ)) : ℝ :=
  ∫ u in Ioc (0 : ℝ) s, ∫ v in Ioc s t,
    torusPeriodizedKernel 1 (mollCov ρ) ε
      (u - v, torusQuotient 1 fun _ ↦ Real.sqrt 2 * (γ u.toNNReal - γ v.toNNReal))

@[simp] public lemma crossQuad_apply (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε s t : ℝ) (γ : C(ℝ≥0, ℝ)) :
    crossQuad ρ ε s t γ =
      ∫ u in Ioc (0 : ℝ) s, ∫ v in Ioc s t,
        torusPeriodizedKernel 1 (mollCov ρ) ε
          (u - v, torusQuotient 1 fun _ ↦ Real.sqrt 2 * (γ u.toNNReal - γ v.toNNReal)) := by rfl

private lemma torusPeriodizedKernel_neg_mollCov {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) (ε : ℝ) (τ : ℝ) (x : UnitAddTorus (Fin 1)) :
    torusPeriodizedKernel 1 (mollCov ρ) ε (-τ, -x) =
      torusPeriodizedKernel 1 (mollCov ρ) ε (τ, x) := by
  have hx : x = torusQuotient 1 (torusLift x) := (torusQuotient_torusLift x).symm
  have hnx : -x = torusQuotient 1 (-torusLift x) := by
    rw [hx]; ext i; simp [torusQuotient_apply]
  rw [hnx, torusPeriodizedKernel_torusQuotient]
  conv_rhs => rw [hx, torusPeriodizedKernel_torusQuotient]
  have hcongr : (fun k : Fin 1 → ℤ ↦
      parabolicRescale 1 (mollCov ρ) ε (-τ, -torusLift x + fun i ↦ (k i : ℝ))) =
      fun k ↦ parabolicRescale 1 (mollCov ρ) ε (τ, torusLift x + fun i ↦ ((-k) i : ℝ)) :=
    funext fun k ↦ by
      by_cases hε : 0 < ε
      · simp only [parabolicRescale_of_pos _ hε]
        congr 1
        have harg : (-(τ / ε ^ 2), -(ε⁻¹ • (torusLift x + fun i ↦ ((-k) i : ℝ)))) =
            (-τ / ε ^ 2, ε⁻¹ • (-torusLift x + fun i ↦ (k i : ℝ))) := by
          ext
          · ring
          · simp only [Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Int.cast_neg]
            ring
        rw [← harg]
        exact mollCov_neg hρ (τ / ε ^ 2) (ε⁻¹ • (torusLift x + fun i ↦ ((-k) i : ℝ)))
      · simp [parabolicRescale, hε]
  rw [hcongr]
  exact (Equiv.neg (Fin 1 → ℤ)).tsum_eq fun k ↦
    parabolicRescale 1 (mollCov ρ) ε (τ, torusLift x + fun i ↦ (k i : ℝ))

private lemma continuous_mollCov_pair_eval {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) (ε : ℝ) (h : UnitAddTorus (Fin 1)) (γ₁ γ₂ : C(ℝ≥0, ℝ)) :
    Continuous fun p : ℝ × ℝ ↦
      torusPeriodizedKernel 1 (mollCov ρ) ε
        (p.1 - p.2,
          h + torusQuotient 1 fun _ ↦
            Real.sqrt 2 * (γ₁ p.1.toNNReal - γ₂ p.2.toNNReal)) :=
  (continuous_torusPeriodizedKernel_of_continuous (mollCov_continuous hρ)
    (mollCov_hasCompactSupport hρ) ε).comp
    ((continuous_fst.sub continuous_snd).prodMk
      (continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
        (continuous_pi fun _ ↦ continuous_const.mul
          ((γ₁.continuous.comp (continuous_real_toNNReal.comp continuous_fst)).sub
            (γ₂.continuous.comp (continuous_real_toNNReal.comp continuous_snd)))))))

/-- Exact additive decomposition of `pathQuad` at any split time $s \in [0, t]$. -/
public lemma pathQuad_eq_add_add_crossQuad {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) (ε : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (γ : C(ℝ≥0, ℝ)) :
    pathQuad ρ ε t γ =
      pathQuad ρ ε s γ +
        pathQuad ρ ε (t - s) (shiftPath s.toNNReal γ) +
        crossQuad ρ ε s t γ := by
  let F : ℝ × ℝ → ℝ := fun p ↦
    torusPeriodizedKernel 1 (mollCov ρ) ε
      (p.1 - p.2, torusQuotient 1 fun _ ↦ Real.sqrt 2 * (γ p.1.toNNReal - γ p.2.toNNReal))
  have hF_c : Continuous F := by
    simpa only [zero_add] using continuous_mollCov_pair_eval hρ ε 0 γ γ
  have hF_symm : ∀ u v, F (v, u) = F (u, v) := fun u v ↦ by
    dsimp only [F]
    have ht : v - u = -(u - v) := by ring
    have hx : (torusQuotient 1 fun _ ↦ Real.sqrt 2 * (γ v.toNNReal - γ u.toNNReal)) =
        -(torusQuotient 1 fun _ ↦ Real.sqrt 2 * (γ u.toNNReal - γ v.toNNReal)) := by
      ext i; simp only [torusQuotient_apply, Pi.neg_apply]
      rw [← QuotientAddGroup.mk_neg]; congr 1; ring
    rw [ht, hx]
    exact torusPeriodizedKernel_neg_mollCov hρ ε (u - v) _
  have hF_int_v : ∀ a b u : ℝ, IntegrableOn (fun v ↦ F (u, v)) (Ioc a b) := fun a b u ↦
    (hF_c.comp (continuous_const.prodMk continuous_id)).integrableOn_Ioc
  have hIoc_union : Ioc (0 : ℝ) t = Ioc (0 : ℝ) s ∪ Ioc s t :=
    (Ioc_union_Ioc_eq_Ioc hs hst).symm
  have hIoc_disj : Disjoint (Ioc (0 : ℝ) s) (Ioc s t) :=
    Ioc_disjoint_Ioc_of_le le_rfl
  have hinner_split : ∀ u : ℝ, ∫ v in Ioc (0 : ℝ) t, F (u, v) =
      (∫ v in Ioc (0 : ℝ) s, F (u, v)) + ∫ v in Ioc s t, F (u, v) := fun u ↦ by
    rw [hIoc_union, setIntegral_union hIoc_disj measurableSet_Ioc
      (hF_int_v 0 s u) (hF_int_v s t u)]
  have hcont_outer : ∀ a b : ℝ, Continuous fun u ↦ ∫ v in Ioc a b, F (u, v) := fun a b ↦ by
    obtain ⟨C, _, hC⟩ := exists_bound_torusPeriodizedKernel (mollCov_continuous hρ)
      (mollCov_hasCompactSupport hρ) ε
    exact continuous_of_dominated (bound := fun _ ↦ C)
      (fun u ↦ (hF_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun _ ↦ .of_forall fun _ ↦ hC _)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (.of_forall fun v ↦ hF_c.comp (continuous_id.prodMk continuous_const))
  have hswap : ∫ u in Ioc s t, ∫ v in Ioc (0 : ℝ) s, F (u, v) =
      ∫ u in Ioc (0 : ℝ) s, ∫ v in Ioc s t, F (u, v) := by
    have hF_prod : Integrable F
        (((volume : Measure ℝ).restrict (Ioc s t)).prod
          ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) s))) := by
      have hle : ((volume : Measure ℝ).restrict (Ioc s t)).prod
            ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) s)) ≤
          ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
            (Icc s t ×ˢ Icc (0 : ℝ) s) := by
        rw [← Measure.prod_restrict]
        exact Measure.prod_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
          (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      exact Integrable.mono_measure (hF_c.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)) hle
    rw [integral_integral_swap hF_prod]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦
      setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ hF_symm u v
  have hshift_eq : ∫ u in Ioc s t, ∫ v in Ioc s t, F (u, v) =
      ∫ u in Ioc (0 : ℝ) (t - s), ∫ v in Ioc (0 : ℝ) (t - s),
        torusPeriodizedKernel 1 (mollCov ρ) ε
          (u - v, torusQuotient 1 fun _ ↦
            Real.sqrt 2 * (shiftPath s.toNNReal γ u.toNNReal -
              shiftPath s.toNNReal γ v.toNNReal)) := by
    have houter := integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun u : ℝ ↦ (Ioc s t).indicator (fun u ↦ ∫ v in Ioc s t, F (u, v)) u) s
    rw [← integral_indicator measurableSet_Ioc, ← houter]
    have hrew_out :
        (fun u : ℝ ↦ (Ioc s t).indicator (fun u ↦ ∫ v in Ioc s t, F (u, v)) (u + s)) =
        (Ioc (0 : ℝ) (t - s)).indicator (fun u ↦ ∫ v in Ioc s t, F (u + s, v)) := by
      funext u
      by_cases hu : u ∈ Ioc (0 : ℝ) (t - s)
      · have hu' : u + s ∈ Ioc s t := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        rw [indicator_of_mem hu, indicator_of_mem hu']
      · have hu' : u + s ∉ Ioc s t := fun h ↦ hu ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [indicator_of_notMem hu, indicator_of_notMem hu']
    rw [hrew_out, integral_indicator measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hinner := integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun v : ℝ ↦ (Ioc s t).indicator (fun v ↦ F (u + s, v)) v) s
    rw [← integral_indicator measurableSet_Ioc, ← hinner]
    have hrew_in : (fun v : ℝ ↦ (Ioc s t).indicator (fun v ↦ F (u + s, v)) (v + s)) =
        (Ioc (0 : ℝ) (t - s)).indicator (fun v ↦ F (u + s, v + s)) := by
      funext v
      by_cases hv : v ∈ Ioc (0 : ℝ) (t - s)
      · have hv' : v + s ∈ Ioc s t := ⟨by linarith [hv.1], by linarith [hv.2]⟩
        rw [indicator_of_mem hv, indicator_of_mem hv']
      · have hv' : v + s ∉ Ioc s t := fun h ↦ hv ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [indicator_of_notMem hv, indicator_of_notMem hv']
    rw [hrew_in, integral_indicator measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
    dsimp only [F]
    have hdt : (u + s) - (v + s) = u - v := by ring
    have htu : (u + s).toNNReal = s.toNNReal + u.toNNReal := by
      rw [add_comm, Real.toNNReal_add hs hu.1.le]
    have htv : (v + s).toNNReal = s.toNNReal + v.toNNReal := by
      rw [add_comm, Real.toNNReal_add hs hv.1.le]
    rw [hdt, htu, htv]
    congr 2; ext i; simp only [torusQuotient_apply]
    congr 1; simp only [shiftPath_apply]; ring
  rw [pathQuad_apply, pathQuad_apply, pathQuad_apply, crossQuad_apply]
  change (1 / 2 : ℝ) * (∫ u in Ioc (0 : ℝ) t, ∫ v in Ioc (0 : ℝ) t, F (u, v)) =
    (1 / 2 : ℝ) * (∫ u in Ioc (0 : ℝ) s, ∫ v in Ioc (0 : ℝ) s, F (u, v)) +
    (1 / 2 : ℝ) * (∫ u in Ioc (0 : ℝ) (t - s), ∫ v in Ioc (0 : ℝ) (t - s),
      torusPeriodizedKernel 1 (mollCov ρ) ε
        (u - v, torusQuotient 1 fun _ ↦
          Real.sqrt 2 * (shiftPath s.toNNReal γ u.toNNReal -
            shiftPath s.toNNReal γ v.toNNReal))) +
    ∫ u in Ioc (0 : ℝ) s, ∫ v in Ioc s t, F (u, v)
  simp_rw [hinner_split]
  rw [integral_add (hcont_outer 0 s).integrableOn_Ioc (hcont_outer s t).integrableOn_Ioc,
    hIoc_union,
    setIntegral_union hIoc_disj measurableSet_Ioc
      (hcont_outer 0 s).integrableOn_Ioc (hcont_outer 0 s).integrableOn_Ioc,
    setIntegral_union hIoc_disj measurableSet_Ioc
      (hcont_outer s t).integrableOn_Ioc (hcont_outer s t).integrableOn_Ioc,
    hswap, hshift_eq]
  ring

/-- Exact product-of-minima deterministic bound on `crossQuad`:
$$|\mathrm{crossQuad}_\varepsilon(s, t, \gamma)|
  \le \frac{(2 R_0 + 3) M_K}{\varepsilon^3}\,
    \min(s, R_0 \varepsilon^2)\,\min(t - s, R_0 \varepsilon^2).$$ -/
public lemma abs_crossQuad_le_min_mul_min {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {R₀ M_K : ℝ} (hR₀ : 1 ≤ R₀) (hM : 0 ≤ M_K)
    (hper_bd : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ : ℝ, ∀ x : UnitAddTorus (Fin 1),
      (R₀ * ε ^ 2 ≤ |τ| → torusPeriodizedKernel 1 (mollCov ρ) ε (τ, x) = 0) ∧
        |torusPeriodizedKernel 1 (mollCov ρ) ε (τ, x)| ≤ (2 * R₀ + 3) * M_K / ε ^ 3)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (γ : C(ℝ≥0, ℝ)) :
    |crossQuad ρ ε s t γ| ≤
      ((2 * R₀ + 3) * M_K / ε ^ 3) * min s (R₀ * ε ^ 2) * min (t - s) (R₀ * ε ^ 2) := by
  have hε_pos : 0 < ε := hε.1
  let B : ℝ := (2 * R₀ + 3) * M_K / ε ^ 3
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  let a : ℝ := max 0 (s - R₀ * ε ^ 2)
  let b : ℝ := min t (s + R₀ * ε ^ 2)
  have ha0 : 0 ≤ a := le_max_left _ _
  have has : a ≤ s := max_le hs (by nlinarith [hR₀, sq_nonneg ε])
  have hsb : s ≤ b := le_min hst (by nlinarith [hR₀, sq_nonneg ε])
  have hbt : b ≤ t := min_le_left _ _
  have hlen_a : s - a = min s (R₀ * ε ^ 2) := by
    dsimp only [a]; rcases le_total s (R₀ * ε ^ 2) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith), sub_zero]
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  have hlen_b : b - s = min (t - s) (R₀ * ε ^ 2) := by
    dsimp only [b]; rcases le_total (t - s) (R₀ * ε ^ 2) with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]
    · rw [min_eq_right h, min_eq_right (by linarith)]; ring
  let F : ℝ → ℝ → ℝ := fun u v ↦
    torusPeriodizedKernel 1 (mollCov ρ) ε
      (u - v, torusQuotient 1 fun _ ↦ Real.sqrt 2 * (γ u.toNNReal - γ v.toNNReal))
  have hF_c : Continuous fun p : ℝ × ℝ ↦ F p.1 p.2 := by
    simpa only [zero_add] using continuous_mollCov_pair_eval hρ ε 0 γ γ
  have hF_zero_u : ∀ u ∈ Ioc (0 : ℝ) s, u ≤ a → ∀ v ∈ Ioc s t, F u v = 0 := fun u hu hua v hv ↦ by
    have hge : R₀ * ε ^ 2 ≤ |u - v| := by
      have ha_eq : a = s - R₀ * ε ^ 2 := by
        dsimp only [a]
        by_cases h0 : 0 ≤ s - R₀ * ε ^ 2
        · exact max_eq_right h0
        · exfalso; have ha0' : a = 0 := max_eq_left (not_le.mp h0).le; linarith [hu.1]
      rw [abs_of_neg (by linarith [hu.2, hv.1] : u - v < 0)]
      linarith [hv.1, ha_eq]
    exact (hper_bd ε hε (u - v) _).1 hge
  have hF_zero_v : ∀ u ∈ Ioc (0 : ℝ) s, ∀ v ∈ Ioc s t, b < v → F u v = 0 := fun u hu v hv hbv ↦ by
    have hge : R₀ * ε ^ 2 ≤ |u - v| := by
      have hb_eq : b = s + R₀ * ε ^ 2 := by
        dsimp only [b]
        by_cases ht' : s + R₀ * ε ^ 2 ≤ t
        · exact min_eq_right ht'
        · exfalso; have hbt' : b = t := min_eq_left (not_le.mp ht').le; linarith [hv.2]
      rw [abs_of_neg (by linarith [hu.2, hv.1] : u - v < 0)]
      linarith [hu.2, hb_eq]
    exact (hper_bd ε hε (u - v) _).1 hge
  have hinner_bd : ∀ u ∈ Ioc (0 : ℝ) s,
      |∫ v in Ioc s t, F u v| ≤ (Ioc a s).indicator (fun _ ↦ B * min (t - s) (R₀ * ε ^ 2)) u :=
    fun u hu ↦ by
      by_cases hua : u ∈ Ioc a s
      · rw [indicator_of_mem hua]
        have hFu_c : Continuous fun v : ℝ ↦ F u v :=
          hF_c.comp (continuous_const.prodMk continuous_id)
        have hsplit : ∫ v in Ioc s t, F u v = ∫ v in Ioc s b, F u v := by
          have hunion : Ioc s t = Ioc s b ∪ Ioc b t := (Ioc_union_Ioc_eq_Ioc hsb hbt).symm
          rw [hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            hFu_c.integrableOn_Ioc hFu_c.integrableOn_Ioc]
          have h0 : ∫ v in Ioc b t, F u v = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦
              hF_zero_v u hu v ⟨hsb.trans_lt hv.1, hv.2⟩ hv.1
          rw [h0, add_zero]
        rw [hsplit, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        calc ∫ v in Ioc s b, ‖F u v‖
            ≤ ∫ _ in Ioc s b, B := setIntegral_mono_on
              ((hF_c.comp (continuous_const.prodMk continuous_id)).norm.integrableOn_Ioc)
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
              fun v _ ↦ Real.norm_eq_abs _ ▸ (hper_bd ε hε (u - v) _).2
          _ = B * min (t - s) (R₀ * ε ^ 2) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
                ENNReal.toReal_ofReal (sub_nonneg.mpr hsb), hlen_b, mul_comm]
      · rw [indicator_of_notMem hua]
        have hle : u ≤ a := by
          by_contra hgt; push Not at hgt; exact hua ⟨hgt, hu.2⟩
        have h0 : ∫ v in Ioc s t, F u v = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦ hF_zero_u u hu hle v hv
        rw [h0, abs_zero]
  rw [crossQuad_apply, ← Real.norm_eq_abs]
  have houter_c : Continuous fun u ↦ ∫ v in Ioc s t, F u v :=
    continuous_of_dominated (bound := fun _ ↦ B)
      (fun u ↦ (hF_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun _ ↦ .of_forall fun _ ↦ Real.norm_eq_abs _ ▸ (hper_bd ε hε _ _).2)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (.of_forall fun v ↦ hF_c.comp (continuous_id.prodMk continuous_const))
  refine (norm_integral_le_integral_norm _).trans ?_
  have hind_int : IntegrableOn
      ((Ioc a s).indicator fun _ : ℝ ↦ B * min (t - s) (R₀ * ε ^ 2)) (Ioc (0 : ℝ) s) :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ioc
  refine (setIntegral_mono_on houter_c.norm.integrableOn_Ioc hind_int measurableSet_Ioc
    fun u hu ↦ Real.norm_eq_abs _ ▸ hinner_bd u hu).trans_eq ?_
  rw [setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioc_left ha0), setIntegral_const, smul_eq_mul,
    Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr has), hlen_a]
  dsimp only [B]; ring

/-- Simultaneous $O(\varepsilon)$ and $O(\sqrt{s})$ bounds on `crossQuad ρ ε s t γ`. -/
public lemma abs_crossQuad_le_eps_and_sqrt {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {R₀ M_K : ℝ} (hR₀ : 1 ≤ R₀) (hM : 0 ≤ M_K)
    (hper_bd : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ : ℝ, ∀ x : UnitAddTorus (Fin 1),
      (R₀ * ε ^ 2 ≤ |τ| → torusPeriodizedKernel 1 (mollCov ρ) ε (τ, x) = 0) ∧
        |torusPeriodizedKernel 1 (mollCov ρ) ε (τ, x)| ≤ (2 * R₀ + 3) * M_K / ε ^ 3)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (γ : C(ℝ≥0, ℝ)) :
    |crossQuad ρ ε s t γ| ≤ (2 * R₀ + 3) * R₀ ^ 2 * M_K * ε ∧
      |crossQuad ρ ε s t γ| ≤ (2 * R₀ + 3) * R₀ * Real.sqrt R₀ * M_K * Real.sqrt s := by
  have hε_pos : 0 < ε := hε.1
  have hR₀_pos : 0 < R₀ := by linarith
  have hbase := abs_crossQuad_le_min_mul_min hρ hR₀ hM hper_bd hε hs hst γ
  have hm1 : min s (R₀ * ε ^ 2) ≤ R₀ * ε ^ 2 := min_le_right _ _
  have hm2 : min (t - s) (R₀ * ε ^ 2) ≤ R₀ * ε ^ 2 := min_le_right _ _
  have hm1_nn : 0 ≤ min s (R₀ * ε ^ 2) := le_min hs (by positivity)
  have hm2_nn : 0 ≤ min (t - s) (R₀ * ε ^ 2) := le_min (sub_nonneg.mpr hst) (by positivity)
  have hm1_sqrt : min s (R₀ * ε ^ 2) ≤ Real.sqrt s * Real.sqrt R₀ * ε := by
    have hsq : min s (R₀ * ε ^ 2) ^ 2 ≤ s * (R₀ * ε ^ 2) := by
      rw [sq]
      exact mul_le_mul (min_le_left _ _) (min_le_right _ _) hm1_nn hs
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hm1_nn, Real.sqrt_mul hs, Real.sqrt_mul hR₀_pos.le,
      Real.sqrt_sq hε_pos.le, ← mul_assoc] at h1
    exact h1
  refine ⟨?_, ?_⟩
  · calc |crossQuad ρ ε s t γ|
        ≤ ((2 * R₀ + 3) * M_K / ε ^ 3) * min s (R₀ * ε ^ 2) * min (t - s) (R₀ * ε ^ 2) := hbase
      _ ≤ ((2 * R₀ + 3) * M_K / ε ^ 3) * (R₀ * ε ^ 2) * (R₀ * ε ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hm1 (by positivity)) hm2 hm2_nn (by positivity)
      _ = (2 * R₀ + 3) * R₀ ^ 2 * M_K * ε := by field_simp [hε_pos.ne']
  · calc |crossQuad ρ ε s t γ|
        ≤ ((2 * R₀ + 3) * M_K / ε ^ 3) * min s (R₀ * ε ^ 2) * min (t - s) (R₀ * ε ^ 2) := hbase
      _ ≤ ((2 * R₀ + 3) * M_K / ε ^ 3) * (Real.sqrt s * Real.sqrt R₀ * ε) * (R₀ * ε ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hm1_sqrt (by positivity)) hm2 hm2_nn (by positivity)
      _ = (2 * R₀ + 3) * R₀ * Real.sqrt R₀ * M_K * Real.sqrt s := by
          field_simp [hε_pos.ne']

/-- Exact multiplicative factorization of `renormFactor` across a split time $s \in [0, t]$. -/
public lemma renormFactor_eq_mul_mul_exp_crossQuad {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) (ε : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (γ : C(ℝ≥0, ℝ)) :
    renormFactor ρ ε t γ =
      renormFactor ρ ε s γ * renormFactor ρ ε (t - s) (shiftPath s.toNNReal γ) *
        Real.exp (crossQuad ρ ε s t γ) := by
  simp only [renormFactor_apply]
  rw [← Real.exp_add, ← Real.exp_add, pathQuad_eq_add_add_crossQuad hρ ε hs hst γ]
  congr 1; ring

/-- Uniform $L^2$ time-shift estimate for `renormFactor`: for $0 \le t_1 \le t_2 \le T$ and
$\delta = t_2 - t_1$,
$$\mathbb{E}\big[(\Phi_\varepsilon(t_2, B) - \Phi_\varepsilon(t_1, \theta_\delta B))^2\big]
  \le C (t_2 - t_1).$$ -/
public theorem exists_renormFactor_shift_sq_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
      let δ : ℝ := t₂ - t₁
      Integrable (fun om ↦
        (renormFactor ρ ε t₂ (gluedWienerPath om) -
          renormFactor ρ ε t₁ (shiftPath δ.toNNReal (gluedWienerPath om))) ^ 2)
        stdWienerInfinitePi ∧
      ∫ om, (renormFactor ρ ε t₂ (gluedWienerPath om) -
          renormFactor ρ ε t₁ (shiftPath δ.toNNReal (gluedWienerPath om))) ^ 2
          ∂stdWienerInfinitePi ≤ C * δ := by
  obtain ⟨R₀, M_K, hR₀, hM, _, _, hper_bd⟩ := exists_mollCov_support_bound hρ
  obtain ⟨C₄, hC₄, hLp4⟩ := exists_uniform_Lp_renormFactor hρ hT 4
  obtain ⟨C_sm, hC_sm, hsm4⟩ := exists_small_interval_renormFactor_fourth hρ hT
  let Kq : ℝ := (2 * R₀ + 3) * R₀ * Real.sqrt R₀ * M_K
  have hKq_nn : 0 ≤ Kq := by dsimp only [Kq]; positivity
  let E_T : ℝ := Real.exp (Kq * Real.sqrt T)
  have hET_pos : 0 < E_T := Real.exp_pos _
  let C : ℝ := Real.sqrt C₄ * Real.sqrt (8 * (E_T ^ 4 * C_sm + Kq ^ 4 * E_T ^ 4))
  refine ⟨C, by positivity, fun ε hε t₁ t₂ ht₁ ht₁₂ ht₂ ↦ ?_⟩
  intro δ
  have hδ_nn : 0 ≤ δ := sub_nonneg.mpr ht₁₂
  have hδ_le : δ ≤ T := by dsimp only [δ]; linarith
  have ht₂_nn : 0 ≤ t₂ := ht₁.trans ht₁₂
  have ht₁_le : t₁ ≤ T := ht₁₂.trans ht₂
  let Φ₁ (om : ℕ → C(unitInterval, ℝ)) : ℝ :=
    renormFactor ρ ε t₁ (shiftPath δ.toNNReal (gluedWienerPath om))
  let Φδ (om : ℕ → C(unitInterval, ℝ)) : ℝ :=
    renormFactor ρ ε δ (gluedWienerPath om)
  let Q (om : ℕ → C(unitInterval, ℝ)) : ℝ :=
    crossQuad ρ ε δ t₂ (gluedWienerPath om)
  let R (om : ℕ → C(unitInterval, ℝ)) : ℝ :=
    Φδ om * Real.exp (Q om) - 1
  have hfac : ∀ om, renormFactor ρ ε t₂ (gluedWienerPath om) - Φ₁ om = Φ₁ om * R om := fun om ↦ by
    have hsp := renormFactor_eq_mul_mul_exp_crossQuad hρ ε hδ_nn
      (by dsimp only [δ]; linarith) (gluedWienerPath om)
    have htsub : t₂ - δ = t₁ := by dsimp only [δ]; ring
    rw [htsub] at hsp
    dsimp only [Φ₁, Φδ, Q, R]; rw [hsp]; ring
  have hQ_le : ∀ om, |Q om| ≤ Kq * Real.sqrt δ := fun om ↦
    (abs_crossQuad_le_eps_and_sqrt hρ hR₀ hM hper_bd hε hδ_nn
      (by dsimp only [δ]; linarith) (gluedWienerPath om)).2
  have hQ_leT : ∀ om, |Q om| ≤ Kq * Real.sqrt T := fun om ↦
    (hQ_le om).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδ_le) hKq_nn)
  have hR4_pt : ∀ om, R om ^ 4 ≤
      8 * (E_T ^ 4 * (Φδ om - 1) ^ 4 + Kq ^ 4 * E_T ^ 4 * δ ^ 2) := fun om ↦ by
    have hdecomp : R om = (Φδ om - 1) * Real.exp (Q om) + (Real.exp (Q om) - 1) := by
      dsimp only [R]; ring
    have hpow4 : ∀ a b : ℝ, (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := fun a b ↦ by
      have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
      have h2 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by
        nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
      calc (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
        _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
        _ = 4 * (a ^ 2 + b ^ 2) ^ 2 := by ring
        _ ≤ 4 * (2 * (a ^ 4 + b ^ 4)) := by linarith
        _ = 8 * (a ^ 4 + b ^ 4) := by ring
    have he1 : ((Φδ om - 1) * Real.exp (Q om)) ^ 4 ≤ E_T ^ 4 * (Φδ om - 1) ^ 4 := by
      rw [mul_pow, mul_comm ((Φδ om - 1) ^ 4)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact pow_le_pow_left₀ (Real.exp_nonneg _)
        (Real.exp_le_exp.mpr ((le_abs_self _).trans (hQ_leT om))) 4
    have he2 : (Real.exp (Q om) - 1) ^ 4 ≤ Kq ^ 4 * E_T ^ 4 * δ ^ 2 := by
      have h1 : |Real.exp (Q om) - 1| ≤ Kq * E_T * Real.sqrt δ :=
        (abs_exp_sub_one_le (Q om)).trans <| by
          calc |Q om| * Real.exp |Q om|
              ≤ (Kq * Real.sqrt δ) * Real.exp (Kq * Real.sqrt T) :=
                mul_le_mul (hQ_le om) (Real.exp_le_exp.mpr (hQ_leT om))
                  (Real.exp_nonneg _) (by positivity)
            _ = Kq * E_T * Real.sqrt δ := by dsimp only [E_T]; ring
      calc (Real.exp (Q om) - 1) ^ 4
          = |Real.exp (Q om) - 1| ^ 4 := by
              rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
        _ ≤ (Kq * E_T * Real.sqrt δ) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) h1 4
        _ = Kq ^ 4 * E_T ^ 4 * ((Real.sqrt δ) ^ 2) ^ 2 := by ring
        _ = Kq ^ 4 * E_T ^ 4 * δ ^ 2 := by rw [Real.sq_sqrt hδ_nn]
    rw [hdecomp]
    exact (hpow4 _ _).trans (mul_le_mul_of_nonneg_left (add_le_add he1 he2) (by norm_num))
  -- Integrability and L^4 bounds for Φ₁ and R
  obtain ⟨hi_phi4_0, hbd_phi4_0⟩ := hLp4 ε hε t₁ ⟨ht₁, ht₁_le⟩
  obtain ⟨hi_sm4, hbd_sm4⟩ := hsm4 ε hε δ ⟨hδ_nn, hδ_le⟩
  have hΦ₁_m : Measurable Φ₁ :=
    (continuous_renormFactor hρ ε ht₁).measurable.comp
      ((measurable_shiftPath δ.toNNReal).comp measurable_gluedWienerPath)
  have hΦ₂_m : Measurable fun om ↦ renormFactor ρ ε t₂ (gluedWienerPath om) :=
    (continuous_renormFactor hρ ε ht₂_nn).measurable.comp measurable_gluedWienerPath
  have hi_phi4 : Integrable (fun om ↦ Φ₁ om ^ 4) stdWienerInfinitePi :=
    integrable_gluedWienerPath_shift δ.toNNReal
      ((continuous_renormFactor hρ ε ht₁).pow 4).measurable hi_phi4_0
  have hbd_phi4 : ∫ om, Φ₁ om ^ 4 ∂stdWienerInfinitePi ≤ C₄ := by
    have hpow_m : Measurable (fun γ : C(ℝ≥0, ℝ) ↦ renormFactor ρ ε t₁ γ ^ 4) :=
      ((continuous_renormFactor hρ ε ht₁).pow 4).measurable
    have heq := integral_gluedWienerPath_shift δ.toNNReal hpow_m
    dsimp only [Φ₁]
    rw [heq]
    exact hbd_phi4_0
  have hR_m : Measurable R := by
    have hΦ₁_pos : ∀ om, Φ₁ om ≠ 0 := fun om ↦ by
      dsimp only [Φ₁]; rw [renormFactor_apply]; exact (Real.exp_pos _).ne'
    have hReq : R = fun om ↦ (renormFactor ρ ε t₂ (gluedWienerPath om) - Φ₁ om) / Φ₁ om :=
      funext fun om ↦ by rw [hfac om, mul_div_cancel_left₀ _ (hΦ₁_pos om)]
    rw [hReq]; exact (hΦ₂_m.sub hΦ₁_m).div hΦ₁_m
  have hdom_R4 : Integrable (fun om ↦
      8 * (E_T ^ 4 * (Φδ om - 1) ^ 4 + Kq ^ 4 * E_T ^ 4 * δ ^ 2)) stdWienerInfinitePi :=
    ((hi_sm4.const_mul _).add (integrable_const _)).const_mul _
  have hi_R4 : Integrable (fun om ↦ R om ^ 4) stdWienerInfinitePi :=
    hdom_R4.mono' (hR_m.pow_const 4).aestronglyMeasurable (.of_forall fun om ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hR4_pt om)
  have hbd_R4 : ∫ om, R om ^ 4 ∂stdWienerInfinitePi ≤
      8 * (E_T ^ 4 * C_sm + Kq ^ 4 * E_T ^ 4) * δ ^ 2 := by
    refine (integral_mono hi_R4 hdom_R4 hR4_pt).trans ?_
    rw [integral_const_mul, integral_add (hi_sm4.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    have h1 := mul_le_mul_of_nonneg_left hbd_sm4 (by positivity : 0 ≤ E_T ^ 4)
    nlinarith only [h1]
  have hmem_Φ₁ : MemLp (fun om ↦ Φ₁ om ^ 2) 2 stdWienerInfinitePi := by
    rw [memLp_two_iff_integrable_sq (hΦ₁_m.pow_const 2).aestronglyMeasurable]
    simpa only [← pow_mul] using hi_phi4
  have hmem_R : MemLp (fun om ↦ R om ^ 2) 2 stdWienerInfinitePi := by
    rw [memLp_two_iff_integrable_sq (hR_m.pow_const 2).aestronglyMeasurable]
    simpa only [← pow_mul] using hi_R4
  have hi_diff : Integrable (fun om ↦
      (renormFactor ρ ε t₂ (gluedWienerPath om) - Φ₁ om) ^ 2) stdWienerInfinitePi := by
    have heq : (fun om ↦ (renormFactor ρ ε t₂ (gluedWienerPath om) - Φ₁ om) ^ 2) =
        fun om ↦ Φ₁ om ^ 2 * R om ^ 2 := funext fun om ↦ by rw [hfac om, mul_pow]
    rw [heq]; exact hmem_Φ₁.integrable_mul hmem_R
  refine ⟨hi_diff, ?_⟩
  have hcs : ∫ om, Φ₁ om ^ 2 * R om ^ 2 ∂stdWienerInfinitePi ≤
      Real.sqrt (∫ om, Φ₁ om ^ 4 ∂stdWienerInfinitePi) *
        Real.sqrt (∫ om, R om ^ 4 ∂stdWienerInfinitePi) := by
    have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (.of_forall fun om ↦ sq_nonneg (Φ₁ om)) (.of_forall fun om ↦ sq_nonneg (R om))
      (by rwa [ENNReal.ofReal_ofNat]) (by rwa [ENNReal.ofReal_ofNat])
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, ← pow_mul] using h1
  have heq_int : ∫ om, (renormFactor ρ ε t₂ (gluedWienerPath om) - Φ₁ om) ^ 2 ∂stdWienerInfinitePi =
      ∫ om, Φ₁ om ^ 2 * R om ^ 2 ∂stdWienerInfinitePi :=
    integral_congr_ae (.of_forall fun om ↦ by dsimp only; rw [hfac om, mul_pow])
  rw [heq_int]
  calc ∫ om, Φ₁ om ^ 2 * R om ^ 2 ∂stdWienerInfinitePi
      ≤ Real.sqrt (∫ om, Φ₁ om ^ 4 ∂stdWienerInfinitePi) *
          Real.sqrt (∫ om, R om ^ 4 ∂stdWienerInfinitePi) := hcs
    _ ≤ Real.sqrt C₄ * Real.sqrt (8 * (E_T ^ 4 * C_sm + Kq ^ 4 * E_T ^ 4) * δ ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt hbd_phi4) (Real.sqrt_le_sqrt hbd_R4)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = C * δ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hδ_nn]; dsimp only [C]; ring

end CrossQuad


section PairCovariance

/-- Rectangular two-path mollified covariance functional:
$$\mathrm{rectPairCov}_\varepsilon(s_1, s_2, h; \gamma_1, \gamma_2)
  = \int_0^{s_1} \int_0^{s_2} K_\varepsilon^{\mathrm{per}}
      \big(u - v,\; h + \sqrt{2}(\gamma_1(u) - \gamma_2(v))\big)\,\mathrm{d}v\,\mathrm{d}u.$$ -/
public noncomputable def rectPairCov (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε s₁ s₂ : ℝ)
    (h : UnitAddTorus (Fin 1)) (γ₁ γ₂ : C(ℝ≥0, ℝ)) : ℝ :=
  ∫ u in Ioc (0 : ℝ) s₁, ∫ v in Ioc (0 : ℝ) s₂,
    torusPeriodizedKernel 1 (mollCov ρ) ε
      (u - v, h + torusQuotient 1 fun _ ↦ Real.sqrt 2 * (γ₁ u.toNNReal - γ₂ v.toNNReal))

@[simp] public lemma rectPairCov_apply (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε s₁ s₂ : ℝ)
    (h : UnitAddTorus (Fin 1)) (γ₁ γ₂ : C(ℝ≥0, ℝ)) :
    rectPairCov ρ ε s₁ s₂ h γ₁ γ₂ =
      ∫ u in Ioc (0 : ℝ) s₁, ∫ v in Ioc (0 : ℝ) s₂,
        torusPeriodizedKernel 1 (mollCov ρ) ε
          (u - v, h + torusQuotient 1 fun _ ↦
            Real.sqrt 2 * (γ₁ u.toNNReal - γ₂ v.toNNReal)) := by rfl

/-- Square two-path mollified covariance functional $Y_\varepsilon(t, h; \gamma_1, \gamma_2)$. -/
public noncomputable def pairCov (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε t : ℝ)
    (h : UnitAddTorus (Fin 1)) (γ₁ γ₂ : C(ℝ≥0, ℝ)) : ℝ :=
  rectPairCov ρ ε t t h γ₁ γ₂

@[simp] public lemma pairCov_apply (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε t : ℝ)
    (h : UnitAddTorus (Fin 1)) (γ₁ γ₂ : C(ℝ≥0, ℝ)) :
    pairCov ρ ε t h γ₁ γ₂ = rectPairCov ρ ε t t h γ₁ γ₂ := by rfl

public lemma integral_pathNoiseKernel_mul_eq_pairCov {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsSpatiallyEvenMollifier 1 ρ) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t)
    (x₁ x₂ : UnitAddTorus (Fin 1)) (γ₁ γ₂ : C(ℝ≥0, ℝ)) :
    ∫ sy, pathNoiseKernel ρ ε t x₁ γ₁ sy * pathNoiseKernel ρ ε t x₂ γ₂ sy
        ∂torusSpaceTimeMeasure 1 =
      pairCov ρ ε t (x₁ - x₂) γ₁ γ₂ := by
  rw [integral_pathNoiseKernel_mul hρ hε ht x₁ x₂ γ₁ γ₂, pairCov_apply, rectPairCov_apply]

public lemma continuous_rectPairCov {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) (ε s₁ s₂ : ℝ) (h : UnitAddTorus (Fin 1)) :
    Continuous fun p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦ rectPairCov ρ ε s₁ s₂ h p.1 p.2 := by
  have hcov_c := continuous_torusPeriodizedKernel_of_continuous (mollCov_continuous hρ)
    (mollCov_hasCompactSupport hρ) ε
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_torusPeriodizedKernel (mollCov_continuous hρ)
    (mollCov_hasCompactSupport hρ) ε
  have hinner_c : ∀ u : ℝ, Continuous fun p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦
      ∫ v in Ioc (0 : ℝ) s₂, torusPeriodizedKernel 1 (mollCov ρ) ε
        (u - v, h + torusQuotient 1 fun _ ↦
          Real.sqrt 2 * (p.1 u.toNNReal - p.2 v.toNNReal)) := fun u ↦
    continuous_of_dominated (bound := fun _ ↦ C)
      (fun p ↦ ((continuous_mollCov_pair_eval hρ ε h p.1 p.2).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun _ ↦ .of_forall fun _ ↦ hC _)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (.of_forall fun v ↦ hcov_c.comp (continuous_const.prodMk
        (continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
          (continuous_pi fun _ ↦ continuous_const.mul
            (((continuous_eval_const u.toNNReal).comp continuous_fst).sub
              ((continuous_eval_const v.toNNReal).comp continuous_snd)))))))
  refine continuous_of_dominated (bound := fun _ ↦ max 0 s₂ * C)
    (fun p ↦ ?_) (fun p ↦ .of_forall fun u ↦ ?_)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (.of_forall hinner_c)
  · have hc_u : Continuous fun u : ℝ ↦ ∫ v in Ioc (0 : ℝ) s₂,
        torusPeriodizedKernel 1 (mollCov ρ) ε
          (u - v, h + torusQuotient 1 fun _ ↦ Real.sqrt 2 * (p.1 u.toNNReal - p.2 v.toNNReal)) :=
      continuous_of_dominated (bound := fun _ ↦ C)
        (fun u ↦ ((continuous_mollCov_pair_eval hρ ε h p.1 p.2).comp
          (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun _ ↦ .of_forall fun _ ↦ hC _)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (.of_forall fun v ↦ (continuous_mollCov_pair_eval hρ ε h p.1 p.2).comp
          (continuous_id.prodMk continuous_const))
    exact hc_u.aestronglyMeasurable
  · refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ v in Ioc (0 : ℝ) s₂, ‖torusPeriodizedKernel 1 (mollCov ρ) ε
            (u - v, h + torusQuotient 1 fun _ ↦ Real.sqrt 2 * (p.1 u.toNNReal - p.2 v.toNNReal))‖
        ≤ ∫ _ in Ioc (0 : ℝ) s₂, C := setIntegral_mono_on
            (((continuous_mollCov_pair_eval hρ ε h p.1 p.2).comp
              (continuous_const.prodMk continuous_id)).norm.integrableOn_Ioc)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
            fun _ _ ↦ hC _
      _ = max 0 s₂ * C := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero]
          by_cases hs : 0 ≤ s₂
          · rw [max_eq_right hs, ENNReal.toReal_ofReal hs]
          · push Not at hs
            rw [max_eq_left hs.le, ENNReal.ofReal_of_nonpos hs.le, ENNReal.toReal_zero]

public lemma abs_rectPairCov_le_const {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) (ε : ℝ) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h γ₁ γ₂, |rectPairCov ρ ε s₁ s₂ h γ₁ γ₂| ≤ B := by
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_torusPeriodizedKernel (mollCov_continuous hρ)
    (mollCov_hasCompactSupport hρ) ε
  refine ⟨s₁ * s₂ * C, by positivity, fun h γ₁ γ₂ ↦ ?_⟩
  have hF_c := continuous_mollCov_pair_eval hρ ε h γ₁ γ₂
  have hinner_bd : ∀ u : ℝ, ‖∫ v in Ioc (0 : ℝ) s₂, torusPeriodizedKernel 1 (mollCov ρ) ε
      (u - v, h + torusQuotient 1 fun _ ↦ Real.sqrt 2 * (γ₁ u.toNNReal - γ₂ v.toNNReal))‖ ≤
      s₂ * C := fun u ↦ by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc _ ≤ ∫ _ in Ioc (0 : ℝ) s₂, C := setIntegral_mono_on
          ((hF_c.comp (continuous_const.prodMk continuous_id)).norm.integrableOn_Ioc)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
          fun _ _ ↦ hC _
      _ = s₂ * C := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hs₂]
  have houter_c : Continuous fun u : ℝ ↦ ∫ v in Ioc (0 : ℝ) s₂,
      torusPeriodizedKernel 1 (mollCov ρ) ε
        (u - v, h + torusQuotient 1 fun _ ↦ Real.sqrt 2 * (γ₁ u.toNNReal - γ₂ v.toNNReal)) :=
    continuous_of_dominated (bound := fun _ ↦ C)
      (fun u ↦ (hF_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun _ ↦ .of_forall fun _ ↦ hC _)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (.of_forall fun v ↦ hF_c.comp (continuous_id.prodMk continuous_const))
  rw [rectPairCov_apply, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc _ ≤ ∫ _ in Ioc (0 : ℝ) s₁, s₂ * C := setIntegral_mono_on houter_c.norm.integrableOn_Ioc
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
        fun u _ ↦ hinner_bd u
    _ = s₁ * s₂ * C := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hs₁, mul_assoc]

private lemma integral_torus_abs_slice_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {ε : ℝ} (hε : 0 < ε) (s₂ : ℝ)
    (h : UnitAddTorus (Fin 1)) (γ₂ : C(ℝ≥0, ℝ)) (u : ℝ) :
    ∫ z : UnitAddTorus (Fin 1),
        (∫ v in Ioc (0 : ℝ) s₂, |torusPeriodizedKernel 1 (mollCov ρ) ε
          (u - v, h + z - torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ₂ v.toNNReal)|) ≤
      (∫ w : ℝ × (Fin 1 → ℝ), |ρ w|) ^ 2 := by
  have hcov_c := continuous_torusPeriodizedKernel_of_continuous (mollCov_continuous hρ)
    (mollCov_hasCompactSupport hρ) ε
  obtain ⟨C, _, hC⟩ := exists_bound_torusPeriodizedKernel (mollCov_continuous hρ)
    (mollCov_hasCompactSupport hρ) ε
  let K : UnitAddTorus (Fin 1) × ℝ → ℝ := fun p ↦
    |torusPeriodizedKernel 1 (mollCov ρ) ε
      (u - p.2, h + p.1 - torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ₂ p.2.toNNReal)|
  have hK_c : Continuous K :=
    (hcov_c.comp ((continuous_const.sub continuous_snd).prodMk
      ((continuous_const.add continuous_fst).sub
        ((isOpenQuotientMap_torusQuotient 1).continuous.comp
          (continuous_pi fun _ ↦ continuous_const.mul
            (γ₂.continuous.comp (continuous_real_toNNReal.comp continuous_snd))))))).abs
  have hK_int : Integrable K
      ((volume : Measure (UnitAddTorus (Fin 1))).prod
        ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) s₂))) :=
    Integrable.of_bound hK_c.aestronglyMeasurable C (.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hC _)
  rw [integral_integral_swap hK_int]
  have hshift : ∀ v : ℝ, ∫ z : UnitAddTorus (Fin 1), K (z, v) =
      ∫ y : UnitAddTorus (Fin 1), |torusPeriodizedKernel 1 (mollCov ρ) ε (u - v, y)| := fun v ↦ by
    let c : UnitAddTorus (Fin 1) := h - torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ₂ v.toNNReal
    have heq : (fun z : UnitAddTorus (Fin 1) ↦ K (z, v)) =
        fun z ↦ |torusPeriodizedKernel 1 (mollCov ρ) ε (u - v, z + c)| := funext fun z ↦ by
      dsimp only [K, c]; congr 2; abel_nf
    rw [heq]
    exact integral_add_right_eq_self
      (fun y : UnitAddTorus (Fin 1) ↦ |torusPeriodizedKernel 1 (mollCov ρ) ε (u - v, y)|) c
  have hshift_int : ∫ v in Ioc (0 : ℝ) s₂, ∫ z : UnitAddTorus (Fin 1), K (z, v) =
      ∫ v in Ioc (0 : ℝ) s₂, ∫ y : UnitAddTorus (Fin 1),
        |torusPeriodizedKernel 1 (mollCov ρ) ε (u - v, y)| :=
    setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ hshift v
  rw [hshift_int]
  have hper_int : Integrable (fun w : ℝ × UnitAddTorus (Fin 1) ↦
      |torusPeriodizedKernel 1 (mollCov ρ) ε w|) (torusSpaceTimeMeasure 1) := by
    obtain ⟨R, hR_nn, hR_zero⟩ := exists_time_support_torusPeriodizedKernel
      (mollCov_hasCompactSupport hρ) ε
    change Integrable _ ((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin 1))))
    exact hcov_c.abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        ((isCompact_closedBall (0 : ℝ) (R + 1)).prod isCompact_univ) fun w hw ↦ by
          refine ⟨?_, mem_univ _⟩
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
          by_contra hgt; push Not at hgt
          exact hw (by dsimp only; rw [← Prod.eta w, hR_zero w.1 (by linarith) w.2, abs_zero]))
  have hslice_int : Integrable (fun τ : ℝ ↦ ∫ y : UnitAddTorus (Fin 1),
      |torusPeriodizedKernel 1 (mollCov ρ) ε (τ, y)|) volume :=
    hper_int.integral_prod_left
  have hsub_int : Integrable (fun v : ℝ ↦ ∫ y : UnitAddTorus (Fin 1),
      |torusPeriodizedKernel 1 (mollCov ρ) ε (u - v, y)|) volume :=
    hslice_int.comp_sub_left u
  calc ∫ v in Ioc (0 : ℝ) s₂, ∫ y : UnitAddTorus (Fin 1),
          |torusPeriodizedKernel 1 (mollCov ρ) ε (u - v, y)|
      ≤ ∫ v : ℝ, ∫ y : UnitAddTorus (Fin 1),
          |torusPeriodizedKernel 1 (mollCov ρ) ε (u - v, y)| :=
        setIntegral_le_integral hsub_int (.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    _ = ∫ τ : ℝ, ∫ y : UnitAddTorus (Fin 1),
          |torusPeriodizedKernel 1 (mollCov ρ) ε (τ, y)| :=
        integral_sub_left_eq_self
          (fun τ : ℝ ↦ ∫ y : UnitAddTorus (Fin 1), |torusPeriodizedKernel 1 (mollCov ρ) ε (τ, y)|)
          volume u
    _ = ∫ w : ℝ × UnitAddTorus (Fin 1),
          |torusPeriodizedKernel 1 (mollCov ρ) ε w| ∂torusSpaceTimeMeasure 1 :=
        (integral_prod _ hper_int).symm
    _ ≤ (∫ w : ℝ × (Fin 1 → ℝ), |ρ w|) ^ 2 :=
        integral_abs_torusPeriodizedKernel_mollCov_le hρ hε

/-- **Uniform $m$-th moment bound for `rectPairCov`** (and in particular `pairCov` when
$s_1 = s_2 = t$, and the time-increment head when $s_1 = \delta, s_2 = t_2$), completely
independent of $\varepsilon > 0$ and the spatial shift $h \in \mathbb{T}^1$. -/
public theorem integral_abs_rectPairCov_pow_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {T : ℝ} {ε : ℝ} (hε : 0 < ε)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₁T : s₁ ≤ T) (hs₂ : 0 ≤ s₂)
    (h : UnitAddTorus (Fin 1)) (m : ℕ) :
    ∫ p, |rectPairCov ρ ε s₁ s₂ h (gluedWienerPath p.1) (gluedWienerPath p.2)| ^ m
        ∂kpzBM2Measure ≤
      Real.sqrt (m.factorial : ℝ) *
        (4 * (Real.sqrt T + 1) * (∫ w : ℝ × (Fin 1 → ℝ), |ρ w|) ^ 2) ^ m *
        s₁ ^ ((m : ℝ) / 2) := by
  let L : ℝ := (∫ w : ℝ × (Fin 1 → ℝ), |ρ w|) ^ 2
  have hL_nn : 0 ≤ L := sq_nonneg _
  obtain ⟨B, hB_nn, hB⟩ := abs_rectPairCov_le_const hρ ε hs₁ hs₂
  have hprod_int : Integrable (fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
      |rectPairCov ρ ε s₁ s₂ h (gluedWienerPath p.1) (gluedWienerPath p.2)| ^ m) kpzBM2Measure :=
    Integrable.of_bound
      ((((continuous_rectPairCov hρ ε s₁ s₂ h).abs.pow m).measurable.comp
        ((measurable_gluedWienerPath.comp measurable_fst).prodMk
          (measurable_gluedWienerPath.comp measurable_snd))).aestronglyMeasurable)
      (B ^ m) (.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) m)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB h _ _) m)
  rw [kpzBM2Measure_def] at hprod_int ⊢
  rw [integral_prod_symm _ hprod_int]
  -- Bound the inner `om₁` integral uniformly for every fixed `om₂`
  have hinner : ∀ om₂ : ℕ → C(unitInterval, ℝ),
      ∫ om₁, |rectPairCov ρ ε s₁ s₂ h (gluedWienerPath om₁) (gluedWienerPath om₂)| ^ m
          ∂stdWienerInfinitePi ≤
        Real.sqrt (m.factorial : ℝ) * (4 * (Real.sqrt T + 1) * L) ^ m *
          s₁ ^ ((m : ℝ) / 2) := fun om₂ ↦ by
    let γ₂ : C(ℝ≥0, ℝ) := gluedWienerPath om₂
    have hcov_c := continuous_torusPeriodizedKernel_of_continuous (mollCov_continuous hρ)
      (mollCov_hasCompactSupport hρ) ε
    obtain ⟨C_k, _, hC_k⟩ := exists_bound_torusPeriodizedKernel (mollCov_continuous hρ)
      (mollCov_hasCompactSupport hρ) ε
    let F : ℝ × UnitAddTorus (Fin 1) → ℝ := fun uz ↦
      ∫ v in Ioc (0 : ℝ) s₂, |torusPeriodizedKernel 1 (mollCov ρ) ε
        (uz.1 - v, h + uz.2 - torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ₂ v.toNNReal)|
    have hF_c : Continuous F :=
      continuous_of_dominated (bound := fun _ ↦ C_k)
        (fun uz ↦ (hcov_c.comp ((continuous_const.sub continuous_id).prodMk
          (continuous_const.sub ((isOpenQuotientMap_torusQuotient 1).continuous.comp
            (continuous_pi fun _ ↦ continuous_const.mul
              (γ₂.continuous.comp continuous_real_toNNReal)))))).abs.aestronglyMeasurable)
        (fun _ ↦ .of_forall fun _ ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hC_k _)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (.of_forall fun v ↦ (hcov_c.comp ((continuous_fst.sub continuous_const).prodMk
          ((continuous_const.add continuous_snd).sub continuous_const))).abs)
    have hF_nn : ∀ uz, 0 ≤ F uz := fun uz ↦
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _
    have hF_L1 : ∀ u : ℝ, ∫ z : UnitAddTorus (Fin 1), F (u, z) ≤ L :=
      integral_torus_abs_slice_le hρ hε s₂ h γ₂
    have hpt : ∀ om₁,
        |rectPairCov ρ ε s₁ s₂ h (gluedWienerPath om₁) γ₂| ^ m ≤
          (∫ u in Ioc (0 : ℝ) s₁, F (0 + u, torusBM 0 u om₁)) ^ m := fun om₁ ↦ by
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ m
      rw [rectPairCov_apply, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hFc_pair := continuous_mollCov_pair_eval hρ ε h (gluedWienerPath om₁) γ₂
      have houter_c : Continuous fun u : ℝ ↦ ∫ v in Ioc (0 : ℝ) s₂,
          torusPeriodizedKernel 1 (mollCov ρ) ε
            (u - v, h + torusQuotient 1 fun _ ↦
              Real.sqrt 2 * (gluedWienerPath om₁ u.toNNReal - γ₂ v.toNNReal)) :=
        continuous_of_dominated (bound := fun _ ↦ C_k)
          (fun u ↦ (hFc_pair.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (fun _ ↦ .of_forall fun _ ↦ hC_k _)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (.of_forall fun v ↦ hFc_pair.comp (continuous_id.prodMk continuous_const))
      have hFbm_c : Continuous fun u : ℝ ↦ F (0 + u, torusBM 0 u om₁) :=
        hF_c.comp ((continuous_const.add continuous_id).prodMk (continuous_torusBM 0 om₁))
      refine setIntegral_mono_on houter_c.norm.integrableOn_Ioc hFbm_c.integrableOn_Ioc
        measurableSet_Ioc fun u _ ↦ (norm_integral_le_integral_norm _).trans_eq ?_
      refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
      rw [Real.norm_eq_abs, zero_add]
      congr 2
      dsimp only
      refine Prod.ext rfl ?_
      rw [torusBM_apply, zero_add, gluedWienerPath_apply]
      ext i; simp only [torusQuotient_apply, Pi.add_apply, Pi.sub_apply]
      have : Real.sqrt 2 * (gluedWienerProcess u.toNNReal om₁ - γ₂ v.toNNReal) =
          Real.sqrt 2 * gluedWienerProcess u.toNNReal om₁ - Real.sqrt 2 * γ₂ v.toNNReal := by ring
      rw [this, QuotientAddGroup.mk_sub]; abel
    have hFpow_int : Integrable (fun om₁ ↦
        (∫ u in Ioc (0 : ℝ) s₁, F (0 + u, torusBM 0 u om₁)) ^ m) stdWienerInfinitePi := by
      have hc : Continuous fun γ : C(ℝ≥0, ℝ) ↦
          (∫ u in Ioc (0 : ℝ) s₁,
            F (0 + u, torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ u.toNNReal)) ^ m :=
        (continuous_of_dominated (bound := fun _ ↦ s₂ * C_k)
          (fun γ ↦ (hF_c.comp ((continuous_const.add continuous_id).prodMk
            ((isOpenQuotientMap_torusQuotient 1).continuous.comp
              (continuous_pi fun _ ↦ continuous_const.mul
                (γ.continuous.comp continuous_real_toNNReal))))).aestronglyMeasurable)
          (fun γ ↦ .of_forall fun u ↦ by
            dsimp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, id_eq]
            rw [Real.norm_of_nonneg (hF_nn _)]
            calc F (0 + u, torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ u.toNNReal)
                ≤ ∫ _ in Ioc (0 : ℝ) s₂, C_k := setIntegral_mono_on
                  ((hcov_c.comp ((continuous_const.sub continuous_id).prodMk
                    (continuous_const.sub ((isOpenQuotientMap_torusQuotient 1).continuous.comp
                      (continuous_pi fun _ ↦ continuous_const.mul
                        (γ₂.continuous.comp continuous_real_toNNReal)))))).abs.integrableOn_Ioc)
                  (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
                  fun _ _ ↦ hC_k _
              _ = s₂ * C_k := by
                  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
                    ENNReal.toReal_ofReal hs₂])
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (.of_forall fun u ↦ hF_c.comp (continuous_const.prodMk
            ((isOpenQuotientMap_torusQuotient 1).continuous.comp
              (continuous_pi fun _ ↦
                continuous_const.mul (continuous_eval_const u.toNNReal)))))).pow m
      have heq : (fun om₁ ↦ (∫ u in Ioc (0 : ℝ) s₁, F (0 + u, torusBM 0 u om₁)) ^ m) =
          fun om₁ ↦ (∫ u in Ioc (0 : ℝ) s₁,
            F (0 + u, torusQuotient 1 fun _ ↦ Real.sqrt 2 * gluedWienerPath om₁ u.toNNReal)) ^ m :=
        funext fun om₁ ↦ by simp_rw [torusBM_apply, zero_add, gluedWienerPath_apply]
      rw [heq]
      refine Integrable.of_bound
        (hc.measurable.comp measurable_gluedWienerPath).aestronglyMeasurable
        ((s₁ * (s₂ * C_k)) ^ m) (.of_forall fun om₁ ↦ ?_)
      have hI_nn : 0 ≤ ∫ u in Ioc (0 : ℝ) s₁,
          F (0 + u, torusQuotient 1 fun _ ↦ Real.sqrt 2 * gluedWienerPath om₁ u.toNNReal) :=
        setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ hF_nn _
      rw [Real.norm_of_nonneg (pow_nonneg hI_nn m)]
      refine pow_le_pow_left₀ hI_nn ?_ m
      calc _ ≤ ∫ _ in Ioc (0 : ℝ) s₁, s₂ * C_k := setIntegral_mono_on
            ((hF_c.comp ((continuous_const.add continuous_id).prodMk
              ((isOpenQuotientMap_torusQuotient 1).continuous.comp
                (continuous_pi fun _ ↦ continuous_const.mul
                  ((gluedWienerPath om₁).continuous.comp
                    continuous_real_toNNReal))))).integrableOn_Ioc)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
            fun u _ ↦ by
              calc F (0 + u, torusQuotient 1 fun _ ↦ Real.sqrt 2 * gluedWienerPath om₁ u.toNNReal)
                  ≤ ∫ _ in Ioc (0 : ℝ) s₂, C_k := setIntegral_mono_on
                    ((hcov_c.comp ((continuous_const.sub continuous_id).prodMk
                      (continuous_const.sub ((isOpenQuotientMap_torusQuotient 1).continuous.comp
                        (continuous_pi fun _ ↦ continuous_const.mul
                          (γ₂.continuous.comp continuous_real_toNNReal)))))).abs.integrableOn_Ioc)
                    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
                    fun _ _ ↦ hC_k _
                _ = s₂ * C_k := by
                    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
                      ENNReal.toReal_ofReal hs₂]
        _ = s₁ * (s₂ * C_k) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal hs₁]
    have hlhs_i : Integrable (fun om₁ ↦
        |rectPairCov ρ ε s₁ s₂ h (gluedWienerPath om₁) γ₂| ^ m) stdWienerInfinitePi :=
      hFpow_int.mono'
        (((continuous_rectPairCov hρ ε s₁ s₂ h).comp
          (continuous_id.prodMk continuous_const)).abs.pow m |>.measurable.comp
          measurable_gluedWienerPath).aestronglyMeasurable
        (.of_forall fun om₁ ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) m)]; exact hpt om₁)
    exact (integral_mono hlhs_i hFpow_int hpt).trans
      (integral_pow_torusBM_integral_le hL_nn hF_c hF_nn hF_L1 m 0 s₁ hs₁ hs₁T 0)
  refine (integral_mono hprod_int.integral_prod_right (integrable_const _) hinner).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

/-- **Uniform spatial increment $L^2$ bound for `pairCov`**: for all $\varepsilon > 0$,
$t \in [0, T]$, and $r \in \mathbb{R}$ with $h = \mathrm{torusQuotient}\,1\,(\mathrm{const}\,r)$,
$$\mathbb{E}_{B^1, B^2}\big[(Y_\varepsilon(t, 0; B^1, B^2) - Y_\varepsilon(t, h; B^1, B^2))^2\big]
  \le 128\,(\textstyle\int|\rho|)^4\,(\sqrt{T} + 1)\,T^{3/4}\,|r|^{1/2}.$$ -/
public theorem integral_pairCov_sub_sq_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {T : ℝ} (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (r : ℝ) :
    let h : UnitAddTorus (Fin 1) := torusQuotient 1 fun _ ↦ r
    ∫ p, (pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) -
        pairCov ρ ε t h (gluedWienerPath p.1) (gluedWienerPath p.2)) ^ 2 ∂kpzBM2Measure ≤
      128 * (∫ w : ℝ × (Fin 1 → ℝ), |ρ w|) ^ 4 * (Real.sqrt T + 1) * T ^ (3 / 4 : ℝ) *
        |r| ^ (1 / 2 : ℝ) := by
  intro h
  let L : ℝ := (∫ w : ℝ × (Fin 1 → ℝ), |ρ w|) ^ 2
  have hL_nn : 0 ≤ L := sq_nonneg _
  obtain ⟨B, hB_nn, hB⟩ := abs_rectPairCov_le_const hρ ε ht ht
  have hprod_int : Integrable (fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
      (pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) -
        pairCov ρ ε t h (gluedWienerPath p.1) (gluedWienerPath p.2)) ^ 2) kpzBM2Measure :=
    Integrable.of_bound
      (((((continuous_rectPairCov hρ ε t t 0).sub
        (continuous_rectPairCov hρ ε t t h)).pow 2).measurable.comp
        ((measurable_gluedWienerPath.comp measurable_fst).prodMk
          (measurable_gluedWienerPath.comp measurable_snd))).aestronglyMeasurable)
      ((2 * B) ^ 2) (.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        have h1 := hB 0 (gluedWienerPath p.1) (gluedWienerPath p.2)
        have h2 := hB h (gluedWienerPath p.1) (gluedWienerPath p.2)
        simp only [pairCov_apply]
        exact (abs_sub _ _).trans (by linarith))
  rw [kpzBM2Measure_def] at hprod_int ⊢
  rw [integral_prod_symm _ hprod_int]
  have hinner : ∀ om₂ : ℕ → C(unitInterval, ℝ),
      ∫ om₁, (pairCov ρ ε t 0 (gluedWienerPath om₁) (gluedWienerPath om₂) -
          pairCov ρ ε t h (gluedWienerPath om₁) (gluedWienerPath om₂)) ^ 2 ∂stdWienerInfinitePi ≤
        128 * L ^ 2 * (Real.sqrt T + 1) * T ^ (3 / 4 : ℝ) * |r| ^ (1 / 2 : ℝ) := fun om₂ ↦ by
    let γ₂ : C(ℝ≥0, ℝ) := gluedWienerPath om₂
    have hcov_c := continuous_torusPeriodizedKernel_of_continuous (mollCov_continuous hρ)
      (mollCov_hasCompactSupport hρ) ε
    obtain ⟨C_k, _, hC_k⟩ := exists_bound_torusPeriodizedKernel (mollCov_continuous hρ)
      (mollCov_hasCompactSupport hρ) ε
    let f : ℝ × UnitAddTorus (Fin 1) → ℝ := fun uz ↦
      ∫ v in Ioc (0 : ℝ) t, torusPeriodizedKernel 1 (mollCov ρ) ε
        (uz.1 - v, uz.2 - torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ₂ v.toNNReal)
    have hf_c : Continuous f :=
      continuous_of_dominated (bound := fun _ ↦ C_k)
        (fun uz ↦ (hcov_c.comp ((continuous_const.sub continuous_id).prodMk
          (continuous_const.sub ((isOpenQuotientMap_torusQuotient 1).continuous.comp
            (continuous_pi fun _ ↦ continuous_const.mul
              (γ₂.continuous.comp continuous_real_toNNReal)))))).aestronglyMeasurable)
        (fun _ ↦ .of_forall fun _ ↦ hC_k _)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (.of_forall fun v ↦ hcov_c.comp ((continuous_fst.sub continuous_const).prodMk
          (continuous_snd.sub continuous_const)))
    have hf_L1 : ∀ u : ℝ, ∫ z : UnitAddTorus (Fin 1), |f (u, z)| ≤ L := fun u ↦ by
      have hpt_abs : ∀ z : UnitAddTorus (Fin 1), |f (u, z)| ≤
          ∫ v in Ioc (0 : ℝ) t, |torusPeriodizedKernel 1 (mollCov ρ) ε
            (u - v, (0 : UnitAddTorus (Fin 1)) + z -
              torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ₂ v.toNNReal)| := fun z ↦ by
        dsimp only [f]
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ by rw [Real.norm_eq_abs, zero_add]
      have hdom_c : Continuous fun z : UnitAddTorus (Fin 1) ↦
          ∫ v in Ioc (0 : ℝ) t, |torusPeriodizedKernel 1 (mollCov ρ) ε
            (u - v, (0 : UnitAddTorus (Fin 1)) + z -
              torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ₂ v.toNNReal)| :=
        continuous_of_dominated (bound := fun _ ↦ C_k)
          (fun z ↦ (hcov_c.comp ((continuous_const.sub continuous_id).prodMk
            (continuous_const.sub ((isOpenQuotientMap_torusQuotient 1).continuous.comp
              (continuous_pi fun _ ↦ continuous_const.mul
                (γ₂.continuous.comp continuous_real_toNNReal)))))).abs.aestronglyMeasurable)
          (fun _ ↦ .of_forall fun _ ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hC_k _)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (.of_forall fun v ↦ (hcov_c.comp (continuous_const.prodMk
            ((continuous_const.add continuous_id).sub continuous_const))).abs)
      exact (integral_mono
        ((hf_c.comp (continuous_const.prodMk continuous_id)).abs.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (hdom_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        hpt_abs).trans (integral_torus_abs_slice_le hρ hε t 0 γ₂ u)
    have hpt_eq : ∀ om₁,
        pairCov ρ ε t 0 (gluedWienerPath om₁) γ₂ - pairCov ρ ε t h (gluedWienerPath om₁) γ₂ =
          ∫ u in Ioc (0 : ℝ) t, (f (u, torusBM 0 u om₁) - f (u, torusBM 0 u om₁ + h)) :=
      fun om₁ ↦ by
        have h1 : pairCov ρ ε t 0 (gluedWienerPath om₁) γ₂ =
            ∫ u in Ioc (0 : ℝ) t, f (u, torusBM 0 u om₁) := by
          rw [pairCov_apply, rectPairCov_apply]
          refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦
            setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
          congr 2
          rw [zero_add, torusBM_apply, zero_add, gluedWienerPath_apply]
          ext i; simp only [torusQuotient_apply, Pi.sub_apply]
          have : Real.sqrt 2 * (gluedWienerProcess u.toNNReal om₁ - γ₂ v.toNNReal) =
              Real.sqrt 2 * gluedWienerProcess u.toNNReal om₁ - Real.sqrt 2 * γ₂ v.toNNReal := by
            ring
          rw [this, QuotientAddGroup.mk_sub]
        have h2 : pairCov ρ ε t h (gluedWienerPath om₁) γ₂ =
            ∫ u in Ioc (0 : ℝ) t, f (u, torusBM 0 u om₁ + h) := by
          rw [pairCov_apply, rectPairCov_apply]
          refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦
            setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
          congr 2
          rw [torusBM_apply, zero_add, gluedWienerPath_apply]
          ext i; simp only [torusQuotient_apply, Pi.add_apply, Pi.sub_apply]
          have : Real.sqrt 2 * (gluedWienerProcess u.toNNReal om₁ - γ₂ v.toNNReal) =
              Real.sqrt 2 * gluedWienerProcess u.toNNReal om₁ - Real.sqrt 2 * γ₂ v.toNNReal := by
            ring
          rw [this, QuotientAddGroup.mk_sub]; abel
        have hf1_c : Continuous fun u : ℝ ↦ f (u, torusBM 0 u om₁) :=
          hf_c.comp (continuous_id.prodMk (continuous_torusBM 0 om₁))
        have hf2_c : Continuous fun u : ℝ ↦ f (u, torusBM 0 u om₁ + h) :=
          hf_c.comp (continuous_id.prodMk ((continuous_torusBM 0 om₁).add continuous_const))
        rw [h1, h2, ← integral_sub hf1_c.integrableOn_Ioc hf2_c.integrableOn_Ioc]
    dsimp only [γ₂] at hpt_eq
    simp_rw [hpt_eq]
    exact integral_torusBM_shift_sub_sq_le hT hL_nn hf_c hf_L1 ht htT r
  refine (integral_mono hprod_int.integral_prod_right (integrable_const _) hinner).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]
  dsimp only [L]; ring

end PairCovariance

end ProbabilityTheory.KpzColeHopf
