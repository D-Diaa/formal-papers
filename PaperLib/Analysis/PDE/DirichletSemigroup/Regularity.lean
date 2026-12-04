module

public import PaperLib.Analysis.PDE.DirichletSemigroup.MildLocalization

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.HeatEquation
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Holder

/-!
# $C_0(\overline{\Omega})$ Continuity and Interior $C^{1,2}$ Classical Regularity for Mild Solutions

Proves $C_0(\overline{\Omega})$ continuity and interior $C^{1,2}$ classical regularity
(`thm:dirichlet-c0-regularity`): any trajectory
$U \in C([0, T]; L^1(\Omega))$ on a bounded $C^{2,\alpha}$ domain $\Omega \subset \mathbb{R}^n$
($n \ge 1$, $0 < \alpha < 1$) that is essentially bounded on every positive-time strip
$[t_0, T] \times \Omega$ ($0 < t_0 < T$) and solves the semilinear $L^1(\Omega)$ mild Duhamel
equation
$$U(t) = S_{\Omega,1}(t) u_0 + \int_0^t S_{\Omega,1}(t - s) F(U(s)) \, ds \qquad (t \in (0, T])$$
with locally Lipschitz nonlinearity $F : \mathbb{R} \to \mathbb{R}$ and
$F \circ U \in L^1((0, T); L^1(\Omega))$ admits a representative $u$ that:
1. represents $U(t)$ almost everywhere on $\Omega$ for every $t \in [0, T]$;
2. lies in $C((0, T]; C_0(\overline{\Omega}))$, is jointly continuous on
   $(0, T] \times \overline{\Omega}$, and vanishes identically on $(0, T] \times \partial\Omega$
   and $(0, T] \times \Omega^c$;
3. is a classical $C^{1,2}$ solution of $\partial_t u - \Delta u = F(u)$ on $(0, T) \times \Omega$.

## Proof architecture

1. **Global $C_0(\overline{\Omega})$ representative**: Modifying the $L^1$ forcing at the single
   measure-zero endpoint $s = T$ and applying `exists_dirichletC0_duhamel_representative` yields a
   unique trajectory $u_{C_0} \in C((0, T]; \mathrm{DirichletC0Space}(\Omega))$ representing $U$.
2. **Restarted $L^1$ mild equation and $L^2$ lift**: The $L^1(\Omega)$ semigroup law restarts the
   mild equation at any $t_0 \in (0, T)$, and injectivity of
   $L^2(\Omega) \hookrightarrow L^1(\Omega)$ lifts the restarted equation on $[t_0, T_1] \subset
   (0, T)$ to $L^2(\Omega)$ with continuous bounded forcing $G_2(r) = F \circ u(r)$.
3. **Two-cutoff interior Schauder bootstrap**: At any interior point $(t_*, x_*) \in (0, T) \times
   \Omega$, applying `cutoff_dirichletMild_identity` with a first smooth cutoff $\eta \in
   C_c^\infty(\Omega)$ ($\eta \equiv 1$ near $\overline{B(x_*, r)}$) decomposes $\eta u$ into a
   bounded whole-space mild heat expression plus a smooth harmonic commutator potential, yielding a
   uniform spatial Lipschitz bound on $[t_1, T_1] \times B(x_*, r/2)$. A second smooth cutoff
   $\chi \in C_c^\infty(B(x_*, 3r/8))$ ($\chi \equiv 1$ near $x_*$) turns $\chi F(u)$ into a
   globally spatially Lipschitz forcing on $\mathbb{R}^n$, so whole-space Cauchy and Duhamel
   potential regularity together with `cutoffCommutatorPotential_isClassical_harmonic` yield
   classical $C^{1,2}$ regularity and $\partial_t u - \Delta u = F(u)$ at $(t_*, x_*)$.

## Main declarations

* `TauCeti.PDE.exists_classical_of_dirichletSemigroupL1_mild`: $C_0(\overline{\Omega})$ continuity
  and interior $C^{1,2}$ classical regularity (`thm:dirichlet-c0-regularity`) under
  `LocallyLipschitz F`.
* `TauCeti.PDE.exists_classical_of_dirichletSemigroupL1_mild_of_lipschitzOn`: companion formulation
  accepting explicit Lipschitz constants on bounded intervals $[-M, M]$.
-/

public section
noncomputable section
namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian _root_.MeasureTheory Metric Module NormedSpace Real Set
  TopologicalSpace TauCeti.Semigroups
open scoped BoundedContinuousFunction ContDiff Convolution Distributions ENNReal Gradient
  InnerProductSpace Interval Laplacian NNReal Real Topology

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma extendZero_continuous_uncurry_reg {S : Set E} {A : Set ℝ}
    {v : ℝ → DirichletC0Space S} (hv : ContinuousOn v A) :
    ContinuousOn (fun p : ℝ × E ↦ (v p.1).extendZero p.2) (A ×ˢ Set.univ) := by
  rw [Metric.continuousOn_iff]; rintro ⟨t₀, x₀⟩ ⟨ht₀, -⟩ ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_v⟩ := Metric.continuousOn_iff.mp hv t₀ ht₀ (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hδ₂_x⟩ := Metric.continuousAt_iff.mp
    ((v t₀).continuous_extendZero.continuousAt (x := x₀)) (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  rintro ⟨t, x⟩ ⟨ht, -⟩ hdist
  have hdt : dist t t₀ < δ₁ := (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have hdx : dist x x₀ < δ₂ := (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  have hv_lt : ‖v t - v t₀‖ < ε / 2 := by simpa [dist_eq_norm] using hδ₁_v t ht hdt
  have hx_lt : |(v t₀).extendZero x - (v t₀).extendZero x₀| < ε / 2 := by
    simpa [Real.dist_eq] using hδ₂_x hdx
  have hsub : |(v t).extendZero x - (v t₀).extendZero x| ≤ ‖v t - v t₀‖ := by
    by_cases hx : x ∈ closure S
    · rw [(v t).extendZero_of_mem_closure hx, (v t₀).extendZero_of_mem_closure hx,
        ← DirichletC0Space.sub_apply]
      exact (v t - v t₀).abs_apply_le ⟨x, hx⟩
    · rw [(v t).extendZero_of_notMem_closure hx, (v t₀).extendZero_of_notMem_closure hx,
        sub_self, abs_zero]
      exact norm_nonneg _
  rw [Real.dist_eq]
  exact (abs_sub_le _ ((v t₀).extendZero x) _).trans_lt
    ((add_lt_add (hsub.trans_lt hv_lt) hx_lt).trans_eq (add_halves ε))

private lemma lpTwoToOne_injective_reg {Ω : Set E} (hΩ : Bornology.IsBounded Ω) :
    Function.Injective (lpTwoToOne hΩ) := fun f g hfg ↦ by
  refine Lp.ext ?_
  have h1 : (lpTwoToOne hΩ f : E → ℝ) =ᵐ[volume.restrict Ω] (f : E → ℝ) := coeFn_lpTwoToOne hΩ f
  have h2 : (lpTwoToOne hΩ g : E → ℝ) =ᵐ[volume.restrict Ω] (g : E → ℝ) := coeFn_lpTwoToOne hΩ g
  rw [hfg] at h1
  exact h1.symm.trans h2

private lemma lpTwoToOne_dirichletSemigroupL2_reg {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) (τ : ℝ≥0) (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    lpTwoToOne hΩ (dirichletSemigroupL2 Ω τ f) = dirichletSemigroupL1 hΩ τ (lpTwoToOne hΩ f) := by
  have hf2 : MemLp (lpTwoToOne hΩ f : E → ℝ) 2 (volume.restrict (Ω : Set E)) :=
    (Lp.memLp f).ae_eq (coeFn_lpTwoToOne hΩ f).symm
  have h1 := dirichletSemigroupL1_apply_of_memLp_two hΩ τ (lpTwoToOne hΩ f) hf2
  rw [Lp.ext (hf2.coeFn_toLp.trans (coeFn_lpTwoToOne hΩ f))] at h1
  exact Lp.ext ((coeFn_lpTwoToOne hΩ _).trans h1.symm)

private lemma norm_L2_le_of_ae_bound_reg {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {f : Lp ℝ 2 (volume.restrict Ω)} {g : E → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hfg : (f : E → ℝ) =ᵐ[volume.restrict Ω] g) (hbdd : ∀ᵐ x ∂volume.restrict Ω, |g x| ≤ M) :
    ‖f‖ ≤ (volume Ω).toReal ^ (2 : ℝ≥0∞).toReal⁻¹ * M := by
  rw [Lp.norm_def, eLpNorm_congr_ae hfg]
  have h1 := eLpNorm_le_of_ae_bound (p := 2) (C := M) ((Lp.aestronglyMeasurable f).congr hfg)
    (hbdd.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])
  have hfin : (volume.restrict Ω Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal M ≠
      (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top (by
      rw [Measure.restrict_apply_univ]
      exact ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        hΩ.measure_lt_top.ne) ENNReal.ofReal_ne_top
  have h2 := ENNReal.toReal_mono hfin h1
  rwa [ENNReal.toReal_mul, Measure.restrict_apply_univ, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hM] at h2

/-- Restarting the $L^1(\Omega)$ mild Duhamel equation at an intermediate positive time
`t₀ ∈ (0, T]`. -/
private lemma dirichletSemigroupL1_mild_restart {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) {T : ℝ} {u₀ : Lp ℝ 1 (volume.restrict (Ω : Set E))}
    {U G : ℝ → Lp ℝ 1 (volume.restrict (Ω : Set E))}
    (hG_int : IntegrableOn G (Ioo 0 T) volume)
    (hmild : ∀ t ∈ Ioc 0 T,
      U t = dirichletSemigroupL1 hΩ t.toNNReal u₀ +
        ∫ s in (0 : ℝ)..t, dirichletSemigroupL1 hΩ (t - s).toNNReal (G s))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Ioc 0 T) (ht₀t : t₀ ≤ t) (htT : t ≤ T) :
    U t = dirichletSemigroupL1 hΩ (t - t₀).toNNReal (U t₀) +
      ∫ s in t₀..t, dirichletSemigroupL1 hΩ (t - s).toNNReal (G s) := by
  let S₁ := dirichletSemigroupL1 hΩ
  let S₁s := S₁.toStronglyContinuousSemigroup
  have ht_mem : t ∈ Ioc 0 T := ⟨ht₀.1.trans_le ht₀t, htT⟩
  have horb_int : ∀ {a b τ : ℝ}, 0 ≤ a → a ≤ b → b ≤ τ → τ ≤ T →
      IntervalIntegrable (fun s ↦ S₁ (τ - s).toNNReal (G s)) volume a b :=
    fun {a b τ} ha hab hbτ hτT ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
      have hG_ab : IntegrableOn G (Ioo a b) volume :=
        hG_int.mono_set fun s hs ↦ ⟨ha.trans_lt hs.1, hs.2.trans_le (hbτ.trans hτT)⟩
      have hmeas : AEStronglyMeasurable (fun s ↦ S₁ (τ - s).toNNReal (G s))
          (volume.restrict (Ioo a b)) := by
        have hcomp : Continuous (fun p : ℝ × Lp ℝ 1 (volume.restrict (Ω : Set E)) ↦
            S₁s.realOperator (τ - p.1) p.2) :=
          continuousOn_univ.mp
            (S₁s.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_fst)
              continuousOn_snd)
        refine (hcomp.comp_aestronglyMeasurable
          (aestronglyMeasurable_id.prodMk hG_ab.aestronglyMeasurable)).congr
          (ae_of_all _ fun s ↦ ?_)
        dsimp only; rw [S₁s.realOperator_def]; rfl
      refine hG_ab.norm.mono' hmeas (ae_of_all _ fun s ↦ ?_)
      exact ((S₁ (τ - s).toNNReal).le_opNorm (G s)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (S₁.contracting _))
  have ht_add : t.toNNReal = (t - t₀).toNNReal + t₀.toNNReal := by
    ext; simp [ht_mem.1.le, ht₀.1.le, sub_nonneg.mpr ht₀t]
  have hhom : S₁ t.toNNReal u₀ = S₁ (t - t₀).toNNReal (S₁ t₀.toNNReal u₀) := by
    rw [ht_add, ← ContractionSemigroup.toStronglyContinuousSemigroup_apply, S₁s.map_add]; rfl
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (horb_int le_rfl ht₀.1.le ht₀t htT) (horb_int ht₀.1.le ht₀t le_rfl htT)
  have hcomm := (S₁ (t - t₀).toNNReal).intervalIntegral_comp_comm
    (horb_int le_rfl ht₀.1.le le_rfl ht₀.2)
  have hcongr : (∫ s in (0 : ℝ)..t₀, S₁ (t - t₀).toNNReal (S₁ (t₀ - s).toNNReal (G s))) =
      ∫ s in (0 : ℝ)..t₀, S₁ (t - s).toNNReal (G s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht₀.1.le] at hs
    have hnn : (t - s).toNNReal = (t - t₀).toNNReal + (t₀ - s).toNNReal := by
      ext; simp [sub_nonneg.mpr (hs.2.trans ht₀t), sub_nonneg.mpr ht₀t, sub_nonneg.mpr hs.2]
    change S₁s (t - t₀).toNNReal (S₁s (t₀ - s).toNNReal (G s)) = S₁s (t - s).toNNReal (G s)
    rw [hnn, S₁s.map_add]; rfl
  rw [hmild t ht_mem, ← hsplit, hhom, ← hcongr, hcomm, ← add_assoc, ← map_add, ← hmild t₀ ht₀]

/-- Rewrites `∫ s in t₁..t, heatCauchyPotential (f s) (t - s) x` as a shifted
`TauCeti.heatDuhamelPotential`. -/
private lemma integral_heatCauchyPotential_eq_heatDuhamelPotential_reg
    {f : ℝ → E → ℝ} {t₁ t : ℝ} (ht : t₁ ≤ t) (x : E) :
    (∫ s in t₁..t, TauCeti.heatCauchyPotential (f s) (t - s) x) =
      TauCeti.heatDuhamelPotential (fun τ y ↦ f (t₁ + τ) y) (t - t₁) x := by
  rw [TauCeti.heatDuhamelPotential_def]
  have hshift := intervalIntegral.integral_comp_add_left
    (f := fun s ↦ TauCeti.heatCauchyPotential (f s) (t - s) x) (a := 0) (b := t - t₁) t₁
  simp only [add_zero, add_sub_cancel] at hshift
  rw [← hshift]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le (sub_nonneg.mpr ht), ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  rw [show t - (t₁ + τ) = t - t₁ - τ by ring]
  exact TauCeti.heatCauchyPotential_eq_convolution (f (t₁ + τ)) (sub_pos.mpr hτ.2) x

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Local spatial Lipschitzness on `ball x₀ (r / 2)` plus a smooth cutoff supported in
`ball x₀ (3 * r / 8)` upgrades `y ↦ χ y * f y` to a globally Lipschitz (`HolderWith H 1`)
function on `E`. -/
private lemma holderWith_one_cutoff_mul_of_lipschitz_ball {x₀ : E} {r M_f L_f : ℝ} (hr : 0 < r)
    (hMf : 0 ≤ M_f) (hLf : 0 ≤ L_f) {χ : E → ℝ} {L_χ : ℝ≥0}
    (hχ_lip : LipschitzWith L_χ χ) (hχ_bd : ∀ y, |χ y| ≤ 1)
    (hχ_supp : tsupport χ ⊆ ball x₀ (3 * r / 8)) {f : E → ℝ}
    (hf_bd : ∀ y ∈ ball x₀ (r / 2), |f y| ≤ M_f)
    (hf_lip : ∀ y₁ ∈ ball x₀ (r / 2), ∀ y₂ ∈ ball x₀ (r / 2), |f y₁ - f y₂| ≤ L_f * ‖y₁ - y₂‖) :
    HolderWith ((L_χ : ℝ) * M_f + L_f + 8 * M_f / r).toNNReal 1 (fun y ↦ χ y * f y) := by
  set C_tot : ℝ := (L_χ : ℝ) * M_f + L_f + 8 * M_f / r
  have hC_nn : 0 ≤ C_tot := by positivity
  have hχ_zero : ∀ {y : E}, y ∉ ball x₀ (3 * r / 8) → χ y = 0 := fun {y} hy ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hy (hχ_supp h)
  have h38_12 : 3 * r / 8 < r / 2 := by linarith
  have hterm1_le : (L_χ : ℝ) * M_f + L_f ≤ C_tot := by
    have : 0 ≤ 8 * M_f / r := by positivity
    dsimp [C_tot]; linarith
  have hterm2_le : 8 * M_f / r ≤ C_tot := by
    have : 0 ≤ (L_χ : ℝ) * M_f + L_f := by positivity
    dsimp [C_tot]; linarith
  rw [holderWith_one]
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [Real.coe_toNNReal C_tot hC_nn, Real.dist_eq, dist_eq_norm]
  by_cases hy₁ : y₁ ∈ ball x₀ (r / 2)
  · by_cases hy₂ : y₂ ∈ ball x₀ (r / 2)
    · have hlip_χ : |χ y₁ - χ y₂| ≤ (L_χ : ℝ) * ‖y₁ - y₂‖ := by
        simpa [Real.dist_eq, dist_eq_norm] using hχ_lip.dist_le_mul y₁ y₂
      calc |χ y₁ * f y₁ - χ y₂ * f y₂|
          = |(χ y₁ - χ y₂) * f y₁ + χ y₂ * (f y₁ - f y₂)| := by ring_nf
        _ ≤ |(χ y₁ - χ y₂) * f y₁| + |χ y₂ * (f y₁ - f y₂)| := abs_add_le _ _
        _ = |χ y₁ - χ y₂| * |f y₁| + |χ y₂| * |f y₁ - f y₂| := by rw [abs_mul, abs_mul]
        _ ≤ ((L_χ : ℝ) * ‖y₁ - y₂‖) * M_f + 1 * (L_f * ‖y₁ - y₂‖) :=
            add_le_add (mul_le_mul hlip_χ (hf_bd y₁ hy₁) (abs_nonneg _)
              (mul_nonneg L_χ.coe_nonneg (norm_nonneg _)))
              (mul_le_mul (hχ_bd y₂) (hf_lip y₁ hy₁ y₂ hy₂) (abs_nonneg _) zero_le_one)
        _ = ((L_χ : ℝ) * M_f + L_f) * ‖y₁ - y₂‖ := by ring
        _ ≤ C_tot * ‖y₁ - y₂‖ := mul_le_mul_of_nonneg_right hterm1_le (norm_nonneg _)
    · have hχ₂ : χ y₂ = 0 := hχ_zero fun h ↦ hy₂ (ball_subset_ball h38_12.le h)
      rw [hχ₂, zero_mul, sub_zero, abs_mul]
      by_cases hy₁' : y₁ ∈ ball x₀ (3 * r / 8)
      · have hgap : r / 8 ≤ ‖y₁ - y₂‖ := by
          have hd1 : ‖y₁ - x₀‖ < 3 * r / 8 := by simpa [dist_eq_norm] using mem_ball.mp hy₁'
          have hd2 : r / 2 ≤ ‖y₂ - x₀‖ := not_lt.mp (by simpa [dist_eq_norm] using hy₂)
          have htri : ‖y₂ - x₀‖ ≤ ‖y₁ - y₂‖ + ‖y₁ - x₀‖ := by
            simpa only [norm_sub_rev y₁ y₂, sub_add_sub_cancel] using
              norm_add_le (y₂ - y₁) (y₁ - x₀)
          linarith
        have h1 : 1 ≤ (8 / r) * ‖y₁ - y₂‖ := by
          rw [div_mul_eq_mul_div, one_le_div hr]; linarith
        calc |χ y₁| * |f y₁| ≤ 1 * M_f :=
              mul_le_mul (hχ_bd y₁) (hf_bd y₁ hy₁) (abs_nonneg _) zero_le_one
          _ = M_f * 1 := by ring
          _ ≤ M_f * ((8 / r) * ‖y₁ - y₂‖) := mul_le_mul_of_nonneg_left h1 hMf
          _ = (8 * M_f / r) * ‖y₁ - y₂‖ := by ring
          _ ≤ C_tot * ‖y₁ - y₂‖ := mul_le_mul_of_nonneg_right hterm2_le (norm_nonneg _)
      · rw [hχ_zero hy₁', abs_zero, zero_mul]; positivity
  · have hχ₁ : χ y₁ = 0 := hχ_zero fun h ↦ hy₁ (ball_subset_ball h38_12.le h)
    rw [hχ₁, zero_mul, zero_sub, abs_neg, abs_mul]
    by_cases hy₂' : y₂ ∈ ball x₀ (3 * r / 8)
    · have hy₂ : y₂ ∈ ball x₀ (r / 2) := ball_subset_ball h38_12.le hy₂'
      have hgap : r / 8 ≤ ‖y₁ - y₂‖ := by
        have hd2 : ‖y₂ - x₀‖ < 3 * r / 8 := by simpa [dist_eq_norm] using mem_ball.mp hy₂'
        have hd1 : r / 2 ≤ ‖y₁ - x₀‖ := not_lt.mp (by simpa [dist_eq_norm] using hy₁)
        have htri : ‖y₁ - x₀‖ ≤ ‖y₁ - y₂‖ + ‖y₂ - x₀‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (y₁ - y₂) (y₂ - x₀)
        linarith
      have h1 : 1 ≤ (8 / r) * ‖y₁ - y₂‖ := by
        rw [div_mul_eq_mul_div, one_le_div hr]; linarith
      calc |χ y₂| * |f y₂| ≤ 1 * M_f :=
            mul_le_mul (hχ_bd y₂) (hf_bd y₂ hy₂) (abs_nonneg _) zero_le_one
        _ = M_f * 1 := by ring
        _ ≤ M_f * ((8 / r) * ‖y₁ - y₂‖) := mul_le_mul_of_nonneg_left h1 hMf
        _ = (8 * M_f / r) * ‖y₁ - y₂‖ := by ring
        _ ≤ C_tot * ‖y₁ - y₂‖ := mul_le_mul_of_nonneg_right hterm2_le (norm_nonneg _)
    · rw [hχ_zero hy₂', abs_zero, zero_mul]; positivity

/-- Lifting the restarted `L¹(Ω)` mild equation to `L²(Ω)` via injectivity of `lpTwoToOne`. -/
private lemma dirichletSemigroupL2_mild_of_lpTwoToOne {Ω : Opens E}
    (hΩb : Bornology.IsBounded (Ω : Set E)) {T a s : ℝ} (ha : a ∈ Ioc 0 T) (has : a ≤ s)
    (hsT : s ≤ T) {u₀ : Lp ℝ 1 (volume.restrict (Ω : Set E))}
    {U G' : ℝ → Lp ℝ 1 (volume.restrict (Ω : Set E))} (hG'_int : IntegrableOn G' (Ioo 0 T) volume)
    (hmild' : ∀ t ∈ Ioc 0 T,
      U t = dirichletSemigroupL1 hΩb t.toNNReal u₀ +
        ∫ r in (0 : ℝ)..t, dirichletSemigroupL1 hΩb (t - r).toNNReal (G' r))
    {w_a w_s : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hwa : lpTwoToOne hΩb w_a = U a) (hws : lpTwoToOne hΩb w_s = U s)
    {G₂ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))} (hG₂_cont : ContinuousOn G₂ (Icc a s))
    (hG₂_eq : ∀ r ∈ Icc a s, lpTwoToOne hΩb (G₂ r) = G' r) :
    w_s = dirichletSemigroupL2 Ω (s - a).toNNReal w_a +
      ∫ r in a..s, dirichletSemigroupL2 Ω (s - r).toNNReal (G₂ r) := by
  have hint_L2 : IntervalIntegrable
      (fun r ↦ dirichletSemigroupL2 Ω (s - r).toNNReal (G₂ r)) volume a s := by
    let S₂ := (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup
    have hc := S₂.continuousOn_realOperator_apply
      ((continuous_const (y := s)).sub continuous_id).continuousOn hG₂_cont
    exact (hc.congr fun r _ ↦ by rw [S₂.realOperator_def]; rfl).intervalIntegrable_of_Icc has
  refine lpTwoToOne_injective_reg hΩb ?_
  rw [hws, map_add, lpTwoToOne_dirichletSemigroupL2_reg hΩb (s - a).toNNReal w_a, hwa,
    ← (lpTwoToOne hΩb).intervalIntegral_comp_comm hint_L2]
  have hcongr : (∫ r in a..s, lpTwoToOne hΩb (dirichletSemigroupL2 Ω (s - r).toNNReal (G₂ r))) =
      ∫ r in a..s, dirichletSemigroupL1 hΩb (s - r).toNNReal (G' r) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le has] at hr
    rw [lpTwoToOne_dirichletSemigroupL2_reg hΩb (s - r).toNNReal (G₂ r), hG₂_eq r hr]
  rw [hcongr]
  exact dirichletSemigroupL1_mild_restart hΩb hG'_int hmild' ha has hsT

end Helpers

section ClassicalSemilinearRegularity

variable {n : ℕ}

/-- Opaque wrapper around `DirichletC0Space Ω` trajectories preventing kernel `whnf` from
unfolding the `[expose]` `Submodule` carrier of `DirichletC0Space` during proof checking. -/
private structure C0Trajectory (Ω : Set (EuclideanSpace ℝ (Fin n))) (A : Set ℝ) where
  /-- Underlying `DirichletC0Space Ω` trajectory. -/
  val : ℝ → DirichletC0Space Ω
  /-- Continuity of the trajectory on `A`. -/
  cont : ContinuousOn val A

/-- First cutoff bootstrap: on any bounded open set `Ω ⊆ ℝⁿ`, a continuous `C_0(Ω̄)` mild
solution on `[t₀, T₁]` with locally Lipschitz forcing is uniformly spatially Lipschitz on every
interior ball `B(x_*, r/2)` (`B̄(x_*, r) ⊆ Ω`) over `[t₁, T₁]` (`t₀ < t₁ ≤ T₁`). -/
private lemma exists_lip_ball_of_dirichletMild_L2 {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {t₀ t₁ T₁ : ℝ} (ht₀₁ : t₀ < t₁)
    (ht₁T₁ : t₁ ≤ T₁) {F : ℝ → ℝ} (hF : LocallyLipschitz F)
    (uc : C0Trajectory Ω (Icc t₀ T₁))
    {G₂ : ℝ → Lp ℝ 2 (volume.restrict Ω)} (hG₂_cont : ContinuousOn G₂ (Icc t₀ T₁))
    (hG₂_ae : ∀ r ∈ Icc t₀ T₁,
      (G₂ r : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
        fun y ↦ F ((uc.val r).extendZero y))
    (hmild_t₀ : ∀ s ∈ Icc t₀ T₁,
      dirichletC0ToL2 hΩb (uc.val s) =
        dirichletSemigroupL2 ⟨Ω, hΩo⟩ (s - t₀).toNNReal (dirichletC0ToL2 hΩb (uc.val t₀)) +
          ∫ r in t₀..s, dirichletSemigroupL2 ⟨Ω, hΩo⟩ (s - r).toNNReal (G₂ r))
    {xstar : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hcb_sub : closedBall xstar r ⊆ Ω) :
    ∃ L_u ≥ (0 : ℝ), ∀ s ∈ Icc t₁ T₁,
      ∀ y₁ ∈ ball xstar (r / 2), ∀ y₂ ∈ ball xstar (r / 2),
        |(uc.val s).extendZero y₁ - (uc.val s).extendZero y₂| ≤ L_u * ‖y₁ - y₂‖ := by
  let v_ext : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s y ↦ (uc.val s).extendZero y
  have ht₀T₁ : t₀ < T₁ := ht₀₁.trans_le ht₁T₁
  obtain ⟨M_u0, hM_u0⟩ := isCompact_Icc.exists_bound_of_continuousOn uc.cont
  set M_u : ℝ := max M_u0 0
  have hMu_nn : 0 ≤ M_u := le_max_right _ _
  have hv_bd : ∀ s ∈ Icc t₀ T₁, ∀ y, |v_ext s y| ≤ M_u := fun s hs y ↦
    ((uc.val s).abs_extendZero_le y).trans ((hM_u0 s hs).trans (le_max_left _ _))
  obtain ⟨K_F, hF_lip⟩ := hF.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (s := Icc (-M_u) M_u) isCompact_Icc
  set M_F : ℝ := |F 0| + (K_F : ℝ) * M_u
  have hMF_nn : 0 ≤ M_F := by positivity
  let g_raw : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s y ↦ F (v_ext s y)
  have hg_raw_bd : ∀ s ∈ Icc t₀ T₁, ∀ y, |g_raw s y| ≤ M_F := fun s hs y ↦ by
    have ha := hv_bd s hs y
    have hd : |F (v_ext s y) - F 0| ≤ (K_F : ℝ) * |v_ext s y| := by
      simpa [Real.dist_eq] using
        hF_lip.dist_le_mul (v_ext s y) (abs_le.mp ha) 0 ⟨by linarith, hMu_nn⟩
    dsimp only [g_raw, M_F]
    calc |F (v_ext s y)| = |(F (v_ext s y) - F 0) + F 0| := by ring_nf
      _ ≤ |F (v_ext s y) - F 0| + |F 0| := abs_add_le _ _
      _ ≤ (K_F : ℝ) * M_u + |F 0| :=
          add_le_add (hd.trans (mul_le_mul_of_nonneg_left ha K_F.coe_nonneg)) le_rfl
      _ = |F 0| + (K_F : ℝ) * M_u := add_comm _ _
  let cl : ℝ → ℝ := fun s ↦ max t₀ (min s T₁)
  have hcl_mem : ∀ s : ℝ, cl s ∈ Icc t₀ T₁ := fun s ↦
    ⟨le_max_left _ _, max_le ht₀T₁.le (min_le_right _ _)⟩
  have hcl_eq : ∀ {s : ℝ}, s ∈ Icc t₀ T₁ → cl s = s := fun hs ↦ by
    simp [cl, min_eq_left hs.2, max_eq_right hs.1]
  let v_cl : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s y ↦ (uc.val (cl s)).extendZero y
  have hv_cl_cont : Continuous (Function.uncurry v_cl) := by
    have hc : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (uc.val (cl p.1)).extendZero p.2)
        (Set.univ ×ˢ Set.univ) :=
      extendZero_continuous_uncurry_reg (A := Set.univ) (v := fun s ↦ uc.val (cl s))
        (uc.cont.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
          hcl_mem).continuousOn
    rw [Set.univ_prod_univ] at hc
    exact continuousOn_univ.mp hc
  have hv_cl_sm : StronglyMeasurable (Function.uncurry v_cl) := hv_cl_cont.stronglyMeasurable
  have hv_cl_eq : ∀ s ∈ Icc t₀ T₁, v_cl s = v_ext s := fun s hs ↦ by
    ext y; dsimp only [v_cl, v_ext]; rw [hcl_eq hs]
  let g_cl : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s y ↦ F (v_cl s y)
  have hg_cl_cont : Continuous (Function.uncurry g_cl) := hF.continuous.comp hv_cl_cont
  obtain ⟨η, hη, hη_rg, hη_one, hηc, hη_supp⟩ :=
    (isCompact_closedBall xstar r).exists_contDiff_cutoff hΩo hcb_sub
  let V : Set (EuclideanSpace ℝ (Fin n)) := interior (η ⁻¹' {1})
  have hbr_V : ball xstar r ⊆ V := ball_subset_closedBall.trans hη_one
  have hη_bd : ∀ y, |η y| ≤ 1 := fun y ↦ by
    have hm := hη_rg (mem_range_self y); exact abs_le.mpr ⟨by linarith [hm.1], hm.2⟩
  have hη_grad_V : ∀ z ∈ V, gradient η z = 0 := fun z hz ↦ by
    have hev : η =ᶠ[𝓝 z] (fun _ ↦ (1 : ℝ)) :=
      Filter.eventually_of_mem (isOpen_interior.mem_nhds hz) fun w hw ↦ interior_subset hw
    rw [_root_.gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]
  let m₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    heatMildExpr (fun y ↦ η y * v_ext t₀ y) (fun s y ↦ η y * g_cl s y) t₀
  have hm₁_id : ∀ s ∈ Icc t₀ T₁, ∀ y,
      η y * v_ext s y = m₁ s y + cutoffCommutatorPotential η v_cl t₀ s y := fun s hs y ↦ by
    have hid := cutoff_dirichletMild_identity hΩo hΩb hη hηc hη_supp uc.cont
      (fun τ hτ z _ ↦ hg_raw_bd τ hτ z) hG₂_cont hG₂_ae hmild_t₀ hs y
    have hm_eq : heatMildExpr (fun z ↦ η z * v_ext t₀ z) (fun τ z ↦ η z * g_raw τ z) t₀ s y =
        m₁ s y := by
      simp only [m₁, heatMildExpr_def]; congr 1
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hs.1] at hτ
      have hfn : (fun z ↦ η z * g_raw τ z) = (fun z ↦ η z * g_cl τ z) :=
        funext fun z ↦ by dsimp only [g_raw, g_cl]; rw [hv_cl_eq τ ⟨hτ.1, hτ.2.trans hs.2⟩]
      rw [hfn]
    have hcomm : cutoffCommutatorPotential η v_ext t₀ s y =
        cutoffCommutatorPotential η v_cl t₀ s y := by
      simp only [cutoffCommutatorPotential_def]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hs.1] at hτ; rw [hv_cl_eq τ ⟨hτ.1, hτ.2.trans hs.2⟩]
    rw [hid, hm_eq, hcomm]
  obtain ⟨C_m, hCm_pos, _, hm₁_reg⟩ :=
    exists_uniform_spatial_fderiv_and_parabolic_holder_of_heatMildExpr
      (E := EuclideanSpace ℝ (Fin n)) ht₀₁ ht₁T₁ hMu_nn hMF_nn
  have hm₁_c1 : ∀ s ∈ Icc t₁ T₁, ContDiff ℝ 1 (m₁ s) ∧ ∀ y, ‖fderiv ℝ (m₁ s) y‖ ≤ C_m := by
    have hf₁_sm : StronglyMeasurable (Function.uncurry fun s y ↦ η y * g_cl s y) :=
      ((hη.continuous.comp continuous_snd).mul hg_cl_cont).stronglyMeasurable
    exact (hm₁_reg (hη.continuous.mul (uc.val t₀).continuous_extendZero).stronglyMeasurable
      (fun y ↦ by
        rw [Pi.mul_apply, abs_mul]
        exact (mul_le_mul (hη_bd y) (hv_bd t₀ ⟨le_rfl, ht₀T₁.le⟩ y) (abs_nonneg _) zero_le_one
          ).trans_eq (one_mul _))
      hf₁_sm
      (fun s hs y ↦ by
        have hgs : g_cl s y = g_raw s y := by dsimp only [g_cl, g_raw]; rw [hv_cl_eq s hs]
        rw [hgs, abs_mul]
        exact (mul_le_mul (hη_bd y) (hg_raw_bd s hs y) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _))
      fun _ _ _ ↦ rfl).1
  have hPη_reg := cutoffCommutatorPotential_isClassical_harmonic ht₀T₁ isOpen_interior hη hηc
    hη_grad_V hv_cl_sm (M_v := M_u) fun s hs y _ ↦ by rw [hv_cl_eq s hs]; exact hv_bd s hs y
  obtain ⟨C_P, hCP_nn, hCP_bd⟩ := hPη_reg.2.2.1 xstar (hbr_V (mem_ball_self hr)) hr hbr_V
  refine ⟨C_m + C_P, add_nonneg hCm_pos.le hCP_nn, fun s hs y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have hs₀ : s ∈ Icc t₀ T₁ := ⟨ht₀₁.le.trans hs.1, hs.2⟩
  have hv_eq_sum : Set.EqOn (v_ext s)
      (fun y ↦ m₁ s y + cutoffCommutatorPotential η v_cl t₀ s y) (ball xstar (r / 2)) :=
    fun y hy ↦ by
      have hηy : η y = 1 := interior_subset (hbr_V (ball_subset_ball (half_lt_self hr).le hy))
      have hid := hm₁_id s hs₀ y; rwa [hηy, one_mul] at hid
  have hdiff_on : ∀ z ∈ ball xstar (r / 2), DifferentiableAt ℝ (v_ext s) z := fun z hz ↦ by
    have hzV : z ∈ V := hbr_V (ball_subset_ball (half_lt_self hr).le hz)
    have hd2 : DifferentiableAt ℝ (cutoffCommutatorPotential η v_cl t₀ s) z :=
      ((hPη_reg.2.1 s hs₀).contDiffAt (isOpen_interior.mem_nhds hzV)).differentiableAt (by norm_num)
    exact (((hm₁_c1 s hs).1.differentiable one_ne_zero z).add hd2).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hv_eq_sum)
  have hfderiv_le : ∀ z ∈ ball xstar (r / 2), ‖fderiv ℝ (v_ext s) z‖ ≤ C_m + C_P := fun z hz ↦ by
    have hzV : z ∈ V := hbr_V (ball_subset_ball (half_lt_self hr).le hz)
    have hev : v_ext s =ᶠ[𝓝 z] fun y ↦ m₁ s y + cutoffCommutatorPotential η v_cl t₀ s y :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hv_eq_sum
    have hd1 := (hm₁_c1 s hs).1.differentiable one_ne_zero z
    have hd2 : DifferentiableAt ℝ (cutoffCommutatorPotential η v_cl t₀ s) z :=
      ((hPη_reg.2.1 s hs₀).contDiffAt (isOpen_interior.mem_nhds hzV)).differentiableAt (by norm_num)
    rw [hev.fderiv_eq, fderiv_fun_add hd1 hd2]
    exact (norm_add_le _ _).trans (add_le_add ((hm₁_c1 s hs).2 z) (hCP_bd s hs₀ z hz).1)
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le hdiff_on hfderiv_le
    (convex_ball xstar (r / 2)) hy₂ hy₁

/-- Interior two-cutoff Schauder bootstrap: if a continuous `C_0(Ω̄)` trajectory `uc` solves the
`L²(Ω)` mild equation on `[t₀, T₁]` with forcing `F ∘ uc.extendZero` (for locally Lipschitz `F`),
then `u(s, y) := (uc.val s).extendZero y` is classically `C^{1,2}` and solves `∂_t u - Δ u = F(u)`
at any interior point `(tstar, xstar) ∈ (t₀, T₁) × Ω`. -/
private lemma interior_classical_of_dirichletMild_L2 {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {t₀ T₁ : ℝ}
    {F : ℝ → ℝ} (hF : LocallyLipschitz F) (uc : C0Trajectory Ω (Icc t₀ T₁))
    {G₂ : ℝ → Lp ℝ 2 (volume.restrict Ω)} (hG₂_cont : ContinuousOn G₂ (Icc t₀ T₁))
    (hG₂_ae : ∀ r ∈ Icc t₀ T₁,
      (G₂ r : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
        fun y ↦ F ((uc.val r).extendZero y))
    (hmild_L2 : ∀ {a : ℝ}, a ∈ Icc t₀ T₁ → ∀ s ∈ Icc a T₁,
      dirichletC0ToL2 hΩb (uc.val s) =
        dirichletSemigroupL2 ⟨Ω, hΩo⟩ (s - a).toNNReal (dirichletC0ToL2 hΩb (uc.val a)) +
          ∫ r in a..s, dirichletSemigroupL2 ⟨Ω, hΩo⟩ (s - r).toNNReal (G₂ r))
    {tstar : ℝ} (htstar : tstar ∈ Ioo t₀ T₁) {xstar : EuclideanSpace ℝ (Fin n)}
    (hxstar : xstar ∈ Ω) :
    DifferentiableAt ℝ (fun s ↦ (uc.val s).extendZero xstar) tstar ∧
    ContDiffAt ℝ 2 ((uc.val tstar).extendZero) xstar ∧
    deriv (fun s ↦ (uc.val s).extendZero xstar) tstar -
      Laplacian.laplacian ((uc.val tstar).extendZero) xstar =
      F ((uc.val tstar).extendZero xstar) := by
  let v_ext : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s y ↦ (uc.val s).extendZero y
  set t₁ : ℝ := (t₀ + tstar) / 2
  have ht₀₁ : t₀ < t₁ := by dsimp [t₁]; linarith [htstar.1]
  have ht₁s : t₁ < tstar := by dsimp [t₁]; linarith [htstar.1]
  have htsT₁ : tstar < T₁ := htstar.2
  have ht₀T₁ : t₀ < T₁ := ht₀₁.trans (ht₁s.trans htsT₁)
  obtain ⟨M_u0, hM_u0⟩ := isCompact_Icc.exists_bound_of_continuousOn uc.cont
  set M_u : ℝ := max M_u0 0
  have hMu_nn : 0 ≤ M_u := le_max_right _ _
  have hv_bd : ∀ s ∈ Icc t₀ T₁, ∀ y, |v_ext s y| ≤ M_u := fun s hs y ↦
    ((uc.val s).abs_extendZero_le y).trans ((hM_u0 s hs).trans (le_max_left _ _))
  obtain ⟨K_F, hF_lip⟩ := hF.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (s := Icc (-M_u) M_u) isCompact_Icc
  set M_F : ℝ := |F 0| + (K_F : ℝ) * M_u
  have hMF_nn : 0 ≤ M_F := by positivity
  let g_raw : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s y ↦ F (v_ext s y)
  have hg_raw_bd : ∀ s ∈ Icc t₀ T₁, ∀ y, |g_raw s y| ≤ M_F := fun s hs y ↦ by
    have ha := hv_bd s hs y
    have hd : |F (v_ext s y) - F 0| ≤ (K_F : ℝ) * |v_ext s y| := by
      simpa [Real.dist_eq] using
        hF_lip.dist_le_mul (v_ext s y) (abs_le.mp ha) 0 ⟨by linarith, hMu_nn⟩
    dsimp only [g_raw, M_F]
    calc |F (v_ext s y)| = |(F (v_ext s y) - F 0) + F 0| := by ring_nf
      _ ≤ |F (v_ext s y) - F 0| + |F 0| := abs_add_le _ _
      _ ≤ (K_F : ℝ) * M_u + |F 0| :=
          add_le_add (hd.trans (mul_le_mul_of_nonneg_left ha K_F.coe_nonneg)) le_rfl
      _ = |F 0| + (K_F : ℝ) * M_u := add_comm _ _
  let cl : ℝ → ℝ := fun s ↦ max t₀ (min s T₁)
  have hcl_mem : ∀ s : ℝ, cl s ∈ Icc t₀ T₁ := fun s ↦
    ⟨le_max_left _ _, max_le ht₀T₁.le (min_le_right _ _)⟩
  have hcl_eq : ∀ {s : ℝ}, s ∈ Icc t₀ T₁ → cl s = s := fun hs ↦ by
    simp [cl, min_eq_left hs.2, max_eq_right hs.1]
  let v_cl : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s y ↦ (uc.val (cl s)).extendZero y
  have hv_cl_cont : Continuous (Function.uncurry v_cl) := by
    have hc : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (uc.val (cl p.1)).extendZero p.2)
        (Set.univ ×ˢ Set.univ) :=
      extendZero_continuous_uncurry_reg (A := Set.univ) (v := fun s ↦ uc.val (cl s))
        (uc.cont.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
          hcl_mem).continuousOn
    rw [Set.univ_prod_univ] at hc
    exact continuousOn_univ.mp hc
  have hv_cl_sm : StronglyMeasurable (Function.uncurry v_cl) := hv_cl_cont.stronglyMeasurable
  have hv_cl_eq : ∀ s ∈ Icc t₀ T₁, v_cl s = v_ext s := fun s hs ↦ by
    ext y; dsimp only [v_cl, v_ext]; rw [hcl_eq hs]
  let g_cl : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s y ↦ F (v_cl s y)
  have hg_cl_cont : Continuous (Function.uncurry g_cl) := hF.continuous.comp hv_cl_cont
  obtain ⟨r₀, hr₀, hbr₀⟩ := Metric.isOpen_iff.mp hΩo xstar hxstar
  set r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hcb_sub : closedBall xstar r ⊆ Ω := (closedBall_subset_ball (half_lt_self hr₀)).trans hbr₀
  obtain ⟨L_u, hLu_nn, hv_lip_ball⟩ := exists_lip_ball_of_dirichletMild_L2 hΩo hΩb ht₀₁
    (ht₁s.trans htsT₁).le hF uc hG₂_cont hG₂_ae (hmild_L2 ⟨le_rfl, ht₀T₁.le⟩) hr hcb_sub
  -- Second smooth cutoff `χ ∈ C_c^∞(ball xstar (3 * r / 8))` and classical Schauder step.
  obtain ⟨χ, hχ, hχ_rg, hχ_one, hχc, hχ_supp⟩ :=
    (isCompact_closedBall xstar (r / 4)).exists_contDiff_cutoff isOpen_ball
      (closedBall_subset_ball (by linarith : r / 4 < 3 * r / 8))
  let W : Set (EuclideanSpace ℝ (Fin n)) := interior (χ ⁻¹' {1})
  have hxstar_W : xstar ∈ W := hχ_one (mem_closedBall_self (by positivity))
  have hχ_bd : ∀ y, |χ y| ≤ 1 := fun y ↦ by
    have hm := hχ_rg (mem_range_self y); exact abs_le.mpr ⟨by linarith [hm.1], hm.2⟩
  have hχ_Ω : tsupport χ ⊆ Ω :=
    hχ_supp.trans ((ball_subset_ball (by linarith : 3 * r / 8 ≤ r)).trans
      (ball_subset_closedBall.trans hcb_sub))
  have hχ_grad_W : ∀ z ∈ W, gradient χ z = 0 := fun z hz ↦ by
    have hev : χ =ᶠ[𝓝 z] (fun _ ↦ (1 : ℝ)) :=
      Filter.eventually_of_mem (isOpen_interior.mem_nhds hz) fun w hw ↦ interior_subset hw
    rw [_root_.gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  obtain ⟨L_χ, hχ_lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hχc hχ1 one_ne_zero
  set L_g : ℝ := (K_F : ℝ) * L_u
  have hLg_nn : 0 ≤ L_g := mul_nonneg K_F.coe_nonneg hLu_nn
  set H_χg : ℝ≥0 := ((L_χ : ℝ) * M_F + L_g + 8 * M_F / r).toNNReal
  let f_loc : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun τ y ↦ χ y * g_cl (t₁ + τ) y
  set L_len : ℝ := T₁ - t₁
  have ht_sub : tstar - t₁ ∈ Ioo 0 L_len := ⟨sub_pos.mpr ht₁s, by dsimp [L_len]; linarith [htsT₁]⟩
  have hf_loc_cont : Continuous (Function.uncurry f_loc) :=
    (hχ.continuous.comp continuous_snd).mul
      (hg_cl_cont.comp ((continuous_const.add continuous_fst).prodMk continuous_snd))
  have hf_loc_sm : StronglyMeasurable (Function.uncurry f_loc) := hf_loc_cont.stronglyMeasurable
  have hf_loc_bd : ∀ᵐ τ ∂volume.restrict (Ioo 0 L_len), ∀ᵐ y, ‖f_loc τ y‖ ≤ M_F :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun τ hτ ↦ ae_of_all _ fun y ↦ by
      have hs₀ : t₁ + τ ∈ Icc t₀ T₁ :=
        ⟨ht₀₁.le.trans (by linarith [hτ.1]), by dsimp [L_len] at hτ; linarith [hτ.2]⟩
      have hgs : g_cl (t₁ + τ) y = g_raw (t₁ + τ) y := by
        dsimp only [g_cl, g_raw]; rw [hv_cl_eq (t₁ + τ) hs₀]
      change ‖χ y * g_cl (t₁ + τ) y‖ ≤ M_F
      rw [hgs, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hχ_bd y) (hg_raw_bd (t₁ + τ) hs₀ y)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hf_loc_hol : ∀ᵐ τ ∂volume.restrict (Ioo 0 L_len), HolderWith H_χg 1 (f_loc τ) :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun τ hτ ↦ by
      have hs : t₁ + τ ∈ Icc t₁ T₁ := ⟨by linarith [hτ.1], by dsimp [L_len] at hτ; linarith [hτ.2]⟩
      have hs₀ : t₁ + τ ∈ Icc t₀ T₁ := ⟨ht₀₁.le.trans hs.1, hs.2⟩
      have heq_f : f_loc τ = fun y ↦ χ y * g_raw (t₁ + τ) y := funext fun y ↦ by
        dsimp only [f_loc, g_cl, g_raw]; rw [hv_cl_eq (t₁ + τ) hs₀]
      rw [heq_f]
      exact holderWith_one_cutoff_mul_of_lipschitz_ball hr hMF_nn hLg_nn hχ_lip hχ_bd hχ_supp
        (fun y _ ↦ hg_raw_bd (t₁ + τ) hs₀ y) fun y₁ hy₁ y₂ hy₂ ↦ by
          have hFl : |F (v_ext (t₁ + τ) y₁) - F (v_ext (t₁ + τ) y₂)| ≤
              (K_F : ℝ) * |v_ext (t₁ + τ) y₁ - v_ext (t₁ + τ) y₂| := by
            simpa [Real.dist_eq] using hF_lip.dist_le_mul
              (v_ext (t₁ + τ) y₁) (abs_le.mp (hv_bd (t₁ + τ) hs₀ y₁))
              (v_ext (t₁ + τ) y₂) (abs_le.mp (hv_bd (t₁ + τ) hs₀ y₂))
          exact hFl.trans ((mul_le_mul_of_nonneg_left (hv_lip_ball (t₁ + τ) hs y₁ hy₁ y₂ hy₂)
            K_F.coe_nonneg).trans_eq (by dsimp [L_g]; ring)))
  let u₁_cut : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ χ y * v_ext t₁ y
  have hu₁_sm : StronglyMeasurable u₁_cut :=
    (hχ.continuous.mul (uc.val t₁).continuous_extendZero).stronglyMeasurable
  have hu₁_bd : ∀ᵐ y, ‖u₁_cut y‖ ≤ M_u := ae_of_all _ fun y ↦ by
    dsimp only [u₁_cut]; rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hχ_bd y) (hv_bd t₁ ⟨ht₀₁.le, (ht₁s.trans htsT₁).le⟩ y) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  let C_pot : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun s y ↦ TauCeti.heatCauchyPotential u₁_cut (s - t₁) y
  let D_pot : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun s y ↦ TauCeti.heatDuhamelPotential f_loc (s - t₁) y
  let P_χ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s y ↦ cutoffCommutatorPotential χ v_cl t₁ s y
  have hv_decomp : ∀ s ∈ Icc t₁ T₁, ∀ y ∈ W, v_ext s y = C_pot s y + D_pot s y + P_χ s y :=
    fun s hs y hyW ↦ by
      have hIcc1 : Icc t₁ T₁ ⊆ Icc t₀ T₁ := fun τ hτ ↦ ⟨ht₀₁.le.trans hτ.1, hτ.2⟩
      have hid : χ y * v_ext s y =
          heatMildExpr u₁_cut (fun τ z ↦ χ z * g_raw τ z) t₁ s y +
            cutoffCommutatorPotential χ v_ext t₁ s y :=
        cutoff_dirichletMild_identity hΩo hΩb hχ hχc hχ_Ω
          (uc.cont.mono hIcc1) (fun τ hτ z _ ↦ hg_raw_bd τ (hIcc1 hτ) z)
          (hG₂_cont.mono hIcc1) (fun τ hτ ↦ hG₂_ae τ (hIcc1 hτ))
          (hmild_L2 ⟨ht₀₁.le, (ht₁s.trans htsT₁).le⟩) hs y
      have hχy : χ y = 1 := interior_subset hyW
      have hcomm : cutoffCommutatorPotential χ v_ext t₁ s y =
          cutoffCommutatorPotential χ v_cl t₁ s y := by
        simp only [cutoffCommutatorPotential_def]
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le hs.1] at hτ; rw [hv_cl_eq τ ⟨ht₀₁.le.trans hτ.1, hτ.2.trans hs.2⟩]
      rw [hχy, one_mul, heatMildExpr_def,
        integral_heatCauchyPotential_eq_heatDuhamelPotential_reg hs.1 y, hcomm] at hid
      have hduh_eq : TauCeti.heatDuhamelPotential (fun τ z ↦ χ z * g_raw (t₁ + τ) z) (s - t₁) y =
          D_pot s y := by
        simp only [D_pot, TauCeti.heatDuhamelPotential_def]
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le (sub_nonneg.mpr hs.1)] at hτ
        have hτ₀ : t₁ + τ ∈ Icc t₀ T₁ :=
          ⟨ht₀₁.le.trans (by linarith [hτ.1]), by linarith [hτ.2, hs.2]⟩
        have hfn : (fun z ↦ χ z * g_raw (t₁ + τ) z) = f_loc τ := funext fun z ↦ by
          dsimp only [f_loc, g_raw, g_cl]; rw [hv_cl_eq (t₁ + τ) hτ₀]
        rw [hfn]
      rwa [hduh_eq] at hid
  have hcd_C : ContDiff ℝ 2 (C_pot tstar) := by
    change ContDiff ℝ 2 (TauCeti.heatCauchyPotential u₁_cut (tstar - t₁))
    rw [TauCeti.heatCauchyPotential_eq_convolution_fun u₁_cut ht_sub.1]
    exact (TauCeti.contDiff_heatKernel_convolution ht_sub.1 hu₁_bd).of_le (by simp)
  have hcd_D : ContDiff ℝ 2 (D_pot tstar) :=
    TauCeti.contDiff_heatDuhamelPotential_of_holderWith hf_loc_sm
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht_sub.2.le) hf_loc_bd)
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht_sub.2.le) hf_loc_hol)
      zero_lt_one ht_sub.1
  have hPχ_reg := cutoffCommutatorPotential_isClassical_harmonic (ht₁s.trans htsT₁) isOpen_interior
    hχ hχc hχ_grad_W hv_cl_sm (M_v := M_u) fun s hs y _ ↦ by
      have hs₀ : s ∈ Icc t₀ T₁ := ⟨ht₀₁.le.trans hs.1, hs.2⟩
      rw [hv_cl_eq s hs₀]; exact hv_bd s hs₀ y
  have hcd_P : ContDiffAt ℝ 2 (P_χ tstar) xstar :=
    ((hPχ_reg.2.1 tstar ⟨ht₁s.le, htsT₁.le⟩).contDiffAt
      (isOpen_interior.mem_nhds hxstar_W)).of_le (by norm_num)
  have hev_x : v_ext tstar =ᶠ[𝓝 xstar] (C_pot tstar + D_pot tstar + P_χ tstar) :=
    Filter.eventually_of_mem (isOpen_interior.mem_nhds hxstar_W)
      (hv_decomp tstar ⟨ht₁s.le, htsT₁.le⟩)
  have hcd_CD : ContDiffAt ℝ 2 (C_pot tstar + D_pot tstar) xstar :=
    ContDiffAt.add (f := C_pot tstar) (g := D_pot tstar) hcd_C.contDiffAt hcd_D.contDiffAt
  have hcd_u : ContDiffAt ℝ 2 (v_ext tstar) xstar :=
    (ContDiffAt.add (f := C_pot tstar + D_pot tstar) (g := P_χ tstar) hcd_CD
      hcd_P).congr_of_eventuallyEq hev_x
  have hlap_u : Laplacian.laplacian (v_ext tstar) xstar =
      Laplacian.laplacian (C_pot tstar) xstar + Laplacian.laplacian (D_pot tstar) xstar +
        Laplacian.laplacian (P_χ tstar) xstar := by
    rw [(laplacian_congr_nhds hev_x).self_of_nhds,
      ContDiffAt.laplacian_add (f₁ := C_pot tstar + D_pot tstar) (f₂ := P_χ tstar) hcd_CD hcd_P,
      ContDiffAt.laplacian_add (f₁ := C_pot tstar) (f₂ := D_pot tstar) hcd_C.contDiffAt
        hcd_D.contDiffAt]
  have hdt_C : HasDerivAt (fun s ↦ C_pot s xstar) (Laplacian.laplacian (C_pot tstar) xstar) tstar :=
    by simpa [C_pot, Function.comp_def] using
      (TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le hu₁_bd ht_sub.1 xstar).comp_sub_const
        tstar t₁
  have hf_loc_contAt : ContinuousAt (fun τ ↦ f_loc τ xstar) (tstar - t₁) :=
    (hf_loc_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hdt_D : HasDerivAt (fun s ↦ D_pot s xstar)
      (Laplacian.laplacian (D_pot tstar) xstar + f_loc (tstar - t₁) xstar) tstar := by
    simpa [D_pot, Function.comp_def] using
      (TauCeti.hasDerivAt_heatDuhamelPotential hf_loc_sm hf_loc_bd hf_loc_hol
        zero_lt_one (by norm_num : (1 : ℝ≥0) < 2) ht_sub hf_loc_contAt).comp_sub_const tstar t₁
  obtain ⟨hd_P, hderiv_P⟩ := hPχ_reg.2.2.2 tstar ⟨ht₁s, htsT₁⟩ xstar hxstar_W
  have hdt_P : HasDerivAt (fun s ↦ P_χ s xstar) (Laplacian.laplacian (P_χ tstar) xstar) tstar :=
    hderiv_P ▸ hd_P.hasDerivAt
  have hdt_u : HasDerivAt (fun s ↦ v_ext s xstar)
      (Laplacian.laplacian (C_pot tstar) xstar +
        (Laplacian.laplacian (D_pot tstar) xstar + f_loc (tstar - t₁) xstar) +
        Laplacian.laplacian (P_χ tstar) xstar) tstar :=
    ((hdt_C.add hdt_D).add hdt_P).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds ht₁s htsT₁) fun s hs ↦
        hv_decomp s hs xstar hxstar_W)
  have hf_val : f_loc (tstar - t₁) xstar = F (v_ext tstar xstar) := by
    have hts1 : t₁ + (tstar - t₁) = tstar := by ring
    have hχx : χ xstar = 1 := interior_subset hxstar_W
    dsimp only [f_loc, g_cl]
    rw [hts1, hχx, one_mul, hv_cl_eq tstar ⟨ht₀₁.le.trans ht₁s.le, htsT₁.le⟩]
  refine ⟨hdt_u.differentiableAt, hcd_u, ?_⟩
  rw [hdt_u.deriv, hlap_u, hf_val]; ring

/-- Constructing a continuous `L²(Ω)` trajectory `G₂(r) = F ∘ (uc.val r).extendZero` on
`[t₀, T₁]` when `F` is locally Lipschitz. -/
private lemma exists_G2_cont_of_locallyLipschitz {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {t₀ T₁ : ℝ}
    {F : ℝ → ℝ} (hF : LocallyLipschitz F) (uc : C0Trajectory Ω (Icc t₀ T₁)) :
    ∃ G₂ : ℝ → Lp ℝ 2 (volume.restrict Ω),
      ContinuousOn G₂ (Icc t₀ T₁) ∧
      (∀ r : ℝ,
        (G₂ r : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
          fun y ↦ F ((uc.val r).extendZero y)) := by
  have hF_bd_Icc : ∀ M ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ a, |a| ≤ M → |F a| ≤ B := fun M hM ↦ by
    obtain ⟨K, hK⟩ := hF.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (s := Icc (-M) M) isCompact_Icc
    refine ⟨|F 0| + (K : ℝ) * M, by positivity, fun a ha ↦ ?_⟩
    have hd : |F a - F 0| ≤ (K : ℝ) * |a| := by
      simpa [Real.dist_eq] using hK.dist_le_mul a (abs_le.mp ha) 0 ⟨by linarith, hM⟩
    calc |F a| = |(F a - F 0) + F 0| := by ring_nf
      _ ≤ |F a - F 0| + |F 0| := abs_add_le _ _
      _ ≤ (K : ℝ) * M + |F 0| := add_le_add (hd.trans (mul_le_mul_of_nonneg_left ha K.coe_nonneg))
          le_rfl
      _ = |F 0| + (K : ℝ) * M := add_comm _ _
  let g_raw : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s y ↦ F ((uc.val s).extendZero y)
  have hg_raw_cont : ContinuousOn (Function.uncurry g_raw) (Icc t₀ T₁ ×ˢ univ) :=
    hF.continuous.comp_continuousOn (extendZero_continuous_uncurry_reg uc.cont)
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  have hg_memLp2 : ∀ r : ℝ, MemLp (g_raw r) 2 (volume.restrict Ω) := fun r ↦ by
    obtain ⟨B_r, _, hB_r⟩ := hF_bd_Icc (max ‖uc.val r‖ 0) (le_max_right _ _)
    exact MemLp.of_bound
      ((hF.continuous.comp (uc.val r).continuous_extendZero).aestronglyMeasurable) B_r
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs]
        exact hB_r _ (((uc.val r).abs_extendZero_le y).trans (le_max_left _ _)))
  let G₂ : ℝ → Lp ℝ 2 (volume.restrict Ω) := fun r ↦ (hg_memLp2 r).toLp (g_raw r)
  have hG₂_ae : ∀ r : ℝ, (G₂ r : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] g_raw r :=
    fun r ↦ (hg_memLp2 r).coeFn_toLp
  refine ⟨G₂, ?_, hG₂_ae⟩
  have hunif := (isCompact_Icc.prod hΩb.isCompact_closure).uniformContinuousOn_of_continuous
    (hg_raw_cont.mono (Set.prod_mono le_rfl (Set.subset_univ _)))
  rw [Metric.continuousOn_iff]; intro s hs ε hε
  set Cvol : ℝ := (volume Ω).toReal ^ (2 : ℝ≥0∞).toReal⁻¹
  obtain ⟨δ, hδ, hδ_u⟩ := Metric.uniformContinuousOn_iff.mp hunif
    (ε / (Cvol + 1)) (by positivity)
  refine ⟨δ, hδ, fun r hr hrs ↦ ?_⟩
  rw [dist_eq_norm]
  have hae : ((G₂ r - G₂ s : Lp ℝ 2 (volume.restrict Ω)) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict Ω] fun y ↦ g_raw r y - g_raw s y := by
    filter_upwards [Lp.coeFn_sub (G₂ r) (G₂ s), hG₂_ae r, hG₂_ae s] with y h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  refine (norm_L2_le_of_ae_bound_reg hΩb (M := ε / (Cvol + 1)) (by positivity) hae
    ((ae_restrict_mem hΩo.measurableSet).mono fun y hyΩ ↦ ?_)).trans_lt ?_
  · have hd : dist (r, y) (s, y) < δ := by simpa [Prod.dist_eq] using hrs
    exact le_of_lt (by
      simpa [Real.dist_eq] using hδ_u (r, y) ⟨hr, subset_closure hyΩ⟩
        (s, y) ⟨hs, subset_closure hyΩ⟩ hd)
  · have hC : 0 ≤ Cvol := by positivity
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith

variable {hn : 0 < n} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- **$C_0(\overline{\Omega})$ continuity and interior $C^{1,2}$ classical regularity for bounded
semilinear Dirichlet mild solutions**.

Let $\Omega \subset \mathbb{R}^n$ ($n \ge 1$) be a bounded $C^{2,\alpha}$ domain ($0 < \alpha < 1$),
$T > 0$, $u_0 \in L^1(\Omega)$, and $F : \mathbb{R} \to \mathbb{R}$ locally Lipschitz. Suppose
$U : \mathbb{R} \to L^1(\Omega)$ satisfies $U(0) = u_0$, is essentially bounded on every
positive-time strip $[t_0, T] \times \Omega$ ($0 < t_0 < T$), and solves the $L^1(\Omega)$ mild
equation $U(t) = S_{\Omega,1}(t) u_0 + \int_0^t S_{\Omega,1}(t - s) G(s) \, ds$ for all
$t \in (0, T]$ with $G \in L^1((0, T); L^1(\Omega))$ and $G(s) = F \circ U(s)$ almost everywhere on
$\Omega$ for every $s \in (0, T)$. Then there exists
$u : \mathbb{R} \to \mathbb{R}^n \to \mathbb{R}$ (together with its
$C((0, T]; \mathrm{DirichletC0Space}(\Omega))$ trajectory $u_{C_0}$) such that:
1. $U(t) = u(t)$ almost everywhere on $\Omega$ for all $t \in [0, T]$, and
   $u(t) = (u_{C_0}(t))^{\mathrm{ext}}$ for all $t \in (0, T]$;
2. $u$ is jointly continuous on $(0, T] \times \overline{\Omega}$ and vanishes identically on
   $(0, T] \times \partial\Omega$ and $(0, T] \times \Omega^c$;
3. on $(0, T) \times \Omega$, $u$ is a classical $C^{1,2}$ solution of
   $\partial_t u - \Delta u = F(u)$. -/
theorem exists_classical_of_dirichletSemigroupL1_mild (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) {T : ℝ}
    (u₀ : Lp ℝ 1 (volume.restrict Ω)) {F : ℝ → ℝ} (hF : LocallyLipschitz F)
    {U G : ℝ → Lp ℝ 1 (volume.restrict Ω)} (hU₀ : U 0 = u₀)
    (hU_bdd : ∀ t₀ ∈ Ioo 0 T, ∃ M : ℝ, ∀ t ∈ Icc t₀ T,
      eLpNorm (U t : EuclideanSpace ℝ (Fin n) → ℝ) (∞ : ℝ≥0∞) (volume.restrict Ω) ≤
        ENNReal.ofReal M)
    (hG_int : IntegrableOn G (Ioo 0 T) volume)
    (hG_ae : ∀ s ∈ Ioo 0 T,
      (G s : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] fun x ↦ F (U s x))
    (hmild : ∀ t ∈ Ioc 0 T,
      U t = dirichletSemigroupL1 (Ω := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded t.toNNReal u₀ +
        ∫ s in (0 : ℝ)..t,
          dirichletSemigroupL1 (Ω := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded (t - s).toNNReal (G s)) :
    ∃ (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (u_c0 : ℝ → DirichletC0Space Ω),
      ContinuousOn u_c0 (Ioc 0 T) ∧
      (∀ t ∈ Ioc 0 T, u t = (u_c0 t).extendZero) ∧
      (∀ t ∈ Icc 0 T, (U t : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u t) ∧
      ContinuousOn (Function.uncurry u) (Ioc 0 T ×ˢ closure Ω) ∧
      (∀ t ∈ Ioc 0 T, ∀ x ∈ frontier Ω, u t x = 0) ∧
      (∀ t ∈ Ioc 0 T, ∀ x ∉ Ω, u t x = 0) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ u s x) t ∧
        ContDiffAt ℝ 2 (u t) x ∧
        deriv (fun s ↦ u s x) t - Laplacian.laplacian (u t) x = F (u t x)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ωo : Opens E := ⟨Ω, hΩ.isOpen⟩
  have hF_bd_Icc : ∀ M ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ a, |a| ≤ M → |F a| ≤ B := fun M hM ↦ by
    obtain ⟨K, hK⟩ := hF.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (s := Icc (-M) M) isCompact_Icc
    refine ⟨|F 0| + (K : ℝ) * M, by positivity, fun a ha ↦ ?_⟩
    have hd : |F a - F 0| ≤ (K : ℝ) * |a| := by
      simpa [Real.dist_eq] using hK.dist_le_mul a (abs_le.mp ha) 0 ⟨by linarith, hM⟩
    calc |F a| = |(F a - F 0) + F 0| := by ring_nf
      _ ≤ |F a - F 0| + |F 0| := abs_add_le _ _
      _ ≤ (K : ℝ) * M + |F 0| := add_le_add (hd.trans (mul_le_mul_of_nonneg_left ha K.coe_nonneg))
          le_rfl
      _ = |F 0| + (K : ℝ) * M := add_comm _ _
  -- Modify `G` at the single measure-zero endpoint `s = T` so `G'` is `L^∞`-bounded on `[t₀, T]`.
  let G' : ℝ → Lp ℝ 1 (volume.restrict Ω) := fun s ↦ if s ∈ Ioo 0 T then G s else 0
  have hG'_int : IntegrableOn G' (Ioo 0 T) volume :=
    hG_int.congr_fun (fun s hs ↦ by simp only [G', hs, ↓reduceIte]) measurableSet_Ioo
  have hG'_bdd : ∀ t₀ ∈ Ioo 0 T, ∃ M : ℝ, ∀ s ∈ Icc t₀ T,
      eLpNorm (G' s : E → ℝ) (∞ : ℝ≥0∞) (volume.restrict Ω) ≤ ENNReal.ofReal M := fun t₀ ht₀ ↦ by
    obtain ⟨M₀, hM₀⟩ := hU_bdd t₀ ht₀
    set M : ℝ := max M₀ 0
    obtain ⟨B, _, hB⟩ := hF_bd_Icc M (le_max_right _ _)
    refine ⟨B, fun s hs ↦ ?_⟩
    by_cases hs_in : s ∈ Ioo 0 T
    · simp only [G', hs_in, ↓reduceIte]
      rw [eLpNorm_congr_ae (hG_ae s hs_in)]
      have hU_le : eLpNormEssSup (U s : E → ℝ) (volume.restrict Ω) ≤ ENNReal.ofReal M := by
        rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable (U s))]
        exact (hM₀ s hs).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      have hae_U : ∀ᵐ x ∂volume.restrict Ω, |U s x| ≤ M := by
        filter_upwards [ae_le_eLpNormEssSup (f := (U s : E → ℝ)) (μ := volume.restrict Ω)] with x hx
        have h1 : ENNReal.ofReal |U s x| ≤ ENNReal.ofReal M := by
          rw [ENNReal.ofReal_eq_coe_nnreal (abs_nonneg _)]
          have h2 : (‖U s x‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal M := by
            simpa [eNorm_eq_nnNorm] using hx.trans hU_le
          exact (le_of_eq (congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by ext; simp [Real.norm_eq_abs]))).trans h2
        exact (ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)).mp h1
      rw [eLpNorm_exponent_top
        (hF.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (U s)))]
      exact eLpNormEssSup_le_of_ae_bound (hae_U.mono fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact hB (U s x) hx)
    · simp only [G', hs_in, ↓reduceIte]
      rw [eLpNorm_congr_ae (Lp.coeFn_zero ℝ 1 (volume.restrict Ω)), eLpNorm_zero]
      exact bot_le
  have hmild' : ∀ t ∈ Ioc 0 T,
      U t = dirichletSemigroupL1 (Ω := Ωo) hΩ.isBounded t.toNNReal u₀ +
        ∫ s in (0 : ℝ)..t,
          dirichletSemigroupL1 (Ω := Ωo) hΩ.isBounded (t - s).toNNReal (G' s) := fun t ht ↦ by
    rw [hmild t ht]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (show volume {s : ℝ | ¬s ≠ t} = 0 by simp)] with s hne hs
    rw [uIoc_of_le ht.1.le] at hs
    have hs_in : s ∈ Ioo 0 T := ⟨hs.1, (lt_of_le_of_ne hs.2 hne).trans_le ht.2⟩
    simp only [G', hs_in, ↓reduceIte]
  -- Extract the `C((0, T]; DirichletC0Space Ω)` representative `u_c0` and define `u`.
  obtain ⟨u_c0, hu_c0_cont, hu_c0_mild⟩ :=
    exists_dirichletC0_duhamel_representative hα hα1 hΩ u₀ hG'_int hG'_bdd
  have hu_c0_eq_U : ∀ t ∈ Ioc 0 T, dirichletC0ToL1 hΩ.isBounded (u_c0 t) = U t := fun t ht ↦
    (hu_c0_mild t ht).trans (hmild' t ht).symm
  let u : ℝ → E → ℝ := fun t x ↦
    if t = 0 then (u₀ : E → ℝ) x else if t ∈ Ioc 0 T then (u_c0 t).extendZero x else 0
  have hu_Ioc : ∀ t ∈ Ioc 0 T, u t = (u_c0 t).extendZero := fun t ht ↦ by
    ext x; simp only [u, ht.1.ne', ↓reduceIte, ht]
  have hu_ae : ∀ t ∈ Icc 0 T, (U t : E → ℝ) =ᵐ[volume.restrict Ω] u t := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hpos
    · simp only [u, ↓reduceIte, hU₀]; rfl
    · rw [hu_Ioc t ⟨hpos, ht.2⟩, ← hu_c0_eq_U t ⟨hpos, ht.2⟩]
      exact coeFn_dirichletC0ToL1 hΩ.isBounded (u_c0 t)
  have hu_cont : ContinuousOn (Function.uncurry u) (Ioc 0 T ×ˢ closure Ω) :=
    ((extendZero_continuous_uncurry_reg hu_c0_cont).mono
      (Set.prod_mono le_rfl (Set.subset_univ _))).congr fun p hp ↦ by
      simp [Function.uncurry, hu_Ioc p.1 hp.1]
  have hu_frontier : ∀ t ∈ Ioc 0 T, ∀ x ∈ frontier Ω, u t x = 0 := fun t ht x hx ↦ by
    rw [hu_Ioc t ht]; exact (u_c0 t).extendZero_of_notMem_interior hx.2
  have hu_compl : ∀ t ∈ Ioc 0 T, ∀ x ∉ Ω, u t x = 0 := fun t ht x hx ↦ by
    rw [hu_Ioc t ht]
    exact (u_c0 t).extendZero_of_notMem_interior fun hin ↦ hx (interior_subset hin)
  refine ⟨u, u_c0, hu_c0_cont, hu_Ioc, hu_ae, hu_cont, hu_frontier, hu_compl, ?_⟩
  -- Interior classical `C^{1,2}` regularity at `(tstar, xstar) ∈ (0, T) × Ω`.
  intro tstar htstar xstar hxstar
  set t₀ : ℝ := tstar / 2
  set T₁ : ℝ := (tstar + T) / 2
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; linarith [htstar.1]
  have ht₀s : t₀ < tstar := by dsimp [t₀]; linarith [htstar.1]
  have htsT₁ : tstar < T₁ := by dsimp [T₁]; linarith [htstar.2]
  have hT₁T : T₁ < T := by dsimp [T₁]; linarith [htstar.2]
  have hIcc_sub_Ioc : Icc t₀ T₁ ⊆ Ioc 0 T := fun s hs ↦ ⟨ht₀_pos.trans_le hs.1, hs.2.trans hT₁T.le⟩
  have hIcc_sub_Ioo : Icc t₀ T₁ ⊆ Ioo 0 T := fun s hs ↦ ⟨ht₀_pos.trans_le hs.1, hs.2.trans_lt hT₁T⟩
  let uc : C0Trajectory Ω (Icc t₀ T₁) := ⟨u_c0, hu_c0_cont.mono hIcc_sub_Ioc⟩
  obtain ⟨G₂, hG₂_cont, hG₂_ae⟩ := exists_G2_cont_of_locallyLipschitz hΩ.isOpen hΩ.isBounded hF uc
  have hG₂_to_G' : ∀ r ∈ Icc t₀ T₁, lpTwoToOne hΩ.isBounded (G₂ r) = G' r := fun r hr ↦ by
    have hr_oo : r ∈ Ioo 0 T := hIcc_sub_Ioo hr
    have hu_r : (U r : E → ℝ) =ᵐ[volume.restrict Ω] (uc.val r).extendZero :=
      (hu_ae r ⟨hr_oo.1.le, hr_oo.2.le⟩).trans
        (ae_of_all _ fun x ↦ congrFun (hu_Ioc r ⟨hr_oo.1, hr_oo.2.le⟩) x)
    refine Lp.ext ((coeFn_lpTwoToOne hΩ.isBounded (G₂ r)).trans ((hG₂_ae r).trans ?_))
    simp only [G', hr_oo, ↓reduceIte]
    filter_upwards [hG_ae r hr_oo, hu_r] with y h1 h2; rw [h1, h2]
  have hmild_L2 : ∀ {a : ℝ}, a ∈ Icc t₀ T₁ → ∀ s ∈ Icc a T₁,
      dirichletC0ToL2 hΩ.isBounded (uc.val s) =
        dirichletSemigroupL2 Ωo (s - a).toNNReal (dirichletC0ToL2 hΩ.isBounded (uc.val a)) +
          ∫ r in a..s, dirichletSemigroupL2 Ωo (s - r).toNNReal (G₂ r) :=
    fun {a} ha s hs ↦
      have hs_Icc : s ∈ Icc t₀ T₁ := ⟨ha.1.trans hs.1, hs.2⟩
      dirichletSemigroupL2_mild_of_lpTwoToOne (Ω := Ωo) hΩ.isBounded (hIcc_sub_Ioc ha) hs.1
        (hs.2.trans hT₁T.le) hG'_int hmild'
        ((lpTwoToOne_dirichletC0ToL2 hΩ.isBounded (uc.val a)).trans
          (hu_c0_eq_U a (hIcc_sub_Ioc ha)))
        ((lpTwoToOne_dirichletC0ToL2 hΩ.isBounded (uc.val s)).trans
          (hu_c0_eq_U s (hIcc_sub_Ioc hs_Icc)))
        (hG₂_cont.mono fun r (hr : r ∈ Icc a s) ↦ ⟨ha.1.trans hr.1, hr.2.trans hs.2⟩)
        (fun r hr ↦ hG₂_to_G' r ⟨ha.1.trans hr.1, hr.2.trans hs.2⟩)
  obtain ⟨hd, hcd, heq⟩ := interior_classical_of_dirichletMild_L2 hΩ.isOpen hΩ.isBounded hF
    uc hG₂_cont (fun r _ ↦ hG₂_ae r) hmild_L2 ⟨ht₀s, htsT₁⟩ hxstar
  have hev_t : (fun s ↦ u s xstar) =ᶠ[𝓝 tstar] (fun s ↦ (uc.val s).extendZero xstar) :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht₀s htsT₁) fun s hs ↦
      congrFun (hu_Ioc s (hIcc_sub_Ioc (Ioo_subset_Icc_self hs))) xstar
  have hts_eq : u tstar = (uc.val tstar).extendZero := hu_Ioc tstar ⟨htstar.1, htstar.2.le⟩
  refine ⟨hd.congr_of_eventuallyEq hev_t, hts_eq ▸ hcd, ?_⟩
  rw [hev_t.deriv_eq, hts_eq]; exact heq

/-- Companion formulation of `exists_classical_of_dirichletSemigroupL1_mild` accepting an explicit
Lipschitz bound on every symmetric bounded interval `[-M, M]`. -/
theorem exists_classical_of_dirichletSemigroupL1_mild_of_lipschitzOn (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) {T : ℝ}
    (u₀ : Lp ℝ 1 (volume.restrict Ω)) {F : ℝ → ℝ}
    (hF : ∀ M ≥ (0 : ℝ), ∃ L ≥ (0 : ℝ), ∀ a b : ℝ, |a| ≤ M → |b| ≤ M → |F a - F b| ≤ L * |a - b|)
    {U G : ℝ → Lp ℝ 1 (volume.restrict Ω)} (hU₀ : U 0 = u₀)
    (hU_bdd : ∀ t₀ ∈ Ioo 0 T, ∃ M : ℝ, ∀ t ∈ Icc t₀ T,
      eLpNorm (U t : EuclideanSpace ℝ (Fin n) → ℝ) (∞ : ℝ≥0∞) (volume.restrict Ω) ≤
        ENNReal.ofReal M)
    (hG_int : IntegrableOn G (Ioo 0 T) volume)
    (hG_ae : ∀ s ∈ Ioo 0 T,
      (G s : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] fun x ↦ F (U s x))
    (hmild : ∀ t ∈ Ioc 0 T,
      U t = dirichletSemigroupL1 (Ω := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded t.toNNReal u₀ +
        ∫ s in (0 : ℝ)..t,
          dirichletSemigroupL1 (Ω := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded (t - s).toNNReal (G s)) :
    ∃ (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (u_c0 : ℝ → DirichletC0Space Ω),
      ContinuousOn u_c0 (Ioc 0 T) ∧
      (∀ t ∈ Ioc 0 T, u t = (u_c0 t).extendZero) ∧
      (∀ t ∈ Icc 0 T, (U t : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u t) ∧
      ContinuousOn (Function.uncurry u) (Ioc 0 T ×ˢ closure Ω) ∧
      (∀ t ∈ Ioc 0 T, ∀ x ∈ frontier Ω, u t x = 0) ∧
      (∀ t ∈ Ioc 0 T, ∀ x ∉ Ω, u t x = 0) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ u s x) t ∧
        ContDiffAt ℝ 2 (u t) x ∧
        deriv (fun s ↦ u s x) t - Laplacian.laplacian (u t) x = F (u t x)) := by
  have hF_loc : LocallyLipschitz F := fun x ↦ by
    set M : ℝ := |x| + 1
    obtain ⟨L, hL_nn, hL⟩ := hF M (by positivity)
    refine ⟨L.toNNReal, Icc (-M) M, Icc_mem_nhds (by linarith [neg_abs_le x])
      (by linarith [le_abs_self x]), LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
    rw [Real.coe_toNNReal L hL_nn, Real.dist_eq, Real.dist_eq]
    exact hL a b (abs_le.mpr ha) (abs_le.mpr hb)
  exact exists_classical_of_dirichletSemigroupL1_mild hα hα1 hΩ u₀ hF_loc hU₀ hU_bdd hG_int
    hG_ae hmild

end ClassicalSemilinearRegularity
end TauCeti.PDE
end
