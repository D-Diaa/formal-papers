module

public import PaperLib.Probability.SingularSPDE.RoughLipschitz

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Classical RDE Existence and Lyons's Universal Limit Theorem

Combines Picard–Lindelöf global existence for classical $C^1$ controlled ODEs
$\mathrm{d}y = V(y)\,\mathrm{d}x$ with the uniform local Lipschitz estimate
`dist_smoothGeometricPRoughPath_rde_le` and completeness of `GeometricPRoughPath` to prove
Lyons's Universal Limit Theorem under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.exists_classical_rde_solution`: global $C^1$ existence of classical RDE
  solutions on $[a, b]$ for $V \in \mathrm{Lip}^\gamma(M)$ with $\gamma > p \ge 1$ and $C^1$
  drivers.
- `ProbabilityTheory.lyons_universal_limit_theorem_proof`: complete proof in Lean with standard
  axioms of Lyons's
  Universal Limit Theorem.
-/

@[expose] public section

open Filter Finset MeasureTheory Real
open scoped Topology NNReal

namespace ProbabilityTheory

section ClassicalRDEExistence

/-- Every $C^1$ driver $x : \mathbb{R} \to \mathbb{R}^d$ and $\mathrm{Lip}^\gamma(M)$ vector field
$V$ with $1 \le p < \gamma$ admit a global $C^1$ solution $y : \mathbb{R} \to \mathbb{R}^e$ of
$y'(t) = V(y(t))(x'(t))$ on $[a, b]$ with $y(a) = y_0$. -/
theorem exists_classical_rde_solution {d e : ℕ} {p γ M a b : ℝ} (hp : 1 ≤ p) (hγ : p < γ)
    (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)) (hV : IsLipGamma γ M V)
    (y₀ : Fin e → ℝ) (x : ℝ → Fin d → ℝ) (hx : ContDiff ℝ 1 x) :
    ∃ y : ℝ → Fin e → ℝ,
      ContDiff ℝ 1 y ∧ y a = y₀ ∧ ∀ t ∈ Set.Icc a b, deriv y t = V (y t) (deriv x t) := by
  by_cases hab : a ≤ b
  · obtain ⟨_, _, hord', hV'⟩ := isLipGamma_reduce_floor hp hγ hV
    have hN : 1 ≤ ⌊p⌋₊ := Nat.floor_pos.mpr hp
    have h1_le_ord : 1 ≤ lipGammaOrder (min γ ((⌊p⌋₊ : ℝ) + 1)) := by
      rw [hord']; exact hN
    have hM0 : 0 ≤ M := hV'.2.1
    have hV_cd : ContDiff ℝ (1 : ℕ) V :=
      hV'.2.2.1.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr h1_le_ord))
    have hV_bd : ∀ z : Fin e → ℝ, ‖V z‖ ≤ M := fun z ↦ by
      simpa only [norm_iteratedFDeriv_zero] using hV'.2.2.2.1 0 (Nat.zero_le _) z
    have hV_lip : ∀ z₁ z₂ : Fin e → ℝ, ‖V z₁ - V z₂‖ ≤ M * ‖z₁ - z₂‖ := fun z₁ z₂ ↦ by
      have hdiff : ∀ z ∈ (Set.univ : Set (Fin e → ℝ)), DifferentiableAt ℝ V z := fun z _ ↦
        hV_cd.differentiable (by norm_num) z
      have hfd : ∀ z ∈ (Set.univ : Set (Fin e → ℝ)), ‖fderiv ℝ V z‖ ≤ M := fun z _ ↦ by
        simpa only [norm_iteratedFDeriv_one] using hV'.2.2.2.1 1 h1_le_ord z
      simpa only [norm_sub_rev] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
        hdiff hfd (Set.mem_univ z₂) (Set.mem_univ z₁)
    have hx_deriv_cont : Continuous (deriv x) := hx.continuous_deriv le_rfl
    obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hx_deriv_cont.continuousOn (s := Set.Icc a b))
    set D₀ : ℝ := max 0 D
    have hD₀ : 0 ≤ D₀ := le_max_left 0 D
    have hdx_bd : ∀ t ∈ Set.Icc a b, ‖deriv x t‖ ≤ D₀ := fun t ht ↦
      (hD t ht).trans (le_max_right 0 D)
    let f : ℝ → (Fin e → ℝ) → (Fin e → ℝ) := fun t z ↦ V z (deriv x t)
    let Lnn : ℝ≥0 := ⟨M * D₀, mul_nonneg hM0 hD₀⟩
    let Rnn : ℝ≥0 := ⟨M * D₀ * (b - a) + 1, by
      have hba : 0 ≤ b - a := sub_nonneg.mpr hab
      positivity⟩
    have hf_pl : IsPicardLindelof f ⟨a, le_rfl, hab⟩ y₀ Rnn 0 Lnn Lnn :=
      { lipschitzOnWith := fun t ht ↦
          lipschitzOnWith_iff_norm_sub_le.mpr fun z₁ _ z₂ _ ↦ by
            have hsub : f t z₁ - f t z₂ = (V z₁ - V z₂) (deriv x t) := rfl
            rw [hsub]
            calc ‖(V z₁ - V z₂) (deriv x t)‖
                ≤ ‖V z₁ - V z₂‖ * ‖deriv x t‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ (M * ‖z₁ - z₂‖) * D₀ :=
                  mul_le_mul (hV_lip z₁ z₂) (hdx_bd t ht) (norm_nonneg _)
                    (mul_nonneg hM0 (norm_nonneg _))
              _ = (Lnn : ℝ) * ‖z₁ - z₂‖ := by
                  change M * ‖z₁ - z₂‖ * D₀ = (M * D₀) * ‖z₁ - z₂‖; ring
        continuousOn := fun z _ ↦ ((V z).continuous.comp hx_deriv_cont).continuousOn
        norm_le := fun t ht z _ ↦ by
          calc ‖V z (deriv x t)‖
              ≤ ‖V z‖ * ‖deriv x t‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ M * D₀ := mul_le_mul (hV_bd z) (hdx_bd t ht) (norm_nonneg _) hM0
        mul_max_le := by
          have hmax : max (b - a) (a - a) = b - a := max_eq_left (by linarith)
          change (M * D₀) * max (b - a) (a - a) ≤ (M * D₀ * (b - a) + 1) - 0
          rw [hmax]; linarith }
    obtain ⟨α, hαa, hα_deriv⟩ := hf_pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    have hα_cont : ContinuousOn α (Set.Icc a b) := fun t ht ↦
      (hα_deriv t ht).continuousWithinAt
    let g : ℝ → Fin e → ℝ := fun t ↦ V (α (Set.projIcc a b hab t)) (deriv x t)
    have hg_cont : Continuous g := by
      have hαp : Continuous (fun t : ℝ ↦ α (Set.projIcc a b hab t)) :=
        hα_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
          (fun t ↦ (Set.projIcc a b hab t).2)
      exact (hV_cd.continuous.comp hαp).clm_apply hx_deriv_cont
    let y : ℝ → Fin e → ℝ := fun t ↦ y₀ + ∫ τ in a..t, g τ
    have hy_hasDeriv : ∀ t : ℝ, HasDerivAt y (g t) t := fun t ↦ by
      have h1 := intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable a t)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t))
        hg_cont.continuousAt
      simpa only [y] using h1.const_add y₀
    have hy_deriv : deriv y = g := funext fun t ↦ (hy_hasDeriv t).deriv
    have hy_cd : ContDiff ℝ 1 y :=
      contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hy_hasDeriv t).differentiableAt, hy_deriv ▸ hg_cont⟩
    have hy_a : y a = y₀ := by simp [y]
    have hy_eq_α : ∀ t ∈ Set.Icc a b, y t = α t := fun t ht ↦ by
      have hftc : ∫ τ in a..t, g τ = α t - α a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
          (hα_cont.mono (Set.Icc_subset_Icc_right ht.2))
          (fun τ hτ ↦ by
            have hτ_mem : τ ∈ Set.Icc a b := ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
            have hg_eq : g τ = f τ (α τ) := by
              dsimp only [g, f]
              rw [Set.projIcc_of_mem hab hτ_mem]
            rw [hg_eq]
            exact (hα_deriv τ hτ_mem).hasDerivAt
              (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2)))
          (hg_cont.intervalIntegrable a t)
      dsimp only [y]
      rw [hftc, hαa]
      abel
    refine ⟨y, hy_cd, hy_a, fun t ht ↦ ?_⟩
    rw [hy_deriv, hy_eq_α t ht]
    dsimp only [g]
    rw [Set.projIcc_of_mem hab ht]
  · refine ⟨fun _ ↦ y₀, contDiff_const, rfl, fun t ht ↦ ?_⟩
    exact False.elim (hab (ht.1.trans ht.2))

end ClassicalRDEExistence

section LyonsUniversalLimitProof

private lemma geometricPRoughPath_subsingleton_of_lt {e : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (hba : b < a) (X Y : GeometricPRoughPath e hp a b) : X = Y := by
  cases X with
  | mk Xp hXp =>
    cases Y with
    | mk Yp hYp =>
      cases Xp with
      | mk Xf hXf =>
        cases Yp with
        | mk Yf hYf =>
          have hfun : Xf = Yf := funext fun s ↦ False.elim (not_le_of_gt hba (s.2.1.trans s.2.2))
          subst hfun
          rfl

private lemma exists_smooth_approx {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X : GeometricPRoughPath d hp a b) :
    ∃ (xn : ℕ → ℝ → Fin d → ℝ) (hxn : ∀ n, ContDiff ℝ 1 (xn n)),
      Tendsto (fun n ↦ smoothGeometricPRoughPath hp a b (xn n) (hxn n)) atTop (𝓝 X) := by
  obtain ⟨Z, hZ_mem, hZ_tend⟩ := mem_closure_iff_seq_limit.mp X.2
  choose xn hxn hZ_eq using hZ_mem
  refine ⟨xn, hxn, tendsto_subtype_rng.mpr ?_⟩
  exact hZ_tend.congr fun n ↦ by rw [smoothGeometricPRoughPath_coe, ← hZ_eq n]

/-- Complete proof under standard Lean axioms of **Lyons's Universal Limit Theorem**. -/
theorem lyons_universal_limit_theorem_proof {d e : ℕ} {p γ M a b : ℝ} (hp : 1 ≤ p) (hγ : p < γ)
    (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)) (hV : IsLipGamma γ M V) :
    (∀ (y₀ : Fin e → ℝ) (x : ℝ → Fin d → ℝ), ContDiff ℝ 1 x →
      ∃ y : ℝ → Fin e → ℝ,
        ContDiff ℝ 1 y ∧ y a = y₀ ∧ ∀ t ∈ Set.Icc a b, deriv y t = V (y t) (deriv x t)) ∧
    ∃! Φ : (Fin e → ℝ) × GeometricPRoughPath d hp a b → GeometricPRoughPath e hp a b,
      Continuous Φ ∧
      (∀ (y₀ : Fin e → ℝ) (x : ℝ → Fin d → ℝ) (hx : ContDiff ℝ 1 x)
        (y : ℝ → Fin e → ℝ)
        (hy : ContDiff ℝ 1 y ∧ y a = y₀ ∧ ∀ t ∈ Set.Icc a b, deriv y t = V (y t) (deriv x t)),
        Φ (y₀, smoothGeometricPRoughPath hp a b x hx) = smoothGeometricPRoughPath hp a b y hy.1) ∧
      (∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
        ∀ p₁ p₂ : (Fin e → ℝ) × GeometricPRoughPath d hp a b,
          dist p₁.2 (trivialGeometricPRoughPath d hp a b) ≤ R →
          dist p₂.2 (trivialGeometricPRoughPath d hp a b) ≤ R →
          dist (Φ p₁) (Φ p₂) ≤ L * (‖p₁.1 - p₂.1‖ + dist p₁.2 p₂.2)) := by
  refine ⟨fun y₀ x hx ↦ exists_classical_rde_solution hp hγ V hV y₀ x hx, ?_⟩
  by_cases hab : a ≤ b
  · have hexists_lim : ∀ (y₀ : Fin e → ℝ) (X : GeometricPRoughPath d hp a b),
        ∃ Y : GeometricPRoughPath e hp a b,
          ∀ (xn : ℕ → ℝ → Fin d → ℝ) (hxn : ∀ n, ContDiff ℝ 1 (xn n))
            (yn : ℕ → ℝ → Fin e → ℝ)
            (hyn : ∀ n, ContDiff ℝ 1 (yn n) ∧ yn n a = y₀ ∧
              ∀ t ∈ Set.Icc a b, deriv (yn n) t = V (yn n t) (deriv (xn n) t)),
            Tendsto (fun n ↦ smoothGeometricPRoughPath hp a b (xn n) (hxn n)) atTop (𝓝 X) →
            Tendsto (fun n ↦ smoothGeometricPRoughPath hp a b (yn n) (hyn n).1) atTop (𝓝 Y) := by
      intro y₀ X
      set R : ℝ := dist X (trivialGeometricPRoughPath d hp a b) + 1
      have hR0 : 0 ≤ R := add_nonneg dist_nonneg zero_le_one
      obtain ⟨L, hL0, hLip⟩ := dist_smoothGeometricPRoughPath_rde_le hp hγ hR0 V hV
      obtain ⟨x₀, hx₀, hX₀_tend⟩ := exists_smooth_approx X
      have hsol₀ : ∀ n, ∃ y : ℝ → Fin e → ℝ,
          ContDiff ℝ 1 y ∧ y a = y₀ ∧ ∀ t ∈ Set.Icc a b, deriv y t = V (y t) (deriv (x₀ n) t) :=
        fun n ↦ exists_classical_rde_solution hp hγ V hV y₀ (x₀ n) (hx₀ n)
      choose y₀s hy₀s using hsol₀
      have hball₀ : ∀ᶠ n in atTop,
          dist (smoothGeometricPRoughPath hp a b (x₀ n) (hx₀ n))
            (trivialGeometricPRoughPath d hp a b) ≤ R := by
        filter_upwards [Metric.tendsto_nhds.mp hX₀_tend 1 one_pos] with n hn
        calc dist (smoothGeometricPRoughPath hp a b (x₀ n) (hx₀ n))
              (trivialGeometricPRoughPath d hp a b)
            ≤ dist (smoothGeometricPRoughPath hp a b (x₀ n) (hx₀ n)) X +
                dist X (trivialGeometricPRoughPath d hp a b) := dist_triangle _ _ _
          _ ≤ R := by dsimp only [R]; linarith
      have hcauchy : CauchySeq (fun n ↦ smoothGeometricPRoughPath hp a b (y₀s n) (hy₀s n).1) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hball₀
        obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hX₀_tend.cauchySeq
          (ε / (L + 1)) (div_pos hε (by linarith))
        refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
        have h1 := hLip hab (hx₀ m) (hy₀s m).1 (hx₀ n) (hy₀s n).1 (hy₀s m).2.2 (hy₀s n).2.2
          (hN₁ m (le_of_max_le_left hm)) (hN₁ n (le_of_max_le_left hn))
        have h0_mn : ‖y₀s m a - y₀s n a‖ = 0 := by
          rw [(hy₀s m).2.1, (hy₀s n).2.1, sub_self, norm_zero]
        rw [h0_mn, zero_add] at h1
        have h2 := hN₂ m (le_of_max_le_right hm) n (le_of_max_le_right hn)
        have h3 : L * (ε / (L + 1)) < ε := by
          calc L * (ε / (L + 1)) = (L / (L + 1)) * ε := by ring
            _ < 1 * ε := mul_lt_mul_of_pos_right
                ((div_lt_one (by linarith)).mpr (by linarith)) hε
            _ = ε := one_mul ε
        exact h1.trans_lt ((mul_le_mul_of_nonneg_left h2.le hL0).trans_lt h3)
      obtain ⟨Y, hY_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
      refine ⟨Y, fun xn hxn yn hyn hXn_tend ↦ ?_⟩
      have hballn : ∀ᶠ n in atTop,
          dist (smoothGeometricPRoughPath hp a b (xn n) (hxn n))
            (trivialGeometricPRoughPath d hp a b) ≤ R := by
        filter_upwards [Metric.tendsto_nhds.mp hXn_tend 1 one_pos] with n hn
        calc dist (smoothGeometricPRoughPath hp a b (xn n) (hxn n))
              (trivialGeometricPRoughPath d hp a b)
            ≤ dist (smoothGeometricPRoughPath hp a b (xn n) (hxn n)) X +
                dist X (trivialGeometricPRoughPath d hp a b) := dist_triangle _ _ _
          _ ≤ R := by dsimp only [R]; linarith
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hdiff_tend : Tendsto (fun n ↦
          dist (smoothGeometricPRoughPath hp a b (xn n) (hxn n))
            (smoothGeometricPRoughPath hp a b (x₀ n) (hx₀ n))) atTop (𝓝 0) := by
        simpa only [dist_self] using hXn_tend.dist hX₀_tend
      have hdiff_ev : ∀ᶠ n in atTop,
          dist (smoothGeometricPRoughPath hp a b (xn n) (hxn n))
            (smoothGeometricPRoughPath hp a b (x₀ n) (hx₀ n)) < ε / (2 * (L + 1)) := by
        have h := Metric.tendsto_nhds.mp hdiff_tend (ε / (2 * (L + 1))) (div_pos hε (by linarith))
        filter_upwards [h] with n hn
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hn
      filter_upwards [hballn, hball₀, hdiff_ev,
        Metric.tendsto_nhds.mp hY_tend (ε / 2) (half_pos hε)] with n hbn hb0 hdn hyn_dist
      have hlip_n := hLip hab (hxn n) (hyn n).1 (hx₀ n) (hy₀s n).1 (hyn n).2.2 (hy₀s n).2.2 hbn hb0
      have h0_n : ‖yn n a - y₀s n a‖ = 0 := by
        rw [(hyn n).2.1, (hy₀s n).2.1, sub_self, norm_zero]
      rw [h0_n, zero_add] at hlip_n
      have hL_lt : L * (ε / (2 * (L + 1))) < ε / 2 := by
        calc L * (ε / (2 * (L + 1))) = (L / (L + 1)) * (ε / 2) := by field_simp
          _ < 1 * (ε / 2) := mul_lt_mul_of_pos_right
              ((div_lt_one (by linarith)).mpr (by linarith)) (half_pos hε)
          _ = ε / 2 := one_mul _
      have htri := dist_triangle
        (smoothGeometricPRoughPath hp a b (yn n) (hyn n).1)
        (smoothGeometricPRoughPath hp a b (y₀s n) (hy₀s n).1) Y
      have hmul := mul_le_mul_of_nonneg_left hdn.le hL0
      linarith
    let Φ : (Fin e → ℝ) × GeometricPRoughPath d hp a b → GeometricPRoughPath e hp a b :=
      fun q ↦ (hexists_lim q.1 q.2).choose
    have hΦ_spec : ∀ (y₀ : Fin e → ℝ) (X : GeometricPRoughPath d hp a b)
        (xn : ℕ → ℝ → Fin d → ℝ) (hxn : ∀ n, ContDiff ℝ 1 (xn n))
        (yn : ℕ → ℝ → Fin e → ℝ)
        (hyn : ∀ n, ContDiff ℝ 1 (yn n) ∧ yn n a = y₀ ∧
          ∀ t ∈ Set.Icc a b, deriv (yn n) t = V (yn n t) (deriv (xn n) t)),
        Tendsto (fun n ↦ smoothGeometricPRoughPath hp a b (xn n) (hxn n)) atTop (𝓝 X) →
        Tendsto (fun n ↦ smoothGeometricPRoughPath hp a b (yn n) (hyn n).1) atTop
          (𝓝 (Φ (y₀, X))) :=
      fun y₀ X ↦ (hexists_lim y₀ X).choose_spec
    have hΦ_smooth : ∀ (y₀ : Fin e → ℝ) (x : ℝ → Fin d → ℝ) (hx : ContDiff ℝ 1 x)
        (y : ℝ → Fin e → ℝ)
        (hy : ContDiff ℝ 1 y ∧ y a = y₀ ∧ ∀ t ∈ Set.Icc a b, deriv y t = V (y t) (deriv x t)),
        Φ (y₀, smoothGeometricPRoughPath hp a b x hx) = smoothGeometricPRoughPath hp a b y hy.1 :=
      fun y₀ x hx y hy ↦ by
        have h1 := hΦ_spec y₀ (smoothGeometricPRoughPath hp a b x hx)
          (fun _ ↦ x) (fun _ ↦ hx) (fun _ ↦ y) (fun _ ↦ hy) tendsto_const_nhds
        exact tendsto_nhds_unique h1 tendsto_const_nhds
    have hΦ_lip : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
        ∀ p₁ p₂ : (Fin e → ℝ) × GeometricPRoughPath d hp a b,
          dist p₁.2 (trivialGeometricPRoughPath d hp a b) ≤ R →
          dist p₂.2 (trivialGeometricPRoughPath d hp a b) ≤ R →
          dist (Φ p₁) (Φ p₂) ≤ L * (‖p₁.1 - p₂.1‖ + dist p₁.2 p₂.2) := by
      intro R hR
      obtain ⟨L, hL0, hLip⟩ := dist_smoothGeometricPRoughPath_rde_le hp hγ (by linarith : 0 ≤ R + 1)
        V hV
      refine ⟨L, hL0, fun p₁ p₂ hR₁ hR₂ ↦ ?_⟩
      obtain ⟨x₁, hx₁, hX₁_tend⟩ := exists_smooth_approx p₁.2
      obtain ⟨x₂, hx₂, hX₂_tend⟩ := exists_smooth_approx p₂.2
      choose y₁ hy₁ using fun n ↦ exists_classical_rde_solution hp hγ V hV p₁.1 (x₁ n) (hx₁ n)
      choose y₂ hy₂ using fun n ↦ exists_classical_rde_solution hp hγ V hV p₂.1 (x₂ n) (hx₂ n)
      have hY₁_tend := hΦ_spec p₁.1 p₁.2 x₁ hx₁ y₁ hy₁ hX₁_tend
      have hY₂_tend := hΦ_spec p₂.1 p₂.2 x₂ hx₂ y₂ hy₂ hX₂_tend
      have hev : ∀ᶠ n in atTop,
          dist (smoothGeometricPRoughPath hp a b (y₁ n) (hy₁ n).1)
            (smoothGeometricPRoughPath hp a b (y₂ n) (hy₂ n).1) ≤
          L * (‖p₁.1 - p₂.1‖ +
            dist (smoothGeometricPRoughPath hp a b (x₁ n) (hx₁ n))
              (smoothGeometricPRoughPath hp a b (x₂ n) (hx₂ n))) := by
        filter_upwards [Metric.tendsto_nhds.mp hX₁_tend 1 one_pos,
          Metric.tendsto_nhds.mp hX₂_tend 1 one_pos] with n hn₁ hn₂
        have hb₁ : dist (smoothGeometricPRoughPath hp a b (x₁ n) (hx₁ n))
            (trivialGeometricPRoughPath d hp a b) ≤ R + 1 :=
          (dist_triangle _ p₁.2 _).trans (by linarith)
        have hb₂ : dist (smoothGeometricPRoughPath hp a b (x₂ n) (hx₂ n))
            (trivialGeometricPRoughPath d hp a b) ≤ R + 1 :=
          (dist_triangle _ p₂.2 _).trans (by linarith)
        simpa only [(hy₁ n).2.1, (hy₂ n).2.1] using
          hLip hab (hx₁ n) (hy₁ n).1 (hx₂ n) (hy₂ n).1 (hy₁ n).2.2 (hy₂ n).2.2 hb₁ hb₂
      exact le_of_tendsto_of_tendsto (hY₁_tend.dist hY₂_tend)
        (tendsto_const_nhds.mul (tendsto_const_nhds.add (hX₁_tend.dist hX₂_tend))) hev
    have hΦ_cont : Continuous Φ := by
      rw [Metric.continuous_iff]
      intro p₀ ε hε
      set R : ℝ := dist p₀.2 (trivialGeometricPRoughPath d hp a b) + 1
      have hR0 : 0 ≤ R := add_nonneg dist_nonneg zero_le_one
      obtain ⟨L, hL0, hLip⟩ := hΦ_lip R hR0
      let δ : ℝ := min 1 (ε / (2 * (L + 1)))
      have hδ0 : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
      refine ⟨δ, hδ0, fun p hp_dist ↦ ?_⟩
      have h1 : ‖p.1 - p₀.1‖ < δ := by
        rw [← dist_eq_norm]
        exact (le_max_left _ _).trans_lt (by rwa [← Prod.dist_eq])
      have h2 : dist p.2 p₀.2 < δ := (le_max_right _ _).trans_lt (by rwa [← Prod.dist_eq])
      have hb0 : dist p₀.2 (trivialGeometricPRoughPath d hp a b) ≤ R := by dsimp only [R]; linarith
      have hb : dist p.2 (trivialGeometricPRoughPath d hp a b) ≤ R := by
        have hδ1 : δ ≤ 1 := min_le_left _ _
        calc dist p.2 (trivialGeometricPRoughPath d hp a b)
            ≤ dist p.2 p₀.2 + dist p₀.2 (trivialGeometricPRoughPath d hp a b) :=
              dist_triangle _ _ _
          _ ≤ R := by dsimp only [R]; linarith
      have h3 := hLip p p₀ hb hb0
      have hδ2 : δ ≤ ε / (2 * (L + 1)) := min_le_right _ _
      have h4 : L * (‖p.1 - p₀.1‖ + dist p.2 p₀.2) ≤ L * (2 * (ε / (2 * (L + 1)))) :=
        mul_le_mul_of_nonneg_left (by linarith) hL0
      have h5 : L * (2 * (ε / (2 * (L + 1)))) < ε := by
        calc L * (2 * (ε / (2 * (L + 1)))) = (L / (L + 1)) * ε := by field_simp
          _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr (by linarith)) hε
          _ = ε := one_mul ε
      exact h3.trans_lt (h4.trans_lt h5)
    refine ⟨Φ, ⟨hΦ_cont, hΦ_smooth, hΦ_lip⟩, fun Ψ ⟨hΨ_cont, hΨ_smooth, _⟩ ↦ ?_⟩
    funext ⟨y₀, X⟩
    obtain ⟨xn, hxn, hXn_tend⟩ := exists_smooth_approx X
    choose yn hyn using fun n ↦ exists_classical_rde_solution hp hγ V hV y₀ (xn n) (hxn n)
    have h1 : Tendsto (fun n ↦ smoothGeometricPRoughPath hp a b (yn n) (hyn n).1) atTop
        (𝓝 (Φ (y₀, X))) := hΦ_spec y₀ X xn hxn yn hyn hXn_tend
    have h2 : Tendsto (fun n ↦ smoothGeometricPRoughPath hp a b (yn n) (hyn n).1) atTop
        (𝓝 (Ψ (y₀, X))) :=
      (hΨ_cont.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hXn_tend)).congr
        fun n ↦ hΨ_smooth y₀ (xn n) (hxn n) (yn n) (hyn n)
    exact tendsto_nhds_unique h2 h1
  · have hba : b < a := lt_of_not_ge hab
    refine ⟨fun _ ↦ trivialGeometricPRoughPath e hp a b,
      ⟨continuous_const,
        fun _ _ _ _ _ ↦ geometricPRoughPath_subsingleton_of_lt hba _ _,
        fun _ _ ↦ ⟨0, le_rfl, fun _ _ _ _ ↦ by
          rw [geometricPRoughPath_subsingleton_of_lt hba
            (trivialGeometricPRoughPath e hp a b) (trivialGeometricPRoughPath e hp a b),
            dist_self, zero_mul]⟩⟩,
      fun Ψ _ ↦ funext fun q ↦ geometricPRoughPath_subsingleton_of_lt hba _ _⟩

end LyonsUniversalLimitProof

end ProbabilityTheory
