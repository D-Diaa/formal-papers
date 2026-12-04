module

public import PaperLib.Analysis.ODE.LieBracketAveraging.Bracket

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Second-Order Near-Identity Transformation and Finite-Horizon Lie-Bracket Averaging

Analytical heart of Lie-bracket averaging on real normed spaces, establishing:

1. **Second-order fast antiderivatives and near-identity state transform**:
   `PaperLib.ODE.secondFastAntideriv`
   ($V_{i,j}(\theta) = \int_0^\theta (T^{-1} \nu_{i,j} - U_i(\sigma)\tilde{u}_j(\sigma))\,d\sigma$),
   `PaperLib.ODE.nearIdentityTransform` ($y_2(t)$), and `PaperLib.ODE.nearIdentityResidual`
   ($R_\varepsilon(t)$), together with periodicity, uniform compact-interval bounds on $V_{i,j}$,
   $\partial_t U_i$, and $\partial_t V_{i,j}$, and the exact differential identities
   $\dot{y}_2(t) = F_{\mathrm{avg}}(t, x(t)) + R_\varepsilon(t)$ for both nonautonomous $C^1$
   fast dithers (`PaperLib.ODE.hasDerivWithinAt_nearIdentityTransform_nonautonomous`) and
   continuous time-homogeneous dithers (`PaperLib.ODE.hasDerivWithinAt_nearIdentityTransform_hom`).
2. **Gurvits–Li finite-horizon $\mathcal{O}(\sqrt{\varepsilon})$ trajectory approximation**:
   `PaperLib.ODE.gurvitsLi_finiteHorizon_nonautonomous` and
   `PaperLib.ODE.gurvitsLi_finiteHorizon_hom` (together with its driftless specialization
   `PaperLib.ODE.gurvitsLi_finiteHorizon_hom_driftless`), proving
   $\|x(t) - z(t)\| \le C\sqrt{\varepsilon}$ on $[0, t_f]$ via compact-tube derivative
   estimates, Grönwall's inequality on the near-identity error $y_2 - z$, and a first-exit bootstrap
   argument.

## Main declarations

- `PaperLib.ODE.secondFastAntideriv`, `PaperLib.ODE.nearIdentityTransform`,
  `PaperLib.ODE.nearIdentityResidual`.
- `PaperLib.ODE.hasDerivAt_secondFastAntideriv`, `PaperLib.ODE.periodic_secondFastAntideriv`,
  `PaperLib.ODE.exists_abs_secondFastAntideriv_le`.
- `PaperLib.ODE.exists_nonautonomous_antideriv_bounds`,
  `PaperLib.ODE.hasDerivWithinAt_nearIdentityTransform_nonautonomous`,
  `PaperLib.ODE.hasDerivWithinAt_nearIdentityTransform_hom`,
  `PaperLib.ODE.nearIdentityResidual_hom`, `PaperLib.ODE.nearIdentityResidual_hom_driftless`.
- `PaperLib.ODE.gurvitsLi_finiteHorizon_nonautonomous`, `PaperLib.ODE.gurvitsLi_finiteHorizon_hom`,
  `PaperLib.ODE.gurvitsLi_finiteHorizon_hom_driftless`.

## References

* J. A. Sanders, F. Verhulst, and J. Murdock, *Averaging Methods in Nonlinear Dynamical Systems*,
  2nd ed., Springer, 2007, `doi:10.1007/978-0-387-48918-6`.
* J.-M. Coron, *Control and Nonlinearity*, Mathematical Surveys and Monographs **136**, American
  Mathematical Society, 2009, `doi:10.1090/surv/136`.
* H.-B. Dürr, M. S. Stanković, C. Ebenbauer, and K. H. Johansson, *Lie bracket approximation of
  extremum seeking systems*, Automatica **49** (2013), no. 6, 1538–1552,
  `doi:10.1016/j.automatica.2013.02.016`.
* H.-B. Dürr, M. Krstić, A. Scheinker, and C. Ebenbauer, *Singularly perturbed Lie bracket
  approximation*, IEEE Trans. Automat. Control **60** (2015), no. 12, 3287–3292,
  `doi:10.1109/tac.2015.2416925`.
* V. Grushkovskaya, A. Zuyev, and C. Ebenbauer, *On a class of generating vector fields for the
  extremum seeking problem: Lie bracket approximation and stability properties*, Automatica **94**
  (2018), 151–160, `doi:10.1016/j.automatica.2018.04.024`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace PaperLib.ODE

section SecondOrderAntideriv

/-- Second-order fast antiderivative
$V(u_1, u_2; T)(\theta) = \int_0^\theta \bigl(\frac{1}{T} \nu(u_1, u_2; T) - U_1(\sigma)
u_2(\sigma)\bigr)\,d\sigma$. -/
@[expose] noncomputable def secondFastAntideriv (T : ℝ) (u₁ u₂ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  anchoredAntideriv
    (fun σ ↦ T⁻¹ * iteratedInteraction T u₁ u₂ - anchoredAntideriv u₁ σ * u₂ σ) θ

/-- Pointwise evaluation of `PaperLib.ODE.secondFastAntideriv`. -/
@[grind =]
theorem secondFastAntideriv_apply (T : ℝ) (u₁ u₂ : ℝ → ℝ) (θ : ℝ) :
    secondFastAntideriv T u₁ u₂ θ =
      ∫ σ in (0 : ℝ)..θ, T⁻¹ * iteratedInteraction T u₁ u₂ - anchoredAntideriv u₁ σ * u₂ σ :=
  rfl

/-- Vanishing at $\theta = 0$ of `PaperLib.ODE.secondFastAntideriv`. -/
@[simp, grind =]
theorem secondFastAntideriv_zero (T : ℝ) (u₁ u₂ : ℝ → ℝ) :
    secondFastAntideriv T u₁ u₂ 0 = 0 := by
  simp [secondFastAntideriv_apply]

/-- Zero mean over one period $[0, T]$ for the integrand defining `PaperLib.ODE.secondFastAntideriv`
whenever $T \neq 0$ and $u_1, u_2$ are continuous. -/
theorem secondFastAntideriv_period_eq_zero {T : ℝ} (hT : T ≠ 0) {u₁ u₂ : ℝ → ℝ}
    (hu₁ : Continuous u₁) (hu₂ : Continuous u₂) :
    secondFastAntideriv T u₁ u₂ T = 0 := by
  have hU₁_cont : Continuous (anchoredAntideriv u₁) := continuous_iff_continuousAt.mpr fun σ ↦
    (hasDerivAt_anchoredAntideriv hu₁ σ).continuousAt
  rw [secondFastAntideriv_apply, intervalIntegral.integral_sub
    (f := fun _ ↦ T⁻¹ * iteratedInteraction T u₁ u₂)
    (g := fun σ ↦ anchoredAntideriv u₁ σ * u₂ σ)
    intervalIntegrable_const ((hU₁_cont.mul hu₂).intervalIntegrable 0 T),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hinter : (∫ σ in (0 : ℝ)..T, anchoredAntideriv u₁ σ * u₂ σ) =
      iteratedInteraction T u₁ u₂ := rfl
  rw [hinter]
  have hmul : T * (T⁻¹ * iteratedInteraction T u₁ u₂) = iteratedInteraction T u₁ u₂ := by
    rw [← mul_assoc, mul_inv_cancel₀ hT, one_mul]
  linarith

/-- Derivative with respect to $\theta$ of `PaperLib.ODE.secondFastAntideriv`:
$V_{u_1, u_2}'(\theta) = \frac{1}{T}\nu(u_1, u_2; T) - U_1(\theta) u_2(\theta)$. -/
theorem hasDerivAt_secondFastAntideriv (T : ℝ) {u₁ u₂ : ℝ → ℝ}
    (hu₁ : Continuous u₁) (hu₂ : Continuous u₂) (θ : ℝ) :
    HasDerivAt (secondFastAntideriv T u₁ u₂)
      (T⁻¹ * iteratedInteraction T u₁ u₂ - anchoredAntideriv u₁ θ * u₂ θ) θ := by
  have hU₁_cont : Continuous (anchoredAntideriv u₁) := continuous_iff_continuousAt.mpr fun σ ↦
    (hasDerivAt_anchoredAntideriv hu₁ σ).continuousAt
  have hw_cont : Continuous (fun σ ↦
      T⁻¹ * iteratedInteraction T u₁ u₂ - anchoredAntideriv u₁ σ * u₂ σ) :=
    continuous_const.sub (hU₁_cont.mul hu₂)
  exact hasDerivAt_anchoredAntideriv hw_cont θ

/-- $T$-periodicity of `PaperLib.ODE.secondFastAntideriv T u₁ u₂` whenever $T \neq 0$ and $u_1, u_2$
are continuous, $T$-periodic, and zero-mean on $[0, T]$. -/
theorem periodic_secondFastAntideriv {T : ℝ} (hT : T ≠ 0) {u₁ u₂ : ℝ → ℝ}
    (hu₁ : Continuous u₁) (hu₂ : Continuous u₂)
    (hper₁ : Function.Periodic u₁ T) (hper₂ : Function.Periodic u₂ T)
    (hmean₁ : ∫ τ in (0 : ℝ)..T, u₁ τ = 0) (_hmean₂ : ∫ τ in (0 : ℝ)..T, u₂ τ = 0) :
    Function.Periodic (secondFastAntideriv T u₁ u₂) T := by
  have hU₁_cont : Continuous (anchoredAntideriv u₁) := continuous_iff_continuousAt.mpr fun σ ↦
    (hasDerivAt_anchoredAntideriv hu₁ σ).continuousAt
  have hU₁_per : Function.Periodic (anchoredAntideriv u₁) T :=
    periodic_anchoredAntideriv hu₁ hper₁ hmean₁
  have hw_cont : Continuous (fun σ ↦
      T⁻¹ * iteratedInteraction T u₁ u₂ - anchoredAntideriv u₁ σ * u₂ σ) :=
    continuous_const.sub (hU₁_cont.mul hu₂)
  have hw_per : Function.Periodic (fun σ ↦
      T⁻¹ * iteratedInteraction T u₁ u₂ - anchoredAntideriv u₁ σ * u₂ σ) T := fun σ ↦ by
    dsimp only
    rw [hU₁_per σ, hper₂ σ]
  exact periodic_anchoredAntideriv hw_cont hw_per (secondFastAntideriv_period_eq_zero hT hu₁ hu₂)

/-- Existence of a uniform global bound $M \ge 0$ on
`|PaperLib.ODE.secondFastAntideriv T u₁ u₂ θ|` for $T > 0$ and continuous, $T$-periodic,
zero-mean $u_1, u_2$. -/
theorem exists_abs_secondFastAntideriv_le {T : ℝ} (hT : 0 < T) {u₁ u₂ : ℝ → ℝ}
    (hu₁ : Continuous u₁) (hu₂ : Continuous u₂)
    (hper₁ : Function.Periodic u₁ T) (hper₂ : Function.Periodic u₂ T)
    (hmean₁ : ∫ τ in (0 : ℝ)..T, u₁ τ = 0) (_hmean₂ : ∫ τ in (0 : ℝ)..T, u₂ τ = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : ℝ, |secondFastAntideriv T u₁ u₂ θ| ≤ M := by
  have hU₁_cont : Continuous (anchoredAntideriv u₁) := continuous_iff_continuousAt.mpr fun σ ↦
    (hasDerivAt_anchoredAntideriv hu₁ σ).continuousAt
  have hU₁_per : Function.Periodic (anchoredAntideriv u₁) T :=
    periodic_anchoredAntideriv hu₁ hper₁ hmean₁
  have hw_cont : Continuous (fun σ ↦
      T⁻¹ * iteratedInteraction T u₁ u₂ - anchoredAntideriv u₁ σ * u₂ σ) :=
    continuous_const.sub (hU₁_cont.mul hu₂)
  have hw_per : Function.Periodic (fun σ ↦
      T⁻¹ * iteratedInteraction T u₁ u₂ - anchoredAntideriv u₁ σ * u₂ σ) T := fun σ ↦ by
    dsimp only
    rw [hU₁_per σ, hper₂ σ]
  exact exists_abs_anchoredAntideriv_le hT hw_cont hw_per
    (secondFastAntideriv_period_eq_zero hT.ne' hu₁ hu₂)

end SecondOrderAntideriv

section NearIdentityDefinition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Second-order near-identity state transformation
$y_2(t) = x - \sqrt{\varepsilon}\sum_i U_i(t, t/\varepsilon) b_i(x)
- \varepsilon\sum_{i,j} V_{i,j}(t, t/\varepsilon) Db_i(x)[b_j(x)]$. -/
@[expose] noncomputable def nearIdentityTransform {m : ℕ} (b : Fin m → E → E)
    (uTilde : Fin m → ℝ → ℝ → ℝ) (T ε t : ℝ) (x : E) : E :=
  x - Real.sqrt ε • ∑ i : Fin m, anchoredAntideriv (uTilde i t) (t / ε) • b i x -
    ε • ∑ i : Fin m, ∑ j : Fin m,
      secondFastAntideriv T (uTilde i t) (uTilde j t) (t / ε) • fderiv ℝ (b i) x (b j x)

/-- Pointwise evaluation of `PaperLib.ODE.nearIdentityTransform`. -/
@[grind =]
theorem nearIdentityTransform_apply {m : ℕ} (b : Fin m → E → E)
    (uTilde : Fin m → ℝ → ℝ → ℝ) (T ε t : ℝ) (x : E) :
    nearIdentityTransform b uTilde T ε t x =
      x - Real.sqrt ε • ∑ i : Fin m, anchoredAntideriv (uTilde i t) (t / ε) • b i x -
        ε • ∑ i : Fin m, ∑ j : Fin m,
          secondFastAntideriv T (uTilde i t) (uTilde j t) (t / ε) • fderiv ℝ (b i) x (b j x) :=
  rfl

/-- At $t = 0$, the near-identity state transform reduces to the identity map. -/
@[simp, grind =]
theorem nearIdentityTransform_zero {m : ℕ} (b : Fin m → E → E)
    (uTilde : Fin m → ℝ → ℝ → ℝ) (T ε : ℝ) (x : E) :
    nearIdentityTransform b uTilde T ε 0 x = x := by
  simp [nearIdentityTransform_apply]

/-- Remainder vector $R_\varepsilon(t, x)$ appearing in
$\frac{d}{dt} y_2(t) = F_{\mathrm{avg}}(t, x(t)) + R_\varepsilon(t, x(t))$. -/
@[expose] noncomputable def nearIdentityResidual {m : ℕ} (b : Fin m → E → E)
    (uBar : Fin m → ℝ → ℝ) (uTilde : Fin m → ℝ → ℝ → ℝ) (T ε t : ℝ) (x : E) : E :=
  -(Real.sqrt ε • ∑ i : Fin m,
      deriv (fun s ↦ anchoredAntideriv (uTilde i s) (t / ε)) t • b i x) -
    Real.sqrt ε • ∑ i : Fin m, ∑ j : Fin m,
      (anchoredAntideriv (uTilde i t) (t / ε) * uBar j t) • fderiv ℝ (b i) x (b j x) -
    ε • ∑ i : Fin m, ∑ j : Fin m,
      deriv (fun s ↦ secondFastAntideriv T (uTilde i s) (uTilde j s) (t / ε)) t •
        fderiv ℝ (b i) x (b j x) -
    ε • ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
      (secondFastAntideriv T (uTilde i t) (uTilde j t) (t / ε) * uBar k t) •
        fderiv ℝ (fun w ↦ fderiv ℝ (b i) w (b j w)) x (b k x) -
    Real.sqrt ε • ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
      (secondFastAntideriv T (uTilde i t) (uTilde j t) (t / ε) * uTilde k t (t / ε)) •
        fderiv ℝ (fun w ↦ fderiv ℝ (b i) w (b j w)) x (b k x)

/-- Time-homogeneous simplification of `PaperLib.ODE.nearIdentityResidual`: the slow-time
derivative terms $\partial_t U_i$ and $\partial_t V_{i,j}$ vanish identically. -/
theorem nearIdentityResidual_hom {m : ℕ} (b : Fin m → E → E)
    (uBar : Fin m → ℝ → ℝ) (uTilde : Fin m → ℝ → ℝ) (T ε t : ℝ) (x : E) :
    nearIdentityResidual b uBar (fun i _ θ ↦ uTilde i θ) T ε t x =
      -(Real.sqrt ε • ∑ i : Fin m, ∑ j : Fin m,
          (anchoredAntideriv (uTilde i) (t / ε) * uBar j t) • fderiv ℝ (b i) x (b j x)) -
        ε • ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
          (secondFastAntideriv T (uTilde i) (uTilde j) (t / ε) * uBar k t) •
            fderiv ℝ (fun w ↦ fderiv ℝ (b i) w (b j w)) x (b k x) -
        Real.sqrt ε • ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
          (secondFastAntideriv T (uTilde i) (uTilde j) (t / ε) * uTilde k (t / ε)) •
            fderiv ℝ (fun w ↦ fderiv ℝ (b i) w (b j w)) x (b k x) := by
  unfold nearIdentityResidual
  simp only [deriv_const, zero_smul, Finset.sum_const_zero, smul_zero, neg_zero, zero_sub,
    sub_zero]

/-- Driftless time-homogeneous simplification of `PaperLib.ODE.nearIdentityResidual`: when
$\bar{u} \equiv 0$ and $\tilde{u}_i$ is independent of $t$, only the $\sqrt{\varepsilon}$
third-order Lie-bracket interaction term remains. -/
theorem nearIdentityResidual_hom_driftless {m : ℕ} (b : Fin m → E → E)
    (uTilde : Fin m → ℝ → ℝ) (T ε t : ℝ) (x : E) :
    nearIdentityResidual b (fun _ _ ↦ 0) (fun i _ θ ↦ uTilde i θ) T ε t x =
      -(Real.sqrt ε • ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
          (secondFastAntideriv T (uTilde i) (uTilde j) (t / ε) * uTilde k (t / ε)) •
            fderiv ℝ (fun w ↦ fderiv ℝ (b i) w (b j w)) x (b k x)) := by
  rw [nearIdentityResidual_hom]
  simp only [mul_zero, zero_smul, Finset.sum_const_zero, smul_zero, neg_zero, sub_zero, zero_sub]

end NearIdentityDefinition

section ParametricRegularity

private noncomputable def paramAnchoredAntideriv (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  anchoredAntideriv (fun τ ↦ f (p.1, τ)) p.2

private lemma contDiff_paramAnchoredAntideriv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (paramAnchoredAntideriv f) := by
  have heq :
      paramAnchoredAntideriv f = fun p : ℝ × ℝ ↦ p.2 * ∫ s in (0 : ℝ)..1, f (p.1, p.2 * s) := by
    funext p
    dsimp only [paramAnchoredAntideriv]
    rw [anchoredAntideriv_apply]
    by_cases hp : p.2 = 0
    · simp [hp]
    · have h := intervalIntegral.integral_comp_mul_left (fun τ ↦ f (p.1, τ)) hp (a := 0) (b := 1)
      simp only [mul_zero, mul_one, smul_eq_mul] at h
      rw [h, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]
  rw [heq]
  have hf_comp : ContDiff ℝ (1 : ℕ∞) (fun p : (ℝ × ℝ) × ℝ ↦ f (p.1.1, p.1.2 * p.2)) :=
    hf.comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).mul contDiff_snd))
  exact contDiff_snd.mul (ContDiff.parametric_intervalIntegral (n := (1 : ℕ∞)) hf_comp)

private lemma hasDerivAt_paramAnchoredAntideriv_left {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (t θ : ℝ) :
    HasDerivAt (fun s ↦ paramAnchoredAntideriv f (s, θ))
      (anchoredAntideriv (fun τ ↦ fderiv ℝ f (t, τ) (1, 0)) θ) t := by
  have h := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hf.contDiffOn
    (x₀ := t) (a := 0) (b := θ) (Set.subset_univ _)).2
  simpa only [paramAnchoredAntideriv, anchoredAntideriv_apply] using h

private lemma fderiv_paramAnchoredAntideriv_fst {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (t θ : ℝ) :
    fderiv ℝ (paramAnchoredAntideriv f) (t, θ) (1, 0) =
      anchoredAntideriv (fun τ ↦ fderiv ℝ f (t, τ) (1, 0)) θ := by
  have hfF := contDiff_paramAnchoredAntideriv hf
  have hline : HasDerivAt (fun s : ℝ ↦ (s, θ)) (1, 0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t θ)
  have hchain := ((hfF.differentiable one_ne_zero (t, θ)).hasFDerivAt).comp_hasDerivAt t hline
  exact hchain.unique (hasDerivAt_paramAnchoredAntideriv_left hf t θ)

private lemma fderiv_paramAnchoredAntideriv_snd {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (t θ : ℝ) :
    fderiv ℝ (paramAnchoredAntideriv f) (t, θ) (0, 1) = f (t, θ) := by
  have hfF := contDiff_paramAnchoredAntideriv hf
  have hslice : Continuous (fun τ ↦ f (t, τ)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hright : HasDerivAt (fun ξ ↦ paramAnchoredAntideriv f (t, ξ)) (f (t, θ)) θ :=
    hasDerivAt_anchoredAntideriv hslice θ
  have hline : HasDerivAt (fun ξ : ℝ ↦ (t, ξ)) (0, 1) θ :=
    (hasDerivAt_const θ t).prodMk (hasDerivAt_id' θ)
  have hchain := ((hfF.differentiable one_ne_zero (t, θ)).hasFDerivAt).comp_hasDerivAt θ hline
  exact hchain.unique hright

private lemma hasDerivAt_paramAnchoredAntideriv_div {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {ε : ℝ} (t : ℝ) :
    HasDerivAt (fun s ↦ paramAnchoredAntideriv f (s, s / ε))
      (deriv (fun s ↦ paramAnchoredAntideriv f (s, t / ε)) t + ε⁻¹ * f (t, t / ε)) t := by
  have hfF := contDiff_paramAnchoredAntideriv hf
  have hdiv : HasDerivAt (fun s ↦ s / ε) ε⁻¹ t := by
    simpa only [one_div] using (hasDerivAt_id' t).div_const ε
  have hcurve : HasDerivAt (fun s : ℝ ↦ (s, s / ε)) (1, ε⁻¹) t :=
    (hasDerivAt_id' t).prodMk hdiv
  have hchain := ((hfF.differentiable one_ne_zero (t, t / ε)).hasFDerivAt).comp_hasDerivAt t hcurve
  have hleft := hasDerivAt_paramAnchoredAntideriv_left hf t (t / ε)
  have hderiv_eq : deriv (fun s ↦ paramAnchoredAntideriv f (s, t / ε)) t =
      fderiv ℝ (paramAnchoredAntideriv f) (t, t / ε) (1, 0) := by
    rw [hleft.deriv, fderiv_paramAnchoredAntideriv_fst hf t (t / ε)]
  refine hchain.congr_deriv ?_
  have hvec : ((1 : ℝ), ε⁻¹) = ((1 : ℝ), (0 : ℝ)) + ε⁻¹ • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hvec, map_add, map_smul, smul_eq_mul, fderiv_paramAnchoredAntideriv_snd hf t (t / ε),
    hderiv_eq]

private lemma periodic_fstDeriv_of_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {I : Set ℝ} (hI : UniqueDiffOn ℝ I) {T : ℝ}
    (hper : ∀ t ∈ I, Function.Periodic (fun τ ↦ f (t, τ)) T) {t : ℝ} (ht : t ∈ I) :
    Function.Periodic (fun τ ↦ fderiv ℝ f (t, τ) (1, 0)) T := by
  intro τ
  have hd1 : HasDerivWithinAt (fun s : ℝ ↦ f (s, τ + T)) (fderiv ℝ f (t, τ + T) (1, 0)) I t :=
    (((hf.differentiable one_ne_zero (t, τ + T)).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (τ + T)))).hasDerivWithinAt
  have hd2 : HasDerivWithinAt (fun s : ℝ ↦ f (s, τ)) (fderiv ℝ f (t, τ) (1, 0)) I t :=
    (((hf.differentiable one_ne_zero (t, τ)).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t τ))).hasDerivWithinAt
  have hd1' : HasDerivWithinAt (fun s : ℝ ↦ f (s, τ)) (fderiv ℝ f (t, τ + T) (1, 0)) I t :=
    hd1.congr (fun s hs ↦ (hper s hs τ).symm) (hper t ht τ).symm
  exact (hd1'.derivWithin (hI t ht)).symm.trans (hd2.derivWithin (hI t ht))

private lemma integral_fstDeriv_eq_zero_of_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {I : Set ℝ} (hI : UniqueDiffOn ℝ I) {T : ℝ}
    (hmean : ∀ t ∈ I, ∫ τ in (0 : ℝ)..T, f (t, τ) = 0) {t : ℝ} (ht : t ∈ I) :
    ∫ τ in (0 : ℝ)..T, fderiv ℝ f (t, τ) (1, 0) = 0 := by
  have hder : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..T, f (s, τ))
      (∫ τ in (0 : ℝ)..T, fderiv ℝ f (t, τ) (1, 0)) t :=
    (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hf.contDiffOn
      (x₀ := t) (a := 0) (b := T) (Set.subset_univ _)).2
  have hwin : HasDerivWithinAt (fun s ↦ ∫ τ in (0 : ℝ)..T, f (s, τ)) 0 I t :=
    (hasDerivWithinAt_const t I (0 : ℝ)).congr (fun s hs ↦ hmean s hs) (hmean t ht)
  exact ((hder.hasDerivWithinAt).derivWithin (hI t ht)).symm.trans (hwin.derivWithin (hI t ht))

private noncomputable def secondIntegrand (T : ℝ) (u₁ u₂ : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  T⁻¹ * iteratedInteraction T (u₁ p.1) (u₂ p.1) - anchoredAntideriv (u₁ p.1) p.2 * u₂ p.1 p.2

private lemma contDiff_secondIntegrand {T : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : ContDiff ℝ 1 (Function.uncurry u₁))
    (hu₂ : ContDiff ℝ 1 (Function.uncurry u₂)) :
    ContDiff ℝ 1 (secondIntegrand T u₁ u₂) := by
  let U₁ : ℝ × ℝ → ℝ := paramAnchoredAntideriv (Function.uncurry u₁)
  have hU₁ : ContDiff ℝ 1 U₁ := contDiff_paramAnchoredAntideriv hu₁
  have hprod : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ U₁ q * Function.uncurry u₂ q) := hU₁.mul hu₂
  have hnu : ContDiff ℝ 1 (fun t : ℝ ↦ iteratedInteraction T (u₁ t) (u₂ t)) := by
    have heq : (fun t : ℝ ↦ iteratedInteraction T (u₁ t) (u₂ t)) =
        fun t : ℝ ↦ ∫ θ in (0 : ℝ)..T, (U₁ (t, θ) * Function.uncurry u₂ (t, θ)) :=
      funext fun _ ↦ rfl
    rw [heq]
    exact ContDiff.parametric_intervalIntegral (n := (1 : ℕ∞)) hprod
  exact (contDiff_const.mul (hnu.comp contDiff_fst)).sub hprod

private lemma periodic_fstDeriv_secondIntegrand {T : ℝ} {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : ContDiff ℝ 1 (Function.uncurry u₁)) (hu₂ : ContDiff ℝ 1 (Function.uncurry u₂))
    (hper₁ : ∀ t ∈ I, Function.Periodic (u₁ t) T)
    (hper₂ : ∀ t ∈ I, Function.Periodic (u₂ t) T)
    (hmean₁ : ∀ t ∈ I, ∫ τ in (0 : ℝ)..T, u₁ t τ = 0) {t : ℝ} (ht : t ∈ I) :
    Function.Periodic (fun σ ↦ fderiv ℝ (secondIntegrand T u₁ u₂) (t, σ) (1, 0)) T := by
  let U₁ : ℝ × ℝ → ℝ := paramAnchoredAntideriv (Function.uncurry u₁)
  have hU₁ : ContDiff ℝ 1 U₁ := contDiff_paramAnchoredAntideriv hu₁
  have hw := contDiff_secondIntegrand (T := T) hu₁ hu₂
  have hnu : ContDiff ℝ 1 (fun s : ℝ ↦ iteratedInteraction T (u₁ s) (u₂ s)) := by
    have heq : (fun s : ℝ ↦ iteratedInteraction T (u₁ s) (u₂ s)) =
        fun s : ℝ ↦ ∫ θ in (0 : ℝ)..T, (U₁ (s, θ) * Function.uncurry u₂ (s, θ)) :=
      funext fun _ ↦ rfl
    rw [heq]
    exact ContDiff.parametric_intervalIntegral (n := (1 : ℕ∞)) (hU₁.mul hu₂)
  have hformula : ∀ σ : ℝ,
      fderiv ℝ (secondIntegrand T u₁ u₂) (t, σ) (1, 0) =
        T⁻¹ * deriv (fun s ↦ iteratedInteraction T (u₁ s) (u₂ s)) t -
          (fderiv ℝ U₁ (t, σ) (1, 0) * u₂ t σ +
            U₁ (t, σ) * fderiv ℝ (Function.uncurry u₂) (t, σ) (1, 0)) := by
    intro σ
    have hline : HasDerivAt (fun s : ℝ ↦ (s, σ)) (1, 0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t σ)
    have hL := ((hw.differentiable one_ne_zero (t, σ)).hasFDerivAt).comp_hasDerivAt t hline
    have hR_nu : HasDerivAt (fun s ↦ T⁻¹ * iteratedInteraction T (u₁ s) (u₂ s))
        (T⁻¹ * deriv (fun s ↦ iteratedInteraction T (u₁ s) (u₂ s)) t) t :=
      ((hnu.differentiable one_ne_zero t).hasDerivAt).const_mul T⁻¹
    have hR_U₁ : HasDerivAt (fun s ↦ U₁ (s, σ)) (fderiv ℝ U₁ (t, σ) (1, 0)) t := by
      simpa only [Function.comp_def] using
        ((hU₁.differentiable one_ne_zero (t, σ)).hasFDerivAt).comp_hasDerivAt t hline
    have hR_u₂ : HasDerivAt (fun s ↦ u₂ s σ)
        (fderiv ℝ (Function.uncurry u₂) (t, σ) (1, 0)) t := by
      change HasDerivAt (Function.uncurry u₂ ∘ fun s : ℝ ↦ (s, σ))
        (fderiv ℝ (Function.uncurry u₂) (t, σ) (1, 0)) t
      exact ((hu₂.differentiable one_ne_zero (t, σ)).hasFDerivAt).comp_hasDerivAt t hline
    exact hL.unique (hR_nu.sub (hR_U₁.mul hR_u₂))
  have hU₁_per : Function.Periodic (fun σ ↦ U₁ (t, σ)) T :=
    periodic_anchoredAntideriv (hu₁.continuous.comp (continuous_const.prodMk continuous_id))
      (hper₁ t ht) (hmean₁ t ht)
  have hdU₁_per : Function.Periodic (fun σ ↦ fderiv ℝ U₁ (t, σ) (1, 0)) T := by
    have hcont_dt1 : Continuous (fun τ ↦ fderiv ℝ (Function.uncurry u₁) (t, τ) (1, 0)) :=
      ((hu₁.continuous_fderiv one_ne_zero).comp
        (continuous_const.prodMk continuous_id)).clm_apply continuous_const
    have hper_dt1 := periodic_fstDeriv_of_contDiff hu₁ hI hper₁ ht
    have hmean_dt1 := integral_fstDeriv_eq_zero_of_contDiff hu₁ hI hmean₁ ht
    intro σ
    dsimp only [U₁]
    rw [fderiv_paramAnchoredAntideriv_fst hu₁ t (σ + T),
      fderiv_paramAnchoredAntideriv_fst hu₁ t σ]
    exact periodic_anchoredAntideriv hcont_dt1 hper_dt1 hmean_dt1 σ
  have hdu₂_per := periodic_fstDeriv_of_contDiff hu₂ hI hper₂ ht
  intro σ
  dsimp only
  have hU₁p : U₁ (t, σ + T) = U₁ (t, σ) := hU₁_per σ
  have hdU₁ := hdU₁_per σ
  have hdu₂ := hdu₂_per σ
  dsimp only at hdU₁ hdu₂
  rw [hformula (σ + T), hformula σ, hdU₁, hper₂ t ht σ, hU₁p, hdu₂]

/-- Uniform compact-interval bounds on `U_i`, `V_{i,j}`, and their slow-time derivatives
`∂_t U_i`, `∂_t V_{i,j}` on `[0, t_f] × ℝ` for nonautonomous $C^1$, $T$-periodic, zero-mean
fast profiles ($T > 0$, $t_f > 0$). -/
theorem exists_nonautonomous_antideriv_bounds {m : ℕ} {T tf : ℝ} (hT : 0 < T) (htf : 0 < tf)
    {uTilde : Fin m → ℝ → ℝ → ℝ}
    (hu_c1 : ∀ i, ContDiff ℝ 1 (Function.uncurry (uTilde i)))
    (hu_per : ∀ i, ∀ t ∈ Set.Icc 0 tf, Function.Periodic (uTilde i t) T)
    (hu_mean : ∀ i, ∀ t ∈ Set.Icc 0 tf, ∫ τ in (0 : ℝ)..T, uTilde i t τ = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 tf, ∀ θ : ℝ, ∀ i j : Fin m,
      |uTilde i t θ| ≤ M ∧
      |anchoredAntideriv (uTilde i t) θ| ≤ M ∧
      |secondFastAntideriv T (uTilde i t) (uTilde j t) θ| ≤ M ∧
      |deriv (fun s ↦ anchoredAntideriv (uTilde i s) θ) t| ≤ M ∧
      |deriv (fun s ↦ secondFastAntideriv T (uTilde i s) (uTilde j s) θ) t| ≤ M := by
  let Krect : Set (ℝ × ℝ) := Set.Icc 0 tf ×ˢ Set.Icc 0 T
  have hK_compact : IsCompact Krect := isCompact_Icc.prod isCompact_Icc
  have hK_ne : Krect.Nonempty := ⟨(0, 0), Set.left_mem_Icc.mpr htf.le, Set.left_mem_Icc.mpr hT.le⟩
  have hI_diff : UniqueDiffOn ℝ (Set.Icc 0 tf) := uniqueDiffOn_Icc htf
  have hw_c1 : ∀ i j : Fin m, ContDiff ℝ 1 (secondIntegrand T (uTilde i) (uTilde j)) :=
    fun i j ↦ contDiff_secondIntegrand (hu_c1 i) (hu_c1 j)
  let ψ : ℝ × ℝ → ℝ := fun p ↦
    ∑ i : Fin m, |Function.uncurry (uTilde i) p| +
      ∑ i : Fin m, |paramAnchoredAntideriv (Function.uncurry (uTilde i)) p| +
      ∑ i : Fin m, ∑ j : Fin m,
        |paramAnchoredAntideriv (secondIntegrand T (uTilde i) (uTilde j)) p| +
      ∑ i : Fin m, |fderiv ℝ (paramAnchoredAntideriv (Function.uncurry (uTilde i))) p (1, 0)| +
      ∑ i : Fin m, ∑ j : Fin m,
        |fderiv ℝ (paramAnchoredAntideriv (secondIntegrand T (uTilde i) (uTilde j))) p (1, 0)|
  have hψ_cont : Continuous ψ := by
    have h2 : ∀ i : Fin m, Continuous
        (fun p ↦ |paramAnchoredAntideriv (Function.uncurry (uTilde i)) p|) := fun i ↦
      (contDiff_paramAnchoredAntideriv (hu_c1 i)).continuous.abs
    have h3 : ∀ i j : Fin m, Continuous
        (fun p ↦ |paramAnchoredAntideriv (secondIntegrand T (uTilde i) (uTilde j)) p|) :=
      fun i j ↦ (contDiff_paramAnchoredAntideriv (hw_c1 i j)).continuous.abs
    have h4 : ∀ i : Fin m, Continuous (fun p ↦
        |fderiv ℝ (paramAnchoredAntideriv (Function.uncurry (uTilde i))) p (1, 0)|) := fun i ↦
      (((contDiff_paramAnchoredAntideriv (hu_c1 i)).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).abs
    have h5 : ∀ i j : Fin m, Continuous (fun p ↦
        |fderiv ℝ (paramAnchoredAntideriv (secondIntegrand T (uTilde i) (uTilde j))) p (1, 0)|) :=
      fun i j ↦
        (((contDiff_paramAnchoredAntideriv (hw_c1 i j)).continuous_fderiv one_ne_zero).clm_apply
          continuous_const).abs
    dsimp only [ψ]
    fun_prop
  obtain ⟨pMax, _, hpMax⟩ := hK_compact.exists_isMaxOn hK_ne hψ_cont.continuousOn
  let M : ℝ := ψ pMax
  have hM_nn : 0 ≤ M := by
    have h0 : 0 ≤ ψ (0, 0) := by dsimp only [ψ]; positivity
    exact h0.trans (hpMax ⟨Set.left_mem_Icc.mpr htf.le, Set.left_mem_Icc.mpr hT.le⟩)
  refine ⟨M, hM_nn, fun t ht θ i j ↦ ?_⟩
  let q : ℤ := ⌊θ / T⌋
  let ξ : ℝ := θ - (q : ℝ) * T
  have hξ_mem : ξ ∈ Set.Icc 0 T := by
    have hle : (q : ℝ) ≤ θ / T := Int.floor_le (θ / T)
    have hlt : θ / T < (q : ℝ) + 1 := Int.lt_floor_add_one (θ / T)
    exact ⟨by have := (le_div_iff₀ hT).mp hle; dsimp only [ξ]; linarith,
      by have := (div_lt_iff₀ hT).mp hlt; dsimp only [ξ]; linarith⟩
  have hψ_bound : ψ (t, ξ) ≤ M := hpMax ⟨ht, hξ_mem⟩
  have hn1 : 0 ≤ ∑ a : Fin m, |Function.uncurry (uTilde a) (t, ξ)| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hn2 : 0 ≤ ∑ a : Fin m, |paramAnchoredAntideriv (Function.uncurry (uTilde a)) (t, ξ)| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hn3 : 0 ≤ ∑ a : Fin m, ∑ b : Fin m,
      |paramAnchoredAntideriv (secondIntegrand T (uTilde a) (uTilde b)) (t, ξ)| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hn4 : 0 ≤ ∑ a : Fin m,
      |fderiv ℝ (paramAnchoredAntideriv (Function.uncurry (uTilde a))) (t, ξ) (1, 0)| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hn5 : 0 ≤ ∑ a : Fin m, ∑ b : Fin m,
      |fderiv ℝ (paramAnchoredAntideriv (secondIntegrand T (uTilde a) (uTilde b))) (t, ξ) (1, 0)| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsub_u : |uTilde i t ξ| ≤ ψ (t, ξ) := by
    have h := Finset.single_le_sum (f := fun a : Fin m ↦ |Function.uncurry (uTilde a) (t, ξ)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    change |Function.uncurry (uTilde i) (t, ξ)| ≤ ψ (t, ξ)
    dsimp only [ψ]; linarith
  have hsub_U : |anchoredAntideriv (uTilde i t) ξ| ≤ ψ (t, ξ) := by
    have h := Finset.single_le_sum
      (f := fun a : Fin m ↦ |paramAnchoredAntideriv (Function.uncurry (uTilde a)) (t, ξ)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    change |paramAnchoredAntideriv (Function.uncurry (uTilde i)) (t, ξ)| ≤ ψ (t, ξ)
    dsimp only [ψ]; linarith
  have hsub_V : |secondFastAntideriv T (uTilde i t) (uTilde j t) ξ| ≤ ψ (t, ξ) := by
    have h := (Finset.single_le_sum (f := fun b : Fin m ↦
          |paramAnchoredAntideriv (secondIntegrand T (uTilde i) (uTilde b)) (t, ξ)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a : Fin m ↦ ∑ b : Fin m,
          |paramAnchoredAntideriv (secondIntegrand T (uTilde a) (uTilde b)) (t, ξ)|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
    change |paramAnchoredAntideriv (secondIntegrand T (uTilde i) (uTilde j)) (t, ξ)| ≤ ψ (t, ξ)
    dsimp only [ψ]; linarith
  have hsub_dU :
      |fderiv ℝ (paramAnchoredAntideriv (Function.uncurry (uTilde i))) (t, ξ) (1, 0)| ≤
        ψ (t, ξ) := by
    have h := Finset.single_le_sum (f := fun a : Fin m ↦
        |fderiv ℝ (paramAnchoredAntideriv (Function.uncurry (uTilde a))) (t, ξ) (1, 0)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    dsimp only [ψ]; linarith
  have hsub_dV :
      |fderiv ℝ (paramAnchoredAntideriv (secondIntegrand T (uTilde i) (uTilde j))) (t, ξ) (1, 0)| ≤
        ψ (t, ξ) := by
    have h := (Finset.single_le_sum (f := fun b : Fin m ↦
        |fderiv ℝ (paramAnchoredAntideriv (secondIntegrand T (uTilde i) (uTilde b))) (t, ξ) (1, 0)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a : Fin m ↦ ∑ b : Fin m,
        |fderiv ℝ (paramAnchoredAntideriv (secondIntegrand T (uTilde a) (uTilde b))) (t, ξ) (1, 0)|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
    dsimp only [ψ]; linarith
  have hu_cont : ∀ k : Fin m, Continuous (uTilde k t) := fun k ↦
    (hu_c1 k).continuous.comp (continuous_const.prodMk continuous_id)
  have hper_u : uTilde i t ξ = uTilde i t θ := by
    simpa [ξ, zsmul_eq_mul] using (hu_per i t ht).sub_zsmul_eq (x := θ) q
  have hper_U : anchoredAntideriv (uTilde i t) ξ = anchoredAntideriv (uTilde i t) θ := by
    simpa [ξ, zsmul_eq_mul] using
      (periodic_anchoredAntideriv (hu_cont i) (hu_per i t ht) (hu_mean i t ht)).sub_zsmul_eq
        (x := θ) q
  have hper_V : secondFastAntideriv T (uTilde i t) (uTilde j t) ξ =
      secondFastAntideriv T (uTilde i t) (uTilde j t) θ := by
    simpa [ξ, zsmul_eq_mul] using
      (periodic_secondFastAntideriv hT.ne' (hu_cont i) (hu_cont j) (hu_per i t ht) (hu_per j t ht)
        (hu_mean i t ht) (hu_mean j t ht)).sub_zsmul_eq (x := θ) q
  have hper_dU :
      fderiv ℝ (paramAnchoredAntideriv (Function.uncurry (uTilde i))) (t, ξ) (1, 0) =
        fderiv ℝ (paramAnchoredAntideriv (Function.uncurry (uTilde i))) (t, θ) (1, 0) := by
    rw [fderiv_paramAnchoredAntideriv_fst (hu_c1 i) t ξ,
      fderiv_paramAnchoredAntideriv_fst (hu_c1 i) t θ]
    have hcont_dt1 : Continuous (fun τ ↦ fderiv ℝ (Function.uncurry (uTilde i)) (t, τ) (1, 0)) :=
      ((hu_c1 i).continuous_fderiv one_ne_zero).comp
        (continuous_const.prodMk continuous_id) |>.clm_apply continuous_const
    have hp := periodic_anchoredAntideriv hcont_dt1
      (periodic_fstDeriv_of_contDiff (hu_c1 i) hI_diff (hu_per i) ht)
      (integral_fstDeriv_eq_zero_of_contDiff (hu_c1 i) hI_diff (hu_mean i) ht)
    simpa [ξ, zsmul_eq_mul] using hp.sub_zsmul_eq (x := θ) q
  have hper_dV :
      fderiv ℝ (paramAnchoredAntideriv (secondIntegrand T (uTilde i) (uTilde j))) (t, ξ) (1, 0) =
        fderiv ℝ (paramAnchoredAntideriv (secondIntegrand T (uTilde i) (uTilde j)))
          (t, θ) (1, 0) := by
    rw [fderiv_paramAnchoredAntideriv_fst (hw_c1 i j) t ξ,
      fderiv_paramAnchoredAntideriv_fst (hw_c1 i j) t θ]
    have hcont_dtw : Continuous (fun σ ↦ fderiv ℝ (secondIntegrand T (uTilde i) (uTilde j))
        (t, σ) (1, 0)) :=
      ((hw_c1 i j).continuous_fderiv one_ne_zero).comp
        (continuous_const.prodMk continuous_id) |>.clm_apply continuous_const
    have hper_dtw := periodic_fstDeriv_secondIntegrand hI_diff (hu_c1 i) (hu_c1 j)
      (hu_per i) (hu_per j) (hu_mean i) ht
    have hmean_w : ∀ s ∈ Set.Icc 0 tf, ∫ σ in (0 : ℝ)..T, secondIntegrand T (uTilde i) (uTilde j)
        (s, σ) = 0 := fun s _ ↦
      secondFastAntideriv_period_eq_zero hT.ne'
        ((hu_c1 i).continuous.comp (continuous_const.prodMk continuous_id))
        ((hu_c1 j).continuous.comp (continuous_const.prodMk continuous_id))
    have hmean_dtw := integral_fstDeriv_eq_zero_of_contDiff (hw_c1 i j) hI_diff hmean_w ht
    have hp := periodic_anchoredAntideriv hcont_dtw hper_dtw hmean_dtw
    simpa [ξ, zsmul_eq_mul] using hp.sub_zsmul_eq (x := θ) q
  have hderiv_U_eq : deriv (fun s ↦ anchoredAntideriv (uTilde i s) θ) t =
      fderiv ℝ (paramAnchoredAntideriv (Function.uncurry (uTilde i))) (t, θ) (1, 0) := by
    change deriv (fun s ↦ paramAnchoredAntideriv (Function.uncurry (uTilde i)) (s, θ)) t = _
    rw [(hasDerivAt_paramAnchoredAntideriv_left (hu_c1 i) t θ).deriv,
      fderiv_paramAnchoredAntideriv_fst (hu_c1 i) t θ]
  have hderiv_V_eq : deriv (fun s ↦ secondFastAntideriv T (uTilde i s) (uTilde j s) θ) t =
      fderiv ℝ (paramAnchoredAntideriv (secondIntegrand T (uTilde i) (uTilde j)))
        (t, θ) (1, 0) := by
    change deriv (fun s ↦ paramAnchoredAntideriv (secondIntegrand T (uTilde i) (uTilde j)) (s, θ))
      t = _
    rw [(hasDerivAt_paramAnchoredAntideriv_left (hw_c1 i j) t θ).deriv,
      fderiv_paramAnchoredAntideriv_fst (hw_c1 i j) t θ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (hper_u ▸ hsub_u).trans hψ_bound
  · exact (hper_U ▸ hsub_U).trans hψ_bound
  · exact (hper_V ▸ hsub_V).trans hψ_bound
  · rw [hderiv_U_eq, ← hper_dU]; exact hsub_dU.trans hψ_bound
  · rw [hderiv_V_eq, ← hper_dV]; exact hsub_dV.trans hψ_bound

end ParametricRegularity

section NearIdentityDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasDerivWithinAt_nearIdentityTransform_core {m : ℕ} {T ε : ℝ} (hε : 0 < ε)
    (b : Fin m → E → E) (hb : ∀ i, ContDiff ℝ 2 (b i))
    (uBar : Fin m → ℝ → ℝ) (uTilde : Fin m → ℝ → ℝ → ℝ)
    {I : Set ℝ} {t : ℝ}
    (hu_cont : ∀ i, Continuous (uTilde i t))
    (hu_mean : ∀ i, ∫ τ in (0 : ℝ)..T, uTilde i t τ = 0)
    (hdU : ∀ i, HasDerivAt (fun s ↦ anchoredAntideriv (uTilde i s) (s / ε))
      (deriv (fun s ↦ anchoredAntideriv (uTilde i s) (t / ε)) t + ε⁻¹ * uTilde i t (t / ε)) t)
    (hdV : ∀ i j, HasDerivAt (fun s ↦ secondFastAntideriv T (uTilde i s) (uTilde j s) (s / ε))
      (deriv (fun s ↦ secondFastAntideriv T (uTilde i s) (uTilde j s) (t / ε)) t +
        ε⁻¹ * (T⁻¹ * iteratedInteraction T (uTilde i t) (uTilde j t) -
          anchoredAntideriv (uTilde i t) (t / ε) * uTilde j t (t / ε))) t)
    {x : ℝ → E}
    (hx : HasDerivWithinAt x (oscillatoryAffineField b uBar uTilde ε t (x t)) I t) :
    HasDerivWithinAt (fun s ↦ nearIdentityTransform b uTilde T ε s (x s))
      (lieBracketAvgField b uBar uTilde T t (x t) +
        nearIdentityResidual b uBar uTilde T ε t (x t)) I t := by
  let x' : E := oscillatoryAffineField b uBar uTilde ε t (x t)
  have h1_term : ∀ i : Fin m, HasDerivWithinAt
      (fun s ↦ anchoredAntideriv (uTilde i s) (s / ε) • b i (x s))
      ((deriv (fun s ↦ anchoredAntideriv (uTilde i s) (t / ε)) t + ε⁻¹ * uTilde i t (t / ε)) •
          b i (x t) +
        anchoredAntideriv (uTilde i t) (t / ε) • fderiv ℝ (b i) (x t) x') I t := fun i ↦ by
    have hbi : HasDerivWithinAt (fun s ↦ b i (x s)) (fderiv ℝ (b i) (x t) x') I t :=
      (((hb i).of_le one_le_two).differentiable one_ne_zero (x t)).hasFDerivAt.comp_hasDerivWithinAt
        t hx
    exact ((hdU i).hasDerivWithinAt.smul hbi).congr_deriv (add_comm _ _)
  have h1_sum : HasDerivWithinAt
      (fun s ↦ Real.sqrt ε • ∑ i : Fin m, anchoredAntideriv (uTilde i s) (s / ε) • b i (x s))
      (Real.sqrt ε • ∑ i : Fin m,
        ((deriv (fun s ↦ anchoredAntideriv (uTilde i s) (t / ε)) t + ε⁻¹ * uTilde i t (t / ε)) •
            b i (x t) +
          anchoredAntideriv (uTilde i t) (t / ε) • fderiv ℝ (b i) (x t) x')) I t :=
    (HasDerivWithinAt.fun_sum fun i _ ↦ h1_term i).const_smul (Real.sqrt ε)
  have h2_term : ∀ i j : Fin m, HasDerivWithinAt
      (fun s ↦ secondFastAntideriv T (uTilde i s) (uTilde j s) (s / ε) •
        fderiv ℝ (b i) (x s) (b j (x s)))
      ((deriv (fun s ↦ secondFastAntideriv T (uTilde i s) (uTilde j s) (t / ε)) t +
          ε⁻¹ * (T⁻¹ * iteratedInteraction T (uTilde i t) (uTilde j t) -
            anchoredAntideriv (uTilde i t) (t / ε) * uTilde j t (t / ε))) •
          fderiv ℝ (b i) (x t) (b j (x t)) +
        secondFastAntideriv T (uTilde i t) (uTilde j t) (t / ε) •
          fderiv ℝ (fun w ↦ fderiv ℝ (b i) w (b j w)) (x t) x') I t := fun i j ↦ by
    have hg_diff : HasFDerivAt (fun w ↦ fderiv ℝ (b i) w (b j w))
        (fderiv ℝ (fun w ↦ fderiv ℝ (b i) w (b j w)) (x t)) (x t) :=
      (hasFDerivAt_fderiv_apply_of_contDiff (hb i) ((hb j).of_le one_le_two)
        (x t)).differentiableAt.hasFDerivAt
    have hg : HasDerivWithinAt (fun s ↦ fderiv ℝ (b i) (x s) (b j (x s)))
        (fderiv ℝ (fun w ↦ fderiv ℝ (b i) w (b j w)) (x t) x') I t :=
      hg_diff.comp_hasDerivWithinAt t hx
    exact ((hdV i j).hasDerivWithinAt.smul hg).congr_deriv (add_comm _ _)
  have h2_sum : HasDerivWithinAt
      (fun s ↦ ε • ∑ i : Fin m, ∑ j : Fin m,
        secondFastAntideriv T (uTilde i s) (uTilde j s) (s / ε) •
          fderiv ℝ (b i) (x s) (b j (x s)))
      (ε • ∑ i : Fin m, ∑ j : Fin m,
        ((deriv (fun s ↦ secondFastAntideriv T (uTilde i s) (uTilde j s) (t / ε)) t +
            ε⁻¹ * (T⁻¹ * iteratedInteraction T (uTilde i t) (uTilde j t) -
              anchoredAntideriv (uTilde i t) (t / ε) * uTilde j t (t / ε))) •
            fderiv ℝ (b i) (x t) (b j (x t)) +
          secondFastAntideriv T (uTilde i t) (uTilde j t) (t / ε) •
            fderiv ℝ (fun w ↦ fderiv ℝ (b i) w (b j w)) (x t) x')) I t :=
    (HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦
      h2_term i j).const_smul ε
  have htot := (hx.sub h1_sum).sub h2_sum
  refine htot.congr_deriv ?_
  have hsq_inv : Real.sqrt ε * ε⁻¹ = (Real.sqrt ε)⁻¹ := by
    have hs : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    have hmul : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
    calc
      Real.sqrt ε * ε⁻¹ = Real.sqrt ε * (Real.sqrt ε * Real.sqrt ε)⁻¹ := by rw [hmul]
      _ = (Real.sqrt ε)⁻¹ := by field_simp [hs]
  have hε_inv : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  have hε_sqinv : ε * (Real.sqrt ε)⁻¹ = Real.sqrt ε := by
    have hs : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    have hmul : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
    calc
      ε * (Real.sqrt ε)⁻¹ = (Real.sqrt ε * Real.sqrt ε) * (Real.sqrt ε)⁻¹ := by rw [hmul]
      _ = Real.sqrt ε := by field_simp [hs]
  have hx'_exp : x' = ∑ j : Fin m, uBar j t • b j (x t) +
      (Real.sqrt ε)⁻¹ • ∑ j : Fin m, uTilde j t (t / ε) • b j (x t) := by
    dsimp only [x']
    rw [oscillatoryAffineField_apply]
    simp only [oscillatoryControl_apply, add_smul, Finset.sum_add_distrib, smul_smul,
      Finset.smul_sum]
  have hlin1 : ∀ i : Fin m,
      fderiv ℝ (b i) (x t) x' =
        ∑ j : Fin m, uBar j t • fderiv ℝ (b i) (x t) (b j (x t)) +
          (Real.sqrt ε)⁻¹ • ∑ j : Fin m,
            uTilde j t (t / ε) • fderiv ℝ (b i) (x t) (b j (x t)) := fun i ↦ by
    rw [hx'_exp, map_add, map_sum, map_smul, map_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]
    · congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]
  have hlin2 : ∀ i j : Fin m,
      fderiv ℝ (fun w ↦ fderiv ℝ (b i) w (b j w)) (x t) x' =
        ∑ k : Fin m, uBar k t •
            fderiv ℝ (fun w ↦ fderiv ℝ (b i) w (b j w)) (x t) (b k (x t)) +
          (Real.sqrt ε)⁻¹ • ∑ k : Fin m, uTilde k t (t / ε) •
            fderiv ℝ (fun w ↦ fderiv ℝ (b i) w (b j w)) (x t) (b k (x t)) := fun i j ↦ by
    rw [hx'_exp, map_add, map_sum, map_smul, map_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul]
    · congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul]
  have hsq_mul_inv : Real.sqrt ε * (Real.sqrt ε)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hε).ne'
  have h_sw1 (a b : ℝ) : Real.sqrt ε * (a * ((Real.sqrt ε)⁻¹ * b)) = a * b := by
    rw [← mul_assoc, mul_comm (Real.sqrt ε) a, mul_assoc a, ← mul_assoc (Real.sqrt ε),
      hsq_mul_inv, one_mul]
  have h_sw2 (a b : ℝ) : ε * (a * ((Real.sqrt ε)⁻¹ * b)) = Real.sqrt ε * (a * b) := by
    rw [← mul_assoc, mul_comm ε a, mul_assoc a, ← mul_assoc ε, hε_sqinv,
      mul_left_comm a (Real.sqrt ε) b]
  rw [lieBracketAvgField_eq_sum_sub_directional b uBar hu_cont hu_mean (x t)]
  unfold nearIdentityResidual
  change x' - _ - _ = _
  simp_rw [hlin1, hlin2]
  rw [hx'_exp]
  simp only [add_smul, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.smul_sum, smul_smul, mul_sub, sub_smul]
  simp only [← mul_assoc, hsq_inv, hε_inv, one_mul]
  simp only [mul_assoc, h_sw1, h_sw2]
  abel

/-- Nonautonomous $C^1$ near-identity differential identity: along any trajectory $x$ of
$\dot{x}(t) = F_\varepsilon(t, x(t))$ on $I$, the second-order near-identity transform
satisfies $\dot{y}_2(t) = F_{\mathrm{avg}}(t, x(t)) + R_\varepsilon(t, x(t))$ within $I$. -/
theorem hasDerivWithinAt_nearIdentityTransform_nonautonomous {m : ℕ} {T ε : ℝ} (hε : 0 < ε)
    (b : Fin m → E → E) (hb : ∀ i, ContDiff ℝ 2 (b i))
    (uBar : Fin m → ℝ → ℝ) (uTilde : Fin m → ℝ → ℝ → ℝ)
    (hu_c1 : ∀ i, ContDiff ℝ 1 (Function.uncurry (uTilde i)))
    {I : Set ℝ} {t : ℝ}
    (hu_mean : ∀ i, ∫ τ in (0 : ℝ)..T, uTilde i t τ = 0)
    {x : ℝ → E}
    (hx : HasDerivWithinAt x (oscillatoryAffineField b uBar uTilde ε t (x t)) I t) :
    HasDerivWithinAt (fun s ↦ nearIdentityTransform b uTilde T ε s (x s))
      (lieBracketAvgField b uBar uTilde T t (x t) +
        nearIdentityResidual b uBar uTilde T ε t (x t)) I t := by
  have hu_cont : ∀ i : Fin m, Continuous (uTilde i t) := fun i ↦
    (hu_c1 i).continuous.comp (continuous_const.prodMk continuous_id)
  have hdU : ∀ i : Fin m,
      HasDerivAt (fun s ↦ anchoredAntideriv (uTilde i s) (s / ε))
        (deriv (fun s ↦ anchoredAntideriv (uTilde i s) (t / ε)) t + ε⁻¹ * uTilde i t (t / ε)) t :=
    fun i ↦ hasDerivAt_paramAnchoredAntideriv_div (hu_c1 i) t
  have hdV : ∀ i j : Fin m,
      HasDerivAt (fun s ↦ secondFastAntideriv T (uTilde i s) (uTilde j s) (s / ε))
        (deriv (fun s ↦ secondFastAntideriv T (uTilde i s) (uTilde j s) (t / ε)) t +
          ε⁻¹ * (T⁻¹ * iteratedInteraction T (uTilde i t) (uTilde j t) -
            anchoredAntideriv (uTilde i t) (t / ε) * uTilde j t (t / ε))) t := fun i j ↦
    hasDerivAt_paramAnchoredAntideriv_div
      (contDiff_secondIntegrand (T := T) (hu_c1 i) (hu_c1 j)) t
  exact hasDerivWithinAt_nearIdentityTransform_core hε b hb uBar uTilde hu_cont hu_mean hdU hdV hx

/-- Time-homogeneous continuous near-identity differential identity: for continuous
time-homogeneous profiles $\tilde{u}_i \colon \mathbb{R} \to \mathbb{R}$, along any trajectory
$x$ of $\dot{x}(t) = F_\varepsilon(t, x(t))$ on $I$, the second-order near-identity transform
satisfies $\dot{y}_2(t) = F_{\mathrm{avg}}(t, x(t)) + R_\varepsilon(t, x(t))$ within $I$. -/
theorem hasDerivWithinAt_nearIdentityTransform_hom {m : ℕ} {T ε : ℝ} (hε : 0 < ε)
    (b : Fin m → E → E) (hb : ∀ i, ContDiff ℝ 2 (b i))
    (uBar : Fin m → ℝ → ℝ) (uTilde : Fin m → ℝ → ℝ)
    (hu_cont : ∀ i, Continuous (uTilde i))
    (hu_mean : ∀ i, ∫ τ in (0 : ℝ)..T, uTilde i τ = 0)
    {I : Set ℝ} {t : ℝ}
    {x : ℝ → E}
    (hx : HasDerivWithinAt x
      (oscillatoryAffineField b uBar (fun i _ θ ↦ uTilde i θ) ε t (x t)) I t) :
    HasDerivWithinAt (fun s ↦ nearIdentityTransform b (fun i _ θ ↦ uTilde i θ) T ε s (x s))
      (lieBracketAvgField b uBar (fun i _ θ ↦ uTilde i θ) T t (x t) +
        nearIdentityResidual b uBar (fun i _ θ ↦ uTilde i θ) T ε t (x t)) I t := by
  have hdiv : HasDerivAt (fun s ↦ s / ε) ε⁻¹ t := by
    simpa only [one_div] using (hasDerivAt_id' t).div_const ε
  have hdU : ∀ i : Fin m,
      HasDerivAt (fun s ↦ anchoredAntideriv (uTilde i) (s / ε))
        (deriv (fun _ : ℝ ↦ anchoredAntideriv (uTilde i) (t / ε)) t + ε⁻¹ * uTilde i (t / ε)) t :=
    fun i ↦ by
      have hc := (hasDerivAt_anchoredAntideriv (hu_cont i) (t / ε)).comp t hdiv
      refine hc.congr_deriv ?_
      rw [deriv_const, zero_add, mul_comm]
  have hdV : ∀ i j : Fin m,
      HasDerivAt (fun s ↦ secondFastAntideriv T (uTilde i) (uTilde j) (s / ε))
        (deriv (fun _ : ℝ ↦ secondFastAntideriv T (uTilde i) (uTilde j) (t / ε)) t +
          ε⁻¹ * (T⁻¹ * iteratedInteraction T (uTilde i) (uTilde j) -
            anchoredAntideriv (uTilde i) (t / ε) * uTilde j (t / ε))) t := fun i j ↦ by
    have hc := (hasDerivAt_secondFastAntideriv T (hu_cont i) (hu_cont j) (t / ε)).comp t hdiv
    refine hc.congr_deriv ?_
    rw [deriv_const, zero_add, mul_comm]
  exact hasDerivWithinAt_nearIdentityTransform_core hε b hb uBar (fun i _ θ ↦ uTilde i θ)
    hu_cont hu_mean hdU hdV hx

end NearIdentityDerivative

section FiniteHorizonAveraging

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_sum_smul_le {m : ℕ} (c : Fin m → ℝ) (v : Fin m → E) {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hc : ∀ i, |c i| ≤ C₁) (hv : ∀ i, ‖v i‖ ≤ C₂) :
    ‖∑ i : Fin m, c i • v i‖ ≤ (m : ℝ) * C₁ * C₂ := by
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ i : Fin m, ‖c i • v i‖ = ∑ i : Fin m, |c i| * ‖v i‖ :=
      Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ _i : Fin m, C₁ * C₂ :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul (hc i) (hv i) (norm_nonneg _) hC₁
    _ = (m : ℝ) * C₁ * C₂ := by simp [mul_assoc]

private lemma norm_sum₂_smul_le {m : ℕ} (c : Fin m → Fin m → ℝ) (v : Fin m → Fin m → E)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hc : ∀ i j, |c i j| ≤ C₁) (hv : ∀ i j, ‖v i j‖ ≤ C₂) :
    ‖∑ i : Fin m, ∑ j : Fin m, c i j • v i j‖ ≤ (m : ℝ) ^ 2 * C₁ * C₂ := by
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ i : Fin m, ‖∑ j : Fin m, c i j • v i j‖
        ≤ ∑ _i : Fin m, (m : ℝ) * C₁ * C₂ :=
      Finset.sum_le_sum fun i _ ↦ norm_sum_smul_le (c i) (v i) hC₁ (hc i) (hv i)
    _ = (m : ℝ) ^ 2 * C₁ * C₂ := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, sq]; ring

private lemma norm_sum₃_smul_le {m : ℕ} (c : Fin m → Fin m → Fin m → ℝ)
    (v : Fin m → Fin m → Fin m → E) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hc : ∀ i j k, |c i j k| ≤ C₁) (hv : ∀ i j k, ‖v i j k‖ ≤ C₂) :
    ‖∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, c i j k • v i j k‖ ≤ (m : ℝ) ^ 3 * C₁ * C₂ := by
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ i : Fin m, ‖∑ j : Fin m, ∑ k : Fin m, c i j k • v i j k‖
        ≤ ∑ _i : Fin m, (m : ℝ) ^ 2 * C₁ * C₂ :=
      Finset.sum_le_sum fun i _ ↦ norm_sum₂_smul_le (c i) (v i) hC₁ (hc i) (hv i)
    _ = (m : ℝ) ^ 3 * C₁ * C₂ := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, pow_succ]; ring

omit [NormedSpace ℝ E] in
private lemma norm_sub₅_le (a b c d e : E) :
    ‖a - b - c - d - e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  linarith [norm_sub_le (a - b - c - d) e, norm_sub_le (a - b - c) d,
    norm_sub_le (a - b) c, norm_sub_le a b]

private lemma gurvitsLi_finiteHorizon_core {m : ℕ} {T tf : ℝ} (hT : 0 < T) (htf : 0 < tf)
    (b : Fin m → E → E) (hb : ∀ i, ContDiff ℝ 2 (b i))
    (uBar : Fin m → ℝ → ℝ) (uTilde : Fin m → ℝ → ℝ → ℝ)
    (Mbar Mu : ℝ) (hMbar_nn : 0 ≤ Mbar) (hMu_nn : 0 ≤ Mu)
    (huBar_bnd : ∀ i, ∀ t ∈ Set.Icc 0 tf, |uBar i t| ≤ Mbar)
    (hu_bnd : ∀ t ∈ Set.Icc 0 tf, ∀ θ : ℝ, ∀ i j : Fin m,
      |uTilde i t θ| ≤ Mu ∧
      |anchoredAntideriv (uTilde i t) θ| ≤ Mu ∧
      |secondFastAntideriv T (uTilde i t) (uTilde j t) θ| ≤ Mu ∧
      |deriv (fun s ↦ anchoredAntideriv (uTilde i s) θ) t| ≤ Mu ∧
      |deriv (fun s ↦ secondFastAntideriv T (uTilde i s) (uTilde j s) θ) t| ≤ Mu)
    (hnu_bnd : ∀ t ∈ Set.Icc 0 tf, ∀ i j : Fin m,
      |iteratedInteraction T (uTilde i t) (uTilde j t)| ≤ T * (Mu ^ 2))
    {x₀ : E} {z : ℝ → E} (hz0 : z 0 = x₀)
    (hz : ∀ t ∈ Set.Icc 0 tf,
      HasDerivWithinAt z (lieBracketAvgField b uBar uTilde T t (z t)) (Set.Icc 0 tf) t)
    (hy_deriv : ∀ ε > 0, ∀ x : ℝ → E,
      (∀ t ∈ Set.Icc 0 tf,
        HasDerivWithinAt x (oscillatoryAffineField b uBar uTilde ε t (x t)) (Set.Icc 0 tf) t) →
      ∀ t ∈ Set.Icc 0 tf,
        HasDerivWithinAt (fun s ↦ nearIdentityTransform b uTilde T ε s (x s))
          (lieBracketAvgField b uBar uTilde T t (x t) +
            nearIdentityResidual b uBar uTilde T ε t (x t)) (Set.Icc 0 tf) t) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ x : ℝ → E,
      x 0 = x₀ →
      (∀ t ∈ Set.Icc 0 tf,
        HasDerivWithinAt x (oscillatoryAffineField b uBar uTilde ε t (x t)) (Set.Icc 0 tf) t) →
      ∀ t ∈ Set.Icc 0 tf, ‖x t - z t‖ ≤ C * Real.sqrt ε := by
  have hz_cont : ContinuousOn z (Set.Icc 0 tf) := fun t ht ↦ (hz t ht).continuousWithinAt
  obtain ⟨δ, hδ_pos, B₀, B₁, B₂, hB₀_nn, hB₁_nn, hB₂_nn, htube⟩ :=
    exists_tube_bounds_of_contDiff b hb htf.le hz_cont
  let Mnu : ℝ := Mu ^ 2
  have hMnu_nn : 0 ≤ Mnu := sq_nonneg Mu
  let L : ℝ := (m : ℝ) * Mbar * B₁ + (m : ℝ) ^ 2 * Mnu * (B₂ * B₀ + B₁ ^ 2)
  have hL_nn : 0 ≤ L := by dsimp [L]; positivity
  let Kpos : ℝ := max L 1
  have hKpos_pos : 0 < Kpos := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  have hL_le_Kpos : L ≤ Kpos := le_max_left L 1
  let K₁ : ℝ := (m : ℝ) * Mu * B₀ + (m : ℝ) ^ 2 * Mu * (B₁ * B₀)
  let K₂ : ℝ := (m : ℝ) * Mu * B₀ + (m : ℝ) ^ 2 * Mu * Mbar * (B₁ * B₀) +
    (m : ℝ) ^ 2 * Mu * (B₁ * B₀) +
    (m : ℝ) ^ 3 * (Mu * Mbar + Mu ^ 2) * ((B₂ * B₀ + B₁ ^ 2) * B₀)
  let C : ℝ := K₁ + ((L * K₁ + K₂) / Kpos) * Real.exp (Kpos * tf) + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity
  let ε₀ : ℝ := min 1 (δ ^ 2 / (4 * C ^ 2))
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (div_pos (sq_pos_of_pos hδ_pos) (by positivity))
  refine ⟨ε₀, hε₀_pos, C, hC_pos, fun ε hε x hx0 hx ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_le1 : ε ≤ 1 := (hε.2.trans_le (min_le_left _ _)).le
  have hε_le_sqrt : ε ≤ Real.sqrt ε := by
    have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε_pos.le
    have hsqrt_le1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε_le1
    nlinarith [Real.sqrt_nonneg ε]
  have hCsqrt_lt : C * Real.sqrt ε < δ / 2 := by
    have hlt_sq : ε < δ ^ 2 / (4 * C ^ 2) := hε.2.trans_le (min_le_right _ _)
    have hsqrt_lt : Real.sqrt ε < δ / (2 * C) := by
      have hr : Real.sqrt (δ ^ 2 / (4 * C ^ 2)) = δ / (2 * C) := by
        rw [Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq hδ_pos.le,
          show 4 * C ^ 2 = (2 * C) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      rw [← hr]
      exact Real.sqrt_lt_sqrt hε_pos.le hlt_sq
    calc
      C * Real.sqrt ε < C * (δ / (2 * C)) := mul_lt_mul_of_pos_left hsqrt_lt hC_pos
      _ = δ / 2 := by field_simp [hC_pos.ne']
  have hstep2 : ∀ τ ∈ Set.Icc 0 tf, (∀ s ∈ Set.Icc 0 τ, ‖x s - z s‖ ≤ δ) →
      ∀ t ∈ Set.Icc 0 τ, ‖x t - z t‖ ≤ (C - 1) * Real.sqrt ε := by
    intro τ hτ hball
    let y₂ : ℝ → E := fun s ↦ nearIdentityTransform b uTilde T ε s (x s)
    let e₂ : ℝ → E := fun s ↦ y₂ s - z s
    have hfg_all : ∀ s ∈ Set.Icc 0 τ, ∀ i j : Fin m,
        ‖b i (x s)‖ ≤ B₀ ∧ ‖fderiv ℝ (b i) (x s) (b j (x s))‖ ≤ B₁ * B₀ := by
      intro s hs i j
      have hs_tf : s ∈ Set.Icc 0 tf := ⟨hs.1, hs.2.trans hτ.2⟩
      have hx_mem : x s ∈ Metric.closedBall (z s) δ :=
        Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hball s hs)
      refine ⟨(htube s hs_tf (x s) hx_mem i).1, (ContinuousLinearMap.le_opNorm _ _).trans ?_⟩
      exact mul_le_mul (htube s hs_tf (x s) hx_mem i).2.1 (htube s hs_tf (x s) hx_mem j).1
        (norm_nonneg _) hB₁_nn
    have hxy₂ : ∀ s ∈ Set.Icc 0 τ, ‖x s - y₂ s‖ ≤ K₁ * Real.sqrt ε := by
      intro s hs
      have hs_tf : s ∈ Set.Icc 0 tf := ⟨hs.1, hs.2.trans hτ.2⟩
      have hdiff_eq : x s - y₂ s =
          Real.sqrt ε • ∑ i : Fin m, anchoredAntideriv (uTilde i s) (s / ε) • b i (x s) +
            ε • ∑ i : Fin m, ∑ j : Fin m,
              secondFastAntideriv T (uTilde i s) (uTilde j s) (s / ε) •
                fderiv ℝ (b i) (x s) (b j (x s)) := by
        dsimp only [y₂]; rw [nearIdentityTransform_apply]; abel
      have hb1 : ‖Real.sqrt ε • ∑ i : Fin m, anchoredAntideriv (uTilde i s) (s / ε) •
          b i (x s)‖ ≤ (m : ℝ) * Mu * B₀ * Real.sqrt ε := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm (Real.sqrt ε)]
        exact mul_le_mul_of_nonneg_right
          (norm_sum_smul_le _ _ hMu_nn (fun i ↦ (hu_bnd s hs_tf (s / ε) i i).2.1)
            fun i ↦ (hfg_all s hs i i).1)
          (Real.sqrt_nonneg _)
      have hb2 : ‖ε • ∑ i : Fin m, ∑ j : Fin m,
          secondFastAntideriv T (uTilde i s) (uTilde j s) (s / ε) •
            fderiv ℝ (b i) (x s) (b j (x s))‖ ≤
          (m : ℝ) ^ 2 * Mu * (B₁ * B₀) * Real.sqrt ε := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, mul_comm ε]
        exact mul_le_mul
          (norm_sum₂_smul_le _ _ hMu_nn
            (fun i j ↦ (hu_bnd s hs_tf (s / ε) i j).2.2.1) fun i j ↦ (hfg_all s hs i j).2)
          hε_le_sqrt hε_pos.le (by positivity)
      rw [hdiff_eq]
      calc
        ‖_‖ ≤ _ := norm_add_le _ _
        _ ≤ (m : ℝ) * Mu * B₀ * Real.sqrt ε + (m : ℝ) ^ 2 * Mu * (B₁ * B₀) * Real.sqrt ε :=
          add_le_add hb1 hb2
        _ = K₁ * Real.sqrt ε := by dsimp [K₁]; ring
    have hR : ∀ s ∈ Set.Icc 0 τ,
        ‖nearIdentityResidual b uBar uTilde T ε s (x s)‖ ≤ K₂ * Real.sqrt ε := by
      intro s hs
      have hs_tf : s ∈ Set.Icc 0 tf := ⟨hs.1, hs.2.trans hτ.2⟩
      have hx_mem : x s ∈ Metric.closedBall (z s) δ :=
        Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hball s hs)
      have hDgb : ∀ i j k : Fin m,
          ‖fderiv ℝ (fun w ↦ fderiv ℝ (b i) w (b j w)) (x s) (b k (x s))‖ ≤
            (B₂ * B₀ + B₁ ^ 2) * B₀ := fun i j k ↦ by
        have hg_op : ‖fderiv ℝ (fun w ↦ fderiv ℝ (b i) w (b j w)) (x s)‖ ≤ B₂ * B₀ + B₁ ^ 2 := by
          refine (norm_fderiv_fderiv_apply_le (hb i) ((hb j).of_le one_le_two) (x s)).trans ?_
          have h1 : ‖fderiv ℝ (b i) (x s)‖ * ‖fderiv ℝ (b j) (x s)‖ ≤ B₁ ^ 2 := by
            rw [sq]
            exact mul_le_mul (htube s hs_tf (x s) hx_mem i).2.1
              (htube s hs_tf (x s) hx_mem j).2.1 (norm_nonneg _) hB₁_nn
          have h2 : ‖fderiv ℝ (fderiv ℝ (b i)) (x s)‖ * ‖b j (x s)‖ ≤ B₂ * B₀ :=
            mul_le_mul (htube s hs_tf (x s) hx_mem i).2.2 (htube s hs_tf (x s) hx_mem j).1
              (norm_nonneg _) hB₂_nn
          linarith
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hg_op (hfg_all s hs k k).1 (norm_nonneg _) (by positivity))
      have ht1 : ‖-(Real.sqrt ε • ∑ i : Fin m,
          deriv (fun r ↦ anchoredAntideriv (uTilde i r) (s / ε)) s • b i (x s))‖ ≤
          (m : ℝ) * Mu * B₀ * Real.sqrt ε := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          mul_comm (Real.sqrt ε)]
        exact mul_le_mul_of_nonneg_right
          (norm_sum_smul_le _ _ hMu_nn (fun i ↦ (hu_bnd s hs_tf (s / ε) i i).2.2.2.1)
            fun i ↦ (hfg_all s hs i i).1)
          (Real.sqrt_nonneg _)
      have ht2 : ‖Real.sqrt ε • ∑ i : Fin m, ∑ j : Fin m,
          (anchoredAntideriv (uTilde i s) (s / ε) * uBar j s) • fderiv ℝ (b i) (x s) (b j (x s))‖ ≤
          (m : ℝ) ^ 2 * (Mu * Mbar) * (B₁ * B₀) * Real.sqrt ε := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          mul_comm (Real.sqrt ε)]
        exact mul_le_mul_of_nonneg_right
          (norm_sum₂_smul_le _ _ (mul_nonneg hMu_nn hMbar_nn)
            (fun i j ↦ by
              rw [abs_mul]
              exact mul_le_mul (hu_bnd s hs_tf (s / ε) i i).2.1 (huBar_bnd j s hs_tf)
                (abs_nonneg _) hMu_nn)
            fun i j ↦ (hfg_all s hs i j).2)
          (Real.sqrt_nonneg _)
      have ht3 : ‖ε • ∑ i : Fin m, ∑ j : Fin m,
          deriv (fun r ↦ secondFastAntideriv T (uTilde i r) (uTilde j r) (s / ε)) s •
            fderiv ℝ (b i) (x s) (b j (x s))‖ ≤
          (m : ℝ) ^ 2 * Mu * (B₁ * B₀) * Real.sqrt ε := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, mul_comm ε]
        exact mul_le_mul
          (norm_sum₂_smul_le _ _ hMu_nn
            (fun i j ↦ (hu_bnd s hs_tf (s / ε) i j).2.2.2.2) fun i j ↦ (hfg_all s hs i j).2)
          hε_le_sqrt hε_pos.le (by positivity)
      have ht4 : ‖ε • ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
          (secondFastAntideriv T (uTilde i s) (uTilde j s) (s / ε) * uBar k s) •
            fderiv ℝ (fun w ↦ fderiv ℝ (b i) w (b j w)) (x s) (b k (x s))‖ ≤
          (m : ℝ) ^ 3 * (Mu * Mbar) * ((B₂ * B₀ + B₁ ^ 2) * B₀) * Real.sqrt ε := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, mul_comm ε]
        exact mul_le_mul
          (norm_sum₃_smul_le _ _ (mul_nonneg hMu_nn hMbar_nn)
            (fun i j k ↦ by
              rw [abs_mul]
              exact mul_le_mul (hu_bnd s hs_tf (s / ε) i j).2.2.1 (huBar_bnd k s hs_tf)
                (abs_nonneg _) hMu_nn)
            hDgb)
          hε_le_sqrt hε_pos.le (by positivity)
      have ht5 : ‖Real.sqrt ε • ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
          (secondFastAntideriv T (uTilde i s) (uTilde j s) (s / ε) * uTilde k s (s / ε)) •
            fderiv ℝ (fun w ↦ fderiv ℝ (b i) w (b j w)) (x s) (b k (x s))‖ ≤
          (m : ℝ) ^ 3 * Mu ^ 2 * ((B₂ * B₀ + B₁ ^ 2) * B₀) * Real.sqrt ε := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          mul_comm (Real.sqrt ε)]
        exact mul_le_mul_of_nonneg_right
          (norm_sum₃_smul_le _ _ (sq_nonneg Mu)
            (fun i j k ↦ by
              rw [abs_mul, sq]
              exact mul_le_mul (hu_bnd s hs_tf (s / ε) i j).2.2.1
                (hu_bnd s hs_tf (s / ε) k k).1 (abs_nonneg _) hMu_nn)
            hDgb)
          (Real.sqrt_nonneg _)
      unfold nearIdentityResidual
      calc
        ‖_‖ ≤ _ := norm_sub₅_le _ _ _ _ _
        _ ≤ (m : ℝ) * Mu * B₀ * Real.sqrt ε + (m : ℝ) ^ 2 * (Mu * Mbar) * (B₁ * B₀) * Real.sqrt ε +
              (m : ℝ) ^ 2 * Mu * (B₁ * B₀) * Real.sqrt ε +
              (m : ℝ) ^ 3 * (Mu * Mbar) * ((B₂ * B₀ + B₁ ^ 2) * B₀) * Real.sqrt ε +
              (m : ℝ) ^ 3 * Mu ^ 2 * ((B₂ * B₀ + B₁ ^ 2) * B₀) * Real.sqrt ε := by
          linarith [ht1, ht2, ht3, ht4, ht5]
        _ = K₂ * Real.sqrt ε := by dsimp [K₂]; ring
    have he₂_deriv : ∀ s ∈ Set.Icc 0 τ,
        HasDerivWithinAt e₂
          (lieBracketAvgField b uBar uTilde T s (x s) - lieBracketAvgField b uBar uTilde T s (z s) +
            nearIdentityResidual b uBar uTilde T ε s (x s)) (Set.Icc 0 tf) s := fun s hs ↦ by
      have hs_tf : s ∈ Set.Icc 0 tf := ⟨hs.1, hs.2.trans hτ.2⟩
      have hd := (hy_deriv ε hε_pos x hx s hs_tf).sub (hz s hs_tf)
      refine hd.congr_deriv ?_
      abel
    have he₂_right : ∀ s ∈ Set.Ico 0 τ,
        HasDerivWithinAt e₂
          (lieBracketAvgField b uBar uTilde T s (x s) - lieBracketAvgField b uBar uTilde T s (z s) +
            nearIdentityResidual b uBar uTilde T ε s (x s)) (Set.Ici s) s := fun s hs ↦ by
      have hsub : Set.Ico s tf ⊆ Set.Icc 0 tf :=
        Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_left hs.1)
      have hmem : Set.Icc 0 tf ∈ 𝓝[Set.Ici s] s :=
        Filter.mem_of_superset (Ico_mem_nhdsGE (hs.2.trans_le hτ.2)) hsub
      exact (he₂_deriv s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin hmem
    have he₂_cont : ContinuousOn e₂ (Set.Icc 0 τ) := fun s hs ↦
      (he₂_deriv s hs).continuousWithinAt.mono (Set.Icc_subset_Icc_right hτ.2)
    have he₂_0 : ‖e₂ 0‖ ≤ 0 := by simp [e₂, y₂, hx0, hz0]
    have he₂_bound : ∀ s ∈ Set.Ico 0 τ,
        ‖lieBracketAvgField b uBar uTilde T s (x s) - lieBracketAvgField b uBar uTilde T s (z s) +
            nearIdentityResidual b uBar uTilde T ε s (x s)‖ ≤
          Kpos * ‖e₂ s‖ + (L * K₁ + K₂) * Real.sqrt ε := by
      intro s hs
      have hs_icc : s ∈ Set.Icc 0 τ := ⟨hs.1, hs.2.le⟩
      have hs_tf : s ∈ Set.Icc 0 tf := ⟨hs.1, hs.2.le.trans hτ.2⟩
      have hdiff_F : ‖lieBracketAvgField b uBar uTilde T s (x s) -
          lieBracketAvgField b uBar uTilde T s (z s)‖ ≤ L * ‖x s - z s‖ := by
        have hconv : Convex ℝ (Metric.closedBall (z s) δ) := convex_closedBall (z s) δ
        refine hconv.norm_image_sub_le_of_norm_fderiv_le
          (fun w _ ↦
            (contDiff_lieBracketAvgField hb uBar uTilde T s).differentiable one_ne_zero w)
          (fun w hw ↦ norm_fderiv_lieBracketAvgField_le hb w hT hMbar_nn hMnu_nn hB₀_nn hB₁_nn
            hB₂_nn (fun i ↦ huBar_bnd i s hs_tf) (hnu_bnd s hs_tf)
            (fun i ↦ (htube s hs_tf w hw i).1)
            (fun i ↦ (htube s hs_tf w hw i).2.1)
            (fun i ↦ (htube s hs_tf w hw i).2.2))
          (Metric.mem_closedBall_self hδ_pos.le)
          (Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hball s hs_icc))
      have htri : ‖x s - z s‖ ≤ ‖e₂ s‖ + K₁ * Real.sqrt ε := by
        have hx_sub : x s - z s = e₂ s + (x s - y₂ s) := by dsimp only [e₂]; abel
        have hnx : ‖x s - z s‖ ≤ ‖e₂ s‖ + ‖x s - y₂ s‖ := by rw [hx_sub]; exact norm_add_le _ _
        linarith [hnx, hxy₂ s hs_icc]
      have hLK_le : L * ‖e₂ s‖ ≤ Kpos * ‖e₂ s‖ :=
        mul_le_mul_of_nonneg_right hL_le_Kpos (norm_nonneg (e₂ s))
      linarith [norm_add_le
          (lieBracketAvgField b uBar uTilde T s (x s) - lieBracketAvgField b uBar uTilde T s (z s))
          (nearIdentityResidual b uBar uTilde T ε s (x s)),
        hdiff_F, hR s hs_icc, mul_le_mul_of_nonneg_left htri hL_nn, hLK_le]
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le he₂_cont he₂_right he₂_0 he₂_bound
    intro t ht
    have hg_t := hgron t ht
    rw [sub_zero, gronwallBound_of_K_ne_0 hKpos_pos.ne'] at hg_t
    dsimp only at hg_t
    rw [zero_mul, zero_add] at hg_t
    have hexp_le : Real.exp (Kpos * t) - 1 ≤ Real.exp (Kpos * tf) := by
      have hm := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans hτ.2) hKpos_pos.le)
      linarith
    have he₂_le : ‖e₂ t‖ ≤ ((L * K₁ + K₂) / Kpos) * Real.exp (Kpos * tf) * Real.sqrt ε := by
      have hc_nn : 0 ≤ (L * K₁ + K₂) * Real.sqrt ε / Kpos := by positivity
      calc
        ‖e₂ t‖ ≤ ((L * K₁ + K₂) * Real.sqrt ε / Kpos) * (Real.exp (Kpos * t) - 1) := hg_t
        _ ≤ ((L * K₁ + K₂) * Real.sqrt ε / Kpos) * Real.exp (Kpos * tf) :=
          mul_le_mul_of_nonneg_left hexp_le hc_nn
        _ = ((L * K₁ + K₂) / Kpos) * Real.exp (Kpos * tf) * Real.sqrt ε := by ring
    have hxt_sub : x t - z t = e₂ t + (x t - y₂ t) := by dsimp only [e₂]; abel
    calc
      ‖x t - z t‖ ≤ ‖e₂ t‖ + ‖x t - y₂ t‖ := by rw [hxt_sub]; exact norm_add_le _ _
      _ ≤ ((L * K₁ + K₂) / Kpos) * Real.exp (Kpos * tf) * Real.sqrt ε + K₁ * Real.sqrt ε :=
        add_le_add he₂_le (hxy₂ t ht)
      _ = (C - 1) * Real.sqrt ε := by dsimp [C]; ring
  have hstay : ∀ t ∈ Set.Icc 0 tf, ‖x t - z t‖ ≤ δ := by
    by_contra hnot
    push Not at hnot
    let Tset : Set ℝ := {t ∈ Set.Icc 0 tf | δ ≤ ‖x t - z t‖}
    obtain ⟨tEx, htEx_mem, htEx_gt⟩ := hnot
    have hTset_ne : Tset.Nonempty := ⟨tEx, htEx_mem, htEx_gt.le⟩
    have hx_cont : ContinuousOn x (Set.Icc 0 tf) := fun t ht ↦ (hx t ht).continuousWithinAt
    have hnorm_cont : ContinuousOn (fun t ↦ ‖x t - z t‖) (Set.Icc 0 tf) :=
      (hx_cont.sub hz_cont).norm
    have hTset_closed : IsClosed Tset :=
      hnorm_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let tStar : ℝ := sInf Tset
    have htStar_mem : tStar ∈ Tset := hTset_closed.csInf_mem hTset_ne ⟨0, fun _ h ↦ h.1.1⟩
    have htStar_pos : 0 < tStar := by
      refine lt_of_le_of_ne htStar_mem.1.1 (fun h0 ↦ ?_)
      have h0norm : ‖x 0 - z 0‖ = 0 := by simp [hx0, hz0]
      linarith [h0 ▸ htStar_mem.2]
    have hlt_before : ∀ s ∈ Set.Ico 0 tStar, ‖x s - z s‖ < δ := fun s hs ↦ by
      by_contra hge
      exact (not_le_of_gt hs.2)
        (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans htStar_mem.1.2⟩, not_lt.mp hge⟩)
    have hle_at_star : ∀ s ∈ Set.Icc 0 tStar, ‖x s - z s‖ ≤ δ := by
      intro s hs
      rcases eq_or_lt_of_le hs.2 with rfl | hslt
      · have hc_ico : ContinuousWithinAt (fun r ↦ ‖x r - z r‖) (Set.Ico 0 tStar) tStar :=
          (hnorm_cont tStar htStar_mem.1).mono (Set.Ico_subset_Icc_self.trans
            (Set.Icc_subset_Icc_right htStar_mem.1.2))
        have hne : (𝓝[Set.Ico 0 tStar] tStar).NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT htStar_pos]; infer_instance
        exact le_of_tendsto hc_ico
          (eventually_nhdsWithin_of_forall fun r hr ↦ (hlt_before r hr).le)
      · exact (hlt_before s ⟨hs.1, hslt⟩).le
    have hcontra := hstep2 tStar htStar_mem.1 hle_at_star tStar ⟨htStar_mem.1.1, le_rfl⟩
    have hle_lt : δ ≤ (C - 1) * Real.sqrt ε := htStar_mem.2.trans hcontra
    linarith
  intro t ht
  exact (hstep2 tf ⟨htf.le, le_rfl⟩ hstay t ht).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

/-- Gurvits–Li finite-horizon $\mathcal{O}(\sqrt{\varepsilon})$ trajectory approximation theorem
for nonautonomous $C^1$, $T$-periodic, zero-mean fast dithers with continuous slow controls on
$[0, t_f]$ ($T > 0$, $t_f \ge 0$). -/
theorem gurvitsLi_finiteHorizon_nonautonomous {m : ℕ} {T tf : ℝ} (hT : 0 < T) (htf : 0 ≤ tf)
    (b : Fin m → E → E) (hb : ∀ i, ContDiff ℝ 2 (b i))
    (uBar : Fin m → ℝ → ℝ) (huBar : ∀ i, ContinuousOn (uBar i) (Set.Icc 0 tf))
    (uTilde : Fin m → ℝ → ℝ → ℝ)
    (hu_c1 : ∀ i, ContDiff ℝ 1 (Function.uncurry (uTilde i)))
    (hu_per : ∀ i, ∀ t ∈ Set.Icc 0 tf, Function.Periodic (uTilde i t) T)
    (hu_mean : ∀ i, ∀ t ∈ Set.Icc 0 tf, ∫ τ in (0 : ℝ)..T, uTilde i t τ = 0)
    (x₀ : E) (z : ℝ → E) (hz0 : z 0 = x₀)
    (hz : ∀ t ∈ Set.Icc 0 tf,
      HasDerivWithinAt z (lieBracketAvgField b uBar uTilde T t (z t)) (Set.Icc 0 tf) t) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ x : ℝ → E,
      x 0 = x₀ →
      (∀ t ∈ Set.Icc 0 tf,
        HasDerivWithinAt x (oscillatoryAffineField b uBar uTilde ε t (x t)) (Set.Icc 0 tf) t) →
      ∀ t ∈ Set.Icc 0 tf, ‖x t - z t‖ ≤ C * Real.sqrt ε := by
  rcases eq_or_lt_of_le htf with rfl | htf_pos
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun ε _hε x hx0 _ t ht ↦ ?_⟩
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    rw [ht0, hx0, hz0, sub_self, norm_zero]
    positivity
  · obtain ⟨Mu, hMu_nn, hu_bnd⟩ :=
      exists_nonautonomous_antideriv_bounds hT htf_pos hu_c1 hu_per hu_mean
    have hK_ne : (Set.Icc 0 tf).Nonempty := ⟨0, Set.left_mem_Icc.mpr htf_pos.le⟩
    let φBar : ℝ → ℝ := fun t ↦ ∑ i : Fin m, |uBar i t|
    have hφBar_cont : ContinuousOn φBar (Set.Icc 0 tf) := by
      have hsum : ∀ s : Finset (Fin m), ContinuousOn (fun t ↦ ∑ i ∈ s, |uBar i t|) (Set.Icc 0 tf) :=
        fun s ↦ s.induction_on (by simp [continuousOn_const])
          fun a s has ih ↦ by
            simp_rw [Finset.sum_insert has]
            exact ((huBar a).abs).add ih
      exact hsum Finset.univ
    obtain ⟨tMax, _, htMax⟩ := isCompact_Icc.exists_isMaxOn hK_ne hφBar_cont
    let Mbar : ℝ := φBar tMax
    have hMbar_nn : 0 ≤ Mbar :=
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (htMax (Set.left_mem_Icc.mpr htf_pos.le))
    have huBar_bnd : ∀ i, ∀ t ∈ Set.Icc 0 tf, |uBar i t| ≤ Mbar := fun i t ht ↦
      (Finset.single_le_sum (f := fun j : Fin m ↦ |uBar j t|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ i)).trans (htMax ht)
    have hnu_bnd : ∀ t ∈ Set.Icc 0 tf, ∀ i j : Fin m,
        |iteratedInteraction T (uTilde i t) (uTilde j t)| ≤ T * Mu ^ 2 := fun t ht i j ↦ by
      rw [iteratedInteraction_apply]
      have hU_cont : Continuous (anchoredAntideriv (uTilde i t)) :=
        continuous_iff_continuousAt.mpr fun θ ↦
          (hasDerivAt_anchoredAntideriv
            ((hu_c1 i).continuous.comp (continuous_const.prodMk continuous_id)) θ).continuousAt
      have h_int : IntervalIntegrable
          (fun θ ↦ anchoredAntideriv (uTilde i t) θ * uTilde j t θ) volume 0 T :=
        (hU_cont.mul
          ((hu_c1 j).continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable
          0 T
      calc
        |∫ θ in (0 : ℝ)..T, anchoredAntideriv (uTilde i t) θ * uTilde j t θ|
            ≤ ∫ θ in (0 : ℝ)..T, |anchoredAntideriv (uTilde i t) θ * uTilde j t θ| :=
          intervalIntegral.abs_integral_le_integral_abs hT.le
        _ ≤ ∫ _θ in (0 : ℝ)..T, Mu ^ 2 := by
          refine intervalIntegral.integral_mono_on hT.le h_int.abs intervalIntegrable_const
            fun θ _ ↦ ?_
          rw [abs_mul, sq]
          exact mul_le_mul (hu_bnd t ht θ i j).2.1 (hu_bnd t ht θ j j).1 (abs_nonneg _) hMu_nn
        _ = T * Mu ^ 2 := by simp [intervalIntegral.integral_const, smul_eq_mul]
    refine gurvitsLi_finiteHorizon_core hT htf_pos b hb uBar uTilde Mbar Mu hMbar_nn hMu_nn
      huBar_bnd hu_bnd hnu_bnd hz0 hz ?_
    intro ε hε x hx t ht
    exact hasDerivWithinAt_nearIdentityTransform_nonautonomous hε b hb uBar uTilde hu_c1
      (fun i ↦ hu_mean i t ht) (hx t ht)

/-- Gurvits–Li finite-horizon $\mathcal{O}(\sqrt{\varepsilon})$ trajectory approximation theorem
for continuous, $T$-periodic, zero-mean time-homogeneous fast dithers with continuous slow controls
on $[0, t_f]$ ($T > 0$, $t_f \ge 0$). -/
theorem gurvitsLi_finiteHorizon_hom {m : ℕ} {T tf : ℝ} (hT : 0 < T) (htf : 0 ≤ tf)
    (b : Fin m → E → E) (hb : ∀ i, ContDiff ℝ 2 (b i))
    (uBar : Fin m → ℝ → ℝ) (huBar : ∀ i, ContinuousOn (uBar i) (Set.Icc 0 tf))
    (uTilde : Fin m → ℝ → ℝ)
    (hu_cont : ∀ i, Continuous (uTilde i))
    (hu_per : ∀ i, Function.Periodic (uTilde i) T)
    (hu_mean : ∀ i, ∫ τ in (0 : ℝ)..T, uTilde i τ = 0)
    (x₀ : E) (z : ℝ → E) (hz0 : z 0 = x₀)
    (hz : ∀ t ∈ Set.Icc 0 tf,
      HasDerivWithinAt z (lieBracketAvgField b uBar (fun i _ θ ↦ uTilde i θ) T t (z t))
        (Set.Icc 0 tf) t) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ x : ℝ → E,
      x 0 = x₀ →
      (∀ t ∈ Set.Icc 0 tf,
        HasDerivWithinAt x (oscillatoryAffineField b uBar (fun i _ θ ↦ uTilde i θ) ε t (x t))
          (Set.Icc 0 tf) t) →
      ∀ t ∈ Set.Icc 0 tf, ‖x t - z t‖ ≤ C * Real.sqrt ε := by
  rcases eq_or_lt_of_le htf with rfl | htf_pos
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun ε _hε x hx0 _ t ht ↦ ?_⟩
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    rw [ht0, hx0, hz0, sub_self, norm_zero]
    positivity
  · have hK0T_ne : (Set.Icc 0 T).Nonempty := ⟨0, Set.left_mem_Icc.mpr hT.le⟩
    let φFast : ℝ → ℝ := fun θ ↦
      ∑ i : Fin m, |uTilde i θ| + ∑ i : Fin m, |anchoredAntideriv (uTilde i) θ| +
        ∑ i : Fin m, ∑ j : Fin m, |secondFastAntideriv T (uTilde i) (uTilde j) θ|
    have hφFast_cont : Continuous φFast := by
      have hU : ∀ i : Fin m, Continuous (anchoredAntideriv (uTilde i)) := fun i ↦
        continuous_iff_continuousAt.mpr fun θ ↦
          (hasDerivAt_anchoredAntideriv (hu_cont i) θ).continuousAt
      have hV : ∀ i j : Fin m, Continuous (secondFastAntideriv T (uTilde i) (uTilde j)) :=
        fun i j ↦ continuous_iff_continuousAt.mpr fun θ ↦
          (hasDerivAt_secondFastAntideriv T (hu_cont i) (hu_cont j) θ).continuousAt
      dsimp only [φFast]
      fun_prop
    obtain ⟨θMax, _, hθMax⟩ := isCompact_Icc.exists_isMaxOn hK0T_ne hφFast_cont.continuousOn
    let Mu : ℝ := φFast θMax
    have hMu_nn : 0 ≤ Mu :=
      (by dsimp only [φFast]; positivity : 0 ≤ φFast 0).trans (hθMax (Set.left_mem_Icc.mpr hT.le))
    have hu_bnd : ∀ t ∈ Set.Icc 0 tf, ∀ θ : ℝ, ∀ i j : Fin m,
        |uTilde i θ| ≤ Mu ∧ |anchoredAntideriv (uTilde i) θ| ≤ Mu ∧
        |secondFastAntideriv T (uTilde i) (uTilde j) θ| ≤ Mu ∧
        |deriv (fun _ : ℝ ↦ anchoredAntideriv (uTilde i) θ) t| ≤ Mu ∧
        |deriv (fun _ : ℝ ↦ secondFastAntideriv T (uTilde i) (uTilde j) θ) t| ≤ Mu := by
      intro _ _ θ i j
      let q : ℤ := ⌊θ / T⌋
      let ξ : ℝ := θ - (q : ℝ) * T
      have hξ_mem : ξ ∈ Set.Icc 0 T := by
        have hle : (q : ℝ) ≤ θ / T := Int.floor_le (θ / T)
        have hlt : θ / T < (q : ℝ) + 1 := Int.lt_floor_add_one (θ / T)
        exact ⟨by have := (le_div_iff₀ hT).mp hle; dsimp only [ξ]; linarith,
          by have := (div_lt_iff₀ hT).mp hlt; dsimp only [ξ]; linarith⟩
      have hφ_le : φFast ξ ≤ Mu := hθMax hξ_mem
      have hnn1 : 0 ≤ ∑ a : Fin m, |uTilde a ξ| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hnn2 : 0 ≤ ∑ a : Fin m, |anchoredAntideriv (uTilde a) ξ| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hnn3 : 0 ≤ ∑ a : Fin m, ∑ b : Fin m, |secondFastAntideriv T (uTilde a) (uTilde b) ξ| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hsub_u : |uTilde i ξ| ≤ φFast ξ := by
        have hk := Finset.single_le_sum (f := fun a : Fin m ↦ |uTilde a ξ|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
        dsimp only [φFast]; linarith
      have hsub_U : |anchoredAntideriv (uTilde i) ξ| ≤ φFast ξ := by
        have hk := Finset.single_le_sum (f := fun a : Fin m ↦ |anchoredAntideriv (uTilde a) ξ|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
        dsimp only [φFast]; linarith
      have hsub_V : |secondFastAntideriv T (uTilde i) (uTilde j) ξ| ≤ φFast ξ := by
        have hij := (Finset.single_le_sum
          (f := fun b : Fin m ↦ |secondFastAntideriv T (uTilde i) (uTilde b) ξ|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun a : Fin m ↦ ∑ b : Fin m,
            |secondFastAntideriv T (uTilde a) (uTilde b) ξ|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
        dsimp only [φFast]; linarith
      have hper_u : uTilde i ξ = uTilde i θ := by
        simpa [ξ, zsmul_eq_mul] using (hu_per i).sub_zsmul_eq (x := θ) q
      have hper_U : anchoredAntideriv (uTilde i) ξ = anchoredAntideriv (uTilde i) θ := by
        simpa [ξ, zsmul_eq_mul] using
          (periodic_anchoredAntideriv (hu_cont i) (hu_per i) (hu_mean i)).sub_zsmul_eq (x := θ) q
      have hper_V : secondFastAntideriv T (uTilde i) (uTilde j) ξ =
          secondFastAntideriv T (uTilde i) (uTilde j) θ := by
        simpa [ξ, zsmul_eq_mul] using
          (periodic_secondFastAntideriv hT.ne' (hu_cont i) (hu_cont j) (hu_per i) (hu_per j)
            (hu_mean i) (hu_mean j)).sub_zsmul_eq (x := θ) q
      refine ⟨(hper_u ▸ hsub_u).trans hφ_le, (hper_U ▸ hsub_U).trans hφ_le,
        (hper_V ▸ hsub_V).trans hφ_le, ?_, ?_⟩ <;> simp [hMu_nn]
    have hK_ne : (Set.Icc 0 tf).Nonempty := ⟨0, Set.left_mem_Icc.mpr htf_pos.le⟩
    let φBar : ℝ → ℝ := fun t ↦ ∑ i : Fin m, |uBar i t|
    have hφBar_cont : ContinuousOn φBar (Set.Icc 0 tf) := by
      have hsum : ∀ s : Finset (Fin m), ContinuousOn (fun t ↦ ∑ i ∈ s, |uBar i t|) (Set.Icc 0 tf) :=
        fun s ↦ s.induction_on (by simp [continuousOn_const])
          fun a s has ih ↦ by
            simp_rw [Finset.sum_insert has]
            exact ((huBar a).abs).add ih
      exact hsum Finset.univ
    obtain ⟨tMax, _, htMax⟩ := isCompact_Icc.exists_isMaxOn hK_ne hφBar_cont
    let Mbar : ℝ := φBar tMax
    have hMbar_nn : 0 ≤ Mbar :=
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (htMax (Set.left_mem_Icc.mpr htf_pos.le))
    have huBar_bnd : ∀ i, ∀ t ∈ Set.Icc 0 tf, |uBar i t| ≤ Mbar := fun i t ht ↦
      (Finset.single_le_sum (f := fun j : Fin m ↦ |uBar j t|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ i)).trans (htMax ht)
    have hnu_bnd : ∀ t ∈ Set.Icc 0 tf, ∀ i j : Fin m,
        |iteratedInteraction T (uTilde i) (uTilde j)| ≤ T * Mu ^ 2 := fun t ht i j ↦ by
      rw [iteratedInteraction_apply]
      have hU_cont : Continuous (anchoredAntideriv (uTilde i)) :=
        continuous_iff_continuousAt.mpr fun θ ↦
          (hasDerivAt_anchoredAntideriv (hu_cont i) θ).continuousAt
      have h_int : IntervalIntegrable
          (fun θ ↦ anchoredAntideriv (uTilde i) θ * uTilde j θ) volume 0 T :=
        (hU_cont.mul (hu_cont j)).intervalIntegrable 0 T
      calc
        |∫ θ in (0 : ℝ)..T, anchoredAntideriv (uTilde i) θ * uTilde j θ|
            ≤ ∫ θ in (0 : ℝ)..T, |anchoredAntideriv (uTilde i) θ * uTilde j θ| :=
          intervalIntegral.abs_integral_le_integral_abs hT.le
        _ ≤ ∫ _θ in (0 : ℝ)..T, Mu ^ 2 := by
          refine intervalIntegral.integral_mono_on hT.le h_int.abs intervalIntegrable_const
            fun θ _ ↦ ?_
          rw [abs_mul, sq]
          exact mul_le_mul (hu_bnd t ht θ i j).2.1 (hu_bnd t ht θ j j).1 (abs_nonneg _) hMu_nn
        _ = T * Mu ^ 2 := by simp [intervalIntegral.integral_const, smul_eq_mul]
    refine gurvitsLi_finiteHorizon_core hT htf_pos b hb uBar (fun i _ θ ↦ uTilde i θ) Mbar Mu
      hMbar_nn hMu_nn huBar_bnd hu_bnd hnu_bnd hz0 hz ?_
    intro ε hε x hx t ht
    exact hasDerivWithinAt_nearIdentityTransform_hom hε b hb uBar uTilde hu_cont hu_mean (hx t ht)

/-- Driftless time-homogeneous specialization of `PaperLib.ODE.gurvitsLi_finiteHorizon_hom`: when
$\bar{u}_i \equiv 0$ and $\tilde{u}_i$ is continuous, $T$-periodic, and zero-mean on $[0, T]$,
trajectories of $\dot{x} = F_\varepsilon^{\mathrm{hom}}(t, x)$ track trajectories of
$\dot{z} = F_{\mathrm{LB}}(z)$ within $\mathcal{O}(\sqrt{\varepsilon})$ on $[0, t_f]$. -/
theorem gurvitsLi_finiteHorizon_hom_driftless {m : ℕ} {T tf : ℝ} (hT : 0 < T) (htf : 0 ≤ tf)
    (b : Fin m → E → E) (hb : ∀ i, ContDiff ℝ 2 (b i))
    (uTilde : Fin m → ℝ → ℝ)
    (hu_cont : ∀ i, Continuous (uTilde i))
    (hu_per : ∀ i, Function.Periodic (uTilde i) T)
    (hu_mean : ∀ i, ∫ τ in (0 : ℝ)..T, uTilde i τ = 0)
    (x₀ : E) (z : ℝ → E) (hz0 : z 0 = x₀)
    (hz : ∀ t ∈ Set.Icc 0 tf,
      HasDerivWithinAt z (homLieBracketAvgField b uTilde T (z t)) (Set.Icc 0 tf) t) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ x : ℝ → E,
      x 0 = x₀ →
      (∀ t ∈ Set.Icc 0 tf,
        HasDerivWithinAt x (homOscillatoryAffineField b uTilde ε t (x t)) (Set.Icc 0 tf) t) →
      ∀ t ∈ Set.Icc 0 tf, ‖x t - z t‖ ≤ C * Real.sqrt ε := by
  have hz' : ∀ t ∈ Set.Icc 0 tf,
      HasDerivWithinAt z (lieBracketAvgField b (fun _ _ ↦ 0) (fun i _ θ ↦ uTilde i θ) T t (z t))
        (Set.Icc 0 tf) t := fun t ht ↦ by
    simpa only [lieBracketAvgField_driftless_eq_homLieBracketAvgField] using hz t ht
  obtain ⟨ε₀, hε₀, C, hC, hbound⟩ := gurvitsLi_finiteHorizon_hom hT htf b hb (fun _ _ ↦ 0)
    (fun _ ↦ continuousOn_const) uTilde hu_cont hu_per hu_mean x₀ z hz0 hz'
  refine ⟨ε₀, hε₀, C, hC, fun ε hε x hx0 hx t ht ↦ ?_⟩
  refine hbound ε hε x hx0 (fun s hs ↦ ?_) t ht
  simpa only [oscillatoryAffineField_driftless_eq_homOscillatoryAffineField] using hx s hs

end FiniteHorizonAveraging

end PaperLib.ODE
