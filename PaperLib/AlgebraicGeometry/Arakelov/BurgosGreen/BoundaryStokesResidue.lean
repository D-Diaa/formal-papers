module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Boundary Tube Residues and Pre-Log-Log Stokes Vanishing

In Gillet–Soulé arithmetic intersection theory, Green currents carry logarithmic singularities
modeled on $-\log|z|^2$, whose differential $d^c(-\log|z|^2)$ has unit residue along circles around
$D(\mathbb{C})$ and yields the Poincaré–Lelong Dirac current $\delta_D$ (Griffiths and Harris 1978,
*Principles of Algebraic Geometry*, Chapter 1, §1). On open quasi-projective varieties equipped
with Poincaré-type or Mumford good singular metrics along a normal-crossing divisor $D$, Chern
forms acquire iterated-logarithmic singularities outside smooth differential forms.

Following Burgos Gil, Kramer, and Kühn (2007, *Cohomological arithmetic Chow rings*, J. Inst. Math.
Jussieu 6, 1–172, §7.1–§7.2, Theorem 7.6 and Proposition 7.7), we establish:
1. Collar positivity, monotonicity, and $\lim_{r \to 0^+} (\log\log(1/r))^N / \log(1/r) = 0$.
2. Quantitative circle and multi-codimension normal-crossing boundary tube residue vanishing.
3. Distributional Stokes identity $[d\omega] = d[\omega]$ without origin Dirac residue.
4. Second-order Green reciprocity without inner cusp Wronskian defect.
5. Concrete witnesses ($-\log\log(1/r)$, $(\log\log(1/r))^2$, canonical BKK generator) and
   sharpness on $u_{\mathrm{log}}(r) = \log(1/r)$ recovering the $+\varphi(0)$ Dirac jump.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace AlgebraicGeometry.Arakelov.BurgosGreen.BoundaryStokesResidue

/-! ## Section 1: Iterated-Logarithmic Collar Gauges and Growth Asymptotics -/

/-- Canonical collar cutoff radius $r_{\mathrm{cusp}} = e^{-e} \in (0, 1)$. -/
noncomputable def cuspCutoffRadius : ℝ := Real.exp (-Real.exp 1)

/-- Logarithmic radial coordinate $\ell(r) = \log(1/r)$ near a normal-crossing divisor. -/
noncomputable def invLog (r : ℝ) : ℝ := Real.log (1 / r)

/-- Iterated-logarithmic radial coordinate $\ell_2(r) = \log\log(1/r)$ near a divisor. -/
noncomputable def iterLog (r : ℝ) : ℝ := Real.log (Real.log (1 / r))

/-- Order-$N$ pre-log-log radial weight $w_N(r) = (\log\log(1/r))^N / \log(1/r)$. -/
noncomputable def preLogLogWeight (N : ℕ) (r : ℝ) : ℝ := (iterLog r) ^ N / invLog r

/-- Positivity of the canonical collar cutoff radius $e^{-e} > 0$. -/
theorem cuspCutoffRadius_pos : 0 < cuspCutoffRadius := Real.exp_pos (-Real.exp 1)

/-- Strict upper bound $e^{-e} < 1$ on the canonical collar cutoff radius. -/
theorem cuspCutoffRadius_lt_one : cuspCutoffRadius < 1 := by
  unfold cuspCutoffRadius
  rw [Real.exp_lt_one_iff]
  linarith [Real.exp_pos 1]

/-- Strict inequality $1 < e = \exp(1)$. -/
private lemma one_lt_exp_one : (1 : ℝ) < Real.exp 1 := by simp

/-- At exponent $N = 0$, `preLogLogWeight` reduces to $1 / \log(1/r)$. -/
@[scoped simp]
theorem preLogLogWeight_zero (r : ℝ) : preLogLogWeight 0 r = 1 / invLog r := by
  simp [preLogLogWeight]

/-- Multiplicative step relation $w_{N+1}(r) = \ell_2(r) \cdot w_N(r)$. -/
theorem preLogLogWeight_succ (N : ℕ) (r : ℝ) :
    preLogLogWeight (N + 1) r = iterLog r * preLogLogWeight N r := by
  unfold preLogLogWeight
  rw [pow_succ']
  ring

/-- Multiplicative absorption $w_N(r) \cdot \ell_2(r)^K = w_{N+K}(r)$. -/
theorem preLogLogWeight_mul_iterLog_pow (N K : ℕ) (r : ℝ) :
    preLogLogWeight N r * (iterLog r) ^ K = preLogLogWeight (N + K) r := by
  unfold preLogLogWeight
  rw [pow_add]
  ring

/-- Value of $\log(1/r)$ at $r = e^{-e}$ equals $e$. -/
@[scoped simp]
theorem invLog_cuspCutoffRadius : invLog cuspCutoffRadius = Real.exp 1 := by
  unfold invLog cuspCutoffRadius
  rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]

/-- Value of $\log\log(1/r)$ at $r = e^{-e}$ equals $1$. -/
@[scoped simp]
theorem iterLog_cuspCutoffRadius : iterLog cuspCutoffRadius = 1 := by
  unfold iterLog
  change Real.log (invLog cuspCutoffRadius) = 1
  rw [invLog_cuspCutoffRadius, Real.log_exp]

/-- Value of `preLogLogWeight N` at $r = e^{-e}$ equals $e^{-1}$. -/
@[scoped simp]
theorem preLogLogWeight_cuspCutoffRadius (N : ℕ) :
    preLogLogWeight N cuspCutoffRadius = (Real.exp 1)⁻¹ := by
  unfold preLogLogWeight
  rw [iterLog_cuspCutoffRadius, invLog_cuspCutoffRadius, one_pow, one_div]

/-- On $(0, e^{-e}]$, the reciprocal radius satisfies $e^e \le 1/r$. -/
theorem exp_exp_one_le_one_div {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ cuspCutoffRadius) :
    Real.exp (Real.exp 1) ≤ 1 / r := by
  have hinv := one_div_le_one_div_of_le hr₀ hr₁
  have hcusp : 1 / cuspCutoffRadius = Real.exp (Real.exp 1) := by
    unfold cuspCutoffRadius
    rw [one_div, ← Real.exp_neg, neg_neg]
  rwa [hcusp] at hinv

/-- On $(0, e^{-e}]$, the logarithmic coordinate satisfies $e \le \log(1/r)$. -/
theorem exp_one_le_invLog {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ cuspCutoffRadius) :
    Real.exp 1 ≤ invLog r := by
  have hlog := Real.log_le_log (Real.exp_pos (Real.exp 1)) (exp_exp_one_le_one_div hr₀ hr₁)
  rwa [Real.log_exp] at hlog

/-- Strict inequality $1 < \log(1/r)$ across $(0, e^{-e}]$. -/
theorem one_lt_invLog {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ cuspCutoffRadius) : 1 < invLog r :=
  lt_of_lt_of_le one_lt_exp_one (exp_one_le_invLog hr₀ hr₁)

/-- Strict positivity $0 < \log(1/r)$ across $(0, e^{-e}]$. -/
theorem invLog_pos {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ cuspCutoffRadius) : 0 < invLog r :=
  lt_trans zero_lt_one (one_lt_invLog hr₀ hr₁)

/-- Across $(0, e^{-e}]$, the iterated logarithm satisfies $1 \le \log\log(1/r)$. -/
theorem one_le_iterLog {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ cuspCutoffRadius) : 1 ≤ iterLog r := by
  have hlog := Real.log_le_log (Real.exp_pos 1) (exp_one_le_invLog hr₀ hr₁)
  rwa [Real.log_exp] at hlog

/-- Strict positivity $0 < \log\log(1/r)$ across $(0, e^{-e}]$. -/
theorem iterLog_pos {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ cuspCutoffRadius) : 0 < iterLog r :=
  lt_of_lt_of_le zero_lt_one (one_le_iterLog hr₀ hr₁)

/-- Nonnegativity of `preLogLogWeight N r` across $(0, e^{-e}]$. -/
theorem preLogLogWeight_nonneg (N : ℕ) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ cuspCutoffRadius) :
    0 ≤ preLogLogWeight N r :=
  div_nonneg (pow_nonneg (le_of_lt (iterLog_pos hr₀ hr₁)) N) (le_of_lt (invLog_pos hr₀ hr₁))

/-- Monotonicity of $(\log\log(1/r))^N$ in the exponent $N$ across $(0, e^{-e}]$. -/
theorem iterLog_pow_mono {M N : ℕ} (hMN : M ≤ N) {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r ≤ cuspCutoffRadius) : (iterLog r) ^ M ≤ (iterLog r) ^ N :=
  pow_le_pow_right₀ (one_le_iterLog hr₀ hr₁) hMN

/-- Monotonicity of `preLogLogWeight N r` in the exponent $N$ across $(0, e^{-e}]$. -/
theorem preLogLogWeight_mono_exponent {M N : ℕ} (hMN : M ≤ N) {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r ≤ cuspCutoffRadius) : preLogLogWeight M r ≤ preLogLogWeight N r :=
  div_le_div_of_nonneg_right (iterLog_pow_mono hMN hr₀ hr₁) (le_of_lt (invLog_pos hr₀ hr₁))

/-- Exact radial derivative $\frac{d}{dr}\log(1/r) = -1/r$ for every $r \neq 0$. -/
theorem hasDerivAt_invLog {r : ℝ} (hr : r ≠ 0) : HasDerivAt invLog (-1 / r) r := by
  have hfun : invLog = fun x : ℝ => -Real.log x := by
    funext x
    simp [invLog]
  rw [hfun]
  exact (Real.hasDerivAt_log hr).neg.congr_deriv (by ring)

/-- Exact radial derivative $\frac{d}{dr}\log\log(1/r) = -\frac{1}{r \log(1/r)}$ across
$(0, e^{-e}]$. -/
theorem hasDerivAt_iterLog {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ cuspCutoffRadius) :
    HasDerivAt iterLog (-1 / (r * invLog r)) r := by
  have hr_ne : r ≠ 0 := ne_of_gt hr₀
  have hlog_ne : invLog r ≠ 0 := ne_of_gt (invLog_pos hr₀ hr₁)
  have hcomp := (Real.hasDerivAt_log hlog_ne).comp r (hasDerivAt_invLog hr_ne)
  exact hcomp.congr_deriv (by field_simp [hr_ne, hlog_ne])

/-- As $r \to 0^+$, $\log(1/r) \to +\infty$. -/
theorem tendsto_invLog_atTop :
    Filter.Tendsto invLog (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
  (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).congr (fun r => by simp [invLog, one_div])

/-- As $r \to 0^+$, $\log\log(1/r) \to +\infty$. -/
theorem tendsto_iterLog_atTop :
    Filter.Tendsto iterLog (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_invLog_atTop

/-- **Asymptotic vanishing of pre-log-log radial weights**: for every $N \in \mathbb{N}$,
$\lim_{\varepsilon \to 0^+} (\log\log(1/\varepsilon))^N / \log(1/\varepsilon) = 0$. -/
theorem tendsto_preLogLogWeight_zero (N : ℕ) :
    Filter.Tendsto (preLogLogWeight N) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hbase := Real.tendsto_pow_log_div_mul_add_atTop 1 0 N one_ne_zero
  have hsimp : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ N / x) Filter.atTop (nhds 0) :=
    hbase.congr (fun x => by ring)
  exact hsimp.comp tendsto_invLog_atTop

/-- Private squeeze helper deriving right-limit vanishing from a pre-log-log collar bound. -/
private lemma tendsto_zero_of_collar_weight_bound {r₀ : ℝ} (hr₀ : 0 < r₀)
    {N : ℕ} {K : ℝ} {f : ℝ → ℝ}
    (hbd : ∀ ε ∈ Set.Ioc 0 r₀, |f ε| ≤ K * preLogLogWeight N ε) :
    Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hupper : Filter.Tendsto (fun ε : ℝ => K * preLogLogWeight N ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (tendsto_preLogLogWeight_zero N).const_mul K
  have hnorm : Filter.Tendsto (fun ε : ℝ => |f ε|) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall (fun _ => abs_nonneg _)) ?_
    filter_upwards [Ioc_mem_nhdsGT hr₀] with ε hε
    exact hbd ε hε
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hnorm)

/-- Private antitone helper for $t \mapsto (\log t)^{k+1} / t$ on $[\exp(k+1), \infty)$. -/
private lemma pow_log_div_antitone_on_Icc (k : ℕ) {t₂ t₁ : ℝ}
    (ht₂ : Real.exp ((k + 1 : ℕ) : ℝ) ≤ t₂) (ht₁₂ : t₂ ≤ t₁) :
    (Real.log t₁) ^ (k + 1) / t₁ ≤ (Real.log t₂) ^ (k + 1) / t₂ := by
  let g : ℝ → ℝ := fun x => (Real.log x) ^ (k + 1) / x
  let g' : ℝ → ℝ := fun x =>
    (((k + 1 : ℕ) : ℝ) * (Real.log x) ^ k - (Real.log x) ^ (k + 1)) / x ^ 2
  have hexp_pos : 0 < Real.exp ((k + 1 : ℕ) : ℝ) := Real.exp_pos _
  have ht₂_pos : 0 < t₂ := lt_of_lt_of_le hexp_pos ht₂
  have hderiv_all : ∀ x ∈ Set.Icc t₂ t₁, HasDerivAt g (g' x) x := fun x hx => by
    have hx_ne : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ht₂_pos hx.1)
    have hd_pow : HasDerivAt (fun y : ℝ => (Real.log y) ^ (k + 1))
        ((((k + 1 : ℕ) : ℝ) * (Real.log x) ^ k) * x⁻¹) x :=
      (hasDerivAt_pow (k + 1) (Real.log x)).comp x (Real.hasDerivAt_log hx_ne)
    refine (hd_pow.div (hasDerivAt_id x) hx_ne).congr_deriv ?_
    dsimp [g']
    rw [inv_mul_cancel_right₀ hx_ne, mul_one]
  have hnonpos : ∀ x ∈ interior (Set.Icc t₂ t₁), g' x ≤ 0 := fun x hx => by
    have hlog_ge : ((k + 1 : ℕ) : ℝ) ≤ Real.log x := by
      have h1 := Real.log_le_log hexp_pos (le_trans ht₂ (interior_subset hx).1)
      rwa [Real.log_exp] at h1
    have hlog_nn : 0 ≤ Real.log x := le_trans (Nat.cast_nonneg (k + 1)) hlog_ge
    have hfac : ((k + 1 : ℕ) : ℝ) * (Real.log x) ^ k - (Real.log x) ^ (k + 1) =
        (Real.log x) ^ k * (((k + 1 : ℕ) : ℝ) - Real.log x) := by
      rw [pow_succ]
      ring
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg x)
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hlog_nn k) (sub_nonpos.mpr hlog_ge)
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₂ t₁)
    (fun x hx => (hderiv_all x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hderiv_all x (interior_subset hx)).hasDerivWithinAt)
    hnonpos ⟨le_rfl, ht₁₂⟩ ⟨ht₁₂, le_rfl⟩ ht₁₂

/-- **Radial monotonicity of pre-log-log weights**: for $0 < r_1 \le r_2 \le \exp(-\exp(N))$,
$w_N(r_1) \le w_N(r_2)$. -/
theorem preLogLogWeight_mono_radius {N : ℕ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (h₁₂ : r₁ ≤ r₂) (hr₂ : r₂ ≤ Real.exp (-Real.exp (N : ℝ))) :
    preLogLogWeight N r₁ ≤ preLogLogWeight N r₂ := by
  have hr₂_pos : 0 < r₂ := lt_of_lt_of_le hr₁ h₁₂
  have hrec₂ : Real.exp (Real.exp (N : ℝ)) ≤ 1 / r₂ := by
    have hinv := one_div_le_one_div_of_le hr₂_pos hr₂
    rwa [one_div, ← Real.exp_neg, neg_neg] at hinv
  have ht₂ : Real.exp (N : ℝ) ≤ invLog r₂ := by
    unfold invLog
    have hlog := Real.log_le_log (Real.exp_pos _) hrec₂
    rwa [Real.log_exp] at hlog
  have ht₁₂ : invLog r₂ ≤ invLog r₁ :=
    Real.log_le_log (one_div_pos.mpr hr₂_pos) (one_div_le_one_div_of_le hr₁ h₁₂)
  cases N with
  | zero =>
    simp only [preLogLogWeight_zero]
    exact one_div_le_one_div_of_le (lt_of_lt_of_le (Real.exp_pos _) ht₂) ht₁₂
  | succ k =>
    exact pow_log_div_antitone_on_Icc k ht₂ ht₁₂

/-! ## Section 2: Polar Circle Integrals and Pre-Log-Log Radial Growth Bounds -/

/-- Polar circle integral $\int_0^{2\pi} \alpha_\theta(\varepsilon, \theta)\,\varepsilon\,d\theta$
of a real-valued function $\alpha_\theta : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ at radius
$\varepsilon$. -/
noncomputable def boundaryCircleFlux (α_θ : ℝ → ℝ → ℝ) (ε : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), α_θ ε θ * ε

/-- Defines the Burgos–Kramer–Kühn pre-log-log tangential $1$-form growth condition on a polar
collar $(0, r_0] \times [0, 2\pi]$. -/
def HasPreLogLogTangentialBound (r₀ : ℝ) (N : ℕ) (C : ℝ) (α_θ : ℝ → ℝ → ℝ) : Prop :=
  0 < r₀ ∧ r₀ ≤ cuspCutoffRadius ∧ 0 ≤ C ∧
    ∀ ε ∈ Set.Ioc 0 r₀, ∀ θ ∈ Set.Icc 0 (2 * Real.pi),
      |α_θ ε θ| ≤ C * ((Real.log (Real.log (1 / ε))) ^ N / (ε * Real.log (1 / ε)))

/-- Unfolding characterization of `HasPreLogLogTangentialBound`. -/
@[scoped simp]
theorem hasPreLogLogTangentialBound_iff {r₀ : ℝ} {N : ℕ} {C : ℝ} {α_θ : ℝ → ℝ → ℝ} :
    HasPreLogLogTangentialBound r₀ N C α_θ ↔
      0 < r₀ ∧ r₀ ≤ cuspCutoffRadius ∧ 0 ≤ C ∧
        ∀ ε ∈ Set.Ioc 0 r₀, ∀ θ ∈ Set.Icc 0 (2 * Real.pi),
          |α_θ ε θ| ≤ C * ((Real.log (Real.log (1 / ε))) ^ N / (ε * Real.log (1 / ε))) :=
  Iff.rfl

/-- At degenerate radius $\varepsilon = 0$, the boundary circle flux vanishes identically. -/
@[scoped simp]
theorem boundaryCircleFlux_zero_radius (α_θ : ℝ → ℝ → ℝ) : boundaryCircleFlux α_θ 0 = 0 := by
  simp [boundaryCircleFlux]

/-- The zero tangential $1$-form has zero boundary circle flux at every radius. -/
@[scoped simp]
theorem boundaryCircleFlux_zero_form (ε : ℝ) : boundaryCircleFlux (fun _ _ => 0) ε = 0 := by
  simp [boundaryCircleFlux]

/-- For angularly constant forms, `boundaryCircleFlux` equals $2\pi\varepsilon f(\varepsilon)$. -/
theorem boundaryCircleFlux_const_angle (f : ℝ → ℝ) (ε : ℝ) :
    boundaryCircleFlux (fun r _ => f r) ε = 2 * Real.pi * ε * f ε := by
  unfold boundaryCircleFlux
  rw [intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  ring

/-- Homogeneity of `boundaryCircleFlux` under real scalar multiplication. -/
theorem boundaryCircleFlux_smul (c : ℝ) (α_θ : ℝ → ℝ → ℝ) (ε : ℝ) :
    boundaryCircleFlux (fun r θ => c * α_θ r θ) ε = c * boundaryCircleFlux α_θ ε := by
  unfold boundaryCircleFlux
  have hrew : (fun θ : ℝ => c * α_θ ε θ * ε) = (fun θ : ℝ => c * (α_θ ε θ * ε)) := by
    funext θ
    ring
  rw [hrew, intervalIntegral.integral_const_mul]

/-- Negation covariance of `boundaryCircleFlux`. -/
theorem boundaryCircleFlux_neg (α_θ : ℝ → ℝ → ℝ) (ε : ℝ) :
    boundaryCircleFlux (fun r θ => -α_θ r θ) ε = -boundaryCircleFlux α_θ ε := by
  simpa using boundaryCircleFlux_smul (-1) α_θ ε

/-- Additivity of `boundaryCircleFlux` on angularly integrable tangential $1$-forms. -/
theorem boundaryCircleFlux_add {α_θ β_θ : ℝ → ℝ → ℝ} {ε : ℝ}
    (hα : IntervalIntegrable (fun θ => α_θ ε θ) MeasureTheory.volume 0 (2 * Real.pi))
    (hβ : IntervalIntegrable (fun θ => β_θ ε θ) MeasureTheory.volume 0 (2 * Real.pi)) :
    boundaryCircleFlux (fun r θ => α_θ r θ + β_θ r θ) ε =
      boundaryCircleFlux α_θ ε + boundaryCircleFlux β_θ ε := by
  unfold boundaryCircleFlux
  have hrew : (fun θ : ℝ => (α_θ ε θ + β_θ ε θ) * ε) =
      (fun θ : ℝ => α_θ ε θ * ε + β_θ ε θ * ε) := by
    funext θ
    ring
  rw [hrew]
  exact intervalIntegral.integral_add (hα.mul_const ε) (hβ.mul_const ε)

/-- The zero tangential form satisfies `HasPreLogLogTangentialBound` with $C = 0$. -/
theorem hasPreLogLogTangentialBound_zero {r₀ : ℝ} (hr₀ : 0 < r₀) (hle : r₀ ≤ cuspCutoffRadius)
    (N : ℕ) : HasPreLogLogTangentialBound r₀ N 0 (fun _ _ => 0) :=
  ⟨hr₀, hle, le_rfl, fun _ _ _ _ => by simp⟩

/-- Restriction of `HasPreLogLogTangentialBound` to a smaller collar radius $0 < r_1 \le r_0$. -/
theorem HasPreLogLogTangentialBound.mono_radius {r₀ r₁ : ℝ} {N : ℕ} {C : ℝ} {α_θ : ℝ → ℝ → ℝ}
    (h : HasPreLogLogTangentialBound r₀ N C α_θ) (hr₁ : 0 < r₁) (hle : r₁ ≤ r₀) :
    HasPreLogLogTangentialBound r₁ N C α_θ :=
  ⟨hr₁, le_trans hle h.2.1, h.2.2.1, fun ε hε θ hθ => h.2.2.2 ε ⟨hε.1, le_trans hε.2 hle⟩ θ hθ⟩

/-- Relaxation of `HasPreLogLogTangentialBound` to $N \le M$ and $C \le C'$. -/
theorem HasPreLogLogTangentialBound.mono_params {r₀ : ℝ} {N M : ℕ} {C C' : ℝ} {α_θ : ℝ → ℝ → ℝ}
    (h : HasPreLogLogTangentialBound r₀ N C α_θ) (hNM : N ≤ M) (hCC' : C ≤ C') :
    HasPreLogLogTangentialBound r₀ M C' α_θ := by
  rcases h with ⟨hr₀, hr₀_cusp, hC, hbd⟩
  refine ⟨hr₀, hr₀_cusp, le_trans hC hCC', fun ε hε θ hθ => ?_⟩
  have hε_cusp : ε ≤ cuspCutoffRadius := le_trans hε.2 hr₀_cusp
  have hden_pos : 0 < ε * Real.log (1 / ε) := mul_pos hε.1 (invLog_pos hε.1 hε_cusp)
  have hpow := iterLog_pow_mono hNM hε.1 hε_cusp
  have hfrac_nn : 0 ≤ (Real.log (Real.log (1 / ε))) ^ M / (ε * Real.log (1 / ε)) :=
    div_nonneg (pow_nonneg (le_of_lt (iterLog_pos hε.1 hε_cusp)) M) (le_of_lt hden_pos)
  have h1 := le_trans (hbd ε hε θ hθ)
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow (le_of_lt hden_pos)) hC)
  exact le_trans h1 (mul_le_mul_of_nonneg_right hCC' hfrac_nn)

/-- Scalar multiplication closure of pre-log-log tangential forms. -/
theorem HasPreLogLogTangentialBound.smul {r₀ : ℝ} {N : ℕ} {C : ℝ} {α_θ : ℝ → ℝ → ℝ}
    (h : HasPreLogLogTangentialBound r₀ N C α_θ) (c : ℝ) :
    HasPreLogLogTangentialBound r₀ N (|c| * C) (fun r θ => c * α_θ r θ) := by
  rcases h with ⟨hr₀, hr₀_cusp, hC, hbd⟩
  refine ⟨hr₀, hr₀_cusp, mul_nonneg (abs_nonneg c) hC, ?_⟩
  intro ε hε θ hθ
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbd ε hε θ hθ) (abs_nonneg c)

/-- Negation closure of pre-log-log tangential forms. -/
theorem HasPreLogLogTangentialBound.neg {r₀ : ℝ} {N : ℕ} {C : ℝ} {α_θ : ℝ → ℝ → ℝ}
    (h : HasPreLogLogTangentialBound r₀ N C α_θ) :
    HasPreLogLogTangentialBound r₀ N C (fun r θ => -α_θ r θ) := by
  simpa using h.smul (-1)

/-- Additive closure of pre-log-log tangential forms with exponent $\max(N_1, N_2)$ and constant
$C_1 + C_2$. -/
theorem HasPreLogLogTangentialBound.add {r₀ : ℝ} {N₁ N₂ : ℕ} {C₁ C₂ : ℝ}
    {α_θ β_θ : ℝ → ℝ → ℝ}
    (hα : HasPreLogLogTangentialBound r₀ N₁ C₁ α_θ)
    (hβ : HasPreLogLogTangentialBound r₀ N₂ C₂ β_θ) :
    HasPreLogLogTangentialBound r₀ (max N₁ N₂) (C₁ + C₂)
      (fun r θ => α_θ r θ + β_θ r θ) := by
  have hα' := hα.mono_params (le_max_left N₁ N₂) le_rfl
  have hβ' := hβ.mono_params (le_max_right N₁ N₂) le_rfl
  refine ⟨hα'.1, hα'.2.1, add_nonneg hα'.2.2.1 hβ'.2.2.1, ?_⟩
  intro ε hε θ hθ
  refine le_trans (abs_add_le _ _) ?_
  rw [add_mul]
  exact add_le_add (hα'.2.2.2 ε hε θ hθ) (hβ'.2.2.2 ε hε θ hθ)

/-- Module closure over pre-log-log functions (Burgos Gil, Kramer, and Kühn 2007, §7.1):
multiplying by $g$ with $|g(\varepsilon, \theta)| \le M (\log\log(1/\varepsilon))^K$ produces a
pre-log-log tangential form of order $N + K$ and constant $M C$. -/
theorem HasPreLogLogTangentialBound.mul_iterLog_bounded {r₀ : ℝ} {N K : ℕ} {C M : ℝ}
    {α_θ g : ℝ → ℝ → ℝ}
    (hα : HasPreLogLogTangentialBound r₀ N C α_θ) (hM : 0 ≤ M)
    (hg : ∀ ε ∈ Set.Ioc 0 r₀, ∀ θ ∈ Set.Icc 0 (2 * Real.pi),
      |g ε θ| ≤ M * (Real.log (Real.log (1 / ε))) ^ K) :
    HasPreLogLogTangentialBound r₀ (N + K) (M * C) (fun r θ => g r θ * α_θ r θ) := by
  rcases hα with ⟨hr₀, hr₀_cusp, hC, hbd⟩
  refine ⟨hr₀, hr₀_cusp, mul_nonneg hM hC, ?_⟩
  intro ε hε θ hθ
  rw [abs_mul]
  have hprod := mul_le_mul (hg ε hε θ hθ) (hbd ε hε θ hθ) (abs_nonneg _)
    (mul_nonneg hM (pow_nonneg (le_of_lt (iterLog_pos hε.1 (le_trans hε.2 hr₀_cusp))) K))
  have hident : (M * (Real.log (Real.log (1 / ε))) ^ K) *
        (C * ((Real.log (Real.log (1 / ε))) ^ N / (ε * Real.log (1 / ε)))) =
      (M * C) * ((Real.log (Real.log (1 / ε))) ^ (N + K) / (ε * Real.log (1 / ε))) := by
    rw [pow_add]
    ring
  rwa [hident] at hprod

/-! ## Section 3: Asymptotic Vanishing of Polar Circle Integrals and Polyradius Sums -/

/-- Private circle-flux bound from a pointwise tangential estimate at a single positive radius. -/
private lemma abs_boundaryCircleFlux_le_of_radius_bound {α_θ : ℝ → ℝ → ℝ} {ε : ℝ}
    (hε_pos : 0 < ε) {N : ℕ} {C : ℝ}
    (hpt_bd : ∀ θ ∈ Set.Icc 0 (2 * Real.pi),
      |α_θ ε θ| ≤ C * ((Real.log (Real.log (1 / ε))) ^ N / (ε * Real.log (1 / ε)))) :
    |boundaryCircleFlux α_θ ε| ≤
      2 * Real.pi * C * ((Real.log (Real.log (1 / ε))) ^ N / Real.log (1 / ε)) := by
  unfold boundaryCircleFlux
  have htwo_pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hε_ne : ε ≠ 0 := ne_of_gt hε_pos
  have hpt : ∀ θ ∈ Set.uIoc 0 (2 * Real.pi), ‖α_θ ε θ * ε‖ ≤ C * preLogLogWeight N ε := by
    intro θ hθ
    rw [Set.uIoc_of_le htwo_pi_nn] at hθ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hε_pos]
    have hmul := mul_le_mul_of_nonneg_right (hpt_bd θ ⟨le_of_lt hθ.1, hθ.2⟩) (le_of_lt hε_pos)
    have hcancel : C * ((Real.log (Real.log (1 / ε))) ^ N / (ε * Real.log (1 / ε))) * ε =
        C * preLogLogWeight N ε := by
      unfold preLogLogWeight iterLog invLog
      field_simp [hε_ne]
    rwa [hcancel] at hmul
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg htwo_pi_nn] at hint
  have hrhs : (C * preLogLogWeight N ε) * (2 * Real.pi) =
      2 * Real.pi * C * ((Real.log (Real.log (1 / ε))) ^ N / Real.log (1 / ε)) := by
    unfold preLogLogWeight iterLog invLog
    ring
  rwa [hrhs] at hint

/-- Pointwise arc-element cancellation $|\alpha_\theta(\varepsilon, \theta)\,\varepsilon| \le
C\,w_N(\varepsilon)$ on $(0, r_0] \times [0, 2\pi]$. -/
theorem abs_tangential_arc_le_of_preLogLog {r₀ : ℝ} {N : ℕ} {C : ℝ} {α_θ : ℝ → ℝ → ℝ}
    (h : HasPreLogLogTangentialBound r₀ N C α_θ) {ε θ : ℝ}
    (hε : ε ∈ Set.Ioc 0 r₀) (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) :
    |α_θ ε θ * ε| ≤ C * preLogLogWeight N ε := by
  have hε_ne : ε ≠ 0 := ne_of_gt hε.1
  rw [abs_mul, abs_of_pos hε.1]
  have hmul := mul_le_mul_of_nonneg_right (h.2.2.2 ε hε θ hθ) (le_of_lt hε.1)
  have hcancel : C * ((Real.log (Real.log (1 / ε))) ^ N / (ε * Real.log (1 / ε))) * ε =
      C * preLogLogWeight N ε := by
    unfold preLogLogWeight iterLog invLog
    field_simp [hε_ne]
  rwa [hcancel] at hmul

/-- Quantitative upper bound on `|boundaryCircleFlux α_θ ε|` for a function satisfying
`HasPreLogLogTangentialBound` at radius $\varepsilon \in (0, r_0]$. -/
theorem abs_boundaryCircleFlux_le_of_preLogLog {r₀ : ℝ} {N : ℕ} {C : ℝ} {α_θ : ℝ → ℝ → ℝ}
    (h : HasPreLogLogTangentialBound r₀ N C α_θ) {ε : ℝ} (hε : ε ∈ Set.Ioc 0 r₀) :
    |boundaryCircleFlux α_θ ε| ≤
      2 * Real.pi * C * ((Real.log (Real.log (1 / ε))) ^ N / Real.log (1 / ε)) :=
  abs_boundaryCircleFlux_le_of_radius_bound hε.1 (h.2.2.2 ε hε)

/-- **Main Theorem 1b (Asymptotic Boundary Circle Residue Vanishing, BKK Prop. 7.7(1))**. -/
theorem tendsto_boundaryCircleFlux_zero_of_preLogLog {r₀ : ℝ} {N : ℕ} {C : ℝ} {α_θ : ℝ → ℝ → ℝ}
    (h : HasPreLogLogTangentialBound r₀ N C α_θ) :
    Filter.Tendsto (boundaryCircleFlux α_θ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  tendsto_zero_of_collar_weight_bound h.1 (fun _ hε => abs_boundaryCircleFlux_le_of_preLogLog h hε)

/-- Finite sum over $j \in \mathrm{Fin}\,m$ of the polar circle integrals
`boundaryCircleFlux (face j ε) (ε j)` at radii $\varepsilon : \mathrm{Fin}\,m \to \mathbb{R}$. -/
noncomputable def normalCrossingTubeFlux {m : ℕ}
    (face : Fin m → (Fin m → ℝ) → ℝ → ℝ → ℝ) (ε : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, boundaryCircleFlux (face j ε) (ε j)

/-- In codimension $m = 0$, the normal-crossing boundary tube flux vanishes. -/
@[scoped simp]
theorem normalCrossingTubeFlux_zero_codim (face : Fin 0 → (Fin 0 → ℝ) → ℝ → ℝ → ℝ)
    (ε : Fin 0 → ℝ) : normalCrossingTubeFlux face ε = 0 := by
  simp [normalCrossingTubeFlux]

/-- Defines the multi-codimension normal-crossing pre-log-log face bound on $(0, r_0]^m$. -/
def HasNormalCrossingPreLogLogBound {m : ℕ} (r₀ : ℝ) (N : Fin m → ℕ) (C : Fin m → ℝ)
    (face : Fin m → (Fin m → ℝ) → ℝ → ℝ → ℝ) : Prop :=
  0 < r₀ ∧ r₀ ≤ cuspCutoffRadius ∧ (∀ j : Fin m, 0 ≤ C j) ∧
    ∀ ε : Fin m → ℝ, (∀ k : Fin m, ε k ∈ Set.Ioc 0 r₀) →
      ∀ j : Fin m, ∀ θ ∈ Set.Icc 0 (2 * Real.pi),
        |face j ε (ε j) θ| ≤
          C j * ((Real.log (Real.log (1 / ε j))) ^ N j / (ε j * Real.log (1 / ε j)))

/-- Unfolding characterization of `HasNormalCrossingPreLogLogBound`. -/
@[scoped simp]
theorem hasNormalCrossingPreLogLogBound_iff {m : ℕ} {r₀ : ℝ} {N : Fin m → ℕ} {C : Fin m → ℝ}
    {face : Fin m → (Fin m → ℝ) → ℝ → ℝ → ℝ} :
    HasNormalCrossingPreLogLogBound r₀ N C face ↔
      0 < r₀ ∧ r₀ ≤ cuspCutoffRadius ∧ (∀ j : Fin m, 0 ≤ C j) ∧
        ∀ ε : Fin m → ℝ, (∀ k : Fin m, ε k ∈ Set.Ioc 0 r₀) →
          ∀ j : Fin m, ∀ θ ∈ Set.Icc 0 (2 * Real.pi),
            |face j ε (ε j) θ| ≤
              C j * ((Real.log (Real.log (1 / ε j))) ^ N j / (ε j * Real.log (1 / ε j))) :=
  Iff.rfl

/-- Lifts a decoupled family of codimension-$1$ pre-log-log forms to codimension $m$. -/
theorem hasNormalCrossingPreLogLogBound_of_decoupled {m : ℕ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hle : r₀ ≤ cuspCutoffRadius) {N : Fin m → ℕ} {C : Fin m → ℝ} {α : Fin m → ℝ → ℝ → ℝ}
    (hα : ∀ j : Fin m, HasPreLogLogTangentialBound r₀ (N j) (C j) (α j)) :
    HasNormalCrossingPreLogLogBound r₀ N C (fun j _ r θ => α j r θ) :=
  ⟨hr₀, hle, fun j => (hα j).2.2.1, fun ε hε j θ hθ => (hα j).2.2.2 (ε j) (hε j) θ hθ⟩

/-- Quantitative face-sum estimate for multi-codimension normal-crossing boundary tubes. -/
theorem abs_normalCrossingTubeFlux_le {m : ℕ} {r₀ : ℝ} {N : Fin m → ℕ} {C : Fin m → ℝ}
    {face : Fin m → (Fin m → ℝ) → ℝ → ℝ → ℝ} (h : HasNormalCrossingPreLogLogBound r₀ N C face)
    {ε : Fin m → ℝ} (hε : ∀ k : Fin m, ε k ∈ Set.Ioc 0 r₀) :
    |normalCrossingTubeFlux face ε| ≤ ∑ j : Fin m, 2 * Real.pi * C j *
      ((Real.log (Real.log (1 / ε j))) ^ N j / Real.log (1 / ε j)) := by
  unfold normalCrossingTubeFlux
  exact le_trans (Finset.abs_sum_le_sum_abs _ _)
    (Finset.sum_le_sum (fun j _ => abs_boundaryCircleFlux_le_of_radius_bound (hε j).1
      (h.2.2.2 ε hε j)))

/-- Uniform max-polyradius bound on a codimension-$m$ ($m \ge 1$) normal-crossing boundary tube. -/
theorem abs_normalCrossingTubeFlux_le_of_max_radius {m : ℕ} (hm : 0 < m) {r₀ : ℝ}
    {N : Fin m → ℕ} {C : Fin m → ℝ} {face : Fin m → (Fin m → ℝ) → ℝ → ℝ → ℝ}
    (h : HasNormalCrossingPreLogLogBound r₀ N C face) {ε : Fin m → ℝ}
    (hε_pos : ∀ j : Fin m, 0 < ε j)
    (hmax_r₀ : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) ε ≤ r₀)
    (hmax_exp :
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) ε ≤
        Real.exp (-Real.exp ((Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) N : ℕ) : ℝ))) :
    let hne := Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)
    |normalCrossingTubeFlux face ε| ≤ (∑ j : Fin m, 2 * Real.pi * C j) *
      preLogLogWeight (Finset.univ.sup' hne N) (Finset.univ.sup' hne ε) := by
  intro hne
  have hε_mem : ∀ j : Fin m, ε j ∈ Set.Ioc 0 r₀ :=
    fun j => ⟨hε_pos j, le_trans (Finset.le_sup' ε (Finset.mem_univ j)) hmax_r₀⟩
  refine le_trans (abs_normalCrossingTubeFlux_le h hε_mem) ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun j _ => ?_)
  have hw1 := preLogLogWeight_mono_exponent (Finset.le_sup' N (Finset.mem_univ j))
    (hε_pos j) (le_trans (hε_mem j).2 h.2.1)
  have hw2 := preLogLogWeight_mono_radius (hε_pos j)
    (Finset.le_sup' ε (Finset.mem_univ j)) hmax_exp
  exact mul_le_mul_of_nonneg_left (le_trans hw1 hw2) (mul_nonneg (by positivity) (h.2.2.1 j))

/-- Private finite-sum zero-limit helper avoiding external BigOperators topology imports. -/
private lemma tendsto_finset_sum_zero {ι κ : Type*} {l : Filter ι} (s : Finset κ)
    {f : κ → ι → ℝ} (hf : ∀ j ∈ s, Filter.Tendsto (f j) l (nhds 0)) :
    Filter.Tendsto (fun i => ∑ j ∈ s, f j i) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds : Filter.Tendsto (fun _ : ι => (0 : ℝ)) l (nhds 0))
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- **Multi-codimension normal-crossing boundary residue vanishing**. -/
theorem tendsto_normalCrossingTubeFlux_zero {ι : Type*} {l : Filter ι} {m : ℕ} {r₀ : ℝ}
    {N : Fin m → ℕ} {C : Fin m → ℝ} {face : Fin m → (Fin m → ℝ) → ℝ → ℝ → ℝ}
    (h : HasNormalCrossingPreLogLogBound r₀ N C face) {ε : ι → Fin m → ℝ}
    (hε : ∀ j : Fin m, Filter.Tendsto (fun i => ε i j) l (nhdsWithin 0 (Set.Ioi 0))) :
    Filter.Tendsto (fun i => normalCrossingTubeFlux face (ε i)) l (nhds 0) := by
  have hall_mem : ∀ᶠ i in l, ∀ k : Fin m, ε i k ∈ Set.Ioc 0 r₀ :=
    Filter.eventually_all.mpr (fun k => (hε k).eventually (Ioc_mem_nhdsGT h.1))
  have hupper : Filter.Tendsto
      (fun i => ∑ j : Fin m, 2 * Real.pi * C j * preLogLogWeight (N j) (ε i j)) l (nhds 0) :=
    tendsto_finset_sum_zero Finset.univ (fun j _ => by
      simpa using ((tendsto_preLogLogWeight_zero (N j)).comp (hε j)).const_mul (2 * Real.pi * C j))
  have hnorm : Filter.Tendsto (fun i => |normalCrossingTubeFlux face (ε i)|) l (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall (fun _ => abs_nonneg _)) ?_
    filter_upwards [hall_mem] with i hi
    simpa [preLogLogWeight, iterLog, invLog] using abs_normalCrossingTubeFlux_le h hi
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hnorm)

/-- **Multi-codimension normal-crossing vanishing as $\max_j \varepsilon_j \to 0^+$**. -/
theorem tendsto_normalCrossingTubeFlux_zero_of_max_tendsto_zero {ι : Type*} {l : Filter ι}
    {m : ℕ} (hm : 0 < m) {r₀ : ℝ} {N : Fin m → ℕ} {C : Fin m → ℝ}
    {face : Fin m → (Fin m → ℝ) → ℝ → ℝ → ℝ} (h : HasNormalCrossingPreLogLogBound r₀ N C face)
    {ε : ι → Fin m → ℝ} (hpos : ∀ᶠ i in l, ∀ j : Fin m, 0 < ε i j)
    (hmax : Filter.Tendsto (fun i => Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) (ε i)) l (nhds 0)) :
    Filter.Tendsto (fun i => normalCrossingTubeFlux face (ε i)) l (nhds 0) := by
  refine tendsto_normalCrossingTubeFlux_zero h (fun j => tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmax ?_
      (Filter.Eventually.of_forall (fun i => Finset.le_sup' (ε i) (Finset.mem_univ j)))
    filter_upwards [hpos] with i hi
    exact le_of_lt (hi j)
  · filter_upwards [hpos] with i hi
    exact hi j

/-! ## Section 4: Improper 1D Integration by Parts Without Origin Boundary Term -/

/-- Defines the pre-log-log radial flux growth condition on $(0, r_0]$. -/
def HasPreLogLogRadialFluxBound (r₀ : ℝ) (N : ℕ) (C : ℝ) (F : ℝ → ℝ) : Prop :=
  0 < r₀ ∧ r₀ ≤ cuspCutoffRadius ∧ 0 ≤ C ∧ ∀ ε ∈ Set.Ioc 0 r₀,
    |F ε| ≤ C * ((Real.log (Real.log (1 / ε))) ^ N / Real.log (1 / ε))

/-- Unfolding characterization of `HasPreLogLogRadialFluxBound`. -/
@[scoped simp]
theorem hasPreLogLogRadialFluxBound_iff {r₀ : ℝ} {N : ℕ} {C : ℝ} {F : ℝ → ℝ} :
    HasPreLogLogRadialFluxBound r₀ N C F ↔
      0 < r₀ ∧ r₀ ≤ cuspCutoffRadius ∧ 0 ≤ C ∧ ∀ ε ∈ Set.Ioc 0 r₀,
        |F ε| ≤ C * ((Real.log (Real.log (1 / ε))) ^ N / Real.log (1 / ε)) :=
  Iff.rfl

/-- Every pre-log-log tangential $1$-form induces a pre-log-log radial circle flux. -/
theorem hasPreLogLogRadialFluxBound_boundaryCircleFlux {r₀ : ℝ} {N : ℕ} {C : ℝ}
    {α_θ : ℝ → ℝ → ℝ} (h : HasPreLogLogTangentialBound r₀ N C α_θ) :
    HasPreLogLogRadialFluxBound r₀ N (2 * Real.pi * C) (boundaryCircleFlux α_θ) :=
  ⟨h.1, h.2.1, mul_nonneg (by positivity) h.2.2.1,
    fun _ hε => abs_boundaryCircleFlux_le_of_preLogLog h hε⟩

/-- Any radial flux obeying `HasPreLogLogRadialFluxBound` tends to $0$ as $\varepsilon \to 0^+$. -/
theorem tendsto_zero_of_hasPreLogLogRadialFluxBound {r₀ : ℝ} {N : ℕ} {C : ℝ} {F : ℝ → ℝ}
    (h : HasPreLogLogRadialFluxBound r₀ N C F) :
    Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  tendsto_zero_of_collar_weight_bound h.1 h.2.2.2

/-- Excised radial integration-by-parts identity on $[\varepsilon, r_0]$ when $\varphi(r_0) = 0$. -/
theorem excised_radial_stokes_identity {ε r₀ : ℝ} {F F' φ φ' : ℝ → ℝ} (hεr₀ : ε ≤ r₀)
    (hF : ∀ r ∈ Set.Icc ε r₀, HasDerivAt F (F' r) r) (hF'_cont : ContinuousOn F' (Set.Icc ε r₀))
    (hφ : ∀ r ∈ Set.Icc ε r₀, HasDerivAt φ (φ' r) r) (hφ'_cont : ContinuousOn φ' (Set.Icc ε r₀))
    (hφ_outer : φ r₀ = 0) :
    (∫ r in ε..r₀, F' r * φ r) + (∫ r in ε..r₀, F r * φ' r) = -F ε * φ ε := by
  have hF_cont : ContinuousOn F (Set.Icc ε r₀) :=
    fun r hr => (hF r hr).continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn φ (Set.Icc ε r₀) :=
    fun r hr => (hφ r hr).continuousAt.continuousWithinAt
  have hint1 : IntervalIntegrable (fun r => F' r * φ r) MeasureTheory.volume ε r₀ := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hεr₀]
    exact hF'_cont.mul hφ_cont
  have hint2 : IntervalIntegrable (fun r => F r * φ' r) MeasureTheory.volume ε r₀ := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hεr₀]
    exact hF_cont.mul hφ'_cont
  have hprod : ∀ r ∈ Set.uIcc ε r₀,
      HasDerivAt (fun x => F x * φ x) (F' r * φ r + F r * φ' r) r := fun r hr => by
    rw [Set.uIcc_of_le hεr₀] at hr
    exact (hF r hr).mul (hφ r hr)
  rw [← intervalIntegral.integral_add hint1 hint2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hint1.add hint2), hφ_outer]
  ring

/-- Private continuity helper extending a collar function with right-limit $0$ to $[0, r_0]$. -/
private lemma continuousOn_zero_extension {r₀ : ℝ} {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Set.Ioc 0 r₀))
    (hF_zero : Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ContinuousOn (fun r => if r ≤ 0 then (0 : ℝ) else F r) (Set.Icc 0 r₀) := by
  intro x hx
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  by_cases hx0 : x ≤ 0
  · obtain rfl : x = 0 := le_antisymm hx0 hx.1
    rcases Metric.tendsto_nhdsWithin_nhds.mp hF_zero δ hδ with ⟨η, hη_pos, hη⟩
    refine ⟨η, hη_pos, fun y _ hdist => ?_⟩
    by_cases hy0 : y ≤ 0
    · simp [hy0, hδ]
    · simpa [not_le.mpr (lt_of_not_ge hy0)] using hη (lt_of_not_ge hy0) hdist
  · have hx_pos : 0 < x := lt_of_not_ge hx0
    rcases Metric.tendsto_nhdsWithin_nhds.mp (hF_cont x ⟨hx_pos, hx.2⟩) δ hδ with
      ⟨η₁, hη₁_pos, hη₁⟩
    refine ⟨min η₁ (x / 2), lt_min hη₁_pos (half_pos hx_pos), fun y hy hdist => ?_⟩
    have hdist₁ : dist y x < η₁ := lt_of_lt_of_le hdist (min_le_left _ _)
    have hdist₂ : |y - x| < x / 2 := by
      simpa [Real.dist_eq] using lt_of_lt_of_le hdist (min_le_right _ _)
    have hy_pos : 0 < y := by linarith [(abs_lt.mp hdist₂).1]
    simpa [not_le.mpr hy_pos, not_le.mpr hx_pos] using hη₁ ⟨hy_pos, hy.2⟩ hdist₁

/-- Integrability and improper-to-Lebesgue convergence of $F \cdot \varphi'$ on $[0, r_0]$. -/
theorem intervalIntegrable_flux_mul_test_deriv {r₀ : ℝ} {N : ℕ} {C : ℝ} {F φ' : ℝ → ℝ}
    (hF_bd : HasPreLogLogRadialFluxBound r₀ N C F) (hF_cont : ContinuousOn F (Set.Ioc 0 r₀))
    (hφ'_cont : ContinuousOn φ' (Set.Icc 0 r₀)) :
    IntervalIntegrable (fun r => F r * φ' r) MeasureTheory.volume 0 r₀ ∧
      Filter.Tendsto (fun ε => ∫ r in ε..r₀, F r * φ' r)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ r in (0 : ℝ)..r₀, F r * φ' r)) := by
  have hr₀_nn : 0 ≤ r₀ := le_of_lt hF_bd.1
  let F₀ : ℝ → ℝ := fun r => if r ≤ 0 then (0 : ℝ) else F r
  have hprod_cont : ContinuousOn (fun r => F₀ r * φ' r) (Set.Icc 0 r₀) :=
    (continuousOn_zero_extension hF_cont
      (tendsto_zero_of_hasPreLogLogRadialFluxBound hF_bd)).mul hφ'_cont
  have hint₀ : IntervalIntegrable (fun r => F₀ r * φ' r) MeasureTheory.volume 0 r₀ := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hr₀_nn]
  have heq_full : Set.EqOn (fun r => F r * φ' r) (fun r => F₀ r * φ' r) (Set.uIoc 0 r₀) := by
    intro r hr
    rw [Set.uIoc_of_le hr₀_nn] at hr
    simp [F₀, not_le.mpr hr.1]
  refine ⟨(intervalIntegrable_congr heq_full).mpr hint₀, ?_⟩
  have hint_eq_full : (∫ r in (0 : ℝ)..r₀, F r * φ' r) = ∫ r in (0 : ℝ)..r₀, F₀ r * φ' r :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun r hr => heq_full hr))
  rcases isCompact_Icc.exists_bound_of_continuousOn hprod_cont with ⟨M, hM⟩
  have hupper : Filter.Tendsto (fun ε : ℝ => M * ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hid : Filter.Tendsto id (nhds (0 : ℝ)) (nhds 0) := Filter.tendsto_id
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds hid).const_mul M
  have hdiff : Filter.Tendsto
      (fun ε => |(∫ r in ε..r₀, F r * φ' r) - (∫ r in (0 : ℝ)..r₀, F r * φ' r)|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall (fun _ => abs_nonneg _)) ?_
    filter_upwards [Ioc_mem_nhdsGT hF_bd.1] with ε hε
    have heq_sub : Set.EqOn (fun r => F r * φ' r) (fun r => F₀ r * φ' r) (Set.uIoc ε r₀) := by
      intro r hr
      rw [Set.uIoc_of_le hε.2] at hr
      simp [F₀, not_le.mpr (lt_trans hε.1 hr.1)]
    have hint_eq_sub : (∫ r in ε..r₀, F r * φ' r) = ∫ r in ε..r₀, F₀ r * φ' r :=
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun r hr => heq_sub hr))
    have hint_0_ε : IntervalIntegrable (fun r => F₀ r * φ' r) MeasureTheory.volume 0 ε := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (le_of_lt hε.1)]
      exact hprod_cont.mono (Set.Icc_subset_Icc_right hε.2)
    have hint_ε_r₀ : IntervalIntegrable (fun r => F₀ r * φ' r) MeasureTheory.volume ε r₀ := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hε.2]
      exact hprod_cont.mono (Set.Icc_subset_Icc_left (le_of_lt hε.1))
    have hadj := intervalIntegral.integral_add_adjacent_intervals hint_0_ε hint_ε_r₀
    have hsub_eq : (∫ r in ε..r₀, F r * φ' r) - (∫ r in (0 : ℝ)..r₀, F r * φ' r) =
        -(∫ r in (0 : ℝ)..ε, F₀ r * φ' r) := by
      rw [hint_eq_sub, hint_eq_full]
      linarith
    have hpt : ∀ r ∈ Set.uIoc 0 ε, ‖F₀ r * φ' r‖ ≤ M := by
      intro r hr
      rw [Set.uIoc_of_le (le_of_lt hε.1)] at hr
      exact hM r ⟨le_of_lt hr.1, le_trans hr.2 hε.2⟩
    rw [hsub_eq, abs_neg]
    simpa [Real.norm_eq_abs, abs_of_pos hε.1] using
      intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using hdiff

/-- Vanishing of the total excised Stokes boundary defect as $\varepsilon \to 0^+$. -/
theorem distributional_stokes_defect_tendsto_zero {r₀ : ℝ} {N : ℕ} {C : ℝ} {F F' φ φ' : ℝ → ℝ}
    (hF_bd : HasPreLogLogRadialFluxBound r₀ N C F) (hF : ∀ r ∈ Set.Ioc 0 r₀, HasDerivAt F (F' r) r)
    (hF'_cont : ContinuousOn F' (Set.Ioc 0 r₀)) (hφ_cont : ContinuousOn φ (Set.Icc 0 r₀))
    (hφ : ∀ r ∈ Set.Ioc 0 r₀, HasDerivAt φ (φ' r) r) (hφ'_cont : ContinuousOn φ' (Set.Icc 0 r₀))
    (hφ_outer : φ r₀ = 0) :
    Filter.Tendsto (fun ε => (∫ r in ε..r₀, F' r * φ r) + (∫ r in ε..r₀, F r * φ' r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hmem : Set.Ioc 0 r₀ ∈ nhdsWithin 0 (Set.Ioi 0) := Ioc_mem_nhdsGT hF_bd.1
  have hF_lim : Filter.Tendsto (fun ε => -F ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (tendsto_zero_of_hasPreLogLogRadialFluxBound hF_bd).neg
  have hφ_lim : Filter.Tendsto φ (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ 0)) := by
    refine (hφ_cont 0 ⟨le_rfl, le_of_lt hF_bd.1⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr ?_)
    filter_upwards [hmem] with ε hε
    exact ⟨le_of_lt hε.1, hε.2⟩
  have hprod : Filter.Tendsto (fun ε => -F ε * φ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using hF_lim.mul hφ_lim
  refine hprod.congr' ?_
  filter_upwards [hmem] with ε hε
  have hsub_ioc : Set.Icc ε r₀ ⊆ Set.Ioc 0 r₀ := fun r hr => ⟨lt_of_lt_of_le hε.1 hr.1, hr.2⟩
  have hsub_icc : Set.Icc ε r₀ ⊆ Set.Icc 0 r₀ :=
    fun r hr => ⟨le_of_lt (lt_of_lt_of_le hε.1 hr.1), hr.2⟩
  exact (excised_radial_stokes_identity hε.2 (fun r hr => hF r (hsub_ioc hr))
    (hF'_cont.mono hsub_ioc) (fun r hr => hφ r (hsub_ioc hr))
    (hφ'_cont.mono hsub_icc) hφ_outer).symm

/-- Improper 1D integration by parts on $(0, r_0]$: when $F$ satisfies
`HasPreLogLogRadialFluxBound` and $\varphi(r_0) = 0$, $F \varphi'$ is integrable on $[0, r_0]$ and
$\int_\varepsilon^{r_0} F' \varphi \to -\int_0^{r_0} F \varphi'$ as $\varepsilon \to 0^+$ with no
boundary term at $r = 0$. -/
theorem distributional_stokes_no_origin_residue {r₀ : ℝ} {N : ℕ} {C : ℝ} {F F' φ φ' : ℝ → ℝ}
    (hF_bd : HasPreLogLogRadialFluxBound r₀ N C F) (hF : ∀ r ∈ Set.Ioc 0 r₀, HasDerivAt F (F' r) r)
    (hF'_cont : ContinuousOn F' (Set.Ioc 0 r₀)) (hφ_cont : ContinuousOn φ (Set.Icc 0 r₀))
    (hφ : ∀ r ∈ Set.Ioc 0 r₀, HasDerivAt φ (φ' r) r) (hφ'_cont : ContinuousOn φ' (Set.Icc 0 r₀))
    (hφ_outer : φ r₀ = 0) :
    IntervalIntegrable (fun r => F r * φ' r) MeasureTheory.volume 0 r₀ ∧
      Filter.Tendsto (fun ε => ∫ r in ε..r₀, F r * φ' r)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ r in (0 : ℝ)..r₀, F r * φ' r)) ∧
      Filter.Tendsto (fun ε => ∫ r in ε..r₀, F' r * φ r)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-∫ r in (0 : ℝ)..r₀, F r * φ' r)) ∧
      Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) (fun ε => ∫ r in ε..r₀, F' r * φ r) =
        -Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) (fun ε => ∫ r in ε..r₀, F r * φ' r) := by
  have hF_cont : ContinuousOn F (Set.Ioc 0 r₀) :=
    fun r hr => (hF r hr).continuousAt.continuousWithinAt
  rcases intervalIntegrable_flux_mul_test_deriv hF_bd hF_cont hφ'_cont with ⟨hint, hlim_rhs⟩
  have hdef := distributional_stokes_defect_tendsto_zero hF_bd hF hF'_cont hφ_cont hφ hφ'_cont
    hφ_outer
  have hlim_lhs : Filter.Tendsto (fun ε => ∫ r in ε..r₀, F' r * φ r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-∫ r in (0 : ℝ)..r₀, F r * φ' r)) := by
    simpa [add_sub_cancel_right] using hdef.sub hlim_rhs
  have _hne : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsGT_neBot 0
  refine ⟨hint, hlim_rhs, hlim_lhs, ?_⟩
  rw [hlim_lhs.limUnder_eq, hlim_rhs.limUnder_eq]

/-! ## Section 5: Radial Wronskian and Improper Second-Order Green Identity -/

/-- Radial Wronskian $W(u, u', v, v')(r) = r(u'(r)v(r) - u(r)v'(r))$. -/
def radialWronskian (u u' v v' : ℝ → ℝ) (r : ℝ) : ℝ := r * (u' r * v r - u r * v' r)

/-- At $r = 0$, `radialWronskian` vanishes. -/
@[scoped simp]
theorem radialWronskian_zero_radius (u u' v v' : ℝ → ℝ) : radialWronskian u u' v v' 0 = 0 := by
  simp [radialWronskian]

/-- Skew-symmetry of `radialWronskian`. -/
theorem radialWronskian_skewSymm (u u' v v' : ℝ → ℝ) (r : ℝ) :
    radialWronskian v v' u u' r = -radialWronskian u u' v v' r := by
  unfold radialWronskian
  ring

/-- Self-annihilation $W(u, u', u, u')(r) = 0$. -/
@[scoped simp]
theorem radialWronskian_self (u u' : ℝ → ℝ) (r : ℝ) : radialWronskian u u' u u' r = 0 := by
  unfold radialWronskian
  ring

/-- Defines the pre-log-log Green potential bound on $(0, r_0]$. -/
def HasPreLogLogPotentialBound (r₀ : ℝ) (N : ℕ) (C : ℝ) (u u' : ℝ → ℝ) : Prop :=
  0 < r₀ ∧ r₀ ≤ cuspCutoffRadius ∧ 0 ≤ C ∧ ∀ r ∈ Set.Ioc 0 r₀,
    |u r| ≤ C * (Real.log (Real.log (1 / r))) ^ N ∧
      |r * u' r| ≤ C * ((Real.log (Real.log (1 / r))) ^ N / Real.log (1 / r))

/-- Unfolding characterization of `HasPreLogLogPotentialBound`. -/
@[scoped simp]
theorem hasPreLogLogPotentialBound_iff {r₀ : ℝ} {N : ℕ} {C : ℝ} {u u' : ℝ → ℝ} :
    HasPreLogLogPotentialBound r₀ N C u u' ↔
      0 < r₀ ∧ r₀ ≤ cuspCutoffRadius ∧ 0 ≤ C ∧ ∀ r ∈ Set.Ioc 0 r₀,
        |u r| ≤ C * (Real.log (Real.log (1 / r))) ^ N ∧
          |r * u' r| ≤ C * ((Real.log (Real.log (1 / r))) ^ N / Real.log (1 / r)) :=
  Iff.rfl

/-- Every pre-log-log potential $(u, u')$ induces a pre-log-log radial flux $r \mapsto r u'(r)$. -/
theorem HasPreLogLogPotentialBound.radialFluxBound {r₀ : ℝ} {N : ℕ} {C : ℝ} {u u' : ℝ → ℝ}
    (hu : HasPreLogLogPotentialBound r₀ N C u u') :
    HasPreLogLogRadialFluxBound r₀ N C (fun r => r * u' r) :=
  ⟨hu.1, hu.2.1, hu.2.2.1, fun r hr => (hu.2.2.2 r hr).2⟩

/-- Exact derivative $\frac{d}{dr} W(u, u', v, v')(r) = L_u(r) v(r) - u(r) L_v(r)$ when
$L_u = (r u')'$ and $L_v = (r v')'$. -/
theorem hasDerivAt_radialWronskian {u u' L_u v v' L_v : ℝ → ℝ} {r : ℝ}
    (hu : HasDerivAt u (u' r) r) (hLu : HasDerivAt (fun s => s * u' s) (L_u r) r)
    (hv : HasDerivAt v (v' r) r) (hLv : HasDerivAt (fun s => s * v' s) (L_v r) r) :
    HasDerivAt (radialWronskian u u' v v') (L_u r * v r - u r * L_v r) r := by
  have hrew : radialWronskian u u' v v' = fun s => (s * u' s) * v s - u s * (s * v' s) := by
    funext s
    unfold radialWronskian
    ring
  rw [hrew]
  exact ((hLu.mul hv).sub (hu.mul hLv)).congr_deriv (by ring)

/-- Finite-collar Green reciprocity on $[\varepsilon, r_0]$. -/
theorem excised_green_reciprocity_identity {ε r₀ : ℝ} {u u' L_u v v' L_v : ℝ → ℝ} (hεr₀ : ε ≤ r₀)
    (hu : ∀ r ∈ Set.Icc ε r₀, HasDerivAt u (u' r) r)
    (hLu : ∀ r ∈ Set.Icc ε r₀, HasDerivAt (fun s => s * u' s) (L_u r) r)
    (hLu_cont : ContinuousOn L_u (Set.Icc ε r₀)) (hv : ∀ r ∈ Set.Icc ε r₀, HasDerivAt v (v' r) r)
    (hLv : ∀ r ∈ Set.Icc ε r₀, HasDerivAt (fun s => s * v' s) (L_v r) r)
    (hLv_cont : ContinuousOn L_v (Set.Icc ε r₀)) :
    (∫ r in ε..r₀, (L_u r * v r - u r * L_v r)) =
      radialWronskian u u' v v' r₀ - radialWronskian u u' v v' ε := by
  have hu_cont : ContinuousOn u (Set.Icc ε r₀) :=
    fun r hr => (hu r hr).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v (Set.Icc ε r₀) :=
    fun r hr => (hv r hr).continuousAt.continuousWithinAt
  have huIcc : Set.uIcc ε r₀ = Set.Icc ε r₀ := Set.uIcc_of_le hεr₀
  have hint : IntervalIntegrable (fun r => L_u r * v r - u r * L_v r)
      MeasureTheory.volume ε r₀ := by
    apply ContinuousOn.intervalIntegrable
    rw [huIcc]
    exact (hLu_cont.mul hv_cont).sub (hu_cont.mul hLv_cont)
  have hW : ∀ r ∈ Set.uIcc ε r₀,
      HasDerivAt (radialWronskian u u' v v') (L_u r * v r - u r * L_v r) r := by
    intro r hr
    rw [huIcc] at hr
    exact hasDerivAt_radialWronskian (hu r hr) (hLu r hr) (hv r hr) (hLv r hr)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hW hint

/-- Quantitative Wronskian cusp bound $|W(\varepsilon)| \le 2C_u C_v w_{N_u+N_v}(\varepsilon)$. -/
theorem abs_radialWronskian_le_of_preLogLog {r₀ : ℝ} {N_u N_v : ℕ} {C_u C_v : ℝ}
    {u u' v v' : ℝ → ℝ} (hu : HasPreLogLogPotentialBound r₀ N_u C_u u u')
    (hv : HasPreLogLogPotentialBound r₀ N_v C_v v v') {ε : ℝ} (hε : ε ∈ Set.Ioc 0 r₀) :
    |radialWronskian u u' v v' ε| ≤ 2 * C_u * C_v *
      ((Real.log (Real.log (1 / ε))) ^ (N_u + N_v) / Real.log (1 / ε)) := by
  rcases hu.2.2.2 ε hε with ⟨hu_val, hu_flux⟩
  rcases hv.2.2.2 ε hε with ⟨hv_val, hv_flux⟩
  have hε_cusp : ε ≤ cuspCutoffRadius := le_trans hε.2 hu.2.1
  have hl2_nn : 0 ≤ Real.log (Real.log (1 / ε)) := le_of_lt (iterLog_pos hε.1 hε_cusp)
  have hw_u_nn := preLogLogWeight_nonneg N_u hε.1 hε_cusp
  have hrew : radialWronskian u u' v v' ε = (ε * u' ε) * v ε - u ε * (ε * v' ε) := by
    unfold radialWronskian
    ring
  rw [hrew]
  have htri : |(ε * u' ε) * v ε - u ε * (ε * v' ε)| ≤
      |ε * u' ε| * |v ε| + |u ε| * |ε * v' ε| := by
    simpa [abs_mul] using abs_sub (ε * u' ε * v ε) (u ε * (ε * v' ε))
  have ht1 := mul_le_mul hu_flux hv_val (abs_nonneg _) (mul_nonneg hu.2.2.1 hw_u_nn)
  have ht2 := mul_le_mul hu_val hv_flux (abs_nonneg _)
    (mul_nonneg hu.2.2.1 (pow_nonneg hl2_nn N_u))
  have hsum_id : (C_u * ((Real.log (Real.log (1 / ε))) ^ N_u / Real.log (1 / ε))) *
      (C_v * (Real.log (Real.log (1 / ε))) ^ N_v) +
      (C_u * (Real.log (Real.log (1 / ε))) ^ N_u) *
      (C_v * ((Real.log (Real.log (1 / ε))) ^ N_v / Real.log (1 / ε))) =
      2 * C_u * C_v * ((Real.log (Real.log (1 / ε))) ^ (N_u + N_v) / Real.log (1 / ε)) := by
    rw [pow_add]
    ring
  refine le_trans htri ?_
  rw [← hsum_id]
  exact add_le_add ht1 ht2

/-- Asymptotic vanishing of the inner cusp Wronskian as $\varepsilon \to 0^+$. -/
theorem tendsto_radialWronskian_zero_of_preLogLog
    {r₀ : ℝ} {N_u N_v : ℕ} {C_u C_v : ℝ} {u u' v v' : ℝ → ℝ}
    (hu : HasPreLogLogPotentialBound r₀ N_u C_u u u')
    (hv : HasPreLogLogPotentialBound r₀ N_v C_v v v') :
    Filter.Tendsto (radialWronskian u u' v v') (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  tendsto_zero_of_collar_weight_bound hu.1 (fun _ hε =>
    abs_radialWronskian_le_of_preLogLog hu hv hε)

/-- Improper 1D second-order Green identity on $(0, r_0]$: for pairs $(u, u')$ and $(v, v')$
satisfying `HasPreLogLogPotentialBound`, the integral $\int_\varepsilon^{r_0} (L_u v - u L_v)$
converges to the outer radial Wronskian $W(u, u', v, v')(r_0)$ as $\varepsilon \to 0^+$. -/
theorem green_reciprocity_no_cusp_defect
    {r₀ : ℝ} {N_u N_v : ℕ} {C_u C_v : ℝ} {u u' L_u v v' L_v : ℝ → ℝ}
    (hu_bd : HasPreLogLogPotentialBound r₀ N_u C_u u u')
    (hv_bd : HasPreLogLogPotentialBound r₀ N_v C_v v v')
    (hu : ∀ r ∈ Set.Ioc 0 r₀, HasDerivAt u (u' r) r)
    (hLu : ∀ r ∈ Set.Ioc 0 r₀, HasDerivAt (fun s => s * u' s) (L_u r) r)
    (hLu_cont : ContinuousOn L_u (Set.Ioc 0 r₀)) (hv : ∀ r ∈ Set.Ioc 0 r₀, HasDerivAt v (v' r) r)
    (hLv : ∀ r ∈ Set.Ioc 0 r₀, HasDerivAt (fun s => s * v' s) (L_v r) r)
    (hLv_cont : ContinuousOn L_v (Set.Ioc 0 r₀)) :
    Filter.Tendsto (fun ε => ∫ r in ε..r₀, (L_u r * v r - u r * L_v r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (r₀ * (u' r₀ * v r₀ - u r₀ * v' r₀))) := by
  have hlim : Filter.Tendsto
      (fun ε => radialWronskian u u' v v' r₀ - radialWronskian u u' v v' ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (r₀ * (u' r₀ * v r₀ - u r₀ * v' r₀))) := by
    simpa [radialWronskian] using
      tendsto_const_nhds.sub (tendsto_radialWronskian_zero_of_preLogLog hu_bd hv_bd)
  refine hlim.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hu_bd.1] with ε hε
  have hsub : Set.Icc ε r₀ ⊆ Set.Ioc 0 r₀ := fun r hr => ⟨lt_of_lt_of_le hε.1 hr.1, hr.2⟩
  exact (excised_green_reciprocity_identity hε.2
    (fun r hr => hu r (hsub hr)) (fun r hr => hLu r (hsub hr)) (hLu_cont.mono hsub)
    (fun r hr => hv r (hsub hr)) (fun r hr => hLv r (hsub hr)) (hLv_cont.mono hsub)).symm

/-- Vanishing of the improper integral $\int_\varepsilon^{r_0} (L_u v - u L_v)$ as
$\varepsilon \to 0^+$ when $(u, u')$ and $(v, v')$ satisfy `HasPreLogLogPotentialBound` and
$u(r_0) = v(r_0) = 0$. -/
theorem green_symmetry_vanishing_outer_boundary
    {r₀ : ℝ} {N_u N_v : ℕ} {C_u C_v : ℝ} {u u' L_u v v' L_v : ℝ → ℝ}
    (hu_bd : HasPreLogLogPotentialBound r₀ N_u C_u u u')
    (hv_bd : HasPreLogLogPotentialBound r₀ N_v C_v v v')
    (hu : ∀ r ∈ Set.Ioc 0 r₀, HasDerivAt u (u' r) r)
    (hLu : ∀ r ∈ Set.Ioc 0 r₀, HasDerivAt (fun s => s * u' s) (L_u r) r)
    (hLu_cont : ContinuousOn L_u (Set.Ioc 0 r₀)) (hv : ∀ r ∈ Set.Ioc 0 r₀, HasDerivAt v (v' r) r)
    (hLv : ∀ r ∈ Set.Ioc 0 r₀, HasDerivAt (fun s => s * v' s) (L_v r) r)
    (hLv_cont : ContinuousOn L_v (Set.Ioc 0 r₀)) (hu_outer : u r₀ = 0) (hv_outer : v r₀ = 0) :
    Filter.Tendsto (fun ε => ∫ r in ε..r₀, (L_u r * v r - u r * L_v r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  simpa [hu_outer, hv_outer] using
    green_reciprocity_no_cusp_defect hu_bd hv_bd hu hLu hLu_cont hv hLv hLv_cont

/-! ## Section 6: Explicit Iterated-Logarithmic Model Functions and Witnesses -/

/-- Canonical Burgos–Kramer–Kühn tangential $1$-form coefficient (Burgos Gil, Kramer, and Kühn
2007, §7.1). -/
noncomputable def bkkCanonicalGenerator (r _θ : ℝ) : ℝ :=
  1 / (2 * r * Real.log (1 / r) * Real.log (Real.log (1 / r)))

/-- Tangential $1$-form coefficient $\alpha_{\ell_2}(r, \theta) = \frac{1}{r \log(1/r)}$. -/
noncomputable def iterLogTangentialForm (r _θ : ℝ) : ℝ := 1 / (r * Real.log (1 / r))

/-- Tangential $1$-form coefficient $2\log\log(1/r) / (r\log(1/r))$. -/
noncomputable def sqIterLogTangentialForm (r _θ : ℝ) : ℝ :=
  2 * Real.log (Real.log (1 / r)) / (r * Real.log (1 / r))

/-- Concrete witness 1 for `HasPreLogLogTangentialBound`: `bkkCanonicalGenerator`. -/
theorem hasPreLogLogTangentialBound_bkkCanonicalGenerator :
    HasPreLogLogTangentialBound cuspCutoffRadius 0 (1 / 2) bkkCanonicalGenerator := by
  refine ⟨cuspCutoffRadius_pos, le_rfl, by norm_num, fun ε hε _ _ => ?_⟩
  unfold bkkCanonicalGenerator
  have hε_pos : 0 < ε := hε.1
  have hl1_pos : 0 < Real.log (1 / ε) := invLog_pos hε_pos hε.2
  have hl2_ge : 1 ≤ Real.log (Real.log (1 / ε)) := one_le_iterLog hε_pos hε.2
  have hl2_pos : 0 < Real.log (Real.log (1 / ε)) := lt_of_lt_of_le zero_lt_one hl2_ge
  rw [abs_of_pos (one_div_pos.mpr (by positivity)), pow_zero]
  have hdiv := one_div_le_one_div_of_le (by positivity)
    (le_mul_of_one_le_right (by positivity : 0 ≤ 2 * ε * Real.log (1 / ε)) hl2_ge)
  have hrhs : 1 / (2 * ε * Real.log (1 / ε)) = (1 / 2 : ℝ) * (1 / (ε * Real.log (1 / ε))) := by
    ring
  rwa [hrhs] at hdiv

/-- Concrete witness 2 for `HasPreLogLogTangentialBound`: `iterLogTangentialForm`. -/
theorem hasPreLogLogTangentialBound_iterLogTangentialForm :
    HasPreLogLogTangentialBound cuspCutoffRadius 0 1 iterLogTangentialForm := by
  refine ⟨cuspCutoffRadius_pos, le_rfl, zero_le_one, fun ε hε _ _ => ?_⟩
  unfold iterLogTangentialForm
  have hl1_pos : 0 < Real.log (1 / ε) := invLog_pos hε.1 hε.2
  rw [abs_of_pos (one_div_pos.mpr (mul_pos hε.1 hl1_pos)), pow_zero, one_mul]

/-- Concrete witness 3 for `HasPreLogLogTangentialBound`: `sqIterLogTangentialForm`. -/
theorem hasPreLogLogTangentialBound_sqIterLogTangentialForm :
    HasPreLogLogTangentialBound cuspCutoffRadius 1 2 sqIterLogTangentialForm := by
  refine ⟨cuspCutoffRadius_pos, le_rfl, by norm_num, fun ε hε _ _ => ?_⟩
  unfold sqIterLogTangentialForm
  have hε_pos : 0 < ε := hε.1
  have hl1_pos : 0 < Real.log (1 / ε) := invLog_pos hε_pos hε.2
  have hl2_pos : 0 < Real.log (Real.log (1 / ε)) := iterLog_pos hε_pos hε.2
  rw [abs_of_pos (by positivity), pow_one, mul_div_assoc]

/-- Concrete codimension-$2$ normal-crossing witness. -/
theorem hasNormalCrossingPreLogLogBound_bkkCodimTwo :
    HasNormalCrossingPreLogLogBound cuspCutoffRadius
      (fun j : Fin 2 => if j = 0 then 0 else 1) (fun j : Fin 2 => if j = 0 then 1 / 2 else 2)
      (fun j _ r θ =>
        if j = 0 then bkkCanonicalGenerator r θ else sqIterLogTangentialForm r θ) := by
  refine hasNormalCrossingPreLogLogBound_of_decoupled cuspCutoffRadius_pos le_rfl (fun j => ?_)
  by_cases hj : j = 0
  · simp only [hj, ↓reduceIte]
    exact hasPreLogLogTangentialBound_bkkCanonicalGenerator
  · simp only [hj, ↓reduceIte]
    exact hasPreLogLogTangentialBound_sqIterLogTangentialForm

/-- Second concrete codimension-$2$ normal-crossing witness pairing `iterLogTangentialForm` and
`sqIterLogTangentialForm`. -/
theorem hasNormalCrossingPreLogLogBound_iterLogCodimTwo :
    HasNormalCrossingPreLogLogBound cuspCutoffRadius
      (fun j : Fin 2 => if j = 0 then 0 else 1) (fun j : Fin 2 => if j = 0 then 1 else 2)
      (fun j _ r θ =>
        if j = 0 then iterLogTangentialForm r θ else sqIterLogTangentialForm r θ) := by
  refine hasNormalCrossingPreLogLogBound_of_decoupled cuspCutoffRadius_pos le_rfl (fun j => ?_)
  by_cases hj : j = 0
  · simp only [hj, ↓reduceIte]
    exact hasPreLogLogTangentialBound_iterLogTangentialForm
  · simp only [hj, ↓reduceIte]
    exact hasPreLogLogTangentialBound_sqIterLogTangentialForm

/-- First canonical Burgos–Kramer–Kühn singular Green potential $u_1(r) = -\log\log(1/r)$. -/
noncomputable def negIterLogPotential (r : ℝ) : ℝ := -Real.log (Real.log (1 / r))

/-- Radial derivative $u_1'(r) = \frac{1}{r \log(1/r)}$ of `negIterLogPotential`. -/
noncomputable def negIterLogDeriv (r : ℝ) : ℝ := 1 / (r * Real.log (1 / r))

/-- Radial flux $F_1(r) = \frac{1}{\log(1/r)}$ of `negIterLogPotential`. -/
noncomputable def negIterLogFlux (r : ℝ) : ℝ := 1 / Real.log (1 / r)

/-- Radial Laplacian density $L_1(r) = \frac{1}{r (\log(1/r))^2}$ of `negIterLogPotential`. -/
noncomputable def negIterLogLaplacian (r : ℝ) : ℝ := 1 / (r * (Real.log (1 / r)) ^ 2)

/-- Exact derivative of $u_1(r) = -\log\log(1/r)$ across $(0, e^{-e}]$. -/
theorem hasDerivAt_negIterLogPotential {r : ℝ} (hr : r ∈ Set.Ioc 0 cuspCutoffRadius) :
    HasDerivAt negIterLogPotential (negIterLogDeriv r) r := by
  refine (hasDerivAt_iterLog hr.1 hr.2).neg.congr_deriv ?_
  unfold negIterLogDeriv invLog
  ring

/-- Exact identity $r \cdot u_1'(r) = F_1(r) = 1 / \log(1/r)$ for $r > 0$. -/
theorem mul_negIterLogDeriv_eq_flux {r : ℝ} (hr : 0 < r) :
    r * negIterLogDeriv r = negIterLogFlux r := by
  unfold negIterLogDeriv negIterLogFlux
  have hr_ne : r ≠ 0 := ne_of_gt hr
  field_simp [hr_ne]

/-- Exact derivative $(r u_1'(r))' = \frac{1}{r (\log(1/r))^2}$ across $(0, e^{-e}]$. -/
theorem hasDerivAt_negIterLogFlux {r : ℝ} (hr : r ∈ Set.Ioc 0 cuspCutoffRadius) :
    HasDerivAt (fun s => s * negIterLogDeriv s) (negIterLogLaplacian r) r := by
  have hr_ne : r ≠ 0 := ne_of_gt hr.1
  have hl1_ne : invLog r ≠ 0 := ne_of_gt (invLog_pos hr.1 hr.2)
  have hd_inv := (hasDerivAt_inv hl1_ne).comp r (hasDerivAt_invLog hr_ne)
  have hval : -(invLog r ^ 2)⁻¹ * (-1 / r) = negIterLogLaplacian r := by
    change -(invLog r ^ 2)⁻¹ * (-1 / r) = 1 / (r * (invLog r) ^ 2)
    field_simp [hr_ne, hl1_ne]
  have hd_flux : HasDerivAt negIterLogFlux (negIterLogLaplacian r) r := by
    have hfun : ((Inv.inv : ℝ → ℝ) ∘ invLog) = negIterLogFlux := by
      funext s
      simp [negIterLogFlux, invLog, one_div]
    rw [← hfun]
    exact hd_inv.congr_deriv hval
  refine hd_flux.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr.1] with s hs
  exact mul_negIterLogDeriv_eq_flux hs

/-- Concrete witness 1 for `HasPreLogLogPotentialBound`: $(u_1, u_1')$. -/
theorem hasPreLogLogPotentialBound_negIterLog :
    HasPreLogLogPotentialBound cuspCutoffRadius 1 1 negIterLogPotential negIterLogDeriv := by
  refine ⟨cuspCutoffRadius_pos, le_rfl, zero_le_one, fun r hr => ?_⟩
  have hl1_pos : 0 < Real.log (1 / r) := invLog_pos hr.1 hr.2
  have hl2_ge : 1 ≤ Real.log (Real.log (1 / r)) := one_le_iterLog hr.1 hr.2
  refine ⟨?_, ?_⟩
  · unfold negIterLogPotential
    rw [abs_neg, abs_of_pos (lt_of_lt_of_le zero_lt_one hl2_ge), pow_one, one_mul]
  · rw [mul_negIterLogDeriv_eq_flux hr.1]
    unfold negIterLogFlux
    rw [abs_of_pos (one_div_pos.mpr hl1_pos), pow_one, one_mul]
    exact div_le_div_of_nonneg_right hl2_ge (le_of_lt hl1_pos)

/-- Concrete witness 1 for `HasPreLogLogRadialFluxBound`: `negIterLogFlux`. -/
theorem hasPreLogLogRadialFluxBound_negIterLogFlux :
    HasPreLogLogRadialFluxBound cuspCutoffRadius 0 1 negIterLogFlux := by
  refine ⟨cuspCutoffRadius_pos, le_rfl, zero_le_one, fun ε hε => ?_⟩
  unfold negIterLogFlux
  have hl1_pos : 0 < Real.log (1 / ε) := invLog_pos hε.1 hε.2
  rw [abs_of_pos (one_div_pos.mpr hl1_pos), pow_zero, one_mul]

/-- Second canonical Burgos–Kramer–Kühn singular potential $u_2(r) = (\log\log(1/r))^2$. -/
noncomputable def sqIterLogPotential (r : ℝ) : ℝ := (Real.log (Real.log (1 / r))) ^ 2

/-- Radial derivative $u_2'(r) = -\frac{2 \log\log(1/r)}{r \log(1/r)}$ of `sqIterLogPotential`. -/
noncomputable def sqIterLogDeriv (r : ℝ) : ℝ :=
  -(2 * Real.log (Real.log (1 / r))) / (r * Real.log (1 / r))

/-- Radial flux $F_2(r) = -\frac{2 \log\log(1/r)}{\log(1/r)}$ of `sqIterLogPotential`. -/
noncomputable def sqIterLogFlux (r : ℝ) : ℝ :=
  -(2 * Real.log (Real.log (1 / r))) / Real.log (1 / r)

/-- Radial Laplacian density $L_2(r) = \frac{2(1 - \log\log(1/r))}{r (\log(1/r))^2}$. -/
noncomputable def sqIterLogLaplacian (r : ℝ) : ℝ :=
  2 * (1 - Real.log (Real.log (1 / r))) / (r * (Real.log (1 / r)) ^ 2)

/-- Exact derivative of $u_2(r) = (\log\log(1/r))^2$ across $(0, e^{-e}]$. -/
theorem hasDerivAt_sqIterLogPotential {r : ℝ} (hr : r ∈ Set.Ioc 0 cuspCutoffRadius) :
    HasDerivAt sqIterLogPotential (sqIterLogDeriv r) r := by
  have hd : HasDerivAt (fun x => (iterLog x) ^ 2)
      ((((2 : ℕ) : ℝ) * (iterLog r) ^ 1) * (-1 / (r * invLog r))) r :=
    (hasDerivAt_pow 2 (iterLog r)).comp r (hasDerivAt_iterLog hr.1 hr.2)
  refine hd.congr_deriv ?_
  unfold sqIterLogDeriv iterLog invLog
  push_cast
  ring

/-- Exact identity $r \cdot u_2'(r) = F_2(r)$ for $r > 0$. -/
theorem mul_sqIterLogDeriv_eq_flux {r : ℝ} (hr : 0 < r) :
    r * sqIterLogDeriv r = sqIterLogFlux r := by
  unfold sqIterLogDeriv sqIterLogFlux
  have hr_ne : r ≠ 0 := ne_of_gt hr
  field_simp [hr_ne]

/-- Exact derivative $(r u_2'(r))' = \frac{2(1 - \log\log(1/r))}{r (\log(1/r))^2}$ on
$(0, e^{-e}]$. -/
theorem hasDerivAt_sqIterLogFlux {r : ℝ} (hr : r ∈ Set.Ioc 0 cuspCutoffRadius) :
    HasDerivAt (fun s => s * sqIterLogDeriv s) (sqIterLogLaplacian r) r := by
  have hr_ne : r ≠ 0 := ne_of_gt hr.1
  have hl1_ne : invLog r ≠ 0 := ne_of_gt (invLog_pos hr.1 hr.2)
  have hd_num : HasDerivAt (fun s => -2 * iterLog s) (-2 * (-1 / (r * invLog r))) r :=
    (hasDerivAt_iterLog hr.1 hr.2).const_mul (-2)
  have hd_div := hd_num.div (hasDerivAt_invLog hr_ne) hl1_ne
  have hval : ((-2 * (-1 / (r * invLog r)) * invLog r - -2 * iterLog r * (-1 / r)) /
      (invLog r) ^ 2) = 2 * (1 - iterLog r) / (r * (invLog r) ^ 2) := by
    field_simp [hr_ne, hl1_ne]
  have hd_flux : HasDerivAt sqIterLogFlux (sqIterLogLaplacian r) r := by
    have hfun : (fun s => -2 * iterLog s / invLog s) = sqIterLogFlux := by
      funext s
      unfold sqIterLogFlux iterLog invLog
      ring
    rw [← hfun]
    exact hd_div.congr_deriv hval
  refine hd_flux.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr.1] with s hs
  exact mul_sqIterLogDeriv_eq_flux hs

/-- Concrete witness 2 for `HasPreLogLogPotentialBound`: $(u_2, u_2')$. -/
theorem hasPreLogLogPotentialBound_sqIterLog :
    HasPreLogLogPotentialBound cuspCutoffRadius 2 2 sqIterLogPotential sqIterLogDeriv := by
  refine ⟨cuspCutoffRadius_pos, le_rfl, by norm_num, fun r hr => ?_⟩
  have hl1_pos : 0 < Real.log (1 / r) := invLog_pos hr.1 hr.2
  have hl2_ge : 1 ≤ Real.log (Real.log (1 / r)) := one_le_iterLog hr.1 hr.2
  have hl2_pos : 0 < Real.log (Real.log (1 / r)) := lt_of_lt_of_le zero_lt_one hl2_ge
  refine ⟨?_, ?_⟩
  · unfold sqIterLogPotential
    rw [abs_of_pos (pow_pos hl2_pos 2)]
    linarith [pow_pos hl2_pos 2]
  · rw [mul_sqIterLogDeriv_eq_flux hr.1]
    unfold sqIterLogFlux
    rw [neg_div, abs_neg, abs_of_pos (by positivity)]
    have hnum : 2 * Real.log (Real.log (1 / r)) ≤ 2 * (Real.log (Real.log (1 / r))) ^ 2 := by
      nlinarith [hl2_ge]
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hl1_pos)
    rwa [← mul_div_assoc]

/-- Concrete witness 2 for `HasPreLogLogRadialFluxBound`: `sqIterLogFlux`. -/
theorem hasPreLogLogRadialFluxBound_sqIterLogFlux :
    HasPreLogLogRadialFluxBound cuspCutoffRadius 1 2 sqIterLogFlux := by
  refine ⟨cuspCutoffRadius_pos, le_rfl, by norm_num, fun ε hε => ?_⟩
  unfold sqIterLogFlux
  have hl1_pos : 0 < Real.log (1 / ε) := invLog_pos hε.1 hε.2
  have hl2_pos : 0 < Real.log (Real.log (1 / ε)) := iterLog_pos hε.1 hε.2
  rw [neg_div, abs_neg, abs_of_pos (by positivity), pow_one, mul_div_assoc]

/-- Private collar continuity helper for `negIterLogLaplacian` and `sqIterLogLaplacian`. -/
private lemma continuousOn_witness_laplacians :
    ContinuousOn negIterLogLaplacian (Set.Ioc 0 cuspCutoffRadius) ∧
      ContinuousOn sqIterLogLaplacian (Set.Ioc 0 cuspCutoffRadius) := by
  have hc_inv : ContinuousOn (fun r : ℝ => 1 / r) (Set.Ioc 0 cuspCutoffRadius) :=
    continuousOn_const.div continuousOn_id (fun _ hr => ne_of_gt hr.1)
  have hc_l1 : ContinuousOn invLog (Set.Ioc 0 cuspCutoffRadius) :=
    hc_inv.log (fun _ hr => one_div_ne_zero (ne_of_gt hr.1))
  have hc_l2 : ContinuousOn iterLog (Set.Ioc 0 cuspCutoffRadius) :=
    hc_l1.log (fun _ hr => ne_of_gt (invLog_pos hr.1 hr.2))
  have hc_den : ContinuousOn (fun r : ℝ => r * (invLog r) ^ 2) (Set.Ioc 0 cuspCutoffRadius) :=
    continuousOn_id.mul (hc_l1.pow 2)
  have hden_ne : ∀ r ∈ Set.Ioc 0 cuspCutoffRadius, r * (invLog r) ^ 2 ≠ 0 :=
    fun _ hr => mul_ne_zero (ne_of_gt hr.1) (pow_ne_zero 2 (ne_of_gt (invLog_pos hr.1 hr.2)))
  exact ⟨continuousOn_const.div hc_den hden_ne,
    (continuousOn_const.mul (continuousOn_const.sub hc_l2)).div hc_den hden_ne⟩

/-- Concrete Stokes witness on $u_1(r) = -\log\log(1/r)$ and $\varphi_0(r) = e^{-e} - r$. -/
theorem distributional_stokes_negIterLog_witness :
    Filter.Tendsto
      (fun ε => ∫ r in ε..cuspCutoffRadius, negIterLogLaplacian r * (cuspCutoffRadius - r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ r in (0 : ℝ)..cuspCutoffRadius, negIterLogFlux r)) := by
  have hF_deriv : ∀ r ∈ Set.Ioc 0 cuspCutoffRadius,
      HasDerivAt negIterLogFlux (negIterLogLaplacian r) r := fun r hr => by
    refine (hasDerivAt_negIterLogFlux hr).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr.1] with s hs
    exact (mul_negIterLogDeriv_eq_flux hs).symm
  have hφ_cont : ContinuousOn (fun r => cuspCutoffRadius - r) (Set.Icc 0 cuspCutoffRadius) :=
    (continuous_const.sub continuous_id).continuousOn
  have hφ_deriv : ∀ r ∈ Set.Ioc 0 cuspCutoffRadius,
      HasDerivAt (fun s => cuspCutoffRadius - s) (-1) r :=
    fun r _ => ((hasDerivAt_const r cuspCutoffRadius).sub (hasDerivAt_id r)).congr_deriv (by ring)
  have hmain := distributional_stokes_no_origin_residue
    hasPreLogLogRadialFluxBound_negIterLogFlux hF_deriv continuousOn_witness_laplacians.1
    hφ_cont hφ_deriv continuousOn_const (sub_self cuspCutoffRadius)
  have hsimp : -∫ r in (0 : ℝ)..cuspCutoffRadius, negIterLogFlux r * (-1 : ℝ) =
      ∫ r in (0 : ℝ)..cuspCutoffRadius, negIterLogFlux r := by
    have hmul : (fun r => negIterLogFlux r * (-1 : ℝ)) = (fun r => -negIterLogFlux r) := by
      funext r
      ring
    rw [hmul, intervalIntegral.integral_neg, neg_neg]
  simpa [hsimp] using hmain.2.2.1

/-- Closed-form improper Green reciprocity evaluation on $(u_1, u_2)$ across $(0, e^{-e}]$. -/
theorem green_reciprocity_negIterLog_sqIterLog :
    Filter.Tendsto (fun ε => ∫ r in ε..cuspCutoffRadius,
      (negIterLogLaplacian r * sqIterLogPotential r -
        negIterLogPotential r * sqIterLogLaplacian r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(Real.exp 1)⁻¹)) := by
  have hrec := green_reciprocity_no_cusp_defect
    hasPreLogLogPotentialBound_negIterLog hasPreLogLogPotentialBound_sqIterLog
    (fun _ hr => hasDerivAt_negIterLogPotential hr) (fun _ hr => hasDerivAt_negIterLogFlux hr)
    continuousOn_witness_laplacians.1
    (fun _ hr => hasDerivAt_sqIterLogPotential hr) (fun _ hr => hasDerivAt_sqIterLogFlux hr)
    continuousOn_witness_laplacians.2
  have hval : cuspCutoffRadius *
      (negIterLogDeriv cuspCutoffRadius * sqIterLogPotential cuspCutoffRadius -
        negIterLogPotential cuspCutoffRadius * sqIterLogDeriv cuspCutoffRadius) =
      -(Real.exp 1)⁻¹ := by
    have hcusp_ne : cuspCutoffRadius ≠ 0 := ne_of_gt cuspCutoffRadius_pos
    have he_ne : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
    have hl1 : Real.log (1 / cuspCutoffRadius) = Real.exp 1 := invLog_cuspCutoffRadius
    have hl2 : Real.log (Real.log (1 / cuspCutoffRadius)) = 1 := iterLog_cuspCutoffRadius
    unfold negIterLogDeriv sqIterLogPotential negIterLogPotential sqIterLogDeriv
    rw [hl2, hl1]
    field_simp [hcusp_ne, he_ne]
    ring
  rwa [hval] at hrec

/-! ## Section 7: Sharpness — Classical Logarithmic Model and Nonzero Origin Boundary Term -/

/-- Classical logarithmic tangential $1$-form $\alpha_{\mathrm{log}}(r, \theta) = \frac{1}{2\pi r}$
(Griffiths and Harris 1978, Chapter 1, §1). -/
noncomputable def logSingularTangentialForm (r _θ : ℝ) : ℝ := 1 / (2 * Real.pi * r)

/-- Classical logarithmic Green potential $u_{\mathrm{log}}(r) = \log(1/r)$. -/
noncomputable def logGreenPotential (r : ℝ) : ℝ := Real.log (1 / r)

/-- Radial derivative $u_{\mathrm{log}}'(r) = -1/r$ of `logGreenPotential`. -/
noncomputable def logGreenDeriv (r : ℝ) : ℝ := -1 / r

/-- Punctured radial Laplacian density $L_{\mathrm{log}}(r) = 0$ of `logGreenPotential`. -/
def logGreenLaplacian (_r : ℝ) : ℝ := 0

/-- **Sharpness Theorem 1 (Constant Unit Logarithmic Circle Flux)**:
For all $\varepsilon > 0$, $\mathrm{boundaryCircleFlux}(\alpha_{\mathrm{log}}, \varepsilon) = 1$. -/
theorem boundaryCircleFlux_logSingular_eq_one {ε : ℝ} (hε : 0 < ε) :
    boundaryCircleFlux logSingularTangentialForm ε = 1 := by
  have hf : logSingularTangentialForm = fun r _ => 1 / (2 * Real.pi * r) := rfl
  rw [hf, boundaryCircleFlux_const_angle]
  have hε_ne : ε ≠ 0 := ne_of_gt hε
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hε_ne, hpi_ne]

/-- **Sharpness Theorem 2 (Impossibility of Pre-Log-Log Tangential Bounds for `logSingular`)**:
$\alpha_{\mathrm{log}}$ satisfies `HasPreLogLogTangentialBound r₀ N C` for no $(r_0, N, C)$. -/
theorem not_hasPreLogLogTangentialBound_logSingular (r₀ : ℝ) (N : ℕ) (C : ℝ) :
    ¬ HasPreLogLogTangentialBound r₀ N C logSingularTangentialForm := by
  intro h
  have hzero := tendsto_boundaryCircleFlux_zero_of_preLogLog h
  have hone : Filter.Tendsto (boundaryCircleFlux logSingularTangentialForm)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (boundaryCircleFlux_logSingular_eq_one hε).symm
  have _hne : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsGT_neBot 0
  exact zero_ne_one (tendsto_nhds_unique hzero hone)

/-- Exact derivative of $u_{\mathrm{log}}(r) = \log(1/r)$ and vanishing punctured Laplacian on
$(0, \infty)$. -/
theorem hasDerivAt_logGreenFlux {r : ℝ} (hr : 0 < r) :
    HasDerivAt logGreenPotential (logGreenDeriv r) r ∧
      r * logGreenDeriv r = -1 ∧
      HasDerivAt (fun s => s * logGreenDeriv s) (logGreenLaplacian r) r := by
  have hr_ne : r ≠ 0 := ne_of_gt hr
  refine ⟨hasDerivAt_invLog hr_ne, ?_, ?_⟩
  · unfold logGreenDeriv
    field_simp [hr_ne]
  · refine (hasDerivAt_const r (-1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with s hs
    unfold logGreenDeriv
    have hs_ne : s ≠ 0 := ne_of_gt hs
    field_simp [hs_ne]

/-- Sharpness for `logGreenPotential` ($r \mapsto \log(1/r)$): 1D integration by parts on
$[\varepsilon, r_0]$ with $\varphi(r_0) = 0$ leaves the boundary term $\varphi(\varepsilon)$, which
converges to $\varphi(0)$ as $\varepsilon \to 0^+$. -/
theorem poincare_lelong_dirac_jump_logGreen {r₀ : ℝ} (hr₀ : 0 < r₀) {φ φ' : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Icc 0 r₀)) (hφ : ∀ r ∈ Set.Ioc 0 r₀, HasDerivAt φ (φ' r) r)
    (hφ'_cont : ContinuousOn φ' (Set.Icc 0 r₀)) (hφ_outer : φ r₀ = 0) :
    (∀ ε ∈ Set.Ioc 0 r₀, (∫ r in ε..r₀, logGreenLaplacian r * φ r) +
      (∫ r in ε..r₀, (r * logGreenDeriv r) * φ' r) = φ ε) ∧
    Filter.Tendsto (fun ε => (∫ r in ε..r₀, logGreenLaplacian r * φ r) +
      (∫ r in ε..r₀, (r * logGreenDeriv r) * φ' r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ 0)) := by
  have hexcised : ∀ ε ∈ Set.Ioc 0 r₀, (∫ r in ε..r₀, logGreenLaplacian r * φ r) +
      (∫ r in ε..r₀, (r * logGreenDeriv r) * φ' r) = φ ε := by
    intro ε hε
    have hint1 : (∫ r in ε..r₀, logGreenLaplacian r * φ r) = 0 := by simp [logGreenLaplacian]
    have heqOn : Set.EqOn (fun r => (r * logGreenDeriv r) * φ' r) (fun r => -φ' r)
        (Set.uIoc ε r₀) := by
      intro r hr
      dsimp only
      rw [Set.uIoc_of_le hε.2] at hr
      rw [(hasDerivAt_logGreenFlux (lt_trans hε.1 hr.1)).2.1]
      ring
    have hint2_eq : (∫ r in ε..r₀, (r * logGreenDeriv r) * φ' r) = ∫ r in ε..r₀, -φ' r :=
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun r hr => heqOn hr))
    have huIcc : Set.uIcc ε r₀ = Set.Icc ε r₀ := Set.uIcc_of_le hε.2
    have hφ_sub : ∀ r ∈ Set.uIcc ε r₀, HasDerivAt φ (φ' r) r := by
      intro r hr
      rw [huIcc] at hr
      exact hφ r ⟨lt_of_lt_of_le hε.1 hr.1, hr.2⟩
    have hint_φ' : IntervalIntegrable φ' MeasureTheory.volume ε r₀ := by
      apply ContinuousOn.intervalIntegrable
      rw [huIcc]
      exact hφ'_cont.mono (Set.Icc_subset_Icc_left (le_of_lt hε.1))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_sub hint_φ'
    rw [hint1, zero_add, hint2_eq, intervalIntegral.integral_neg, hftc, hφ_outer]
    ring
  refine ⟨hexcised, ?_⟩
  have hmem : Set.Ioc 0 r₀ ∈ nhdsWithin 0 (Set.Ioi 0) := Ioc_mem_nhdsGT hr₀
  have hφ_lim : Filter.Tendsto φ (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ 0)) := by
    refine (hφ_cont 0 ⟨le_rfl, le_of_lt hr₀⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr ?_)
    filter_upwards [hmem] with ε hε
    exact ⟨le_of_lt hε.1, hε.2⟩
  exact hφ_lim.congr' (by filter_upwards [hmem] with ε hε using (hexcised ε hε).symm)

/-- Concrete non-vanishing Poincaré–Lelong residue witness on $\varphi(r) = r_0 - r$. -/
theorem poincare_lelong_nonzero_origin_residue {r₀ : ℝ} (hr₀ : 0 < r₀) :
    Filter.Tendsto
      (fun ε => (∫ r in ε..r₀, logGreenLaplacian r * (r₀ - r)) +
        (∫ r in ε..r₀, (r * logGreenDeriv r) * (-1 : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds r₀) ∧ r₀ ≠ 0 := by
  have hφ_cont : ContinuousOn (fun r => r₀ - r) (Set.Icc 0 r₀) :=
    (continuous_const.sub continuous_id).continuousOn
  have hφ_deriv : ∀ r ∈ Set.Ioc 0 r₀, HasDerivAt (fun s => r₀ - s) (-1) r :=
    fun r _ => ((hasDerivAt_const r r₀).sub (hasDerivAt_id r)).congr_deriv (by ring)
  have hjump := (poincare_lelong_dirac_jump_logGreen hr₀ hφ_cont hφ_deriv
    continuousOn_const (sub_self r₀)).2
  rw [sub_zero] at hjump
  exact ⟨hjump, ne_of_gt hr₀⟩

/-- **Sharpness Theorem 4 (Green Reciprocity Cusp Defect for Logarithmic Potentials)**:
Pairing $u_{\mathrm{log}}$ with $v(r) = 1$ on $(0, r_0]$ yields improper integral $0$ while the
outer Wronskian equals $-1 \neq 0$. -/
theorem green_reciprocity_logGreen_cusp_defect {r₀ : ℝ} (hr₀ : 0 < r₀) :
    Filter.Tendsto
      (fun ε => ∫ r in ε..r₀,
        (logGreenLaplacian r * (1 : ℝ) - logGreenPotential r * (0 : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      radialWronskian logGreenPotential logGreenDeriv (fun _ => 1) (fun _ => 0) r₀ = -1 := by
  refine ⟨by simp [logGreenLaplacian], ?_⟩
  unfold radialWronskian logGreenDeriv
  have hr₀_ne : r₀ ≠ 0 := ne_of_gt hr₀
  field_simp [hr₀_ne]
  ring

end AlgebraicGeometry.Arakelov.BurgosGreen.BoundaryStokesResidue

end
