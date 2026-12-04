module

public import PaperLib.NumberTheory.SmoothNumbers.Asymptotics

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# De Bruijn Asymptotics for the Dickman Function and Rankin Polylogarithmic Smooth Counts

This module establishes the classical sharp asymptotic theorem of de Bruijn for the
Dickman--de Bruijn function $\rho(u)$, full-range smooth integer counting for $u > 0$, and
Rankin's polylogarithmic smooth counting asymptotic:
* parametric two-sided de Bruijn exponential bounds
  $$c_\varepsilon \left(\frac{e^{1 - \varepsilon}}{u \log u}\right)^u \le \rho(u) \le
  C_\varepsilon \left(\frac{e^{1 + \varepsilon}}{u \log u}\right)^u \qquad (u \ge 2)$$
  for arbitrary $\varepsilon > 0$ via the integral recurrence
  $u \rho(u) = \int_{u - 1}^u \rho(t)\,\mathrm{d}t$;
* de Bruijn's sharp asymptotic $\lim_{u \to \infty} u \log u \cdot \rho(u)^{1 / u} = e$ and its
  logarithmic form $\lim_{u \to \infty} \log \rho(u) / (-u \log u) = 1$;
* extension of fixed-$u$ smooth integer counting $|\mathcal{S}(x, x^{1 / u})| / x \to \rho(u)$
  from $u \ge 1$ to the full positive range $u > 0$;
* Rankin's polylogarithmic smooth counting asymptotic: for every fixed $A > 1$,
  $$\lim_{N \to \infty} \frac{\log |\mathcal{S}(N, (\log N)^A)|}{\log N} = 1 - \frac{1}{A}.$$

## Main declarations

- `exists_dickmanRho_ge_exp_one_sub_div_mul_log`, `exists_dickmanRho_le_exp_one_add_div_mul_log`:
  parametric two-sided de Bruijn bounds on `dickmanRho` for all $\varepsilon > 0$ and $u \ge 2$
- `tendsto_mul_log_mul_dickmanRho_rpow_inv`,
  `tendsto_mul_log_mul_dickmanRho_rpow_inv_sub_exp`, `tendsto_log_dickmanRho_div_neg_mul_log`:
  de Bruijn's asymptotic $u \log u \cdot \rho(u)^{1 / u} \to e$ and
  $\log \rho(u) / (-u \log u) \to 1$
- `Nat.tendsto_card_smoothUpToReal_div_atTop_pos`,
  `Nat.tendsto_card_filter_smoothNumbers_div_atTop_pos`: smooth counting asymptotic for all $u > 0$
- `Nat.tendsto_log_card_smoothUpToReal_log_rpow_div_log`,
  `Nat.tendsto_log_card_filter_smoothNumbers_log_rpow_div_log`: Rankin's polylogarithmic smooth
  counting asymptotic $\log \Psi(N, (\log N)^A) / \log N \to 1 - 1 / A$ for $A > 1$
-/

@[expose] public section

open Filter Finset MeasureTheory intervalIntegral
open scoped Topology

/-! ### Parametric Two-Sided de Bruijn Bounds and Sharp Asymptotic -/

section DeBruijnAsymptotic

private lemma integral_exp_mul_zero_one_pos {L : ℝ} (hL : 0 < L) :
    ∫ s in (0 : ℝ)..1, Real.exp (s * L) = (Real.exp L - 1) / L := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ Real.exp (x * L) / L) (Real.exp (s * L)) s := fun s _ ↦ by
    convert ((hasDerivAt_id' s).mul_const L).exp.div_const L using 1
    field_simp [hL.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _)]
  simp [sub_div]

private noncomputable def dickmanParamLowerExp (K t : ℝ) : ℝ :=
  t * Real.log (K * t * Real.log t) - t

private noncomputable def dickmanParamLowerDeriv (K t : ℝ) : ℝ :=
  Real.log (K * t * Real.log t) + (Real.log t)⁻¹

private lemma hasDerivAt_dickmanParamLowerExp {K t : ℝ} (hK : 0 < K) (ht : 1 < t) :
    HasDerivAt (dickmanParamLowerExp K) (dickmanParamLowerDeriv K t) t := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hlog_pos : 0 < Real.log t := Real.log_pos ht
  have hinner_pos : 0 < K * t * Real.log t := by positivity
  have hinner : HasDerivAt (fun x : ℝ ↦ K * x * Real.log x) (K * Real.log t + K) t := by
    convert ((hasDerivAt_id' t).const_mul K).mul (Real.hasDerivAt_log ht0.ne') using 1
    field_simp [ht0.ne']
  refine (((hasDerivAt_id' t).mul (hinner.log hinner_pos.ne')).sub
    (hasDerivAt_id' t)).congr_deriv ?_
  dsimp [dickmanParamLowerDeriv]
  field_simp [hK.ne', ht0.ne', hlog_pos.ne']
  ring

private lemma monotoneOn_dickmanParamLowerDeriv {K : ℝ} (hK : 0 < K) :
    MonotoneOn (dickmanParamLowerDeriv K) (Set.Ici (Real.exp 1)) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have ha0 : 0 < a := (zero_lt_one.trans he1).trans_le ha
  have hb0 : 0 < b := (zero_lt_one.trans he1).trans_le hb
  have hla1 : 1 ≤ Real.log a := by simpa using Real.log_le_log (Real.exp_pos 1) ha
  have hlab : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  have hlb1 : 1 ≤ Real.log b := hla1.trans hlab
  have hloga : Real.log (K * a * Real.log a) =
      Real.log K + Real.log a + Real.log (Real.log a) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hK.ne' ha0.ne']
  have hlogb : Real.log (K * b * Real.log b) =
      Real.log K + Real.log b + Real.log (Real.log b) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hK.ne' hb0.ne']
  have hll : Real.log (Real.log a) ≤ Real.log (Real.log b) :=
    Real.log_le_log (zero_lt_one.trans_le hla1) hlab
  have hdiff : (Real.log b + (Real.log b)⁻¹) - (Real.log a + (Real.log a)⁻¹) =
      (Real.log b - Real.log a) * (1 - 1 / (Real.log a * Real.log b)) := by
    have hla_ne : Real.log a ≠ 0 := (zero_lt_one.trans_le hla1).ne'
    have hlb_ne : Real.log b ≠ 0 := (zero_lt_one.trans_le hlb1).ne'
    field_simp [hla_ne, hlb_ne]
    ring
  have hfac : 0 ≤ 1 - 1 / (Real.log a * Real.log b) :=
    sub_nonneg.mpr (div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le hla1 hlb1) (by positivity))
  dsimp [dickmanParamLowerDeriv]
  linarith [mul_nonneg (sub_nonneg.mpr hlab) hfac]

private lemma tendsto_log_sub_one_div_log :
    Tendsto (fun u : ℝ ↦ Real.log (u - 1) / Real.log u) atTop (𝓝 1) := by
  have hsub : Tendsto (fun u : ℝ ↦ 1 - 1 / u) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  have hlogsub : Tendsto (fun u : ℝ ↦ Real.log (1 - 1 / u)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hsub
  have hterm : Tendsto (fun u : ℝ ↦ 1 + Real.log (1 - 1 / u) / Real.log u) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hlogsub.div_atTop Real.tendsto_log_atTop)
  refine hterm.congr' ?_
  filter_upwards [Ioi_mem_atTop (1 : ℝ)] with u hu
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hu1 : 0 < u - 1 := sub_pos.mpr hu
  have hlog_ne : Real.log u ≠ 0 := (Real.log_pos hu).ne'
  have h1 : 1 - 1 / u = (u - 1) / u := by field_simp [hu0.ne']
  rw [h1, Real.log_div hu1.ne' hu0.ne']
  field_simp [hlog_ne]
  ring

private lemma eventually_integral_exp_neg_dickmanParamLowerExp_gt {K : ℝ} (hK : 1 < K) :
    ∃ U₀ : ℝ, 4 ≤ U₀ ∧ ∀ u : ℝ, U₀ ≤ u →
      u * Real.exp (-dickmanParamLowerExp K u) <
        ∫ t in (u - 1)..u, Real.exp (-dickmanParamLowerExp K t) := by
  have hK_pos : 0 < K := zero_lt_one.trans hK
  let L : ℝ → ℝ := fun u ↦ Real.log (K * (u - 1) * Real.log (u - 1))
  have hsub_atTop : Tendsto (fun u : ℝ ↦ u - 1) atTop atTop :=
    tendsto_id.atTop_add tendsto_const_nhds
  have hlogsub_atTop : Tendsto (fun u : ℝ ↦ Real.log (u - 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp hsub_atTop
  have hloglog : Tendsto (fun u : ℝ ↦ Real.log (Real.log (u - 1)) / Real.log u) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ Real.log (Real.log (u - 1)) / Real.log (u - 1)) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlogsub_atTop
    have hmul : Tendsto (fun u : ℝ ↦ (Real.log (Real.log (u - 1)) / Real.log (u - 1)) *
        (Real.log (u - 1) / Real.log u)) atTop (𝓝 0) := by
      simpa using h1.mul tendsto_log_sub_one_div_log
    refine hmul.congr' ?_
    filter_upwards [Ioi_mem_atTop (2 : ℝ)] with u hu
    rw [Set.mem_Ioi] at hu
    exact div_mul_div_cancel₀ (Real.log_pos (by linarith)).ne'
  have hL_div : Tendsto (fun u : ℝ ↦ L u / Real.log u) atTop (𝓝 1) := by
    have hKterm : Tendsto (fun u : ℝ ↦ Real.log K / Real.log u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have hsum : Tendsto (fun u : ℝ ↦ Real.log K / Real.log u +
        Real.log (u - 1) / Real.log u + Real.log (Real.log (u - 1)) / Real.log u)
        atTop (𝓝 1) := by
      simpa using (hKterm.add tendsto_log_sub_one_div_log).add hloglog
    refine hsum.congr' ?_
    filter_upwards [Ioi_mem_atTop (2 : ℝ)] with u hu
    rw [Set.mem_Ioi] at hu
    have hw0 : 0 < u - 1 := by linarith
    have hlw0 : 0 < Real.log (u - 1) := Real.log_pos (by linarith)
    dsimp [L]
    rw [Real.log_mul (by positivity) hlw0.ne', Real.log_mul hK_pos.ne' hw0.ne']
    ring
  have hratio_div : Tendsto (fun u : ℝ ↦ (Real.exp (L u) - 1) / (u * Real.log u)) atTop (𝓝 K) := by
    have h1 : Tendsto (fun u : ℝ ↦ 1 - 1 / u) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    have h2 : Tendsto (fun u : ℝ ↦ 1 / (u * Real.log u)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop)
    have hcomb : Tendsto (fun u : ℝ ↦
        K * (1 - 1 / u) * (Real.log (u - 1) / Real.log u) - 1 / (u * Real.log u))
        atTop (𝓝 K) := by
      simpa using (((tendsto_const_nhds (x := K)).mul h1).mul tendsto_log_sub_one_div_log).sub h2
    refine hcomb.congr' ?_
    filter_upwards [Ioi_mem_atTop (2 : ℝ)] with u hu
    rw [Set.mem_Ioi] at hu
    have hu0 : 0 < u := by linarith
    have hw0 : 0 < u - 1 := by linarith
    have hlw0 : 0 < Real.log (u - 1) := Real.log_pos (by linarith)
    have hlogu0 : 0 < Real.log u := Real.log_pos (by linarith)
    dsimp [L]
    rw [Real.exp_log (by positivity)]
    field_simp [hu0.ne', hlogu0.ne']
  have hL_atTop : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp
      ((Filter.Tendsto.const_mul_atTop hK_pos hsub_atTop).atTop_mul_atTop₀ hlogsub_atTop)
  have hev : ∀ᶠ u : ℝ in atTop,
      4 ≤ u ∧ 0 < L u ∧ u * L u < Real.exp (L u) - 1 := by
    have hdiff : Tendsto (fun u : ℝ ↦ (Real.exp (L u) - 1) / (u * Real.log u) - L u / Real.log u)
        atTop (𝓝 (K - 1)) := hratio_div.sub hL_div
    filter_upwards [eventually_ge_atTop (4 : ℝ), hL_atTop.eventually_gt_atTop 0,
      hdiff.eventually (Ioi_mem_nhds (sub_pos.mpr hK))] with u hu4 hL_pos hgap
    refine ⟨hu4, hL_pos, ?_⟩
    have hu_pos : 0 < u := by linarith
    have hlogu_pos : 0 < Real.log u := Real.log_pos (by linarith)
    have hmul_pos : 0 < u * Real.log u := mul_pos hu_pos hlogu_pos
    have hlt : L u / Real.log u < (Real.exp (L u) - 1) / (u * Real.log u) := sub_pos.mp hgap
    have heq : L u / Real.log u = (u * L u) / (u * Real.log u) := by
      field_simp [hu_pos.ne', hlogu_pos.ne']
    rw [heq, div_lt_div_iff_of_pos_right hmul_pos] at hlt
    exact hlt
  obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp hev
  refine ⟨max U₁ 4, le_max_right _ _, fun u hu ↦ ?_⟩
  rcases hU₁ u ((le_max_left _ _).trans hu) with ⟨hu4, hL_pos, hLu⟩
  have hL_gt : u < (Real.exp (L u) - 1) / L u := (lt_div_iff₀ hL_pos).mpr hLu
  let G : ℝ → ℝ := fun x ↦ Real.exp (-dickmanParamLowerExp K (max 2 x))
  have hG_cont : Continuous G := by
    refine Real.continuous_exp.comp (Continuous.neg (continuous_iff_continuousAt.mpr fun x ↦ ?_))
    exact (hasDerivAt_dickmanParamLowerExp hK_pos
      (lt_of_lt_of_le one_lt_two (le_max_left 2 x))).continuousAt.comp
      (continuous_const.max continuous_id).continuousAt
  have hcomp : ∫ s in (0 : ℝ)..1, G (u - s) =
      ∫ t in (u - 1)..u, Real.exp (-dickmanParamLowerExp K t) := by
    have hc : ∫ s in (0 : ℝ)..1, G (u - s) = ∫ t in (u - 1)..u, G t := by
      simp [intervalIntegral.integral_comp_sub_left G u (a := 0) (b := 1)]
    rw [hc]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    simp [G, max_eq_right (by linarith [ht.1] : 2 ≤ t)]
  rw [← hcomp]
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Real.exp (-dickmanParamLowerExp K u) * Real.exp (s * L u) ≤ G (u - s) := by
    rintro s ⟨hs0, hs1⟩
    simp only [G, max_eq_right (by linarith : 2 ≤ u - s)]
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simp
    · rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hcont : ContinuousOn (dickmanParamLowerExp K) (Set.Icc (u - s) u) := fun x hx ↦
        (hasDerivAt_dickmanParamLowerExp hK_pos
          (by linarith [hx.1])).continuousAt.continuousWithinAt
      have hdiff : ∀ x ∈ Set.Ioo (u - s) u,
          HasDerivAt (dickmanParamLowerExp K) (dickmanParamLowerDeriv K x) x := fun x hx ↦
        hasDerivAt_dickmanParamLowerExp hK_pos (by linarith [hx.1])
      obtain ⟨ξ, ⟨hξ1, _⟩, hslope⟩ := exists_hasDerivAt_eq_slope (dickmanParamLowerExp K)
        (dickmanParamLowerDeriv K) (by linarith : u - s < u) hcont hdiff
      rw [show u - (u - s) = s by ring, eq_div_iff hs_pos.ne'] at hslope
      have he_lt_3 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have hξ_ge := monotoneOn_dickmanParamLowerDeriv hK_pos
        (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) (by linarith : u - 1 ≤ ξ)
      have hL_le : L u ≤ dickmanParamLowerDeriv K (u - 1) := by
        dsimp [dickmanParamLowerDeriv, L]
        linarith [inv_pos.mpr (Real.log_pos (by linarith : 1 < u - 1))]
      nlinarith
  have hint1 : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (-dickmanParamLowerExp K u) * Real.exp (s * L u)) volume 0 1 :=
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).const_mul
      _).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ G (u - s)) volume 0 1 :=
    (hG_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have hmono_int := intervalIntegral.integral_mono_on zero_le_one hint1 hint2 hpt
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_zero_one_pos hL_pos] at hmono_int
  nlinarith [mul_lt_mul_of_pos_left hL_gt (Real.exp_pos (-dickmanParamLowerExp K u))]

/-- **Parametric de Bruijn lower bound on `dickmanRho`**: for every $\varepsilon > 0$, there exists
a constant $c > 0$ such that for every $u \ge 2$,
$$c \left(\frac{e^{1 - \varepsilon}}{u \log u}\right)^u \le \rho(u).$$ -/
theorem exists_dickmanRho_ge_exp_one_sub_div_mul_log {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ u : ℝ, 2 ≤ u →
      c * (Real.exp (1 - ε) / (u * Real.log u)) ^ u ≤ dickmanRho u := by
  set K : ℝ := Real.exp ε
  have hK_pos : 0 < K := Real.exp_pos ε
  have hK_gt : 1 < K := Real.one_lt_exp_iff.mpr hε
  obtain ⟨U₀, hU₀4, hU₀⟩ := eventually_integral_exp_neg_dickmanParamLowerExp_gt hK_gt
  let G : ℝ → ℝ := fun u ↦ Real.exp (-dickmanParamLowerExp K (max 2 u))
  have hG_cont : Continuous G := by
    refine Real.continuous_exp.comp (Continuous.neg (continuous_iff_continuousAt.mpr fun u ↦ ?_))
    exact (hasDerivAt_dickmanParamLowerExp hK_pos
      (lt_of_lt_of_le one_lt_two (le_max_left 2 u))).continuousAt.comp
      (continuous_const.max continuous_id).continuousAt
  have hG_pos : ∀ u : ℝ, 0 < G u := fun _ ↦ Real.exp_pos _
  have hrat_cont : Continuous (fun u : ℝ ↦ dickmanRho u / G u) :=
    continuous_dickmanRho.div hG_cont fun u ↦ (hG_pos u).ne'
  obtain ⟨u_min, _, hu_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by linarith : (2 : ℝ) ≤ U₀)) hrat_cont.continuousOn
  set c₁ : ℝ := dickmanRho u_min / G u_min
  have hc₁_pos : 0 < c₁ := div_pos (dickmanRho_pos u_min) (hG_pos u_min)
  set c : ℝ := c₁ / 2
  have hc_pos : 0 < c := half_pos hc₁_pos
  refine ⟨c, hc_pos, fun U hU2 ↦ ?_⟩
  have hrpow : (Real.exp (1 - ε) / (U * Real.log U)) ^ U = G U := by
    have hU0 : 0 < U := by linarith
    have hlog : 0 < Real.log U := Real.log_pos (by linarith)
    have hden : 0 < U * Real.log U := by positivity
    rw [Real.rpow_def_of_pos (div_pos (Real.exp_pos _) hden),
      Real.log_div (Real.exp_pos _).ne' hden.ne', Real.log_exp]
    have hlogK : Real.log (K * U * Real.log U) = ε + Real.log (U * Real.log U) := by
      rw [mul_assoc K, Real.log_mul hK_pos.ne' hden.ne', Real.log_exp]
    simp only [G, max_eq_right hU2, dickmanParamLowerExp, hlogK]
    congr 1
    ring
  rw [hrpow]
  have hbase : ∀ u ∈ Set.Icc (2 : ℝ) U₀, c * G u < dickmanRho u := fun u hu ↦
    (lt_div_iff₀ (hG_pos u)).mp ((half_lt_self hc₁_pos).trans_le (hu_min hu))
  by_cases hUU₀ : U ≤ U₀
  · exact (hbase U ⟨hU2, hUU₀⟩).le
  · push Not at hUU₀
    by_contra hbad
    push Not at hbad
    let T : Set ℝ := Set.Icc 2 U ∩ {u : ℝ | dickmanRho u ≤ c * G u}
    obtain ⟨u₀, ⟨⟨hu₀2, hu₀U⟩, hu₀_le⟩, hu₀_min⟩ :=
      (isCompact_Icc.inter_right
        (isClosed_le continuous_dickmanRho (continuous_const.mul hG_cont))).exists_isMinOn
        ⟨U, ⟨hU2, le_rfl⟩, hbad.le⟩ continuous_id.continuousOn
    have hu₀_le' : dickmanRho u₀ ≤ c * G u₀ := hu₀_le
    have hu₀_gtU₀ : U₀ < u₀ := by
      by_contra hleU₀
      push Not at hleU₀
      exact (hbase u₀ ⟨hu₀2, hleU₀⟩).not_ge hu₀_le'
    have hIco : ∀ t ∈ Set.Ico (u₀ - 1) u₀, c * G t ≤ dickmanRho t := by
      rintro t ⟨ht1, ht2⟩
      by_contra hlt
      push Not at hlt
      have htT : t ∈ T := ⟨⟨by linarith, ht2.le.trans hu₀U⟩, hlt.le⟩
      exact ht2.not_ge (hu₀_min htT)
    have hprev : ∀ t ∈ Set.Icc (u₀ - 1) u₀, c * G t ≤ dickmanRho t := by
      rw [← closure_Ico (by linarith : u₀ - 1 ≠ u₀)]
      exact isClosed_le (continuous_const.mul hG_cont) continuous_dickmanRho
        |>.closure_subset_iff.mpr hIco
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ c * G t) volume (u₀ - 1) u₀ :=
      (continuous_const.mul hG_cont).intervalIntegrable _ _
    have hint_ge := intervalIntegral.integral_mono_on (by linarith) hint1
      (continuous_dickmanRho.intervalIntegrable (μ := volume) _ _) hprev
    have hG_Icc : ∫ t in (u₀ - 1)..u₀, G t =
        ∫ t in (u₀ - 1)..u₀, Real.exp (-dickmanParamLowerExp K t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      simp [G, max_eq_right (by linarith [ht.1] : 2 ≤ t)]
    have hstrict := hU₀ u₀ hu₀_gtU₀.le
    have hG_u0 : G u₀ = Real.exp (-dickmanParamLowerExp K u₀) := by
      simp [G, max_eq_right (by linarith : 2 ≤ u₀)]
    rw [← hG_Icc, ← hG_u0] at hstrict
    rw [intervalIntegral.integral_const_mul,
      ← mul_dickmanRho_eq_integral (by linarith : 1 ≤ u₀)] at hint_ge
    have : c * (u₀ * G u₀) < u₀ * dickmanRho u₀ :=
      (mul_lt_mul_of_pos_left hstrict hc_pos).trans_le hint_ge
    nlinarith

private noncomputable def dickmanParamUpperExp (ε t : ℝ) : ℝ :=
  t * Real.log (t * Real.log t) - (1 + ε) * t

private noncomputable def dickmanParamUpperDeriv (ε t : ℝ) : ℝ :=
  Real.log (t * Real.log t) + (Real.log t)⁻¹ - ε

private lemma hasDerivAt_dickmanParamUpperExp {ε t : ℝ} (ht : 1 < t) :
    HasDerivAt (dickmanParamUpperExp ε) (dickmanParamUpperDeriv ε t) t := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hlog_pos : 0 < Real.log t := Real.log_pos ht
  have hinner_pos : 0 < t * Real.log t := by positivity
  have hinner : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (Real.log t + 1) t := by
    convert (hasDerivAt_id' t).mul (Real.hasDerivAt_log ht0.ne') using 1
    field_simp [ht0.ne']
  refine (((hasDerivAt_id' t).mul (hinner.log hinner_pos.ne')).sub
    ((hasDerivAt_id' t).const_mul (1 + ε))).congr_deriv ?_
  dsimp [dickmanParamUpperDeriv]
  field_simp [ht0.ne', hlog_pos.ne']
  ring

private lemma eventually_integral_exp_neg_dickmanParamUpperExp_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ U₀ : ℝ, 4 ≤ U₀ ∧ ∀ u : ℝ, U₀ ≤ u →
      ∫ t in (u - 1)..u, Real.exp (-dickmanParamUpperExp ε t) <
        u * Real.exp (-dickmanParamUpperExp ε u) := by
  let L : ℝ → ℝ := fun u ↦ Real.log (u * Real.log u) - ε / 2
  have hsub_atTop : Tendsto (fun u : ℝ ↦ u - 1) atTop atTop :=
    tendsto_id.atTop_add tendsto_const_nhds
  have hinv_sub : Tendsto (fun u : ℝ ↦ (Real.log (u - 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hsub_atTop)
  have hloglog : Tendsto (fun u : ℝ ↦ Real.log (Real.log u) / Real.log u) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have hL_div : Tendsto (fun u : ℝ ↦ L u / Real.log u) atTop (𝓝 1) := by
    have hconst : Tendsto (fun u : ℝ ↦ (ε / 2) / Real.log u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have hcomb : Tendsto (fun u : ℝ ↦
        1 + Real.log (Real.log u) / Real.log u - (ε / 2) / Real.log u) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.add hloglog).sub hconst
    refine hcomb.congr' ?_
    filter_upwards [Ioi_mem_atTop (1 : ℝ)] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    have hlu0 : 0 < Real.log u := Real.log_pos hu
    dsimp [L]
    rw [Real.log_mul hu0.ne' hlu0.ne']
    field_simp [hlu0.ne']
  have hexp_lt_one : Real.exp (-ε / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hev : ∀ᶠ u : ℝ in atTop,
      4 ≤ u ∧ 0 < L u ∧ (Real.log (u - 1))⁻¹ ≤ ε / 2 ∧ Real.exp (-ε / 2) < L u / Real.log u := by
    have hL_atTop : Tendsto L atTop atTop :=
      (Real.tendsto_log_atTop.comp (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop)).atTop_add
        tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (4 : ℝ), hL_atTop.eventually_gt_atTop 0,
      hinv_sub.eventually_le_const (half_pos hε), hL_div.eventually (Ioi_mem_nhds hexp_lt_one)]
      with u hu4 hL_pos hinv hrat
    exact ⟨hu4, hL_pos, hinv, hrat⟩
  obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp hev
  refine ⟨max U₁ 4, le_max_right _ _, fun u hu ↦ ?_⟩
  rcases hU₁ u ((le_max_left _ _).trans hu) with ⟨hu4, hL_pos, hinv, hrat⟩
  have hu_pos : 0 < u := by linarith
  have hlu_pos : 0 < Real.log u := Real.log_pos (by linarith)
  have hulu_pos : 0 < u * Real.log u := mul_pos hu_pos hlu_pos
  have hdiv_lt : (Real.exp (L u) - 1) / L u < u := by
    rw [div_lt_iff₀ hL_pos]
    have hL_lt : u * Real.log u * Real.exp (-ε / 2) < u * L u := by
      have h1 := (lt_div_iff₀ hlu_pos).mp hrat
      nlinarith
    have hexpL : Real.exp (L u) = u * Real.log u * Real.exp (-ε / 2) := by
      dsimp [L]
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hulu_pos, show -(ε / 2) = -ε / 2 by ring]
    linarith
  let G : ℝ → ℝ := fun x ↦ Real.exp (-dickmanParamUpperExp ε (max 2 x))
  have hG_cont : Continuous G := by
    refine Real.continuous_exp.comp (Continuous.neg (continuous_iff_continuousAt.mpr fun x ↦ ?_))
    exact (hasDerivAt_dickmanParamUpperExp
      (lt_of_lt_of_le one_lt_two (le_max_left 2 x))).continuousAt.comp
      (continuous_const.max continuous_id).continuousAt
  have hcomp : ∫ s in (0 : ℝ)..1, G (u - s) =
      ∫ t in (u - 1)..u, Real.exp (-dickmanParamUpperExp ε t) := by
    have hc : ∫ s in (0 : ℝ)..1, G (u - s) = ∫ t in (u - 1)..u, G t := by
      simp [intervalIntegral.integral_comp_sub_left G u (a := 0) (b := 1)]
    rw [hc]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    simp [G, max_eq_right (by linarith [ht.1] : 2 ≤ t)]
  rw [← hcomp]
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      G (u - s) ≤ Real.exp (-dickmanParamUpperExp ε u) * Real.exp (s * L u) := by
    rintro s ⟨hs0, hs1⟩
    simp only [G, max_eq_right (by linarith : 2 ≤ u - s)]
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simp
    · rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hcont : ContinuousOn (dickmanParamUpperExp ε) (Set.Icc (u - s) u) := fun x hx ↦
        (hasDerivAt_dickmanParamUpperExp (by linarith [hx.1])).continuousAt.continuousWithinAt
      have hdiff : ∀ x ∈ Set.Ioo (u - s) u,
          HasDerivAt (dickmanParamUpperExp ε) (dickmanParamUpperDeriv ε x) x := fun x hx ↦
        hasDerivAt_dickmanParamUpperExp (by linarith [hx.1])
      obtain ⟨ξ, ⟨hξ1, hξ2⟩, hslope⟩ := exists_hasDerivAt_eq_slope (dickmanParamUpperExp ε)
        (dickmanParamUpperDeriv ε) (by linarith : u - s < u) hcont hdiff
      rw [show u - (u - s) = s by ring, eq_div_iff hs_pos.ne'] at hslope
      have hw_pos : 0 < u - 1 := by linarith
      have hlw_pos : 0 < Real.log (u - 1) := Real.log_pos (by linarith)
      have hξ_pos : 0 < ξ := by linarith
      have hlξ_le : Real.log ξ ≤ Real.log u := Real.log_le_log hξ_pos hξ2.le
      have hlξ_ge : Real.log (u - 1) ≤ Real.log ξ := Real.log_le_log hw_pos (by linarith)
      have hinvξ : (Real.log ξ)⁻¹ ≤ (Real.log (u - 1))⁻¹ :=
        inv_anti₀ hlw_pos hlξ_ge
      have hlog_mul : Real.log (ξ * Real.log ξ) ≤ Real.log (u * Real.log u) :=
        Real.log_le_log (mul_pos hξ_pos (hlw_pos.trans_le hlξ_ge))
          (mul_le_mul hξ2.le hlξ_le (hlw_pos.le.trans hlξ_ge) hu_pos.le)
      have hderiv_le : dickmanParamUpperDeriv ε ξ ≤ L u := by
        dsimp [dickmanParamUpperDeriv, L]
        linarith
      nlinarith
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ G (u - s)) volume 0 1 :=
    (hG_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (-dickmanParamUpperExp ε u) * Real.exp (s * L u)) volume 0 1 :=
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).const_mul
      _).intervalIntegrable _ _
  have hmono_int := intervalIntegral.integral_mono_on zero_le_one hint1 hint2 hpt
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_zero_one_pos hL_pos] at hmono_int
  nlinarith [mul_lt_mul_of_pos_left hdiv_lt (Real.exp_pos (-dickmanParamUpperExp ε u))]

/-- **Parametric de Bruijn upper bound on `dickmanRho`**: for every $\varepsilon > 0$, there exists
a constant $C > 0$ such that for every $u \ge 2$,
$$\rho(u) \le C \left(\frac{e^{1 + \varepsilon}}{u \log u}\right)^u.$$ -/
theorem exists_dickmanRho_le_exp_one_add_div_mul_log {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ u : ℝ, 2 ≤ u →
      dickmanRho u ≤ C * (Real.exp (1 + ε) / (u * Real.log u)) ^ u := by
  obtain ⟨U₀, hU₀4, hU₀⟩ := eventually_integral_exp_neg_dickmanParamUpperExp_lt hε
  let G : ℝ → ℝ := fun u ↦ Real.exp (-dickmanParamUpperExp ε (max 2 u))
  have hG_cont : Continuous G := by
    refine Real.continuous_exp.comp (Continuous.neg (continuous_iff_continuousAt.mpr fun u ↦ ?_))
    exact (hasDerivAt_dickmanParamUpperExp
      (lt_of_lt_of_le one_lt_two (le_max_left 2 u))).continuousAt.comp
      (continuous_const.max continuous_id).continuousAt
  have hG_pos : ∀ u : ℝ, 0 < G u := fun _ ↦ Real.exp_pos _
  have hrat_cont : Continuous (fun u : ℝ ↦ dickmanRho u / G u) :=
    continuous_dickmanRho.div hG_cont fun u ↦ (hG_pos u).ne'
  obtain ⟨u_max, _, hu_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by linarith : (2 : ℝ) ≤ U₀)) hrat_cont.continuousOn
  set C₁ : ℝ := dickmanRho u_max / G u_max
  have hC₁_pos : 0 < C₁ := div_pos (dickmanRho_pos u_max) (hG_pos u_max)
  set C : ℝ := 2 * C₁
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun U hU2 ↦ ?_⟩
  have hrpow : (Real.exp (1 + ε) / (U * Real.log U)) ^ U = G U := by
    have hU0 : 0 < U := by linarith
    have hlog : 0 < Real.log U := Real.log_pos (by linarith)
    have hden : 0 < U * Real.log U := by positivity
    rw [Real.rpow_def_of_pos (div_pos (Real.exp_pos _) hden),
      Real.log_div (Real.exp_pos _).ne' hden.ne', Real.log_exp]
    simp only [G, max_eq_right hU2, dickmanParamUpperExp]
    congr 1
    ring
  rw [hrpow]
  have hbase : ∀ u ∈ Set.Icc (2 : ℝ) U₀, dickmanRho u < C * G u := fun u hu ↦ by
    have hle : dickmanRho u / G u ≤ C₁ := hu_max hu
    exact (div_lt_iff₀ (hG_pos u)).mp (hle.trans_lt (by linarith))
  by_cases hUU₀ : U ≤ U₀
  · exact (hbase U ⟨hU2, hUU₀⟩).le
  · push Not at hUU₀
    by_contra hbad
    push Not at hbad
    let T : Set ℝ := Set.Icc 2 U ∩ {u : ℝ | C * G u ≤ dickmanRho u}
    obtain ⟨u₀, ⟨⟨hu₀2, hu₀U⟩, hu₀_ge⟩, hu₀_min⟩ :=
      (isCompact_Icc.inter_right
        (isClosed_le (continuous_const.mul hG_cont) continuous_dickmanRho)).exists_isMinOn
        ⟨U, ⟨hU2, le_rfl⟩, hbad.le⟩ continuous_id.continuousOn
    have hu₀_ge' : C * G u₀ ≤ dickmanRho u₀ := hu₀_ge
    have hu₀_gtU₀ : U₀ < u₀ := by
      by_contra hleU₀
      push Not at hleU₀
      exact (hbase u₀ ⟨hu₀2, hleU₀⟩).not_ge hu₀_ge'
    have hIco : ∀ t ∈ Set.Ico (u₀ - 1) u₀, dickmanRho t ≤ C * G t := by
      rintro t ⟨ht1, ht2⟩
      by_contra hgt
      push Not at hgt
      have htT : t ∈ T := ⟨⟨by linarith, ht2.le.trans hu₀U⟩, hgt.le⟩
      exact ht2.not_ge (hu₀_min htT)
    have hprev : ∀ t ∈ Set.Icc (u₀ - 1) u₀, dickmanRho t ≤ C * G t := by
      rw [← closure_Ico (by linarith : u₀ - 1 ≠ u₀)]
      exact isClosed_le continuous_dickmanRho (continuous_const.mul hG_cont)
        |>.closure_subset_iff.mpr hIco
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ C * G t) volume (u₀ - 1) u₀ :=
      (continuous_const.mul hG_cont).intervalIntegrable _ _
    have hint_le := intervalIntegral.integral_mono_on (by linarith)
      (continuous_dickmanRho.intervalIntegrable (μ := volume) _ _) hint2 hprev
    have hG_Icc : ∫ t in (u₀ - 1)..u₀, G t =
        ∫ t in (u₀ - 1)..u₀, Real.exp (-dickmanParamUpperExp ε t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      simp [G, max_eq_right (by linarith [ht.1] : 2 ≤ t)]
    have hstrict := hU₀ u₀ hu₀_gtU₀.le
    have hG_u0 : G u₀ = Real.exp (-dickmanParamUpperExp ε u₀) := by
      simp [G, max_eq_right (by linarith : 2 ≤ u₀)]
    rw [← hG_Icc, ← hG_u0] at hstrict
    rw [intervalIntegral.integral_const_mul,
      ← mul_dickmanRho_eq_integral (by linarith : 1 ≤ u₀)] at hint_le
    have : u₀ * dickmanRho u₀ < C * (u₀ * G u₀) :=
      hint_le.trans_lt (mul_lt_mul_of_pos_left hstrict hC_pos)
    nlinarith

/-- **De Bruijn's Dickman asymptotic**:
$$\lim_{u \to \infty} u \log u \cdot \rho(u)^{1 / u} = e.$$ -/
theorem tendsto_mul_log_mul_dickmanRho_rpow_inv :
    Tendsto (fun u : ℝ ↦ u * Real.log u * (dickmanRho u) ^ (1 / u)) atTop (𝓝 (Real.exp 1)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hcont_lo : ContinuousAt (fun x : ℝ ↦ Real.exp (1 - x)) 0 :=
    (Real.continuous_exp.comp (continuous_const.sub continuous_id)).continuousAt
  have hcont_hi : ContinuousAt (fun x : ℝ ↦ Real.exp (1 + x)) 0 :=
    (Real.continuous_exp.comp (continuous_const.add continuous_id)).continuousAt
  obtain ⟨δ₁, hδ₁, hmap₁⟩ := Metric.tendsto_nhds_nhds.mp hcont_lo (η / 2) (half_pos hη)
  obtain ⟨δ₂, hδ₂, hmap₂⟩ := Metric.tendsto_nhds_nhds.mp hcont_hi (η / 2) (half_pos hη)
  set ε : ℝ := min δ₁ δ₂ / 2
  have hε : 0 < ε := half_pos (lt_min hδ₁ hδ₂)
  have hlo_gap : Real.exp 1 - η / 2 < Real.exp (1 - ε) := by
    have hd_lt : dist ε 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε]
      exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left δ₁ δ₂)
    have hd := hmap₁ hd_lt
    simp only [Real.dist_eq, sub_zero] at hd
    linarith [(abs_lt.mp hd).1]
  have hhi_gap : Real.exp (1 + ε) < Real.exp 1 + η / 2 := by
    have hd_lt : dist ε 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε]
      exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right δ₁ δ₂)
    have hd := hmap₂ hd_lt
    simp only [Real.dist_eq, add_zero] at hd
    linarith [(abs_lt.mp hd).2]
  obtain ⟨c, hc_pos, hc_bd⟩ := exists_dickmanRho_ge_exp_one_sub_div_mul_log hε
  obtain ⟨C, hC_pos, hC_bd⟩ := exists_dickmanRho_le_exp_one_add_div_mul_log hε
  have hc_lim : Tendsto (fun u : ℝ ↦ c ^ (1 / u) * Real.exp (1 - ε))
      atTop (𝓝 (Real.exp (1 - ε))) := by
    have h1 : Tendsto (fun u : ℝ ↦ c ^ (1 / u)) atTop (𝓝 1) := by
      simpa [one_div] using
        (tendsto_const_nhds (x := c)).rpow tendsto_inv_atTop_zero (Or.inl hc_pos.ne')
    simpa using h1.mul_const (Real.exp (1 - ε))
  have hC_lim : Tendsto (fun u : ℝ ↦ C ^ (1 / u) * Real.exp (1 + ε))
      atTop (𝓝 (Real.exp (1 + ε))) := by
    have h1 : Tendsto (fun u : ℝ ↦ C ^ (1 / u)) atTop (𝓝 1) := by
      simpa [one_div] using
        (tendsto_const_nhds (x := C)).rpow tendsto_inv_atTop_zero (Or.inl hC_pos.ne')
    simpa using h1.mul_const (Real.exp (1 + ε))
  have hev : ∀ᶠ u : ℝ in atTop,
      2 ≤ u ∧ Real.exp 1 - η < c ^ (1 / u) * Real.exp (1 - ε) ∧
        C ^ (1 / u) * Real.exp (1 + ε) < Real.exp 1 + η := by
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      hc_lim.eventually (Ioi_mem_nhds (show Real.exp 1 - η < Real.exp (1 - ε) by linarith)),
      hC_lim.eventually (Iio_mem_nhds (show Real.exp (1 + ε) < Real.exp 1 + η by linarith))]
      with u hu hlo hhi
    exact ⟨hu, hlo, hhi⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun u hu ↦ ?_⟩
  rcases hN u hu with ⟨hu2, hlo_u, hhi_u⟩
  have hu0 : 0 < u := by linarith
  have hlu0 : 0 < Real.log u := Real.log_pos (by linarith)
  have hden0 : 0 < u * Real.log u := mul_pos hu0 hlu0
  have hqlo0 : 0 ≤ Real.exp (1 - ε) / (u * Real.log u) := (div_pos (Real.exp_pos _) hden0).le
  have hqhi0 : 0 ≤ Real.exp (1 + ε) / (u * Real.log u) := (div_pos (Real.exp_pos _) hden0).le
  have hpow_lo :
      c ^ (1 / u) * (Real.exp (1 - ε) / (u * Real.log u)) ≤ (dickmanRho u) ^ (1 / u) := by
    have hr := Real.rpow_le_rpow (by positivity) (hc_bd u hu2) (one_div_nonneg.mpr hu0.le)
    rw [Real.mul_rpow hc_pos.le (Real.rpow_nonneg hqlo0 _), ← Real.rpow_mul hqlo0,
      mul_one_div_cancel hu0.ne', Real.rpow_one] at hr
    exact hr
  have hpow_hi :
      (dickmanRho u) ^ (1 / u) ≤ C ^ (1 / u) * (Real.exp (1 + ε) / (u * Real.log u)) := by
    have hr := Real.rpow_le_rpow (dickmanRho_nonneg u) (hC_bd u hu2) (one_div_nonneg.mpr hu0.le)
    rw [Real.mul_rpow hC_pos.le (Real.rpow_nonneg hqhi0 _), ← Real.rpow_mul hqhi0,
      mul_one_div_cancel hu0.ne', Real.rpow_one] at hr
    exact hr
  have hlo_mul : c ^ (1 / u) * Real.exp (1 - ε) ≤ u * Real.log u * (dickmanRho u) ^ (1 / u) := by
    have hm := mul_le_mul_of_nonneg_left hpow_lo hden0.le
    have heq : u * Real.log u * (c ^ (1 / u) * (Real.exp (1 - ε) / (u * Real.log u))) =
        c ^ (1 / u) * Real.exp (1 - ε) := by
      field_simp [hden0.ne']
    linarith [hm, heq]
  have hhi_mul : u * Real.log u * (dickmanRho u) ^ (1 / u) ≤ C ^ (1 / u) * Real.exp (1 + ε) := by
    have hm := mul_le_mul_of_nonneg_left hpow_hi hden0.le
    have heq : u * Real.log u * (C ^ (1 / u) * (Real.exp (1 + ε) / (u * Real.log u))) =
        C ^ (1 / u) * Real.exp (1 + ε) := by
      field_simp [hden0.ne']
    linarith [hm, heq]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Remainder form of de Bruijn's Dickman asymptotic:
$$\lim_{u \to \infty} \bigl(u \log u \cdot \rho(u)^{1 / u} - e\bigr) = 0.$$ -/
theorem tendsto_mul_log_mul_dickmanRho_rpow_inv_sub_exp :
    Tendsto (fun u : ℝ ↦ u * Real.log u * (dickmanRho u) ^ (1 / u) - Real.exp 1) atTop (𝓝 0) := by
  simpa using tendsto_mul_log_mul_dickmanRho_rpow_inv.sub_const (Real.exp 1)

/-- Logarithmic de Bruijn asymptotic for `dickmanRho`:
$$\lim_{u \to \infty} \frac{\log \rho(u)}{-u \log u} = 1.$$ -/
theorem tendsto_log_dickmanRho_div_neg_mul_log :
    Tendsto (fun u : ℝ ↦ Real.log (dickmanRho u) / (-u * Real.log u)) atTop (𝓝 1) := by
  let f : ℝ → ℝ := fun u ↦ u * Real.log u * (dickmanRho u) ^ (1 / u)
  have hlogf : Tendsto (fun u : ℝ ↦ Real.log (f u)) atTop (𝓝 1) := by
    have h1 := (Real.continuousAt_log (Real.exp_ne_zero 1)).tendsto.comp
      tendsto_mul_log_mul_dickmanRho_rpow_inv
    rwa [Real.log_exp] at h1
  have hloglog : Tendsto (fun u : ℝ ↦ Real.log (Real.log u) / Real.log u) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have hterm : Tendsto (fun u : ℝ ↦ Real.log (f u) / Real.log u) atTop (𝓝 0) :=
    hlogf.div_atTop Real.tendsto_log_atTop
  have hcomb : Tendsto (fun u : ℝ ↦ 1 + Real.log (Real.log u) / Real.log u -
      Real.log (f u) / Real.log u) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add hloglog).sub hterm
  refine hcomb.congr' ?_
  filter_upwards [Ioi_mem_atTop (1 : ℝ)] with u hu
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hlog0 : 0 < Real.log u := Real.log_pos hu
  have hmul0 : 0 < u * Real.log u := mul_pos hu0 hlog0
  have hrho0 : 0 < dickmanRho u := dickmanRho_pos u
  have hrpow0 : 0 < (dickmanRho u) ^ (1 / u) := Real.rpow_pos_of_pos hrho0 _
  have hfeq : Real.log (f u) = Real.log u + Real.log (Real.log u) +
      (1 / u) * Real.log (dickmanRho u) := by
    dsimp [f]
    rw [Real.log_mul hmul0.ne' hrpow0.ne', Real.log_mul hu0.ne' hlog0.ne',
      Real.log_rpow hrho0]
  rw [hfeq]
  field_simp [hu0.ne', hlog0.ne']
  ring

end DeBruijnAsymptotic

/-! ### Full-Range Smooth Counting ($u > 0$) and Rankin Polylogarithmic Asymptotic -/

section SmoothCountingAndRankinPolylog

/-- Full-range smooth number counting asymptotic for `Nat.smoothUpToReal`:
for every fixed $u > 0$, $|\mathcal{S}(x, x^{1 / u})| / x \to \rho(u)$ as $x \to \infty$. -/
theorem Nat.tendsto_card_smoothUpToReal_div_atTop_pos {u : ℝ} (hu : 0 < u) :
    Tendsto (fun x : ℝ ↦ ((Nat.smoothUpToReal x (x ^ (1 / u))).card : ℝ) / x)
      atTop (𝓝 (dickmanRho u)) := by
  by_cases hu1 : 1 ≤ u
  · exact Nat.tendsto_card_smoothUpToReal_div_atTop hu1
  · push Not at hu1
    have hinv_ge : 1 ≤ 1 / u := (one_le_div hu).mpr hu1.le
    have hfloor_lim : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1) := by
      have hlo : Tendsto (fun x : ℝ ↦ 1 - 1 / x) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hx0 : 0 < x := by linarith
        rw [show (1 : ℝ) - 1 / x = (x - 1) / x by field_simp [hx0.ne']]
        exact div_le_div_of_nonneg_right (Nat.sub_one_lt_floor x).le hx0.le
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hx0 : 0 < x := by linarith
        exact (div_le_one hx0).mpr (Nat.floor_le hx0.le)
    rw [dickmanRho_of_le_one hu1.le]
    refine hfloor_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hsubset : Nat.smoothUpToReal x (x ^ (1 / u)) = Finset.Icc 1 ⌊x⌋₊ := by
      ext d
      simp only [Nat.mem_smoothUpToReal, Finset.mem_Icc, and_iff_left_iff_imp]
      intro hd p hp
      have hpd : (p : ℝ) ≤ d := Nat.cast_le.mpr (Nat.le_of_mem_primeFactors hp)
      have hdx : (d : ℝ) ≤ x := (Nat.cast_le.mpr hd.2).trans (Nat.floor_le (by linarith))
      exact (hpd.trans hdx).trans (by simpa using Real.rpow_le_rpow_of_exponent_le hx hinv_ge)
    rw [hsubset, Nat.card_Icc, Nat.add_sub_cancel]

/-- Full-range smooth number counting asymptotic in terms of `Nat.smoothNumbers`:
for every fixed $u > 0$,
$$\frac{|\{n \in [1, \lfloor x \rfloor_+] :
    n \in \mathcal{S}(\lfloor x^{1 / u} \rfloor_+ + 1)\}|}{x} \longrightarrow \rho(u)$$
as $x \to \infty$. -/
theorem Nat.tendsto_card_filter_smoothNumbers_div_atTop_pos {u : ℝ} (hu : 0 < u) :
    Tendsto
      (fun x : ℝ ↦
        (((Finset.Icc 1 ⌊x⌋₊).filter
          (· ∈ Nat.smoothNumbers (⌊x ^ (1 / u)⌋₊ + 1))).card : ℝ) / x)
      atTop (𝓝 (dickmanRho u)) := by
  refine (Nat.tendsto_card_smoothUpToReal_div_atTop_pos hu).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  rw [Nat.smoothUpToReal_eq_smoothNumbersUpTo (Real.rpow_nonneg hx0 _)]
  congr 3
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_smoothNumbersUpTo]
  exact ⟨fun ⟨hnx, hmem⟩ ↦
      ⟨⟨Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hmem), hnx⟩, hmem⟩,
    fun ⟨⟨_, hnx⟩, hmem⟩ ↦ ⟨hnx, hmem⟩⟩

private lemma prod_sub_nat_eq_factorial (k : ℕ) :
    ∏ i ∈ Finset.range k, (k - i) = k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ' (fun i ↦ k + 1 - i) k, Nat.sub_zero, Nat.factorial_succ, mul_comm]
    congr 1
    rw [← ih]
    exact Finset.prod_congr rfl fun i _ ↦ Nat.succ_sub_succ k i

private lemma pow_le_choose_mul_pow {m k : ℕ} (hkm : k ≤ m) :
    m ^ k ≤ m.choose k * k ^ k := by
  have hk_fac : 0 < k.factorial := Nat.factorial_pos k
  suffices h : m ^ k * k.factorial ≤ (m.choose k * k ^ k) * k.factorial from
    Nat.le_of_mul_le_mul_right h hk_fac
  calc m ^ k * k.factorial
      = (∏ _i ∈ Finset.range k, m) * (∏ i ∈ Finset.range k, (k - i)) := by
        rw [Finset.prod_const, Finset.card_range, prod_sub_nat_eq_factorial]
    _ = ∏ i ∈ Finset.range k, m * (k - i) := Finset.prod_mul_distrib.symm
    _ ≤ ∏ i ∈ Finset.range k, (m - i) * k := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun i hi ↦ ?_
        have hik : i < k := Finset.mem_range.mp hi
        zify [hik.le, hik.le.trans hkm]
        nlinarith
    _ = (∏ i ∈ Finset.range k, (m - i)) * ∏ _i ∈ Finset.range k, k := Finset.prod_mul_distrib
    _ = m.descFactorial k * k ^ k := by
        rw [Nat.descFactorial_eq_prod_range, Finset.prod_const, Finset.card_range]
    _ = (m.choose k * k ^ k) * k.factorial := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm k.factorial, mul_right_comm]

private lemma sum_Icc_two_rpow_neg_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (M : ℕ) :
    ∑ m ∈ Finset.Icc 2 M, (m : ℝ) ^ (-σ) ≤ (M : ℝ) ^ (1 - σ) / (1 - σ) := by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  induction M with
  | zero =>
    rw [Finset.Icc_eq_empty (by decide : ¬ 2 ≤ 0), Finset.sum_empty, Nat.cast_zero,
      Real.zero_rpow h1σ.ne', zero_div]
  | succ M ih =>
    by_cases hM0 : M = 0
    · subst hM0
      simp only [Nat.zero_add, Finset.Icc_eq_empty (by decide : ¬ 2 ≤ 1), Finset.sum_empty,
        Nat.cast_one, Real.one_rpow, one_div]
      exact inv_nonneg.mpr h1σ.le
    · have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ M + 1), Nat.cast_add, Nat.cast_one]
      have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (1 - σ)) (Set.Icc (M : ℝ) (M + 1)) := by
        refine ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl ?_
        have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
        exact (hM_pos.trans_le hx.1).ne'
      have hdiff : ∀ x ∈ Set.Ioo (M : ℝ) (M + 1),
          HasDerivAt (fun t : ℝ ↦ t ^ (1 - σ)) ((1 - σ) * x ^ (-σ)) x := fun x hx ↦ by
        have hx0 : (0 : ℝ) < x := (Nat.cast_pos.mpr hM1).trans hx.1
        convert (hasDerivAt_id' x).rpow_const (Or.inl hx0.ne') using 1
        simp [sub_eq_add_neg]
      obtain ⟨ξ, ⟨hξ1, hξ2⟩, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (1 - σ))
        (fun x : ℝ ↦ (1 - σ) * x ^ (-σ)) (by linarith : (M : ℝ) < M + 1) hcont hdiff
      have hξ0 : 0 < ξ := (Nat.cast_pos.mpr hM1).trans hξ1
      have hsub_eq : (M + 1 : ℝ) - M = 1 := by ring
      rw [hsub_eq, div_one] at hslope
      have hrpow_le : ((M : ℝ) + 1) ^ (-σ) ≤ ξ ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos hξ0 hξ2.le (neg_nonpos.mpr hσ0.le)
      have hstep : ((M : ℝ) + 1) ^ (-σ) ≤
          (((M : ℝ) + 1) ^ (1 - σ) - (M : ℝ) ^ (1 - σ)) / (1 - σ) := by
        rw [le_div_iff₀ h1σ, mul_comm, ← hslope]
        exact mul_le_mul_of_nonneg_left hrpow_le h1σ.le
      rw [sub_div] at hstep
      linarith

private lemma inv_one_sub_prime_rpow_le_exp {σ : ℝ} (hσ : 0 < σ) {p : ℕ} (hp : p.Prime) :
    (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
      Real.exp ((1 - (2 : ℝ) ^ (-σ))⁻¹ * (p : ℝ) ^ (-σ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h2_lt : (2 : ℝ) ^ (-σ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hσ)
  have hp_le : (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
    Real.rpow_le_rpow_of_nonpos zero_lt_two hp2 (neg_nonpos.mpr hσ.le)
  have h2_pos : 0 < 1 - (2 : ℝ) ^ (-σ) := sub_pos.mpr h2_lt
  have hp_pos : 0 < 1 - (p : ℝ) ^ (-σ) := by linarith
  have hlog : Real.log ((1 - (p : ℝ) ^ (-σ))⁻¹) ≤
      (1 - (2 : ℝ) ^ (-σ))⁻¹ * (p : ℝ) ^ (-σ) := by
    have hlog1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hp_pos)
    have hdiv : (1 - (p : ℝ) ^ (-σ))⁻¹ - 1 = (p : ℝ) ^ (-σ) / (1 - (p : ℝ) ^ (-σ)) := by
      field_simp [hp_pos.ne']
      ring
    have hdiv2 : (p : ℝ) ^ (-σ) / (1 - (p : ℝ) ^ (-σ)) ≤
        (1 - (2 : ℝ) ^ (-σ))⁻¹ * (p : ℝ) ^ (-σ) := by
      rw [mul_comm, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg p) _) h2_pos
        (by linarith)
    exact hlog1.trans (hdiv.le.trans hdiv2)
  exact (Real.exp_log (inv_pos.mpr hp_pos)).symm.trans_le (Real.exp_le_exp.mpr hlog)

private lemma powersetCard_primesLE_le_card_smoothUpToReal {N k : ℕ} (hN : 1 ≤ N) {z : ℝ}
    (hz1 : 1 < z) (hk : (k : ℝ) ≤ Real.log (N : ℝ) / Real.log z) :
    (Nat.primesLE ⌊z⌋₊).card.choose k ≤ (Nat.smoothUpToReal (N : ℝ) z).card := by
  let P := Nat.primesLE ⌊z⌋₊
  let f : Finset ℕ → ℕ := fun S ↦ ∏ p ∈ S, p
  have hinj : Set.InjOn f (P.powersetCard k : Finset (Finset ℕ)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    have hP₁ : S₁ ⊆ P := (Finset.mem_powersetCard.mp hS₁).1
    have hP₂ : S₂ ⊆ P := (Finset.mem_powersetCard.mp hS₂).1
    ext p
    constructor <;> intro hp
    · have hp_pr : p.Prime := Nat.prime_of_mem_primesLE (hP₁ hp)
      have hdvd : p ∣ ∏ q ∈ S₂, q := by
        dsimp [f] at heq
        exact heq ▸ Finset.dvd_prod_of_mem _ hp
      obtain ⟨q, hq, hpq⟩ := (hp_pr.prime.dvd_finsetProd_iff id).mp hdvd
      have hq_pr : q.Prime := Nat.prime_of_mem_primesLE (hP₂ hq)
      rwa [(Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hpq]
    · have hp_pr : p.Prime := Nat.prime_of_mem_primesLE (hP₂ hp)
      have hdvd : p ∣ ∏ q ∈ S₁, q := by
        dsimp [f] at heq
        exact heq.symm ▸ Finset.dvd_prod_of_mem _ hp
      obtain ⟨q, hq, hpq⟩ := (hp_pr.prime.dvd_finsetProd_iff id).mp hdvd
      have hq_pr : q.Prime := Nat.prime_of_mem_primesLE (hP₁ hq)
      rwa [(Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hpq]
  have himg : (P.powersetCard k).image f ⊆ Nat.smoothUpToReal (N : ℝ) z := by
    intro n hn
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hn
    rcases Finset.mem_powersetCard.mp hS with ⟨hSP, hcard⟩
    rw [Nat.mem_smoothUpToReal_iff_prime_dvd]
    have hpos : 1 ≤ f S :=
      Finset.one_le_prod fun p hp ↦ (Nat.prime_of_mem_primesLE (hSP hp)).one_lt.le
    have hlogz : 0 < Real.log z := Real.log_pos hz1
    have hleN : (f S : ℝ) ≤ N := by
      calc (f S : ℝ)
          = ∏ p ∈ S, (p : ℝ) := Nat.cast_prod _ _
        _ ≤ ∏ _p ∈ S, z := Finset.prod_le_prod₀
            (fun p _ ↦ (Nat.cast_nonneg p : (0 : ℝ) ≤ (p : ℝ))) fun p hp ↦
            (Nat.cast_le.mpr (Nat.le_of_mem_primesLE (hSP hp))).trans (Nat.floor_le (by linarith))
        _ = z ^ k := by simp [hcard]
        _ = Real.exp ((k : ℝ) * Real.log z) := by
            rw [← Real.rpow_natCast z k, Real.rpow_def_of_pos (by linarith), mul_comm]
        _ ≤ Real.exp (Real.log (N : ℝ)) := by
            apply Real.exp_le_exp.mpr
            exact (le_div_iff₀ hlogz).mp hk
        _ = N := Real.exp_log (Nat.cast_pos.mpr hN)
    refine ⟨hpos, hleN, fun q hq hqd ↦ ?_⟩
    obtain ⟨p, hpS, hqp⟩ := (hq.prime.dvd_finsetProd_iff id).mp hqd
    have hp_pr : p.Prime := Nat.prime_of_mem_primesLE (hSP hpS)
    rw [(Nat.prime_dvd_prime_iff_eq hq hp_pr).mp hqp]
    exact (Nat.cast_le.mpr (Nat.le_of_mem_primesLE (hSP hpS))).trans (Nat.floor_le (by linarith))
  calc P.card.choose k
      = (P.powersetCard k).card := (Finset.card_powersetCard k P).symm
    _ = ((P.powersetCard k).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Nat.smoothUpToReal (N : ℝ) z).card := Finset.card_le_card himg

private lemma tendsto_log_card_smoothUpToReal_upper {A : ℝ} (hA : 1 < A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      Real.log ((Nat.smoothUpToReal (N : ℝ) ((Real.log (N : ℝ)) ^ A)).card : ℝ) /
        Real.log (N : ℝ) < 1 - 1 / A + ε := by
  set δ : ℝ := min ε (1 / A) / 2
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hδ0 : 0 < δ := half_pos (lt_min hε (one_div_pos.mpr hA0))
  have hδ_lt_eps : δ < ε := (half_lt_self (lt_min hε (one_div_pos.mpr hA0))).trans_le
    (min_le_left _ _)
  have hδ_lt_invA : δ < 1 / A := (half_lt_self (lt_min hε (one_div_pos.mpr hA0))).trans_le
    (min_le_right _ _)
  set σ : ℝ := 1 - 1 / A + δ
  have hσ0 : 0 < σ := by
    have : 1 / A < 1 := div_lt_one hA0 |>.mpr hA
    linarith
  have hσ1 : σ < 1 := by dsimp [σ]; linarith
  have hAσ : A * (1 - σ) = 1 - A * δ := by
    dsimp [σ]
    field_simp [hA0.ne']
    ring
  set K : ℝ := (1 - (2 : ℝ) ^ (-σ))⁻¹
  have herr_lim : Tendsto (fun N : ℕ ↦
      K * (Real.log (N : ℝ)) ^ (-A * δ) / (1 - σ)) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ (-A * δ)) atTop (𝓝 0) := by
      simpa [Function.comp_def, neg_mul] using (tendsto_rpow_neg_atTop (mul_pos hA0 hδ0)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using (hrpow.const_mul K).div_const (1 - σ)
  filter_upwards [eventually_ge_atTop 4,
    herr_lim.eventually (Iio_mem_nhds (show (0 : ℝ) < ε - δ by linarith))] with N hN4 herr
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hz_nn : 0 ≤ (Real.log (N : ℝ)) ^ A := Real.rpow_nonneg hlogN_pos.le A
  have hcard_pos : (0 : ℝ) < (Nat.smoothUpToReal (N : ℝ) ((Real.log (N : ℝ)) ^ A)).card := by
    have h1_mem : 1 ∈ Nat.smoothUpToReal (N : ℝ) ((Real.log (N : ℝ)) ^ A) :=
      Nat.mem_smoothUpToReal_iff_prime_dvd.mpr
        ⟨Nat.le_refl 1, by exact_mod_cast (by omega : 1 ≤ N),
          fun _ hp h1 ↦ absurd (Nat.dvd_one.mp h1) hp.ne_one⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, h1_mem⟩)
  have hprod_le : ∏ p ∈ Nat.primesLE ⌊(Real.log (N : ℝ)) ^ A⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
      Real.exp (K * ((Real.log (N : ℝ)) ^ A) ^ (1 - σ) / (1 - σ)) := by
    calc ∏ p ∈ Nat.primesLE ⌊(Real.log (N : ℝ)) ^ A⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹
        ≤ ∏ p ∈ Nat.primesLE ⌊(Real.log (N : ℝ)) ^ A⌋₊,
            Real.exp (K * (p : ℝ) ^ (-σ)) :=
          Finset.prod_le_prod₀
            (fun p hp ↦ inv_nonneg.mpr (sub_nonneg.mpr
              (Real.rpow_le_one_of_one_le_of_nonpos
                (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le : (1 : ℝ) ≤ p)
                (neg_nonpos.mpr hσ0.le))))
            fun p hp ↦ inv_one_sub_prime_rpow_le_exp hσ0 (Nat.prime_of_mem_primesLE hp)
      _ = Real.exp (∑ p ∈ Nat.primesLE ⌊(Real.log (N : ℝ)) ^ A⌋₊,
            K * (p : ℝ) ^ (-σ)) := (Real.exp_sum _ _).symm
      _ = Real.exp (K * ∑ p ∈ Nat.primesLE ⌊(Real.log (N : ℝ)) ^ A⌋₊, (p : ℝ) ^ (-σ)) := by
          rw [Finset.mul_sum]
      _ ≤ Real.exp (K * ((Real.log (N : ℝ)) ^ A) ^ (1 - σ) / (1 - σ)) := by
          apply Real.exp_le_exp.mpr
          have hsub : Nat.primesLE ⌊(Real.log (N : ℝ)) ^ A⌋₊ ⊆
              Finset.Icc 2 ⌊(Real.log (N : ℝ)) ^ A⌋₊ := fun p hp ↦
            Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).two_le, Nat.le_of_mem_primesLE hp⟩
          have hsum_pr : ∑ p ∈ Nat.primesLE ⌊(Real.log (N : ℝ)) ^ A⌋₊, (p : ℝ) ^ (-σ) ≤
              (⌊(Real.log (N : ℝ)) ^ A⌋₊ : ℝ) ^ (1 - σ) / (1 - σ) :=
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
              (sum_Icc_two_rpow_neg_le hσ0 hσ1 _)
          have hfl_le : (⌊(Real.log (N : ℝ)) ^ A⌋₊ : ℝ) ^ (1 - σ) ≤
              ((Real.log (N : ℝ)) ^ A) ^ (1 - σ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hz_nn) (sub_nonneg.mpr hσ1.le)
          have hK0 : 0 ≤ K := inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos
            one_le_two (neg_nonpos.mpr hσ0.le)))
          have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
          calc K * ∑ p ∈ Nat.primesLE ⌊(Real.log (N : ℝ)) ^ A⌋₊, (p : ℝ) ^ (-σ)
              ≤ K * (((Real.log (N : ℝ)) ^ A) ^ (1 - σ) / (1 - σ)) :=
                mul_le_mul_of_nonneg_left (hsum_pr.trans (div_le_div_of_nonneg_right hfl_le h1σ.le))
                  hK0
            _ = K * ((Real.log (N : ℝ)) ^ A) ^ (1 - σ) / (1 - σ) := by ring
  have hrankin := (Nat.card_smoothUpToReal_le (by linarith : (0 : ℝ) ≤ N) hz_nn hσ0).trans
    (mul_le_mul_of_nonneg_left hprod_le (Real.rpow_nonneg (Nat.cast_nonneg N) _))
  have hlog_card : Real.log ((Nat.smoothUpToReal (N : ℝ) ((Real.log (N : ℝ)) ^ A)).card : ℝ) ≤
      σ * Real.log (N : ℝ) + K * ((Real.log (N : ℝ)) ^ A) ^ (1 - σ) / (1 - σ) := by
    have hlog := Real.log_le_log hcard_pos hrankin
    rwa [Real.log_mul (Real.rpow_pos_of_pos (by linarith) _).ne' (Real.exp_pos _).ne',
      Real.log_rpow (by linarith), Real.log_exp] at hlog
  have hpow_eq : ((Real.log (N : ℝ)) ^ A) ^ (1 - σ) / Real.log (N : ℝ) =
      (Real.log (N : ℝ)) ^ (-A * δ) := by
    rw [← Real.rpow_mul hlogN_pos.le, hAσ, ← Real.rpow_sub_one hlogN_pos.ne']
    congr 1
    ring
  have hcalc : Real.log ((Nat.smoothUpToReal (N : ℝ) ((Real.log (N : ℝ)) ^ A)).card : ℝ) /
        Real.log (N : ℝ) ≤ σ + K * ((Real.log (N : ℝ)) ^ (-A * δ)) / (1 - σ) := by
    calc Real.log ((Nat.smoothUpToReal (N : ℝ) ((Real.log (N : ℝ)) ^ A)).card : ℝ) /
          Real.log (N : ℝ)
        ≤ (σ * Real.log (N : ℝ) + K * ((Real.log (N : ℝ)) ^ A) ^ (1 - σ) / (1 - σ)) /
            Real.log (N : ℝ) := div_le_div_of_nonneg_right hlog_card hlogN_pos.le
      _ = σ + K * ((Real.log (N : ℝ)) ^ (-A * δ)) / (1 - σ) := by
          rw [add_div, mul_div_cancel_right₀ _ hlogN_pos.ne', div_div, mul_comm (1 - σ), ← div_div,
            mul_div_assoc, hpow_eq]
  dsimp [σ] at hcalc ⊢
  linarith [herr, hcalc]

private lemma tendsto_log_card_smoothUpToReal_lower {A : ℝ} (hA : 1 < A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      1 - 1 / A - ε <
        Real.log ((Nat.smoothUpToReal (N : ℝ) ((Real.log (N : ℝ)) ^ A)).card : ℝ) /
          Real.log (N : ℝ) := by
  have hA0 : 0 < A := zero_lt_one.trans hA
  set δ : ℝ := min (1 / 2) (ε / 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (half_pos hε)
  have hδ_le_half_eps : δ ≤ ε / 2 := min_le_right _ _
  have h1δ_pos : 0 < 1 - δ := by
    have : δ ≤ 1 / 2 := min_le_left _ _
    linarith
  let z : ℕ → ℝ := fun N ↦ (Real.log (N : ℝ)) ^ A
  let m : ℕ → ℕ := fun N ↦ Nat.primeCounting ⌊z N⌋₊
  let xk : ℕ → ℝ := fun N ↦ (1 - δ) * Real.log (N : ℝ) / Real.log (z N)
  let k : ℕ → ℕ := fun N ↦ ⌊xk N⌋₊
  have hlogN_atTop : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hz_atTop : Tendsto z atTop atTop :=
    (tendsto_rpow_atTop hA0).comp hlogN_atTop
  have hlogz_atTop : Tendsto (fun N : ℕ ↦ Real.log (z N)) atTop atTop :=
    Real.tendsto_log_atTop.comp hz_atTop
  have hxk_atTop : Tendsto xk atTop atTop := by
    have hloglog : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ))
        atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlogN_atTop
    have hratio : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)))
        atTop atTop := by
      have hdiv0 : Tendsto (fun N : ℕ ↦ (Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ))⁻¹)
          atTop atTop := by
        refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hloglog, ?_⟩)
        filter_upwards [hlogN_atTop.eventually_gt_atTop 1] with N hN
        exact div_pos (Real.log_pos hN) (zero_lt_one.trans hN)
      exact hdiv0.congr fun N ↦ inv_div _ _
    have hconst : Tendsto (fun N : ℕ ↦ ((1 - δ) / A) *
        (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)))) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (div_pos h1δ_pos hA0) hratio
    refine hconst.congr' ?_
    filter_upwards [hlogN_atTop.eventually_gt_atTop 1] with N hN
    dsimp [xk, z]
    rw [Real.log_rpow (zero_lt_one.trans hN)]
    ring
  have hk_div_xk : Tendsto (fun N : ℕ ↦ (k N : ℝ) / xk N) atTop (𝓝 1) := by
    have hlo : Tendsto (fun N : ℕ ↦ 1 - 1 / xk N) atTop (𝓝 1) := by
      simpa [one_div] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp hxk_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hxk_atTop.eventually_ge_atTop 1] with N hxk1
      have hxk0 : 0 < xk N := by linarith
      rw [show (1 : ℝ) - 1 / xk N = (xk N - 1) / xk N by field_simp [hxk0.ne']]
      exact div_le_div_of_nonneg_right (Nat.sub_one_lt_floor (xk N)).le hxk0.le
    · filter_upwards [hxk_atTop.eventually_ge_atTop 1] with N hxk1
      have hxk0 : 0 < xk N := by linarith
      exact (div_le_one hxk0).mpr (Nat.floor_le hxk0.le)
  have hm_lim : Tendsto (fun N : ℕ ↦ (m N : ℝ) / (z N / Real.log (z N))) atTop (𝓝 1) :=
    Nat.tendsto_primeCounting_floor_div_div_log.comp hz_atTop
  have hxk_div_k : Tendsto (fun N : ℕ ↦ xk N / (k N : ℝ)) atTop (𝓝 1) := by
    have hi := hk_div_xk.inv₀ one_ne_zero
    rw [inv_one] at hi
    exact hi.congr fun N ↦ inv_div _ _
  have hlog_hm_lim : Tendsto
      (fun N : ℕ ↦ Real.log ((m N : ℝ) / (z N / Real.log (z N)))) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hm_lim
  have hlog_hxk_lim : Tendsto
      (fun N : ℕ ↦ Real.log (xk N / (k N : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hxk_div_k
  have hm_div_k_log :
      Tendsto (fun N : ℕ ↦ Real.log ((m N : ℝ) / (k N : ℝ)) / Real.log (z N))
        atTop (𝓝 (1 - 1 / A)) := by
    have hnum : Tendsto (fun N : ℕ ↦
        Real.log ((m N : ℝ) / (z N / Real.log (z N))) +
          Real.log (xk N / (k N : ℝ)) - Real.log (1 - δ))
        atTop (𝓝 (0 + 0 - Real.log (1 - δ))) :=
      (hlog_hm_lim.add hlog_hxk_lim).sub tendsto_const_nhds
    have hrem : Tendsto (fun N : ℕ ↦
        (Real.log ((m N : ℝ) / (z N / Real.log (z N))) +
          Real.log (xk N / (k N : ℝ)) - Real.log (1 - δ)) / Real.log (z N))
        atTop (𝓝 0) := by
      simpa using hnum.div_atTop hlogz_atTop
    have hcomb : Tendsto (fun N : ℕ ↦
        (1 - 1 / A) + (Real.log ((m N : ℝ) / (z N / Real.log (z N))) +
          Real.log (xk N / (k N : ℝ)) - Real.log (1 - δ)) / Real.log (z N))
        atTop (𝓝 (1 - 1 / A)) := by
      simpa using tendsto_const_nhds.add hrem
    refine hcomb.congr' ?_
    filter_upwards [hlogN_atTop.eventually_gt_atTop 1, hz_atTop.eventually_gt_atTop 1,
      hxk_atTop.eventually_ge_atTop 1, hm_lim.eventually (Ioi_mem_nhds zero_lt_one),
      hk_div_xk.eventually (Ioi_mem_nhds zero_lt_one)] with N hlogN hzl hxk1 hm_pos hk_pos
    have hlogN_pos : 0 < Real.log (N : ℝ) := zero_lt_one.trans hlogN
    have hlogz_pos : 0 < Real.log (z N) := Real.log_pos hzl
    have hlogz_eq : Real.log (z N) = A * Real.log (Real.log (N : ℝ)) := by
      dsimp [z]; rw [Real.log_rpow hlogN_pos]
    have hxk0 : 0 < xk N := by linarith
    have hk0 : 0 < (k N : ℝ) := (mul_pos hk_pos hxk0).trans_eq (div_mul_cancel₀ _ hxk0.ne')
    have hzlogz_pos : 0 < z N / Real.log (z N) := div_pos (zero_lt_one.trans hzl) hlogz_pos
    have hm0 : 0 < (m N : ℝ) :=
      (mul_pos hm_pos hzlogz_pos).trans_eq (div_mul_cancel₀ _ hzlogz_pos.ne')
    have hfac2 : 0 < xk N / (k N : ℝ) := div_pos hxk0 hk0
    have hfac3 : 0 < (Real.log (N : ℝ)) ^ (A - 1) / (1 - δ) :=
      div_pos (Real.rpow_pos_of_pos hlogN_pos _) h1δ_pos
    have hrpow_mul : Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (A - 1) = z N := by
      dsimp [z]
      nth_rw 1 [← Real.rpow_one (Real.log (N : ℝ))]
      rw [← Real.rpow_add hlogN_pos]
      congr 1
      ring
    have hmk_eq : (m N : ℝ) / (k N : ℝ) =
        ((m N : ℝ) / (z N / Real.log (z N))) * (xk N / (k N : ℝ)) *
          ((Real.log (N : ℝ)) ^ (A - 1) / (1 - δ)) := by
      dsimp [xk]
      calc (m N : ℝ) / (k N : ℝ)
          = ((m N : ℝ) * Real.log (z N) / (Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (A - 1))) *
              (((1 - δ) * Real.log (N : ℝ) / Real.log (z N)) / (k N : ℝ)) *
              ((Real.log (N : ℝ)) ^ (A - 1) / (1 - δ)) := by
            field_simp [hk0.ne', hlogz_pos.ne', h1δ_pos.ne', hlogN_pos.ne',
              (Real.rpow_pos_of_pos hlogN_pos (A - 1)).ne']
        _ = ((m N : ℝ) / (z N / Real.log (z N))) *
              (((1 - δ) * Real.log (N : ℝ) / Real.log (z N)) / (k N : ℝ)) *
              ((Real.log (N : ℝ)) ^ (A - 1) / (1 - δ)) := by
            rw [hrpow_mul, div_div_eq_mul_div]
    have hlog_fac3 : Real.log ((Real.log (N : ℝ)) ^ (A - 1) / (1 - δ)) =
        (A - 1) * Real.log (Real.log (N : ℝ)) - Real.log (1 - δ) := by
      rw [Real.log_div (Real.rpow_pos_of_pos hlogN_pos _).ne' h1δ_pos.ne',
        Real.log_rpow hlogN_pos]
    have hlin : (A - 1) * Real.log (Real.log (N : ℝ)) = (1 - 1 / A) * Real.log (z N) := by
      rw [hlogz_eq]
      field_simp [hA0.ne']
    rw [hmk_eq, Real.log_mul (mul_pos hm_pos hfac2).ne' hfac3.ne',
      Real.log_mul hm_pos.ne' hfac2.ne', hlog_fac3, hlin]
    field_simp [hlogz_pos.ne']
    ring
  have hprod_lim : Tendsto
      (fun N : ℕ ↦ (k N : ℝ) * Real.log ((m N : ℝ) / (k N : ℝ)) / Real.log (N : ℝ))
      atTop (𝓝 ((1 - δ) * (1 - 1 / A))) := by
    have hcomb : Tendsto (fun N : ℕ ↦
        ((k N : ℝ) / xk N) * (1 - δ) * (Real.log ((m N : ℝ) / (k N : ℝ)) / Real.log (z N)))
        atTop (𝓝 (1 * (1 - δ) * (1 - 1 / A))) :=
      (hk_div_xk.mul tendsto_const_nhds).mul hm_div_k_log
    rw [one_mul] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hlogN_atTop.eventually_gt_atTop 1, hz_atTop.eventually_gt_atTop 1]
      with N hlogN hzl
    have hlogz_pos : 0 < Real.log (z N) := Real.log_pos hzl
    have hlogN_ne : Real.log (N : ℝ) ≠ 0 := (zero_lt_one.trans hlogN).ne'
    dsimp [xk]
    field_simp [h1δ_pos.ne', hlogz_pos.ne', hlogN_ne]
  have hgap : 1 - 1 / A - ε < (1 - δ) * (1 - 1 / A) := by
    have h1A_pos : 0 < 1 - 1 / A := sub_pos.mpr ((div_lt_one hA0).mpr hA)
    have h1A_lt : 1 - 1 / A < 1 := sub_lt_self 1 (one_div_pos.mpr hA0)
    nlinarith
  filter_upwards [eventually_ge_atTop 1, hlogN_atTop.eventually_gt_atTop 1,
    hz_atTop.eventually_gt_atTop 1, hxk_atTop.eventually_ge_atTop 1,
    hm_lim.eventually (Ioi_mem_nhds zero_lt_one),
    hk_div_xk.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)),
    hm_div_k_log.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 - 1 / A from
      sub_pos.mpr ((div_lt_one hA0).mpr hA))),
    hprod_lim.eventually (Ioi_mem_nhds hgap)]
    with N hN1 hlogN hzl hxk1 hm_pos hk_half hmk_pos hprod_gt
  have hlogN_pos : 0 < Real.log (N : ℝ) := zero_lt_one.trans hlogN
  have hlogz_pos : 0 < Real.log (z N) := Real.log_pos hzl
  have hzlogz_pos : 0 < z N / Real.log (z N) := div_pos (zero_lt_one.trans hzl) hlogz_pos
  have hm0 : 0 < (m N : ℝ) :=
    (mul_pos hm_pos hzlogz_pos).trans_eq (div_mul_cancel₀ _ hzlogz_pos.ne')
  have hxk0 : 0 < xk N := by linarith
  have hk_pos : 0 < (k N : ℝ) :=
    (mul_pos (by linarith : (0 : ℝ) < (k N : ℝ) / xk N) hxk0).trans_eq
      (div_mul_cancel₀ _ hxk0.ne')
  have hlog_mk_pos : 0 < Real.log ((m N : ℝ) / (k N : ℝ)) := by
    have hdiv_pos : 0 < Real.log ((m N : ℝ) / (k N : ℝ)) / Real.log (z N) := by linarith
    exact (div_pos_iff_of_pos_right hlogz_pos).mp hdiv_pos
  have hm_gt_k : (k N : ℝ) < (m N : ℝ) := by
    have hgt1 : 1 < (m N : ℝ) / (k N : ℝ) :=
      (Real.log_pos_iff (div_pos hm0 hk_pos).le).mp hlog_mk_pos
    exact (one_lt_div hk_pos).mp hgt1
  have hkm : k N ≤ m N := Nat.le_of_lt (by exact_mod_cast hm_gt_k)
  have hk_le_rat : (k N : ℝ) ≤ Real.log (N : ℝ) / Real.log (z N) := by
    have hfl : (k N : ℝ) ≤ xk N := Nat.floor_le hxk0.le
    refine hfl.trans ?_
    dsimp [xk]
    have hdiv_nn : 0 ≤ Real.log (N : ℝ) / Real.log (z N) :=
      div_nonneg hlogN_pos.le hlogz_pos.le
    calc (1 - δ) * Real.log (N : ℝ) / Real.log (z N)
        = (1 - δ) * (Real.log (N : ℝ) / Real.log (z N)) := by ring
      _ ≤ 1 * (Real.log (N : ℝ) / Real.log (z N)) :=
          mul_le_mul_of_nonneg_right (by linarith) hdiv_nn
      _ = Real.log (N : ℝ) / Real.log (z N) := one_mul _
  have hchoose_le : (m N).choose (k N) ≤ (Nat.smoothUpToReal (N : ℝ) (z N)).card := by
    have hprimes := Nat.primesLE_card_eq_primeCounting ⌊z N⌋₊
    dsimp [m]
    rw [← hprimes]
    exact powersetCard_primesLE_le_card_smoothUpToReal hN1 hzl hk_le_rat
  have hpow_le : (m N : ℝ) ^ k N ≤
      ((Nat.smoothUpToReal (N : ℝ) (z N)).card : ℝ) * (k N : ℝ) ^ k N := by
    have hnat : (m N) ^ k N ≤ (Nat.smoothUpToReal (N : ℝ) (z N)).card * (k N) ^ k N :=
      (pow_le_choose_mul_pow hkm).trans (Nat.mul_le_mul_right _ hchoose_le)
    exact_mod_cast hnat
  have hpow_div_le : ((m N : ℝ) / (k N : ℝ)) ^ k N ≤
      ((Nat.smoothUpToReal (N : ℝ) (z N)).card : ℝ) := by
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos hk_pos _)).mpr hpow_le
  have hlog_card_ge :
      (k N : ℝ) * Real.log ((m N : ℝ) / (k N : ℝ)) ≤
        Real.log ((Nat.smoothUpToReal (N : ℝ) (z N)).card : ℝ) := by
    have hlog := Real.log_le_log (pow_pos (div_pos hm0 hk_pos) _) hpow_div_le
    rwa [Real.log_pow] at hlog
  exact hprod_gt.trans_le (div_le_div_of_nonneg_right hlog_card_ge hlogN_pos.le)

/-- Rankin's polylogarithmic smooth counting asymptotic for `Nat.smoothUpToReal`:
for every fixed $A > 1$,
$$\lim_{N \to \infty} \frac{\log |\mathcal{S}(N, (\log N)^A)|}{\log N} = 1 - \frac{1}{A}.$$ -/
theorem Nat.tendsto_log_card_smoothUpToReal_log_rpow_div_log {A : ℝ} (hA : 1 < A) :
    Tendsto
      (fun N : ℕ ↦
        Real.log ((Nat.smoothUpToReal (N : ℝ) ((Real.log (N : ℝ)) ^ A)).card : ℝ) /
          Real.log (N : ℝ))
      atTop (𝓝 (1 - 1 / A)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (tendsto_log_card_smoothUpToReal_lower hA hε)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (tendsto_log_card_smoothUpToReal_upper hA hε)
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hN₁ N ((le_max_left _ _).trans hN)],
    by linarith [hN₂ N ((le_max_right _ _).trans hN)]⟩

/-- Rankin's polylogarithmic smooth counting asymptotic in terms of `Nat.smoothNumbers`:
for every fixed $A > 1$,
$$\lim_{N \to \infty} \frac{\log |\{n \in [1, N] :
    n \in \mathcal{S}(\lfloor (\log N)^A \rfloor_+ + 1)\}|}{\log N} = 1 - \frac{1}{A}.$$ -/
theorem Nat.tendsto_log_card_filter_smoothNumbers_log_rpow_div_log {A : ℝ} (hA : 1 < A) :
    Tendsto
      (fun N : ℕ ↦
        Real.log (((Finset.Icc 1 N).filter
          (· ∈ Nat.smoothNumbers (⌊(Real.log (N : ℝ)) ^ A⌋₊ + 1))).card : ℝ) /
          Real.log (N : ℝ))
      atTop (𝓝 (1 - 1 / A)) := by
  refine (Nat.tendsto_log_card_smoothUpToReal_log_rpow_div_log hA).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  rw [Nat.smoothUpToReal_eq_smoothNumbersUpTo (Real.rpow_nonneg hlogN A)]
  congr 4
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_smoothNumbersUpTo, Nat.floor_natCast]
  exact ⟨fun ⟨hnN, hmem⟩ ↦
      ⟨⟨Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hmem), hnN⟩, hmem⟩,
    fun ⟨⟨_, hnN⟩, hmem⟩ ↦ ⟨hnN, hmem⟩⟩

end SmoothCountingAndRankinPolylog
