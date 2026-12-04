module

public import PaperLib.NumberTheory.ModularForms.KatzThetaUnitRootSplit.GaussManinKodaira
public import PaperLib.NumberTheory.ModularForms.RamanujanTau
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Series
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bernoulli

/-!
# Katz's `θ`-Operator, Ramanujan–Serre Identities, and Mod-`p` Filtration Shifts

Develops the `q`-expansion theory of Katz's `θ`-operator `θ = q d/dq` over arbitrary commutative
rings and proves the Serre–Katz filtration theorem for level-1 mod-`p` modular forms:
canonical `q`-series `E₂, E₄, E₆, Δ` built directly on `TauCeti.divisorSumSeries` and
`ModularForm.ramanujanTau` (kept independent of `PaperLib.NumberTheory.ModularForms.EtaPartition`
and `LevelOneCongruence` because their transitive dependency `FaberPolynomial` fails to build on
the current Mathlib/TauCeti toolchain), analytic bridge `D = (2πi)⁻¹ d/dz ↔ θ`, universal Ramanujan
identities and `E₄² = E₈`, weighted polynomials `R[X₀, X₁]`, Serre derivation `∂`, Tate-cusp
instantiations over `ℤ_[p]⟦X⟧`, mod-`p` filtration bounds and strict-drop criterion via
`HasseInvariantSplit`, and zero-axiom witnesses at `p = 5, 7`. Uses standard Lean axioms only.

## References

* J.-P. Serre, *Formes modulaires et fonctions zêta `p`-adiques*, LNM 350 (1973), §2.
* N. M. Katz, *`p`-adic properties of modular schemes and modular forms*, LNM 350 (1973);
  *A result on modular forms in characteristic `p`*, LNM 601 (1977).
* H. P. F. Swinnerton-Dyer, *On `ℓ`-adic representations...*, LNM 350 (1973).
-/

public section

namespace PaperLib.PadicModularTheta

open scoped PowerSeries UpperHalfPlane Manifold ModularForm Topology
open Complex Real
open UpperHalfPlane (qExpansion cuspFunction)
open MvPolynomial (IsWeightedHomogeneous weightedHomogeneousComponent)

universe u

/-! ### Canonical `q`-Expansion Series over Any Commutative Ring -/

section CanonicalQSeries

/-- Formal `q`-expansion `E₂(q) = 1 - 24 ∑_{n ≥ 1} σ₁(n) qⁿ` over any commutative ring `R`. -/
noncomputable def eisensteinTwoQSeries (R : Type u) [CommRing R] : R⟦X⟧ :=
  1 - 24 * TauCeti.divisorSumSeries (R := R) 1
/-- Defining equation for `eisensteinTwoQSeries`. -/
theorem eisensteinTwoQSeries_def (R : Type u) [CommRing R] :
    eisensteinTwoQSeries R = 1 - 24 * TauCeti.divisorSumSeries (R := R) 1 := by
  unfold eisensteinTwoQSeries; rfl
/-- Formal `q`-expansion `E₄(q) = 1 + 240 ∑_{n ≥ 1} σ₃(n) qⁿ` over any commutative ring `R`. -/
noncomputable def eisensteinFourQSeries (R : Type u) [CommRing R] : R⟦X⟧ :=
  1 + 240 * TauCeti.divisorSumSeries (R := R) 3
/-- Defining equation for `eisensteinFourQSeries`. -/
theorem eisensteinFourQSeries_def (R : Type u) [CommRing R] :
    eisensteinFourQSeries R = 1 + 240 * TauCeti.divisorSumSeries (R := R) 3 := by
  unfold eisensteinFourQSeries; rfl
/-- Formal `q`-expansion `E₆(q) = 1 - 504 ∑_{n ≥ 1} σ₅(n) qⁿ` over any commutative ring `R`. -/
noncomputable def eisensteinSixQSeries (R : Type u) [CommRing R] : R⟦X⟧ :=
  1 - 504 * TauCeti.divisorSumSeries (R := R) 5
/-- Defining equation for `eisensteinSixQSeries`. -/
theorem eisensteinSixQSeries_def (R : Type u) [CommRing R] :
    eisensteinSixQSeries R = 1 - 504 * TauCeti.divisorSumSeries (R := R) 5 := by
  unfold eisensteinSixQSeries; rfl
/-- Formal `q`-expansion `Δ(q) = ∑_{n ≥ 1} τ(n) qⁿ` over any commutative ring `R`, using
`ModularForm.ramanujanTau`. -/
noncomputable def discriminantQSeries (R : Type u) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n => (ModularForm.ramanujanTau n : R)
/-- Defining equation for `discriminantQSeries`. -/
theorem discriminantQSeries_def (R : Type u) [CommRing R] :
    discriminantQSeries R = PowerSeries.mk fun n => (ModularForm.ramanujanTau n : R) := by
  unfold discriminantQSeries; rfl
private theorem map_divisorSumSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (k : ℕ) : PowerSeries.map φ (TauCeti.divisorSumSeries (R := R) k) =
      TauCeti.divisorSumSeries (R := S) k := by
  ext n; simp [PowerSeries.coeff_map, TauCeti.coeff_divisorSumSeries]
/-- Base change preserves `eisensteinTwoQSeries`. -/
@[simp] theorem map_eisensteinTwoQSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (eisensteinTwoQSeries R) = eisensteinTwoQSeries S := by
  simp only [eisensteinTwoQSeries_def, map_sub, map_one, map_mul, map_ofNat, map_divisorSumSeries]
/-- Base change preserves `eisensteinFourQSeries`. -/
@[simp] theorem map_eisensteinFourQSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (eisensteinFourQSeries R) = eisensteinFourQSeries S := by
  simp only [eisensteinFourQSeries_def, map_add, map_one, map_mul, map_ofNat, map_divisorSumSeries]
/-- Base change preserves `eisensteinSixQSeries`. -/
@[simp] theorem map_eisensteinSixQSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (eisensteinSixQSeries R) = eisensteinSixQSeries S := by
  simp only [eisensteinSixQSeries_def, map_sub, map_one, map_mul, map_ofNat, map_divisorSumSeries]
/-- Base change preserves `discriminantQSeries`. -/
@[simp] theorem map_discriminantQSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (discriminantQSeries R) = discriminantQSeries S := by
  ext n; simp [discriminantQSeries_def, PowerSeries.coeff_map]
/-- Coefficients of `eisensteinTwoQSeries`. -/
@[simp] theorem coeff_eisensteinTwoQSeries {R : Type u} [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (eisensteinTwoQSeries R) =
      if n = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 n : R) := by
  rw [eisensteinTwoQSeries_def]; cases n <;> simp [PowerSeries.coeff_one,
    TauCeti.coeff_divisorSumSeries]
/-- Coefficients of `eisensteinFourQSeries`. -/
@[simp] theorem coeff_eisensteinFourQSeries {R : Type u} [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (eisensteinFourQSeries R) =
      if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : R) := by
  rw [eisensteinFourQSeries_def]; cases n <;> simp [PowerSeries.coeff_one,
    TauCeti.coeff_divisorSumSeries]
/-- Coefficients of `eisensteinSixQSeries`. -/
@[simp] theorem coeff_eisensteinSixQSeries {R : Type u} [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (eisensteinSixQSeries R) =
      if n = 0 then 1 else -504 * (ArithmeticFunction.sigma 5 n : R) := by
  rw [eisensteinSixQSeries_def]; cases n <;> simp [PowerSeries.coeff_one,
    TauCeti.coeff_divisorSumSeries]
/-- Coefficients of `discriminantQSeries`. -/
@[simp] theorem coeff_discriminantQSeries {R : Type u} [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (discriminantQSeries R) = (ModularForm.ramanujanTau n : R) := by
  rw [discriminantQSeries_def, PowerSeries.coeff_mk]
/-- Explicit expansion of `thetaDeriv R` as `X * d/dX`. -/
theorem thetaDeriv_eq_X_mul_derivative (R : Type u) [CommRing R] (f : R⟦X⟧) :
    thetaDeriv R f = PowerSeries.X * PowerSeries.derivative f := by
  rw [thetaDeriv_def, smul_apply, smul_eq_mul]
/-- The `q`-expansion of `ModularForm.E₄` equals `eisensteinFourQSeries ℂ`. -/
theorem qExpansion_E4_eq : qExpansion 1 ModularForm.E₄ = eisensteinFourQSeries ℂ := by
  rw [TauCeti.ModularForm.qExpansion_E₄_eq]; exact map_eisensteinFourQSeries (Int.castRingHom ℂ)
/-- The `q`-expansion of `ModularForm.E₆` equals `eisensteinSixQSeries ℂ`. -/
theorem qExpansion_E6_eq : qExpansion 1 ModularForm.E₆ = eisensteinSixQSeries ℂ := by
  rw [TauCeti.ModularForm.qExpansion_E₆_eq]; exact map_eisensteinSixQSeries (Int.castRingHom ℂ)
/-- The `q`-expansion of `ModularForm.discriminant` equals `discriminantQSeries ℂ`. -/
theorem qExpansion_discriminant_eq :
    qExpansion 1 ModularForm.discriminant = discriminantQSeries ℂ := by
  ext n; rw [coeff_discriminantQSeries, ModularForm.ramanujanTau_spec]
/-- The constant coefficient of `discriminantQSeries R` is `0`. -/
theorem coeff_discriminantQSeries_zero (R : Type u) [CommRing R] :
    PowerSeries.coeff 0 (discriminantQSeries R) = 0 := by
  rw [coeff_discriminantQSeries, ModularForm.ramanujanTau_zero, Int.cast_zero]
/-- The linear (`q¹`) coefficient of `discriminantQSeries R` is `1`. -/
theorem coeff_discriminantQSeries_one (R : Type u) [CommRing R] :
    PowerSeries.coeff 1 (discriminantQSeries R) = 1 := by
  rw [coeff_discriminantQSeries, ModularForm.ramanujanTau_one, Int.cast_one]

/-! ### Complex Analytic Bridge: `D = (2πi)⁻¹ d/dz` vs `thetaDeriv ℂ` -/

private theorem periodic_normalizedDerivOfComplex {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1) :
    Function.Periodic (Derivative.normalizedDerivOfComplex f ∘ UpperHalfPlane.ofComplex) 1 := by
  intro z; simp only [Function.comp_apply, Derivative.normalizedDerivOfComplex]
  by_cases hz : 0 < z.im
  · rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz,
      UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hz)]
    congr 1
    have hshift : (fun w : ℂ => f (UpperHalfPlane.ofComplex (w + 1))) =
        f ∘ UpperHalfPlane.ofComplex := by ext w; exact hfper w
    simpa [Function.comp_apply, hshift] using
      (deriv_comp_add_const (f ∘ UpperHalfPlane.ofComplex) (1 : ℂ) z).symm
  · rw [UpperHalfPlane.ofComplex_apply_of_im_nonpos (le_of_not_gt hz),
      UpperHalfPlane.ofComplex_apply_of_im_nonpos (le_of_not_gt (by simpa using hz))]
private theorem normalizedDerivOfComplex_eq_qParam_mul_deriv_cuspFunction {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1)
    (hfhol : MDiff f) (hfbdd : UpperHalfPlane.IsBoundedAtImInfty f) (z : ℍ) :
    Derivative.normalizedDerivOfComplex f z = Function.Periodic.qParam 1 (z : ℂ) *
      deriv (cuspFunction 1 f) (Function.Periodic.qParam 1 (z : ℂ)) := by
  let g := cuspFunction 1 f
  have hgdiff := UpperHalfPlane.differentiableAt_cuspFunction zero_lt_one hfper hfhol hfbdd
    (Function.Periodic.norm_qParam_lt_one zero_lt_one z.im_pos)
  have hlin : HasDerivAt (fun w : ℂ => 2 * π * I * w) (2 * π * I) (z : ℂ) := by
    simpa using (hasDerivAt_id (z : ℂ)).const_mul (2 * π * I)
  have hqeq : Complex.exp (2 * π * I * (z : ℂ)) = Function.Periodic.qParam 1 (z : ℂ) := by
    simp [Function.Periodic.qParam]
  have hcomp := (hqeq.symm ▸ hgdiff.hasDerivAt).comp (z : ℂ) hlin.cexp
  have heq : (f ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (z : ℂ)]
      (g ∘ fun w : ℂ => Complex.exp (2 * π * I * w)) := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    have hqw : Complex.exp (2 * π * I * w) = Function.Periodic.qParam 1 (⟨w, hw⟩ : ℍ) := by
      simp [Function.Periodic.qParam]
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw, hqw]
    exact (UpperHalfPlane.eq_cuspFunction ⟨w, hw⟩ one_ne_zero hfper).symm
  rw [Derivative.normalizedDerivOfComplex, heq.deriv_eq, hcomp.deriv, hqeq]
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp [h2pi]
private theorem cuspFunction_normalizedDerivOfComplex_eq_eventually {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1)
    (hfhol : MDiff f) (hfbdd : UpperHalfPlane.IsBoundedAtImInfty f) :
    cuspFunction 1 (Derivative.normalizedDerivOfComplex f) =ᶠ[𝓝 (0 : ℂ)]
      fun q : ℂ => q * deriv (cuspFunction 1 f) q := by
  have hDper := periodic_normalizedDerivOfComplex hfper
  have hDzero := Derivative.isZeroAtImInfty_normalizedDerivOfComplex hfhol hfbdd
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
  rw [Metric.mem_ball, dist_zero_right] at hq
  by_cases hq0 : q = 0
  · subst hq0; simpa using hDzero.cuspFunction_apply_zero zero_lt_one
  · let τ : ℍ := ⟨Complex.log q / (2 * π * I), by
      have hdiv : Complex.log q / (2 * π * I) = -I * (Complex.log q / ((2 * π : ℝ) : ℂ)) := by
        have h2pi : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
        push_cast; field_simp [h2pi, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
      have him : (Complex.log q / (2 * π * I)).im = -Real.log ‖q‖ / (2 * π) := by
        rw [hdiv, Complex.mul_im, Complex.neg_re, Complex.I_re, neg_zero, zero_mul,
          Complex.neg_im, Complex.I_im, Complex.div_ofReal_re, Complex.log_re]; ring
      rw [him]; exact div_pos (neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hq0) hq))
        (by positivity)⟩
    have hqτ : Function.Periodic.qParam 1 (τ : ℂ) = q := by
      simp only [Function.Periodic.qParam, τ, ofReal_one, div_one]
      rw [mul_div_cancel₀ _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), Complex.exp_log hq0]
    rw [← hqτ, UpperHalfPlane.eq_cuspFunction τ one_ne_zero hDper]
    exact normalizedDerivOfComplex_eq_qParam_mul_deriv_cuspFunction hfper hfhol hfbdd τ
/-- **Analytic–Algebraic Bridge**: on `q`-expansions of periodic holomorphic functions bounded
at `i∞`, the normalized derivative `D = (2πi)⁻¹ d/dz` acts identically as `thetaDeriv ℂ`. -/
theorem qExpansion_normalizedDerivOfComplex {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1)
    (hfhol : MDiff f) (hfbdd : UpperHalfPlane.IsBoundedAtImInfty f) :
    qExpansion 1 (Derivative.normalizedDerivOfComplex f) = thetaDeriv ℂ (qExpansion 1 f) := by
  let g := cuspFunction 1 f
  have hgevent := cuspFunction_normalizedDerivOfComplex_eq_eventually hfper hfhol hfbdd
  have hderivcont : ContDiffAt ℂ (⊤ : ℕ∞) (deriv g) 0 :=
    (((UpperHalfPlane.differentiableOn_cuspFunction_ball zero_lt_one hfper hfhol hfbdd).deriv
      Metric.isOpen_ball).contDiffOn Metric.isOpen_ball).contDiffAt
      (Metric.ball_mem_nhds 0 zero_lt_one)
  ext n; rw [UpperHalfPlane.qExpansion_coeff, coeff_thetaDeriv, UpperHalfPlane.qExpansion_coeff,
    Filter.EventuallyEq.iteratedDeriv_eq n hgevent]
  have hid : ContDiffAt ℂ (n : ℕ∞) (fun q : ℂ => q) 0 := contDiffAt_id
  change (n.factorial : ℂ)⁻¹ * iteratedDeriv n ((fun q : ℂ => q) * deriv g) 0 = _
  rw [iteratedDeriv_mul hid (hderivcont.of_le (by exact_mod_cast le_top))]
  cases n with
  | zero => simp
  | succ m =>
    have hsum : ∑ i ∈ Finset.range (m + 1 + 1),
        ((m + 1).choose i : ℂ) * iteratedDeriv i (fun q : ℂ => q) 0 *
          iteratedDeriv (m + 1 - i) (deriv g) 0 =
        ((m + 1 : ℕ) : ℂ) * iteratedDeriv (m + 1) g 0 := by
      rw [Finset.sum_eq_single 1]
      · have hid1 : iteratedDeriv 1 (fun q : ℂ => q) (0 : ℂ) = 1 := by simp [iteratedDeriv_succ]
        simp [Nat.choose_one_right, hid1,
          congr_fun (iteratedDeriv_succ' (n := m) (f := g)).symm 0]
      · intro i _ hi
        have hzero : iteratedDeriv i (fun q : ℂ => q) (0 : ℂ) = 0 := match i with
          | 0 => by simp
          | 1 => absurd rfl hi
          | k + 2 => by
            rw [iteratedDeriv_succ', deriv_id'', iteratedDeriv_succ']; simp [deriv_const']
        simp [hzero]
      · exact fun h1 => absurd (Finset.mem_range.mpr (by omega)) h1
    rw [hsum]; ring
private theorem E2_hasSum_qExpansion (τ : ℍ) :
    HasSum (fun m : ℕ => (if m = 0 then (1 : ℂ) else -24 * (ArithmeticFunction.sigma 1 m : ℂ)) •
      Function.Periodic.qParam 1 (τ : ℂ) ^ m) (EisensteinSeries.E2 τ) := by
  simpa [Function.Periodic.qParam] using (EisensteinSeries.hasSum_qExpansion_E2 (z := τ))
private theorem E2_isBoundedAtImInfty : UpperHalfPlane.IsBoundedAtImInfty EisensteinSeries.E2 :=
  UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion zero_lt_one E2_hasSum_qExpansion
private theorem E2_an : AnalyticAt ℂ (cuspFunction 1 EisensteinSeries.E2) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero zero_lt_one
    EisensteinSeries.E2_periodic E2_mdifferentiable E2_isBoundedAtImInfty
/-- The `q`-expansion of `EisensteinSeries.E2` equals `eisensteinTwoQSeries ℂ`. -/
theorem qExpansion_E2_eq : qExpansion 1 EisensteinSeries.E2 = eisensteinTwoQSeries ℂ := by
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction zero_lt_one
    E2_an E2_hasSum_qExpansion).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 EisensteinSeries.E2)
      (.ofScalars ℂ fun m => (qExpansion 1 EisensteinSeries.E2).coeff m) 0 := by
    simpa [UpperHalfPlane.qExpansion_coeff, div_eq_mul_inv, mul_comm] using E2_an.hasFPowerSeriesAt
  ext n; simpa [coeff_eisensteinTwoQSeries] using
    (congr_arg (fun s : FormalMultilinearSeries ℂ ℂ ℂ => s.coeff n)
      (h1.eq_formalMultilinearSeries h2)).symm

/-! ### Ramanujan Differential Equations & `E₄² = E₈` over Any Commutative Ring -/

private theorem bernoulli_eight_eq : bernoulli 8 = -1 / 30 := by
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have h7 : bernoulli' 7 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have h6 : bernoulli' 6 = 1 / 42 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two,
      bernoulli'_three, bernoulli'_four, h5, show Nat.choose 6 2 = 15 from rfl,
      show Nat.choose 6 4 = 15 from rfl]
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_def]
  norm_num [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two,
    bernoulli'_three, bernoulli'_four, h5, h6, h7, show Nat.choose 8 2 = 28 from rfl,
    show Nat.choose 8 4 = 70 from rfl, show Nat.choose 8 6 = 28 from rfl]
private theorem eq_of_map_complex {f g : ℤ⟦X⟧}
    (h : PowerSeries.map (Int.castRingHom ℂ) f = PowerSeries.map (Int.castRingHom ℂ) g) :
    f = g := by
  ext n; apply Int.cast_injective (α := ℂ)
  simpa [PowerSeries.coeff_map] using congr_arg (PowerSeries.coeff n) h
private theorem clear_denom_powerSeries {n : ℕ} (hn : (n : ℂ) ≠ 0) (f : ℂ⟦X⟧) :
    (n : ℂ⟦X⟧) * ((n : ℂ)⁻¹ • f) = f := by
  rw [Algebra.smul_def, ← mul_assoc, PowerSeries.algebraMap_eq,
    ← map_natCast (PowerSeries.C (R := ℂ)) n, ← map_mul, mul_inv_cancel₀ hn, map_one, one_mul]
private theorem E4_an : AnalyticAt ℂ (cuspFunction 1 ModularForm.E₄) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄ zero_lt_one (by simp)
private theorem E6_an : AnalyticAt ℂ (cuspFunction 1 ModularForm.E₆) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₆ zero_lt_one (by simp)
private theorem an_mul {f g : ℍ → ℂ} (hf : AnalyticAt ℂ (cuspFunction 1 f) 0)
    (hg : AnalyticAt ℂ (cuspFunction 1 g) 0) : AnalyticAt ℂ (cuspFunction 1 (f * g)) 0 := by
  rw [UpperHalfPlane.cuspFunction_mul hf.continuousAt hg.continuousAt]; exact hf.mul hg
private theorem an_sub {f g : ℍ → ℂ} (hf : AnalyticAt ℂ (cuspFunction 1 f) 0)
    (hg : AnalyticAt ℂ (cuspFunction 1 g) 0) : AnalyticAt ℂ (cuspFunction 1 (f - g)) 0 := by
  rw [UpperHalfPlane.cuspFunction_sub hf.continuousAt hg.continuousAt]; exact hf.sub hg
private theorem ramanujan_qExpansion {n : ℕ} (hn : (n : ℂ) ≠ 0) {f g h k : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : UpperHalfPlane.IsBoundedAtImInfty f) (hg : AnalyticAt ℂ (cuspFunction 1 g) 0)
    (hh : AnalyticAt ℂ (cuspFunction 1 h) 0) (hk : AnalyticAt ℂ (cuspFunction 1 k) 0)
    (heq : Derivative.normalizedDerivOfComplex f = (n : ℂ)⁻¹ • (g * h - k)) :
    (n : ℂ⟦X⟧) * thetaDeriv ℂ (qExpansion 1 f) =
      qExpansion 1 g * qExpansion 1 h - qExpansion 1 k := by
  rw [← qExpansion_normalizedDerivOfComplex hfper hfhol hfbdd, heq,
    UpperHalfPlane.qExpansion_smul (an_sub (an_mul hg hh) hk),
    UpperHalfPlane.qExpansion_sub (an_mul hg hh) hk, UpperHalfPlane.qExpansion_mul hg hh]
  exact clear_denom_powerSeries hn _
/-- **First Ramanujan Identity** over any commutative ring `R`: `12 θ E₂ = E₂² - E₄`. -/
theorem twelve_mul_thetaDeriv_eisensteinTwoQSeries (R : Type u) [CommRing R] :
    12 * thetaDeriv R (eisensteinTwoQSeries R) =
      eisensteinTwoQSeries R ^ 2 - eisensteinFourQSeries R := by
  suffices hZ : 12 * thetaDeriv ℤ (eisensteinTwoQSeries ℤ) =
      eisensteinTwoQSeries ℤ ^ 2 - eisensteinFourQSeries ℤ by
    simpa [map_ofNat, map_thetaDeriv] using congr_arg (PowerSeries.map (Int.castRingHom R)) hZ
  refine eq_of_map_complex ?_; simp only [map_mul, map_ofNat, map_sub, map_thetaDeriv,
    map_eisensteinTwoQSeries, map_eisensteinFourQSeries, ← qExpansion_E2_eq, ← qExpansion_E4_eq, sq]
  exact ramanujan_qExpansion (n := 12) (by norm_num) EisensteinSeries.E2_periodic
    E2_mdifferentiable E2_isBoundedAtImInfty E2_an E2_an E4_an
    (by simpa [sq] using Derivative.normalizedDerivOfComplex_E₂)
/-- **Second Ramanujan Identity** over any commutative ring `R`: `3 θ E₄ = E₂ E₄ - E₆`. -/
theorem three_mul_thetaDeriv_eisensteinFourQSeries (R : Type u) [CommRing R] :
    3 * thetaDeriv R (eisensteinFourQSeries R) =
      eisensteinTwoQSeries R * eisensteinFourQSeries R - eisensteinSixQSeries R := by
  suffices hZ : 3 * thetaDeriv ℤ (eisensteinFourQSeries ℤ) =
      eisensteinTwoQSeries ℤ * eisensteinFourQSeries ℤ - eisensteinSixQSeries ℤ by
    simpa [map_ofNat, map_thetaDeriv] using congr_arg (PowerSeries.map (Int.castRingHom R)) hZ
  refine eq_of_map_complex ?_; simp only [map_mul, map_ofNat, map_sub, map_thetaDeriv,
    map_eisensteinTwoQSeries, map_eisensteinFourQSeries, map_eisensteinSixQSeries,
    ← qExpansion_E2_eq, ← qExpansion_E4_eq, ← qExpansion_E6_eq]
  exact ramanujan_qExpansion (n := 3) (by norm_num)
    (SlashInvariantFormClass.periodic_comp_ofComplex (f := ModularForm.E₄) (by simp))
    ModularForm.E₄.holo' (ModularFormClass.bdd_at_infty ModularForm.E₄) E2_an E4_an E6_an
    Derivative.normalizedDerivOfComplex_E₄
/-- **Third Ramanujan Identity** over any commutative ring `R`: `2 θ E₆ = E₂ E₆ - E₄²`. -/
theorem two_mul_thetaDeriv_eisensteinSixQSeries (R : Type u) [CommRing R] :
    2 * thetaDeriv R (eisensteinSixQSeries R) =
      eisensteinTwoQSeries R * eisensteinSixQSeries R - eisensteinFourQSeries R ^ 2 := by
  suffices hZ : 2 * thetaDeriv ℤ (eisensteinSixQSeries ℤ) =
      eisensteinTwoQSeries ℤ * eisensteinSixQSeries ℤ - eisensteinFourQSeries ℤ ^ 2 by
    simpa [map_ofNat, map_thetaDeriv] using congr_arg (PowerSeries.map (Int.castRingHom R)) hZ
  refine eq_of_map_complex ?_; simp only [map_mul, map_ofNat, map_sub, map_pow, map_thetaDeriv,
    map_eisensteinTwoQSeries, map_eisensteinFourQSeries, map_eisensteinSixQSeries,
    ← qExpansion_E2_eq, ← qExpansion_E4_eq, ← qExpansion_E6_eq]
  have h := ramanujan_qExpansion (n := 2) (by norm_num)
    (SlashInvariantFormClass.periodic_comp_ofComplex (f := ModularForm.E₆) (by simp))
    ModularForm.E₆.holo' (ModularFormClass.bdd_at_infty ModularForm.E₆) E2_an E6_an
    (by rw [sq]; exact an_mul E4_an E4_an) Derivative.normalizedDerivOfComplex_E₆
  rwa [sq, UpperHalfPlane.qExpansion_mul E4_an E4_an, ← sq] at h
/-- **Discriminant relation** over any commutative ring `R`: `1728 Δ = E₄³ - E₆²`. -/
theorem mul_discriminantQSeries_eq (R : Type u) [CommRing R] :
    1728 * discriminantQSeries R = eisensteinFourQSeries R ^ 3 - eisensteinSixQSeries R ^ 2 := by
  suffices hZ : 1728 * discriminantQSeries ℤ =
      eisensteinFourQSeries ℤ ^ 3 - eisensteinSixQSeries ℤ ^ 2 by
    simpa [map_ofNat] using congr_arg (PowerSeries.map (Int.castRingHom R)) hZ
  refine eq_of_map_complex ?_; simp only [map_mul, map_ofNat, map_sub, map_pow,
    map_discriminantQSeries, map_eisensteinFourQSeries, map_eisensteinSixQSeries]
  rw [← qExpansion_discriminant_eq, ← qExpansion_E4_eq, ← qExpansion_E6_eq,
    TauCeti.ModularForm.qExpansion_discriminant_eq_E₄_cube_sub_E₆_sq]
  exact clear_denom_powerSeries (n := 1728) (by norm_num) _
/-- **Logarithmic Derivative of the Discriminant** over any commutative ring `R`: `θ Δ = E₂ Δ`. -/
theorem thetaDeriv_discriminantQSeries (R : Type u) [CommRing R] :
    thetaDeriv R (discriminantQSeries R) = eisensteinTwoQSeries R * discriminantQSeries R := by
  suffices hZ : thetaDeriv ℤ (discriminantQSeries ℤ) =
      eisensteinTwoQSeries ℤ * discriminantQSeries ℤ by
    simpa [map_thetaDeriv] using congr_arg (PowerSeries.map (Int.castRingHom R)) hZ
  have h1728 : 1728 * thetaDeriv ℤ (discriminantQSeries ℤ) =
      1728 * (eisensteinTwoQSeries ℤ * discriminantQSeries ℤ) := by
    have hD := congr_arg (thetaDeriv ℤ) (mul_discriminantQSeries_eq ℤ)
    have h0 : thetaDeriv ℤ (1728 : ℤ⟦X⟧) = 0 := by
      rw [← map_ofNat (PowerSeries.C (R := ℤ)) 1728]; exact (thetaDeriv ℤ).map_algebraMap 1728
    have hL : thetaDeriv ℤ (1728 * discriminantQSeries ℤ) =
        1728 * thetaDeriv ℤ (discriminantQSeries ℤ) := by
      rw [(thetaDeriv ℤ).leibniz, h0, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    have hR : thetaDeriv ℤ (eisensteinFourQSeries ℤ ^ 3 - eisensteinSixQSeries ℤ ^ 2) =
        eisensteinTwoQSeries ℤ * (eisensteinFourQSeries ℤ ^ 3 - eisensteinSixQSeries ℤ ^ 2) := by
      rw [map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow]
      simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      linear_combination eisensteinFourQSeries ℤ ^ 2 *
          three_mul_thetaDeriv_eisensteinFourQSeries ℤ -
        eisensteinSixQSeries ℤ * two_mul_thetaDeriv_eisensteinSixQSeries ℤ
    rw [← hL, hD, hR, ← mul_discriminantQSeries_eq ℤ]; ring
  ext n; have := congr_arg (PowerSeries.coeff n) h1728
  simp only [PowerSeries.coeff_ofNat_mul] at this; omega
/-- **Weight-`8` Eisenstein Identity** over any commutative ring `R`:
`E₄² = 1 + 480 ∑_{n ≥ 1} σ₇(n) qⁿ`. Proved via the level-1 Sturm bound at weight `8`. -/
theorem eisensteinFourQSeries_sq_eq (R : Type u) [CommRing R] :
    eisensteinFourQSeries R ^ 2 = 1 + 480 * TauCeti.divisorSumSeries (R := R) 7 := by
  suffices hZ : eisensteinFourQSeries ℤ ^ 2 = 1 + 480 * TauCeti.divisorSumSeries (R := ℤ) 7 by
    simpa [map_ofNat, map_divisorSumSeries] using congr_arg (PowerSeries.map (Int.castRingHom R)) hZ
  refine eq_of_map_complex ?_; simp only [map_pow, map_add, map_one, map_mul, map_ofNat,
    map_eisensteinFourQSeries, map_divisorSumSeries]
  let E₈ := ModularForm.E (by norm_num : 3 ≤ 8)
  let E₄sq : ModularForm (Matrix.SpecialLinearGroup.mapGL ℝ).range (8 : ℕ) :=
    ModularForm.mcast (by norm_num) (ModularForm.E₄.pow 2)
  let F : ModularForm (Matrix.SpecialLinearGroup.mapGL ℝ).range (8 : ℕ) := E₄sq - E₈
  have hqF : qExpansion 1 F = qExpansion 1 ModularForm.E₄ ^ 2 - qExpansion 1 E₈ := by
    change qExpansion 1 (⇑E₄sq - ⇑E₈) = _
    rw [ModularForm.qExpansion_sub zero_lt_one (by simp), ModularForm.qExpansion_mcast,
      ModularForm.qExpansion_pow zero_lt_one (by simp)]
  have hF0 : (qExpansion 1 F).coeff 0 = 0 := by
    rw [hqF, map_sub, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff, qExpansion_E4_eq, coeff_eisensteinFourQSeries,
      EisensteinSeries.E_qExpansion_coeff_zero (by norm_num : 3 ≤ 8) (by decide)]; simp
  have hFzero : F = 0 := ModularForm.sturm_bound_levelOne_nat (k := 8) (f := F) (by
    have hord : (0 : ℕ∞) < (qExpansion 1 F).order := by
      by_contra hle; push Not at hle
      have h0 : (qExpansion 1 F).order = 0 := le_antisymm hle (OrderBot.bot_le _)
      have hne : qExpansion 1 F ≠ 0 := fun h => by simp [h] at h0
      have hco := PowerSeries.coeff_order hne; rw [h0] at hco; exact hco hF0
    simpa using hord)
  have hEq : qExpansion 1 ModularForm.E₄ ^ 2 = qExpansion 1 E₈ :=
    sub_eq_zero.mp (hqF.symm.trans (by rw [hFzero]; exact UpperHalfPlane.qExpansion_zero 1))
  rw [← qExpansion_E4_eq, hEq]; ext n
  rw [EisensteinSeries.E_qExpansion_coeff (k := 8) (by norm_num) (by decide) n,
    bernoulli_eight_eq]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, map_add, PowerSeries.coeff_one,
      PowerSeries.coeff_ofNat_mul, TauCeti.coeff_divisorSumSeries, zero_add]; push_cast; ring

end CanonicalQSeries

/-! ### Weighted Polynomial Algebra, Serre Derivation & Tate-Cusp Instantiation -/

section WeightedPolyAndSerre

/-- Weight vector `![4, 6]` on `R[X₀, X₁]`, corresponding to `E₄` (weight `4`) and `E₆` (`6`). -/
def modWeight : Fin 2 → ℕ := ![4, 6]
/-- Evaluation of `modWeight` at `0`. -/
@[simp] theorem modWeight_zero : modWeight 0 = 4 := by unfold modWeight; rfl
/-- Evaluation of `modWeight` at `1`. -/
@[simp] theorem modWeight_one : modWeight 1 = 6 := by unfold modWeight; rfl
/-- The `q`-expansion evaluation `R`-algebra homomorphism `R[X₀, X₁] →ₐ[R] R⟦X⟧` sending
`X₀ ↦ E₄(q)` and `X₁ ↦ E₆(q)`. -/
noncomputable def qExpEval (R : Type u) [CommRing R] : MvPolynomial (Fin 2) R →ₐ[R] R⟦X⟧ :=
  MvPolynomial.aeval ![eisensteinFourQSeries R, eisensteinSixQSeries R]
/-- Defining equation for `qExpEval`. -/
theorem qExpEval_def (R : Type u) [CommRing R] :
    qExpEval R = MvPolynomial.aeval ![eisensteinFourQSeries R, eisensteinSixQSeries R] := by
  unfold qExpEval; rfl
/-- `qExpEval` sends `X 0` to `eisensteinFourQSeries R`. -/
@[simp] theorem qExpEval_X_zero (R : Type u) [CommRing R] :
    qExpEval R (MvPolynomial.X 0) = eisensteinFourQSeries R := by
      rw [qExpEval_def, MvPolynomial.aeval_X]; rfl
/-- `qExpEval` sends `X 1` to `eisensteinSixQSeries R`. -/
@[simp] theorem qExpEval_X_one (R : Type u) [CommRing R] :
    qExpEval R (MvPolynomial.X 1) = eisensteinSixQSeries R := by
      rw [qExpEval_def, MvPolynomial.aeval_X]; rfl
/-- Polynomial Serre derivation `∂` on `R[X₀, X₁]` when `2, 3` are invertible:
`∂(X₀) = -(1/3) X₁`, `∂(X₁) = -(1/2) X₀²`. -/
noncomputable def serrePolyDeriv (R : Type u) [CommRing R]
    [Invertible (2 : R)] [Invertible (3 : R)] :
    Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R) :=
  ((-(⅟(3 : R))) • (MvPolynomial.X 1 : MvPolynomial (Fin 2) R)) • MvPolynomial.pderiv 0 +
  ((-(⅟(2 : R))) • (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ 2) • MvPolynomial.pderiv 1
/-- Defining formula for `serrePolyDeriv`. -/
theorem serrePolyDeriv_def (R : Type u) [CommRing R] [Invertible (2 : R)] [Invertible (3 : R)] :
    serrePolyDeriv R =
      ((-(⅟(3 : R))) • (MvPolynomial.X 1 : MvPolynomial (Fin 2) R)) • MvPolynomial.pderiv 0 +
      ((-(⅟(2 : R))) • (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ 2) •
        MvPolynomial.pderiv 1 := by unfold serrePolyDeriv; rfl
/-- Action of `serrePolyDeriv` on `X 0`: `∂(X₀) = -(1/3) X₁`. -/
@[simp] theorem serrePolyDeriv_X_zero (R : Type u) [CommRing R]
    [Invertible (2 : R)] [Invertible (3 : R)] :
    serrePolyDeriv R (MvPolynomial.X 0) = -(⅟(3 : R)) • MvPolynomial.X 1 := by
  rw [serrePolyDeriv_def]; simp [MvPolynomial.pderiv_X]
/-- Action of `serrePolyDeriv` on `X 1`: `∂(X₁) = -(1/2) X₀²`. -/
@[simp] theorem serrePolyDeriv_X_one (R : Type u) [CommRing R]
    [Invertible (2 : R)] [Invertible (3 : R)] :
    serrePolyDeriv R (MvPolynomial.X 1) = -(⅟(2 : R)) • MvPolynomial.X 0 ^ 2 := by
  rw [serrePolyDeriv_def]; simp [MvPolynomial.pderiv_X]
private theorem weight_finTwo (d : Fin 2 →₀ ℕ) :
    Finsupp.weight modWeight d = 4 * d 0 + 6 * d 1 := by
  change (Finsupp.linearCombination ℕ modWeight) d = _
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [Fin.sum_univ_two, modWeight_zero, modWeight_one, mul_comm]
private theorem monomial_finTwo_eq {R : Type u} [CommRing R] (d : Fin 2 →₀ ℕ) (c : R) :
    MvPolynomial.monomial d c =
      MvPolynomial.C c * (MvPolynomial.X 0 ^ (d 0) * MvPolynomial.X 1 ^ (d 1)) := by
  rw [MvPolynomial.monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ => by simp)]; simp [Fin.prod_univ_two]
private theorem iwh_X0 {R : Type u} [CommRing R] (a : ℕ) :
    IsWeightedHomogeneous modWeight ((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ a) (4 * a) := by
  simpa [modWeight_zero, smul_eq_mul, mul_comm] using
    (MvPolynomial.isWeightedHomogeneous_X R modWeight 0).pow a
private theorem iwh_X1 {R : Type u} [CommRing R] (b : ℕ) :
    IsWeightedHomogeneous modWeight ((MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ b) (6 * b) := by
  simpa [modWeight_one, smul_eq_mul, mul_comm] using
    (MvPolynomial.isWeightedHomogeneous_X R modWeight 1).pow b
private theorem isWeightedHomogeneous_X_pow_mul {R : Type u} [CommRing R] (a b : ℕ) :
    IsWeightedHomogeneous modWeight
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ a * MvPolynomial.X 1 ^ b) (4 * a + 6 * b) :=
  (iwh_X0 a).mul (iwh_X1 b)
private theorem isWeightedHomogeneous_serrePolyDeriv_mul {R : Type u} [CommRing R]
    [Invertible (2 : R)] [Invertible (3 : R)] {k₁ k₂ : ℕ} {P₁ P₂ : MvPolynomial (Fin 2) R}
    (hP₁ : IsWeightedHomogeneous modWeight P₁ k₁) (hP₂ : IsWeightedHomogeneous modWeight P₂ k₂)
    (h1 : IsWeightedHomogeneous modWeight (serrePolyDeriv R P₁) (k₁ + 2))
    (h2 : IsWeightedHomogeneous modWeight (serrePolyDeriv R P₂) (k₂ + 2)) :
    IsWeightedHomogeneous modWeight (serrePolyDeriv R (P₁ * P₂)) (k₁ + k₂ + 2) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  exact ((show k₁ + (k₂ + 2) = k₁ + k₂ + 2 by omega) ▸ hP₁.mul h2).add
    ((show k₂ + (k₁ + 2) = k₁ + k₂ + 2 by omega) ▸ hP₂.mul h1)
private theorem isWeightedHomogeneous_serrePolyDeriv_pow {R : Type u} [CommRing R]
    [Invertible (2 : R)] [Invertible (3 : R)] {k : ℕ} {P : MvPolynomial (Fin 2) R}
    (hP : IsWeightedHomogeneous modWeight P k)
    (hd : IsWeightedHomogeneous modWeight (serrePolyDeriv R P) (k + 2)) : ∀ n : ℕ,
    IsWeightedHomogeneous modWeight (serrePolyDeriv R (P ^ n)) (k * n + 2)
  | 0 => by rw [pow_zero,
    (serrePolyDeriv R).map_one_eq_zero]; exact MvPolynomial.isWeightedHomogeneous_zero R modWeight _
  | m + 1 => by
    rw [pow_succ, show k * (m + 1) + 2 = k * m + k + 2 by ring]
    exact isWeightedHomogeneous_serrePolyDeriv_mul (by simpa [smul_eq_mul, mul_comm] using hP.pow m)
      hP (isWeightedHomogeneous_serrePolyDeriv_pow hP hd m) hd
/-- `serrePolyDeriv` shifts weighted-homogeneous polynomials of weight `k` to weight `k + 2`. -/
theorem isWeightedHomogeneous_serrePolyDeriv {R : Type u} [CommRing R]
    [Invertible (2 : R)] [Invertible (3 : R)] {k : ℕ} {P : MvPolynomial (Fin 2) R}
    (hP : IsWeightedHomogeneous modWeight P k) :
    IsWeightedHomogeneous modWeight (serrePolyDeriv R P) (k + 2) := by
  have hX0 : IsWeightedHomogeneous modWeight (serrePolyDeriv R (MvPolynomial.X 0)) (4 + 2) := by
    rw [serrePolyDeriv_X_zero, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    exact (MvPolynomial.isWeightedHomogeneous_X R modWeight 1).C_mul _
  have hX1 : IsWeightedHomogeneous modWeight (serrePolyDeriv R (MvPolynomial.X 1)) (6 + 2) := by
    rw [serrePolyDeriv_X_one, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    exact (iwh_X0 (R := R) 2).C_mul _
  rw [P.as_sum, map_sum]; refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  have hw : Finsupp.weight modWeight d = k := by
    by_contra hne; exact MvPolynomial.mem_support_iff.mp hd (hP.coeff_eq_zero d hne)
  rw [weight_finTwo] at hw
  rw [monomial_finTwo_eq, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def,
    (serrePolyDeriv R).map_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  apply MvPolynomial.IsWeightedHomogeneous.C_mul; rw [← hw]
  exact isWeightedHomogeneous_serrePolyDeriv_mul (iwh_X0 (d 0)) (iwh_X1 (d 1))
    (isWeightedHomogeneous_serrePolyDeriv_pow (MvPolynomial.isWeightedHomogeneous_X R modWeight 0)
      hX0 (d 0))
    (isWeightedHomogeneous_serrePolyDeriv_pow (MvPolynomial.isWeightedHomogeneous_X R modWeight 1)
      hX1 (d 1))
private theorem thetaDeriv_qExpEval_mul {R : Type u} [CommRing R]
    [Invertible (2 : R)] [Invertible (3 : R)] {k₁ k₂ : ℕ} {P₁ P₂ : MvPolynomial (Fin 2) R}
    (h1 : thetaDeriv R (qExpEval R P₁) = qExpEval R (serrePolyDeriv R P₁) +
      ((k₁ : R) * (⅟(2 : R) ^ 2 * ⅟(3 : R))) • (eisensteinTwoQSeries R * qExpEval R P₁))
    (h2 : thetaDeriv R (qExpEval R P₂) = qExpEval R (serrePolyDeriv R P₂) +
      ((k₂ : R) * (⅟(2 : R) ^ 2 * ⅟(3 : R))) • (eisensteinTwoQSeries R * qExpEval R P₂)) :
    thetaDeriv R (qExpEval R (P₁ * P₂)) = qExpEval R (serrePolyDeriv R (P₁ * P₂)) +
      (((k₁ + k₂ : ℕ) : R) * (⅟(2 : R) ^ 2 * ⅟(3 : R))) •
        (eisensteinTwoQSeries R * qExpEval R (P₁ * P₂)) := by
  rw [map_mul, (thetaDeriv R).leibniz, h1, h2, (serrePolyDeriv R).leibniz, map_add,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, Nat.cast_add,
    add_mul, add_smul, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
  ring
private theorem thetaDeriv_qExpEval_pow {R : Type u} [CommRing R]
    [Invertible (2 : R)] [Invertible (3 : R)] {k : ℕ} {P : MvPolynomial (Fin 2) R}
    (h : thetaDeriv R (qExpEval R P) = qExpEval R (serrePolyDeriv R P) +
      ((k : R) * (⅟(2 : R) ^ 2 * ⅟(3 : R))) • (eisensteinTwoQSeries R * qExpEval R P)) (n : ℕ) :
    thetaDeriv R (qExpEval R (P ^ n)) = qExpEval R (serrePolyDeriv R (P ^ n)) +
      (((k * n : ℕ) : R) * (⅟(2 : R) ^ 2 * ⅟(3 : R))) •
        (eisensteinTwoQSeries R * qExpEval R (P ^ n)) := by
  induction n with
  | zero => simp [(thetaDeriv R).map_one_eq_zero, (serrePolyDeriv R).map_one_eq_zero]
  | succ m ih =>
    rw [pow_succ, show k * (m + 1) = k * m + k by ring]; exact thetaDeriv_qExpEval_mul ih h
private theorem invOf_smul_of_mul_eq {R : Type u} [CommRing R] (c : R) [Invertible c]
    {f g : R⟦X⟧} (h : PowerSeries.C c * f = g) : f = (⅟c) • g := by
  rw [← h, Algebra.smul_def, ← mul_assoc, PowerSeries.algebraMap_eq, ← map_mul,
    invOf_mul_self, map_one, one_mul]
/-- **Ramanujan–Serre Differential Identity** over any commutative ring `R` in which `2` and `3`
are invertible: for any weighted-homogeneous polynomial `P` of weight `k`,
`θ(qExpEval P) = qExpEval (∂ P) + (k / 12) • (E₂ · qExpEval P)`. -/
theorem thetaDeriv_qExpEval_of_isWeightedHomogeneous {R : Type u} [CommRing R]
    [Invertible (2 : R)] [Invertible (3 : R)] {k : ℕ} {P : MvPolynomial (Fin 2) R}
    (hP : IsWeightedHomogeneous modWeight P k) :
    thetaDeriv R (qExpEval R P) = qExpEval R (serrePolyDeriv R P) +
      ((k : R) * (⅟(2 : R) ^ 2 * ⅟(3 : R))) • (eisensteinTwoQSeries R * qExpEval R P) := by
  have hX0 : thetaDeriv R (qExpEval R (MvPolynomial.X 0)) =
      qExpEval R (serrePolyDeriv R (MvPolynomial.X 0)) +
        (((4 : ℕ) : R) * (⅟(2 : R) ^ 2 * ⅟(3 : R))) •
          (eisensteinTwoQSeries R * qExpEval R (MvPolynomial.X 0)) := by
    have h4 : ((4 : ℕ) : R) * (⅟(2 : R) ^ 2 * ⅟(3 : R)) = ⅟(3 : R) := by
      rw [show ((4 : ℕ) : R) * (⅟(2 : R) ^ 2 * ⅟(3 : R)) =
        ((2 : R) * ⅟(2 : R)) * ((2 : R) * ⅟(2 : R)) * ⅟(3 : R) by push_cast; ring]; simp
    have h3 := invOf_smul_of_mul_eq (3 : R)
      (by simpa [map_ofNat] using three_mul_thetaDeriv_eisensteinFourQSeries R)
    rw [qExpEval_X_zero, serrePolyDeriv_X_zero, map_smul, qExpEval_X_one, h3, h4, smul_sub,
      neg_smul, sub_eq_neg_add]
  have hX1 : thetaDeriv R (qExpEval R (MvPolynomial.X 1)) =
      qExpEval R (serrePolyDeriv R (MvPolynomial.X 1)) +
        (((6 : ℕ) : R) * (⅟(2 : R) ^ 2 * ⅟(3 : R))) •
          (eisensteinTwoQSeries R * qExpEval R (MvPolynomial.X 1)) := by
    have h6 : ((6 : ℕ) : R) * (⅟(2 : R) ^ 2 * ⅟(3 : R)) = ⅟(2 : R) := by
      rw [show ((6 : ℕ) : R) * (⅟(2 : R) ^ 2 * ⅟(3 : R)) =
        ((2 : R) * ⅟(2 : R)) * ((3 : R) * ⅟(3 : R)) * ⅟(2 : R) by push_cast; ring]; simp
    have h2 := invOf_smul_of_mul_eq (2 : R)
      (by simpa [map_ofNat] using two_mul_thetaDeriv_eisensteinSixQSeries R)
    rw [qExpEval_X_one, serrePolyDeriv_X_one, map_smul, map_pow, qExpEval_X_zero, h2, h6, smul_sub,
      neg_smul, sub_eq_neg_add]
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight modWeight d = k := by
    by_contra hne; exact MvPolynomial.mem_support_iff.mp hd (hP.coeff_eq_zero d hne)
  rw [weight_finTwo] at hw
  rw [monomial_finTwo_eq, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, map_smul,
    (thetaDeriv R).map_smul, (serrePolyDeriv R).map_smul, map_smul, mul_smul_comm,
    smul_comm ((k : R) * _), ← smul_add, ← hw]
  exact congr_arg _ (thetaDeriv_qExpEval_mul (thetaDeriv_qExpEval_pow hX0 (d 0))
    (thetaDeriv_qExpEval_pow hX1 (d 1)))

/-! ### Tate-Cusp & Diamond Instantiation for `E₄, E₆, Δ` over `ℤ_[p]⟦X⟧` -/

section TateInstantiation

variable (p : ℕ) [Fact p.Prime]
/-- Explicit Tate-cusp Katz `θ`-action on `E₄`:
`3 • θ₄(E₄ · ω_can^{\odot 4}) = (E₂ E₄ - E₆) · ω_can^{\odot 6}`. -/
theorem tateGaussManinSystem_katzThetaWeight_eisensteinFour :
    (3 : ℤ_[p]⟦X⟧) • (tateGaussManinSystem p).katzThetaWeight
        (tateGaussManinSystem_isKodairaSpencerIso p) 4
        (eisensteinFourQSeries ℤ_[p] •
          symPowVec (R := ℤ_[p]⟦X⟧) 4 (tateGaussManinSystem p).hodgeGen) =
      (eisensteinTwoQSeries ℤ_[p] * eisensteinFourQSeries ℤ_[p] - eisensteinSixQSeries ℤ_[p]) •
        symPowVec (R := ℤ_[p]⟦X⟧) 6 (tateGaussManinSystem p).hodgeGen := by
  rw [tateGaussManinSystem_theta_eq_qDeriv, smul_smul,
    three_mul_thetaDeriv_eisensteinFourQSeries ℤ_[p]]
/-- Explicit Tate-cusp Katz `θ`-action on `E₆`:
`2 • θ₆(E₆ · ω_can^{\odot 6}) = (E₂ E₆ - E₄²) · ω_can^{\odot 8}`. -/
theorem tateGaussManinSystem_katzThetaWeight_eisensteinSix :
    (2 : ℤ_[p]⟦X⟧) • (tateGaussManinSystem p).katzThetaWeight
        (tateGaussManinSystem_isKodairaSpencerIso p) 6
        (eisensteinSixQSeries ℤ_[p] •
          symPowVec (R := ℤ_[p]⟦X⟧) 6 (tateGaussManinSystem p).hodgeGen) =
      (eisensteinTwoQSeries ℤ_[p] * eisensteinSixQSeries ℤ_[p] - eisensteinFourQSeries ℤ_[p] ^ 2) •
        symPowVec (R := ℤ_[p]⟦X⟧) 8 (tateGaussManinSystem p).hodgeGen := by
  rw [tateGaussManinSystem_theta_eq_qDeriv, smul_smul,
    two_mul_thetaDeriv_eisensteinSixQSeries ℤ_[p]]
/-- Explicit Tate-cusp Katz `θ`-action on `Δ`:
`θ₁₂(Δ · ω_can^{\odot 12}) = (E₂ Δ) · ω_can^{\odot 14}`. -/
theorem tateGaussManinSystem_katzThetaWeight_discriminant :
    (tateGaussManinSystem p).katzThetaWeight (tateGaussManinSystem_isKodairaSpencerIso p) 12
        (discriminantQSeries ℤ_[p] •
          symPowVec (R := ℤ_[p]⟦X⟧) 12 (tateGaussManinSystem p).hodgeGen) =
      (eisensteinTwoQSeries ℤ_[p] * discriminantQSeries ℤ_[p]) •
        symPowVec (R := ℤ_[p]⟦X⟧) 14 (tateGaussManinSystem p).hodgeGen := by
  rw [tateGaussManinSystem_theta_eq_qDeriv, thetaDeriv_discriminantQSeries ℤ_[p]]
private theorem tate_diamondOp_katzTheta_of (k : ℕ) (f : ℤ_[p]⟦X⟧) (a : ℤ_[p]) :
    let x := DirectSum.of (fun n => SymmetricPower ℤ_[p]⟦X⟧ (Fin n)
      (tateGaussManinSystem p).crystal.hodge) k
      (f • symPowVec (R := ℤ_[p]⟦X⟧) k (tateGaussManinSystem p).hodgeGen)
    (tateGaussManinSystem p).diamondOp (PowerSeries.C a)
        ((tateGaussManinSystem p).katzTheta (tateGaussManinSystem_isKodairaSpencerIso p) x) =
      (PowerSeries.C a) ^ (k + 2) •
        (tateGaussManinSystem p).katzTheta (tateGaussManinSystem_isKodairaSpencerIso p) x := by
  intro x
  have hx : (tateGaussManinSystem p).diamondOp (algebraMap ℤ_[p] ℤ_[p]⟦X⟧ a) x =
      (algebraMap ℤ_[p] ℤ_[p]⟦X⟧ a) ^ k • x := (tateGaussManinSystem p).diamondOp_of _ k _
  have h := (tateGaussManinSystem p).diamondOp_katzTheta_of_eigenform
    (tateGaussManinSystem_isKodairaSpencerIso p) hx
  rwa [PowerSeries.algebraMap_eq] at h
/-- Diamond-operator weight shift `4 → 6` for `θ(E₄)` on the Tate curve. -/
theorem tateGaussManinSystem_diamondOp_katzTheta_eisensteinFour (a : ℤ_[p]) :
    let x := DirectSum.of (fun n => SymmetricPower ℤ_[p]⟦X⟧ (Fin n)
      (tateGaussManinSystem p).crystal.hodge) 4
      (eisensteinFourQSeries ℤ_[p] • symPowVec (R := ℤ_[p]⟦X⟧) 4 (tateGaussManinSystem p).hodgeGen)
    (tateGaussManinSystem p).diamondOp (PowerSeries.C a)
        ((tateGaussManinSystem p).katzTheta (tateGaussManinSystem_isKodairaSpencerIso p) x) =
      (PowerSeries.C a) ^ 6 •
        (tateGaussManinSystem p).katzTheta (tateGaussManinSystem_isKodairaSpencerIso p) x :=
  tate_diamondOp_katzTheta_of p 4 (eisensteinFourQSeries ℤ_[p]) a
/-- Diamond-operator weight shift `6 → 8` for `θ(E₆)` on the Tate curve. -/
theorem tateGaussManinSystem_diamondOp_katzTheta_eisensteinSix (a : ℤ_[p]) :
    let x := DirectSum.of (fun n => SymmetricPower ℤ_[p]⟦X⟧ (Fin n)
      (tateGaussManinSystem p).crystal.hodge) 6
      (eisensteinSixQSeries ℤ_[p] • symPowVec (R := ℤ_[p]⟦X⟧) 6 (tateGaussManinSystem p).hodgeGen)
    (tateGaussManinSystem p).diamondOp (PowerSeries.C a)
        ((tateGaussManinSystem p).katzTheta (tateGaussManinSystem_isKodairaSpencerIso p) x) =
      (PowerSeries.C a) ^ 8 •
        (tateGaussManinSystem p).katzTheta (tateGaussManinSystem_isKodairaSpencerIso p) x :=
  tate_diamondOp_katzTheta_of p 6 (eisensteinSixQSeries ℤ_[p]) a
/-- Diamond-operator weight shift `12 → 14` for `θ(Δ)` on the Tate curve. -/
theorem tateGaussManinSystem_diamondOp_katzTheta_discriminant (a : ℤ_[p]) :
    let x := DirectSum.of (fun n => SymmetricPower ℤ_[p]⟦X⟧ (Fin n)
      (tateGaussManinSystem p).crystal.hodge) 12
      (discriminantQSeries ℤ_[p] • symPowVec (R := ℤ_[p]⟦X⟧) 12 (tateGaussManinSystem p).hodgeGen)
    (tateGaussManinSystem p).diamondOp (PowerSeries.C a)
        ((tateGaussManinSystem p).katzTheta (tateGaussManinSystem_isKodairaSpencerIso p) x) =
      (PowerSeries.C a) ^ 14 •
        (tateGaussManinSystem p).katzTheta (tateGaussManinSystem_isKodairaSpencerIso p) x :=
  tate_diamondOp_katzTheta_of p 12 (discriminantQSeries ℤ_[p]) a
/-- Leibniz rule for Katz's `θ`-operator on `E₄ · E₆` over `ℤ_[p]⟦X⟧`:
`6 • θ₁₀(E₄ E₆ · ω_can^{\odot 10}) = (5 E₂ E₄ E₆ - 2 E₆² - 3 E₄³) · ω_can^{\odot 12}`. -/
theorem tateGaussManinSystem_katzThetaWeight_eisensteinFour_mul_six :
    (6 : ℤ_[p]⟦X⟧) • (tateGaussManinSystem p).katzThetaWeight
        (tateGaussManinSystem_isKodairaSpencerIso p) 10
        ((eisensteinFourQSeries ℤ_[p] * eisensteinSixQSeries ℤ_[p]) •
          symPowVec (R := ℤ_[p]⟦X⟧) 10 (tateGaussManinSystem p).hodgeGen) =
      (5 * eisensteinTwoQSeries ℤ_[p] * eisensteinFourQSeries ℤ_[p] * eisensteinSixQSeries ℤ_[p] -
          2 * eisensteinSixQSeries ℤ_[p] ^ 2 - 3 * eisensteinFourQSeries ℤ_[p] ^ 3) •
        symPowVec (R := ℤ_[p]⟦X⟧) 12 (tateGaussManinSystem p).hodgeGen := by
  have hleib := (tateGaussManinSystem p).katzThetaWeight_mul_hodgePow
    (tateGaussManinSystem_isKodairaSpencerIso p) 4 6
    (eisensteinFourQSeries ℤ_[p]) (eisensteinSixQSeries ℤ_[p])
  simp only [tateGaussManinSystem_ksDerivation, tateGaussManinSystem_unitRootConnectionCoeff,
    mul_zero, zero_mul, add_zero] at hleib
  change (6 : ℤ_[p]⟦X⟧) • (tateGaussManinSystem p).katzThetaWeight
    (tateGaussManinSystem_isKodairaSpencerIso p) (4 + 6)
    ((eisensteinFourQSeries ℤ_[p] * eisensteinSixQSeries ℤ_[p]) •
      symPowVec (R := ℤ_[p]⟦X⟧) (4 + 6) (tateGaussManinSystem p).hodgeGen) = _
  rw [hleib, smul_smul]; congr 1
  linear_combination 2 * eisensteinSixQSeries ℤ_[p] *
      three_mul_thetaDeriv_eisensteinFourQSeries ℤ_[p] +
    3 * eisensteinFourQSeries ℤ_[p] * two_mul_thetaDeriv_eisensteinSixQSeries ℤ_[p]

end TateInstantiation

end WeightedPolyAndSerre

/-! ### Mod-`p` Modular Forms & Serre–Katz Filtration Theorem -/

section ModPFiltration

/-- A power series `f ∈ (ZMod p)⟦X⟧` is a **mod-`p` modular form** (level `1`) if it is the
`q`-expansion of a weighted-homogeneous polynomial `P ∈ (ZMod p)[X₀, X₁]`. -/
def IsModPForm (p : ℕ) [Fact p.Prime] (f : (ZMod p)⟦X⟧) : Prop :=
  ∃ (k : ℕ) (P : MvPolynomial (Fin 2) (ZMod p)),
    IsWeightedHomogeneous modWeight P k ∧ qExpEval (ZMod p) P = f
/-- Defining characterization of `IsModPForm`. -/
theorem isModPForm_iff (p : ℕ) [Fact p.Prime] (f : (ZMod p)⟦X⟧) :
    IsModPForm p f ↔ ∃ (k : ℕ) (P : MvPolynomial (Fin 2) (ZMod p)),
      IsWeightedHomogeneous modWeight P k ∧ qExpEval (ZMod p) P = f := by unfold IsModPForm; rfl
/-- The **Serre–Katz filtration** `w(f) : ℕ` of a mod-`p` modular form `f ∈ (ZMod p)⟦X⟧`. -/
noncomputable def modPFiltration (p : ℕ) [Fact p.Prime] (f : (ZMod p)⟦X⟧) : ℕ :=
  sInf {k : ℕ | ∃ P : MvPolynomial (Fin 2) (ZMod p),
    IsWeightedHomogeneous modWeight P k ∧ qExpEval (ZMod p) P = f}
/-- Defining formula for `modPFiltration`. -/
theorem modPFiltration_def (p : ℕ) [Fact p.Prime] (f : (ZMod p)⟦X⟧) :
    modPFiltration p f = sInf {k : ℕ | ∃ P : MvPolynomial (Fin 2) (ZMod p),
      IsWeightedHomogeneous modWeight P k ∧ qExpEval (ZMod p) P = f} := by
  unfold modPFiltration; rfl
/-- Algebraic splitting of the mod-`p` modular form algebra at a prime `p ≥ 5` by the Hasse
invariant polynomial `A_p` (weight `p - 1`) and the weight-`(p + 1)` lift `B_p` of `E₂`. -/
structure HasseInvariantSplit (p : ℕ) [Fact p.Prime] where
  /-- The prime satisfies `p ≥ 5`. -/
  hp5 : 5 ≤ p
  /-- The Hasse invariant polynomial `A_p ∈ (ZMod p)[X₀, X₁]` of weight `p - 1`. -/
  hassePoly : MvPolynomial (Fin 2) (ZMod p)
  /-- The polynomial lift `B_p ∈ (ZMod p)[X₀, X₁]` of `E₂ (mod p)` of weight `p + 1`. -/
  e2LiftPoly : MvPolynomial (Fin 2) (ZMod p)
  /-- `A_p` is weighted-homogeneous of weight `p - 1`. -/
  hassePoly_homogeneous : IsWeightedHomogeneous modWeight hassePoly (p - 1)
  /-- `B_p` is weighted-homogeneous of weight `p + 1`. -/
  e2LiftPoly_homogeneous : IsWeightedHomogeneous modWeight e2LiftPoly (p + 1)
  /-- The `q`-expansion of `A_p` is `1`. -/
  qExp_hassePoly : qExpEval (ZMod p) hassePoly = 1
  /-- The `q`-expansion of `B_p` is `E₂ (mod p)`. -/
  qExp_e2LiftPoly : qExpEval (ZMod p) e2LiftPoly = eisensteinTwoQSeries (ZMod p)
  /-- The kernel of `qExpEval (ZMod p)` is generated by `A_p - 1`. -/
  ker_qExp_eq_span : RingHom.ker (qExpEval (ZMod p)).toRingHom = Ideal.span {hassePoly - 1}
  /-- `A_p` and `B_p` are coprime: `A_p ∣ B_p * P → A_p ∣ P`. -/
  dvd_of_dvd_e2LiftPoly_mul :
    ∀ P : MvPolynomial (Fin 2) (ZMod p), hassePoly ∣ e2LiftPoly * P → hassePoly ∣ P

section FiltrationTheorems

variable {p : ℕ} [Fact p.Prime]
private theorem two_ne_zero_zmod (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := fun h => by
  have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h); omega
private theorem three_ne_zero_zmod (hp5 : 5 ≤ p) : (3 : ZMod p) ≠ 0 := fun h => by
  have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 p).mp h); omega
private theorem hassePoly_ne_zero (H : HasseInvariantSplit p) : H.hassePoly ≠ 0 := fun h0 => by
  have h1 := H.qExp_hassePoly; rw [h0, map_zero] at h1; exact zero_ne_one h1
private theorem modPFiltration_le_of_rep {k : ℕ} {P : MvPolynomial (Fin 2) (ZMod p)}
    {f : (ZMod p)⟦X⟧} (hP : IsWeightedHomogeneous modWeight P k) (hq : qExpEval (ZMod p) P = f) :
    modPFiltration p f ≤ k := by rw [modPFiltration_def]; exact Nat.sInf_le ⟨P, hP, hq⟩
private theorem exists_min_max_weight {R : Type u} [CommRing R]
    {Q : MvPolynomial (Fin 2) R} (hQ : Q ≠ 0) :
    ∃ m_min m_max : ℕ, m_min ≤ m_max ∧
      (∀ d ∈ Q.support, m_min ≤ Finsupp.weight modWeight d) ∧
      (∀ d ∈ Q.support, Finsupp.weight modWeight d ≤ m_max) ∧
      weightedHomogeneousComponent modWeight m_min Q ≠ 0 ∧
      weightedHomogeneousComponent modWeight m_max Q ≠ 0 := by
  let s := Finset.image (Finsupp.weight modWeight) Q.support
  have hne : s.Nonempty := (MvPolynomial.support_nonempty.mpr hQ).image _
  obtain ⟨d_min, hd_min, hwd_min⟩ := Finset.mem_image.mp (Finset.min'_mem s hne)
  obtain ⟨d_max, hd_max, hwd_max⟩ := Finset.mem_image.mp (Finset.max'_mem s hne)
  have hcomp_ne : ∀ {d : Fin 2 →₀ ℕ}, d ∈ Q.support →
      weightedHomogeneousComponent modWeight (Finsupp.weight modWeight d) Q ≠ 0 :=
    fun {d} hd h0 => by
      have hc := congr_arg (fun f : MvPolynomial (Fin 2) R => f.coeff d) h0
      rw [MvPolynomial.coeff_weightedHomogeneousComponent,
        ite_eq_left_iff.mpr (fun h => absurd rfl h), AddMonoidAlgebra.coeff_zero] at hc
      exact MvPolynomial.mem_support_iff.mp hd hc
  exact ⟨s.min' hne, s.max' hne, Finset.min'_le s _ (Finset.max'_mem s hne),
    fun d hd => Finset.min'_le s _ (Finset.mem_image_of_mem _ hd),
    fun d hd => Finset.le_max' s _ (Finset.mem_image_of_mem _ hd),
    hwd_min ▸ hcomp_ne hd_min, hwd_max ▸ hcomp_ne hd_max⟩
private theorem extremal_components_hassePoly_sub_one_mul (H : HasseInvariantSplit p)
    {R : MvPolynomial (Fin 2) (ZMod p)} (hR : R ≠ 0) :
    ∃ m_min m_max : ℕ, m_min ≤ m_max ∧
      weightedHomogeneousComponent modWeight m_min ((H.hassePoly - 1) * R) ≠ 0 ∧
      weightedHomogeneousComponent modWeight (m_max + (p - 1)) ((H.hassePoly - 1) * R) ≠ 0 := by
  obtain ⟨m_min, m_max, hle, hmin, hmax, hne_min, hne_max⟩ := exists_min_max_weight hR
  have hp1 : 0 < p - 1 := by have := H.hp5; omega
  have hlt : weightedHomogeneousComponent modWeight m_min (H.hassePoly * R) = 0 := by
    rw [MvPolynomial.weightedHomogeneousComponent_eq_zero']; intro d hd
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd)
    have hw1 : Finsupp.weight modWeight d₁ = p - 1 := by
      by_contra hne
      exact MvPolynomial.mem_support_iff.mp hd₁ (H.hassePoly_homogeneous.coeff_eq_zero d₁ hne)
    have := hmin d₂ hd₂; rw [map_add, hw1]; omega
  have hgt : weightedHomogeneousComponent modWeight (m_max + (p - 1)) R = 0 := by
    rw [MvPolynomial.weightedHomogeneousComponent_eq_zero']; intro d hd; have := hmax d hd; omega
  refine ⟨m_min, m_max, hle, ?_, ?_⟩
  · rw [sub_mul, one_mul, map_sub, hlt, zero_sub]; exact neg_ne_zero.mpr hne_min
  · rw [sub_mul, one_mul, map_sub, hgt, sub_zero, mul_comm,
      MvPolynomial.weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right
        H.hassePoly_homogeneous (Nat.le_add_left _ _), Nat.add_sub_cancel]
    exact mul_ne_zero hne_max (hassePoly_ne_zero H)
private theorem isWeightedHomogeneous_of_hassePoly_mul (H : HasseInvariantSplit p)
    {k : ℕ} {Q : MvPolynomial (Fin 2) (ZMod p)}
    (hHQ : IsWeightedHomogeneous modWeight (H.hassePoly * Q) k) (hQ : Q ≠ 0) :
    p - 1 ≤ k ∧ IsWeightedHomogeneous modWeight Q (k - (p - 1)) := by
  obtain ⟨m_min, m_max, hle, hmin, hmax, hne_min, hne_max⟩ := exists_min_max_weight hQ
  have hcomp : ∀ m, weightedHomogeneousComponent modWeight m Q ≠ 0 → m + (p - 1) = k :=
    fun m hm => by
      by_contra hne
      have h0 := hHQ.weightedHomogeneousComponent_ne (m + (p - 1)) hne
      rw [mul_comm, MvPolynomial.weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right
        H.hassePoly_homogeneous (Nat.le_add_left _ _), Nat.add_sub_cancel] at h0
      exact mul_ne_zero hm (hassePoly_ne_zero H) h0
  have := hcomp m_min hne_min; have := hcomp m_max hne_max
  refine ⟨by omega, fun d hd => ?_⟩
  have hdm := MvPolynomial.mem_support_iff.mpr hd
  have := hmin d hdm; have := hmax d hdm; omega
/-- No nonzero weighted-homogeneous polynomial in `(ZMod p)[X₀, X₁]` is divisible by `A_p - 1`. -/
theorem not_dvd_hassePoly_sub_one_of_isWeightedHomogeneous (H : HasseInvariantSplit p)
    {k : ℕ} {P : MvPolynomial (Fin 2) (ZMod p)}
    (hP : IsWeightedHomogeneous modWeight P k) (hPne : P ≠ 0) : ¬ (H.hassePoly - 1 ∣ P) := by
  rintro ⟨Q, hQeq⟩
  have hQne : Q ≠ 0 := fun h0 => hPne (by rw [hQeq, h0, mul_zero])
  obtain ⟨m_min, m_max, hle, h1, h2⟩ := extremal_components_hassePoly_sub_one_mul H hQne
  rw [← hQeq] at h1 h2
  have hm1 : m_min = k := by by_contra h; exact h1 (hP.weightedHomogeneousComponent_ne _ h)
  have hm2 : m_max + (p - 1) = k := by
    by_contra h; exact h2 (hP.weightedHomogeneousComponent_ne _ h)
  have := H.hp5; omega
private theorem eq_mul_hassePoly_pow_of_qExpEval_eq (H : HasseInvariantSplit p) :
    ∀ {d k l : ℕ} {P Q : MvPolynomial (Fin 2) (ZMod p)}, l - k = d → k ≤ l →
      IsWeightedHomogeneous modWeight P k → IsWeightedHomogeneous modWeight Q l →
      P ≠ 0 → qExpEval (ZMod p) P = qExpEval (ZMod p) Q →
      ∃ r : ℕ, l = k + r * (p - 1) ∧ Q = P * H.hassePoly ^ r := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k l P Q hd hkl hP hQ hPne hqeq
    have hmem : H.hassePoly - 1 ∣ Q - P := by
      rw [← Ideal.mem_span_singleton, ← H.ker_qExp_eq_span, RingHom.mem_ker]; simp [hqeq]
    by_cases hkeq : k = l
    · subst hkeq
      have hQP : Q - P = 0 := by
        by_contra hne
        exact not_dvd_hassePoly_sub_one_of_isWeightedHomogeneous H (hQ.sub hP) hne hmem
      exact ⟨0, by simp, by simpa using sub_eq_zero.mp hQP⟩
    · obtain ⟨R, hReq⟩ := hmem
      have hRne : R ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hReq; have hQP := sub_eq_zero.mp hReq; subst hQP
        exact hkeq (hP.inj_right hPne hQ)
      obtain ⟨m_min, m_max, hle, h1, h2⟩ := extremal_components_hassePoly_sub_one_mul H hRne
      rw [← hReq] at h1 h2
      have hmem_kl : ∀ m, weightedHomogeneousComponent modWeight m (Q - P) ≠ 0 →
          m = k ∨ m = l := fun m hm => by
        by_contra hnot; push Not at hnot
        rw [map_sub, hQ.weightedHomogeneousComponent_ne _ hnot.2,
          hP.weightedHomogeneousComponent_ne _ hnot.1, sub_zero] at hm; exact hm rfl
      have := hmem_kl m_min h1; have := hmem_kl (m_max + (p - 1)) h2; have := H.hp5
      obtain ⟨r', hl', hQ'⟩ := ih (l - (k + (p - 1))) (by omega) rfl (by omega)
        (hP.mul H.hassePoly_homogeneous) hQ (mul_ne_zero hPne (hassePoly_ne_zero H))
        (by rw [map_mul, H.qExp_hassePoly, mul_one, hqeq])
      exact ⟨r' + 1, by rw [hl']; ring, by
        rw [hQ', pow_succ, mul_assoc, mul_comm (H.hassePoly ^ r')]⟩
/-- Every mod-`p` modular form `f` is represented by a weighted-homogeneous polynomial of exact
weight `modPFiltration p f`, which is not divisible by `H.hassePoly` when `f ≠ 0`. -/
theorem exists_minimal_poly (H : HasseInvariantSplit p) {f : (ZMod p)⟦X⟧}
    (hf : IsModPForm p f) :
    ∃ P : MvPolynomial (Fin 2) (ZMod p),
      IsWeightedHomogeneous modWeight P (modPFiltration p f) ∧
      qExpEval (ZMod p) P = f ∧ (f ≠ 0 → ¬ H.hassePoly ∣ P) := by
  have hne : {k : ℕ | ∃ P : MvPolynomial (Fin 2) (ZMod p),
      IsWeightedHomogeneous modWeight P k ∧ qExpEval (ZMod p) P = f}.Nonempty := by
    obtain ⟨k, P, hP, hq⟩ := hf; exact ⟨k, P, hP, hq⟩
  obtain ⟨P, hP, hq⟩ := Nat.sInf_mem hne; rw [← modPFiltration_def] at hP
  refine ⟨P, hP, hq, fun hf0 ⟨Q, hQeq⟩ => ?_⟩
  have hQne : Q ≠ 0 := fun h0 => hf0 (by rw [← hq, hQeq, h0, mul_zero, map_zero])
  rw [hQeq] at hP
  obtain ⟨hge, hQhom⟩ := isWeightedHomogeneous_of_hassePoly_mul H hP hQne
  have hle := modPFiltration_le_of_rep (f := f) hQhom
    (by rw [← hq, hQeq, map_mul, H.qExp_hassePoly, one_mul])
  have := H.hp5; omega
/-- If `P` is weighted-homogeneous of weight `k`, represents `f`, and is not divisible by
`H.hassePoly`, then the filtration of `f` is exactly `k`. -/
theorem modPFiltration_eq_of_not_dvd (H : HasseInvariantSplit p)
    {k : ℕ} {P : MvPolynomial (Fin 2) (ZMod p)} {f : (ZMod p)⟦X⟧}
    (hP : IsWeightedHomogeneous modWeight P k) (hq : qExpEval (ZMod p) P = f)
    (hndvd : ¬ H.hassePoly ∣ P) : modPFiltration p f = k := by
  have hPne : P ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero _)
  have hfne : f ≠ 0 := fun hf0 =>
    not_dvd_hassePoly_sub_one_of_isWeightedHomogeneous H hP hPne
      (by rw [← Ideal.mem_span_singleton, ← H.ker_qExp_eq_span,
        RingHom.mem_ker]; exact hq.trans hf0)
  obtain ⟨P₀, hP₀, hq₀, _⟩ := exists_minimal_poly H ⟨k, P, hP, hq⟩
  have hP₀ne : P₀ ≠ 0 := fun h0 => hfne (by rw [← hq₀, h0, map_zero])
  obtain ⟨r, hr, hPeq⟩ := eq_mul_hassePoly_pow_of_qExpEval_eq H rfl
    (modPFiltration_le_of_rep hP hq) hP₀ hP hP₀ne (hq₀.trans hq.symm)
  cases r with
  | zero => simpa using hr.symm
  | succ r' => exfalso; exact hndvd ⟨P₀ * H.hassePoly ^ r', by rw [hPeq, pow_succ]; ring⟩
private theorem exists_thetaLift (H : HasseInvariantSplit p)
    {k : ℕ} {P : MvPolynomial (Fin 2) (ZMod p)} (hP : IsWeightedHomogeneous modWeight P k) :
    ∃ Q : MvPolynomial (Fin 2) (ZMod p), IsWeightedHomogeneous modWeight Q (k + p + 1) ∧
      qExpEval (ZMod p) Q = thetaDeriv (ZMod p) (qExpEval (ZMod p) P) ∧
      (¬ H.hassePoly ∣ P → H.hassePoly ∣ Q → p ∣ k) := by
  let _ : Invertible (2 : ZMod p) := invertibleOfNonzero (two_ne_zero_zmod H.hp5)
  let _ : Invertible (3 : ZMod p) := invertibleOfNonzero (three_ne_zero_zmod H.hp5)
  let c : ZMod p := (k : ZMod p) * (⅟(2 : ZMod p) ^ 2 * ⅟(3 : ZMod p))
  refine ⟨H.hassePoly * serrePolyDeriv (ZMod p) P + c • (H.e2LiftPoly * P), ?_, ?_, ?_⟩
  · have := H.hp5
    have h1 := H.hassePoly_homogeneous.mul (isWeightedHomogeneous_serrePolyDeriv hP)
    rw [show p - 1 + (k + 2) = k + p + 1 by omega] at h1
    have h2 := H.e2LiftPoly_homogeneous.mul hP; rw [show p + 1 + k = k + p + 1 by omega] at h2
    exact h1.add (by rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]; exact h2.C_mul _)
  · rw [thetaDeriv_qExpEval_of_isWeightedHomogeneous hP]
    simp only [c, map_add, map_mul, map_smul, H.qExp_hassePoly, H.qExp_e2LiftPoly, one_mul]
  · intro hPndvd hQdvd
    have hcdvd : H.hassePoly ∣ c • (H.e2LiftPoly * P) := by
      rw [show c • (H.e2LiftPoly * P) = (H.hassePoly * serrePolyDeriv (ZMod p) P +
          c • (H.e2LiftPoly * P)) - H.hassePoly * serrePolyDeriv (ZMod p) P by ring]
      exact dvd_sub hQdvd (dvd_mul_right _ _)
    have hc0 : c = 0 := by
      by_contra hcne; obtain ⟨T, hT⟩ := hcdvd
      have hEP : H.hassePoly ∣ H.e2LiftPoly * P := ⟨c⁻¹ • T, by
        have h1 := congr_arg (c⁻¹ • ·) hT
        simp only [smul_smul, inv_mul_cancel₀ hcne, one_smul] at h1; rw [h1, mul_smul_comm]⟩
      exact hPndvd (H.dvd_of_dvd_e2LiftPoly_mul P hEP)
    have hinv : (⅟(2 : ZMod p) ^ 2 * ⅟(3 : ZMod p) : ZMod p) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 fun h => one_ne_zero (by rw [← invOf_mul_self (2 : ZMod p), h,
        zero_mul])) (fun h => one_ne_zero (by rw [← invOf_mul_self (3 : ZMod p), h, zero_mul]))
    exact (ZMod.natCast_eq_zero_iff k p).mp ((mul_eq_zero.mp hc0).resolve_right hinv)
/-- If `f` is a mod-`p` modular form and `p` admits a Hasse invariant splitting, then `θ f` is
also a mod-`p` modular form. -/
theorem isModPForm_thetaDeriv (H : HasseInvariantSplit p) {f : (ZMod p)⟦X⟧}
    (hf : IsModPForm p f) : IsModPForm p (thetaDeriv (ZMod p) f) := by
  obtain ⟨k, P, hP, hq⟩ := hf; obtain ⟨Q, hQ, hQq, _⟩ := exists_thetaLift H hP
  exact ⟨k + p + 1, Q, hQ, hq ▸ hQq⟩
/-- **Serre–Katz Filtration Upper Bound**: `w(θ f) ≤ w(f) + p + 1`. -/
theorem modPFiltration_thetaDeriv_le (H : HasseInvariantSplit p) {f : (ZMod p)⟦X⟧}
    (hf : IsModPForm p f) :
    modPFiltration p (thetaDeriv (ZMod p) f) ≤ modPFiltration p f + p + 1 := by
  obtain ⟨P, hP, hq, _⟩ := exists_minimal_poly H hf
  obtain ⟨_, hQ, hQq, _⟩ := exists_thetaLift H hP
  exact modPFiltration_le_of_rep hQ (hq ▸ hQq)
/-- When `p ∣ w(f)`, the filtration of `θ f` satisfies `w(θ f) ≤ w(f) + 2`. -/
theorem modPFiltration_thetaDeriv_le_add_two_of_dvd (H : HasseInvariantSplit p)
    {f : (ZMod p)⟦X⟧} (hf : IsModPForm p f) (hdvd : p ∣ modPFiltration p f) :
    modPFiltration p (thetaDeriv (ZMod p) f) ≤ modPFiltration p f + 2 := by
  let _ : Invertible (2 : ZMod p) := invertibleOfNonzero (two_ne_zero_zmod H.hp5)
  let _ : Invertible (3 : ZMod p) := invertibleOfNonzero (three_ne_zero_zmod H.hp5)
  obtain ⟨P, hP, hq, _⟩ := exists_minimal_poly H hf
  have hk0 := (ZMod.natCast_eq_zero_iff (modPFiltration p f) p).mpr hdvd
  have hθ : thetaDeriv (ZMod p) f = qExpEval (ZMod p) (serrePolyDeriv (ZMod p) P) := by
    rw [← hq, thetaDeriv_qExpEval_of_isWeightedHomogeneous hP, hk0, zero_mul, zero_smul, add_zero]
  exact modPFiltration_le_of_rep (isWeightedHomogeneous_serrePolyDeriv hP) hθ.symm
/-- **Serre–Katz Strict Filtration Drop Criterion**: for `f ≠ 0`,
`w(θ f) < w(f) + p + 1 ↔ p ∣ w(f)` (under `modPFiltration : (ZMod p)⟦X⟧ → ℕ`, where `w(0) = 0`). -/
theorem modPFiltration_thetaDeriv_lt_iff (H : HasseInvariantSplit p) {f : (ZMod p)⟦X⟧}
    (hf : IsModPForm p f) (hf0 : f ≠ 0) :
    modPFiltration p (thetaDeriv (ZMod p) f) < modPFiltration p f + p + 1 ↔
      p ∣ modPFiltration p f := by
  obtain ⟨P, hP, hq, hndvd⟩ := exists_minimal_poly H hf
  obtain ⟨_, hQ, hQq, hdvdQ⟩ := exists_thetaLift H hP
  refine ⟨fun hlt => hdvdQ (hndvd hf0) (by
    by_contra hQndvd; have := modPFiltration_eq_of_not_dvd H hQ (hq ▸ hQq) hQndvd; omega),
    fun hdvd => by
      have := modPFiltration_thetaDeriv_le_add_two_of_dvd H hf hdvd; have := H.hp5; omega⟩
/-- If `f ≠ 0` is a mod-`p` modular form with `θ f = 0`, then `p ∣ w(f)`. -/
theorem dvd_modPFiltration_of_thetaDeriv_eq_zero (H : HasseInvariantSplit p)
    {f : (ZMod p)⟦X⟧} (hf : IsModPForm p f) (hf0 : f ≠ 0)
    (htf0 : thetaDeriv (ZMod p) f = 0) : p ∣ modPFiltration p f := by
  obtain ⟨P, hP, hq, hndvd⟩ := exists_minimal_poly H hf
  obtain ⟨Q, hQ, hQq, hdvdQ⟩ := exists_thetaLift H hP
  have hQ0 : Q = 0 := by
    by_contra hne
    exact not_dvd_hassePoly_sub_one_of_isWeightedHomogeneous H hQ hne (by
      rw [← Ideal.mem_span_singleton, ← H.ker_qExp_eq_span, RingHom.mem_ker]
      exact (hq ▸ hQq).trans htf0)
  exact hdvdQ (hndvd hf0) (by rw [hQ0]; exact dvd_zero _)

end FiltrationTheorems

end ModPFiltration

/-! ### Zero-Axiom Instantiations (`p = 5`, `p = 7`) and Non-Vacuity Witnesses -/

section ConcreteWitnesses

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
private theorem thetaDeriv_aeval_polynomial {R : Type u} [CommRing R] (f : R⟦X⟧)
    (g : Polynomial R) : thetaDeriv R (Polynomial.aeval f g) =
      Polynomial.aeval f (Polynomial.derivative g) * thetaDeriv R f := by
  induction g using Polynomial.induction_on with
  | C a =>
    simp only [Polynomial.aeval_C, Polynomial.derivative_C, map_zero, zero_mul]
    exact (thetaDeriv R).map_algebraMap a
  | add g₁ g₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂, add_mul]
  | monomial n a ih =>
    rw [map_mul (Polynomial.aeval f)] at ih
    rw [show Polynomial.C a * Polynomial.X ^ (n + 1) = (Polynomial.C a * Polynomial.X ^ n) *
        Polynomial.X by ring, map_mul (Polynomial.aeval f), Polynomial.derivative_mul,
      Polynomial.derivative_X, mul_one, map_add (Polynomial.aeval f), map_mul (Polynomial.aeval f),
      map_mul (Polynomial.aeval f), Polynomial.aeval_X, (thetaDeriv R).leibniz, ih, smul_eq_mul,
      smul_eq_mul]; ring
private theorem polynomial_eq_pow_card_of_derivative_eq_zero {p : ℕ} [Fact p.Prime]
    {g : Polynomial (ZMod p)} (hder : Polynomial.derivative g = 0) :
    ∃ h : Polynomial (ZMod p), h ^ p = g := by
  let h : Polynomial (ZMod p) :=
    ∑ k ∈ Finset.range (g.natDegree / p + 1), Polynomial.monomial k (g.coeff (p * k))
  refine ⟨h, ?_⟩
  have hpow : h ^ p = ∑ k ∈ Finset.range (g.natDegree / p + 1),
      Polynomial.monomial (p * k) (g.coeff (p * k)) := by
    have hsum : h ^ p = ∑ k ∈ Finset.range (g.natDegree / p + 1),
        (Polynomial.monomial k (g.coeff (p * k))) ^ p := by
      change frobenius (Polynomial (ZMod p)) p h = _; simp only [h, map_sum, frobenius_def]
    exact hsum.trans (Finset.sum_congr rfl fun k _ => by
      rw [Polynomial.monomial_pow, ZMod.pow_card, mul_comm])
  rw [hpow]; ext m; rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hdvd : p ∣ m
  · obtain ⟨k, rfl⟩ := hdvd
    by_cases hkm : p * k ≤ g.natDegree
    · have hk_mem : k ∈ Finset.range (g.natDegree / p + 1) := Finset.mem_range.mpr <| by
        have := Nat.div_le_div_right (c := p) hkm
        rw [Nat.mul_div_cancel_left k (Fact.out : p.Prime).pos] at this; omega
      rw [Finset.sum_eq_single k (fun j _ hjk => by
        simp [show p * j ≠ p * k from fun e => hjk (Nat.eq_of_mul_eq_mul_left
          (Fact.out : p.Prime).pos e)]) (fun hk => absurd hk_mem hk)]; simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hkm)]
      exact Finset.sum_eq_zero fun j hj => by
        have := (Nat.mul_le_mul_left p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans
          (Nat.mul_div_le g.natDegree p)
        simp [show p * j ≠ p * k by omega]
  · have hcoeff0 : g.coeff m = 0 := by
      cases m with
      | zero => exact absurd (dvd_zero p) hdvd
      | succ n =>
        have hder_n := congr_arg (fun q : Polynomial (ZMod p) => q.coeff n) hder
        simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hder_n
        exact (mul_eq_zero.mp (by simpa using hder_n)).resolve_right fun h0 =>
          hdvd ((ZMod.natCast_eq_zero_iff (n + 1) p).mp h0)
    rw [hcoeff0]
    exact Finset.sum_eq_zero fun j _ => by simp [show p * j ≠ m from fun e => hdvd ⟨j, e.symm⟩]
/-- Any power series `f ∈ (ZMod p)⟦X⟧` with `θ f ≠ 0` is transcendental over `ZMod p`. -/
theorem aeval_eq_zero_of_thetaDeriv_ne_zero {p : ℕ} [Fact p.Prime]
    {f : (ZMod p)⟦X⟧} (hf : thetaDeriv (ZMod p) f ≠ 0) :
    ∀ g : Polynomial (ZMod p), Polynomial.aeval f g = 0 → g = 0 := by
  intro g; induction hdeg : g.natDegree using Nat.strong_induction_on generalizing g with
  | ind d ih =>
    intro hg0; by_contra hgne
    cases d with
    | zero =>
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg; rw [hC, Polynomial.aeval_C] at hg0
      have hc0 : g.coeff 0 = 0 := by
        simpa [PowerSeries.algebraMap_eq] using congr_arg PowerSeries.constantCoeff hg0
      exact hgne (by rw [hC, hc0, map_zero])
    | succ d' =>
      by_cases hder : Polynomial.derivative g = 0
      · obtain ⟨h, hpow⟩ := polynomial_eq_pow_card_of_derivative_eq_zero hder
        have hne : h ≠ 0 := fun h0 =>
          hgne (by rw [← hpow, h0, zero_pow (Fact.out : p.Prime).ne_zero])
        have haeval : Polynomial.aeval f h = 0 :=
          eq_zero_of_pow_eq_zero (by rw [← map_pow, hpow, hg0] : Polynomial.aeval f h ^ p = 0)
        have hdeg_h : h.natDegree < d' + 1 := by
          have hdp : p * h.natDegree = d' + 1 := by rw [← hdeg, ← hpow, Polynomial.natDegree_pow]
          have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
          by_cases hh : h.natDegree = 0
          · omega
          · exact lt_of_lt_of_le (by omega) ((Nat.mul_le_mul_right _ hp2).trans_eq hdp)
        exact hne (ih h.natDegree hdeg_h h rfl haeval)
      · have hθ := congr_arg (thetaDeriv (ZMod p)) hg0
        rw [thetaDeriv_aeval_polynomial, map_zero] at hθ
        exact hder (ih _ (hdeg ▸ Polynomial.natDegree_derivative_lt (by omega)) _ rfl
          ((mul_eq_zero.mp hθ).resolve_right hf))
private theorem dvd_X_iff {R : Type u} [CommRing R] (i : Fin 2) (Q : MvPolynomial (Fin 2) R) :
    MvPolynomial.X i ∣ Q ↔ ∀ d : Fin 2 →₀ ℕ, d i = 0 → Q.coeff d = 0 := by
  refine ⟨fun ⟨T, hT⟩ d hdi => by subst hT; rw [MvPolynomial.coeff_X_mul']; simp
    [show i ∉ d.support by simp [Finsupp.mem_support_iff, hdi]], fun h => ?_⟩
  refine ⟨∑ d ∈ Q.support, MvPolynomial.monomial (d - Finsupp.single i 1) (Q.coeff d), ?_⟩
  rw [Finset.mul_sum]; conv_lhs => rw [Q.as_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdi : 1 ≤ d i := by by_contra hlt; exact MvPolynomial.mem_support_iff.mp hd (h d (by omega))
  have hadd : Finsupp.single i 1 + (d - Finsupp.single i 1) = d := by
    ext j; by_cases hj : j = i
    · subst hj; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj, zero_add, tsub_zero]
  rw [show MvPolynomial.X i = MvPolynomial.monomial (Finsupp.single i 1) (1 : R) from rfl,
    MvPolynomial.monomial_mul_monomial, one_mul, hadd]
private theorem not_dvd_X_of_coeff_ne_zero {R : Type u} [CommRing R] {i : Fin 2}
    {Q : MvPolynomial (Fin 2) R} {d : Fin 2 →₀ ℕ} (hdi : d i = 0) (hc : Q.coeff d ≠ 0) :
    ¬ MvPolynomial.X i ∣ Q := fun h => hc ((dvd_X_iff i Q).mp h d hdi)
private theorem powerSeries_ofNat_eq {p a b : ℕ} (h : (a : ZMod p) = (b : ZMod p)) :
    (a : (ZMod p)⟦X⟧) = (b : (ZMod p)⟦X⟧) := by
  rw [← map_natCast (PowerSeries.C (R := ZMod p)) a,
    ← map_natCast (PowerSeries.C (R := ZMod p)) b, h]
private theorem mvPoly_ofNat_eq {p a b : ℕ} (h : (a : ZMod p) = (b : ZMod p)) :
    (a : MvPolynomial (Fin 2) (ZMod p)) = (b : MvPolynomial (Fin 2) (ZMod p)) := by
  rw [← map_natCast (MvPolynomial.C (R := ZMod p)) a,
    ← map_natCast (MvPolynomial.C (R := ZMod p)) b, h]
private theorem divisorSumSeries_pow_card_eq {p : ℕ} [Fact p.Prime] :
    TauCeti.divisorSumSeries (R := ZMod p) p = TauCeti.divisorSumSeries (R := ZMod p) 1 := by
  ext n; simp only [TauCeti.coeff_divisorSumSeries, ArithmeticFunction.sigma_apply, Nat.cast_sum,
    Nat.cast_pow]; exact Finset.sum_congr rfl fun d _ => by simp [ZMod.pow_card]
private theorem ker_qExpEval_eq_span_X_sub_one {p : ℕ} [Fact p.Prime]
    (i j : Fin 2) (hij : i ≠ j) (hi : qExpEval (ZMod p) (MvPolynomial.X i) = 1)
    (hj : thetaDeriv (ZMod p) (qExpEval (ZMod p) (MvPolynomial.X j)) ≠ 0) :
    RingHom.ker (qExpEval (ZMod p)).toRingHom = Ideal.span {MvPolynomial.X i - 1} := by
  let I : Ideal (MvPolynomial (Fin 2) (ZMod p)) := Ideal.span {MvPolynomial.X i - 1}
  let ev : Fin 2 → Polynomial (ZMod p) := fun k => if k = i then 1 else Polynomial.X
  refine le_antisymm (fun P hP => ?_) (by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change qExpEval (ZMod p) (MvPolynomial.X i - 1) = 0; simp [hi])
  rw [RingHom.mem_ker] at hP
  let g : Polynomial (ZMod p) := MvPolynomial.aeval ev P
  have hmod : P - Polynomial.aeval (MvPolynomial.X j) g ∈ I := Ideal.Quotient.eq.mp <| by
    have heq : Ideal.Quotient.mkₐ (ZMod p) I = (Ideal.Quotient.mkₐ (ZMod p) I).comp
        ((Polynomial.aeval (MvPolynomial.X j)).comp (MvPolynomial.aeval ev)) :=
      MvPolynomial.algHom_ext fun k => by
        by_cases hki : k = i
        · subst hki; simp only [ev, AlgHom.comp_apply, MvPolynomial.aeval_X, ↓reduceIte,
            map_one, Ideal.Quotient.mkₐ_eq_mk]; exact Ideal.Quotient.eq.mpr (Ideal.subset_span rfl)
        · have hkj : k = j := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
          subst hkj; simp [ev, hki]
    exact AlgHom.congr_fun heq P
  have hg0 : Polynomial.aeval (qExpEval (ZMod p) (MvPolynomial.X j)) g = 0 := by
    have hdiff : qExpEval (ZMod p) (P - Polynomial.aeval (MvPolynomial.X j) g) = 0 := by
      obtain ⟨T, hT⟩ := Ideal.mem_span_singleton.mp hmod; rw [hT]; simp [map_mul, map_sub, hi]
    rw [map_sub, show qExpEval (ZMod p) P = 0 from hP, zero_sub, neg_eq_zero] at hdiff
    have hcomp : (qExpEval (ZMod p)).comp (Polynomial.aeval (MvPolynomial.X j)) =
        Polynomial.aeval (qExpEval (ZMod p) (MvPolynomial.X j)) := Polynomial.algHom_ext (by simp)
    rw [← AlgHom.congr_fun hcomp g, AlgHom.comp_apply, hdiff]
  simpa [aeval_eq_zero_of_thetaDeriv_ne_zero hj g hg0] using hmod
/-- Over `ZMod 5`, `E₄(q) = 1`. -/
theorem eisensteinFourQSeries_zmod5 : eisensteinFourQSeries (ZMod 5) = 1 := by
  have h0 : (240 : (ZMod 5)⟦X⟧) = 0 := by
    simpa using powerSeries_ofNat_eq (p := 5) (a := 240) (b := 0) (by decide)
  rw [eisensteinFourQSeries_def, h0, zero_mul, add_zero]
/-- Over `ZMod 5`, `E₆(q) = E₂(q)`. -/
theorem eisensteinSixQSeries_zmod5 :
    eisensteinSixQSeries (ZMod 5) = eisensteinTwoQSeries (ZMod 5) := by
  have h504 : (504 : (ZMod 5)⟦X⟧) = 24 := by
    simpa using powerSeries_ofNat_eq (p := 5) (a := 504) (b := 24) (by decide)
  rw [eisensteinSixQSeries_def, eisensteinTwoQSeries_def, divisorSumSeries_pow_card_eq, h504]
/-- Over `ZMod 7`, `E₆(q) = 1`. -/
theorem eisensteinSixQSeries_zmod7 : eisensteinSixQSeries (ZMod 7) = 1 := by
  have h0 : (504 : (ZMod 7)⟦X⟧) = 0 := by
    simpa using powerSeries_ofNat_eq (p := 7) (a := 504) (b := 0) (by decide)
  rw [eisensteinSixQSeries_def, h0, zero_mul, sub_zero]
/-- Over `ZMod 7`, `E₄(q)² = E₂(q)`. -/
theorem eisensteinFourQSeries_sq_zmod7 :
    eisensteinFourQSeries (ZMod 7) ^ 2 = eisensteinTwoQSeries (ZMod 7) := by
  have h480 : (480 : (ZMod 7)⟦X⟧) = -(24 : (ZMod 7)⟦X⟧) := by
    rw [← map_ofNat (PowerSeries.C (R := ZMod 7)) 480, ← map_ofNat (PowerSeries.C (R := ZMod 7)) 24,
      ← map_neg, show (480 : ZMod 7) = -(24 : ZMod 7) by decide]
  rw [eisensteinFourQSeries_sq_eq (ZMod 7), eisensteinTwoQSeries_def,
    divisorSumSeries_pow_card_eq, sub_eq_add_neg, h480, neg_mul]
private theorem thetaDeriv_eisensteinSix_zmod5_ne_zero :
    thetaDeriv (ZMod 5) (eisensteinSixQSeries (ZMod 5)) ≠ 0 := fun h0 => by
  have h1 : (504 : ZMod 5) = 0 := by
    have hc := congr_arg (PowerSeries.coeff 1) h0
    simpa [coeff_thetaDeriv] using hc
  exact (by decide : (504 : ZMod 5) ≠ 0) h1
private theorem thetaDeriv_eisensteinFour_zmod7_ne_zero :
    thetaDeriv (ZMod 7) (eisensteinFourQSeries (ZMod 7)) ≠ 0 := fun h0 => by
  have h1 : (240 : ZMod 7) = 0 := by
    have hc := congr_arg (PowerSeries.coeff 1) h0
    simpa [coeff_thetaDeriv] using hc
  exact (by decide : (240 : ZMod 7) ≠ 0) h1
/-- Explicit zero-axiom Hasse invariant splitting at `p = 5`: `A₅ = X₀`, `B₅ = X₁`. -/
noncomputable def hasseInvariantSplitFive : HasseInvariantSplit 5 where
  hp5 := by decide
  hassePoly := MvPolynomial.X 0
  e2LiftPoly := MvPolynomial.X 1
  hassePoly_homogeneous := MvPolynomial.isWeightedHomogeneous_X (ZMod 5) modWeight 0
  e2LiftPoly_homogeneous := MvPolynomial.isWeightedHomogeneous_X (ZMod 5) modWeight 1
  qExp_hassePoly := by rw [qExpEval_X_zero, eisensteinFourQSeries_zmod5]
  qExp_e2LiftPoly := by rw [qExpEval_X_one, eisensteinSixQSeries_zmod5]
  ker_qExp_eq_span := ker_qExpEval_eq_span_X_sub_one 0 1 (by decide)
    (by rw [qExpEval_X_zero, eisensteinFourQSeries_zmod5])
    (by rw [qExpEval_X_one]; exact thetaDeriv_eisensteinSix_zmod5_ne_zero)
  dvd_of_dvd_e2LiftPoly_mul := fun P hdvd => by
    rw [dvd_X_iff] at hdvd ⊢; intro d hd0
    have h' := hdvd (d + Finsupp.single 1 1) (by simp [hd0])
    have h1 : (1 : Fin 2) ∈ (d + Finsupp.single 1 1).support := by simp [Finsupp.mem_support_iff]
    simpa [MvPolynomial.coeff_X_mul', h1] using h'
/-- Explicit zero-axiom Hasse invariant splitting at `p = 7`: `A₇ = X₁`, `B₇ = X₀²`. -/
noncomputable def hasseInvariantSplitSeven : HasseInvariantSplit 7 where
  hp5 := by decide
  hassePoly := MvPolynomial.X 1
  e2LiftPoly := MvPolynomial.X 0 ^ 2
  hassePoly_homogeneous := MvPolynomial.isWeightedHomogeneous_X (ZMod 7) modWeight 1
  e2LiftPoly_homogeneous := iwh_X0 (R := ZMod 7) 2
  qExp_hassePoly := by rw [qExpEval_X_one, eisensteinSixQSeries_zmod7]
  qExp_e2LiftPoly := by rw [map_pow, qExpEval_X_zero, eisensteinFourQSeries_sq_zmod7]
  ker_qExp_eq_span := ker_qExpEval_eq_span_X_sub_one 1 0 (by decide)
    (by rw [qExpEval_X_one, eisensteinSixQSeries_zmod7])
    (by rw [qExpEval_X_zero]; exact thetaDeriv_eisensteinFour_zmod7_ne_zero)
  dvd_of_dvd_e2LiftPoly_mul := fun P hdvd => by
    rw [dvd_X_iff] at hdvd ⊢; intro d hd1
    have h' := hdvd (d + Finsupp.single 0 2) (by simp [hd1])
    have hsq : (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 7)) ^ 2 =
        MvPolynomial.monomial (Finsupp.single 0 2) 1 := MvPolynomial.X_pow_eq_monomial
    rw [hsq, add_comm, MvPolynomial.coeff_monomial_mul',
      ite_eq_left_iff.mpr (fun h => absurd le_self_add h), add_tsub_cancel_left, one_mul] at h'
    exact h'

/-! #### Explicit Witnesses for `E₄, E₆, Δ` at `p = 5` and `p = 7` -/

private theorem modPFiltration_thetaDeriv_eq_of_not_dvd {p : ℕ} [Fact p.Prime]
    (H : HasseInvariantSplit p) {f : (ZMod p)⟦X⟧} {k : ℕ}
    (hmod : IsModPForm p f) (hw : modPFiltration p f = k) (hndvd : ¬ p ∣ k)
    (hf0 : f ≠ 0) :
    modPFiltration p (thetaDeriv (ZMod p) f) = k + p + 1 := by
  have := modPFiltration_thetaDeriv_le H hmod
  have : ¬ modPFiltration p (thetaDeriv (ZMod p) f) < modPFiltration p f + p + 1 := by
    rw [modPFiltration_thetaDeriv_lt_iff H hmod hf0, hw]; exact hndvd
  omega
private theorem coeff_X_pow_mul {R : Type u} [CommRing R] (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    ((MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) R)).coeff d =
      if Finsupp.single 0 a + Finsupp.single 1 b = d then 1 else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
private theorem iwh_smul_X0 {R : Type u} [CommRing R] (c : R) (a : ℕ) :
    IsWeightedHomogeneous modWeight (c • (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ a)
      (4 * a) := by rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]; exact (iwh_X0 a).C_mul c
private theorem iwh_smul_X1 {R : Type u} [CommRing R] (c : R) (b : ℕ) :
    IsWeightedHomogeneous modWeight (c • (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ b)
      (6 * b) := by rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]; exact (iwh_X1 b).C_mul c
private theorem not_dvd_X_add {R : Type u} [CommRing R] {i j : Fin 2} (hij : i ≠ j) {c : R}
    (hc : c ≠ 0) {m a' b' : ℕ}
    (hpos : (Finsupp.single (0 : Fin 2) a' + Finsupp.single (1 : Fin 2) b') i ≠ 0) :
    ¬ (MvPolynomial.X i : MvPolynomial (Fin 2) R) ∣
      (c • MvPolynomial.X j ^ m + MvPolynomial.X 0 ^ a' * MvPolynomial.X 1 ^ b') := by
  refine not_dvd_X_of_coeff_ne_zero (d := Finsupp.single j m) (by simp [hij]) ?_
  have hne : Finsupp.single (0 : Fin 2) a' + Finsupp.single 1 b' ≠ Finsupp.single j m := fun e =>
    hpos (by simpa [hij] using congr_arg (fun f : Fin 2 →₀ ℕ => f i) e)
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_smul, coeff_X_pow_mul,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]; simpa [hne] using hc
private theorem disc_ne_zero {p : ℕ} [Fact p.Prime] : discriminantQSeries (ZMod p) ≠ 0 :=
  fun h0 => by have := congr_arg (PowerSeries.coeff 1) h0; simp at this
/-- At `p = 5`, `E₄ = 1` has filtration `0`. -/
theorem modPFiltration_eisensteinFour_five :
    modPFiltration 5 (eisensteinFourQSeries (ZMod 5)) = 0 :=
  modPFiltration_eq_of_not_dvd hasseInvariantSplitFive
    (MvPolynomial.isWeightedHomogeneous_one (ZMod 5) modWeight)
    (by rw [map_one, eisensteinFourQSeries_zmod5])
    (not_dvd_X_of_coeff_ne_zero (d := 0) (by simp) (by simp))
/-- At `p = 5`, `E₆` has filtration `6` and `θ E₆` has filtration `12 = 6 + 5 + 1`. -/
theorem modPFiltration_eisensteinSix_five :
    modPFiltration 5 (eisensteinSixQSeries (ZMod 5)) = 6 ∧
      modPFiltration 5 (thetaDeriv (ZMod 5) (eisensteinSixQSeries (ZMod 5))) = 12 := by
  have hw6 : modPFiltration 5 (eisensteinSixQSeries (ZMod 5)) = 6 :=
    modPFiltration_eq_of_not_dvd hasseInvariantSplitFive
      (MvPolynomial.isWeightedHomogeneous_X (ZMod 5) modWeight 1) (qExpEval_X_one (ZMod 5))
      (not_dvd_X_of_coeff_ne_zero (d :=
        Finsupp.single 1 1) (by simp) (by simp [MvPolynomial.coeff_X]))
  exact ⟨hw6, modPFiltration_thetaDeriv_eq_of_not_dvd hasseInvariantSplitFive
    ⟨6, MvPolynomial.X 1, MvPolynomial.isWeightedHomogeneous_X _ _ 1, qExpEval_X_one _⟩
    hw6 (by decide) (fun h0 => by have := congr_arg (PowerSeries.coeff 0) h0; simp at this)⟩
private theorem modPFiltration_discriminant_of_inv {p : ℕ} [Fact p.Prime]
    (H : HasseInvariantSplit p) (c : ZMod p) (hc : c * (1728 : ZMod p) = 1) (hndvd : ¬ p ∣ 12)
    (hHndvd : ¬ H.hassePoly ∣ c • (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 1 ^ 2)) :
    modPFiltration p (discriminantQSeries (ZMod p)) = 12 ∧
      modPFiltration p (thetaDeriv (ZMod p) (discriminantQSeries (ZMod p))) = 12 + p + 1 := by
  let PΔ : MvPolynomial (Fin 2) (ZMod p) := c • (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 1 ^ 2)
  have hPΔ : IsWeightedHomogeneous modWeight PΔ 12 := by
    rw [show PΔ = MvPolynomial.C c * (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 1 ^ 2) by
      simp [PΔ, Algebra.smul_def, MvPolynomial.algebraMap_eq]]
    exact ((iwh_X0 (R := ZMod p) 3).sub (iwh_X1 (R := ZMod p) 2)).C_mul c
  have hqΔ : qExpEval (ZMod p) PΔ = discriminantQSeries (ZMod p) := by
    have h1 := congr_arg (c • ·) (mul_discriminantQSeries_eq (ZMod p))
    rw [Algebra.smul_def, ← mul_assoc, PowerSeries.algebraMap_eq,
      ← map_ofNat (PowerSeries.C (R := ZMod p)) 1728, ← map_mul, hc, map_one, one_mul] at h1
    simpa [PΔ] using h1.symm
  have hw12 := modPFiltration_eq_of_not_dvd H hPΔ hqΔ hHndvd
  exact ⟨hw12, modPFiltration_thetaDeriv_eq_of_not_dvd H ⟨12, PΔ, hPΔ, hqΔ⟩ hw12 hndvd
    disc_ne_zero⟩
/-- At `p = 5`, `Δ` has filtration `12` and `θ Δ` has filtration `18 = 12 + 5 + 1`. -/
theorem modPFiltration_discriminant_five :
    modPFiltration 5 (discriminantQSeries (ZMod 5)) = 12 ∧
      modPFiltration 5 (thetaDeriv (ZMod 5) (discriminantQSeries (ZMod 5))) = 18 :=
  modPFiltration_discriminant_of_inv hasseInvariantSplitFive 2 (by decide) (by decide) (by
    refine not_dvd_X_of_coeff_ne_zero (d := Finsupp.single 1 2) (by simp) ?_
    have hne : Finsupp.single (0 : Fin 2) 3 ≠ Finsupp.single 1 2 := fun e => by
      have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) e; simp at this
    simp only [MvPolynomial.coeff_smul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, hne, ↓reduceIte, zero_sub,
      smul_eq_mul, mul_neg, mul_one]; decide)
/-- At `p = 7`, `E₆ = 1` has filtration `0`. -/
theorem modPFiltration_eisensteinSix_seven :
    modPFiltration 7 (eisensteinSixQSeries (ZMod 7)) = 0 :=
  modPFiltration_eq_of_not_dvd hasseInvariantSplitSeven
    (MvPolynomial.isWeightedHomogeneous_one (ZMod 7) modWeight)
    (by rw [map_one, eisensteinSixQSeries_zmod7])
    (not_dvd_X_of_coeff_ne_zero (d := 0) (by simp) (by simp))
/-- At `p = 7`, `E₄` has filtration `4` and `θ E₄` has filtration `12 = 4 + 7 + 1`. -/
theorem modPFiltration_eisensteinFour_seven :
    modPFiltration 7 (eisensteinFourQSeries (ZMod 7)) = 4 ∧
      modPFiltration 7 (thetaDeriv (ZMod 7) (eisensteinFourQSeries (ZMod 7))) = 12 := by
  have hw4 : modPFiltration 7 (eisensteinFourQSeries (ZMod 7)) = 4 :=
    modPFiltration_eq_of_not_dvd hasseInvariantSplitSeven
      (MvPolynomial.isWeightedHomogeneous_X (ZMod 7) modWeight 0) (qExpEval_X_zero (ZMod 7))
      (not_dvd_X_of_coeff_ne_zero (d :=
        Finsupp.single 0 1) (by simp) (by simp [MvPolynomial.coeff_X]))
  exact ⟨hw4, modPFiltration_thetaDeriv_eq_of_not_dvd hasseInvariantSplitSeven
    ⟨4, MvPolynomial.X 0, MvPolynomial.isWeightedHomogeneous_X _ _ 0, qExpEval_X_zero _⟩
    hw4 (by decide) (fun h0 => by have := congr_arg (PowerSeries.coeff 0) h0; simp at this)⟩
/-- At `p = 7`, `Δ` has filtration `12` and `θ Δ` has filtration `20 = 12 + 7 + 1`. -/
theorem modPFiltration_discriminant_seven :
    modPFiltration 7 (discriminantQSeries (ZMod 7)) = 12 ∧
      modPFiltration 7 (thetaDeriv (ZMod 7) (discriminantQSeries (ZMod 7))) = 20 :=
  modPFiltration_discriminant_of_inv hasseInvariantSplitSeven 6 (by decide) (by decide) (by
    refine not_dvd_X_of_coeff_ne_zero (d := Finsupp.single 0 3) (by simp) ?_
    have hne : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 0 3 := fun e => by
      have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) e; simp at this
    simp only [MvPolynomial.coeff_smul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, hne, ↓reduceIte, sub_zero,
      smul_eq_mul, mul_one]; decide)

/-! #### Exact Nonzero Strict-Drop Witnesses when `p ∣ w(f)` -/

private theorem strictDrop_of_lift {p : ℕ} [Fact p.Prime] (H : HasseInvariantSplit p)
    {k m : ℕ} {P Q : MvPolynomial (Fin 2) (ZMod p)}
    (hP : IsWeightedHomogeneous modWeight P k) (hQ : IsWeightedHomogeneous modWeight Q m)
    (hPndvd : ¬ H.hassePoly ∣ P) (hQndvd : ¬ H.hassePoly ∣ Q) (hdvd : p ∣ k) (hm : m < k + p + 1)
    (hqθ : qExpEval (ZMod p) Q = thetaDeriv (ZMod p) (qExpEval (ZMod p) P)) :
    let f := qExpEval (ZMod p) P
    IsModPForm p f ∧ modPFiltration p f = k ∧ p ∣ modPFiltration p f ∧
      thetaDeriv (ZMod p) f ≠ 0 ∧ modPFiltration p (thetaDeriv (ZMod p) f) = m ∧
      modPFiltration p (thetaDeriv (ZMod p) f) < modPFiltration p f + p + 1 := by
  intro f
  have hwP : modPFiltration p f = k := modPFiltration_eq_of_not_dvd H hP rfl hPndvd
  have hθne : thetaDeriv (ZMod p) f ≠ 0 := fun h0 =>
    not_dvd_hassePoly_sub_one_of_isWeightedHomogeneous H hQ (fun h => hQndvd (h ▸ dvd_zero _))
      (by rw [← Ideal.mem_span_singleton, ← H.ker_qExp_eq_span, RingHom.mem_ker]
          exact hqθ.trans h0)
  have hwθ : modPFiltration p (thetaDeriv (ZMod p) f) = m :=
    modPFiltration_eq_of_not_dvd H hQ hqθ hQndvd
  exact ⟨⟨k, P, hP, rfl⟩, hwP, hwP ▸ hdvd, hθne, hwθ, by omega⟩
/-- Exact nonzero strict-drop witness at `p = 5`:
`f₅ = qExpEval (ZMod 5) (X₁⁵ + X₀³ X₁³)` has `w(f₅) = 30`, `5 ∣ 30`, `θ f₅ ≠ 0`, and
`w(θ f₅) = 24 < 30 + 5 + 1`. -/
theorem strictDropWitness_five :
    let f₅ : (ZMod 5)⟦X⟧ := qExpEval (ZMod 5) (MvPolynomial.X 1 ^ 5 +
      MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 3)
    IsModPForm 5 f₅ ∧ modPFiltration 5 f₅ = 30 ∧ 5 ∣ modPFiltration 5 f₅ ∧
      thetaDeriv (ZMod 5) f₅ ≠ 0 ∧ modPFiltration 5 (thetaDeriv (ZMod 5) f₅) = 24 ∧
      modPFiltration 5 (thetaDeriv (ZMod 5) f₅) < modPFiltration 5 f₅ + 5 + 1 := by
  let _ : Invertible (2 : ZMod 5) := invertibleOfNonzero (by decide)
  let _ : Invertible (3 : ZMod 5) := invertibleOfNonzero (by decide)
  let P₅ : MvPolynomial (Fin 2) (ZMod 5) :=
    MvPolynomial.X 1 ^ 5 + MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 3
  let Q₅ : MvPolynomial (Fin 2) (ZMod 5) :=
    (4 : ZMod 5) • MvPolynomial.X 1 ^ 4 + MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2
  have hP₅ : IsWeightedHomogeneous modWeight P₅ 30 :=
    (iwh_X1 (R := ZMod 5) 5).add (isWeightedHomogeneous_X_pow_mul 3 3)
  have hQ₅ : IsWeightedHomogeneous modWeight Q₅ 24 :=
    (iwh_smul_X1 (4 : ZMod 5) 4).add (isWeightedHomogeneous_X_pow_mul 3 2)
  have hP₅ndvd : ¬ hasseInvariantSplitFive.hassePoly ∣ P₅ := by
    simpa [P₅, hasseInvariantSplitFive] using not_dvd_X_add (R := ZMod 5) (i := 0) (j := 1)
      (by decide) one_ne_zero (m := 5) (a' := 3) (b' := 3) (by simp)
  have hQ₅ndvd : ¬ hasseInvariantSplitFive.hassePoly ∣ Q₅ := not_dvd_X_add (R := ZMod 5) (i := 0)
    (j := 1) (by decide) (by decide) (m := 4) (a' := 3) (b' := 2) (by simp)
  have hθP₅ : serrePolyDeriv (ZMod 5) P₅ = MvPolynomial.X 0 ^ 2 * Q₅ := by
    have h5 : (5 : MvPolynomial (Fin 2) (ZMod 5)) = 0 := by
      simpa using mvPoly_ofNat_eq (p := 5) (a := 5) (b := 0) (by decide)
    simp only [P₅, Q₅, map_add, Derivation.leibniz, Derivation.leibniz_pow,
      serrePolyDeriv_X_zero, serrePolyDeriv_X_one, smul_eq_mul]
    rw [show (⅟(2 : ZMod 5)) = 3 by apply invOf_eq_right_inv; decide,
      show (⅟(3 : ZMod 5)) = 2 by apply invOf_eq_right_inv; decide,
      show -(2 : ZMod 5) = 3 by decide, show -(3 : ZMod 5) = 2 by decide]
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, Nat.reduceSub, map_ofNat]
    linear_combination (2 * MvPolynomial.X 1 ^ 4 * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4 +
      MvPolynomial.X 0 ^ 5 * MvPolynomial.X 1 ^ 2) * h5
  have hqθ : qExpEval (ZMod 5) Q₅ = thetaDeriv (ZMod 5) (qExpEval (ZMod 5) P₅) := by
    rw [thetaDeriv_qExpEval_of_isWeightedHomogeneous hP₅, show ((30 : ℕ) : ZMod 5) = 0 by decide,
      zero_mul, zero_smul, add_zero, hθP₅, map_mul, map_pow, qExpEval_X_zero,
      eisensteinFourQSeries_zmod5, one_pow, one_mul]
  exact strictDrop_of_lift hasseInvariantSplitFive hP₅ hQ₅ hP₅ndvd hQ₅ndvd (by decide)
    (by decide) hqθ
/-- Exact nonzero strict-drop witness at `p = 7`:
`f₇ = qExpEval (ZMod 7) (X₀⁷ + X₀⁴ X₁²)` has `w(f₇) = 28`, `7 ∣ 28`, `θ f₇ ≠ 0`, and
`w(θ f₇) = 24 < 28 + 7 + 1`. -/
theorem strictDropWitness_seven :
    let f₇ : (ZMod 7)⟦X⟧ := qExpEval (ZMod 7) (MvPolynomial.X 0 ^ 7 +
      MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2)
    IsModPForm 7 f₇ ∧ modPFiltration 7 f₇ = 28 ∧ 7 ∣ modPFiltration 7 f₇ ∧
      thetaDeriv (ZMod 7) f₇ ≠ 0 ∧ modPFiltration 7 (thetaDeriv (ZMod 7) f₇) = 24 ∧
      modPFiltration 7 (thetaDeriv (ZMod 7) f₇) < modPFiltration 7 f₇ + 7 + 1 := by
  let _ : Invertible (2 : ZMod 7) := invertibleOfNonzero (by decide)
  let _ : Invertible (3 : ZMod 7) := invertibleOfNonzero (by decide)
  let P₇ : MvPolynomial (Fin 2) (ZMod 7) :=
    MvPolynomial.X 0 ^ 7 + MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2
  let Q₇ : MvPolynomial (Fin 2) (ZMod 7) :=
    MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 + (6 : ZMod 7) • MvPolynomial.X 0 ^ 6
  have hP₇ : IsWeightedHomogeneous modWeight P₇ 28 :=
    (iwh_X0 (R := ZMod 7) 7).add (isWeightedHomogeneous_X_pow_mul 4 2)
  have hQ₇ : IsWeightedHomogeneous modWeight Q₇ 24 :=
    (isWeightedHomogeneous_X_pow_mul 3 2).add (iwh_smul_X0 (6 : ZMod 7) 6)
  have hP₇ndvd : ¬ hasseInvariantSplitSeven.hassePoly ∣ P₇ := by
    simpa [P₇, hasseInvariantSplitSeven] using not_dvd_X_add (R := ZMod 7) (i := 1) (j := 0)
      (by decide) one_ne_zero (m := 7) (a' := 4) (b' := 2) (by simp)
  have hQ₇ndvd : ¬ hasseInvariantSplitSeven.hassePoly ∣ Q₇ := by
    simpa [Q₇, add_comm, hasseInvariantSplitSeven] using not_dvd_X_add (R := ZMod 7) (i := 1)
      (j := 0) (by decide) (c := 6) (by decide) (m := 6) (a' := 3) (b' := 2) (by simp)
  have hθP₇ : serrePolyDeriv (ZMod 7) P₇ = MvPolynomial.X 1 * Q₇ := by
    have h7 : (7 : MvPolynomial (Fin 2) (ZMod 7)) = 0 := by
      simpa using mvPoly_ofNat_eq (p := 7) (a := 7) (b := 0) (by decide)
    simp only [P₇, Q₇, map_add, Derivation.leibniz, Derivation.leibniz_pow,
      serrePolyDeriv_X_zero, serrePolyDeriv_X_one, smul_eq_mul]
    rw [show (⅟(2 : ZMod 7)) = 4 by apply invOf_eq_right_inv; decide,
      show (⅟(3 : ZMod 7)) = 5 by apply invOf_eq_right_inv; decide,
      show -(5 : ZMod 7) = 2 by decide, show -(4 : ZMod 7) = 3 by decide]
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, Nat.reduceSub, pow_one, map_ofNat]
    linear_combination (2 * MvPolynomial.X 0 ^ 6 * MvPolynomial.X 1 +
      MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 3) * h7
  have hqθ : qExpEval (ZMod 7) Q₇ = thetaDeriv (ZMod 7) (qExpEval (ZMod 7) P₇) := by
    rw [thetaDeriv_qExpEval_of_isWeightedHomogeneous hP₇, show ((28 : ℕ) : ZMod 7) = 0 by decide,
      zero_mul, zero_smul, add_zero, hθP₇, map_mul, qExpEval_X_one, eisensteinSixQSeries_zmod7,
      one_mul]
  exact strictDrop_of_lift hasseInvariantSplitSeven hP₇ hQ₇ hP₇ndvd hQ₇ndvd (by decide)
    (by decide) hqθ

end ConcreteWitnesses

end PaperLib.PadicModularTheta
