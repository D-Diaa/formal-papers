/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.KudlaMillsonTheta
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.HarmonicMaassLift
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kudla–Millson Schwartz Forms, `dd^c` Thom-Form Equations, and Special-Cycle Currents

Building directly on `PaperLib.KudlaMillsonTheta` and `PaperLib.HarmonicMaassLift`, this module
develops Kudla–Millson Green potentials on signature `(d, 1)` Hermitian spaces, the exact radial
`dd^c` / Thom-form differential equations for both positive-norm special divisors and
negative-norm exact modes, the distributional Poincaré–Lelong Green current equation
`dd^c [g_x] + e^(-π m) δ_{Z(x)} = [φ_{KM}(x)]`, special-divisor current pairings and generating
series on unitary Shimura varieties, and the Bruinier–Funke harmonic Maass current bridge,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Definitions

* `PaperLib.KudlaMillsonCurrent.transverseParam` — `U(d, 1)`- and projectively invariant
  transverse distance parameter `R(x, z) = ‖⟨z, x⟩‖² / (-Q(z))` vanishing precisely along `Z(x)`.
* `PaperLib.KudlaMillsonCurrent.expInt1`, `PaperLib.KudlaMillsonCurrent.kmGreenKernel`,
  `PaperLib.KudlaMillsonCurrent.kmGreenPotential`,
  `PaperLib.KudlaMillsonCurrent.kmNegGreenKernel`,
  `PaperLib.KudlaMillsonCurrent.kmPrimitive1Form` — exponential integral `E₁(a) = Γ(0, a)`,
  Kudla–Millson Green potentials, and normal-slice primitives.
* `PaperLib.KudlaMillsonCurrent.ddcRadial`, `PaperLib.KudlaMillsonCurrent.ddcFlatRadial` — exact
  normal-disk Sturm–Liouville `dd^c` differential operators `(u (1 + u) f'(u))'` and `(u f'(u))'`.
* `PaperLib.KudlaMillsonCurrent.greenDdcCurrent`,
  `PaperLib.KudlaMillsonCurrent.cycleDeltaCurrent`,
  `PaperLib.KudlaMillsonCurrent.kmFormCurrent`,
  `PaperLib.KudlaMillsonCurrent.negGreenDdcCurrent`,
  `PaperLib.KudlaMillsonCurrent.negKmFormCurrent` — distributional pairings on normal fibers.
* `PaperLib.KudlaMillsonCurrent.specialDivisorGreenCurrent`,
  `PaperLib.KudlaMillsonCurrent.specialDivisorDeltaCurrent`,
  `PaperLib.KudlaMillsonCurrent.specialDivisorKmCurrent` — finite weighted special-divisor
  currents on unitary Shimura varieties.
* `PaperLib.KudlaMillsonCurrent.kmCurrentGenSeries`,
  `PaperLib.KudlaMillsonCurrent.kmDeltaGenSeries`,
  `PaperLib.KudlaMillsonCurrent.kmGreenGenSeries` — upper-half-plane current generating series.

## Main Results

* `PaperLib.KudlaMillsonCurrent.transverseParam_eq_zero_iff`,
  `PaperLib.KudlaMillsonCurrent.transverseParam_mulVec`,
  `PaperLib.KudlaMillsonCurrent.kmGreenPotential_mulVec` — special-divisor zero locus and
  `U(d, 1)`-equivariance of the Kudla Green potential.
* `PaperLib.KudlaMillsonCurrent.expInt1_le_inv_mul_exp`,
  `PaperLib.KudlaMillsonCurrent.expInt1_le_neg_log_add_one`,
  `PaperLib.KudlaMillsonCurrent.tendsto_mul_expInt1_zero` — exponential decay and logarithmic
  singularity asymptotics of `E₁(a)`.
* `PaperLib.KudlaMillsonCurrent.ddcRadial_kmGreenKernel` and
  `PaperLib.KudlaMillsonCurrent.ddcFlatRadial_kmNegGreenKernel` — exact pointwise `dd^c`
  Thom-form differential equations matching `KudlaMillsonTheta.kmNormalDensity` and
  `KudlaMillsonTheta.kmNegDensity`.
* `PaperLib.KudlaMillsonCurrent.poincareLelong_kmGreenCurrent` and
  `PaperLib.KudlaMillsonCurrent.kmFormCurrent_eq_cycleDeltaCurrent_of_closed` — exact
  distributional Poincaré–Lelong Green current equation
  `⟨[dd^c g_x], η⟩ + e^(-π m) ⟨δ_{Z(x)}, η⟩ = ⟨[φ_{KM}(x)], η⟩` and Poincaré duality on closed
  test forms.
* `PaperLib.KudlaMillsonCurrent.negKmFormCurrent_exact` and
  `PaperLib.KudlaMillsonCurrent.negKmFormCurrent_zero_of_closed` — global exactness and
  cohomological triviality for negative-norm modes.
* `PaperLib.KudlaMillsonCurrent.specialDivisor_greenCurrent_eq`,
  `PaperLib.KudlaMillsonCurrent.kmCurrentGenSeries_green_eq`, and
  `PaperLib.KudlaMillsonCurrent.harmonicMaass_specialDivisor_current_decomp` — special-divisor
  Green current equation, holomorphic generating series on closed test forms, and Bruinier–Funke
  harmonic Maass current decomposition.

## References

* S. S. Kudla and J. J. Millson, *The theta correspondence and harmonic forms. I*, Math. Ann.
  **274** (1986), no. 3, 353–378; *Intersection numbers of cycles on locally symmetric spaces and
  Fourier coefficients of holomorphic modular forms in several complex variables*, Publ. Math.
  IHÉS **71** (1990), 121–172.
* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646.
* J. H. Bruinier, *Borcherds Products on `O(2, l)` and Chern Classes of Heegner Divisors*,
  Lecture Notes in Mathematics **1780**, Springer, Berlin (2002).
* J. H. Bruinier and J. Funke, *On two geometric theta lifts*, Duke Math. J. **125** (2004),
  no. 1, 45–90.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.
-/

open Complex Filter Finset Matrix MeasureTheory Set Topology BigOperators
open PaperLib.KudlaMillsonTheta PaperLib.HarmonicMaassLift
open scoped ComplexConjugate Matrix Real

namespace PaperLib.KudlaMillsonCurrent

private lemma hasDerivAt_exp_neg_id (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) u := (hasDerivAt_id' u).fun_neg
  simpa using h1.exp

private lemma hasDerivAt_exp_neg_pi_lin (m u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-Real.pi * m * (1 + 2 * t)))
      (-2 * Real.pi * m * Real.exp (-Real.pi * m * (1 + 2 * u))) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -Real.pi * m * (1 + 2 * t)) (-2 * Real.pi * m) u := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t) 2 u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_add ((hasDerivAt_id' u).const_mul 2)
    convert hlin.const_mul (-Real.pi * m) using 1; ring
  convert h1.exp using 1; ring

public section

/-! ### Section 1: Signature `(d, 1)` Transverse Distance & Kudla–Millson Green Potentials -/

/-- Transverse special-divisor distance parameter `R(x, z) = ‖⟨z, x⟩‖² / (-Q(z))` on a signature
`(d, 1)` Hermitian space; vanishes precisely on the special divisor `Z(x) = {z | ⟨z, x⟩ = 0}`. -/
@[expose] noncomputable def transverseParam {d : ℕ} (x z : Fin (d + 1) → ℂ) : ℝ :=
  ‖sigInner z x‖ ^ 2 / (-sigQuad z)

/-- Exponential integral `E₁(a) = Γ(0, a) = ∫_{a}^{∞} t⁻¹ e^(-t) dt` for `a > 0`. -/
@[expose] noncomputable def expInt1 (a : ℝ) : ℝ :=
  upperIncGamma 0 a

/-- Kudla–Millson radial Green kernel `g_m(u) = e^(-π m) E₁(2 π m u)` along the normal disk
coordinate `u = ‖w‖² / (1 - ‖w‖²) ∈ (0, ∞)` for a positive-norm vector `Q(x) = m > 0`. -/
@[expose] noncomputable def kmGreenKernel (m u : ℝ) : ℝ :=
  Real.exp (-Real.pi * m) * expInt1 (2 * Real.pi * m * u)

/-- Global Kudla–Millson Green potential `g_{KM}(x, z) = e^(-π Q(x)) E₁(2 π R(x, z))` on the
signature `(d, 1)` Hermitian symmetric domain complement `D \ Z(x)`. -/
@[expose] noncomputable def kmGreenPotential {d : ℕ} (x z : Fin (d + 1) → ℂ) : ℝ :=
  Real.exp (-Real.pi * sigQuad x) * expInt1 (2 * Real.pi * transverseParam x z)

/-- Globally smooth radial Green potential `(2 π m)⁻¹ e^(-π m (1 + 2 u))` for a negative-norm
vector `Q(x) = -m < 0` (whose special cycle is empty). -/
@[expose] noncomputable def kmNegGreenKernel (m u : ℝ) : ℝ :=
  (2 * Real.pi * m)⁻¹ * Real.exp (-Real.pi * m * (1 + 2 * u))

/-- Normal-slice primitive 1-form density `-(1 + u) e^(-π m (1 + 2 u))` whose radial derivative
equals `kmNormalDensity m u`. -/
@[expose] noncomputable def kmPrimitive1Form (m u : ℝ) : ℝ :=
  -(1 + u) * Real.exp (-Real.pi * m * (1 + 2 * u))

/-- Exact radial `dd^c` operator `(dd^c_rad f)(u) = (d/du)(u (1 + u) f'(u))` on the Bergman
normal disk coordinate `u = ‖w‖² / (1 - ‖w‖²)`. -/
@[expose] noncomputable def ddcRadial (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  deriv (fun t : ℝ ↦ t * (1 + t) * deriv f t) u

/-- Flat radial `dd^c` operator `(d/du)(u f'(u))` matching negative-norm normal-disk pullbacks. -/
@[expose] noncomputable def ddcFlatRadial (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  deriv (fun t : ℝ ↦ t * deriv f t) u

/-- `transverseParam 0 z = 0` for every base vector `z`. -/
@[simp] theorem transverseParam_zero_left {d : ℕ} (z : Fin (d + 1) → ℂ) :
    transverseParam 0 z = 0 := by
  unfold transverseParam
  have h0 : sigInner z 0 = 0 := by simpa using sigInner_smul_right (0 : ℂ) z 0
  simp [h0]

/-- Non-negativity of `transverseParam x z` for every negative line `sigQuad z < 0`. -/
theorem transverseParam_nonneg {d : ℕ} {z : Fin (d + 1) → ℂ} (hz : sigQuad z < 0)
    (x : Fin (d + 1) → ℂ) :
    0 ≤ transverseParam x z :=
  div_nonneg (sq_nonneg _) (neg_nonneg.mpr hz.le)

/-- Special-divisor zero locus characterization: for `sigQuad z < 0`,
`transverseParam x z = 0 ↔ sigInner z x = 0`. -/
theorem transverseParam_eq_zero_iff {d : ℕ} {z : Fin (d + 1) → ℂ} (hz : sigQuad z < 0)
    (x : Fin (d + 1) → ℂ) :
    transverseParam x z = 0 ↔ sigInner z x = 0 := by
  unfold transverseParam
  have hneg : -sigQuad z ≠ 0 := (neg_pos.mpr hz).ne'
  rw [div_eq_zero_iff, or_iff_left hneg, sq_eq_zero_iff, norm_eq_zero]

/-- Projective invariance of `transverseParam` in `z`: `R(x, c • z) = R(x, z)` for `c ≠ 0`. -/
theorem transverseParam_smul_base {d : ℕ} {c : ℂ} (hc : c ≠ 0) (x z : Fin (d + 1) → ℂ) :
    transverseParam x (c • z) = transverseParam x z := by
  unfold transverseParam
  rw [sigInner_smul_left, sigQuad_smul, norm_mul, Complex.norm_conj, mul_pow]
  have hcn : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  rw [show -(‖c‖ ^ 2 * sigQuad z) = ‖c‖ ^ 2 * (-sigQuad z) by ring]
  exact mul_div_mul_left _ _ hcn

/-- `U(d, 1)`-equivariance of `transverseParam`: `R(g x, g z) = R(x, z)` for `g ∈ U(d, 1)`. -/
theorem transverseParam_mulVec {d : ℕ} {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsSigUnitary d g) (x z : Fin (d + 1) → ℂ) :
    transverseParam (g *ᵥ x) (g *ᵥ z) = transverseParam x z := by
  unfold transverseParam
  rw [sigInner_mulVec_of_isSigUnitary hg, sigQuad_mulVec_of_isSigUnitary hg]

/-- `U(1)`-invariance of `transverseParam` in `x`: `R(c • x, z) = R(x, z)` for `‖c‖ = 1`. -/
theorem transverseParam_unit_smul_vec {d : ℕ} {c : ℂ} (hc : ‖c‖ = 1) (x z : Fin (d + 1) → ℂ) :
    transverseParam (c • x) z = transverseParam x z := by
  unfold transverseParam
  rw [sigInner_smul_right, norm_mul, hc, one_mul]

/-- Majorant identity `sigMajorant z x = sigQuad x + 2 * transverseParam x z`
for `sigQuad z ≠ 0`. -/
theorem sigMajorant_eq_sigQuad_add_two_transverseParam {d : ℕ} {z : Fin (d + 1) → ℂ}
    (hz : sigQuad z ≠ 0) (x : Fin (d + 1) → ℂ) :
    sigMajorant z x = sigQuad x + 2 * transverseParam x z :=
  sigMajorant_eq hz x

/-- Projective invariance of `kmGreenPotential` in `z` for `c ≠ 0`. -/
theorem kmGreenPotential_smul_base {d : ℕ} {c : ℂ} (hc : c ≠ 0) (x z : Fin (d + 1) → ℂ) :
    kmGreenPotential x (c • z) = kmGreenPotential x z := by
  unfold kmGreenPotential; rw [transverseParam_smul_base hc]

/-- `U(d, 1)`-equivariance of `kmGreenPotential`: `g_{KM}(g x, g z) = g_{KM}(x, z)`. -/
theorem kmGreenPotential_mulVec {d : ℕ} {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsSigUnitary d g) (x z : Fin (d + 1) → ℂ) :
    kmGreenPotential (g *ᵥ x) (g *ᵥ z) = kmGreenPotential x z := by
  unfold kmGreenPotential
  rw [sigQuad_mulVec_of_isSigUnitary hg, transverseParam_mulVec hg]

/-- `U(1)`-invariance of `kmGreenPotential` in `x` for `‖c‖ = 1`. -/
theorem kmGreenPotential_unit_smul_vec {d : ℕ} {c : ℂ} (hc : ‖c‖ = 1) (x z : Fin (d + 1) → ℂ) :
    kmGreenPotential (c • x) z = kmGreenPotential x z := by
  unfold kmGreenPotential
  rw [sigQuad_smul, hc, one_pow, one_mul, transverseParam_unit_smul_vec hc]

/-- Strict positivity `0 < expInt1 a` for all `a > 0`. -/
theorem expInt1_pos {a : ℝ} (ha : 0 < a) : 0 < expInt1 a :=
  upperIncGamma_pos 0 ha

/-- Exact derivative `(d/da) E₁(a) = -a⁻¹ e^(-a)` for `a > 0`. -/
theorem hasDerivAt_expInt1 {a : ℝ} (ha : 0 < a) :
    HasDerivAt expInt1 (-(a⁻¹ * Real.exp (-a))) a := by
  change HasDerivAt (upperIncGamma 0) (-(a⁻¹ * Real.exp (-a))) a
  simpa [Real.rpow_neg_one] using hasDerivAt_upperIncGamma 0 ha

private lemma integral_exp_neg_Ioi (a : ℝ) :
    ∫ t in Set.Ioi a, Real.exp (-t) = Real.exp (-a) := by
  let F : ℝ → ℝ := fun t ↦ -Real.exp (-t)
  have hF_cont : ContinuousWithinAt F (Set.Ici a) a :=
    (by fun_prop : Continuous F).continuousWithinAt
  have hF_deriv : ∀ t ∈ Set.Ioi a, HasDerivAt F (Real.exp (-t)) t := fun t _ ↦ by
    simpa [F] using (hasDerivAt_exp_neg_id t).fun_neg
  have hF_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi a) := by
    have h := integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) a
    simpa using h
  have hF_top : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa [F] using h1.neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv hF_int hF_top
  simpa [F] using hftc

/-- Exponential-decay upper bound `E₁(a) ≤ a⁻¹ e^(-a)` for all `a > 0`. -/
theorem expInt1_le_inv_mul_exp {a : ℝ} (ha : 0 < a) :
    expInt1 a ≤ a⁻¹ * Real.exp (-a) := by
  rw [expInt1, upperIncGamma_eq_integral]
  have hint1 := integrableOn_upperIncGamma_integrand 0 ha
  have hint2 : IntegrableOn (fun t : ℝ ↦ a⁻¹ * Real.exp (-t)) (Set.Ioi a) := by
    have h := integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) a
    exact (by simpa using h : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi a)).const_mul a⁻¹
  have hle : ∫ t in Set.Ioi a, t ^ ((0 : ℝ) - 1) * Real.exp (-t) ≤
      ∫ t in Set.Ioi a, a⁻¹ * Real.exp (-t) := by
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun t ht ↦ ?_
    have htpos : 0 < t := lt_trans ha ht
    rw [zero_sub, Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ htpos ha).mpr (Set.mem_Ioi.mp ht).le)
      (Real.exp_pos _).le
  rw [integral_const_mul, integral_exp_neg_Ioi] at hle
  exact hle

/-- Logarithmic upper bound `E₁(a) ≤ -log a + E₁(1)` for `0 < a ≤ 1`. -/
theorem expInt1_le_neg_log_add_one {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    expInt1 a ≤ -Real.log a + expInt1 1 := by
  have hint_a := integrableOn_upperIncGamma_integrand 0 ha
  have hsplit : Set.Ioi a = Set.Ioc a 1 ∪ Set.Ioi 1 := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun h ↦ if ht1 : t ≤ 1 then Or.inl ⟨h, ht1⟩ else Or.inr (lt_of_not_ge ht1),
      fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ lt_of_le_of_lt ha1 h2)⟩
  have hdisj : Disjoint (Set.Ioc a 1) (Set.Ioi 1) :=
    Set.disjoint_left.mpr fun t h1 h2 ↦ not_lt.mpr h1.2 h2
  have hIoc : IntegrableOn (fun t : ℝ ↦ t ^ ((0 : ℝ) - 1) * Real.exp (-t)) (Set.Ioc a 1) :=
    hint_a.mono_set fun t ht ↦ ht.1
  have hIoi : IntegrableOn (fun t : ℝ ↦ t ^ ((0 : ℝ) - 1) * Real.exp (-t)) (Set.Ioi 1) :=
    hint_a.mono_set fun t ht ↦ lt_of_le_of_lt ha1 ht
  have hdecomp : expInt1 a =
      (∫ t in Set.Ioc a 1, t ^ ((0 : ℝ) - 1) * Real.exp (-t)) + expInt1 1 := by
    rw [expInt1, expInt1, upperIncGamma_eq_integral, upperIncGamma_eq_integral,
      hsplit, setIntegral_union hdisj measurableSet_Ioi hIoc hIoi]
  have hinv_int : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioc a 1) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Icc a 1) := fun t ht ↦
      (continuousAt_inv₀ (lt_of_lt_of_le ha ht.1).ne').continuousWithinAt
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hle_ioc : ∫ t in Set.Ioc a 1, t ^ ((0 : ℝ) - 1) * Real.exp (-t) ≤
      ∫ t in Set.Ioc a 1, t⁻¹ := by
    refine setIntegral_mono_on hIoc hinv_int measurableSet_Ioc fun t ht ↦ ?_
    have htpos : 0 < t := lt_trans ha ht.1
    rw [zero_sub, Real.rpow_neg_one]
    have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    simpa using mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr htpos.le)
  have hlog : ∫ t in Set.Ioc a 1, t⁻¹ = -Real.log a := by
    rw [← intervalIntegral.integral_of_le ha1]
    have hderiv : ∀ t ∈ Set.uIcc a 1, HasDerivAt Real.log t⁻¹ t := fun t ht ↦ by
      rw [Set.uIcc_of_le ha1] at ht
      exact Real.hasDerivAt_log (lt_of_lt_of_le ha ht.1).ne'
    have hint_ivl : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume a 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha1).mpr hinv_int
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ivl, Real.log_one, zero_sub]
  rw [hdecomp]; rw [hlog] at hle_ioc; linarith

/-- Boundary vanishing `a * E₁(a) → 0` as `a → 0⁺`. -/
theorem tendsto_mul_expInt1_zero :
    Tendsto (fun a : ℝ ↦ a * expInt1 a) (𝓝[>] 0) (𝓝 0) := by
  have hupper : Tendsto (fun a : ℝ ↦ 2 * Real.sqrt a + a * expInt1 1) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun a : ℝ ↦ 2 * Real.sqrt a + a * expInt1 1) := by fun_prop
    have ht : Tendsto (fun a : ℝ ↦ 2 * Real.sqrt a + a * expInt1 1) (𝓝[>] 0)
        (𝓝 (2 * Real.sqrt 0 + 0 * expInt1 1)) :=
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa using ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · refine eventually_nhdsWithin_of_forall fun a ha ↦ ?_
    exact mul_nonneg (Set.mem_Ioi.mp ha).le (expInt1_pos ha).le
  · have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT zero_lt_one
    refine Filter.eventually_of_mem hmem fun a ha ↦ ?_
    have ha0 : 0 < a := ha.1
    have ha1 : a ≤ 1 := ha.2.le
    have h1 := expInt1_le_neg_log_add_one ha0 ha1
    have hsq : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
    have hlog_bound : -Real.log a ≤ 2 * (Real.sqrt a)⁻¹ := by
      have hsq_eq : a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt ha0.le).symm
      have hlog1 : Real.log (Real.sqrt a)⁻¹ ≤ (Real.sqrt a)⁻¹ :=
        le_trans (Real.log_le_sub_one_of_pos (inv_pos.mpr hsq)) (by linarith)
      have hlog2 : -Real.log a = 2 * Real.log (Real.sqrt a)⁻¹ := by
        rw [Real.log_inv]
        conv_lhs => rw [hsq_eq, Real.log_mul hsq.ne' hsq.ne']
        ring
      linarith
    have hmul1 : a * expInt1 a ≤ a * (-Real.log a) + a * expInt1 1 := by
      have := mul_le_mul_of_nonneg_left h1 ha0.le
      linarith
    have hmul2 : a * (-Real.log a) ≤ 2 * Real.sqrt a := by
      have h3 := mul_le_mul_of_nonneg_left hlog_bound ha0.le
      have h4 : a * (2 * (Real.sqrt a)⁻¹) = 2 * Real.sqrt a := by
        calc a * (2 * (Real.sqrt a)⁻¹)
            = (Real.sqrt a * Real.sqrt a) * (2 * (Real.sqrt a)⁻¹) := by
              rw [Real.mul_self_sqrt ha0.le]
          _ = 2 * Real.sqrt a := by field_simp [hsq.ne']
      linarith
    linarith

/-! ### Section 2: Exact `dd^c` Thom-Form Equations, Closedness, and Green Current Equation -/

/-- Exact first derivative of `kmGreenKernel m` on `(0, ∞)` for `m > 0`. -/
theorem hasDerivAt_kmGreenKernel {m : ℝ} (hm : 0 < m) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (kmGreenKernel m) (-(u⁻¹ * Real.exp (-Real.pi * m * (1 + 2 * u)))) u := by
  have h2pm : 0 < 2 * Real.pi * m := mul_pos (mul_pos (by norm_num) Real.pi_pos) hm
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * m * t) (2 * Real.pi * m) u := by
    simpa using (hasDerivAt_id' u).const_mul (2 * Real.pi * m)
  have hcomp : HasDerivAt (fun t : ℝ ↦ expInt1 (2 * Real.pi * m * t))
      (-((2 * Real.pi * m * u)⁻¹ * Real.exp (-(2 * Real.pi * m * u))) * (2 * Real.pi * m)) u :=
    (hasDerivAt_expInt1 (mul_pos h2pm hu)).comp u hlin
  have hmul := hcomp.const_mul (Real.exp (-Real.pi * m))
  change HasDerivAt (fun y : ℝ ↦ Real.exp (-Real.pi * m) * expInt1 (2 * Real.pi * m * y)) _ u
  convert hmul using 1
  have hexp : Real.exp (-Real.pi * m * (1 + 2 * u)) =
      Real.exp (-Real.pi * m) * Real.exp (-(2 * Real.pi * m * u)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, mul_inv]
  field_simp [h2pm.ne', hu.ne']

/-- Positivity of `kmGreenKernel m u` for `m > 0` and `u > 0`. -/
theorem kmGreenKernel_pos {m u : ℝ} (hm : 0 < m) (hu : 0 < u) :
    0 < kmGreenKernel m u :=
  mul_pos (Real.exp_pos _)
    (expInt1_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hm) hu))

/-- Rapid exponential decay `kmGreenKernel m u ≤ (2 π m u)⁻¹ e^(-π m (1 + 2 u))` for `m, u > 0`. -/
theorem kmGreenKernel_le_inv_mul_exp {m u : ℝ} (hm : 0 < m) (hu : 0 < u) :
    kmGreenKernel m u ≤ (2 * Real.pi * m * u)⁻¹ * Real.exp (-Real.pi * m * (1 + 2 * u)) := by
  have h2pmu : 0 < 2 * Real.pi * m * u :=
    mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hm) hu
  have h1 := mul_le_mul_of_nonneg_left (expInt1_le_inv_mul_exp h2pmu)
    (Real.exp_pos (-Real.pi * m)).le
  have hexp : Real.exp (-Real.pi * m) *
        ((2 * Real.pi * m * u)⁻¹ * Real.exp (-(2 * Real.pi * m * u))) =
      (2 * Real.pi * m * u)⁻¹ * Real.exp (-Real.pi * m * (1 + 2 * u)) := by
    rw [show Real.exp (-Real.pi * m * (1 + 2 * u)) =
      Real.exp (-Real.pi * m) * Real.exp (-(2 * Real.pi * m * u)) by
      rw [← Real.exp_add]; congr 1; ring]
    ring
  rwa [hexp] at h1

/-- Boundary vanishing `u * kmGreenKernel m u → 0` as `u → 0⁺` for `m > 0`. -/
theorem tendsto_mul_kmGreenKernel_zero {m : ℝ} (hm : 0 < m) :
    Tendsto (fun u : ℝ ↦ u * kmGreenKernel m u) (𝓝[>] 0) (𝓝 0) := by
  have h2pm : 0 < 2 * Real.pi * m := mul_pos (mul_pos (by norm_num) Real.pi_pos) hm
  have hscale : Tendsto (fun u : ℝ ↦ 2 * Real.pi * m * u) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun u : ℝ ↦ 2 * Real.pi * m * u) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun u hu ↦ mul_pos h2pm hu
  have hcomp := tendsto_mul_expInt1_zero.comp hscale
  have hmul := hcomp.const_mul (Real.exp (-Real.pi * m) * (2 * Real.pi * m)⁻¹)
  rw [mul_zero] at hmul
  refine hmul.congr fun u ↦ ?_
  dsimp only [Function.comp_apply, kmGreenKernel]
  field_simp [h2pm.ne']

/-- Exact normal-slice primitive relation: `deriv (kmPrimitive1Form m) u = kmNormalDensity m u`,
establishing exactness of the Kudla–Millson form along normal disks away from `Z(x)`. -/
theorem hasDerivAt_kmPrimitive1Form (m u : ℝ) :
    HasDerivAt (kmPrimitive1Form m) (kmNormalDensity m u) u := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -(1 + t)) (-1) u := by
    simpa using ((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)).fun_neg
  have hprod := hlin.fun_mul (hasDerivAt_exp_neg_pi_lin m u)
  change HasDerivAt (fun t : ℝ ↦ -(1 + t) * Real.exp (-Real.pi * m * (1 + 2 * t))) _ u
  convert hprod using 1
  change (2 * Real.pi * m * (1 + u) - 1) * Real.exp (-Real.pi * m * (1 + 2 * u)) = _
  ring

/-- **Exact Pointwise `dd^c` / Thom-Form Equation** (Kudla–Millson 1990, Kudla 1997, Bruinier
2002): for every `m > 0` and `u > 0`, the Bergman radial `dd^c` operator maps the Kudla Green
kernel `kmGreenKernel m` identically to the Kudla–Millson normal-fiber density
`KudlaMillsonTheta.kmNormalDensity m u`. -/
theorem ddcRadial_kmGreenKernel {m : ℝ} (hm : 0 < m) {u : ℝ} (hu : 0 < u) :
    ddcRadial (kmGreenKernel m) u = kmNormalDensity m u := by
  have hloc : (fun t : ℝ ↦ t * (1 + t) * deriv (kmGreenKernel m) t) =ᶠ[𝓝 u]
      kmPrimitive1Form m := by
    refine Filter.eventually_of_mem (Ioi_mem_nhds hu) fun t ht ↦ ?_
    dsimp only
    rw [(hasDerivAt_kmGreenKernel hm ht).deriv]
    unfold kmPrimitive1Form
    field_simp [(Set.mem_Ioi.mp ht).ne']
  unfold ddcRadial
  rw [hloc.deriv_eq, (hasDerivAt_kmPrimitive1Form m u).deriv]

/-- **Exact Negative-Norm `dd^c` Equation**: for `m > 0` (representing negative norm
`Q(x) = -m < 0`) and `u > 0`, `ddcFlatRadial (kmNegGreenKernel m) u = kmNegDensity m u`. -/
theorem ddcFlatRadial_kmNegGreenKernel {m : ℝ} (hm : 0 < m) {u : ℝ} (hu : 0 < u) :
    ddcFlatRadial (kmNegGreenKernel m) u = kmNegDensity m u := by
  have h2pm : 0 < 2 * Real.pi * m := mul_pos (mul_pos (by norm_num) Real.pi_pos) hm
  have hd1 : ∀ t : ℝ,
      HasDerivAt (kmNegGreenKernel m) (-Real.exp (-Real.pi * m * (1 + 2 * t))) t := fun t ↦ by
    change HasDerivAt (fun r : ℝ ↦ (2 * Real.pi * m)⁻¹ * Real.exp (-Real.pi * m * (1 + 2 * r))) _ t
    convert (hasDerivAt_exp_neg_pi_lin m t).const_mul (2 * Real.pi * m)⁻¹ using 1
    field_simp [h2pm.ne']
  have hfn : (fun t : ℝ ↦ t * deriv (kmNegGreenKernel m) t) =
      fun t : ℝ ↦ -t * Real.exp (-Real.pi * m * (1 + 2 * t)) :=
    funext fun t ↦ by rw [(hd1 t).deriv]; ring
  have hd2 : HasDerivAt (fun t : ℝ ↦ -t * Real.exp (-Real.pi * m * (1 + 2 * t)))
      (kmNegDensity m u) u := by
    convert ((hasDerivAt_id' u).fun_neg).fun_mul (hasDerivAt_exp_neg_pi_lin m u) using 1
    change (2 * Real.pi * m * u - 1) * Real.exp (-Real.pi * m * (1 + 2 * u)) = _
    ring
  have _ := hu
  unfold ddcFlatRadial
  rw [hfn, hd2.deriv]

/-- Global Kudla–Millson Schwartz `(1, 1)`-form invariance and Hermitian-symmetry package on
signature `(d, 1)`: Hermitian symmetry, `U(d, 1)`-equivariance, projective invariance in `z`,
and `U(1)`-invariance in `x`. -/
theorem kmForm_invariance_package {d : ℕ} {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsSigUnitary d g) {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : ‖c₂‖ = 1)
    (x z u v : Fin (d + 1) → ℂ) :
    conj (kmForm x z u v) = kmForm x z v u ∧
      kmForm (g *ᵥ x) (g *ᵥ z) (g *ᵥ u) (g *ᵥ v) = kmForm x z u v ∧
      kmForm x (c₁ • z) u v = kmForm x z u v ∧
      kmForm (c₂ • x) z u v = kmForm x z u v :=
  ⟨kmForm_conj_symm x z u v, kmForm_mulVec hg x z u v,
    kmForm_smul_base hc₁ x z u v, kmForm_unit_smul_vec hc₂ x z u v⟩

/-- Distributional pairing `⟨[dd^c g_m], η⟩ = ∫_{0}^{∞} g_m(u) (dd^c_rad η)(u) du`. -/
@[expose] noncomputable def greenDdcCurrent (m : ℝ) (η : ℝ → ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), kmGreenKernel m u * ddcRadial η u

/-- Cycle delta current pairing `e^(-π m) ⟨δ_{Z(x)}, η⟩ = e^(-π m) η(0)`. -/
@[expose] noncomputable def cycleDeltaCurrent (m : ℝ) (η : ℝ → ℝ) : ℝ :=
  Real.exp (-Real.pi * m) * η 0

/-- Kudla–Millson `(1, 1)`-form current pairing
`⟨[φ_{KM}(x)], η⟩ = ∫_{0}^{∞} kmNormalDensity m u * η(u) du`. -/
@[expose] noncomputable def kmFormCurrent (m : ℝ) (η : ℝ → ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), kmNormalDensity m u * η u

/-- Negative-norm exact Green current pairing `∫_{0}^{∞} g_m^-(u) (dd^c_flat η)(u) du`. -/
@[expose] noncomputable def negGreenDdcCurrent (m : ℝ) (η : ℝ → ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), kmNegGreenKernel m u * ddcFlatRadial η u

/-- Negative-norm Kudla–Millson form current pairing `∫_{0}^{∞} kmNegDensity m u * η(u) du`. -/
@[expose] noncomputable def negKmFormCurrent (m : ℝ) (η : ℝ → ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), kmNegDensity m u * η u

/-- `greenDdcCurrent m` vanishes on the zero test function. -/
@[simp] theorem greenDdcCurrent_zero (m : ℝ) : greenDdcCurrent m (fun _ ↦ 0) = 0 := by
  simp [greenDdcCurrent, ddcRadial]

/-- `cycleDeltaCurrent m` vanishes on the zero test function. -/
@[simp] theorem cycleDeltaCurrent_zero (m : ℝ) : cycleDeltaCurrent m (fun _ ↦ 0) = 0 := by
  simp [cycleDeltaCurrent]

/-- `kmFormCurrent m` vanishes on the zero test function. -/
@[simp] theorem kmFormCurrent_zero (m : ℝ) : kmFormCurrent m (fun _ ↦ 0) = 0 := by
  simp [kmFormCurrent]

/-- **Poincaré–Lelong Green Current Equation** (Kudla–Millson 1990, Kudla 1997, Bruinier 2002,
BHKRY 2020): for every `m > 0` and every `C²` test function `η : ℝ → ℝ` continuous at `0⁺` with
bounded/finite derivative limit at `0⁺`, integrable current pairings, and vanishing boundary
Wronskian at `+∞`,
`greenDdcCurrent m η + cycleDeltaCurrent m η = kmFormCurrent m η`. -/
theorem poincareLelong_kmGreenCurrent {m : ℝ} (hm : 0 < m) {η : ℝ → ℝ}
    (hη_cont : Tendsto η (𝓝[>] 0) (𝓝 (η 0)))
    (hη_d : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt η (deriv η u) u)
    (hη_dd : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ t * (1 + t) * deriv η t) (ddcRadial η u) u)
    (hη'_lim : ∃ L : ℝ, Tendsto (deriv η) (𝓝[>] 0) (𝓝 L))
    (h1 : IntegrableOn (fun u : ℝ ↦ kmGreenKernel m u * ddcRadial η u) (Set.Ioi 0))
    (h2 : IntegrableOn (fun u : ℝ ↦ kmNormalDensity m u * η u) (Set.Ioi 0))
    (htop : Tendsto (fun u : ℝ ↦
        u * (1 + u) * (kmGreenKernel m u * deriv η u - deriv (kmGreenKernel m) u * η u))
      atTop (𝓝 0)) :
    greenDdcCurrent m η + cycleDeltaCurrent m η = kmFormCurrent m η := by
  let B : ℝ → ℝ := fun u ↦
    if u = 0 then Real.exp (-Real.pi * m) * η 0
    else u * (1 + u) * (kmGreenKernel m u * deriv η u - deriv (kmGreenKernel m) u * η u)
  have hIci : Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) := by
    ext t; simp [le_iff_eq_or_lt, eq_comm]
  have hB_zero : Tendsto (fun u : ℝ ↦
      u * (1 + u) * (kmGreenKernel m u * deriv η u - deriv (kmGreenKernel m) u * η u))
      (𝓝[>] 0) (𝓝 (Real.exp (-Real.pi * m) * η 0)) := by
    obtain ⟨L, hL⟩ := hη'_lim
    have ht1 : Tendsto (fun u : ℝ ↦ (1 + u) * (u * kmGreenKernel m u) * deriv η u)
        (𝓝[>] 0) (𝓝 0) := by
      have h1u : Tendsto (fun u : ℝ ↦ (1 : ℝ) + u) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous (fun u : ℝ ↦ (1 : ℝ) + u) := by fun_prop
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      have hprod := (h1u.mul (tendsto_mul_kmGreenKernel_zero hm)).mul hL
      simpa using hprod
    have ht2 : Tendsto (fun u : ℝ ↦ (1 + u) * Real.exp (-Real.pi * m * (1 + 2 * u)) * η u)
        (𝓝[>] 0) (𝓝 (Real.exp (-Real.pi * m) * η 0)) := by
      have hc : Continuous (fun u : ℝ ↦ (1 + u) * Real.exp (-Real.pi * m * (1 + 2 * u))) := by
        fun_prop
      have hfac : Tendsto (fun u : ℝ ↦ (1 + u) * Real.exp (-Real.pi * m * (1 + 2 * u)))
          (𝓝[>] 0) (𝓝 (Real.exp (-Real.pi * m))) := by
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      exact hfac.mul hη_cont
    have hsum : Tendsto (fun u : ℝ ↦
        (1 + u) * (u * kmGreenKernel m u) * deriv η u +
          (1 + u) * Real.exp (-Real.pi * m * (1 + 2 * u)) * η u)
        (𝓝[>] 0) (𝓝 (Real.exp (-Real.pi * m) * η 0)) := by
      simpa using ht1.add ht2
    refine hsum.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
    dsimp only
    rw [(hasDerivAt_kmGreenKernel hm hu).deriv]
    field_simp [(Set.mem_Ioi.mp hu).ne']; ring
  have hB_cont : ContinuousWithinAt B (Set.Ici 0) 0 := by
    rw [ContinuousWithinAt, show B 0 = Real.exp (-Real.pi * m) * η 0 by simp [B],
      hIci, nhdsWithin_insert]
    refine Tendsto.sup ?_ ?_
    · rw [tendsto_pure_left]; exact fun s hs ↦ by simpa [B] using mem_of_mem_nhds hs
    · exact hB_zero.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ by
        simp [B, (Set.mem_Ioi.mp hu).ne'])
  have hB_deriv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt B (kmGreenKernel m u * ddcRadial η u - kmNormalDensity m u * η u) u := by
    intro u hu
    have hloc : B =ᶠ[𝓝 u] fun t : ℝ ↦
        kmGreenKernel m t * (t * (1 + t) * deriv η t) - kmPrimitive1Form m t * η t := by
      refine Filter.eventually_of_mem (Ioi_mem_nhds hu) fun t ht ↦ ?_
      have htne : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
      simp only [B, htne, ↓reduceIte, kmPrimitive1Form]
      rw [(hasDerivAt_kmGreenKernel hm ht).deriv]
      field_simp [htne]
    have hd_part1 := (hasDerivAt_kmGreenKernel hm hu).fun_mul (hη_dd u hu)
    have hd_part2 := (hasDerivAt_kmPrimitive1Form m u).fun_mul (hη_d u hu)
    have hd_sub : HasDerivAt
        (fun t : ℝ ↦ kmGreenKernel m t * (t * (1 + t) * deriv η t) - kmPrimitive1Form m t * η t)
        (kmGreenKernel m u * ddcRadial η u - kmNormalDensity m u * η u) u := by
      convert hd_part1.fun_sub hd_part2 using 1
      unfold kmPrimitive1Form
      field_simp [(Set.mem_Ioi.mp hu).ne']; ring
    exact hd_sub.congr_of_eventuallyEq hloc
  have hB_top : Tendsto B atTop (𝓝 0) :=
    htop.congr' (Filter.eventually_atTop.mpr ⟨1, fun u hu ↦ by
      simp [B, (show u ≠ 0 by linarith)]⟩)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hB_cont hB_deriv (h1.sub h2) hB_top
  rw [integral_sub h1 h2] at hftc
  have hB0 : B 0 = Real.exp (-Real.pi * m) * η 0 := by simp [B]
  rw [hB0] at hftc
  unfold greenDdcCurrent cycleDeltaCurrent kmFormCurrent
  linarith

/-- **Poincaré Duality on Closed Test Forms**: if `ddcRadial η u = 0` on `(0, ∞)` (closed test
form), then `kmFormCurrent m η = cycleDeltaCurrent m η = e^(-π m) η(0)`. -/
theorem kmFormCurrent_eq_cycleDeltaCurrent_of_closed {m : ℝ} (hm : 0 < m) {η : ℝ → ℝ}
    (hclosed : ∀ u ∈ Set.Ioi (0 : ℝ), ddcRadial η u = 0)
    (hη_cont : Tendsto η (𝓝[>] 0) (𝓝 (η 0)))
    (hη_d : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt η (deriv η u) u)
    (hη_dd : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ t * (1 + t) * deriv η t) (ddcRadial η u) u)
    (hη'_lim : ∃ L : ℝ, Tendsto (deriv η) (𝓝[>] 0) (𝓝 L))
    (h2 : IntegrableOn (fun u : ℝ ↦ kmNormalDensity m u * η u) (Set.Ioi 0))
    (htop : Tendsto (fun u : ℝ ↦
        u * (1 + u) * (kmGreenKernel m u * deriv η u - deriv (kmGreenKernel m) u * η u))
      atTop (𝓝 0)) :
    kmFormCurrent m η = cycleDeltaCurrent m η := by
  have h1_zero : IntegrableOn (fun u : ℝ ↦ kmGreenKernel m u * ddcRadial η u) (Set.Ioi 0) := by
    refine (integrableOn_zero (s := Set.Ioi (0 : ℝ))).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
    dsimp only; rw [hclosed u hu, mul_zero]
  have hpl := poincareLelong_kmGreenCurrent hm hη_cont hη_d hη_dd hη'_lim h1_zero h2 htop
  have hg0 : greenDdcCurrent m η = 0 := by
    unfold greenDdcCurrent
    rw [setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by rw [hclosed u hu, mul_zero]]
    simp
  linarith

/-- **Global Exactness for Negative-Norm Modes**: for `m > 0` (`Q(x) = -m < 0`, empty special
cycle), the smooth potential `kmNegGreenKernel m` yields ZERO delta term:
`negGreenDdcCurrent m η = negKmFormCurrent m η`. -/
theorem negKmFormCurrent_exact {m : ℝ} (hm : 0 < m) {η : ℝ → ℝ}
    (hη_d : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt η (deriv η u) u)
    (hη_dd : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ ↦ t * deriv η t) (ddcFlatRadial η u) u)
    (hzero : Tendsto (fun u : ℝ ↦
        u * (kmNegGreenKernel m u * deriv η u - deriv (kmNegGreenKernel m) u * η u))
      (𝓝[>] 0) (𝓝 0))
    (htop : Tendsto (fun u : ℝ ↦
        u * (kmNegGreenKernel m u * deriv η u - deriv (kmNegGreenKernel m) u * η u))
      atTop (𝓝 0))
    (h1 : IntegrableOn (fun u : ℝ ↦ kmNegGreenKernel m u * ddcFlatRadial η u) (Set.Ioi 0))
    (h2 : IntegrableOn (fun u : ℝ ↦ kmNegDensity m u * η u) (Set.Ioi 0)) :
    negGreenDdcCurrent m η = negKmFormCurrent m η := by
  have h2pm : 0 < 2 * Real.pi * m := mul_pos (mul_pos (by norm_num) Real.pi_pos) hm
  have hd_neg : ∀ t : ℝ,
      HasDerivAt (kmNegGreenKernel m) (-Real.exp (-Real.pi * m * (1 + 2 * t))) t := fun t ↦ by
    change HasDerivAt (fun r : ℝ ↦ (2 * Real.pi * m)⁻¹ * Real.exp (-Real.pi * m * (1 + 2 * r))) _ t
    convert (hasDerivAt_exp_neg_pi_lin m t).const_mul (2 * Real.pi * m)⁻¹ using 1
    field_simp [h2pm.ne']
  let B : ℝ → ℝ := fun u ↦
    if u = 0 then 0
    else u * (kmNegGreenKernel m u * deriv η u - deriv (kmNegGreenKernel m) u * η u)
  have hIci : Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) := by
    ext t; simp [le_iff_eq_or_lt, eq_comm]
  have hB_cont : ContinuousWithinAt B (Set.Ici 0) 0 := by
    rw [ContinuousWithinAt, show B 0 = 0 by simp [B], hIci, nhdsWithin_insert]
    refine Tendsto.sup ?_ ?_
    · rw [tendsto_pure_left]; exact fun s hs ↦ by simpa [B] using mem_of_mem_nhds hs
    · exact hzero.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ by
        simp [B, (Set.mem_Ioi.mp hu).ne'])
  have hB_deriv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt B (kmNegGreenKernel m u * ddcFlatRadial η u - kmNegDensity m u * η u) u := by
    intro u hu
    have hloc : B =ᶠ[𝓝 u] fun t : ℝ ↦
        kmNegGreenKernel m t * (t * deriv η t) -
          (-t * Real.exp (-Real.pi * m * (1 + 2 * t))) * η t := by
      refine Filter.eventually_of_mem (Ioi_mem_nhds hu) fun t ht ↦ ?_
      simp only [B, (Set.mem_Ioi.mp ht).ne', ↓reduceIte]
      rw [(hd_neg t).deriv]; ring
    have hd_prim : HasDerivAt (fun t : ℝ ↦ -t * Real.exp (-Real.pi * m * (1 + 2 * t)))
        (kmNegDensity m u) u := by
      convert ((hasDerivAt_id' u).fun_neg).fun_mul (hasDerivAt_exp_neg_pi_lin m u) using 1
      change (2 * Real.pi * m * u - 1) * Real.exp (-Real.pi * m * (1 + 2 * u)) = _
      ring
    have hd1 := (hd_neg u).fun_mul (hη_dd u hu)
    have hd2 := hd_prim.fun_mul (hη_d u hu)
    have hd_sub : HasDerivAt
        (fun t : ℝ ↦ kmNegGreenKernel m t * (t * deriv η t) -
          (-t * Real.exp (-Real.pi * m * (1 + 2 * t))) * η t)
        (kmNegGreenKernel m u * ddcFlatRadial η u - kmNegDensity m u * η u) u := by
      convert hd1.fun_sub hd2 using 1; ring
    exact hd_sub.congr_of_eventuallyEq hloc
  have hB_top : Tendsto B atTop (𝓝 0) :=
    htop.congr' (Filter.eventually_atTop.mpr ⟨1, fun u hu ↦ by
      simp [B, (show u ≠ 0 by linarith)]⟩)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hB_cont hB_deriv (h1.sub h2) hB_top
  rw [integral_sub h1 h2] at hftc
  have hB0 : B 0 = 0 := by simp [B]
  rw [hB0, sub_self] at hftc
  unfold negGreenDdcCurrent negKmFormCurrent
  linarith

/-- Cohomological vanishing of negative-norm Kudla–Millson currents on closed test forms. -/
theorem negKmFormCurrent_zero_of_closed {m : ℝ} (hm : 0 < m) {η : ℝ → ℝ}
    (hclosed : ∀ u ∈ Set.Ioi (0 : ℝ), ddcFlatRadial η u = 0)
    (hη_d : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt η (deriv η u) u)
    (hη_dd : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ ↦ t * deriv η t) (ddcFlatRadial η u) u)
    (hzero : Tendsto (fun u : ℝ ↦
        u * (kmNegGreenKernel m u * deriv η u - deriv (kmNegGreenKernel m) u * η u))
      (𝓝[>] 0) (𝓝 0))
    (htop : Tendsto (fun u : ℝ ↦
        u * (kmNegGreenKernel m u * deriv η u - deriv (kmNegGreenKernel m) u * η u))
      atTop (𝓝 0))
    (h2 : IntegrableOn (fun u : ℝ ↦ kmNegDensity m u * η u) (Set.Ioi 0)) :
    negKmFormCurrent m η = 0 := by
  have h1_zero : IntegrableOn
      (fun u : ℝ ↦ kmNegGreenKernel m u * ddcFlatRadial η u) (Set.Ioi 0) := by
    refine (integrableOn_zero (s := Set.Ioi (0 : ℝ))).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
    dsimp only; rw [hclosed u hu, mul_zero]
  rw [← negKmFormCurrent_exact hm hη_d hη_dd hzero htop h1_zero h2]
  unfold negGreenDdcCurrent
  rw [setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by rw [hclosed u hu, mul_zero]]
  simp

/-! ### Section 3: Special-Cycle Currents, Generating Series, and Bruinier–Funke Bridge -/

/-- Weighted special-divisor Green current pairing `∑_{i ∈ I} c_i ⟨[dd^c g_{m_i}], η⟩`. -/
@[expose] noncomputable def specialDivisorGreenCurrent {ι : Type*} (I : Finset ι)
    (c m : ι → ℝ) (η : ℝ → ℝ) : ℝ :=
  ∑ i ∈ I, c i * greenDdcCurrent (m i) η

/-- Weighted special-divisor delta current pairing `∑_{i ∈ I} c_i e^(-π m_i) η(0)`. -/
@[expose] noncomputable def specialDivisorDeltaCurrent {ι : Type*} (I : Finset ι)
    (c m : ι → ℝ) (η : ℝ → ℝ) : ℝ :=
  ∑ i ∈ I, c i * cycleDeltaCurrent (m i) η

/-- Weighted special-divisor Kudla–Millson form current pairing
`∑_{i ∈ I} c_i ⟨[φ_{KM}(m_i)], η⟩`. -/
@[expose] noncomputable def specialDivisorKmCurrent {ι : Type*} (I : Finset ι)
    (c m : ι → ℝ) (η : ℝ → ℝ) : ℝ :=
  ∑ i ∈ I, c i * kmFormCurrent (m i) η

/-- Upper-half-plane generating series of Kudla–Millson form currents at `τ = u + i y` (`y > 0`). -/
@[expose] noncomputable def kmCurrentGenSeries {ι : Type*} (I : Finset ι)
    (c m : ι → ℝ) (u y : ℝ) (η : ℝ → ℝ) : ℂ :=
  ∑ i ∈ I, (c i : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I * (u : ℂ) * (m i : ℂ)) *
    (kmFormCurrent (y * m i) η : ℂ)

/-- Upper-half-plane holomorphic generating series of special-cycle delta currents
`∑_{i ∈ I} c_i q^(m_i / 2) η(0)` at `τ = u + i y`. -/
@[expose] noncomputable def kmDeltaGenSeries {ι : Type*} (I : Finset ι)
    (c m : ι → ℝ) (u y : ℝ) (η : ℝ → ℝ) : ℂ :=
  ∑ i ∈ I, (c i : ℂ) *
    Complex.exp ((Real.pi : ℂ) * Complex.I * ((u : ℂ) + Complex.I * (y : ℂ)) * (m i : ℂ)) *
    (η 0 : ℂ)

/-- Upper-half-plane generating series of exact `dd^c` Green currents at `τ = u + i y`. -/
@[expose] noncomputable def kmGreenGenSeries {ι : Type*} (I : Finset ι)
    (c m : ι → ℝ) (u y : ℝ) (η : ℝ → ℝ) : ℂ :=
  ∑ i ∈ I, (c i : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I * (u : ℂ) * (m i : ℂ)) *
    (greenDdcCurrent (y * m i) η : ℂ)

/-- `specialDivisorGreenCurrent` on the empty index set vanishes. -/
@[simp] theorem specialDivisorGreenCurrent_empty {ι : Type*} (c m : ι → ℝ) (η : ℝ → ℝ) :
    specialDivisorGreenCurrent (∅ : Finset ι) c m η = 0 := by
  simp [specialDivisorGreenCurrent]

/-- `specialDivisorDeltaCurrent` on the empty index set vanishes. -/
@[simp] theorem specialDivisorDeltaCurrent_empty {ι : Type*} (c m : ι → ℝ) (η : ℝ → ℝ) :
    specialDivisorDeltaCurrent (∅ : Finset ι) c m η = 0 := by
  simp [specialDivisorDeltaCurrent]

/-- `specialDivisorKmCurrent` on the empty index set vanishes. -/
@[simp] theorem specialDivisorKmCurrent_empty {ι : Type*} (c m : ι → ℝ) (η : ℝ → ℝ) :
    specialDivisorKmCurrent (∅ : Finset ι) c m η = 0 := by
  simp [specialDivisorKmCurrent]

/-- `kmCurrentGenSeries` on the empty index set vanishes. -/
@[simp] theorem kmCurrentGenSeries_empty {ι : Type*} (c m : ι → ℝ) (u y : ℝ) (η : ℝ → ℝ) :
    kmCurrentGenSeries (∅ : Finset ι) c m u y η = 0 := by
  simp [kmCurrentGenSeries]

/-- `kmDeltaGenSeries` on the empty index set vanishes. -/
@[simp] theorem kmDeltaGenSeries_empty {ι : Type*} (c m : ι → ℝ) (u y : ℝ) (η : ℝ → ℝ) :
    kmDeltaGenSeries (∅ : Finset ι) c m u y η = 0 := by
  simp [kmDeltaGenSeries]

/-- `kmGreenGenSeries` on the empty index set vanishes. -/
@[simp] theorem kmGreenGenSeries_empty {ι : Type*} (c m : ι → ℝ) (u y : ℝ) (η : ℝ → ℝ) :
    kmGreenGenSeries (∅ : Finset ι) c m u y η = 0 := by
  simp [kmGreenGenSeries]

/-- Additivity of `specialDivisorKmCurrent` in divisor weights `c`. -/
theorem specialDivisorKmCurrent_add {ι : Type*} (I : Finset ι) (c₁ c₂ m : ι → ℝ) (η : ℝ → ℝ) :
    specialDivisorKmCurrent I (fun i ↦ c₁ i + c₂ i) m η =
      specialDivisorKmCurrent I c₁ m η + specialDivisorKmCurrent I c₂ m η := by
  unfold specialDivisorKmCurrent; simp only [add_mul, Finset.sum_add_distrib]

/-- **Special-Divisor Green Current Equation**: for any finite weighted special divisor
`Z = ∑_{i ∈ I} c_i Z(x_i)` whose components satisfy the Poincaré–Lelong Green current equation,
`specialDivisorGreenCurrent I c m η + specialDivisorDeltaCurrent I c m η =
specialDivisorKmCurrent I c m η`. -/
theorem specialDivisor_greenCurrent_eq {ι : Type*} (I : Finset ι) (c m : ι → ℝ) (η : ℝ → ℝ)
    (hpl : ∀ i ∈ I, greenDdcCurrent (m i) η + cycleDeltaCurrent (m i) η = kmFormCurrent (m i) η) :
    specialDivisorGreenCurrent I c m η + specialDivisorDeltaCurrent I c m η =
      specialDivisorKmCurrent I c m η := by
  unfold specialDivisorGreenCurrent specialDivisorDeltaCurrent specialDivisorKmCurrent
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← mul_add, hpl i hi]

/-- **Cohomology-Class Pairing for Weighted Special Divisors**: on closed test functions
(`greenDdcCurrent = 0`), the Kudla–Millson form current equals the special-divisor delta current. -/
theorem specialDivisor_cohomology_pairing {ι : Type*} (I : Finset ι) (c m : ι → ℝ) (η : ℝ → ℝ)
    (hpl : ∀ i ∈ I, greenDdcCurrent (m i) η + cycleDeltaCurrent (m i) η = kmFormCurrent (m i) η)
    (hclosed : ∀ i ∈ I, greenDdcCurrent (m i) η = 0) :
    specialDivisorKmCurrent I c m η = specialDivisorDeltaCurrent I c m η := by
  have heq := specialDivisor_greenCurrent_eq I c m η hpl
  have h0 : specialDivisorGreenCurrent I c m η = 0 := by
    unfold specialDivisorGreenCurrent
    exact Finset.sum_eq_zero fun i hi ↦ by rw [hclosed i hi, mul_zero]
  linarith

/-- **Upper-Half-Plane Generating-Series Green Current Equation**: at every `τ = u + i y`
(`y > 0`), the generating series of Kudla–Millson currents splits into the holomorphic cycle
generating series `kmDeltaGenSeries` plus the exact `dd^c` Green current series
`kmGreenGenSeries`. -/
theorem kmCurrentGenSeries_green_eq {ι : Type*} (I : Finset ι) (c m : ι → ℝ) (u y : ℝ) (η : ℝ → ℝ)
    (hpl : ∀ i ∈ I,
      greenDdcCurrent (y * m i) η + cycleDeltaCurrent (y * m i) η = kmFormCurrent (y * m i) η) :
    kmGreenGenSeries I c m u y η + kmDeltaGenSeries I c m u y η =
      kmCurrentGenSeries I c m u y η := by
  unfold kmGreenGenSeries kmDeltaGenSeries kmCurrentGenSeries
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hterm : (kmFormCurrent (y * m i) η : ℂ) =
      (greenDdcCurrent (y * m i) η : ℂ) + (cycleDeltaCurrent (y * m i) η : ℂ) := by
    rw [← Complex.ofReal_add, hpl i hi]
  have hexp :
      Complex.exp ((Real.pi : ℂ) * Complex.I * ((u : ℂ) + Complex.I * (y : ℂ)) * (m i : ℂ)) =
      Complex.exp ((Real.pi : ℂ) * Complex.I * (u : ℂ) * (m i : ℂ)) *
        ((Real.exp (-Real.pi * (y * m i)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast
    linear_combination (Real.pi : ℂ) * (y : ℂ) * (m i : ℂ) * Complex.I_sq
  rw [hterm, hexp]
  unfold cycleDeltaCurrent
  push_cast; ring

/-- On closed test forms (`greenDdcCurrent (y * m i) η = 0`), the Kudla–Millson current
generating series reduces identically to the holomorphic cycle generating series
`kmDeltaGenSeries`. -/
theorem kmCurrentGenSeries_holomorphic_on_closed {ι : Type*} (I : Finset ι) (c m : ι → ℝ)
    (u y : ℝ) (η : ℝ → ℝ)
    (hpl : ∀ i ∈ I,
      greenDdcCurrent (y * m i) η + cycleDeltaCurrent (y * m i) η = kmFormCurrent (y * m i) η)
    (hclosed : ∀ i ∈ I, greenDdcCurrent (y * m i) η = 0) :
    kmCurrentGenSeries I c m u y η = kmDeltaGenSeries I c m u y η := by
  have heq := kmCurrentGenSeries_green_eq I c m u y η hpl
  have h0 : kmGreenGenSeries I c m u y η = 0 := by
    unfold kmGreenGenSeries
    exact Finset.sum_eq_zero fun i hi ↦ by rw [hclosed i hi, Complex.ofReal_zero, mul_zero]
  rw [h0, zero_add] at heq
  exact heq.symm

/-- **Bruinier–Funke Harmonic Maass Theta-Current Bridge**: pairing a harmonic weak Maass form's
principal part `(S, cPlus)` via `HarmonicMaassLift.bfPairing` against special-cycle Kudla–Millson
currents decomposes into the exact `dd^c` Green current pairing plus the special-divisor delta
pairing. -/
theorem harmonicMaass_specialDivisor_current_decomp (S : Finset ℤ) (cPlus : ℤ → ℂ) (η : ℝ → ℝ)
    (hpl : ∀ n ∈ S,
      greenDdcCurrent ((-n : ℤ) : ℝ) η + cycleDeltaCurrent ((-n : ℤ) : ℝ) η =
        kmFormCurrent ((-n : ℤ) : ℝ) η) :
    bfPairing S (fun m ↦ (greenDdcCurrent (m : ℝ) η : ℂ)) cPlus +
      bfPairing S (fun m ↦ (cycleDeltaCurrent (m : ℝ) η : ℂ)) cPlus =
      bfPairing S (fun m ↦ (kmFormCurrent (m : ℝ) η : ℂ)) cPlus := by
  rw [bfPairing_eq_sum, bfPairing_eq_sum, bfPairing_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [← mul_add, ← Complex.ofReal_add, hpl n hn]

/-! ### Section 4: Private Closed Non-Vacuity Witness -/

/-- Closed `0`-binder non-vacuity witness on signature `(2, 1)` verifying:
1. transverse distance `transverseParam` vanishes on `Z(x)` and equals `1/3` off `Z(x)`,
2. exact pointwise `dd^c` equations for both `kmGreenKernel 1` and `kmNegGreenKernel 1`, and
3. the full distributional Poincaré–Lelong Green current equation `poincareLelong_kmGreenCurrent`
   on the concrete non-constant test function `η(u) = exp(-u)`. -/
private theorem kudlaMillsonCurrent_witness :
    transverseParam (d := 2) ![(1 : ℂ), 0, 0] ![(0 : ℂ), 0, 1] = 0 ∧
      transverseParam (d := 2) ![(1 : ℂ), 0, 0] ![(1 / 2 : ℂ), 0, 1] = 1 / 3 ∧
      ddcRadial (kmGreenKernel 1) 1 = kmNormalDensity 1 1 ∧
      ddcFlatRadial (kmNegGreenKernel 1) 1 = kmNegDensity 1 1 ∧
      greenDdcCurrent 1 (fun u : ℝ ↦ Real.exp (-u)) +
        cycleDeltaCurrent 1 (fun u : ℝ ↦ Real.exp (-u)) =
        kmFormCurrent 1 (fun u : ℝ ↦ Real.exp (-u)) := by
  have hz0 : transverseParam (d := 2) ![(1 : ℂ), 0, 0] ![(0 : ℂ), 0, 1] = 0 := by
    unfold transverseParam
    have hin : sigInner (d := 2) ![(0 : ℂ), 0, 1] ![(1 : ℂ), 0, 0] = 0 := by
      change (∑ i : Fin 2, conj ((![(0 : ℂ), 0, 1]) i.castSucc) * (![(1 : ℂ), 0, 0]) i.castSucc) -
        conj ((![(0 : ℂ), 0, 1]) (Fin.last 2)) * (![(1 : ℂ), 0, 0]) (Fin.last 2) = 0
      simp [Fin.sum_univ_two]
    rw [hin]; simp
  have hz1 : transverseParam (d := 2) ![(1 : ℂ), 0, 0] ![(1 / 2 : ℂ), 0, 1] = 1 / 3 := by
    unfold transverseParam
    have hin : sigInner (d := 2) ![(1 / 2 : ℂ), 0, 1] ![(1 : ℂ), 0, 0] = 1 / 2 := by
      change (∑ i : Fin 2,
          conj ((![(1 / 2 : ℂ), 0, 1]) i.castSucc) * (![(1 : ℂ), 0, 0]) i.castSucc) -
        conj ((![(1 / 2 : ℂ), 0, 1]) (Fin.last 2)) * (![(1 : ℂ), 0, 0]) (Fin.last 2) = 1 / 2
      simp [Fin.sum_univ_two, map_ofNat]
    have hq : sigQuad (d := 2) ![(1 / 2 : ℂ), 0, 1] = -(3 / 4 : ℝ) := by
      change (∑ i : Fin 2, ‖(![(1 / 2 : ℂ), 0, 1]) i.castSucc‖ ^ 2) -
        ‖(![(1 / 2 : ℂ), 0, 1]) (Fin.last 2)‖ ^ 2 = -(3 / 4 : ℝ)
      simp [Fin.sum_univ_two]; norm_num
    rw [hin, hq]; norm_num
  have hddc_pos := ddcRadial_kmGreenKernel (m := 1) zero_lt_one (u := 1) zero_lt_one
  have hddc_neg := ddcFlatRadial_kmNegGreenKernel (m := 1) zero_lt_one (u := 1) zero_lt_one
  let η : ℝ → ℝ := fun u ↦ Real.exp (-u)
  have hη_cont : Tendsto η (𝓝[>] 0) (𝓝 (η 0)) :=
    ((by fun_prop : Continuous η).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hη_d1 : ∀ u : ℝ, HasDerivAt η (-Real.exp (-u)) u := fun u ↦ hasDerivAt_exp_neg_id u
  have hη_deriv_eq : deriv η = fun u ↦ -Real.exp (-u) := funext fun u ↦ (hη_d1 u).deriv
  have hη_d : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt η (deriv η u) u := fun u _ ↦ by
    rw [hη_deriv_eq]; exact hη_d1 u
  have hη_dd_fn : ∀ u : ℝ,
      HasDerivAt (fun t : ℝ ↦ t * (1 + t) * deriv η t)
        ((u ^ 2 - u - 1) * Real.exp (-u)) u := fun u ↦ by
    rw [hη_deriv_eq]
    have hp : HasDerivAt (fun t : ℝ ↦ -(t * (1 + t))) (-(1 + 2 * u)) u := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * (1 + t)) (1 + 2 * u) u := by
        convert (hasDerivAt_id' u).fun_mul
          ((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)) using 1; ring
      exact h1.fun_neg
    have hmul : HasDerivAt (fun t : ℝ ↦ -(t * (1 + t)) * Real.exp (-t))
        ((u ^ 2 - u - 1) * Real.exp (-u)) u := by
      convert hp.fun_mul (hη_d1 u) using 1; ring
    convert hmul using 1
    ext t; ring
  have hddc_η : ∀ u : ℝ, ddcRadial η u = (u ^ 2 - u - 1) * Real.exp (-u) := fun u ↦
    (hη_dd_fn u).deriv
  have hη_dd : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ t * (1 + t) * deriv η t) (ddcRadial η u) u := fun u _ ↦ by
    rw [hddc_η u]; exact hη_dd_fn u
  have hη'_lim : ∃ L : ℝ, Tendsto (deriv η) (𝓝[>] 0) (𝓝 L) := by
    refine ⟨-1, ?_⟩
    rw [hη_deriv_eq]
    have hc : Continuous (fun u : ℝ ↦ -Real.exp (-u)) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hpi_gt : (1 : ℝ) < Real.pi := lt_of_lt_of_le (by norm_num) Real.two_le_pi
  have h1_int : IntegrableOn (fun u : ℝ ↦ kmGreenKernel 1 u * ddcRadial η u) (Set.Ioi 0) := by
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun h ↦ if ht1 : t ≤ 1 then Or.inl ⟨h, ht1⟩ else Or.inr (lt_of_not_ge ht1),
        fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ lt_trans zero_lt_one h2)⟩
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · have hdom : IntegrableOn
          (fun u : ℝ ↦ 3 * (2 * u ^ (-(1 / 2 : ℝ)) + expInt1 (2 * Real.pi)))
          (Set.Ioc (0 : ℝ) 1) := by
        have hrpow_int : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) (Set.Ioc (0 : ℝ) 1) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
            (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
        exact ((hrpow_int.const_mul 2).add
          (integrableOn_const (μ := volume) (hs := by simp))).const_mul 3
      have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ kmGreenKernel 1 u * ddcRadial η u)
          (volume.restrict (Set.Ioc 0 1)) := by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        intro u hu
        have hkm_c : ContinuousAt (kmGreenKernel 1) u :=
          (hasDerivAt_kmGreenKernel zero_lt_one hu.1).continuousAt
        have hddc_c : ContinuousAt (ddcRadial η) u := by
          have : ddcRadial η = fun t ↦ (t ^ 2 - t - 1) * Real.exp (-t) := funext hddc_η
          rw [this]; fun_prop
        exact (hkm_c.mul hddc_c).continuousWithinAt
      refine hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
      have hu0 : 0 < u := hu.1
      have hu1 : u ≤ 1 := hu.2
      have hddc_b : |ddcRadial η u| ≤ 3 := by
        rw [hddc_η u, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hpoly : |u ^ 2 - u - 1| ≤ 3 := by rw [abs_le]; constructor <;> nlinarith
        have hexp : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        nlinarith [abs_nonneg (u ^ 2 - u - 1), Real.exp_pos (-u)]
      have hkm_b : kmGreenKernel 1 u ≤ -Real.log u + expInt1 (2 * Real.pi) := by
        unfold kmGreenKernel
        have hexp1 : Real.exp (-Real.pi * 1) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [Real.pi_pos])
        have hmono : expInt1 (2 * Real.pi * 1 * u) ≤ -Real.log u + expInt1 (2 * Real.pi) := by
          have ha : 0 < 2 * Real.pi * u := mul_pos (mul_pos (by norm_num) Real.pi_pos) hu0
          have h2pi_le : 2 * Real.pi * u ≤ 2 * Real.pi := by nlinarith [Real.pi_pos]
          have hint_a := integrableOn_upperIncGamma_integrand 0 ha
          have hsp : Set.Ioi (2 * Real.pi * u) =
              Set.Ioc (2 * Real.pi * u) (2 * Real.pi) ∪ Set.Ioi (2 * Real.pi) := by
            ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
            exact ⟨fun h ↦
                if ht : t ≤ 2 * Real.pi then Or.inl ⟨h, ht⟩ else Or.inr (lt_of_not_ge ht),
              fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ lt_of_le_of_lt h2pi_le h2)⟩
          have hdj : Disjoint (Set.Ioc (2 * Real.pi * u) (2 * Real.pi)) (Set.Ioi (2 * Real.pi)) :=
            Set.disjoint_left.mpr fun t h1 h2 ↦ not_lt.mpr h1.2 h2
          have hIoc := hint_a.mono_set (s := Set.Ioc (2 * Real.pi * u) (2 * Real.pi))
            fun t ht ↦ ht.1
          have hIoi := hint_a.mono_set (s := Set.Ioi (2 * Real.pi))
            fun t ht ↦ lt_of_le_of_lt h2pi_le ht
          have hd : expInt1 (2 * Real.pi * 1 * u) =
              (∫ t in Set.Ioc (2 * Real.pi * u) (2 * Real.pi),
                t ^ ((0 : ℝ) - 1) * Real.exp (-t)) + expInt1 (2 * Real.pi) := by
            rw [mul_one, expInt1, expInt1, upperIncGamma_eq_integral, upperIncGamma_eq_integral,
              hsp, setIntegral_union hdj measurableSet_Ioi hIoc hIoi]
          have hinv : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioc (2 * Real.pi * u) (2 * Real.pi)) := by
            have hc_inv : ContinuousOn (fun t : ℝ ↦ t⁻¹)
                (Set.Icc (2 * Real.pi * u) (2 * Real.pi)) :=
              fun t ht ↦ (continuousAt_inv₀ (lt_of_lt_of_le ha ht.1).ne').continuousWithinAt
            exact hc_inv.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
          have hle_i : ∫ t in Set.Ioc (2 * Real.pi * u) (2 * Real.pi),
                t ^ ((0 : ℝ) - 1) * Real.exp (-t) ≤
              ∫ t in Set.Ioc (2 * Real.pi * u) (2 * Real.pi), t⁻¹ := by
            refine setIntegral_mono_on hIoc hinv measurableSet_Ioc fun t ht ↦ ?_
            rw [zero_sub, Real.rpow_neg_one]
            have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [lt_trans ha ht.1])
            simpa using mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (lt_trans ha ht.1).le)
          have hlg : ∫ t in Set.Ioc (2 * Real.pi * u) (2 * Real.pi), t⁻¹ = -Real.log u := by
            rw [← intervalIntegral.integral_of_le h2pi_le]
            have hdv : ∀ t ∈ Set.uIcc (2 * Real.pi * u) (2 * Real.pi), HasDerivAt Real.log t⁻¹ t :=
              fun t ht ↦ by
                rw [Set.uIcc_of_le h2pi_le] at ht
                exact Real.hasDerivAt_log (lt_of_lt_of_le ha ht.1).ne'
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdv
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi_le).mpr hinv),
              Real.log_mul (by positivity) hu0.ne']
            ring
          rw [hd]; rw [hlg] at hle_i; linarith
        have hpos_e : 0 < expInt1 (2 * Real.pi * 1 * u) :=
          expInt1_pos (by positivity)
        have h1' : Real.exp (-Real.pi * 1) * expInt1 (2 * Real.pi * 1 * u) ≤
            1 * expInt1 (2 * Real.pi * 1 * u) :=
          mul_le_mul_of_nonneg_right hexp1 hpos_e.le
        linarith
      have hlog_rpow : -Real.log u ≤ 2 * u ^ (-(1 / 2 : ℝ)) := by
        have hsq : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
        have hlog1 : Real.log (Real.sqrt u)⁻¹ ≤ (Real.sqrt u)⁻¹ :=
          le_trans (Real.log_le_sub_one_of_pos (inv_pos.mpr hsq)) (by linarith)
        have hlog2 : -Real.log u = 2 * Real.log (Real.sqrt u)⁻¹ := by
          rw [Real.log_inv]
          conv_lhs => rw [← Real.mul_self_sqrt hu0.le, Real.log_mul hsq.ne' hsq.ne']
          ring
        have hrp : (Real.sqrt u)⁻¹ = u ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hu0.le]
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (kmGreenKernel_pos zero_lt_one hu0)]
      nlinarith [kmGreenKernel_pos zero_lt_one hu0, abs_nonneg (ddcRadial η u)]
    · have hdom : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi (1 : ℝ)) := by
        simpa using integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 1
      have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ kmGreenKernel 1 u * ddcRadial η u)
          (volume.restrict (Set.Ioi 1)) := by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        intro u hu
        have hkm_c : ContinuousAt (kmGreenKernel 1) u :=
          (hasDerivAt_kmGreenKernel zero_lt_one (lt_trans zero_lt_one hu)).continuousAt
        have hddc_c : ContinuousAt (ddcRadial η) u := by
          have : ddcRadial η = fun t ↦ (t ^ 2 - t - 1) * Real.exp (-t) := funext hddc_η
          rw [this]; fun_prop
        exact (hkm_c.mul hddc_c).continuousWithinAt
      refine hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
      have hu1 : 1 < u := hu
      have hu0 : 0 < u := lt_trans zero_lt_one hu1
      have hkm := kmGreenKernel_le_inv_mul_exp zero_lt_one hu0
      have h2pi_inv : (2 * Real.pi * 1 * u)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (by positivity)]; nlinarith [Real.pi_pos]
      have hpoly_le : |u ^ 2 - u - 1| ≤ u ^ 2 := by rw [abs_le]; constructor <;> nlinarith
      have hexp_le : u ^ 2 * Real.exp (-Real.pi * 1 * (1 + 2 * u)) ≤ 1 := by
        have hsq : u ^ 2 ≤ Real.exp (2 * u) := by
          have h1 : u ≤ Real.exp u := le_trans (by linarith) (Real.add_one_le_exp u)
          have h2 : u * u ≤ Real.exp u * Real.exp u := mul_le_mul h1 h1 hu0.le (Real.exp_pos _).le
          rw [← Real.exp_add, ← pow_two, ← two_mul] at h2
          exact h2
        have hdec : Real.exp (2 * u) * Real.exp (-Real.pi * 1 * (1 + 2 * u)) ≤ 1 := by
          rw [← Real.exp_add, Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
        exact le_trans (mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le) hdec
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (kmGreenKernel_pos zero_lt_one hu0),
        hddc_η u, abs_mul, abs_of_pos (Real.exp_pos (-u))]
      have hkm' : kmGreenKernel 1 u ≤ Real.exp (-Real.pi * 1 * (1 + 2 * u)) :=
        le_trans hkm (by simpa using mul_le_mul_of_nonneg_right h2pi_inv (Real.exp_pos _).le)
      have hprod : kmGreenKernel 1 u * |u ^ 2 - u - 1| ≤ 1 :=
        le_trans (mul_le_mul hkm' hpoly_le (abs_nonneg _) (Real.exp_pos _).le)
          (by linarith [mul_comm (u ^ 2) (Real.exp (-Real.pi * 1 * (1 + 2 * u)))])
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-u)).le
  have h2_int : IntegrableOn (fun u : ℝ ↦ kmNormalDensity 1 u * η u) (Set.Ioi 0) := by
    have hdom : IntegrableOn (fun u : ℝ ↦ (2 * Real.pi + 1) * Real.exp (-u)) (Set.Ioi (0 : ℝ)) := by
      have h := integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 0
      exact (by simpa using h : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi 0)).const_mul _
    have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ kmNormalDensity 1 u * η u)
        (volume.restrict (Set.Ioi 0)) := by
      have hc : Continuous (fun u : ℝ ↦ kmNormalDensity 1 u * η u) := by
        change Continuous fun u : ℝ ↦
          ((2 * Real.pi * 1 * (1 + u) - 1) * Real.exp (-Real.pi * 1 * (1 + 2 * u))) *
            Real.exp (-u)
        fun_prop
      exact hc.continuousOn.aestronglyMeasurable measurableSet_Ioi
    refine hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
    have hu0 : 0 < u := hu
    change |((2 * Real.pi * 1 * (1 + u) - 1) * Real.exp (-Real.pi * 1 * (1 + 2 * u))) *
        Real.exp (-u)| ≤ (2 * Real.pi + 1) * Real.exp (-u)
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have hlin : |2 * Real.pi * 1 * (1 + u) - 1| ≤ (2 * Real.pi + 1) * (1 + u) := by
      rw [abs_le]; constructor <;> nlinarith [Real.pi_pos]
    have h1u : (1 + u) * Real.exp (-Real.pi * 1 * (1 + 2 * u)) ≤ 1 := by
      have hle1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have hle2 : Real.exp u * Real.exp (-Real.pi * 1 * (1 + 2 * u)) ≤ 1 := by
        rw [← Real.exp_add, Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
      exact le_trans (mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le) hle2
    have hcomb : |2 * Real.pi * 1 * (1 + u) - 1| * Real.exp (-Real.pi * 1 * (1 + 2 * u)) ≤
        2 * Real.pi + 1 := by
      have := mul_le_mul_of_nonneg_right hlin (Real.exp_pos (-Real.pi * 1 * (1 + 2 * u))).le
      nlinarith [Real.pi_pos]
    exact mul_le_mul_of_nonneg_right hcomb (Real.exp_pos (-u)).le
  have htop : Tendsto (fun u : ℝ ↦
      u * (1 + u) * (kmGreenKernel 1 u * deriv η u - deriv (kmGreenKernel 1) u * η u))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hexp_zero : Tendsto (fun u : ℝ ↦ 2 * Real.exp (-u)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    refine Filter.eventually_atTop.mpr ⟨1, fun u hu ↦ ?_⟩
    have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
    rw [Real.norm_eq_abs, hη_deriv_eq, (hasDerivAt_kmGreenKernel zero_lt_one hu0).deriv]
    have hkm := kmGreenKernel_le_inv_mul_exp zero_lt_one hu0
    have h1u : (1 + u) * Real.exp (-Real.pi * 1 * (1 + 2 * u)) ≤ 1 := by
      have hle1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have hle2 : Real.exp u * Real.exp (-Real.pi * 1 * (1 + 2 * u)) ≤ 1 := by
        rw [← Real.exp_add, Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
      exact le_trans (mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le) hle2
    have hrew : u * (1 + u) *
        (kmGreenKernel 1 u * -Real.exp (-u) -
          -(u⁻¹ * Real.exp (-Real.pi * 1 * (1 + 2 * u))) * Real.exp (-u)) =
        ((1 + u) * Real.exp (-Real.pi * 1 * (1 + 2 * u)) -
          u * (1 + u) * kmGreenKernel 1 u) * Real.exp (-u) := by
      field_simp [hu0.ne']; ring
    rw [show η u = Real.exp (-u) from rfl, hrew, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hterm_km : u * (1 + u) * kmGreenKernel 1 u ≤ 1 := by
      have h2pi_inv : u * (2 * Real.pi * 1 * u)⁻¹ ≤ 1 := by
        rw [mul_inv, show u * ((2 * Real.pi * 1)⁻¹ * u⁻¹) = (2 * Real.pi)⁻¹ by
          field_simp [hu0.ne']]
        rw [inv_le_one₀ (by positivity)]; linarith [Real.pi_pos]
      have hstep : u * (1 + u) * kmGreenKernel 1 u ≤
          (u * (2 * Real.pi * 1 * u)⁻¹) * ((1 + u) * Real.exp (-Real.pi * 1 * (1 + 2 * u))) := by
        have := mul_le_mul_of_nonneg_left hkm (by positivity : 0 ≤ u * (1 + u))
        linarith
      exact le_trans hstep
        (by simpa using mul_le_mul h2pi_inv h1u (by positivity) zero_le_one)
    have habs : |(1 + u) * Real.exp (-Real.pi * 1 * (1 + 2 * u)) -
        u * (1 + u) * kmGreenKernel 1 u| ≤ 2 := by
      have hpos1 : 0 ≤ (1 + u) * Real.exp (-Real.pi * 1 * (1 + 2 * u)) := by positivity
      have hpos2 : 0 ≤ u * (1 + u) * kmGreenKernel 1 u :=
        mul_nonneg (by positivity) (kmGreenKernel_pos zero_lt_one hu0).le
      rw [abs_le]; constructor <;> linarith
    exact mul_le_mul_of_nonneg_right habs (Real.exp_pos (-u)).le
  have hpl := poincareLelong_kmGreenCurrent zero_lt_one hη_cont hη_d hη_dd hη'_lim
    h1_int h2_int htop
  exact ⟨hz0, hz1, hddc_pos, hddc_neg, hpl⟩

end

end PaperLib.KudlaMillsonCurrent
