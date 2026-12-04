module

public import PaperLib.Analysis.Sobolev.GagliardoWsp
public import PaperLib.Analysis.FractionalSobolev.FractionalLaplacian
public import PaperLib.Analysis.FractionalSobolev.Magnetic.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Complex-Power $L^s$ Energy Pairings, Coercivity, and Bounded-Domain Operators

This module develops reusable real and complex $L^s$ energy-pairing calculus and canonical
pointwise operators for bounded-domain elliptic, parabolic, Kirchhoff, porous-medium, and
magnetic equations on finite-dimensional real inner product spaces `E`:

1. **Guarded complex-power pairing and $L^s$ calculus**:
   `PDE.conjPairingPow s z w` implements the guarded real-part pairing
   `‖z‖ ^ (s - 2) * (starRingEnd ℂ z * w).re` (returning `0` at `z = 0` so `s = 1` incurs no
   `0 ^ (-1)` singularity), together with its algebraic, Cauchy--Schwarz, Hölder, and
   differentiation rules `PDE.hasDerivAt_norm_rpow_complex`,
   `PDE.integral_conjPairingPow_le_holder`, and
   `PDE.lsNormOmega_sub_le_integral_conjPairingPow_sub` on `PDE.lsNormOmega s Ω v`.
2. **Structural $L^s$-coercivity predicate**:
   `PDE.HasCoerciveEnergy` (and its real-valued specialization `PDE.HasCoerciveEnergyReal`)
   encodes the coercivity inequality
   `lsNormOmega s Ω u ^ (s - 1 + γ) ≤ C * ∫ x in Ω, conjPairingPow s (u x) (N u x)` for
   `1 ≤ s`, `0 < γ`, `0 < C`, together with the a priori bound
   `PDE.HasCoerciveEnergy.lsNormOmega_rpow_le`.
3. **Concrete elliptic, nonlocal, and magnetic operators**:
   - Fractional porous-medium kernel `PDE.fracPorousMediumKernel`, Riesz-type pressure potential
     `PDE.fracPorousMediumPotential`, and divergence-form operator `PDE.fracPorousMediumOp` via
     the basis-independent Fréchet divergence `PDE.vecDivergence`.
   - Classical Kirchhoff operator `PDE.kirchhoffOp`.
   - Fractional Kirchhoff energy `PDE.fracKirchhoffEnergySq` (bridged to
     `TauCeti.gagliardoEnergy`) and operator `PDE.fracKirchhoffOp` (bridged to
     `TauCeti.RealFracSobolev.fracLaplacianPointwise`).
   - Classical magnetic operator `PDE.classicalMagneticOp` representing `-(\nabla - i A)^2 u` via
     the covariant magnetic differential `PDE.covariantMagneticDeriv`, together with its full
     basis-independent expansion `PDE.classicalMagneticOp_eq`.
   - Unit-factor fractional magnetic operator `PDE.fracMagneticOp` (bridged to
     `PaperLib.MagneticSobolev.magneticFracLaplacian` and its Cauchy principal-value limit
     `PDE.tendsto_fracMagneticOp_eps`).
4. **Non-vacuity and guard witnesses**:
   explicit positive and negative benchmarks for `PDE.conjPairingPow`, `PDE.HasCoerciveEnergy`,
   `PDE.kirchhoffOp`, `PDE.classicalMagneticOp`, and `PDE.fracMagneticOp`, proved under standard
   Lean axioms.

## Main declarations

* `PDE.conjPairingPow`, `PDE.hasDerivAt_norm_rpow_complex`, `PDE.lsNormOmega`,
  `PDE.lsNormOmega_eq_toReal_eLpNorm`, `PDE.integral_conjPairingPow_le_holder`,
  `PDE.lsNormOmega_sub_le_integral_conjPairingPow_sub`:
  guarded complex-power pairing, $L^s(\Omega)$ norm, derivative rule, and Hölder estimates.
* `PDE.HasCoerciveEnergy`, `PDE.HasCoerciveEnergyReal`, `PDE.hasCoerciveEnergy_ofReal_iff`,
  `PDE.HasCoerciveEnergy.lsNormOmega_rpow_le`:
  structural coercivity predicate, real specialization, and a priori bound.
* `PDE.vecDivergence`, `PDE.fracPorousMediumKernel`, `PDE.fracPorousMediumPotential`,
  `PDE.fracPorousMediumOp`, `PDE.kirchhoffOp`, `PDE.fracKirchhoffEnergySq`,
  `PDE.fracKirchhoffOp`, `PDE.covariantMagneticDeriv`, `PDE.classicalMagneticOp`,
  `PDE.fracMagneticOp`, `PDE.tendsto_fracMagneticOp_eps`:
  concrete bounded-domain operators and exact bridges.
-/

public section

noncomputable section

namespace PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TensorProduct
open scoped ENNReal Gradient InnerProductSpace NNReal Real Topology

section ComplexPairing

/-- Guarded real-part $L^s$ pairing `‖z‖ ^ (s - 2) * (starRingEnd ℂ z * w).re`, defined to be
`0` when `z = 0` so that the borderline `s = 1` case avoids `0 ^ (-1)`. -/
def conjPairingPow (s : ℝ) (z w : ℂ) : ℝ :=
  if z = 0 then 0 else ‖z‖ ^ (s - 2) * (starRingEnd ℂ z * w).re

/-- Definitional formula for `PDE.conjPairingPow`. -/
theorem conjPairingPow_def (s : ℝ) (z w : ℂ) :
    conjPairingPow s z w = if z = 0 then 0 else ‖z‖ ^ (s - 2) * (starRingEnd ℂ z * w).re := by
  rfl

@[simp]
theorem conjPairingPow_zero_left (s : ℝ) (w : ℂ) : conjPairingPow s 0 w = 0 := by
  simp [conjPairingPow]

@[simp]
theorem conjPairingPow_zero_right (s : ℝ) (z : ℂ) : conjPairingPow s z 0 = 0 := by
  simp [conjPairingPow]

/-- Unfolding of `PDE.conjPairingPow` away from `z = 0`. -/
theorem conjPairingPow_of_ne_zero {s : ℝ} {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    conjPairingPow s z w = ‖z‖ ^ (s - 2) * (starRingEnd ℂ z * w).re := by
  rw [conjPairingPow_def, ite_eq_right_iff]
  intro h
  exact absurd h hz

@[simp]
theorem conjPairingPow_neg_right (s : ℝ) (z w : ℂ) :
    conjPairingPow s z (-w) = -conjPairingPow s z w := by
  by_cases hz : z = 0
  · simp [hz]
  · simp only [conjPairingPow_of_ne_zero hz, mul_neg, Complex.neg_re]

/-- Right-additivity of `PDE.conjPairingPow`. -/
theorem conjPairingPow_add_right (s : ℝ) (z w₁ w₂ : ℂ) :
    conjPairingPow s z (w₁ + w₂) = conjPairingPow s z w₁ + conjPairingPow s z w₂ := by
  by_cases hz : z = 0
  · simp [hz]
  · simp only [conjPairingPow_of_ne_zero hz, mul_add, Complex.add_re]

/-- Right-subtraction of `PDE.conjPairingPow`. -/
theorem conjPairingPow_sub_right (s : ℝ) (z w₁ w₂ : ℂ) :
    conjPairingPow s z (w₁ - w₂) = conjPairingPow s z w₁ - conjPairingPow s z w₂ := by
  rw [sub_eq_add_neg, conjPairingPow_add_right, conjPairingPow_neg_right, ← sub_eq_add_neg]

/-- Real right-homogeneity of `PDE.conjPairingPow`. -/
theorem conjPairingPow_smul_right (s : ℝ) (z : ℂ) (c : ℝ) (w : ℂ) :
    conjPairingPow s z ((c : ℂ) * w) = c * conjPairingPow s z w := by
  by_cases hz : z = 0
  · simp [hz]
  · simp only [conjPairingPow_of_ne_zero hz]
    have hre : (starRingEnd ℂ z * ((c : ℂ) * w)).re = c * (starRingEnd ℂ z * w).re := by
      have hcomm : starRingEnd ℂ z * ((c : ℂ) * w) = (c : ℂ) * (starRingEnd ℂ z * w) := by ring
      rw [hcomm, Complex.re_ofReal_mul]
    rw [hre]
    ring

/-- Diagonal `PDE.conjPairingPow` away from zero: `‖z‖ ^ (s - 2) * ‖z‖ ^ 2 = ‖z‖ ^ s`. -/
private theorem conjPairingPow_self_of_ne_zero {s : ℝ} {z : ℂ} (hz : z ≠ 0) :
    conjPairingPow s z z = ‖z‖ ^ s := by
  rw [conjPairingPow_of_ne_zero hz]
  have hre : (starRingEnd ℂ z * z).re = ‖z‖ ^ (2 : ℝ) := by
    rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, Real.rpow_two]
  rw [hre, ← Real.rpow_add (norm_pos_iff.mpr hz)]
  ring_nf

/-- Diagonal value `PDE.conjPairingPow s z z`. -/
theorem conjPairingPow_self (s : ℝ) (z : ℂ) :
    conjPairingPow s z z = if z = 0 then 0 else ‖z‖ ^ s := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [conjPairingPow_self_of_ne_zero hz, ite_eq_right_iff.mpr (fun h ↦ absurd h hz)]

/-- For `0 < s`, `PDE.conjPairingPow s z z = ‖z‖ ^ s` everywhere, including `z = 0`. -/
theorem conjPairingPow_self_of_pos {s : ℝ} (hs : 0 < s) (z : ℂ) :
    conjPairingPow s z z = ‖z‖ ^ s := by
  by_cases hz : z = 0
  · subst hz
    simp [Real.zero_rpow hs.ne']
  · exact conjPairingPow_self_of_ne_zero hz

/-- Specialization of `PDE.conjPairingPow` to real arguments embedded in `ℂ`. -/
theorem conjPairingPow_ofReal (s x y : ℝ) :
    conjPairingPow s (x : ℂ) (y : ℂ) = if x = 0 then 0 else |x| ^ (s - 2) * (x * y) := by
  by_cases hx : x = 0
  · simp [hx]
  · have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    rw [conjPairingPow_of_ne_zero hxc, ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
    simp [Complex.conj_ofReal, ← Complex.ofReal_mul]

/-- Sharp modulus bound for `PDE.conjPairingPow` guarded at `z = 0`. -/
theorem abs_conjPairingPow_le (s : ℝ) (z w : ℂ) :
    |conjPairingPow s z w| ≤ if z = 0 then 0 else ‖z‖ ^ (s - 1) * ‖w‖ := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz), conjPairingPow_of_ne_zero hz, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) (s - 2))]
    have hre : |(starRingEnd ℂ z * w).re| ≤ ‖z‖ * ‖w‖ := by
      calc |(starRingEnd ℂ z * w).re| ≤ ‖starRingEnd ℂ z * w‖ := Complex.abs_re_le_norm _
        _ = ‖starRingEnd ℂ z‖ * ‖w‖ := norm_mul _ _
        _ = ‖z‖ * ‖w‖ := by simp
    have hmul := mul_le_mul_of_nonneg_left hre (Real.rpow_nonneg (norm_nonneg z) (s - 2))
    refine hmul.trans_eq ?_
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [← mul_assoc, ← Real.rpow_add_one hzpos.ne']
    ring_nf

/-- For every real `s`, `|PDE.conjPairingPow s z w| ≤ ‖z‖ ^ (s - 1) * ‖w‖`. -/
theorem abs_conjPairingPow_le_norm_rpow_mul_norm (s : ℝ) (z w : ℂ) :
    |conjPairingPow s z w| ≤ ‖z‖ ^ (s - 1) * ‖w‖ := by
  refine (abs_conjPairingPow_le s z w).trans ?_
  split_ifs with hz
  · positivity
  · rfl

/-- For every real `s`, `PDE.conjPairingPow s z w ≤ ‖z‖ ^ (s - 1) * ‖w‖`. -/
theorem conjPairingPow_le_norm_rpow_mul_norm (s : ℝ) (z w : ℂ) :
    conjPairingPow s z w ≤ ‖z‖ ^ (s - 1) * ‖w‖ :=
  (le_abs_self _).trans (abs_conjPairingPow_le_norm_rpow_mul_norm s z w)

/-- Pointwise coercivity difference bound: for `0 < s`,
`‖z‖ ^ s - ‖z‖ ^ (s - 1) * ‖w‖ ≤ PDE.conjPairingPow s z (z - w)`. -/
theorem conjPairingPow_sub_le {s : ℝ} (hs : 0 < s) (z w : ℂ) :
    ‖z‖ ^ s - ‖z‖ ^ (s - 1) * ‖w‖ ≤ conjPairingPow s z (z - w) := by
  rw [conjPairingPow_sub_right, conjPairingPow_self_of_pos hs]
  linarith [conjPairingPow_le_norm_rpow_mul_norm s z w]

/-- Equivalent pointwise lower bound on `‖z‖ ^ s - PDE.conjPairingPow s z w`. -/
theorem norm_rpow_sub_conjPairingPow_ge (s : ℝ) (z w : ℂ) :
    ‖z‖ ^ s - ‖z‖ ^ (s - 1) * ‖w‖ ≤ ‖z‖ ^ s - conjPairingPow s z w := by
  linarith [conjPairingPow_le_norm_rpow_mul_norm s z w]

/-- Derivative of `t ↦ ‖f t‖ ^ s` away from zeros of `f`, valid for every real exponent `s`. -/
theorem hasDerivAt_norm_rpow_complex_of_ne_zero {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (s : ℝ)
    (hf : HasDerivAt f f' t) (hft : f t ≠ 0) :
    HasDerivAt (fun u ↦ ‖f u‖ ^ s) (s * conjPairingPow s (f t) f') t := by
  have hnormSq : HasDerivAt (fun u ↦ Complex.normSq (f u))
      (2 * (starRingEnd ℂ (f t) * f').re) t := by
    have hre : HasDerivAt (fun u ↦ (f u).re) f'.re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
    have him : HasDerivAt (fun u ↦ (f u).im) f'.im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
    have hsum := (hre.pow 2).add (him.pow 2)
    convert hsum using 1
    · ext u
      simp [Complex.normSq_apply, sq]
    · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
  have hpos : Complex.normSq (f t) ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr hft)
  have hrpow := hnormSq.rpow_const (p := s / 2) (Or.inl hpos)
  have heq : (fun u ↦ Complex.normSq (f u) ^ (s / 2)) = fun u ↦ ‖f u‖ ^ s := by
    ext u
    rw [Complex.normSq_eq_norm_sq, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
    ring_nf
  rw [heq] at hrpow
  refine hrpow.congr_deriv ?_
  rw [conjPairingPow_of_ne_zero hft, Complex.normSq_eq_norm_sq, ← Real.rpow_two,
    ← Real.rpow_mul (norm_nonneg _)]
  have hexp : (2 : ℝ) * (s / 2 - 1) = s - 2 := by ring
  rw [hexp]
  ring

/-- Derivative of `t ↦ ‖f t‖ ^ s` for every `1 < s`, including at zeros of `f`. -/
theorem hasDerivAt_norm_rpow_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} {s : ℝ} (hs : 1 < s)
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun u ↦ ‖f u‖ ^ s) (s * conjPairingPow s (f t) f') t := by
  by_cases hft : f t = 0
  · rw [hft, conjPairingPow_zero_left, mul_zero, hasDerivAt_iff_isLittleO]
    have hs0 : 0 < s := by linarith
    have hs1 : 0 < s - 1 := sub_pos.mpr hs
    have hnormO : (fun u ↦ ‖f u‖) =O[𝓝 t] fun u ↦ u - t := by
      simpa [hft] using hf.differentiableAt.isBigO_sub.norm_left
    obtain ⟨C, hC⟩ := hnormO.bound
    set C' : ℝ := max C 0
    have hC'_nn : 0 ≤ C' := le_max_right _ _
    have hC' : ∀ᶠ u in 𝓝 t, ‖f u‖ ≤ C' * ‖u - t‖ :=
      hC.mono fun u hu ↦ (norm_norm (f u)).symm.le.trans
        (hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    have htend : Tendsto (fun u : ℝ ↦ C' ^ s * ‖u - t‖ ^ (s - 1)) (𝓝 t) (𝓝 0) := by
      have hsub : Tendsto (fun u : ℝ ↦ ‖u - t‖) (𝓝 t) (𝓝 0) := by
        simpa using (continuous_sub_right t).norm.tendsto t
      have hr : Tendsto (fun u : ℝ ↦ ‖u - t‖ ^ (s - 1)) (𝓝 t) (𝓝 (0 ^ (s - 1))) :=
        hsub.rpow_const (Or.inr hs1.le)
      simpa [Real.zero_rpow hs1.ne'] using hr.const_mul (C' ^ s)
    have hlittle : (fun u ↦ ‖f u‖ ^ s) =o[𝓝 t] fun u ↦ u - t := by
      rw [Asymptotics.isLittleO_iff]
      intro ε hε
      filter_upwards [hC', htend.eventually_le_const hε] with u hu hle
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      refine (Real.rpow_le_rpow (norm_nonneg _) hu hs0.le).trans ?_
      rw [Real.mul_rpow hC'_nn (norm_nonneg _)]
      by_cases hut : u - t = 0
      · simp [hut, Real.zero_rpow hs0.ne']
      · have hnp : 0 < ‖u - t‖ := norm_pos_iff.mpr hut
        have hpow : ‖u - t‖ ^ s = ‖u - t‖ ^ (s - 1) * ‖u - t‖ := by
          rw [← Real.rpow_add_one hnp.ne', sub_add_cancel]
        rw [hpow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hle (norm_nonneg (u - t))
    simpa [hft, Real.zero_rpow hs0.ne'] using hlittle
  · exact hasDerivAt_norm_rpow_complex_of_ne_zero s hf hft

end ComplexPairing

section LsNormAndHolder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The $L^s(\Omega)$ norm `(∫ x in Ω, ‖v x‖ ^ s) ^ (1 / s)` of a complex-valued function on
`Ω : Set E`. -/
def lsNormOmega (s : ℝ) (Ω : Set E) (v : E → ℂ) : ℝ :=
  (∫ x in Ω, ‖v x‖ ^ s) ^ (1 / s)

/-- Definitional formula for `PDE.lsNormOmega`. -/
theorem lsNormOmega_def (s : ℝ) (Ω : Set E) (v : E → ℂ) :
    lsNormOmega s Ω v = (∫ x in Ω, ‖v x‖ ^ s) ^ (1 / s) := by
  rfl

/-- Nonnegativity of `PDE.lsNormOmega`. -/
theorem lsNormOmega_nonneg (s : ℝ) (Ω : Set E) (v : E → ℂ) : 0 ≤ lsNormOmega s Ω v :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

@[simp]
theorem lsNormOmega_zero {s : ℝ} (hs : 0 < s) (Ω : Set E) : lsNormOmega s Ω 0 = 0 := by
  simp [lsNormOmega_def, Real.zero_rpow hs.ne', Real.zero_rpow (inv_ne_zero hs.ne')]

/-- Almost-everywhere congruence on `Ω` for `PDE.lsNormOmega`. -/
theorem lsNormOmega_congr_ae {s : ℝ} {Ω : Set E} {u v : E → ℂ}
    (h : u =ᵐ[volume.restrict Ω] v) : lsNormOmega s Ω u = lsNormOmega s Ω v := by
  rw [lsNormOmega_def, lsNormOmega_def, integral_congr_ae (h.mono fun x hx ↦ by rw [hx])]

/-- Raising `PDE.lsNormOmega s Ω v` to the power `s` recovers `∫ x in Ω, ‖v x‖ ^ s`. -/
theorem lsNormOmega_rpow {s : ℝ} (hs : 0 < s) (Ω : Set E) (v : E → ℂ) :
    lsNormOmega s Ω v ^ s = ∫ x in Ω, ‖v x‖ ^ s := by
  rw [lsNormOmega_def, one_div,
    Real.rpow_inv_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hs.ne']

/-- Exact equivalence between `PDE.lsNormOmega s Ω v` and Mathlib's
`(eLpNorm v (ENNReal.ofReal s) (volume.restrict Ω)).toReal` for `0 < s` and `MemLp` functions. -/
theorem lsNormOmega_eq_toReal_eLpNorm {s : ℝ} (hs : 0 < s) {Ω : Set E} {v : E → ℂ}
    (hv : MemLp v (ENNReal.ofReal s) (volume.restrict Ω)) :
    lsNormOmega s Ω v = (eLpNorm v (ENNReal.ofReal s) (volume.restrict Ω)).toReal := by
  have hp0 : ENNReal.ofReal s ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hs
  have hp_top : ENNReal.ofReal s ≠ ∞ := ENNReal.ofReal_ne_top
  have hpr : (ENNReal.ofReal s).toReal = s := ENNReal.toReal_ofReal hs.le
  have hint_pos : 0 ≤ ∫ x in Ω, ‖v x‖ ^ s :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hl : ∫⁻ x in Ω, ‖v x‖ₑ ^ s ∂volume = ENNReal.ofReal (∫ x in Ω, ‖v x‖ ^ s) := by
    have hint := hv.integrable_norm_rpow hp0 hp_top
    rw [hpr] at hint
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact lintegral_congr fun x ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs.le]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hv.aestronglyMeasurable, hpr, hl,
    ENNReal.ofReal_rpow_of_nonneg hint_pos (by positivity),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hint_pos _), lsNormOmega_def]

private theorem measurable_conjPairingPow (s : ℝ) :
    Measurable (fun p : ℂ × ℂ ↦ conjPairingPow s p.1 p.2) := by
  have hfun : (fun p : ℂ × ℂ ↦ conjPairingPow s p.1 p.2) =
      fun p ↦ if p.1 = 0 then 0 else ‖p.1‖ ^ (s - 2) * (starRingEnd ℂ p.1 * p.2).re := by
    ext p
    exact conjPairingPow_def s p.1 p.2
  rw [hfun]
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const ?_
  have h1 : Measurable (fun p : ℂ × ℂ ↦ ‖p.1‖ ^ (s - 2)) :=
    (continuous_fst.norm.measurable).pow_const _
  have h2 : Measurable (fun p : ℂ × ℂ ↦ (starRingEnd ℂ p.1 * p.2).re) :=
    (Complex.continuous_re.comp ((Complex.continuous_conj.comp continuous_fst).mul
      continuous_snd)).measurable
  exact h1.mul h2

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem memLp_norm_rpow_sub_one {s : ℝ} (hs : 1 < s) {μ : Measure E} {u : E → ℂ}
    (hu : MemLp u (ENNReal.ofReal s) μ) :
    MemLp (fun x ↦ ‖u x‖ ^ (s - 1)) (ENNReal.ofReal (s / (s - 1))) μ := by
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := sub_pos.mpr hs
  have hp_pos : 0 < s / (s - 1) := div_pos hs0 hs1
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖u x‖ ^ (s - 1)) μ :=
    ((hu.aestronglyMeasurable.norm.aemeasurable).pow_const _).aestronglyMeasurable
  have hle : eLpNorm (fun x ↦ ‖u x‖ ^ (s - 1)) (ENNReal.ofReal (s / (s - 1))) μ ≤
      eLpNorm u (ENNReal.ofReal s) μ ^ (s - 1) := by
    refine TauCeti.eLpNorm_le_eLpNorm_rpow hs1.le hmeas ?_ (.of_forall fun x ↦ ?_)
    · rw [← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_inv_of_pos hs0,
        ← ENNReal.ofReal_mul hs1.le]
      congr 1
      field_simp
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact hle.trans_lt (ENNReal.rpow_lt_top_of_nonneg hs1.le hu.eLpNorm_ne_top)

/-- Integrability of `x ↦ PDE.conjPairingPow s (u x) (v x)` on `Ω` when `1 ≤ s` and
`u, v ∈ L^s(Ω)`. -/
theorem integrable_conjPairingPow_of_memLp {s : ℝ} (hs : 1 ≤ s) {Ω : Set E} {u v : E → ℂ}
    (hu : MemLp u (ENNReal.ofReal s) (volume.restrict Ω))
    (hv : MemLp v (ENNReal.ofReal s) (volume.restrict Ω)) :
    Integrable (fun x ↦ conjPairingPow s (u x) (v x)) (volume.restrict Ω) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ conjPairingPow s (u x) (v x)) (volume.restrict Ω) :=
    ((measurable_conjPairingPow s).comp_aemeasurable
      (hu.aestronglyMeasurable.prodMk hv.aestronglyMeasurable).aemeasurable).aestronglyMeasurable
  rcases hs.eq_or_lt with rfl | hs_gt
  · have hv1 : Integrable (fun x ↦ ‖v x‖) (volume.restrict Ω) :=
      (memLp_one_iff_integrable.mp (by simpa using hv)).norm
    refine hv1.mono' hmeas (.of_forall fun x ↦ ?_)
    simpa using abs_conjPairingPow_le_norm_rpow_mul_norm 1 (u x) (v x)
  · have hpq : (s / (s - 1)).HolderConjugate s := by
      rw [Real.holderConjugate_iff]
      refine ⟨by rw [one_lt_div (sub_pos.mpr hs_gt)]; linarith, ?_⟩
      field_simp
      ring
    have : (ENNReal.ofReal (s / (s - 1))).HolderTriple (ENNReal.ofReal s) 1 := hpq.ennrealOfReal
    have hup : MemLp (fun x ↦ ‖u x‖ ^ (s - 1)) (ENNReal.ofReal (s / (s - 1)))
        (volume.restrict Ω) := memLp_norm_rpow_sub_one hs_gt hu
    have hvp : MemLp (fun x ↦ ‖v x‖) (ENNReal.ofReal s) (volume.restrict Ω) := hv.norm
    have hmul : Integrable (fun x ↦ ‖u x‖ ^ (s - 1) * ‖v x‖) (volume.restrict Ω) :=
      hup.integrable_mul hvp
    refine hmul.mono' hmeas (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_conjPairingPow_le_norm_rpow_mul_norm s (u x) (v x)

/-- Hölder-type upper bound on `Ω` for `PDE.conjPairingPow`: for `1 ≤ s` and `u, v ∈ L^s(Ω)`,
`∫ x in Ω, PDE.conjPairingPow s (u x) (v x) ≤
PDE.lsNormOmega s Ω u ^ (s - 1) * PDE.lsNormOmega s Ω v`. -/
theorem integral_conjPairingPow_le_holder {s : ℝ} (hs : 1 ≤ s) {Ω : Set E} {u v : E → ℂ}
    (hu : MemLp u (ENNReal.ofReal s) (volume.restrict Ω))
    (hv : MemLp v (ENNReal.ofReal s) (volume.restrict Ω)) :
    ∫ x in Ω, conjPairingPow s (u x) (v x) ≤
      lsNormOmega s Ω u ^ (s - 1) * lsNormOmega s Ω v := by
  have hint := integrable_conjPairingPow_of_memLp hs hu hv
  rcases hs.eq_or_lt with rfl | hs_gt
  · have hv1 : Integrable (fun x ↦ ‖v x‖) (volume.restrict Ω) :=
      (memLp_one_iff_integrable.mp (by simpa using hv)).norm
    have hle : ∫ x in Ω, conjPairingPow 1 (u x) (v x) ≤ ∫ x in Ω, ‖v x‖ := by
      refine integral_mono_ae hint hv1 (.of_forall fun x ↦ ?_)
      simpa using conjPairingPow_le_norm_rpow_mul_norm 1 (u x) (v x)
    refine hle.trans_eq ?_
    simp [lsNormOmega_def]
  · have hpq : (s / (s - 1)).HolderConjugate s := by
      rw [Real.holderConjugate_iff]
      refine ⟨by rw [one_lt_div (sub_pos.mpr hs_gt)]; linarith, ?_⟩
      field_simp
      ring
    have : (ENNReal.ofReal (s / (s - 1))).HolderTriple (ENNReal.ofReal s) 1 := hpq.ennrealOfReal
    have hup : MemLp (fun x ↦ ‖u x‖ ^ (s - 1)) (ENNReal.ofReal (s / (s - 1)))
        (volume.restrict Ω) := memLp_norm_rpow_sub_one hs_gt hu
    have hvp : MemLp (fun x ↦ ‖v x‖) (ENNReal.ofReal s) (volume.restrict Ω) := hv.norm
    have hmul : Integrable (fun x ↦ ‖u x‖ ^ (s - 1) * ‖v x‖) (volume.restrict Ω) :=
      hup.integrable_mul hvp
    have hstep1 : ∫ x in Ω, conjPairingPow s (u x) (v x) ≤
        ∫ x in Ω, ‖u x‖ ^ (s - 1) * ‖v x‖ :=
      integral_mono_ae hint hmul
        (.of_forall fun x ↦ conjPairingPow_le_norm_rpow_mul_norm s (u x) (v x))
    have hstep2 := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (.of_forall fun _ ↦ norm_nonneg _) hup hvp
    refine (hstep1.trans hstep2).trans_eq ?_
    have hp_eq : (fun x ↦ (‖u x‖ ^ (s - 1)) ^ (s / (s - 1))) = fun x ↦ ‖u x‖ ^ s := by
      ext x
      rw [← Real.rpow_mul (norm_nonneg _)]
      congr 1
      field_simp
    have hpow_u : (∫ x in Ω, (‖u x‖ ^ (s - 1)) ^ (s / (s - 1))) ^ (1 / (s / (s - 1))) =
        lsNormOmega s Ω u ^ (s - 1) := by
      rw [hp_eq, lsNormOmega_def,
        ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      congr 1
      field_simp
    rw [hpow_u]
    rw [← lsNormOmega_def]

/-- Lower bound on `∫ x in Ω, (‖u x‖ ^ s - PDE.conjPairingPow s (u x) (v x))` in terms of
`PDE.lsNormOmega s Ω u ^ s - PDE.lsNormOmega s Ω u ^ (s - 1) * PDE.lsNormOmega s Ω v`. -/
theorem lsNormOmega_sub_le_integral_sub_conjPairingPow {s : ℝ} (hs : 1 ≤ s) {Ω : Set E}
    {u v : E → ℂ} (hu : MemLp u (ENNReal.ofReal s) (volume.restrict Ω))
    (hv : MemLp v (ENNReal.ofReal s) (volume.restrict Ω)) :
    lsNormOmega s Ω u ^ s - lsNormOmega s Ω u ^ (s - 1) * lsNormOmega s Ω v ≤
      ∫ x in Ω, (‖u x‖ ^ s - conjPairingPow s (u x) (v x)) := by
  have hs0 : 0 < s := by linarith
  have hp0 : ENNReal.ofReal s ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hs0
  have hint_u : Integrable (fun x ↦ ‖u x‖ ^ s) (volume.restrict Ω) := by
    simpa [ENNReal.toReal_ofReal hs0.le] using hu.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  have hint_c := integrable_conjPairingPow_of_memLp hs hu hv
  rw [integral_sub hint_u hint_c, ← lsNormOmega_rpow hs0 Ω u]
  linarith [integral_conjPairingPow_le_holder hs hu hv]

/-- Equivalent integral form of the lower bound via `PDE.conjPairingPow s (u x) (u x - v x)`. -/
theorem lsNormOmega_sub_le_integral_conjPairingPow_sub {s : ℝ} (hs : 1 ≤ s) {Ω : Set E}
    {u v : E → ℂ} (hu : MemLp u (ENNReal.ofReal s) (volume.restrict Ω))
    (hv : MemLp v (ENNReal.ofReal s) (volume.restrict Ω)) :
    lsNormOmega s Ω u ^ s - lsNormOmega s Ω u ^ (s - 1) * lsNormOmega s Ω v ≤
      ∫ x in Ω, conjPairingPow s (u x) (u x - v x) := by
  have hs0 : 0 < s := by linarith
  have heq : (fun x ↦ conjPairingPow s (u x) (u x - v x)) =
      fun x ↦ ‖u x‖ ^ s - conjPairingPow s (u x) (v x) := by
    ext x
    rw [conjPairingPow_sub_right, conjPairingPow_self_of_pos hs0]
  rw [heq]
  exact lsNormOmega_sub_le_integral_sub_conjPairingPow hs hu hv

end LsNormAndHolder

section CoerciveEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Structural $L^s(\Omega)$-coercivity condition for an operator `N : (E → ℂ) → E → ℂ`:
`1 ≤ s`, `0 < γ`, `0 < C`, and `‖u‖_{L^s(Ω)}^{s - 1 + γ} ≤ C ∫_Ω |u|^{s-2} Re(\bar u N u)`. -/
def HasCoerciveEnergy (N : (E → ℂ) → E → ℂ) (s γ C : ℝ) (Ω : Set E) (u : E → ℂ) : Prop :=
  1 ≤ s ∧ 0 < γ ∧ 0 < C ∧
    lsNormOmega s Ω u ^ (s - 1 + γ) ≤ C * ∫ x in Ω, conjPairingPow s (u x) (N u x)

/-- Definitional formula for `PDE.HasCoerciveEnergy`. -/
theorem hasCoerciveEnergy_def (N : (E → ℂ) → E → ℂ) (s γ C : ℝ) (Ω : Set E) (u : E → ℂ) :
    HasCoerciveEnergy N s γ C Ω u =
      (1 ≤ s ∧ 0 < γ ∧ 0 < C ∧
        lsNormOmega s Ω u ^ (s - 1 + γ) ≤ C * ∫ x in Ω, conjPairingPow s (u x) (N u x)) := by
  rfl

/-- Equivalence characterization for `PDE.HasCoerciveEnergy`. -/
@[simp, grind =]
theorem hasCoerciveEnergy_iff (N : (E → ℂ) → E → ℂ) (s γ C : ℝ) (Ω : Set E) (u : E → ℂ) :
    HasCoerciveEnergy N s γ C Ω u ↔
      1 ≤ s ∧ 0 < γ ∧ 0 < C ∧
        lsNormOmega s Ω u ^ (s - 1 + γ) ≤ C * ∫ x in Ω, conjPairingPow s (u x) (N u x) :=
  Iff.rfl

theorem HasCoerciveEnergy.one_le {N : (E → ℂ) → E → ℂ} {s γ C : ℝ} {Ω : Set E} {u : E → ℂ}
    (h : HasCoerciveEnergy N s γ C Ω u) : 1 ≤ s := h.1

theorem HasCoerciveEnergy.gamma_pos {N : (E → ℂ) → E → ℂ} {s γ C : ℝ} {Ω : Set E} {u : E → ℂ}
    (h : HasCoerciveEnergy N s γ C Ω u) : 0 < γ := h.2.1

theorem HasCoerciveEnergy.const_pos {N : (E → ℂ) → E → ℂ} {s γ C : ℝ} {Ω : Set E} {u : E → ℂ}
    (h : HasCoerciveEnergy N s γ C Ω u) : 0 < C := h.2.2.1

theorem HasCoerciveEnergy.bound {N : (E → ℂ) → E → ℂ} {s γ C : ℝ} {Ω : Set E} {u : E → ℂ}
    (h : HasCoerciveEnergy N s γ C Ω u) :
    lsNormOmega s Ω u ^ (s - 1 + γ) ≤ C * ∫ x in Ω, conjPairingPow s (u x) (N u x) := h.2.2.2

/-- Real-valued specialization of `PDE.HasCoerciveEnergy` for `N : (E → ℝ) → E → ℝ` and
`u : E → ℝ`. -/
def HasCoerciveEnergyReal (N : (E → ℝ) → E → ℝ) (s γ C : ℝ) (Ω : Set E) (u : E → ℝ) : Prop :=
  1 ≤ s ∧ 0 < γ ∧ 0 < C ∧
    ((∫ x in Ω, |u x| ^ s) ^ (1 / s)) ^ (s - 1 + γ) ≤
      C * ∫ x in Ω, (if u x = 0 then 0 else |u x| ^ (s - 2) * (u x * N u x))

/-- Definitional formula for `PDE.HasCoerciveEnergyReal`. -/
theorem hasCoerciveEnergyReal_def (N : (E → ℝ) → E → ℝ) (s γ C : ℝ) (Ω : Set E) (u : E → ℝ) :
    HasCoerciveEnergyReal N s γ C Ω u =
      (1 ≤ s ∧ 0 < γ ∧ 0 < C ∧
        ((∫ x in Ω, |u x| ^ s) ^ (1 / s)) ^ (s - 1 + γ) ≤
          C * ∫ x in Ω, (if u x = 0 then 0 else |u x| ^ (s - 2) * (u x * N u x))) := by
  rfl

/-- Equivalence characterization for `PDE.HasCoerciveEnergyReal`. -/
@[simp, grind =]
theorem hasCoerciveEnergyReal_iff (N : (E → ℝ) → E → ℝ) (s γ C : ℝ) (Ω : Set E) (u : E → ℝ) :
    HasCoerciveEnergyReal N s γ C Ω u ↔
      1 ≤ s ∧ 0 < γ ∧ 0 < C ∧
        ((∫ x in Ω, |u x| ^ s) ^ (1 / s)) ^ (s - 1 + γ) ≤
          C * ∫ x in Ω, (if u x = 0 then 0 else |u x| ^ (s - 2) * (u x * N u x)) :=
  Iff.rfl

/-- Real-valued coercivity agrees with complex coercivity applied to the real embedding. -/
theorem hasCoerciveEnergy_ofReal_iff (N : (E → ℝ) → E → ℝ) (s γ C : ℝ) (Ω : Set E) (u : E → ℝ) :
    HasCoerciveEnergy (fun v x ↦ (N (fun y ↦ (v y).re) x : ℂ)) s γ C Ω (fun x ↦ (u x : ℂ)) ↔
      HasCoerciveEnergyReal N s γ C Ω u := by
  simp only [hasCoerciveEnergy_iff, hasCoerciveEnergyReal_iff, lsNormOmega_def,
    Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
  have heq : (fun x ↦ conjPairingPow s (u x : ℂ) (N u x : ℂ)) =
      fun x ↦ if u x = 0 then 0 else |u x| ^ (s - 2) * (u x * N u x) := by
    ext x
    exact conjPairingPow_ofReal s (u x) (N u x)
  rw [heq]

/-- A priori $L^s(\Omega)$ bound from `PDE.HasCoerciveEnergy` and
`PDE.integral_conjPairingPow_le_holder`:
if `∫_Ω conjPairingPow s u (N u) ≤ ∫_Ω conjPairingPow s u f`, then
`PDE.lsNormOmega s Ω u ^ γ ≤ C * PDE.lsNormOmega s Ω f`. -/
theorem HasCoerciveEnergy.lsNormOmega_rpow_le {N : (E → ℂ) → E → ℂ} {s γ C : ℝ} {Ω : Set E}
    {u f : E → ℂ} (hN : HasCoerciveEnergy N s γ C Ω u)
    (hu : MemLp u (ENNReal.ofReal s) (volume.restrict Ω))
    (hf : MemLp f (ENNReal.ofReal s) (volume.restrict Ω))
    (hle : ∫ x in Ω, conjPairingPow s (u x) (N u x) ≤
      ∫ x in Ω, conjPairingPow s (u x) (f x)) :
    lsNormOmega s Ω u ^ γ ≤ C * lsNormOmega s Ω f := by
  have hC : 0 < C := hN.const_pos
  have hbound : lsNormOmega s Ω u ^ (s - 1 + γ) ≤
      lsNormOmega s Ω u ^ (s - 1) * (C * lsNormOmega s Ω f) := by
    calc lsNormOmega s Ω u ^ (s - 1 + γ)
        ≤ C * ∫ x in Ω, conjPairingPow s (u x) (N u x) := hN.bound
      _ ≤ C * ∫ x in Ω, conjPairingPow s (u x) (f x) :=
          mul_le_mul_of_nonneg_left hle hC.le
      _ ≤ C * (lsNormOmega s Ω u ^ (s - 1) * lsNormOmega s Ω f) :=
          mul_le_mul_of_nonneg_left (integral_conjPairingPow_le_holder hN.one_le hu hf) hC.le
      _ = lsNormOmega s Ω u ^ (s - 1) * (C * lsNormOmega s Ω f) := by ring
  rcases eq_or_lt_of_le (lsNormOmega_nonneg s Ω u) with hu0 | hu_pos
  · rw [← hu0, Real.zero_rpow hN.gamma_pos.ne']
    exact mul_nonneg hC.le (lsNormOmega_nonneg s Ω f)
  · rw [Real.rpow_add hu_pos] at hbound
    exact le_of_mul_le_mul_left hbound (Real.rpow_pos_of_pos hu_pos (s - 1))

end CoerciveEnergy

section ConcreteOperators

section DivergenceBase

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Basis-independent Fréchet divergence `div F x = tr (Df x)` of a vector field `F : E → E`. -/
def vecDivergence (F : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E)

/-- Definitional formula for `PDE.vecDivergence`. -/
theorem vecDivergence_def (F : E → E) (x : E) :
    vecDivergence F x = LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) := by
  rfl

@[simp]
theorem vecDivergence_zero (x : E) : vecDivergence (0 : E → E) x = 0 := by
  simp [vecDivergence_def]

/-- Riesz-type fractional porous-medium kernel `c₀ * ‖x‖ ^ (-(finrank ℝ E - 2 * σ))`. -/
def fracPorousMediumKernel (c₀ σ : ℝ) (x : E) : ℝ :=
  c₀ * ‖x‖ ^ (-((Module.finrank ℝ E : ℝ) - 2 * σ))

/-- Definitional formula for `PDE.fracPorousMediumKernel`. -/
theorem fracPorousMediumKernel_def (c₀ σ : ℝ) (x : E) :
    fracPorousMediumKernel c₀ σ x = c₀ * ‖x‖ ^ (-((Module.finrank ℝ E : ℝ) - 2 * σ)) := by
  rfl

@[simp]
theorem fracPorousMediumKernel_neg (c₀ σ : ℝ) (x : E) :
    fracPorousMediumKernel c₀ σ (-x) = fracPorousMediumKernel c₀ σ x := by
  simp [fracPorousMediumKernel_def, norm_neg]

/-- Nonnegativity of `PDE.fracPorousMediumKernel` when `0 ≤ c₀`. -/
theorem fracPorousMediumKernel_nonneg {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (σ : ℝ) (x : E) :
    0 ≤ fracPorousMediumKernel c₀ σ x := by
  rw [fracPorousMediumKernel_def]
  exact mul_nonneg hc₀ (Real.rpow_nonneg (norm_nonneg x) _)

end DivergenceBase

section InnerProductOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Covariant magnetic differential `v ↦ Df(y)(v) - i ⟨A(y), v⟩ u(y)` as a continuous `ℝ`-linear
map `E →L[ℝ] ℂ`. -/
def covariantMagneticDeriv (A : E → E) (u : E → ℂ) (y : E) : E →L[ℝ] ℂ :=
  fderiv ℝ u y - (Complex.I * u y) • (Complex.ofRealCLM.comp (innerSL ℝ (A y)))

/-- Definitional formula for `PDE.covariantMagneticDeriv`. -/
theorem covariantMagneticDeriv_def (A : E → E) (u : E → ℂ) (y : E) :
    covariantMagneticDeriv A u y =
      fderiv ℝ u y - (Complex.I * u y) • (Complex.ofRealCLM.comp (innerSL ℝ (A y))) := by
  rfl

@[simp]
theorem covariantMagneticDeriv_apply (A : E → E) (u : E → ℂ) (y v : E) :
    covariantMagneticDeriv A u y v =
      fderiv ℝ u y v - Complex.I * ((⟪A y, v⟫_ℝ : ℝ) : ℂ) * u y := by
  rw [covariantMagneticDeriv_def]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    innerSL_apply_apply, smul_eq_mul]
  ring

@[simp]
theorem covariantMagneticDeriv_zero_pot (u : E → ℂ) (y : E) :
    covariantMagneticDeriv (0 : E → E) u y = fderiv ℝ u y := by
  ext v
  simp

@[simp]
theorem covariantMagneticDeriv_zero_fun (A : E → E) (y : E) :
    covariantMagneticDeriv A (0 : E → ℂ) y = 0 := by
  ext v
  simp

/-- Expansion of `PDE.vecDivergence` in any orthonormal basis of `E`. -/
theorem vecDivergence_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (F : E → E) (x : E) :
    vecDivergence F x = ∑ i, ⟪fderiv ℝ F x (b i), b i⟫_ℝ := by
  classical
  rw [vecDivergence_def, LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply, real_inner_comm]
  rw [b.repr_apply_apply]

end InnerProductOperators

section FiniteDimDifferentialOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Leibniz rule for `PDE.vecDivergence`: `div (χ • F) = χ * div F + Dχ (F)`. -/
theorem vecDivergence_smul {χ : E → ℝ} {F : E → E} {x : E}
    (hχ : DifferentiableAt ℝ χ x) (hF : DifferentiableAt ℝ F x) :
    vecDivergence (fun y ↦ χ y • F y) x = χ x * vecDivergence F x + fderiv ℝ χ x (F x) := by
  simpa [vecDivergence_def] using TauCeti.trace_fderiv_smul hχ hF

/-- Divergence of the gradient equals the Laplacian when `fderiv ℝ p` is differentiable at `x`. -/
theorem vecDivergence_gradient_eq_laplacian {p : E → ℝ} {x : E}
    (hp : DifferentiableAt ℝ (fderiv ℝ p) x) :
    vecDivergence (gradient p) x = Δ p x := by
  set b := stdOrthonormalBasis ℝ E
  rw [vecDivergence_eq_sum_orthonormalBasis b, TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hg : fderiv ℝ (gradient p) x =
      (toDual ℝ E).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ p) x) := by
    have heq : gradient p = fun y ↦ (toDual ℝ E).symm (fderiv ℝ p y) := rfl
    rw [heq]
    exact ((toDual ℝ E).symm.toContinuousLinearMap.hasFDerivAt.comp x hp.hasFDerivAt).fderiv
  have h1 : fderiv ℝ (gradient p) x (b i) =
      (toDual ℝ E).symm (fderiv ℝ (fderiv ℝ p) x (b i)) := by
    rw [hg, ContinuousLinearMap.comp_apply]
    rfl
  have h2 : fderiv ℝ (fun y ↦ fderiv ℝ p y (b i)) x (b i) =
      fderiv ℝ (fderiv ℝ p) x (b i) (b i) := by
    rw [fderiv_clm_apply hp (differentiableAt_const _)]
    simp
  rw [h1, h2, toDual_symm_apply]

/-- Basis-independent classical magnetic Laplacian `-(\nabla - i A)^2 u` on `E`:
`-tr(D(∇u - i A u)(x)) + i (∇u - i A u)(x)(A x)`. -/
def classicalMagneticOp (A : E → E) (u : E → ℂ) (x : E) : ℂ :=
  -TensorProduct.lift (fderiv ℝ (covariantMagneticDeriv A u) x).toLinearMap₁₂
      (InnerProductSpace.canonicalCovariantTensor E) +
    Complex.I * covariantMagneticDeriv A u x (A x)

/-- Definitional formula for `PDE.classicalMagneticOp`. -/
theorem classicalMagneticOp_def (A : E → E) (u : E → ℂ) (x : E) :
    classicalMagneticOp A u x =
      -TensorProduct.lift (fderiv ℝ (covariantMagneticDeriv A u) x).toLinearMap₁₂
          (InnerProductSpace.canonicalCovariantTensor E) +
        Complex.I * covariantMagneticDeriv A u x (A x) := by
  rfl

@[simp]
theorem classicalMagneticOp_zero_fun (A : E → E) (x : E) :
    classicalMagneticOp A (0 : E → ℂ) x = 0 := by
  have heq : covariantMagneticDeriv A (0 : E → ℂ) = 0 := by
    ext y v
    simp
  rw [classicalMagneticOp_def, heq]
  simp [canonicalCovariantTensor_eq_sum E (stdOrthonormalBasis ℝ E), lift.tmul]

/-- Unconditionally, at zero magnetic potential `A = 0`, `PDE.classicalMagneticOp` reduces to
`-Δ u x`. -/
theorem classicalMagneticOp_zero_pot (u : E → ℂ) (x : E) :
    classicalMagneticOp (0 : E → E) u x = -Δ u x := by
  have heq : covariantMagneticDeriv (0 : E → E) u = fderiv ℝ u := by
    ext y v
    simp
  rw [classicalMagneticOp_def, heq]
  simp only [Pi.zero_apply, map_zero, mul_zero, add_zero]
  rfl

/-- Orthonormal-basis expansion of `PDE.classicalMagneticOp` under differentiability of
`fderiv ℝ u` and `A` at `x`. -/
theorem classicalMagneticOp_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {A : E → E} {u : E → ℂ} {x : E}
    (hu : DifferentiableAt ℝ u x) (hu' : DifferentiableAt ℝ (fderiv ℝ u) x)
    (hA : DifferentiableAt ℝ A x) :
    classicalMagneticOp A u x =
      -∑ i, (fderiv ℝ (fun y ↦ covariantMagneticDeriv A u y (b i)) x (b i) -
        Complex.I * ((⟪A x, b i⟫_ℝ : ℝ) : ℂ) * covariantMagneticDeriv A u x (b i)) := by
  let Φ : E →L[ℝ] (E →L[ℝ] ℂ) :=
    (ContinuousLinearMap.compL ℝ E ℝ ℂ Complex.ofRealCLM).comp (innerSL ℝ)
  have hD_eq : covariantMagneticDeriv A u =
      fun y ↦ fderiv ℝ u y - (Complex.I * u y) • Φ (A y) := by
    ext y v
    simp [Φ]
    ring
  have hD_diff : DifferentiableAt ℝ (covariantMagneticDeriv A u) x := by
    rw [hD_eq]
    have h1 : DifferentiableAt ℝ (fun y ↦ Complex.I * u y) x :=
      (differentiableAt_const _).mul hu
    have h2 : DifferentiableAt ℝ (fun y ↦ Φ (A y)) x := Φ.differentiableAt.comp x hA
    exact hu'.sub (h1.smul h2)
  rw [classicalMagneticOp_def, canonicalCovariantTensor_eq_sum E b, map_sum]
  have hsum1 : ∑ i, TensorProduct.lift
      (fderiv ℝ (covariantMagneticDeriv A u) x).toLinearMap₁₂ (b i ⊗ₜ[ℝ] b i) =
      ∑ i, fderiv ℝ (fun y ↦ covariantMagneticDeriv A u y (b i)) x (b i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lift.tmul, ContinuousLinearMap.toLinearMap₁₂_apply,
      fderiv_clm_apply hD_diff (differentiableAt_const _)]
    simp
  have hsum2 : covariantMagneticDeriv A u x (A x) =
      ∑ i, ((⟪A x, b i⟫_ℝ : ℝ) : ℂ) * covariantMagneticDeriv A u x (b i) := by
    conv_lhs => rw [← b.sum_repr' (A x)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Complex.real_smul, real_inner_comm]
  rw [hsum1, hsum2, Finset.mul_sum, Finset.sum_sub_distrib]
  have hmul : ∑ i, Complex.I * (((⟪A x, b i⟫_ℝ : ℝ) : ℂ) * covariantMagneticDeriv A u x (b i)) =
      ∑ i, Complex.I * ((⟪A x, b i⟫_ℝ : ℝ) : ℂ) * covariantMagneticDeriv A u x (b i) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hmul]
  ring

/-- Full basis-independent expansion of `PDE.classicalMagneticOp`:
`-(\nabla - i A)^2 u = -Δ u + ‖A‖^2 u + i (2 Du(A) + (div A) u)`. -/
theorem classicalMagneticOp_eq {A : E → E} {u : E → ℂ} {x : E}
    (hu : DifferentiableAt ℝ u x) (hu' : DifferentiableAt ℝ (fderiv ℝ u) x)
    (hA : DifferentiableAt ℝ A x) :
    classicalMagneticOp A u x =
      -Δ u x + ((‖A x‖ ^ 2 : ℝ) : ℂ) * u x +
        Complex.I * (2 * fderiv ℝ u x (A x) + ((vecDivergence A x : ℝ) : ℂ) * u x) := by
  set b := stdOrthonormalBasis ℝ E
  rw [classicalMagneticOp_eq_sum_orthonormalBasis b hu hu' hA]
  have hterm : ∀ i, fderiv ℝ (fun y ↦ covariantMagneticDeriv A u y (b i)) x (b i) =
      fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) x (b i) -
        Complex.I * (((⟪fderiv ℝ A x (b i), b i⟫_ℝ : ℝ) : ℂ) * u x +
          ((⟪A x, b i⟫_ℝ : ℝ) : ℂ) * fderiv ℝ u x (b i)) := fun i ↦ by
    have heq : (fun y ↦ covariantMagneticDeriv A u y (b i)) =
        (fun y ↦ fderiv ℝ u y (b i)) -
          fun y ↦ Complex.I * (((fun z ↦ ((⟪A z, b i⟫_ℝ : ℝ) : ℂ)) * u) y) := by
      ext y
      simp only [Pi.sub_apply, Pi.mul_apply, covariantMagneticDeriv_apply]
      ring
    have h1 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y (b i)) x :=
      hu'.clm_apply (differentiableAt_const _)
    have hd2 : HasFDerivAt (fun y ↦ ((⟪A y, b i⟫_ℝ : ℝ) : ℂ))
        (Complex.ofRealCLM.comp ((innerSL ℝ (b i)).comp (fderiv ℝ A x))) x := by
      have h' : (fun y ↦ ((⟪A y, b i⟫_ℝ : ℝ) : ℂ)) =
          fun y ↦ Complex.ofRealCLM ((innerSL ℝ (b i)) (A y)) := by
        ext y
        simp [real_inner_comm]
      rw [h']
      exact (Complex.ofRealCLM.hasFDerivAt.comp x
        ((innerSL ℝ (b i)).hasFDerivAt.comp x hA.hasFDerivAt))
    have hprod := (hd2.mul hu.hasFDerivAt).const_mul Complex.I
    rw [heq, (h1.hasFDerivAt.sub hprod).fderiv]
    simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm (b i)]
    ring
  simp_rw [hterm, covariantMagneticDeriv_apply]
  have hΔ : ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) x (b i) = Δ u x :=
    (TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hu').symm
  have hdiv : ∑ i, ⟪fderiv ℝ A x (b i), b i⟫_ℝ = vecDivergence A x :=
    (vecDivergence_eq_sum_orthonormalBasis b A x).symm
  have hAu : ∑ i, ((⟪A x, b i⟫_ℝ : ℝ) : ℂ) * fderiv ℝ u x (b i) = fderiv ℝ u x (A x) := by
    conv_rhs => rw [← b.sum_repr' (A x)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Complex.real_smul, real_inner_comm]
  have hAA : ∑ i, ⟪A x, b i⟫_ℝ * ⟪A x, b i⟫_ℝ = ‖A x‖ ^ 2 := by
    simpa [real_inner_comm _ (A x), real_inner_self_eq_norm_sq] using
      b.sum_inner_mul_inner (A x) (A x)
  have hsum_expand :
      ∑ i, (fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) x (b i) -
        Complex.I * (((⟪fderiv ℝ A x (b i), b i⟫_ℝ : ℝ) : ℂ) * u x +
          ((⟪A x, b i⟫_ℝ : ℝ) : ℂ) * fderiv ℝ u x (b i)) -
        Complex.I * ((⟪A x, b i⟫_ℝ : ℝ) : ℂ) *
          (fderiv ℝ u x (b i) - Complex.I * ((⟪A x, b i⟫_ℝ : ℝ) : ℂ) * u x)) =
      (∑ i, fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) x (b i)) -
        Complex.I * (((∑ i, ⟪fderiv ℝ A x (b i), b i⟫_ℝ : ℝ) : ℂ) * u x +
          2 * ∑ i, ((⟪A x, b i⟫_ℝ : ℝ) : ℂ) * fderiv ℝ u x (b i)) -
        (((∑ i, ⟪A x, b i⟫_ℝ * ⟪A x, b i⟫_ℝ : ℝ) : ℂ) * u x) := by
    have hrew : ∀ i,
        (fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) x (b i) -
          Complex.I * (((⟪fderiv ℝ A x (b i), b i⟫_ℝ : ℝ) : ℂ) * u x +
            ((⟪A x, b i⟫_ℝ : ℝ) : ℂ) * fderiv ℝ u x (b i)) -
          Complex.I * ((⟪A x, b i⟫_ℝ : ℝ) : ℂ) *
            (fderiv ℝ u x (b i) - Complex.I * ((⟪A x, b i⟫_ℝ : ℝ) : ℂ) * u x)) =
        fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) x (b i) -
          (Complex.I * ((⟪fderiv ℝ A x (b i), b i⟫_ℝ : ℝ) : ℂ) * u x +
            2 * Complex.I * (((⟪A x, b i⟫_ℝ : ℝ) : ℂ) * fderiv ℝ u x (b i))) -
          (((⟪A x, b i⟫_ℝ * ⟪A x, b i⟫_ℝ : ℝ) : ℂ) * u x) := fun i ↦ by
      push_cast
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (⟪A x, b i⟫_ℝ : ℂ) ^ 2 * u x * hI2
    simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.mul_sum]
    push_cast
    ring
  rw [hsum_expand, hΔ, hdiv, hAu, hAA]
  ring

end FiniteDimDifferentialOperators

section MeasureOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Fractional porous-medium pressure potential
`p(x) = ∫ y, u(y) * PDE.fracPorousMediumKernel c₀ σ (x - y)`. -/
def fracPorousMediumPotential (c₀ σ : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  ∫ y : E, u y * fracPorousMediumKernel c₀ σ (x - y)

/-- Definitional formula for `PDE.fracPorousMediumPotential`. -/
theorem fracPorousMediumPotential_def (c₀ σ : ℝ) (u : E → ℝ) (x : E) :
    fracPorousMediumPotential c₀ σ u x = ∫ y : E, u y * fracPorousMediumKernel c₀ σ (x - y) := by
  rfl

@[simp]
theorem fracPorousMediumPotential_zero (c₀ σ : ℝ) (x : E) :
    fracPorousMediumPotential c₀ σ (0 : E → ℝ) x = 0 := by
  simp [fracPorousMediumPotential_def]

/-- Integrability of the fractional porous-medium potential kernel against continuous compactly
supported functions whenever `0 < σ`. -/
theorem integrable_fracPorousMediumPotential_integrand {c₀ σ : ℝ} (hσ : 0 < σ) {u : E → ℝ}
    (hu : Continuous u) (hc : HasCompactSupport u) (x : E) :
    Integrable (fun y : E ↦ u y * fracPorousMediumKernel c₀ σ (x - y)) volume := by
  obtain ⟨U₀, hU₀⟩ := hu.bounded_above_of_compact_support hc
  obtain ⟨R, hR⟩ := hc.isBounded.subset_ball x
  have hker : IntegrableOn (fun y : E ↦ ‖x - y‖ ^ (2 * σ - (Module.finrank ℝ E : ℝ)))
      (ball x R) volume :=
    TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) (by linarith) x
  have hmeas : AEStronglyMeasurable (fun y : E ↦ u y * fracPorousMediumKernel c₀ σ (x - y))
      volume := by
    have h1 : Measurable (fun y : E ↦ ‖x - y‖ ^ (-((Module.finrank ℝ E : ℝ) - 2 * σ))) :=
      (continuous_const.sub continuous_id).norm.measurable.pow_const _
    refine (hu.aestronglyMeasurable.mul (h1.const_mul c₀).aestronglyMeasurable).congr
      (.of_forall fun y ↦ ?_)
    simp [fracPorousMediumKernel_def]
  have hsupp : Function.support (fun y : E ↦ u y * fracPorousMediumKernel c₀ σ (x - y)) ⊆
      ball x R := by
    intro y hy
    apply hR
    apply subset_tsupport u
    intro hu0
    apply hy
    simp [hu0]
  rw [← integrableOn_iff_integrable_of_support_subset hsupp]
  refine (hker.const_mul (|c₀| * U₀)).mono' hmeas.restrict (.of_forall fun y ↦ ?_)
  rw [fracPorousMediumKernel_def, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    show -((Module.finrank ℝ E : ℝ) - 2 * σ) = 2 * σ - (Module.finrank ℝ E : ℝ) by ring]
  calc |u y| * (|c₀| * ‖x - y‖ ^ (2 * σ - (Module.finrank ℝ E : ℝ)))
      ≤ U₀ * (|c₀| * ‖x - y‖ ^ (2 * σ - (Module.finrank ℝ E : ℝ))) :=
        mul_le_mul_of_nonneg_right (hU₀ y) (by positivity)
    _ = |c₀| * U₀ * ‖x - y‖ ^ (2 * σ - (Module.finrank ℝ E : ℝ)) := by ring

/-- Fractional porous-medium operator `-div (u ∇p)` with pressure
`p = PDE.fracPorousMediumPotential c₀ σ u`. -/
def fracPorousMediumOp (c₀ σ : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  -vecDivergence (fun y ↦ u y • gradient (fracPorousMediumPotential c₀ σ u) y) x

/-- Definitional formula for `PDE.fracPorousMediumOp`. -/
theorem fracPorousMediumOp_def (c₀ σ : ℝ) (u : E → ℝ) (x : E) :
    fracPorousMediumOp c₀ σ u x =
      -vecDivergence (fun y ↦ u y • gradient (fracPorousMediumPotential c₀ σ u) y) x := by
  rfl

@[simp]
theorem fracPorousMediumOp_zero (c₀ σ : ℝ) (x : E) :
    fracPorousMediumOp c₀ σ (0 : E → ℝ) x = 0 := by
  simp [fracPorousMediumOp_def, vecDivergence_def]

/-- Product-rule expansion of `PDE.fracPorousMediumOp` for differentiable `u` and $C^2$ pressure
potential `p = PDE.fracPorousMediumPotential c₀ σ u`:
`-div (u ∇p) = -(u Δp + ⟪∇u, ∇p⟫)`. -/
theorem fracPorousMediumOp_eq_neg_mul_laplacian_sub_inner_gradient {c₀ σ : ℝ} {u : E → ℝ} {x : E}
    (hu : DifferentiableAt ℝ u x)
    (hp : DifferentiableAt ℝ (fderiv ℝ (fracPorousMediumPotential c₀ σ u)) x) :
    fracPorousMediumOp c₀ σ u x =
      -(u x * Δ (fracPorousMediumPotential c₀ σ u) x +
        ⟪gradient u x, gradient (fracPorousMediumPotential c₀ σ u) x⟫_ℝ) := by
  set p := fracPorousMediumPotential c₀ σ u
  have hg : DifferentiableAt ℝ (gradient p) x := by
    have heq : gradient p = fun y ↦ (toDual ℝ E).symm (fderiv ℝ p y) := rfl
    rw [heq]
    exact (toDual ℝ E).symm.toContinuousLinearMap.differentiableAt.comp x hp
  rw [fracPorousMediumOp_def, vecDivergence_smul hu hg, vecDivergence_gradient_eq_laplacian hp,
    ← inner_gradient_left]

/-- Classical Kirchhoff operator `m (∫_Ω ‖∇u‖^2) * (-Δ u x)`. -/
def kirchhoffOp (m : ℝ → ℝ) (Ω : Set E) (u : E → ℝ) (x : E) : ℝ :=
  m (∫ y in Ω, ‖gradient u y‖ ^ 2) * (-(Δ u x))

/-- Definitional formula for `PDE.kirchhoffOp`. -/
theorem kirchhoffOp_def (m : ℝ → ℝ) (Ω : Set E) (u : E → ℝ) (x : E) :
    kirchhoffOp m Ω u x = m (∫ y in Ω, ‖gradient u y‖ ^ 2) * (-(Δ u x)) := by
  rfl

@[simp]
theorem kirchhoffOp_zero (m : ℝ → ℝ) (Ω : Set E) (x : E) :
    kirchhoffOp m Ω (0 : E → ℝ) x = 0 := by
  have hΔ : Δ (0 : E → ℝ) x = 0 := by
    simp [TauCeti.laplacian_eq_traceL]
  simp [kirchhoffOp_def, hΔ]

/-- Equivalent form of `PDE.kirchhoffOp` replacing `‖gradient u y‖` with `‖fderiv ℝ u y‖`. -/
theorem kirchhoffOp_eq_fderiv (m : ℝ → ℝ) (Ω : Set E) (u : E → ℝ) (x : E) :
    kirchhoffOp m Ω u x = m (∫ y in Ω, ‖fderiv ℝ u y‖ ^ 2) * (-(Δ u x)) := by
  rw [kirchhoffOp_def]
  congr 2
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  have hnorm : ‖gradient u y‖ = ‖fderiv ℝ u y‖ := by
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
  rw [hnorm]

/-- Oddness in `u` of `PDE.kirchhoffOp`. -/
theorem kirchhoffOp_neg (m : ℝ → ℝ) (Ω : Set E) (u : E → ℝ) (x : E) :
    kirchhoffOp m Ω (-u) x = -kirchhoffOp m Ω u x := by
  rw [kirchhoffOp_eq_fderiv, kirchhoffOp_eq_fderiv]
  have hfd : (fun y ↦ ‖fderiv ℝ (-u) y‖ ^ 2) = fun y ↦ ‖fderiv ℝ u y‖ ^ 2 := by
    ext y
    simp [fderiv_neg]
  have hΔ : Δ (-u) x = -Δ u x := by
    simp [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_neg]
  rw [hfd, hΔ]
  ring

/-- Constant mobility specialization of `PDE.kirchhoffOp`. -/
theorem kirchhoffOp_const_mobility (c : ℝ) (Ω : Set E) (u : E → ℝ) (x : E) :
    kirchhoffOp (fun _ ↦ c) Ω u x = -c * Δ u x := by
  rw [kirchhoffOp_def]
  ring

/-- Fractional Kirchhoff squared energy `(TauCeti.gagliardoEnergy 2 σ Set.univ u).toReal`. -/
def fracKirchhoffEnergySq (σ : ℝ) (u : E → ℝ) : ℝ :=
  (TauCeti.gagliardoEnergy 2 σ Set.univ u).toReal

/-- Definitional formula for `PDE.fracKirchhoffEnergySq`. -/
theorem fracKirchhoffEnergySq_def (σ : ℝ) (u : E → ℝ) :
    fracKirchhoffEnergySq σ u = (TauCeti.gagliardoEnergy 2 σ Set.univ u).toReal := by
  rfl

/-- Nonnegativity of `PDE.fracKirchhoffEnergySq`. -/
theorem fracKirchhoffEnergySq_nonneg (σ : ℝ) (u : E → ℝ) : 0 ≤ fracKirchhoffEnergySq σ u :=
  ENNReal.toReal_nonneg

@[simp]
theorem fracKirchhoffEnergySq_zero (σ : ℝ) : fracKirchhoffEnergySq σ (0 : E → ℝ) = 0 := by
  simp [fracKirchhoffEnergySq_def, TauCeti.gagliardoEnergy_zero (by norm_num : (0 : ℝ) < 2)]

/-- Integral representation of `PDE.fracKirchhoffEnergySq` when the Gagliardo energy is finite
and `u` is a.e. strongly measurable. -/
theorem fracKirchhoffEnergySq_eq_integral {σ : ℝ} {u : E → ℝ}
    (hu_meas : AEStronglyMeasurable u volume)
    (hu_fin : TauCeti.gagliardoEnergy 2 σ Set.univ u ≠ ⊤) :
    fracKirchhoffEnergySq σ u =
      ∫ x : E, ∫ y : E, |u x - u y| ^ 2 / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * σ) := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * σ
  set F : E × E → ℝ := fun p ↦ |u p.1 - u p.2| ^ 2 / ‖p.1 - p.2‖ ^ α
  have hF_nn : ∀ p : E × E, 0 ≤ F p := fun p ↦ by
    dsimp only [F]
    exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
    have hdiff : AEStronglyMeasurable (fun p : E × E ↦ u p.1 - u p.2) (volume.prod volume) :=
      (hu_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
        (hu_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hnum : AEStronglyMeasurable (fun p : E × E ↦ |u p.1 - u p.2| ^ 2)
        (volume.prod volume) :=
      ((continuous_abs.comp_aestronglyMeasurable hdiff).pow 2)
    have hden : Measurable (fun p : E × E ↦ (‖p.1 - p.2‖ ^ α)⁻¹) :=
      ((continuous_fst.sub continuous_snd).norm.measurable.pow_const α).inv
    refine (hnum.mul hden.aestronglyMeasurable).congr (.of_forall fun p ↦ ?_)
    exact (div_eq_mul_inv _ _).symm
  have hofReal : ∀ p : E × E, ENNReal.ofReal (F p) =
      ‖u p.1 - u p.2‖ₑ ^ (2 : ℝ) / ‖p.1 - p.2‖ₑ ^ α := fun p ↦ by
    by_cases hp : p.1 = p.2
    · simp [F, hp, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
    · have hnp : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
      have hden_pos : 0 < ‖p.1 - p.2‖ ^ α := Real.rpow_pos_of_pos hnp _
      dsimp only [F]
      rw [ENNReal.ofReal_div_of_pos hden_pos, ← Real.norm_eq_abs, ← Real.rpow_two,
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_rpow_of_pos hnp, ofReal_norm, ofReal_norm]
  have hG : TauCeti.gagliardoEnergy 2 σ Set.univ u =
      ∫⁻ p : E × E, ENNReal.ofReal (F p) ∂(volume.prod volume) := by
    rw [TauCeti.gagliardoEnergy_def, Measure.restrict_univ,
      lintegral_prod _ hF_meas.aemeasurable.ennreal_ofReal]
    refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
    exact (hofReal (x, y)).symm
  have hF_fin : HasFiniteIntegral F (volume.prod volume) := by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hF_nn), ← hG]
    exact lt_top_iff_ne_top.mpr hu_fin
  have hF_int : Integrable F (volume.prod volume) := ⟨hF_meas, hF_fin⟩
  rw [fracKirchhoffEnergySq_def, hG,
    ← ofReal_integral_eq_lintegral_ofReal hF_int (.of_forall hF_nn),
    ENNReal.toReal_ofReal (integral_nonneg hF_nn), integral_prod F hF_int]

/-- Fractional Kirchhoff operator
`-M(fracKirchhoffEnergySq σ u) * ∫ y, (u (x + y) + u (x - y) - 2 * u x) / ‖y‖ ^ (n + 2σ)`. -/
def fracKirchhoffOp (M : ℝ → ℝ) (σ : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  -M (fracKirchhoffEnergySq σ u) *
    ∫ y : E, (u (x + y) + u (x - y) - 2 * u x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * σ)

/-- Definitional formula for `PDE.fracKirchhoffOp`. -/
theorem fracKirchhoffOp_def (M : ℝ → ℝ) (σ : ℝ) (u : E → ℝ) (x : E) :
    fracKirchhoffOp M σ u x =
      -M (fracKirchhoffEnergySq σ u) *
        ∫ y : E, (u (x + y) + u (x - y) - 2 * u x) /
          ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * σ) := by
  rfl

@[simp]
theorem fracKirchhoffOp_zero (M : ℝ → ℝ) (σ : ℝ) (x : E) :
    fracKirchhoffOp M σ (0 : E → ℝ) x = 0 := by
  simp [fracKirchhoffOp_def]

/-- Normalization bridge between `PDE.fracKirchhoffOp` and
`TauCeti.RealFracSobolev.fracLaplacianPointwise`. -/
theorem fracLaplacianPointwise_mul_eq_const_mul_fracKirchhoffOp
    (M : ℝ → ℝ) (σ : ℝ) (u : E → ℝ) (x : E) :
    M (fracKirchhoffEnergySq σ u) * TauCeti.RealFracSobolev.fracLaplacianPointwise σ u x =
      (MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * σ) / 2) *
        fracKirchhoffOp M σ u x := by
  rw [TauCeti.RealFracSobolev.fracLaplacianPointwise_def, fracKirchhoffOp_def]
  ring

/-- Pointwise bridge expressing `PDE.fracKirchhoffOp` in terms of
`TauCeti.RealFracSobolev.fracLaplacianPointwise` for `0 < σ < 1`. -/
theorem fracKirchhoffOp_eq_fracLaplacianPointwise {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (M : ℝ → ℝ) (u : E → ℝ) (x : E) :
    fracKirchhoffOp M σ u x =
      (2 / MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * σ)) *
        M (fracKirchhoffEnergySq σ u) * TauCeti.RealFracSobolev.fracLaplacianPointwise σ u x := by
  have hc_pos : 0 < MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * σ) :=
    MeasureTheory.fractionalKernelConst_pos (Module.finrank ℝ E) (by linarith) (by linarith)
  rw [mul_assoc, fracLaplacianPointwise_mul_eq_const_mul_fracKirchhoffOp]
  field_simp [hc_pos.ne']

/-- Unit-factor fractional magnetic operator
`(1 / 2) * PaperLib.MagneticSobolev.magneticFracLaplacian σ A u x`. -/
def fracMagneticOp (σ : ℝ) (A : E → E) (u : E → ℂ) (x : E) : ℂ :=
  (1 / 2 : ℂ) * PaperLib.MagneticSobolev.magneticFracLaplacian σ A u x

/-- Definitional formula for `PDE.fracMagneticOp`. -/
theorem fracMagneticOp_def (σ : ℝ) (A : E → E) (u : E → ℂ) (x : E) :
    fracMagneticOp σ A u x =
      (1 / 2 : ℂ) * PaperLib.MagneticSobolev.magneticFracLaplacian σ A u x := by
  rfl

@[simp]
theorem fracMagneticOp_zero (σ : ℝ) (A : E → E) (x : E) :
    fracMagneticOp σ A (0 : E → ℂ) x = 0 := by
  simp [fracMagneticOp_def, PaperLib.MagneticSobolev.magneticFracLaplacian_def]

/-- Normalization bridge between `TauCeti.RealFracSobolev.fracLaplacianPointwiseC` and
`PDE.fracMagneticOp` at zero magnetic potential `A = 0`. -/
theorem fracLaplacianPointwiseC_eq_const_mul_fracMagneticOp_zero
    (σ : ℝ) (u : E → ℂ) (x : E) :
    TauCeti.RealFracSobolev.fracLaplacianPointwiseC σ u x =
      ((MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * σ) : ℝ) : ℂ) *
        fracMagneticOp σ 0 u x := by
  rw [PaperLib.MagneticSobolev.fracLaplacianPointwiseC_eq_const_mul_magneticFracLaplacian_zero,
    fracMagneticOp_def]
  push_cast
  ring

/-- Cauchy principal-value convergence of the truncated integral
`∫_{E \ B(x, ε)} (u(x) - Φ_A(x, y) u(y)) / ‖x - y‖^{n + 2σ} dy` to `PDE.fracMagneticOp σ A u x`
as `ε → 0⁺` for `0 < σ < 1`, `A ∈ C¹`, and `u ∈ C²_c`. -/
theorem tendsto_fracMagneticOp_eps {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    {A : E → E} (hA : ContDiff ℝ 1 A) {u : E → ℂ} (hu : ContDiff ℝ 2 u)
    (hc : HasCompactSupport u) (x : E) :
    Tendsto
      (fun ε ↦ ∫ y in (Metric.ball x ε)ᶜ,
        (u x - PaperLib.MagneticSobolev.magneticPhase A x y * u y) /
          ((‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * σ) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (fracMagneticOp σ A u x)) := by
  have ht :=
    (PaperLib.MagneticSobolev.tendsto_magneticFracLaplacianEps hσ₀ hσ₁ hA hu hc x).const_mul
      (1 / 2 : ℂ)
  rw [← fracMagneticOp_def] at ht
  refine ht.congr' (.of_forall fun ε ↦ ?_)
  rw [PaperLib.MagneticSobolev.magneticFracLaplacianEps_def]
  ring

end MeasureOperators

end ConcreteOperators

section Witnesses

/-- Guarded pairing benchmark: at `z = 0, s = 1`, `PDE.conjPairingPow` returns `0` (avoiding
`0 ^ (-1)`), while at `z = 1 + I, w = 2 - I, s = 2`, it returns `1`. -/
theorem conjPairingPow_guard_witness :
    conjPairingPow 1 0 (3 + 4 * Complex.I) = 0 ∧
      conjPairingPow 2 (1 + Complex.I) (2 - Complex.I) = 1 := by
  refine ⟨conjPairingPow_zero_left _ _, ?_⟩
  have hnz : (1 + Complex.I : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
  rw [conjPairingPow_of_ne_zero hnz]
  norm_num [Complex.mul_re]

/-- Non-vacuity witness for `PDE.HasCoerciveEnergy`: the identity operator on `(0, 1) ⊆ ℝ` with
`s = 2`, `γ = 1`, `C = 1`, and `u(x) = x` satisfies `PDE.HasCoerciveEnergy` with strictly positive
$L^2$ norm. -/
theorem hasCoerciveEnergy_witness :
    let Ω : Set ℝ := Set.Ioo (0 : ℝ) 1
    let u : ℝ → ℂ := fun x ↦ (x : ℂ)
    HasCoerciveEnergy id 2 1 1 Ω u ∧ 0 < lsNormOmega 2 Ω u := by
  intro Ω u
  have hs : (1 : ℝ) ≤ 2 := by norm_num
  have hγ : (0 : ℝ) < 1 := zero_lt_one
  have hC : (0 : ℝ) < 1 := zero_lt_one
  have heq : (fun x : ℝ ↦ conjPairingPow 2 (u x) (u x)) = fun x : ℝ ↦ ‖u x‖ ^ (2 : ℝ) := by
    ext x
    exact conjPairingPow_self_of_pos (by norm_num) (u x)
  have hcoerc : HasCoerciveEnergy id 2 1 1 Ω u := by
    rw [hasCoerciveEnergy_iff]
    refine ⟨hs, hγ, hC, ?_⟩
    simp only [id_eq]
    rw [show (2 : ℝ) - 1 + 1 = 2 by ring, lsNormOmega_rpow (by norm_num) Ω u, one_mul, heq]
  have hpos_int : 0 < ∫ x in Ω, ‖u x‖ ^ (2 : ℝ) := by
    have hcongr : (fun x : ℝ ↦ ‖u x‖ ^ (2 : ℝ)) = fun x : ℝ ↦ x ^ 2 := by
      ext x
      simp [u]
    rw [hcongr]
    have hcont : Continuous (fun x : ℝ ↦ x ^ 2) := continuous_pow 2
    have hint : IntegrableOn (fun x : ℝ ↦ x ^ 2) Ω volume :=
      (hcont.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hpos_open : 0 < ∫ x in Ω, x ^ 2 := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun x ↦ sq_nonneg x) hint]
      have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Function.support (fun x : ℝ ↦ x ^ 2) ∩ Ω := by
        intro x hx
        exact ⟨by simp [hx.1.ne'], hx⟩
      have hvol : 0 < volume (Set.Ioo (0 : ℝ) 1) := by simp
      exact hvol.trans_le (measure_mono hsub)
    exact hpos_open
  refine ⟨hcoerc, ?_⟩
  rw [lsNormOmega_def]
  exact Real.rpow_pos_of_pos hpos_int (1 / 2)

/-- Negative sharpness witness: the zero operator fails `PDE.HasCoerciveEnergy` on `(0, 1) ⊆ ℝ`
for the constant unit function `u = 1`. -/
theorem not_hasCoerciveEnergy_zeroOp_witness :
    ¬ HasCoerciveEnergy (fun _ _ ↦ (0 : ℂ)) 2 1 1 (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)) := by
  intro h
  have hb := h.bound
  rw [show (2 : ℝ) - 1 + 1 = 2 by ring, lsNormOmega_rpow (by norm_num) _ _] at hb
  simp only [conjPairingPow_zero_right, integral_zero, mul_zero] at hb
  have h1 : ∫ x in Set.Ioo (0 : ℝ) 1, ‖(1 : ℂ)‖ ^ (2 : ℝ) = 1 := by
    simp
  linarith

/-- Non-vacuity witness for `PDE.kirchhoffOp`: for `u = Real.sin` on `Ω = Set.Ioo 0 Real.pi` with
mobility `m(t) = 1 + t`, `PDE.kirchhoffOp m Ω Real.sin x > 0` for every
`x ∈ Set.Ioo 0 Real.pi`. -/
theorem kirchhoffOp_sin_witness {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) Real.pi) :
    0 < kirchhoffOp (fun t ↦ 1 + t) (Set.Ioo (0 : ℝ) Real.pi) Real.sin x := by
  rw [kirchhoffOp_def]
  have hΔ : Δ Real.sin x = -Real.sin x := by
    rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv Real.sin = Real.cos := by ext y; exact Real.hasDerivAt_sin y |>.deriv
    have hd2 : deriv Real.cos = fun y ↦ -Real.sin y := by
      ext y; exact Real.hasDerivAt_cos y |>.deriv
    rw [hd1, hd2]
  have hm : 0 < 1 + ∫ y in Set.Ioo (0 : ℝ) Real.pi, ‖gradient Real.sin y‖ ^ 2 := by
    have hnn : 0 ≤ ∫ y in Set.Ioo (0 : ℝ) Real.pi, ‖gradient Real.sin y‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    linarith
  have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  rw [hΔ, neg_neg]
  exact mul_pos hm hsin

/-- Gauge-covariance and sign witness for `PDE.classicalMagneticOp`: on `ℝ` with constant vector
potential `A(x) = a`, the plane wave `u(x) = Complex.exp (I * a * x)` satisfies
`PDE.classicalMagneticOp (fun _ ↦ a) u x = 0`. -/
theorem classicalMagneticOp_exp_gauge_witness (a x : ℝ) :
    classicalMagneticOp (fun _ : ℝ ↦ a)
      (fun y : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (y : ℂ))) x = 0 := by
  set u : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * (a : ℂ) * (y : ℂ))
  have hcd : ContDiff ℝ 2 u := by
    have hlin : ContDiff ℝ 2 (fun y : ℝ ↦ Complex.I * (a : ℂ) * (y : ℂ)) :=
      (contDiff_const.mul Complex.ofRealCLM.contDiff)
    exact Complex.contDiff_exp.comp hlin
  have hu : DifferentiableAt ℝ u x := hcd.differentiable (by norm_num) x
  have hu' : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hcd.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).differentiable (by norm_num) x
  have hA : DifferentiableAt ℝ (fun _ : ℝ ↦ a) x := differentiableAt_const a
  rw [classicalMagneticOp_eq hu hu' hA]
  have hderiv : ∀ y : ℝ, HasDerivAt u (Complex.I * (a : ℂ) * u y) y := fun y ↦ by
    have hlin : HasDerivAt (fun z : ℝ ↦ Complex.I * (a : ℂ) * (z : ℂ))
        (Complex.I * (a : ℂ)) y := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * (a : ℂ))
    exact ((Complex.hasDerivAt_exp (Complex.I * (a : ℂ) * (y : ℂ))).comp y hlin).congr_deriv
      (by dsimp only [u]; ring)
  have hfd_a : fderiv ℝ u x a = Complex.I * (a : ℂ) * u x * (a : ℂ) := by
    rw [(hderiv x).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
      Complex.real_smul]
    ring
  have hΔ : Δ u x = -((a : ℂ) ^ 2 * u x) := by
    rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv u = fun y ↦ Complex.I * (a : ℂ) * u y := by
      ext y
      exact (hderiv y).deriv
    have hd2 : deriv (fun y ↦ Complex.I * (a : ℂ) * u y) x =
        Complex.I * (a : ℂ) * (Complex.I * (a : ℂ) * u x) :=
      ((hderiv x).const_mul (Complex.I * (a : ℂ))).deriv
    rw [hd1, hd2]
    linear_combination (a : ℂ) ^ 2 * u x * Complex.I_sq
  have hdiv : vecDivergence (fun _ : ℝ ↦ a) x = 0 := by
    rw [vecDivergence_def, show (fun _ : ℝ ↦ a) = Function.const ℝ a from rfl, fderiv_const]
    simp
  rw [hΔ, hfd_a, hdiv]
  simp only [Real.norm_eq_abs, sq_abs, Complex.ofReal_pow, Complex.ofReal_zero, zero_mul,
    add_zero]
  linear_combination 2 * (a : ℂ) ^ 2 * u x * Complex.I_sq

/-- Principal-value convergence witness for `PDE.fracMagneticOp`: for `σ = 1 / 2`, constant
potential `A = fun _ ↦ (1 : ℝ)`, and a smooth compactly supported bump `u`, the truncated
principal-value integral converges to `PDE.fracMagneticOp (1 / 2) A u 0`. -/
theorem fracMagneticOp_bump_witness :
    let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let u : ℝ → ℂ := fun y ↦ (b y : ℂ)
    let A : ℝ → ℝ := fun _ ↦ 1
    Tendsto
      (fun ε ↦ ∫ y in (Metric.ball (0 : ℝ) ε)ᶜ,
        (u 0 - PaperLib.MagneticSobolev.magneticPhase A 0 y * u y) /
          ((‖(0 : ℝ) - y‖ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * (1 / 2 : ℝ)) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (fracMagneticOp (1 / 2) A u 0)) := by
  intro b u A
  have hA : ContDiff ℝ 1 A := contDiff_const
  have hu : ContDiff ℝ 2 u := Complex.ofRealCLM.contDiff.comp (b.contDiff (n := 2))
  have hc : HasCompactSupport u := b.hasCompactSupport.comp_left Complex.ofReal_zero
  exact tendsto_fracMagneticOp_eps (by norm_num) (by norm_num) hA hu hc 0

end Witnesses

end PDE

end
