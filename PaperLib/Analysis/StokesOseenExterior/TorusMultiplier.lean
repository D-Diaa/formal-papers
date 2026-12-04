module

public import PaperLib.Analysis.StokesOseenExterior.EuclideanMultiplier
public import PaperLib.Analysis.StokesOseenExterior.LatticeAmplification
public import PaperLib.Analysis.StokesOseenExterior.TorusSpace

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Torus-Space Fourier Multiplier Operators, Steady-Mode Projection, and Oseen Symbols

This module develops the (under standard Lean axioms) harmonic-analytic infrastructure for Fourier
multiplier
operators on the locally compact abelian group $G_{\mathcal{T}} = \mathbb{T}_{\mathcal{T}} \times
\mathbb{R}^3$ and the discrete-continuous Oseen resolvent symbol hierarchy:

1. **Space-time frequency embedding and complex periodic test functions**: the canonical isometric
   embedding $(\eta, \xi) \mapsto (\eta, \xi_0, \xi_1, \xi_2)$ of $\mathbb{R} \times \mathbb{R}^3$
   into $\mathbb{R}^4$ (`TauCeti.PDE.spaceTimeToEuclid4`), the space of complex-valued smooth
   $\mathcal{T}$-periodic spatially compactly supported test functions
   (`TauCeti.PDE.IsComplexPeriodicSpaceTimeTest`), and quotient descent to
   $\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$ (`TauCeti.PDE.liftComplexPeriodicSpaceTime`) with
   continuity, compact support, and non-degenerate positive and negative witnesses.
2. **Torus-space Fourier transform and $L^q$ multiplier operators**: the mixed discrete-continuous
   Fourier transform $\mathcal{F}_{G_{\mathcal{T}}} G(k, \xi)$ (`TauCeti.PDE.torusSpaceFourier`),
   Fourier multiplier operators $\mathcal{M}_m G = \mathcal{F}_{G_{\mathcal{T}}}^{-1}[m \,
   \mathcal{F}_{G_{\mathcal{T}}} G]$ (`TauCeti.PDE.torusSpaceMultiplierOp`), scalar homogeneity,
   and the $L^q(\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3)$ multiplier boundedness predicate
   (`TauCeti.PDE.IsTorusSpaceLpMultiplier`) with monotonicity, scaling closure, and non-vacuity.
3. **Steady-mode projection symbol and unconditional sharp boundedness**: the stationary-mode
   indicator symbol $m_{\mathrm{st}}(k, \xi) = \mathbf{1}_{\{k = 0\}}$
   (`TauCeti.PDE.steadyModeTorusSymbol`), its exact action as the Haar circle time-average
   $(\mathcal{M}_{m_{\mathrm{st}}} G)(t, x) = \int_{\mathbb{T}_{\mathcal{T}}} G(s, x)\,ds$ via
   three-dimensional Schwartz Fourier inversion
   (`TauCeti.PDE.torusSpaceMultiplierOp_steadyModeTorusSymbol`), unconditional
   $L^q(\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3)$ boundedness with constant $C_m = 1$ for
   every $q \ge 1$ (`TauCeti.PDE.isTorusSpaceLpMultiplier_steadyModeTorusSymbol`), and the sharp
   constant-optimality counterexample showing failure for every $C_m < 1$ and $q > 0$
   (`TauCeti.PDE.not_isTorusSpaceLpMultiplier_steadyModeTorusSymbol_lt_one`).
4. **Bundled Oseen torus-space multiplier predicate**: simultaneous
   $L^q(\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3)$ multiplier boundedness with common constant
   $B \ge 1$ for all four discrete-continuous Oseen resolvent symbols $m_0$, $m_1$, $m_2$, and
   $(m_{j,\ell})_{j,\ell \in \mathrm{Fin}\,3}$ at angular frequency $\omega = 2\pi / \mathcal{T}$
   (`TauCeti.PDE.HasAllOseenTorusMultipliers`), bound monotonicity, and negative-bound witness.

## Main declarations

* `TauCeti.PDE.spaceTimeToEuclid4`, `TauCeti.PDE.norm_spaceTimeToEuclid4_sq`,
  `TauCeti.PDE.IsComplexPeriodicSpaceTimeTest`, `TauCeti.PDE.liftComplexPeriodicSpaceTime`,
  `TauCeti.PDE.exists_nonzero_isComplexPeriodicSpaceTimeTest`,
  `TauCeti.PDE.not_isComplexPeriodicSpaceTimeTest_fst`: space-time frequency embedding and complex
  periodic test space with quotient descent and witnesses.
* `TauCeti.PDE.torusSpaceFourier`, `TauCeti.PDE.torusSpaceMultiplierOp`,
  `TauCeti.PDE.torusSpaceMultiplierOp_smul`, `TauCeti.PDE.IsTorusSpaceLpMultiplier`,
  `TauCeti.PDE.isTorusSpaceLpMultiplier_zero`, `TauCeti.PDE.IsTorusSpaceLpMultiplier.mono_const`,
  `TauCeti.PDE.isTorusSpaceLpMultiplier_smul`, `TauCeti.PDE.not_isTorusSpaceLpMultiplier_neg_const`:
  torus-space Fourier transform, multiplier operators, and $L^q$ multiplier boundedness API.
* `TauCeti.PDE.steadyModeTorusSymbol`, `TauCeti.PDE.torusSpaceMultiplierOp_steadyModeTorusSymbol`,
  `TauCeti.PDE.isTorusSpaceLpMultiplier_steadyModeTorusSymbol`,
  `TauCeti.PDE.exists_nonzero_isTorusSpaceLpMultiplier`,
  `TauCeti.PDE.not_isTorusSpaceLpMultiplier_steadyModeTorusSymbol_lt_one`: steady-mode projection
  symbol, exact Haar time-average inversion identity, unconditional $L^q$ boundedness, and
  sharpness counterexample for $C_m < 1$.
* `TauCeti.PDE.HasAllOseenTorusMultipliers`, `TauCeti.PDE.HasAllOseenTorusMultipliers.mono_bound`,
  `TauCeti.PDE.not_hasAllOseenTorusMultipliers_neg_bound`: bundled Oseen torus-space multiplier
  predicate.
-/

@[expose] public section

namespace TauCeti.PDE

open Filter MeasureTheory
open scoped ContDiff ENNReal FourierTransform SchwartzMap Topology

/-! ### Space-Time Frequency Embedding and Complex Periodic Test Space -/

section SpaceTimeEmbeddingAndComplexTests

/-- Canonical isometric coordinate embedding $(\eta, \xi) \mapsto (\eta, \xi_0, \xi_1, \xi_2)$ of
$\mathbb{R} \times \mathbb{R}^3$ into $\mathbb{R}^4$. -/
noncomputable def spaceTimeToEuclid4 (η : ℝ) (ξ : Euclid3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![η, ξ 0, ξ 1, ξ 2]

/-- Definitional unfolding of `spaceTimeToEuclid4`. -/
lemma spaceTimeToEuclid4_def (η : ℝ) (ξ : Euclid3) :
    spaceTimeToEuclid4 η ξ = WithLp.toLp 2 ![η, ξ 0, ξ 1, ξ 2] := rfl

/-- First coordinate of `spaceTimeToEuclid4 η ξ`. -/
@[simp, grind =]
lemma spaceTimeToEuclid4_zero (η : ℝ) (ξ : Euclid3) : spaceTimeToEuclid4 η ξ 0 = η := rfl

/-- Second coordinate of `spaceTimeToEuclid4 η ξ`. -/
@[simp, grind =]
lemma spaceTimeToEuclid4_one (η : ℝ) (ξ : Euclid3) : spaceTimeToEuclid4 η ξ 1 = ξ 0 := rfl

/-- Third coordinate of `spaceTimeToEuclid4 η ξ`. -/
@[simp, grind =]
lemma spaceTimeToEuclid4_two (η : ℝ) (ξ : Euclid3) : spaceTimeToEuclid4 η ξ 2 = ξ 1 := rfl

/-- Fourth coordinate of `spaceTimeToEuclid4 η ξ`. -/
@[simp, grind =]
lemma spaceTimeToEuclid4_three (η : ℝ) (ξ : Euclid3) : spaceTimeToEuclid4 η ξ 3 = ξ 2 := rfl

/-- The embedding `spaceTimeToEuclid4` maps $(0, 0)$ to $0 \in \mathbb{R}^4$. -/
@[simp]
lemma spaceTimeToEuclid4_zero_zero : spaceTimeToEuclid4 0 0 = 0 := by
  ext i; fin_cases i <;> rfl

/-- Isometric squared-norm identity $\|(\eta, \xi)\|_{\mathbb{R}^4}^2 = \eta^2 + \|\xi\|^2$. -/
theorem norm_spaceTimeToEuclid4_sq (η : ℝ) (ξ : Euclid3) :
    ‖spaceTimeToEuclid4 η ξ‖ ^ 2 = η ^ 2 + ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_three]
  simp only [spaceTimeToEuclid4_zero, spaceTimeToEuclid4_one, spaceTimeToEuclid4_two,
    spaceTimeToEuclid4_three, Real.norm_eq_abs, sq_abs]
  ring

/-- Injectivity of the space-time frequency embedding $(\eta, \xi) \mapsto (\eta, \xi_0, \xi_1,
\xi_2)$. -/
theorem spaceTimeToEuclid4_injective :
    Function.Injective (Function.uncurry spaceTimeToEuclid4) := by
  rintro ⟨η₁, ξ₁⟩ ⟨η₂, ξ₂⟩ h
  have h0 : η₁ = η₂ := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) h
  have hξ : ξ₁ = ξ₂ := by
    ext i
    fin_cases i
    · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 1) h
    · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 2) h
    · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 3) h
  exact Prod.ext h0 hξ

/-- Continuity of the space-time frequency embedding $(\eta, \xi) \mapsto (\eta, \xi_0, \xi_1,
\xi_2)$. -/
theorem continuous_spaceTimeToEuclid4 : Continuous (Function.uncurry spaceTimeToEuclid4) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst
  · exact (PiLp.continuous_apply 2 _ (0 : Fin 3)).comp continuous_snd
  · exact (PiLp.continuous_apply 2 _ (1 : Fin 3)).comp continuous_snd
  · exact (PiLp.continuous_apply 2 _ (2 : Fin 3)).comp continuous_snd

/-- Complex-valued smooth $\mathcal{T}$-periodic spatially compactly supported test function on
$\mathbb{R} \times \mathbb{R}^3$. -/
def IsComplexPeriodicSpaceTimeTest (T : ℝ) (g : ℝ × Euclid3 → ℂ) : Prop :=
  IsPeriodicSpaceTimeTest T (fun p ↦ (g p).re) ∧
    IsPeriodicSpaceTimeTest T (fun p ↦ (g p).im)

/-- Unfolding characterization of `IsComplexPeriodicSpaceTimeTest`. -/
@[simp, grind =]
lemma isComplexPeriodicSpaceTimeTest_iff {T : ℝ} {g : ℝ × Euclid3 → ℂ} :
    IsComplexPeriodicSpaceTimeTest T g ↔
      IsPeriodicSpaceTimeTest T (fun p ↦ (g p).re) ∧
        IsPeriodicSpaceTimeTest T (fun p ↦ (g p).im) := Iff.rfl

/-- Extract $\mathcal{T}$-periodicity from `IsComplexPeriodicSpaceTimeTest`. -/
lemma IsComplexPeriodicSpaceTimeTest.periodic {T : ℝ} {g : ℝ × Euclid3 → ℂ}
    (hg : IsComplexPeriodicSpaceTimeTest T g) :
    ∀ t : ℝ, ∀ x : Euclid3, g (t + T, x) = g (t, x) := fun t x ↦
  Complex.ext (hg.1.periodic t x) (hg.2.periodic t x)

/-- The zero function is a complex $\mathcal{T}$-periodic space-time test function. -/
theorem isComplexPeriodicSpaceTimeTest_zero (T : ℝ) :
    IsComplexPeriodicSpaceTimeTest T (0 : ℝ × Euclid3 → ℂ) :=
  ⟨isPeriodicSpaceTimeTest_zero T, isPeriodicSpaceTimeTest_zero T⟩

/-- Real-to-complex embedding of a real $\mathcal{T}$-periodic space-time test function. -/
theorem IsComplexPeriodicSpaceTimeTest.ofReal {T : ℝ} {φ : ℝ × Euclid3 → ℝ}
    (hφ : IsPeriodicSpaceTimeTest T φ) :
    IsComplexPeriodicSpaceTimeTest T (fun p ↦ (φ p : ℂ)) :=
  ⟨by simpa using hφ, by simpa [Pi.zero_def] using isPeriodicSpaceTimeTest_zero T⟩

/-- Non-degenerate positive witness: for every $\mathcal{T} \in \mathbb{R}$, there exists a nonzero
complex $\mathcal{T}$-periodic space-time test function. -/
theorem exists_nonzero_isComplexPeriodicSpaceTimeTest (T : ℝ) :
    ∃ g : ℝ × Euclid3 → ℂ, g ≠ 0 ∧ IsComplexPeriodicSpaceTimeTest T g := by
  obtain ⟨φ, hφ_ne, hφ⟩ := exists_nonzero_isPeriodicSpaceTimeTest T
  exact ⟨fun p ↦ (φ p : ℂ),
    fun h0 ↦ hφ_ne (funext fun p ↦ Complex.ofReal_eq_zero.mp (congrFun h0 p)),
    IsComplexPeriodicSpaceTimeTest.ofReal hφ⟩

/-- Non-degenerate negative witness: $g(t, x) = t$ is not a complex $\mathcal{T}$-periodic
space-time test function for $\mathcal{T} > 0$. -/
theorem not_isComplexPeriodicSpaceTimeTest_fst {T : ℝ} (hT : 0 < T) :
    ¬ IsComplexPeriodicSpaceTimeTest T (fun p : ℝ × Euclid3 ↦ (p.1 : ℂ)) :=
  fun h ↦ not_isPeriodicSpaceTimeTest_fst hT (by simpa using h.1)

/-- Quotient descent of a complex $\mathcal{T}$-periodic space-time test function to
$\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$. -/
noncomputable def liftComplexPeriodicSpaceTime (T : ℝ) {g : ℝ × Euclid3 → ℂ}
    (hg : IsComplexPeriodicSpaceTimeTest T g) :
    AddCircle T × Euclid3 → ℂ :=
  fun p ↦ (liftPeriodicSpaceTime T (fun q ↦ (g q).re) hg.1.2.1 p : ℂ) +
    Complex.I * (liftPeriodicSpaceTime T (fun q ↦ (g q).im) hg.2.2.1 p : ℂ)

/-- Definitional unfolding of `liftComplexPeriodicSpaceTime`. -/
lemma liftComplexPeriodicSpaceTime_def (T : ℝ) {g : ℝ × Euclid3 → ℂ}
    (hg : IsComplexPeriodicSpaceTimeTest T g) (p : AddCircle T × Euclid3) :
    liftComplexPeriodicSpaceTime T hg p =
      (liftPeriodicSpaceTime T (fun q ↦ (g q).re) hg.1.2.1 p : ℂ) +
        Complex.I * (liftPeriodicSpaceTime T (fun q ↦ (g q).im) hg.2.2.1 p : ℂ) := rfl

/-- Evaluation of `liftComplexPeriodicSpaceTime` on a quotient pair `((t : AddCircle T), x)`. -/
@[simp, grind =]
lemma liftComplexPeriodicSpaceTime_coe (T : ℝ) {g : ℝ × Euclid3 → ℂ}
    (hg : IsComplexPeriodicSpaceTimeTest T g) (t : ℝ) (x : Euclid3) :
    liftComplexPeriodicSpaceTime T hg ((t : AddCircle T), x) = g (t, x) := by
  simp [liftComplexPeriodicSpaceTime, mul_comm Complex.I, Complex.re_add_im]

/-- Real part of `liftComplexPeriodicSpaceTime`. -/
@[simp, grind =]
lemma re_liftComplexPeriodicSpaceTime (T : ℝ) {g : ℝ × Euclid3 → ℂ}
    (hg : IsComplexPeriodicSpaceTimeTest T g) (p : AddCircle T × Euclid3) :
    (liftComplexPeriodicSpaceTime T hg p).re =
      liftPeriodicSpaceTime T (fun q ↦ (g q).re) hg.1.2.1 p := by
  simp [liftComplexPeriodicSpaceTime]

/-- Imaginary part of `liftComplexPeriodicSpaceTime`. -/
@[simp, grind =]
lemma im_liftComplexPeriodicSpaceTime (T : ℝ) {g : ℝ × Euclid3 → ℂ}
    (hg : IsComplexPeriodicSpaceTimeTest T g) (p : AddCircle T × Euclid3) :
    (liftComplexPeriodicSpaceTime T hg p).im =
      liftPeriodicSpaceTime T (fun q ↦ (g q).im) hg.2.2.1 p := by
  simp [liftComplexPeriodicSpaceTime]

/-- Continuity of `liftComplexPeriodicSpaceTime` on $\mathbb{T}_{\mathcal{T}} \times
\mathbb{R}^3$. -/
theorem continuous_liftComplexPeriodicSpaceTime (T : ℝ) {g : ℝ × Euclid3 → ℂ}
    (hg : IsComplexPeriodicSpaceTimeTest T g) :
    Continuous (liftComplexPeriodicSpaceTime T hg) :=
  (Complex.continuous_ofReal.comp
      (continuous_liftPeriodicSpaceTime T hg.1.1.continuous hg.1.2.1)).add
    (continuous_const.mul
      (Complex.continuous_ofReal.comp
        (continuous_liftPeriodicSpaceTime T hg.2.1.continuous hg.2.2.1)))

/-- Compactness of the support of `liftComplexPeriodicSpaceTime` on
$\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$ for $\mathcal{T} > 0$. -/
theorem hasCompactSupport_liftComplexPeriodicSpaceTime (T : ℝ) [Fact (0 < T)]
    {g : ℝ × Euclid3 → ℂ} (hg : IsComplexPeriodicSpaceTimeTest T g) :
    HasCompactSupport (liftComplexPeriodicSpaceTime T hg) := by
  obtain ⟨R₁, _, hR₁⟩ := hg.1.2.2
  obtain ⟨R₂, _, hR₂⟩ := hg.2.2.2
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ.prod (isCompact_closedBall (0 : Euclid3) (max R₁ R₂))) fun ⟨s, x⟩ hsx ↦
    ⟨Set.mem_univ s, Metric.mem_closedBall.mpr <| by
      rw [dist_zero_right]
      by_contra hlt
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective s
      exact hsx (by
        simp [Complex.ext_iff, hR₁ t x ((le_max_left _ _).trans (not_le.mp hlt).le),
          hR₂ t x ((le_max_right _ _).trans (not_le.mp hlt).le)])⟩

end SpaceTimeEmbeddingAndComplexTests

/-! ### Torus-Space Fourier Transform and $L^q$ Multiplier Operators -/

section TorusSpaceFourierAndMultipliers

/-- Space-time Fourier transform $\mathcal{F}_{G_{\mathcal{T}}}[G](k, \xi)$ on the locally compact
abelian group $G_{\mathcal{T}} = \mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$ at dual frequency
$(k, \xi) \in \mathbb{Z} \times \mathbb{R}^3$. -/
noncomputable def torusSpaceFourier (T : ℝ) [Fact (0 < T)]
    (G : AddCircle T × Euclid3 → ℂ) (k : ℤ) (ξ : Euclid3) : ℂ :=
  ∫ p, (fourier (-k) p.1 : ℂ) * (Real.fourierChar (-inner ℝ p.2 ξ) : ℂ) * G p
    ∂(torusSpaceMeasure T)

/-- Definitional unfolding of `torusSpaceFourier`. -/
lemma torusSpaceFourier_def (T : ℝ) [Fact (0 < T)]
    (G : AddCircle T × Euclid3 → ℂ) (k : ℤ) (ξ : Euclid3) :
    torusSpaceFourier T G k ξ =
      ∫ p, (fourier (-k) p.1 : ℂ) * (Real.fourierChar (-inner ℝ p.2 ξ) : ℂ) * G p
        ∂(torusSpaceMeasure T) := rfl

/-- Space-time Fourier transform of the zero function vanishes identically. -/
@[simp]
lemma torusSpaceFourier_zero (T : ℝ) [Fact (0 < T)] (k : ℤ) (ξ : Euclid3) :
    torusSpaceFourier T 0 k ξ = 0 := by
  simp [torusSpaceFourier]

/-- Scalar homogeneity of `torusSpaceFourier`. -/
theorem torusSpaceFourier_smul (T : ℝ) [Fact (0 < T)] (c : ℂ)
    (G : AddCircle T × Euclid3 → ℂ) (k : ℤ) (ξ : Euclid3) :
    torusSpaceFourier T (c • G) k ξ = c * torusSpaceFourier T G k ξ := by
  rw [torusSpaceFourier_def, torusSpaceFourier_def, ← integral_const_mul]
  congr 1; ext p; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Inverse space-time Fourier multiplier operator
$\mathcal{F}_{G_{\mathcal{T}}}^{-1}[m \, \mathcal{F}_{G_{\mathcal{T}}} G]$ on
$G_{\mathcal{T}} = \mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$. -/
noncomputable def torusSpaceMultiplierOp (T : ℝ) [Fact (0 < T)]
    (m : ℤ → Euclid3 → ℂ) (G : AddCircle T × Euclid3 → ℂ)
    (p : AddCircle T × Euclid3) : ℂ :=
  ∑' k : ℤ, (fourier k p.1 : ℂ) *
    ∫ ξ : Euclid3, (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) *
      (m k ξ * torusSpaceFourier T G k ξ)

/-- Definitional unfolding of `torusSpaceMultiplierOp`. -/
lemma torusSpaceMultiplierOp_def (T : ℝ) [Fact (0 < T)]
    (m : ℤ → Euclid3 → ℂ) (G : AddCircle T × Euclid3 → ℂ)
    (p : AddCircle T × Euclid3) :
    torusSpaceMultiplierOp T m G p =
      ∑' k : ℤ, (fourier k p.1 : ℂ) *
        ∫ ξ : Euclid3, (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) *
          (m k ξ * torusSpaceFourier T G k ξ) := rfl

/-- The zero symbol induces the zero space-time Fourier multiplier operator. -/
@[simp]
lemma torusSpaceMultiplierOp_zero_left (T : ℝ) [Fact (0 < T)] (G : AddCircle T × Euclid3 → ℂ) :
    torusSpaceMultiplierOp T 0 G = 0 := by
  ext p; simp [torusSpaceMultiplierOp]

/-- Every space-time Fourier multiplier operator maps the zero function to zero. -/
@[simp]
lemma torusSpaceMultiplierOp_zero_right (T : ℝ) [Fact (0 < T)] (m : ℤ → Euclid3 → ℂ) :
    torusSpaceMultiplierOp T m 0 = 0 := by
  ext p; simp [torusSpaceMultiplierOp]

private lemma tsum_const_mul_complex (c : ℂ) (f : ℤ → ℂ) :
    (∑' k : ℤ, c * f k) = c * ∑' k : ℤ, f k := by
  by_cases hc : c = 0
  · simp [hc]
  · by_cases hs : Summable f
    · exact hs.tsum_mul_left c
    · have hns : ¬ Summable (fun k : ℤ ↦ c * f k) := fun h ↦
        hs (by simpa [hc] using h.mul_left c⁻¹)
      rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hns, mul_zero]

/-- Scalar homogeneity of `torusSpaceMultiplierOp` in the symbol $m$. -/
theorem torusSpaceMultiplierOp_smul (T : ℝ) [Fact (0 < T)] (c : ℂ)
    (m : ℤ → Euclid3 → ℂ) (G : AddCircle T × Euclid3 → ℂ) :
    torusSpaceMultiplierOp T (c • m) G = c • torusSpaceMultiplierOp T m G := by
  ext p
  rw [torusSpaceMultiplierOp_def, Pi.smul_apply, smul_eq_mul, torusSpaceMultiplierOp_def,
    ← tsum_const_mul_complex]
  congr 1; ext k
  have hmul : (fun ξ : Euclid3 ↦ (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) *
        ((c • m) k ξ * torusSpaceFourier T G k ξ)) =
      fun ξ : Euclid3 ↦ c * ((Real.fourierChar (inner ℝ p.2 ξ) : ℂ) *
        (m k ξ * torusSpaceFourier T G k ξ)) := by
    ext ξ; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hmul, integral_const_mul]; ring

/-- Scalar homogeneity of `torusSpaceMultiplierOp` in the input function $G$. -/
theorem torusSpaceMultiplierOp_smul_right (T : ℝ) [Fact (0 < T)]
    (m : ℤ → Euclid3 → ℂ) (c : ℂ) (G : AddCircle T × Euclid3 → ℂ) :
    torusSpaceMultiplierOp T m (c • G) = c • torusSpaceMultiplierOp T m G := by
  ext p
  rw [torusSpaceMultiplierOp_def, Pi.smul_apply, smul_eq_mul, torusSpaceMultiplierOp_def,
    ← tsum_const_mul_complex]
  congr 1; ext k
  have hmul : (fun ξ : Euclid3 ↦ (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) *
        (m k ξ * torusSpaceFourier T (c • G) k ξ)) =
      fun ξ : Euclid3 ↦ c * ((Real.fourierChar (inner ℝ p.2 ξ) : ℂ) *
        (m k ξ * torusSpaceFourier T G k ξ)) := by
    ext ξ; rw [torusSpaceFourier_smul]; ring
  rw [hmul, integral_const_mul]; ring

/-- Boundedness of a discrete-continuous symbol $m : \mathbb{Z} \times \mathbb{R}^3 \to \mathbb{C}$
as an $L^q(\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3)$ Fourier multiplier with constant
$C_m \ge 0$ on smooth $\mathcal{T}$-periodic spatially compactly supported test functions. -/
def IsTorusSpaceLpMultiplier (T q C_m : ℝ) [Fact (0 < T)]
    (m : ℤ → Euclid3 → ℂ) : Prop :=
  0 ≤ C_m ∧
    ∀ g : ℝ × Euclid3 → ℂ, ∀ hg : IsComplexPeriodicSpaceTimeTest T g,
      let G := liftComplexPeriodicSpaceTime T hg
      MemLp (torusSpaceMultiplierOp T m G) (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
      lpNorm (torusSpaceMultiplierOp T m G) (ENNReal.ofReal q) (torusSpaceMeasure T) ≤
        C_m * lpNorm G (ENNReal.ofReal q) (torusSpaceMeasure T)

/-- Unfolding characterization of `IsTorusSpaceLpMultiplier`. -/
@[simp, grind =]
lemma isTorusSpaceLpMultiplier_iff {T q C_m : ℝ} [Fact (0 < T)]
    {m : ℤ → Euclid3 → ℂ} :
    IsTorusSpaceLpMultiplier T q C_m m ↔
      0 ≤ C_m ∧
        ∀ g : ℝ × Euclid3 → ℂ, ∀ hg : IsComplexPeriodicSpaceTimeTest T g,
          let G := liftComplexPeriodicSpaceTime T hg
          MemLp (torusSpaceMultiplierOp T m G) (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
          lpNorm (torusSpaceMultiplierOp T m G) (ENNReal.ofReal q) (torusSpaceMeasure T) ≤
            C_m * lpNorm G (ENNReal.ofReal q) (torusSpaceMeasure T) := Iff.rfl

/-- The zero symbol on $\mathbb{Z} \times \mathbb{R}^3$ is an
$L^q(\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3)$ multiplier with constant $C_m = 0$. -/
theorem isTorusSpaceLpMultiplier_zero (T q : ℝ) [Fact (0 < T)] :
    IsTorusSpaceLpMultiplier T q 0 0 :=
  ⟨le_rfl, fun _ _ ↦ ⟨by simp [MemLp.zero], by simp⟩⟩

/-- Monotonicity of `IsTorusSpaceLpMultiplier` in the operator norm bound $C_m$. -/
theorem IsTorusSpaceLpMultiplier.mono_const {T q C₁ C₂ : ℝ} [Fact (0 < T)]
    {m : ℤ → Euclid3 → ℂ} (hm : IsTorusSpaceLpMultiplier T q C₁ m) (hC : C₁ ≤ C₂) :
    IsTorusSpaceLpMultiplier T q C₂ m :=
  ⟨hm.1.trans hC, fun g hg ↦ ⟨(hm.2 g hg).1,
    ((hm.2 g hg).2).trans (mul_le_mul_of_nonneg_right hC lpNorm_nonneg)⟩⟩

/-- Scalar multiplication closure of `IsTorusSpaceLpMultiplier`: scaling a symbol $m$ by
$c \in \mathbb{C}$ multiplies its $L^q$ operator norm bound by $\|c\|$. -/
theorem isTorusSpaceLpMultiplier_smul {T q C_m : ℝ} [Fact (0 < T)] {m : ℤ → Euclid3 → ℂ}
    (c : ℂ) (hm : IsTorusSpaceLpMultiplier T q C_m m) :
    IsTorusSpaceLpMultiplier T q (‖c‖ * C_m) (c • m) := by
  refine ⟨mul_nonneg (norm_nonneg c) hm.1, fun g hg ↦ ?_⟩
  obtain ⟨hmem, hle⟩ := hm.2 g hg
  refine ⟨?_, ?_⟩
  · rw [torusSpaceMultiplierOp_smul]; exact hmem.const_smul c
  · rw [torusSpaceMultiplierOp_smul, lpNorm_const_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hle (norm_nonneg c)

/-- Non-degenerate negative witness: no torus-space symbol satisfies `IsTorusSpaceLpMultiplier`
with a strictly negative constant $C_m < 0$. -/
theorem not_isTorusSpaceLpMultiplier_neg_const {T q C_m : ℝ} [Fact (0 < T)] (hC : C_m < 0)
    (m : ℤ → Euclid3 → ℂ) :
    ¬ IsTorusSpaceLpMultiplier T q C_m m :=
  fun h ↦ (not_le_of_gt hC) h.1

end TorusSpaceFourierAndMultipliers

/-! ### Steady-Mode Projection Symbol and Unconditional Sharp Boundedness -/

section SteadyModeProjection

private lemma contDiff_haarAddCircle_avg (T : ℝ) [Fact (0 < T)] {φ : ℝ × Euclid3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hper : ∀ t x, φ (t + T, x) = φ (t, x)) :
    ContDiff ℝ ∞ (fun x : Euclid3 ↦
      ∫ s : AddCircle T,
        liftPeriodicSpaceTime T φ hper (s, x) ∂(@AddCircle.haarAddCircle T _)) := by
  have hslice : ∀ {ψ : ℝ × Euclid3 → ℝ}, ContDiff ℝ ∞ ψ → ∀ t x,
      HasFDerivAt (fun y : Euclid3 ↦ ψ (t, y))
        (∑ j : Fin 3, spaceMultiPartialSpaceTime (unitMultiIndex j) ψ (t, x) •
          (EuclideanSpace.proj (𝕜 := ℝ) j)) x := by
    intro ψ hψ t x
    have hd : DifferentiableAt ℝ (fun y : Euclid3 ↦ ψ (t, y)) x :=
      (hψ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
    convert hd.hasFDerivAt using 1
    ext v
    have hv : v = ∑ j : Fin 3, v j • EuclideanSpace.single j 1 := by
      ext k; fin_cases k <;> simp [Fin.sum_univ_three]
    conv_rhs => rw [hv, map_sum]
    simp only [sum_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, map_smul,
      spaceMultiPartialSpaceTime_apply, multiIndexPartialDeriv_unitMultiIndex,
      partialDerivReal_apply, mul_comm]
  have hfderiv : ∀ {ψ : ℝ × Euclid3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
      (hp : ∀ t x, ψ (t + T, x) = ψ (t, x)) (x₀ : Euclid3),
      HasFDerivAt (fun x : Euclid3 ↦ ∫ s : AddCircle T,
          liftPeriodicSpaceTime T ψ hp (s, x) ∂(@AddCircle.haarAddCircle T _))
        (∑ j : Fin 3, (∫ s : AddCircle T,
          liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex j) ψ)
            (spaceMultiPartialSpaceTime_periodic (unitMultiIndex j) hp) (s, x₀)
            ∂(@AddCircle.haarAddCircle T _)) • (EuclideanSpace.proj (𝕜 := ℝ) j)) x₀ := by
    intro ψ hψ hp x₀
    let μ := @AddCircle.haarAddCircle T _
    let F : Euclid3 → AddCircle T → ℝ := fun x s ↦ liftPeriodicSpaceTime T ψ hp (s, x)
    let F' : Euclid3 → AddCircle T → Euclid3 →L[ℝ] ℝ := fun x s ↦
      ∑ j : Fin 3, liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex j) ψ)
        (spaceMultiPartialSpaceTime_periodic (unitMultiIndex j) hp) (s, x) •
        (EuclideanSpace.proj (𝕜 := ℝ) j)
    have hF_c : Continuous (fun p : AddCircle T × Euclid3 ↦ F p.2 p.1) :=
      continuous_liftPeriodicSpaceTime T hψ.continuous hp
    have hF'_c : Continuous (fun p : AddCircle T × Euclid3 ↦ F' p.2 p.1) :=
      continuous_finsetSum _ fun j _ ↦ (continuous_liftPeriodicSpaceTime T
        (contDiff_spaceMultiPartialSpaceTime _ hψ).continuous _).smul continuous_const
    obtain ⟨M, hM⟩ := (isCompact_univ.prod (isCompact_closedBall x₀ 1)).bddAbove_image
      hF'_c.norm.continuousOn
    have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := μ) (F := F) (F' := F')
      (Metric.closedBall_mem_nhds x₀ zero_lt_one)
      (Eventually.of_forall fun x ↦ (hF_c.comp (.prodMk_left x)).aestronglyMeasurable)
      ((hF_c.comp (.prodMk_left x₀)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (hF'_c.comp (.prodMk_left x₀)).aestronglyMeasurable
      (Eventually.of_forall fun s x hx ↦ hM ⟨(s, x), ⟨Set.mem_univ s, hx⟩, rfl⟩)
      (integrable_const M)
      (Eventually.of_forall fun s x _ ↦ by
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective s; exact hslice hψ t x)
    have hsum_eq : ∫ a, F' x₀ a ∂μ = ∑ j : Fin 3, (∫ s : AddCircle T,
        liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex j) ψ)
          (spaceMultiPartialSpaceTime_periodic (unitMultiIndex j) hp) (s, x₀) ∂μ) •
        (EuclideanSpace.proj (𝕜 := ℝ) j) := by
      have hint_j (j : Fin 3) : Integrable (fun a : AddCircle T ↦
          liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex j) ψ)
            (spaceMultiPartialSpaceTime_periodic (unitMultiIndex j) hp) (a, x₀) •
            (EuclideanSpace.proj (𝕜 := ℝ) j)) μ :=
        (((continuous_liftPeriodicSpaceTime T
          (contDiff_spaceMultiPartialSpaceTime _ hψ).continuous _).comp
          (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).smul_const _
      exact (integral_finsetSum Finset.univ fun j _ ↦ hint_j j).trans
        (Finset.sum_congr rfl fun j _ ↦ integral_smul_const _ _)
    rwa [hsum_eq] at hd
  have hnat : ∀ (n : ℕ) {ψ : ℝ × Euclid3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
      (hp : ∀ t x, ψ (t + T, x) = ψ (t, x)),
      ContDiff ℝ n (fun x : Euclid3 ↦
        ∫ s : AddCircle T,
          liftPeriodicSpaceTime T ψ hp (s, x) ∂(@AddCircle.haarAddCircle T _)) := by
    intro n; induction n with
    | zero =>
      intro ψ hψ hp; rw [Nat.cast_zero, contDiff_zero]
      simpa using continuous_parametric_integral_of_continuous
        (f := fun x (s : AddCircle T) ↦ liftPeriodicSpaceTime T ψ hp (s, x))
        (μ := @AddCircle.haarAddCircle T _)
        ((continuous_liftPeriodicSpaceTime T hψ.continuous hp).comp continuous_swap) isCompact_univ
    | succ n ih =>
      intro ψ hψ hp; rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      refine ⟨fun x ↦ (hfderiv hψ hp x).differentiableAt, by simp, ?_⟩
      have hfeq : fderiv ℝ (fun x : Euclid3 ↦ ∫ s : AddCircle T,
          liftPeriodicSpaceTime T ψ hp (s, x) ∂(@AddCircle.haarAddCircle T _)) =
          fun x ↦ ∑ j : Fin 3, (∫ s : AddCircle T,
            liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex j) ψ)
              (spaceMultiPartialSpaceTime_periodic (unitMultiIndex j) hp) (s, x)
              ∂(@AddCircle.haarAddCircle T _)) • (EuclideanSpace.proj (𝕜 := ℝ) j) :=
        funext fun x ↦ (hfderiv hψ hp x).fderiv
      rw [hfeq]
      exact ContDiff.sum fun j _ ↦
        (ih (contDiff_spaceMultiPartialSpaceTime _ hψ) _).smul contDiff_const
  exact contDiff_infty.mpr fun n ↦ hnat n hφ hper

private lemma hasCompactSupport_haarAddCircle_avg (T : ℝ) [Fact (0 < T)]
    {g : ℝ × Euclid3 → ℂ} (hg : IsComplexPeriodicSpaceTimeTest T g) :
    HasCompactSupport (fun x : Euclid3 ↦ ∫ s : AddCircle T,
      liftComplexPeriodicSpaceTime T hg (s, x) ∂(@AddCircle.haarAddCircle T _)) := by
  obtain ⟨R₁, _, hR₁⟩ := hg.1.2.2
  obtain ⟨R₂, _, hR₂⟩ := hg.2.2.2
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Euclid3) (max R₁ R₂)) fun x hx ↦ Metric.mem_closedBall.mpr <| by
    rw [dist_zero_right]
    by_contra hlt
    have hzero : ∀ s : AddCircle T, liftComplexPeriodicSpaceTime T hg (s, x) = 0 := by
      intro s; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective s
      simp [Complex.ext_iff, hR₁ t x ((le_max_left _ _).trans (not_le.mp hlt).le),
        hR₂ t x ((le_max_right _ _).trans (not_le.mp hlt).le)]
    exact hx (by simp [hzero])

/-- Steady-mode projection symbol $m_{\mathrm{st}}(k, \xi) = \mathbf{1}_{\{k = 0\}}$ on
$\mathbb{Z} \times \mathbb{R}^3$, equal to $1$ on the stationary mode $k = 0$ and $0$ on all
nonzero oscillatory modes $k \ne 0$. -/
def steadyModeTorusSymbol : ℤ → Euclid3 → ℂ :=
  fun k _ ↦ if k = 0 then 1 else 0

/-- Definitional unfolding of `steadyModeTorusSymbol`. -/
lemma steadyModeTorusSymbol_def (k : ℤ) (ξ : Euclid3) :
    steadyModeTorusSymbol k ξ = if k = 0 then 1 else 0 := rfl

/-- On the stationary mode $k = 0$, `steadyModeTorusSymbol` equals $1$. -/
@[simp, grind =]
lemma steadyModeTorusSymbol_zero (ξ : Euclid3) : steadyModeTorusSymbol 0 ξ = 1 := rfl

/-- On every nonzero mode $k \ne 0$, `steadyModeTorusSymbol` vanishes. -/
@[simp]
lemma steadyModeTorusSymbol_of_ne_zero {k : ℤ} (hk : k ≠ 0) (ξ : Euclid3) :
    steadyModeTorusSymbol k ξ = 0 := by simp [steadyModeTorusSymbol, hk]

/-- Exact action of `steadyModeTorusSymbol`: on every smooth $\mathcal{T}$-periodic spatially
compactly supported test function $G$, $(\mathcal{M}_{m_{\mathrm{st}}} G)(t, x) =
\int_{\mathbb{T}_{\mathcal{T}}} G(s, x)\,ds$ via three-dimensional Schwartz Fourier inversion. -/
theorem torusSpaceMultiplierOp_steadyModeTorusSymbol (T : ℝ) [Fact (0 < T)]
    {g : ℝ × Euclid3 → ℂ} (hg : IsComplexPeriodicSpaceTimeTest T g)
    (p : AddCircle T × Euclid3) :
    torusSpaceMultiplierOp T steadyModeTorusSymbol (liftComplexPeriodicSpaceTime T hg) p =
      ∫ s : AddCircle T, liftComplexPeriodicSpaceTime T hg (s, p.2)
        ∂(@AddCircle.haarAddCircle T _) := by
  let μ := @AddCircle.haarAddCircle T _
  let G := liftComplexPeriodicSpaceTime T hg
  let G_avg : Euclid3 → ℂ := fun x ↦ ∫ s : AddCircle T, G (s, x) ∂μ
  have hG_c : Continuous G := continuous_liftComplexPeriodicSpaceTime T hg
  have hG_supp : HasCompactSupport G := hasCompactSupport_liftComplexPeriodicSpaceTime T hg
  have havg_supp : HasCompactSupport G_avg := hasCompactSupport_haarAddCircle_avg T hg
  have hre_c := continuous_liftPeriodicSpaceTime T hg.1.1.continuous hg.1.2.1
  have him_c := continuous_liftPeriodicSpaceTime T hg.2.1.continuous hg.2.2.1
  have havg_eq : G_avg = fun x ↦
      ((∫ s, liftPeriodicSpaceTime T (fun q ↦ (g q).re) hg.1.2.1 (s, x) ∂μ : ℝ) : ℂ) +
      Complex.I *
        ((∫ s, liftPeriodicSpaceTime T (fun q ↦ (g q).im) hg.2.2.1 (s, x) ∂μ : ℝ) : ℂ) := by
    ext x
    have hi1 : Integrable (fun s : AddCircle T ↦
        (liftPeriodicSpaceTime T (fun q ↦ (g q).re) hg.1.2.1 (s, x) : ℂ)) μ :=
      (Complex.continuous_ofReal.comp (hre_c.comp (.prodMk_left x))
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun s : AddCircle T ↦
        (liftPeriodicSpaceTime T (fun q ↦ (g q).im) hg.2.2.1 (s, x) : ℂ)) μ :=
      (Complex.continuous_ofReal.comp (him_c.comp (.prodMk_left x))
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫ s : AddCircle T,
        ((liftPeriodicSpaceTime T (fun q ↦ (g q).re) hg.1.2.1 (s, x) : ℂ) +
          Complex.I * (liftPeriodicSpaceTime T (fun q ↦ (g q).im) hg.2.2.1 (s, x) : ℂ)) ∂μ) = _
    rw [integral_add hi1 (hi2.const_mul _), integral_const_mul, integral_complex_ofReal,
      integral_complex_ofReal]
  have havg_smooth : ContDiff ℝ ∞ G_avg := by
    rw [havg_eq]
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_haarAddCircle_avg T hg.1.1 hg.1.2.1)).add
      (contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp (contDiff_haarAddCircle_avg T hg.2.1 hg.2.2.1)))
  let S : 𝓢(Euclid3, ℂ) := havg_supp.toSchwartzMap havg_smooth
  have hS_coe : (S : Euclid3 → ℂ) = G_avg := rfl
  have hfour0 : torusSpaceFourier T G 0 = ((𝓕 S : 𝓢(Euclid3, ℂ)) : Euclid3 → ℂ) := by
    rw [SchwartzMap.fourier_coe S, hS_coe]
    ext ξ
    have hG_int : Integrable G (torusSpaceMeasure T) :=
      hG_c.integrable_of_hasCompactSupport hG_supp
    have hf_int : Integrable (fun q : AddCircle T × Euclid3 ↦
        (Real.fourierChar (-inner ℝ q.2 ξ) : ℂ) * G q) (μ.prod volume) := by
      have hc : Continuous (fun q : AddCircle T × Euclid3 ↦
          (Real.fourierChar (-inner ℝ q.2 ξ) : ℂ)) := by fun_prop
      exact hG_int.norm.mono' (hc.aestronglyMeasurable.mul hG_int.aestronglyMeasurable)
        (Eventually.of_forall fun q ↦ by simp)
    simp only [torusSpaceFourier, neg_zero, fourier_zero, one_mul, torusSpaceMeasure_def,
      Real.fourier_eq, Circle.smul_def, smul_eq_mul]
    rw [integral_prod_symm _ hf_int]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only; exact integral_const_mul _ _)
  have hk_ne (k : ℤ) (hk : k ≠ 0) :
      (fourier k p.1 : ℂ) * ∫ ξ : Euclid3, (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) *
        (steadyModeTorusSymbol k ξ * torusSpaceFourier T G k ξ) = 0 := by
    simp [hk]
  rw [torusSpaceMultiplierOp, tsum_eq_single 0 hk_ne]
  simp only [fourier_zero, one_mul, steadyModeTorusSymbol_zero, hfour0]
  have hinv : (∫ ξ : Euclid3, (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) *
      ((𝓕 S : 𝓢(Euclid3, ℂ)) : Euclid3 → ℂ) ξ) =
      𝓕⁻ ((𝓕 S : 𝓢(Euclid3, ℂ)) : Euclid3 → ℂ) p.2 := by
    rw [Real.fourierInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only; rw [Circle.smul_def, smul_eq_mul, real_inner_comm p.2 ξ]
  rw [hinv, ← SchwartzMap.fourierInv_coe (𝓕 S), FourierPair.fourierInv_fourier_eq S]
  rfl

/-- Unconditional $L^q(\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3)$ multiplier boundedness with
constant $C_m = 1$ for `steadyModeTorusSymbol` whenever $q \ge 1$. -/
theorem isTorusSpaceLpMultiplier_steadyModeTorusSymbol (T : ℝ) [Fact (0 < T)]
    {q : ℝ} (hq : 1 ≤ q) :
    IsTorusSpaceLpMultiplier T q 1 steadyModeTorusSymbol := by
  refine ⟨zero_le_one, fun g hg ↦ ?_⟩
  let μ := @AddCircle.haarAddCircle T _
  let G := liftComplexPeriodicSpaceTime T hg
  let G_avg : Euclid3 → ℂ := fun x ↦ ∫ s : AddCircle T, G (s, x) ∂μ
  have hG_c : Continuous G := continuous_liftComplexPeriodicSpaceTime T hg
  have hG_supp : HasCompactSupport G := hasCompactSupport_liftComplexPeriodicSpaceTime T hg
  have havg_supp : HasCompactSupport G_avg := hasCompactSupport_haarAddCircle_avg T hg
  have hG_mem : MemLp G (ENNReal.ofReal q) (torusSpaceMeasure T) :=
    hG_c.memLp_of_hasCompactSupport hG_supp
  have havg_c : Continuous G_avg := by
    simpa [G_avg] using continuous_parametric_integral_of_continuous
      (f := fun x (s : AddCircle T) ↦ G (s, x)) (μ := μ) (hG_c.comp continuous_swap) isCompact_univ
  have havg2_c : Continuous (fun p : AddCircle T × Euclid3 ↦ G_avg p.2) :=
    havg_c.comp continuous_snd
  have heq : torusSpaceMultiplierOp T steadyModeTorusSymbol G = fun p ↦ G_avg p.2 :=
    funext (torusSpaceMultiplierOp_steadyModeTorusSymbol T hg)
  dsimp only; rw [heq, one_mul]
  refine ⟨(havg_c.memLp_of_hasCompactSupport havg_supp).comp_snd μ, ?_⟩
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hp_pos : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hp_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpt (x : Euclid3) : ‖G_avg x‖ₑ ^ q ≤ ∫⁻ s, ‖G (s, x)‖ₑ ^ q ∂μ := by
    have hsm : AEStronglyMeasurable (fun s ↦ G (s, x)) μ :=
      (hG_c.comp (.prodMk_left x)).aestronglyMeasurable
    have h1 : ‖G_avg x‖ₑ ≤ eLpNorm (fun s ↦ G (s, x)) (ENNReal.ofReal q) μ :=
      (eNorm_integral_le_lintegral_eNorm _).trans
        ((eLpNorm_one_eq_lintegral_eNorm hsm).symm.le.trans
          (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.one_le_ofReal.mpr hq)))
    refine (ENNReal.rpow_le_rpow h1 hq0.le).trans_eq ?_
    rw [eLpNorm_eq_eLpNorm' hp_pos hp_top hsm, ENNReal.toReal_ofReal hq0.le,
      lintegral_rpow_eNorm_eq_rpow_eLpNorm' hq0]
  have hlint : ∫⁻ p : AddCircle T × Euclid3, ‖G_avg p.2‖ₑ ^ q ∂(torusSpaceMeasure T) ≤
      ∫⁻ p : AddCircle T × Euclid3, ‖G p‖ₑ ^ q ∂(torusSpaceMeasure T) := by
    have hm1 : Measurable (fun p : AddCircle T × Euclid3 ↦ ‖G_avg p.2‖ₑ ^ q) :=
      havg2_c.eNorm.measurable.pow_const q
    have hm2 : Measurable (fun p : AddCircle T × Euclid3 ↦ ‖G p‖ₑ ^ q) :=
      hG_c.eNorm.measurable.pow_const q
    rw [torusSpaceMeasure_def, lintegral_prod_symm' _ hm1, lintegral_prod_symm' _ hm2]
    simpa using lintegral_mono hpt
  have heLp : eLpNorm (fun p : AddCircle T × Euclid3 ↦ G_avg p.2) (ENNReal.ofReal q)
      (torusSpaceMeasure T) ≤ eLpNorm G (ENNReal.ofReal q) (torusSpaceMeasure T) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_pos hp_top havg2_c.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_pos hp_top hG_c.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le]
    exact ENNReal.rpow_le_rpow hlint (by positivity)
  exact ENNReal.toReal_mono hG_mem.eLpNorm_ne_top heLp

/-- Scaled steady-mode projection $c \cdot m_{\mathrm{st}}$ is an
$L^q(\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3)$ multiplier with constant $\|c\|$ for every
$q \ge 1$. -/
theorem isTorusSpaceLpMultiplier_smul_steadyModeTorusSymbol (T : ℝ) [Fact (0 < T)]
    {q : ℝ} (hq : 1 ≤ q) (c : ℂ) :
    IsTorusSpaceLpMultiplier T q ‖c‖ (c • steadyModeTorusSymbol) := by
  simpa [mul_one] using
    isTorusSpaceLpMultiplier_smul c (isTorusSpaceLpMultiplier_steadyModeTorusSymbol T hq)

/-- Non-degenerate positive witness: for every $\mathcal{T} > 0$ and $q \ge 1$, the steady-mode
projection symbol satisfies `IsTorusSpaceLpMultiplier` with bound $1$ and is not almost everywhere
zero at $k = 0$ on $\mathbb{R}^3$. -/
theorem exists_nonzero_isTorusSpaceLpMultiplier (T : ℝ) [Fact (0 < T)]
    {q : ℝ} (hq : 1 ≤ q) :
    ∃ m : ℤ → Euclid3 → ℂ, ¬ (m 0 =ᵐ[volume] 0) ∧ IsTorusSpaceLpMultiplier T q 1 m := by
  refine ⟨steadyModeTorusSymbol, fun hae ↦ ?_,
    isTorusSpaceLpMultiplier_steadyModeTorusSymbol T hq⟩
  exact one_ne_zero (congrFun (Measure.eq_of_ae_eq hae continuous_const continuous_const) 0)

/-- Constant-sharpness counterexample: for every $\mathcal{T} > 0$, $q > 0$, and $C_m < 1$,
`steadyModeTorusSymbol` fails `IsTorusSpaceLpMultiplier T q C_m`, confirming that the operator
norm bound $C_m = 1$ in `isTorusSpaceLpMultiplier_steadyModeTorusSymbol` is sharp. -/
theorem not_isTorusSpaceLpMultiplier_steadyModeTorusSymbol_lt_one (T : ℝ) [Fact (0 < T)]
    {q C_m : ℝ} (hq : 0 < q) (hC : C_m < 1) :
    ¬ IsTorusSpaceLpMultiplier T q C_m steadyModeTorusSymbol := by
  intro hm
  obtain ⟨χ, hφ, hint_ne, -⟩ := exists_pos_spatial_bump_test T
  let g : ℝ × Euclid3 → ℂ := fun p ↦ (χ p.2 : ℂ)
  have hg : IsComplexPeriodicSpaceTimeTest T g := IsComplexPeriodicSpaceTimeTest.ofReal hφ
  let G := liftComplexPeriodicSpaceTime T hg
  have hG_eq : G = fun p : AddCircle T × Euclid3 ↦ (χ p.2 : ℂ) := by
    ext ⟨t, x⟩; obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective t; simp [G, g]
  have hfixed : torusSpaceMultiplierOp T steadyModeTorusSymbol G = G := by
    ext ⟨t, x⟩
    rw [torusSpaceMultiplierOp_steadyModeTorusSymbol T hg (t, x)]
    change ∫ s : AddCircle T, G (s, x) ∂(@AddCircle.haarAddCircle T _) = G (t, x)
    simp [hG_eq]
  have hG_mem : MemLp G (ENNReal.ofReal q) (torusSpaceMeasure T) :=
    (continuous_liftComplexPeriodicSpaceTime T hg).memLp_of_hasCompactSupport
      (hasCompactSupport_liftComplexPeriodicSpaceTime T hg)
  have hG_pos : 0 < lpNorm G (ENNReal.ofReal q) (torusSpaceMeasure T) := by
    refine lt_of_le_of_ne lpNorm_nonneg (Ne.symm fun h0 ↦ ?_)
    have he0 : eLpNorm G (ENNReal.ofReal q) (torusSpaceMeasure T) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hG_mem.eLpNorm_lt_top.ne
    have hae : G =ᵐ[torusSpaceMeasure T] 0 :=
      (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hq).ne').mp he0
    have hint0 : ∫ p, G p ∂(torusSpaceMeasure T) = 0 := integral_eq_zero_of_ae hae
    have hcast : G = fun p ↦ (liftPeriodicSpaceTime T (fun q ↦ χ q.2) hφ.periodic p : ℂ) := by
      ext ⟨t, x⟩; obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective t; simp [G, g]
    exact hint_ne (hcast ▸ hint0)
  have hle := (hm.2 g hg).2
  rw [hfixed] at hle
  nlinarith

end SteadyModeProjection

/-! ### Bundled Oseen Torus-Space Multiplier Predicate -/

section OseenTorusMultipliers

/-- Bundled $L^q(\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3)$ multiplier boundedness with common
constant $B \ge 1$ for all four discrete-continuous Oseen resolvent symbols $m_0$, $m_1$, $m_2$,
and $(m_{j,\ell})_{j,\ell \in \mathrm{Fin}\,3}$ at angular frequency $\omega = 2\pi / \mathcal{T}$
in the rotating Oseen multiplier hierarchy. -/
def HasAllOseenTorusMultipliers (T lam s q B : ℝ) [Fact (0 < T)] : Prop :=
  let om : ℝ := 2 * Real.pi / T
  1 ≤ B ∧
    IsTorusSpaceLpMultiplier T q B (fun k ξ ↦ oseenMultiplierM0 s om lam (k : ℝ) ξ) ∧
    IsTorusSpaceLpMultiplier T q B (fun k ξ ↦ oseenMultiplierM1 s om lam (k : ℝ) ξ) ∧
    IsTorusSpaceLpMultiplier T q B (fun k ξ ↦ oseenMultiplierM2 s om lam (k : ℝ) ξ) ∧
    ∀ j l : Fin 3,
      IsTorusSpaceLpMultiplier T q B (fun k ξ ↦ oseenMultiplierHess s om lam (k : ℝ) j l ξ)

/-- Unfolding characterization of `HasAllOseenTorusMultipliers`. -/
@[simp, grind =]
lemma hasAllOseenTorusMultipliers_iff {T lam s q B : ℝ} [Fact (0 < T)] :
    HasAllOseenTorusMultipliers T lam s q B ↔
      1 ≤ B ∧
        IsTorusSpaceLpMultiplier T q B
          (fun k ξ ↦ oseenMultiplierM0 s (2 * Real.pi / T) lam (k : ℝ) ξ) ∧
        IsTorusSpaceLpMultiplier T q B
          (fun k ξ ↦ oseenMultiplierM1 s (2 * Real.pi / T) lam (k : ℝ) ξ) ∧
        IsTorusSpaceLpMultiplier T q B
          (fun k ξ ↦ oseenMultiplierM2 s (2 * Real.pi / T) lam (k : ℝ) ξ) ∧
        ∀ j l : Fin 3,
          IsTorusSpaceLpMultiplier T q B
            (fun k ξ ↦ oseenMultiplierHess s (2 * Real.pi / T) lam (k : ℝ) j l ξ) := Iff.rfl

/-- Monotonicity of `HasAllOseenTorusMultipliers` in the common operator norm bound $B$. -/
theorem HasAllOseenTorusMultipliers.mono_bound {T lam s q B₁ B₂ : ℝ} [Fact (0 < T)]
    (h : HasAllOseenTorusMultipliers T lam s q B₁) (hB : B₁ ≤ B₂) :
    HasAllOseenTorusMultipliers T lam s q B₂ :=
  ⟨h.1.trans hB, h.2.1.mono_const hB, h.2.2.1.mono_const hB, h.2.2.2.1.mono_const hB,
    fun j l ↦ (h.2.2.2.2 j l).mono_const hB⟩

/-- Non-degenerate negative witness: `HasAllOseenTorusMultipliers` never holds with $B < 1$. -/
theorem not_hasAllOseenTorusMultipliers_neg_bound {T lam s q B : ℝ} [Fact (0 < T)] (hB : B < 1) :
    ¬ HasAllOseenTorusMultipliers T lam s q B :=
  fun h ↦ (not_le_of_gt hB) h.1

end OseenTorusMultipliers

end TauCeti.PDE
