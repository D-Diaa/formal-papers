module

public import PaperLib.Probability.LevyProcess.HuntHypothesis
public import PaperLib.Probability.LevyProcess.LevyKhintchineDecomp

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Unit-Ball Lévy–Khintchine Triplets and Characteristic Exponents

Develops the unit-ball indicator-truncated Lévy–Khintchine characteristic triplet
`ProbabilityTheory.BallLevyTriplet` on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), its canonical
bijection with the smooth-truncation triplet `ProbabilityTheory.LevyTriplet`, its explicit
characteristic exponent `BallLevyTriplet.charExponent`, Hermitian symmetry, nonnegativity,
zero-real-part drift rigidity, and Gaussian and Poisson triplet witnesses (Sato, *Lévy Processes
and Infinitely Divisible Distributions*, Cambridge Univ. Press, 1999, §8).

## Main declarations

* `ProbabilityTheory.BallLevyTriplet`, `ProbabilityTheory.BallLevyTriplet.toLevyTriplet`,
  `ProbabilityTheory.BallLevyTriplet.ofLevyTriplet`,
  `ProbabilityTheory.BallLevyTriplet.toLevyTriplet_injective`.
* `ProbabilityTheory.BallLevyTriplet.charExponent`,
  `ProbabilityTheory.BallLevyTriplet.charExponent_eq`,
  `ProbabilityTheory.BallLevyTriplet.re_charExponent_eq`,
  `ProbabilityTheory.BallLevyTriplet.charExponent_injective`,
  `ProbabilityTheory.exists_ballLevyTriplet_of_measure_cond`.
* `ProbabilityTheory.BallLevyTriplet.re_charExponent_nonneg`,
  `ProbabilityTheory.BallLevyTriplet.charExponent_neg`,
  `ProbabilityTheory.BallLevyTriplet.re_charExponent_eq_zero_iff`.
* `ProbabilityTheory.BallLevyTriplet.stdGaussian`,
  `ProbabilityTheory.BallLevyTriplet.charExponent_stdGaussian`,
  `ProbabilityTheory.BallLevyTriplet.poisson`,
  `ProbabilityTheory.BallLevyTriplet.charExponent_poisson`,
  `ProbabilityTheory.BallLevyTriplet.not_re_charExponent_eq_zero_stdGaussian`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology ComplexConjugate

namespace ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Unit-ball Lévy triplets and general measure construction -/

section BallLevyTripletSection

/-- A unit-ball indicator-truncated Lévy characteristic triplet `(cov, drift, levyMeasure)` on
$\mathbb{R}^d$, corresponding to the characteristic exponent
$\psi(z) = \frac{1}{2}\langle z, \mathrm{cov}\,z\rangle - i\langle \mathrm{drift}, z\rangle +
\int (1 + i\langle z, s\rangle \mathbf{1}_{\{\|s\| < 1\}} - e^{i\langle z, s\rangle})\,d\nu(s)$. -/
@[ext]
structure BallLevyTriplet (d : ℕ) where
  /-- The Gaussian covariance matrix $A \in \mathbb{R}^{d \times d}$. -/
  cov : Matrix (Fin d) (Fin d) ℝ
  /-- Positive semidefiniteness of the Gaussian covariance matrix `cov`. -/
  cov_posSemidef : cov.PosSemidef
  /-- The drift vector $\gamma \in \mathbb{R}^d$ relative to the unit-ball truncation
  $\mathbf{1}_{\{\|s\| < 1\}}$. -/
  drift : EuclideanSpace ℝ (Fin d)
  /-- The Lévy jump intensity measure $\nu$ on $\mathbb{R}^d$. -/
  levyMeasure : Measure (EuclideanSpace ℝ (Fin d))
  /-- Proof that `levyMeasure` is a Lévy measure. -/
  isLevyMeasure : IsLevyMeasure levyMeasure

namespace BallLevyTriplet

variable {d : ℕ}

@[simp] theorem mk_cov (cov : Matrix (Fin d) (Fin d) ℝ) (hcov : cov.PosSemidef)
    (drift : EuclideanSpace ℝ (Fin d)) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (hν : IsLevyMeasure ν) : (BallLevyTriplet.mk cov hcov drift ν hν).cov = cov := rfl

@[simp] theorem mk_drift (cov : Matrix (Fin d) (Fin d) ℝ) (hcov : cov.PosSemidef)
    (drift : EuclideanSpace ℝ (Fin d)) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (hν : IsLevyMeasure ν) : (BallLevyTriplet.mk cov hcov drift ν hν).drift = drift := rfl

@[simp] theorem mk_levyMeasure (cov : Matrix (Fin d) (Fin d) ℝ) (hcov : cov.PosSemidef)
    (drift : EuclideanSpace ℝ (Fin d)) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (hν : IsLevyMeasure ν) : (BallLevyTriplet.mk cov hcov drift ν hν).levyMeasure = ν := rfl

@[simp] theorem eta (τ : BallLevyTriplet d) :
    BallLevyTriplet.mk τ.cov τ.cov_posSemidef τ.drift τ.levyMeasure τ.isLevyMeasure = τ := rfl

/-- Canonical conversion from a unit-ball `BallLevyTriplet d` to a smooth-truncation
`LevyTriplet d`. -/
def toLevyTriplet (τ : BallLevyTriplet d) : LevyTriplet d :=
  LevyTriplet.ofBallTriplet (-τ.drift) τ.cov τ.cov_posSemidef τ.levyMeasure τ.isLevyMeasure

/-- Defining equation for `ProbabilityTheory.BallLevyTriplet.toLevyTriplet`. -/
theorem toLevyTriplet_def (τ : BallLevyTriplet d) :
    τ.toLevyTriplet =
      LevyTriplet.ofBallTriplet (-τ.drift) τ.cov τ.cov_posSemidef τ.levyMeasure τ.isLevyMeasure :=
  by rfl

@[simp, grind =] theorem toLevyTriplet_cov (τ : BallLevyTriplet d) :
    τ.toLevyTriplet.cov = τ.cov := by simp [toLevyTriplet_def]

@[simp, grind =] theorem toLevyTriplet_levyMeasure (τ : BallLevyTriplet d) :
    τ.toLevyTriplet.levyMeasure = τ.levyMeasure := by simp [toLevyTriplet_def]

/-- Drift component of `τ.toLevyTriplet` in terms of `τ.drift` and `τ.levyMeasure`. -/
theorem toLevyTriplet_drift (τ : BallLevyTriplet d) :
    τ.toLevyTriplet.drift = τ.drift + ∫ x, (1 / (1 + ‖x‖ ^ 2) -
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ ↦ (1 : ℝ)) x) • x
      ∂τ.levyMeasure := by simp [toLevyTriplet_def]

/-- Injectivity of `BallLevyTriplet.toLevyTriplet`. -/
theorem toLevyTriplet_injective : Function.Injective (toLevyTriplet (d := d)) := by
  intro τ₁ τ₂ h
  have hcov : τ₁.cov = τ₂.cov := by simpa using congrArg LevyTriplet.cov h
  have hlevy : τ₁.levyMeasure = τ₂.levyMeasure := by
    simpa using congrArg LevyTriplet.levyMeasure h
  have hdrift_eq := congrArg LevyTriplet.drift h
  rw [toLevyTriplet_drift, toLevyTriplet_drift, hlevy] at hdrift_eq
  exact BallLevyTriplet.ext hcov (add_right_cancel hdrift_eq) hlevy

/-- The unit-ball Lévy–Khintchine characteristic exponent $\psi_\tau(z)$ of `τ : BallLevyTriplet d`,
satisfying $\mathbb{E}[e^{i\langle z, X_t\rangle}] = e^{-t\psi_\tau(z)}$. -/
def charExponent (τ : BallLevyTriplet d) (z : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ballLevyExponent (-τ.drift) τ.cov τ.levyMeasure z

/-- Defining equation for `ProbabilityTheory.BallLevyTriplet.charExponent`. -/
theorem charExponent_def (τ : BallLevyTriplet d) (z : EuclideanSpace ℝ (Fin d)) :
    τ.charExponent z = ballLevyExponent (-τ.drift) τ.cov τ.levyMeasure z := by rfl

@[simp, grind =] theorem charExponent_zero (τ : BallLevyTriplet d) :
    τ.charExponent 0 = 0 := by simp [charExponent_def]

/-- Explicit Lévy–Khintchine integral expansion of `τ.charExponent z`. -/
theorem charExponent_eq (τ : BallLevyTriplet d) (z : EuclideanSpace ℝ (Fin d)) :
    τ.charExponent z =
      (((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ τ.cov.mulVec z.ofLp) : ℝ) : ℂ) -
        Complex.I * (⟪τ.drift, z⟫ : ℂ) +
        ∫ s, (1 + Complex.I * (⟪z, s⟫ : ℂ) *
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ ↦ (1 : ℝ)) s -
          Complex.exp (Complex.I * (⟪z, s⟫ : ℂ))) ∂τ.levyMeasure := by
  rw [charExponent_def, ballLevyExponent_def]
  have hlin : Complex.I * (⟪-τ.drift, z⟫ : ℂ) +
      (((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ τ.cov.mulVec z.ofLp) : ℝ) : ℂ) =
      (((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ τ.cov.mulVec z.ofLp) : ℝ) : ℂ) -
        Complex.I * (⟪τ.drift, z⟫ : ℂ) := by rw [inner_neg_left, Complex.ofReal_neg]; ring
  have hint : ∫ x, ballLevyIntegrand z x ∂τ.levyMeasure =
      ∫ s, (1 + Complex.I * (⟪z, s⟫ : ℂ) *
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ ↦ (1 : ℝ)) s -
        Complex.exp (Complex.I * (⟪z, s⟫ : ℂ))) ∂τ.levyMeasure := by
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    rw [ballLevyIntegrand_def]
    by_cases hs : s ∈ Metric.ball (0 : Euc d) 1
    · simp only [Set.indicator_of_mem hs, Complex.ofReal_one, mul_one]; ring
    · simp only [Set.indicator_of_notMem hs, Complex.ofReal_zero, mul_zero, add_zero]
  rw [hlin, hint]

/-- Real part of `τ.charExponent z`. -/
theorem re_charExponent_eq (τ : BallLevyTriplet d) (z : EuclideanSpace ℝ (Fin d)) :
    (τ.charExponent z).re =
      (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ τ.cov.mulVec z.ofLp) +
        ∫ x, (1 - Real.cos ⟪z, x⟫) ∂τ.levyMeasure :=
  re_ballLevyExponent (-τ.drift) τ.cov τ.isLevyMeasure z

/-- Continuity of `τ.charExponent`. -/
@[fun_prop] theorem continuous_charExponent (τ : BallLevyTriplet d) :
    Continuous τ.charExponent :=
  continuous_ballLevyExponent (-τ.drift) τ.cov τ.isLevyMeasure

/-- Relation between `levyKhintchineExponent τ.toLevyTriplet` and `τ.charExponent`. -/
theorem levyKhintchineExponent_toLevyTriplet (τ : BallLevyTriplet d)
    (z : EuclideanSpace ℝ (Fin d)) :
    levyKhintchineExponent τ.toLevyTriplet z = -τ.charExponent z :=
  levyKhintchineExponent_ofBallTriplet (-τ.drift) τ.cov τ.cov_posSemidef τ.levyMeasure
    τ.isLevyMeasure z

/-- Injectivity of `BallLevyTriplet.charExponent`. -/
theorem charExponent_injective : Function.Injective (charExponent (d := d)) := by
  intro τ₁ τ₂ h
  have hexp : levyKhintchineExponent τ₁.toLevyTriplet =
      levyKhintchineExponent τ₂.toLevyTriplet := by
    ext z; rw [levyKhintchineExponent_toLevyTriplet, levyKhintchineExponent_toLevyTriplet,
      congrFun h z]
  exact toLevyTriplet_injective (levyTriplet_eq_of_levyKhintchineExponent_eq hexp)

/-- Canonical conversion from a smooth-truncation `LevyTriplet d` to a unit-ball
`BallLevyTriplet d`. -/
def ofLevyTriplet (σ : LevyTriplet d) : BallLevyTriplet d where
  cov := σ.cov
  cov_posSemidef := σ.cov_posSemidef
  drift := σ.drift - ∫ x, (1 / (1 + ‖x‖ ^ 2) -
    (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ ↦ (1 : ℝ)) x) • x
    ∂σ.levyMeasure
  levyMeasure := σ.levyMeasure
  isLevyMeasure := σ.isLevyMeasure

/-- Defining equation for `ProbabilityTheory.BallLevyTriplet.ofLevyTriplet`. -/
theorem ofLevyTriplet_def (σ : LevyTriplet d) :
    ofLevyTriplet σ =
      { cov := σ.cov
        cov_posSemidef := σ.cov_posSemidef
        drift := σ.drift - ∫ x, (1 / (1 + ‖x‖ ^ 2) -
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ ↦ (1 : ℝ)) x) • x
          ∂σ.levyMeasure
        levyMeasure := σ.levyMeasure
        isLevyMeasure := σ.isLevyMeasure } := by rfl

@[simp, grind =] theorem ofLevyTriplet_cov (σ : LevyTriplet d) :
    (ofLevyTriplet σ).cov = σ.cov := by rfl

@[simp, grind =] theorem ofLevyTriplet_levyMeasure (σ : LevyTriplet d) :
    (ofLevyTriplet σ).levyMeasure = σ.levyMeasure := by rfl

@[simp, grind =] theorem toLevyTriplet_ofLevyTriplet (σ : LevyTriplet d) :
    (ofLevyTriplet σ).toLevyTriplet = σ := by
  ext : 1
  · simp [toLevyTriplet_drift, ofLevyTriplet]
  · simp
  · simp

@[simp, grind =] theorem ofLevyTriplet_toLevyTriplet (τ : BallLevyTriplet d) :
    ofLevyTriplet τ.toLevyTriplet = τ :=
  toLevyTriplet_injective (toLevyTriplet_ofLevyTriplet τ.toLevyTriplet)

@[simp, grind =] theorem charExponent_ofLevyTriplet (σ : LevyTriplet d)
    (z : EuclideanSpace ℝ (Fin d)) :
    (ofLevyTriplet σ).charExponent z = -levyKhintchineExponent σ z := by
  have h := levyKhintchineExponent_toLevyTriplet (ofLevyTriplet σ) z
  rw [toLevyTriplet_ofLevyTriplet] at h
  exact (neg_eq_iff_eq_neg.mpr h).symm

/-- Nonnegativity of `(τ.charExponent z).re` for any `τ : BallLevyTriplet d`. -/
theorem re_charExponent_nonneg (τ : BallLevyTriplet d) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ (τ.charExponent z).re :=
  re_ballLevyExponent_nonneg (-τ.drift) τ.cov_posSemidef τ.isLevyMeasure z

/-- Hermitian symmetry `τ.charExponent (-z) = star (τ.charExponent z)`. -/
theorem charExponent_neg (τ : BallLevyTriplet d) (z : EuclideanSpace ℝ (Fin d)) :
    τ.charExponent (-z) = star (τ.charExponent z) := by
  rw [charExponent_eq, charExponent_eq]
  have hquad : (((1 / 2 : ℝ) * ((-z).ofLp ⬝ᵥ τ.cov.mulVec (-z).ofLp) : ℝ) : ℂ) -
      Complex.I * (⟪τ.drift, -z⟫ : ℂ) =
      conj ((((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ τ.cov.mulVec z.ofLp) : ℝ) : ℂ) -
        Complex.I * (⟪τ.drift, z⟫ : ℂ)) := by
    have hdot : (-z).ofLp ⬝ᵥ τ.cov.mulVec (-z).ofLp = z.ofLp ⬝ᵥ τ.cov.mulVec z.ofLp := by
      simp [Matrix.mulVec_neg]
    rw [hdot, inner_neg_right, Complex.ofReal_neg]
    simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hint : (∫ s, (1 + Complex.I * (⟪-z, s⟫ : ℂ) *
      (Metric.ball (0 : Euc d) 1).indicator (fun _ ↦ (1 : ℝ)) s -
      Complex.exp (Complex.I * (⟪-z, s⟫ : ℂ))) ∂τ.levyMeasure) =
      conj (∫ s, (1 + Complex.I * (⟪z, s⟫ : ℂ) *
        (Metric.ball (0 : Euc d) 1).indicator (fun _ ↦ (1 : ℝ)) s -
        Complex.exp (Complex.I * (⟪z, s⟫ : ℂ))) ∂τ.levyMeasure) := by
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    simp_rw [inner_neg_left, Complex.ofReal_neg]
    simp only [map_sub, map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_conj]
    have hexp : Complex.I * -(⟪z, s⟫ : ℂ) = -Complex.I * (⟪z, s⟫ : ℂ) := by ring
    rw [hexp]
  change _ = conj _
  rw [map_add, hquad, hint]

private lemma matrix_eq_zero_of_posSemidef_dotProduct_eq_zero
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    (hquad : ∀ v : Fin d → ℝ, v ⬝ᵥ A.mulVec v = 0) : A = 0 := by
  ext i j
  have hdiag : ∀ k : Fin d, A k k = 0 := fun k ↦ by
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hquad (Pi.single k (1 : ℝ))
  have hsum := hquad (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
  have hsym : A j i = A i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.isHermitian.eq i) j
  have hexpand : (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)) ⬝ᵥ
      A.mulVec (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)) =
      A i i + A i j + A j i + A j j := by
    simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.single_apply, mul_add, add_mul,
      Finset.sum_add_distrib]; simp; ring
  rw [hexpand, hdiag i, hdiag j, hsym] at hsum
  simp only [Matrix.zero_apply]; linarith

/-- Zero-real-part rigidity for `BallLevyTriplet`: `(τ.charExponent z).re = 0` for all $z$ if
and only if `τ.cov = 0 ∧ τ.levyMeasure = 0`. -/
theorem re_charExponent_eq_zero_iff (τ : BallLevyTriplet d) :
    (∀ z, (τ.charExponent z).re = 0) ↔ τ.cov = 0 ∧ τ.levyMeasure = 0 := by
  constructor
  · intro hz
    have hcov_quad : ∀ z : Euc d, z.ofLp ⬝ᵥ τ.cov.mulVec z.ofLp = 0 := fun z ↦ by
      have hz' := hz z; rw [τ.re_charExponent_eq z] at hz'
      have h1 : 0 ≤ (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ τ.cov.mulVec z.ofLp) := by
        simpa [star_trivial] using mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)
          (τ.cov_posSemidef.dotProduct_mulVec_nonneg z.ofLp)
      linarith [integral_nonneg (μ := τ.levyMeasure)
        fun x ↦ sub_nonneg.mpr (Real.cos_le_one ⟪z, x⟫)]
    have hcov0 : τ.cov = 0 :=
      matrix_eq_zero_of_posSemidef_dotProduct_eq_zero τ.cov_posSemidef
        fun v ↦ hcov_quad (WithLp.toLp 2 v)
    have hint0 : ∀ z : Euc d, ∫ x, (1 - Real.cos ⟪z, x⟫) ∂τ.levyMeasure = 0 := fun z ↦ by
      have hz' := hz z; rwa [τ.re_charExponent_eq z, hcov_quad z, mul_zero, zero_add] at hz'
    have hae_all : ∀ᵐ x ∂τ.levyMeasure,
        ∀ p : ℚ × Fin d, 1 - Real.cos ⟪(p.1 : ℝ) • EuclideanSpace.single p.2 (1 : ℝ), x⟫ = 0 :=
      ae_all_iff.mpr fun p ↦
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ sub_nonneg.mpr (Real.cos_le_one _))
          (τ.isLevyMeasure.integrable_one_sub_cos
            ((p.1 : ℝ) • EuclideanSpace.single p.2 (1 : ℝ)))).mp
          (hint0 ((p.1 : ℝ) • EuclideanSpace.single p.2 (1 : ℝ)))
    have hae_zero : ∀ᵐ x ∂τ.levyMeasure, x = 0 := by
      filter_upwards [hae_all] with x hx
      ext i
      by_contra hxi
      have hcos_rat : ∀ q : ℚ, Real.cos ((q : ℝ) * x i) = 1 := fun q ↦ by
        have hq := hx (q, i)
        rw [real_inner_smul_left, EuclideanSpace.inner_single_left] at hq
        simp at hq
        linarith
      have hcos_real : ∀ t : ℝ, Real.cos (t * x i) = 1 := fun t ↦ by
        obtain ⟨q, -, _, hq_lim⟩ :=
          Rat.denseRange_cast.exists_seq_strictAnti_tendsto Rat.cast_strictMono.monotone t
        exact tendsto_nhds_unique
          (((by fun_prop : Continuous fun s : ℝ ↦ Real.cos (s * x i)).continuousAt.tendsto).comp
            hq_lim)
          (tendsto_const_nhds.congr fun n ↦ (hcos_rat (q n)).symm)
      have hpi := hcos_real (Real.pi / x i)
      rw [div_mul_cancel₀ _ hxi, Real.cos_pi] at hpi
      linarith
    have hcompl0 : τ.levyMeasure {(0 : Euc d)}ᶜ = 0 := by
      change τ.levyMeasure {x : Euc d | ¬ x = 0} = 0; rw [← ae_iff]; exact hae_zero
    have huniv0 : τ.levyMeasure Set.univ = 0 := by
      rw [← measure_add_measure_compl isClosed_singleton.measurableSet,
        τ.isLevyMeasure.measure_singleton_zero, hcompl0, add_zero]
    exact ⟨hcov0, Measure.measure_univ_eq_zero.mp huniv0⟩
  · rintro ⟨hcov, hlevy⟩ z; rw [τ.re_charExponent_eq z, hcov, hlevy]; simp

end BallLevyTriplet

/-- Any positive-semidefinite matrix `A`, drift `γ`, and measure `ν` on $\mathbb{R}^d$ with finite
$\int \min(\|s\|^2, 1)\,d\nu(s)$ (without requiring $\nu(\{0\}) = 0$) determine a
`BallLevyTriplet d` with `levyMeasure = ν.restrict {0}ᶜ` whose characteristic exponent agrees with
the integral against `ν`. -/
theorem exists_ballLevyTriplet_of_measure_cond {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosSemidef)
    (γ : EuclideanSpace ℝ (Fin d))
    (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (hν : ∫⁻ s, ENNReal.ofReal (min (‖s‖ ^ 2) 1) ∂ν < ⊤) :
    ∃ τ : BallLevyTriplet d,
      τ.cov = A ∧
      τ.drift = γ ∧
      τ.levyMeasure = ν.restrict {(0 : EuclideanSpace ℝ (Fin d))}ᶜ ∧
      ∀ z : EuclideanSpace ℝ (Fin d),
        τ.charExponent z =
          (((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ A.mulVec z.ofLp) : ℝ) : ℂ) -
            Complex.I * (⟪γ, z⟫ : ℂ) +
            ∫ s, (1 + Complex.I * (⟪z, s⟫ : ℂ) *
              (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ ↦ (1 : ℝ)) s -
              Complex.exp (Complex.I * (⟪z, s⟫ : ℂ))) ∂ν := by
  let S : Set (Euc d) := {(0 : Euc d)}ᶜ
  have hν_levy : IsLevyMeasure (ν.restrict S) := by
    refine ⟨?_, (setLIntegral_le_lintegral _ _).trans_lt hν⟩
    rw [Measure.restrict_apply isClosed_singleton.measurableSet, Set.inter_compl_self,
      measure_empty]
  refine ⟨⟨A, hA, γ, ν.restrict S, hν_levy⟩, rfl, rfl, rfl, fun z ↦ ?_⟩
  rw [BallLevyTriplet.charExponent_eq]; congr 1
  have hf_eq : (fun s : Euc d ↦ 1 + Complex.I * (⟪z, s⟫ : ℂ) *
      (Metric.ball (0 : Euc d) 1).indicator (fun _ ↦ (1 : ℝ)) s -
      Complex.exp (Complex.I * (⟪z, s⟫ : ℂ))) = ballLevyIntegrand z := by
    ext s; rw [ballLevyIntegrand_def]
    by_cases hs : s ∈ Metric.ball (0 : Euc d) 1
    · simp only [Set.indicator_of_mem hs, Complex.ofReal_one, mul_one]; ring
    · simp only [Set.indicator_of_notMem hs, Complex.ofReal_zero, mul_zero, add_zero]
  rw [hf_eq]
  have hf_int_S := hν_levy.integrable_ballLevyIntegrand z
  have hf_meas : Measurable (ballLevyIntegrand z) := by
    have h1 : ballLevyIntegrand z = fun s : Euc d ↦
        (1 - Complex.exp (Complex.I * (⟪z, s⟫ : ℂ))) +
          (Metric.ball (0 : Euc d) 1).indicator (fun s ↦ Complex.I * (⟪z, s⟫ : ℂ)) s :=
      funext fun s ↦ ballLevyIntegrand_def z s
    have hf1 : Measurable (fun s : Euc d ↦ 1 - Complex.exp (Complex.I * (⟪z, s⟫ : ℂ))) := by
      fun_prop
    have hf2 : Measurable
        ((Metric.ball (0 : Euc d) 1).indicator (fun s ↦ Complex.I * (⟪z, s⟫ : ℂ))) :=
      (by fun_prop : Measurable fun s : Euc d ↦ Complex.I * (⟪z, s⟫ : ℂ)).indicator
        Metric.isOpen_ball.measurableSet
    rw [h1]
    exact hf1.add hf2
  have hf_zero : ∀ s ∈ ({(0 : Euc d)} : Set (Euc d)), ballLevyIntegrand z s = 0 :=
    fun s hs ↦ by rw [Set.mem_singleton_iff.mp hs, ballLevyIntegrand_zero_right]
  have hf_int : Integrable (ballLevyIntegrand z) ν := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, ← lintegral_add_compl _ isClosed_singleton.measurableSet,
      setLIntegral_congr_fun isClosed_singleton.measurableSet
        (fun s hs ↦ by rw [hf_zero s hs, eNorm_zero]), lintegral_zero, zero_add]
    exact hf_int_S.2
  change ∫ s, ballLevyIntegrand z s ∂(ν.restrict S) = ∫ s, ballLevyIntegrand z s ∂ν
  rw [← integral_add_compl isClosed_singleton.measurableSet hf_int,
    setIntegral_eq_zero_of_forall_eq_zero hf_zero, zero_add]

/-! ### Gaussian and Poisson unit-ball triplet witnesses -/

/-- Standard Gaussian unit-ball Lévy triplet on $\mathbb{R}^d$ (`cov = 1`, `drift = 0`,
`levyMeasure = 0`). -/
def BallLevyTriplet.stdGaussian (d : ℕ) : BallLevyTriplet d where
  cov := 1
  cov_posSemidef := Matrix.PosSemidef.one
  drift := 0
  levyMeasure := 0
  isLevyMeasure := isLevyMeasure_zero

/-- Defining equation for `ProbabilityTheory.BallLevyTriplet.stdGaussian`. -/
theorem BallLevyTriplet.stdGaussian_def (d : ℕ) :
    BallLevyTriplet.stdGaussian d =
      ⟨1, Matrix.PosSemidef.one, 0, 0, isLevyMeasure_zero⟩ := by rfl

@[simp, grind =]
theorem BallLevyTriplet.charExponent_stdGaussian (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    (BallLevyTriplet.stdGaussian d).charExponent z =
      (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [BallLevyTriplet.charExponent_eq, BallLevyTriplet.stdGaussian_def]
  simp only [Matrix.one_mulVec, inner_zero_left, Complex.ofReal_zero, mul_zero, sub_zero,
    integral_zero_measure, add_zero]
  rw [show z.ofLp ⬝ᵥ z.ofLp = ‖z‖ ^ 2 by rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]]

/-- Unit-rate Poisson jump triplet on $\mathbb{R}^d$ (`d ≥ 1`) with jump at the first coordinate
basis vector $e_0$ (`‖e_0‖ = 1`, so unit-ball compensation vanishes). -/
def BallLevyTriplet.poisson (d : ℕ) [NeZero d] : BallLevyTriplet d where
  cov := 0
  cov_posSemidef := Matrix.PosSemidef.zero
  drift := 0
  levyMeasure := Measure.dirac (EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ))
  isLevyMeasure := isLevyMeasure_dirac fun h ↦ by
    have h0 := congrArg (fun v : Euc d ↦ v ⟨0, NeZero.pos d⟩) h; simp at h0

/-- Defining equation for `ProbabilityTheory.BallLevyTriplet.poisson`. -/
theorem BallLevyTriplet.poisson_def (d : ℕ) [NeZero d] :
    BallLevyTriplet.poisson d =
      ⟨0, Matrix.PosSemidef.zero, 0,
        Measure.dirac (EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ)),
        isLevyMeasure_dirac fun h ↦ by
          have h0 := congrArg (fun v : Euc d ↦ v ⟨0, NeZero.pos d⟩) h; simp at h0⟩ := by rfl

@[simp, grind =]
theorem BallLevyTriplet.charExponent_poisson (d : ℕ) [NeZero d]
    (z : EuclideanSpace ℝ (Fin d)) :
    (BallLevyTriplet.poisson d).charExponent z =
      1 - Complex.exp (Complex.I * (z ⟨0, NeZero.pos d⟩ : ℂ)) := by
  let e₀ : Euc d := EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ)
  have hnot : e₀ ∉ Metric.ball (0 : Euc d) 1 := by simp [Metric.mem_ball, dist_zero_right, e₀]
  rw [BallLevyTriplet.charExponent_eq, BallLevyTriplet.poisson_def]
  simp only [Matrix.zero_mulVec, dotProduct_zero, mul_zero, Complex.ofReal_zero, inner_zero_left,
    sub_zero, zero_add]
  rw [integral_dirac]
  change 1 + Complex.I * (⟪z, e₀⟫ : ℂ) *
      (Metric.ball (0 : Euc d) 1).indicator (fun _ ↦ (1 : ℝ)) e₀ -
      Complex.exp (Complex.I * (⟪z, e₀⟫ : ℂ)) = _
  rw [Set.indicator_of_notMem hnot, Complex.ofReal_zero, mul_zero, add_zero,
    EuclideanSpace.inner_single_right]
  simp

/-- Negative witness: the standard Gaussian triplet on $\mathbb{R}^d$ (`d ≥ 1`) does not have
identically zero real part of its characteristic exponent. -/
theorem BallLevyTriplet.not_re_charExponent_eq_zero_stdGaussian (d : ℕ) [NeZero d] :
    ¬ ∀ z, ((BallLevyTriplet.stdGaussian d).charExponent z).re = 0 := by
  intro hz
  have h0 := hz (EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ))
  rw [BallLevyTriplet.charExponent_stdGaussian] at h0
  simp at h0

end BallLevyTripletSection

end ProbabilityTheory

end
end
