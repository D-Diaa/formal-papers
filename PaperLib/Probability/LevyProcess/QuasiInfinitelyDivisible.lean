module

public import PaperLib.Probability.LevyProcess.LevyKhintchineDecomp
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

/-!
# Quasi-Infinitely Divisible Probability Measures and Signed Lévy Triplets

Develops the theory of quasi-infinitely divisible (QID) probability measures on measurable
commutative additive monoids and on Euclidean space $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`),
following Berger–Kutlu–Lindner (2021):

1. **Definition and algebraic stability** (`IsQuasiInfinitelyDivisibleOn`,
   `isQuasiInfinitelyDivisibleOn_def`, `isQuasiInfinitelyDivisibleOn_iff`,
   `IsInfinitelyDivisible.isQuasiInfinitelyDivisibleOn`, `IsQuasiInfinitelyDivisibleOn.conv`,
   `IsQuasiInfinitelyDivisibleOn.map`, `IsQuasiInfinitelyDivisibleOn.map_linearMap`,
   `isQuasiInfinitelyDivisibleOn_dirac`).
2. **Nonvanishing characteristic functions and unique continuous logarithms**:
   `IsQuasiInfinitelyDivisibleOn.charFun_ne_zero`,
   `IsQuasiInfinitelyDivisibleOn.existsUnique_continuous_log_charFun`,
   `IsQuasiInfinitelyDivisibleOn.logCharFun`, `IsQuasiInfinitelyDivisibleOn.logCharFun_eq_sub`.
3. **Signed/quasi-Lévy triplets and Berger–Kutlu–Lindner (2021, Theorem 2.7)**:
   `QuasiLevyTriplet`, `quasiLevyExponent`, `QuasiLevyTriplet.ofLevyTriplet`,
   `QuasiLevyTriplet.ofFiniteSigned`, `quasiLevyTriplet_eq_of_quasiLevyExponent_eq`,
   `existsUnique_quasiLevyTriplet_of_isQuasiInfinitelyDivisibleOn`,
   `QuasiLevyTriplet.ofQuasiInfinitelyDivisibleOn`.
4. **Second-difference exponential ratio bounds**:
   `norm_secondDiff_ratio_le_of_quasiLevyExponent` and
   `norm_secondDiff_ratio_le_of_complexMeasure`.
5. **Non-vacuity and separation witnesses**:
   `isQuasiInfinitelyDivisibleOn_twoThirds_oneThird`,
   `not_isInfinitelyDivisible_twoThirds_oneThird`, and
   `not_isQuasiInfinitelyDivisibleOn_symmBernoulli`.

## Main declarations

* `ProbabilityTheory.IsQuasiInfinitelyDivisibleOn`,
  `ProbabilityTheory.isQuasiInfinitelyDivisibleOn_def`,
  `ProbabilityTheory.isQuasiInfinitelyDivisibleOn_iff`,
  `ProbabilityTheory.IsInfinitelyDivisible.isQuasiInfinitelyDivisibleOn`,
  `ProbabilityTheory.IsQuasiInfinitelyDivisibleOn.conv`,
  `ProbabilityTheory.IsQuasiInfinitelyDivisibleOn.map`,
  `ProbabilityTheory.IsQuasiInfinitelyDivisibleOn.map_linearMap`,
  `ProbabilityTheory.isQuasiInfinitelyDivisibleOn_dirac`.
* `ProbabilityTheory.IsQuasiInfinitelyDivisibleOn.charFun_ne_zero`,
  `ProbabilityTheory.IsQuasiInfinitelyDivisibleOn.existsUnique_continuous_log_charFun`,
  `ProbabilityTheory.IsQuasiInfinitelyDivisibleOn.logCharFun`,
  `ProbabilityTheory.IsQuasiInfinitelyDivisibleOn.logCharFun_eq_sub`.
* `ProbabilityTheory.QuasiLevyTriplet`, `ProbabilityTheory.quasiLevyExponent`,
  `ProbabilityTheory.QuasiLevyTriplet.ofLevyTriplet`,
  `ProbabilityTheory.QuasiLevyTriplet.ofFiniteSigned`,
  `ProbabilityTheory.quasiLevyTriplet_eq_of_quasiLevyExponent_eq`,
  `ProbabilityTheory.existsUnique_quasiLevyTriplet_of_isQuasiInfinitelyDivisibleOn`,
  `ProbabilityTheory.QuasiLevyTriplet.ofQuasiInfinitelyDivisibleOn`.
* `ProbabilityTheory.norm_secondDiff_ratio_le_of_quasiLevyExponent`,
  `ProbabilityTheory.norm_secondDiff_ratio_le_of_complexMeasure`.
* `ProbabilityTheory.isQuasiInfinitelyDivisibleOn_twoThirds_oneThird`,
  `ProbabilityTheory.not_isInfinitelyDivisible_twoThirds_oneThird`,
  `ProbabilityTheory.not_isQuasiInfinitelyDivisibleOn_symmBernoulli`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology ComplexConjugate

namespace ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Definition and basic stability of quasi-infinite divisibility -/

section Basic

variable {E : Type*} [AddCommMonoid E] [MeasurableSpace E]

/-- A measure $\mu$ on a measurable commutative additive monoid $E$ is *quasi-infinitely
divisible* if it is a probability measure and there exist infinitely divisible probability measures
$\mu_1, \mu_2$ on $E$ such that $\mu_1 = \mu \ast \mu_2$. -/
def IsQuasiInfinitelyDivisibleOn (μ : Measure E) : Prop :=
  IsProbabilityMeasure μ ∧
    ∃ μ₁ μ₂ : Measure E, IsInfinitelyDivisible μ₁ ∧ IsInfinitelyDivisible μ₂ ∧ μ₁ = μ ∗ μ₂

/-- Defining equation for `ProbabilityTheory.IsQuasiInfinitelyDivisibleOn`. -/
theorem isQuasiInfinitelyDivisibleOn_def (μ : Measure E) :
    IsQuasiInfinitelyDivisibleOn μ ↔ IsProbabilityMeasure μ ∧
      ∃ μ₁ μ₂ : Measure E, IsInfinitelyDivisible μ₁ ∧ IsInfinitelyDivisible μ₂ ∧ μ₁ = μ ∗ μ₂ :=
  Iff.rfl

@[simp, grind =]
theorem isQuasiInfinitelyDivisibleOn_iff (μ : Measure E) :
    IsQuasiInfinitelyDivisibleOn μ ↔ IsProbabilityMeasure μ ∧
      ∃ μ₁ μ₂ : Measure E, IsInfinitelyDivisible μ₁ ∧ IsInfinitelyDivisible μ₂ ∧ μ₁ = μ ∗ μ₂ :=
  Iff.rfl

/-- Every quasi-infinitely divisible measure is a probability measure. -/
theorem IsQuasiInfinitelyDivisibleOn.isProbabilityMeasure {μ : Measure E}
    (hμ : IsQuasiInfinitelyDivisibleOn μ) : IsProbabilityMeasure μ := hμ.1

/-- Every infinitely divisible measure on a monoid with measurable addition is quasi-infinitely
divisible. -/
theorem IsInfinitelyDivisible.isQuasiInfinitelyDivisibleOn [MeasurableAdd₂ E] {μ : Measure E}
    (hμ : IsInfinitelyDivisible μ) : IsQuasiInfinitelyDivisibleOn μ := by
  let := hμ.isProbabilityMeasure
  exact ⟨inferInstance, μ, Measure.dirac 0, hμ, isInfinitelyDivisible_dirac_zero, by simp⟩

/-- The convolution of two quasi-infinitely divisible measures is quasi-infinitely divisible. -/
theorem IsQuasiInfinitelyDivisibleOn.conv [MeasurableAdd₂ E] {μ ν : Measure E}
    (hμ : IsQuasiInfinitelyDivisibleOn μ) (hν : IsQuasiInfinitelyDivisibleOn ν) :
    IsQuasiInfinitelyDivisibleOn (μ ∗ ν) := by
  let := hμ.isProbabilityMeasure; let := hν.isProbabilityMeasure
  obtain ⟨μ₁, μ₂, hμ₁, hμ₂, hconv₁⟩ := hμ.2; obtain ⟨ν₁, ν₂, hν₁, hν₂, hconv₂⟩ := hν.2
  let := hμ₁.isProbabilityMeasure; let := hμ₂.isProbabilityMeasure
  let := hν₁.isProbabilityMeasure; let := hν₂.isProbabilityMeasure
  refine ⟨inferInstance, μ₁ ∗ ν₁, μ₂ ∗ ν₂, hμ₁.conv hν₁, hμ₂.conv hν₂, ?_⟩
  rw [hconv₁, hconv₂, Measure.conv_assoc, ← Measure.conv_assoc μ₂ ν ν₂,
    Measure.conv_comm μ₂ ν, Measure.conv_assoc ν μ₂ ν₂, ← Measure.conv_assoc]

/-- The pushforward of a quasi-infinitely divisible measure along a measurable additive
homomorphism is quasi-infinitely divisible. -/
theorem IsQuasiInfinitelyDivisibleOn.map [MeasurableAdd₂ E] {F : Type*} [AddCommMonoid F]
    [MeasurableSpace F] [MeasurableAdd₂ F] {μ : Measure E}
    (hμ : IsQuasiInfinitelyDivisibleOn μ) (f : E →+ F) (hf : Measurable f) :
    IsQuasiInfinitelyDivisibleOn (μ.map f) := by
  let := hμ.isProbabilityMeasure
  obtain ⟨μ₁, μ₂, hμ₁, hμ₂, hconv⟩ := hμ.2
  let := hμ₂.isProbabilityMeasure
  refine ⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance,
    μ₁.map f, μ₂.map f, hμ₁.map f hf, hμ₂.map f hf, ?_⟩
  rw [hconv, Measure.map_conv_addMonoidHom f hf]

/-- Linear pushforwards preserve quasi-infinite divisibility on Euclidean spaces. -/
theorem IsQuasiInfinitelyDivisibleOn.map_linearMap {d m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsQuasiInfinitelyDivisibleOn μ)
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    IsQuasiInfinitelyDivisibleOn (μ.map L) :=
  hμ.map L.toAddMonoidHom L.continuous_of_finiteDimensional.measurable

/-- Every Dirac point mass on a real vector space with measurable addition is quasi-infinitely
divisible. -/
theorem isQuasiInfinitelyDivisibleOn_dirac [Module ℝ E] [MeasurableAdd₂ E] (x : E) :
    IsQuasiInfinitelyDivisibleOn (Measure.dirac x) := by
  have hID : IsInfinitelyDivisible (Measure.dirac x) := by
    refine (isInfinitelyDivisible_iff _).mpr ⟨inferInstance, fun n hn ↦
      ⟨Measure.dirac ((n : ℝ)⁻¹ • x), inferInstance, ?_⟩⟩
    rw [Measure.convolutionPower_dirac, ← Nat.cast_smul_eq_nsmul ℝ n, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]
  exact hID.isQuasiInfinitelyDivisibleOn

end Basic

/-! ### Nonvanishing characteristic function and unique continuous logarithm -/

section LogCharFun

variable {d : ℕ}

/-- **Nonvanishing characteristic function**: the characteristic function of any quasi-infinitely
divisible probability measure on $\mathbb{R}^d$ never vanishes. -/
theorem IsQuasiInfinitelyDivisibleOn.charFun_ne_zero {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsQuasiInfinitelyDivisibleOn μ) (u : EuclideanSpace ℝ (Fin d)) : charFun μ u ≠ 0 := by
  let := hμ.isProbabilityMeasure
  obtain ⟨μ₁, μ₂, h₁, h₂, hconv⟩ := hμ.2
  let := h₂.isProbabilityMeasure
  intro h0; apply h₁.charFun_ne_zero u; rw [hconv, charFun_conv, h0, zero_mul]

/-- **Unique continuous logarithm** of the characteristic function of a quasi-infinitely divisible
probability measure on $\mathbb{R}^d$, normalized by $\psi(0) = 0$. -/
theorem IsQuasiInfinitelyDivisibleOn.existsUnique_continuous_log_charFun
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsQuasiInfinitelyDivisibleOn μ) :
    ∃! ψ : EuclideanSpace ℝ (Fin d) → ℂ,
      Continuous ψ ∧ ψ 0 = 0 ∧ ∀ u, charFun μ u = Complex.exp (ψ u) := by
  let := hμ.isProbabilityMeasure
  obtain ⟨μ₁, μ₂, h₁, h₂, hconv⟩ := hμ.2
  let := h₂.isProbabilityMeasure
  refine ⟨h₁.logCharFun - h₂.logCharFun,
    ⟨h₁.continuous_logCharFun.sub h₂.continuous_logCharFun, by simp, fun u ↦ ?_⟩, ?_⟩
  · have hmul : charFun μ₁ u = charFun μ u * charFun μ₂ u := by rw [hconv, charFun_conv]
    rw [Pi.sub_apply, Complex.exp_sub, h₁.exp_logCharFun, h₂.exp_logCharFun, hmul,
      mul_div_cancel_right₀ _ (h₂.charFun_ne_zero u)]
  · rintro ψ ⟨hψc, hψ0, hψexp⟩
    have hsum : ψ + h₂.logCharFun = h₁.logCharFun :=
      h₁.logCharFun_eq (hψc.add h₂.continuous_logCharFun) (by simp [hψ0]) fun u ↦ by
        rw [Pi.add_apply, Complex.exp_add, ← hψexp u, h₂.exp_logCharFun, hconv, charFun_conv]
    exact eq_sub_of_add_eq hsum

/-- The canonical continuous logarithm $\psi : \mathbb{R}^d \to \mathbb{C}$ of the characteristic
function of a quasi-infinitely divisible probability measure $\mu$, normalized by
$\psi(0) = 0$. -/
def IsQuasiInfinitelyDivisibleOn.logCharFun {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsQuasiInfinitelyDivisibleOn μ) : EuclideanSpace ℝ (Fin d) → ℂ :=
  hμ.existsUnique_continuous_log_charFun.exists.choose

/-- Continuity of `IsQuasiInfinitelyDivisibleOn.logCharFun`. -/
@[fun_prop]
theorem IsQuasiInfinitelyDivisibleOn.continuous_logCharFun
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsQuasiInfinitelyDivisibleOn μ) :
    Continuous hμ.logCharFun :=
  hμ.existsUnique_continuous_log_charFun.exists.choose_spec.1

@[simp, grind =]
theorem IsQuasiInfinitelyDivisibleOn.logCharFun_zero
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsQuasiInfinitelyDivisibleOn μ) :
    hμ.logCharFun 0 = 0 :=
  hμ.existsUnique_continuous_log_charFun.exists.choose_spec.2.1

/-- Exponential identity $\widehat{\mu}(u) = \exp(\psi(u))$. -/
theorem IsQuasiInfinitelyDivisibleOn.exp_logCharFun
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsQuasiInfinitelyDivisibleOn μ)
    (u : EuclideanSpace ℝ (Fin d)) :
    Complex.exp (hμ.logCharFun u) = charFun μ u :=
  (hμ.existsUnique_continuous_log_charFun.exists.choose_spec.2.2 u).symm

/-- Uniqueness characterization of `IsQuasiInfinitelyDivisibleOn.logCharFun`. -/
theorem IsQuasiInfinitelyDivisibleOn.logCharFun_eq
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsQuasiInfinitelyDivisibleOn μ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℂ} (hψc : Continuous ψ) (hψ0 : ψ 0 = 0)
    (hψexp : ∀ u, charFun μ u = Complex.exp (ψ u)) : ψ = hμ.logCharFun :=
  hμ.existsUnique_continuous_log_charFun.unique ⟨hψc, hψ0, hψexp⟩
    hμ.existsUnique_continuous_log_charFun.exists.choose_spec

/-- Hermitian symmetry $\psi(-u) = \overline{\psi(u)}$ of
`IsQuasiInfinitelyDivisibleOn.logCharFun`. -/
theorem IsQuasiInfinitelyDivisibleOn.logCharFun_neg
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsQuasiInfinitelyDivisibleOn μ)
    (u : EuclideanSpace ℝ (Fin d)) :
    hμ.logCharFun (-u) = star (hμ.logCharFun u) := by
  have hconj : (fun v ↦ conj (hμ.logCharFun (-v))) = hμ.logCharFun :=
    hμ.logCharFun_eq (Complex.continuous_conj.comp (hμ.continuous_logCharFun.comp continuous_neg))
      (by simp) fun v ↦ by rw [Complex.exp_conj, hμ.exp_logCharFun, charFun_neg, Complex.conj_conj]
  simpa using (congrFun hconj (-u)).symm

/-- Whenever $\mu_1 = \mu \ast \mu_2$ with $\mu_1, \mu_2$ infinitely divisible, the canonical
continuous log-characteristic function of $\mu$ equals $\psi_{\mu_1} - \psi_{\mu_2}$. -/
theorem IsQuasiInfinitelyDivisibleOn.logCharFun_eq_sub
    {μ μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsQuasiInfinitelyDivisibleOn μ)
    (h₁ : IsInfinitelyDivisible μ₁) (h₂ : IsInfinitelyDivisible μ₂) (hconv : μ₁ = μ ∗ μ₂) :
    hμ.logCharFun = h₁.logCharFun - h₂.logCharFun := by
  let := hμ.isProbabilityMeasure; let := h₂.isProbabilityMeasure
  refine (hμ.logCharFun_eq (h₁.continuous_logCharFun.sub h₂.continuous_logCharFun)
    (by simp) fun u ↦ ?_).symm
  have hmul : charFun μ₁ u = charFun μ u * charFun μ₂ u := by rw [hconv, charFun_conv]
  rw [Pi.sub_apply, Complex.exp_sub, h₁.exp_logCharFun, h₂.exp_logCharFun, hmul,
    mul_div_cancel_right₀ _ (h₂.charFun_ne_zero u)]

end LogCharFun

/-! ### Signed / quasi-Lévy characteristic triplets and Berger–Kutlu–Lindner (2021, Thm. 2.7) -/

section QuasiLevyTriplet

/-- A signed (quasi-)Lévy characteristic triplet $(b, Q, \nu_+, \nu_-)$ on $\mathbb{R}^d$
relative to the smooth truncation $z \mapsto z / (1 + \|z\|^2)$, where $Q$ is real symmetric and
$\nu_+, \nu_-$ are mutually singular Lévy measures representing $\nu = \nu_+ - \nu_-$. -/
@[ext]
structure QuasiLevyTriplet (d : ℕ) where
  /-- The drift vector $b \in \mathbb{R}^d$ relative to $z \mapsto z / (1 + \|z\|^2)$. -/
  drift : EuclideanSpace ℝ (Fin d)
  /-- The symmetric matrix $Q \in \mathbb{R}^{d \times d}$ of the quadratic term. -/
  cov : Matrix (Fin d) (Fin d) ℝ
  /-- Symmetry of the matrix $Q$. -/
  cov_isSymm : cov.IsSymm
  /-- The positive part $\nu_+$ of the signed Lévy jump measure. -/
  posJump : Measure (EuclideanSpace ℝ (Fin d))
  /-- The negative part $\nu_-$ of the signed Lévy jump measure. -/
  negJump : Measure (EuclideanSpace ℝ (Fin d))
  /-- Proof that `posJump` is a Lévy measure. -/
  posJump_isLevyMeasure : IsLevyMeasure posJump
  /-- Proof that `negJump` is a Lévy measure. -/
  negJump_isLevyMeasure : IsLevyMeasure negJump
  /-- Mutual singularity $\nu_+ \perp \nu_-$. -/
  mutuallySingular : posJump ⟂ₘ negJump

variable {d : ℕ}

/-- The quasi-Lévy–Khintchine characteristic exponent $\Psi_\tau(u)$ associated with a signed
quasi-Lévy triplet $\tau = (b, Q, \nu_+, \nu_-)$ on $\mathbb{R}^d$. -/
def quasiLevyExponent (τ : QuasiLevyTriplet d) (u : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (⟪τ.drift, u⟫ : ℂ) * Complex.I -
    (1 / 2 : ℂ) * ((u.ofLp ⬝ᵥ τ.cov.mulVec u.ofLp : ℝ) : ℂ) +
    (∫ z, levyKhintchineKernel u z ∂τ.posJump - ∫ z, levyKhintchineKernel u z ∂τ.negJump)

/-- Defining equation for `ProbabilityTheory.quasiLevyExponent`. -/
theorem quasiLevyExponent_def (τ : QuasiLevyTriplet d) (u : EuclideanSpace ℝ (Fin d)) :
    quasiLevyExponent τ u =
      (⟪τ.drift, u⟫ : ℂ) * Complex.I -
        (1 / 2 : ℂ) * ((u.ofLp ⬝ᵥ τ.cov.mulVec u.ofLp : ℝ) : ℂ) +
        (∫ z, levyKhintchineKernel u z ∂τ.posJump - ∫ z, levyKhintchineKernel u z ∂τ.negJump) :=
  (rfl)

@[simp, grind =]
theorem quasiLevyExponent_zero (τ : QuasiLevyTriplet d) : quasiLevyExponent τ 0 = 0 := by
  simp [quasiLevyExponent_def]

/-- Hermitian symmetry $\Psi_\tau(-u) = \overline{\Psi_\tau(u)}$ of the quasi-Lévy exponent. -/
theorem quasiLevyExponent_neg (τ : QuasiLevyTriplet d) (u : EuclideanSpace ℝ (Fin d)) :
    quasiLevyExponent τ (-u) = star (quasiLevyExponent τ u) := by
  have hker : ∀ z : Euc d,
      levyKhintchineKernel (-u) z = conj (levyKhintchineKernel u z) := fun z ↦ by
    rw [levyKhintchineKernel_def, levyKhintchineKernel_def, inner_neg_right, neg_div]
    simp [← Complex.exp_conj]
  have hneg_quad : (-u).ofLp ⬝ᵥ τ.cov.mulVec (-u).ofLp = u.ofLp ⬝ᵥ τ.cov.mulVec u.ofLp := by
    change (-u.ofLp) ⬝ᵥ τ.cov.mulVec (-u.ofLp) = _
    rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  rw [quasiLevyExponent_def, quasiLevyExponent_def, inner_neg_right, hneg_quad]
  simp_rw [hker, integral_conj, starRingEnd_apply]
  simp only [star_add, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
    map_div₀, map_one, map_ofNat]
  push_cast; ring

private lemma continuous_levyJumpIntegral {ν : Measure (Euc d)} (hν : IsLevyMeasure ν) :
    Continuous fun u : Euc d ↦ ∫ z, levyKhintchineKernel u z ∂ν := by
  rw [continuous_iff_continuousAt]
  intro u₀; set R : ℝ := ‖u₀‖ + 1; set C : ℝ := 2 + R + 3 * R ^ 2
  refine MeasureTheory.continuousAt_of_dominated (bound := fun z ↦ C * min (1 : ℝ) (‖z‖ ^ 2))
    (Eventually.of_forall fun u ↦ (integrable_levyKhintchineKernel hν u).aestronglyMeasurable)
    (Filter.mem_of_superset (Metric.ball_mem_nhds u₀ zero_lt_one) fun u hu ↦
      ae_of_all _ fun z ↦ (norm_levyKhintchineKernel_le u z).trans <| by
        have hdist : ‖u - u₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
        have huR : ‖u‖ ≤ R := by linarith [norm_sub_norm_le u u₀]
        have hsq : ‖u‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg u) huR 2
        exact mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith)
          (le_min zero_le_one (sq_nonneg _)))
    (hν.integrable_min_one_norm_sq.const_mul C)
    (ae_of_all _ fun z ↦ Continuous.continuousAt <| by
      simp_rw [levyKhintchineKernel_def]
      refine ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul
          continuous_const)).sub continuous_const).sub
        ((Complex.continuous_ofReal.comp ((continuous_const.inner continuous_id).div
          continuous_const (fun _ ↦ (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne'))).mul
          continuous_const))

/-- Global continuity of `quasiLevyExponent τ`. -/
@[fun_prop]
theorem continuous_quasiLevyExponent (τ : QuasiLevyTriplet d) :
    Continuous (quasiLevyExponent τ) := by
  simp_rw [funext (quasiLevyExponent_def τ)]
  have h1 : Continuous fun u : Euc d ↦ (⟪τ.drift, u⟫ : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul continuous_const
  have h2 : Continuous fun u : Euc d ↦
      (1 / 2 : ℂ) * ((u.ofLp ⬝ᵥ τ.cov.mulVec u.ofLp : ℝ) : ℂ) := by
    have hq : ∀ u : Euc d,
        u.ofLp ⬝ᵥ τ.cov.mulVec u.ofLp = ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) τ.cov u⟫ :=
      fun u ↦ by simp [Matrix.inner_toEuclideanCLM]
    simp_rw [hq]
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) τ.cov).continuous))
  exact (h1.sub h2).add ((continuous_levyJumpIntegral τ.posJump_isLevyMeasure).sub
    (continuous_levyJumpIntegral τ.negJump_isLevyMeasure))

/-- Embedding a genuine Lévy triplet $(b, Q, \nu)$ as a quasi-Lévy triplet $(b, Q, \nu, 0)$. -/
def QuasiLevyTriplet.ofLevyTriplet (τ : LevyTriplet d) : QuasiLevyTriplet d where
  drift := τ.drift
  cov := τ.cov
  cov_isSymm := τ.cov_posSemidef.isHermitian.isSymm
  posJump := τ.levyMeasure
  negJump := 0
  posJump_isLevyMeasure := τ.isLevyMeasure
  negJump_isLevyMeasure := isLevyMeasure_zero
  mutuallySingular := Measure.MutuallySingular.zero_right

@[simp, grind =]
theorem QuasiLevyTriplet.ofLevyTriplet_drift (τ : LevyTriplet d) :
    (QuasiLevyTriplet.ofLevyTriplet τ).drift = τ.drift := (rfl)

@[simp, grind =]
theorem QuasiLevyTriplet.ofLevyTriplet_cov (τ : LevyTriplet d) :
    (QuasiLevyTriplet.ofLevyTriplet τ).cov = τ.cov := (rfl)

@[simp, grind =]
theorem QuasiLevyTriplet.ofLevyTriplet_posJump (τ : LevyTriplet d) :
    (QuasiLevyTriplet.ofLevyTriplet τ).posJump = τ.levyMeasure := (rfl)

@[simp, grind =]
theorem QuasiLevyTriplet.ofLevyTriplet_negJump (τ : LevyTriplet d) :
    (QuasiLevyTriplet.ofLevyTriplet τ).negJump = 0 := (rfl)

@[simp, grind =]
theorem quasiLevyExponent_ofLevyTriplet (τ : LevyTriplet d) (u : EuclideanSpace ℝ (Fin d)) :
    quasiLevyExponent (QuasiLevyTriplet.ofLevyTriplet τ) u = levyKhintchineExponent τ u := by
  rw [quasiLevyExponent_def, levyKhintchineExponent_def]
  simp [QuasiLevyTriplet.ofLevyTriplet]

/-- Constructing a quasi-Lévy triplet from a drift $b$, a real symmetric matrix $Q$, and a finite
signed jump measure $\sigma$ satisfying $\sigma(\{0\}) = 0$, via its Jordan decomposition. -/
def QuasiLevyTriplet.ofFiniteSigned (b : EuclideanSpace ℝ (Fin d))
    (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.IsSymm)
    (σ : SignedMeasure (EuclideanSpace ℝ (Fin d))) (h0 : σ {0} = 0) :
    QuasiLevyTriplet d :=
  let j := σ.toJordanDecomposition
  have hzero : j.posPart {0} = 0 ∧ j.negPart {0} = 0 := by
    have hreal : j.posPart.real {0} - j.negPart.real {0} = 0 := by
      have hsub := Measure.toSignedMeasure_sub_apply (μ := j.posPart) (ν := j.negPart)
        (i := {(0 : Euc d)}) isClosed_singleton.measurableSet
      change j.toSignedMeasure {0} = j.posPart.real {0} - j.negPart.real {0} at hsub
      rw [SignedMeasure.toSignedMeasure_toJordanDecomposition, h0] at hsub
      exact hsub.symm
    obtain ⟨S, -, hSpos, hSneg⟩ := j.mutuallySingular
    by_cases hx : (0 : Euc d) ∈ S
    · have hp : j.posPart {0} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hx) hSpos
      have hnr : j.negPart.real {0} = 0 := by
        have hpr : j.posPart.real {0} = 0 := by simp [measureReal_def, hp]
        linarith
      exact ⟨hp, (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hnr⟩
    · have hn : j.negPart {0} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hx) hSneg
      have hpr : j.posPart.real {0} = 0 := by
        have hnr : j.negPart.real {0} = 0 := by simp [measureReal_def, hn]
        linarith
      exact ⟨(measureReal_eq_zero_iff (measure_ne_top _ _)).mp hpr, hn⟩
  { drift := b
    cov := Q
    cov_isSymm := hQ
    posJump := j.posPart
    negJump := j.negPart
    posJump_isLevyMeasure := isLevyMeasure_of_isFiniteMeasure hzero.1
    negJump_isLevyMeasure := isLevyMeasure_of_isFiniteMeasure hzero.2
    mutuallySingular := j.mutuallySingular }

@[simp, grind =]
theorem QuasiLevyTriplet.ofFiniteSigned_drift (b : EuclideanSpace ℝ (Fin d))
    (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.IsSymm)
    (σ : SignedMeasure (EuclideanSpace ℝ (Fin d))) (h0 : σ {0} = 0) :
    (QuasiLevyTriplet.ofFiniteSigned b Q hQ σ h0).drift = b := (rfl)

@[simp, grind =]
theorem QuasiLevyTriplet.ofFiniteSigned_cov (b : EuclideanSpace ℝ (Fin d))
    (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.IsSymm)
    (σ : SignedMeasure (EuclideanSpace ℝ (Fin d))) (h0 : σ {0} = 0) :
    (QuasiLevyTriplet.ofFiniteSigned b Q hQ σ h0).cov = Q := (rfl)

@[simp, grind =]
theorem QuasiLevyTriplet.ofFiniteSigned_posJump (b : EuclideanSpace ℝ (Fin d))
    (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.IsSymm)
    (σ : SignedMeasure (EuclideanSpace ℝ (Fin d))) (h0 : σ {0} = 0) :
    (QuasiLevyTriplet.ofFiniteSigned b Q hQ σ h0).posJump = σ.toJordanDecomposition.posPart :=
  (rfl)

@[simp, grind =]
theorem QuasiLevyTriplet.ofFiniteSigned_negJump (b : EuclideanSpace ℝ (Fin d))
    (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.IsSymm)
    (σ : SignedMeasure (EuclideanSpace ℝ (Fin d))) (h0 : σ {0} = 0) :
    (QuasiLevyTriplet.ofFiniteSigned b Q hQ σ h0).negJump = σ.toJordanDecomposition.negPart :=
  (rfl)

/-- Evaluation of `quasiLevyExponent` on a finite-signed triplet in terms of the vector-measure
integral against $\sigma$. -/
theorem quasiLevyExponent_ofFiniteSigned (b : EuclideanSpace ℝ (Fin d))
    (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.IsSymm)
    (σ : SignedMeasure (EuclideanSpace ℝ (Fin d))) (h0 : σ {0} = 0)
    (u : EuclideanSpace ℝ (Fin d)) :
    quasiLevyExponent (QuasiLevyTriplet.ofFiniteSigned b Q hQ σ h0) u =
      (⟪b, u⟫ : ℂ) * Complex.I - (1 / 2 : ℂ) * ((u.ofLp ⬝ᵥ Q.mulVec u.ofLp : ℝ) : ℂ) +
        ∫ᵛ z, levyKhintchineKernel u z ∂<•σ := by
  rw [quasiLevyExponent_def]
  simp only [QuasiLevyTriplet.ofFiniteSigned_drift, QuasiLevyTriplet.ofFiniteSigned_cov,
    QuasiLevyTriplet.ofFiniteSigned_posJump, QuasiLevyTriplet.ofFiniteSigned_negJump]
  congr 1; set j := σ.toJordanDecomposition
  have hpos_levy : IsLevyMeasure j.posPart :=
    (QuasiLevyTriplet.ofFiniteSigned b Q hQ σ h0).posJump_isLevyMeasure
  have hneg_levy : IsLevyMeasure j.negPart :=
    (QuasiLevyTriplet.ofFiniteSigned b Q hQ σ h0).negJump_isLevyMeasure
  have h1 : j.posPart.toSignedMeasure.Integrable (levyKhintchineKernel u) := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact integrable_levyKhintchineKernel hpos_levy u
  have h2 : j.negPart.toSignedMeasure.Integrable (levyKhintchineKernel u) := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact integrable_levyKhintchineKernel hneg_levy u
  conv_rhs =>
    rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition σ]
    change ∫ᵛ z, levyKhintchineKernel u z ∂<•(j.posPart.toSignedMeasure - j.negPart.toSignedMeasure)
    rw [VectorMeasure.integral_sub_vectorMeasure h1 h2, VectorMeasure.integral_toSignedMeasure,
      VectorMeasure.integral_toSignedMeasure]

private lemma one_sub_cos_le_half_sq (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have hcos : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul' (x / 2); rw [show 2 * (x / 2) = x by ring] at h
    nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
  rw [hcos]
  have hpow := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := x / 2)) 2
  rw [sq_abs, sq_abs] at hpow; linarith

private lemma one_sub_cos_inner_le (u z : Euc d) :
    1 - Real.cos ⟪z, u⟫ ≤ (2 + ‖u‖ ^ 2) * min (1 : ℝ) (‖z‖ ^ 2) := by
  by_cases hz : ‖z‖ ≤ 1
  · rw [min_eq_right (by nlinarith [norm_nonneg z])]
    have hcs : ⟪z, u⟫ ^ 2 ≤ ‖z‖ ^ 2 * ‖u‖ ^ 2 := by
      rw [← sq_abs ⟪z, u⟫, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z u) 2
    nlinarith [one_sub_cos_le_half_sq ⟪z, u⟫, sq_nonneg ‖z‖]
  · rw [min_eq_left (by nlinarith [not_le.mp hz]), mul_one]
    nlinarith [Real.neg_one_le_cos ⟪z, u⟫, sq_nonneg ‖u‖]

private lemma tendsto_jump_re_div_sq {ν : Measure (Euc d)} (hν : IsLevyMeasure ν) (u : Euc d) :
    Tendsto (fun r : ℝ ↦ (-2 * (∫ z, levyKhintchineKernel (r • u) z ∂ν).re) / r ^ 2)
      atTop (𝓝 0) := by
  have hre_eq : ∀ r : ℝ, (-2 * (∫ z, levyKhintchineKernel (r • u) z ∂ν).re) / r ^ 2 =
      ∫ z, 2 * (1 - Real.cos (r * ⟪z, u⟫)) / r ^ 2 ∂ν := fun r ↦ by
    have hint := integrable_levyKhintchineKernel hν (r • u)
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    simp only [Complex.reCLM_apply]
    have hpt : ∀ z : Euc d, -2 * (levyKhintchineKernel (r • u) z).re / r ^ 2 =
        2 * (1 - Real.cos (r * ⟪z, u⟫)) / r ^ 2 := fun z ↦ by
      rw [levyKhintchineKernel_def]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
        Complex.exp_ofReal_mul_I_re, real_inner_smul_right]
      ring
    rw [← integral_const_mul, ← integral_div]
    exact integral_congr_ae (ae_of_all _ hpt)
  simp_rw [hre_eq]
  have h0 : ∫ _ : Euc d, (0 : ℝ) ∂ν = 0 := by simp
  rw [← h0]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z ↦ (4 + ‖u‖ ^ 2) * min (1 : ℝ) (‖z‖ ^ 2)) ?_ ?_
    (hν.integrable_min_one_norm_sq.const_mul (4 + ‖u‖ ^ 2)) (ae_of_all _ fun z ↦ ?_)
  · exact Eventually.of_forall fun r ↦
      ((continuous_const.mul (continuous_const.sub (Real.continuous_cos.comp
        (continuous_const.mul (continuous_id.inner continuous_const))))).div_const
          (r ^ 2)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    refine ae_of_all _ fun z ↦ ?_
    have hr2 : 1 ≤ r ^ 2 := by nlinarith
    have hnn : 0 ≤ 2 * (1 - Real.cos (r * ⟪z, u⟫)) / r ^ 2 :=
      div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (Real.cos_le_one _))) (sq_nonneg r)
    rw [Real.norm_of_nonneg hnn]
    by_cases hz : ‖z‖ ≤ 1
    · rw [min_eq_right (by nlinarith [norm_nonneg z])]
      have hcos : 1 - Real.cos (r * ⟪z, u⟫) ≤ (r * ⟪z, u⟫) ^ 2 / 2 := one_sub_cos_le_half_sq _
      have hcs : ⟪z, u⟫ ^ 2 ≤ ‖z‖ ^ 2 * ‖u‖ ^ 2 := by
        rw [← sq_abs ⟪z, u⟫, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z u) 2
      have hle : 2 * (1 - Real.cos (r * ⟪z, u⟫)) / r ^ 2 ≤ ⟪z, u⟫ ^ 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg r]
      exact hle.trans (hcs.trans (by nlinarith [sq_nonneg ‖z‖]))
    · rw [min_eq_left (by nlinarith [not_le.mp hz]), mul_one]
      have hcos : 2 * (1 - Real.cos (r * ⟪z, u⟫)) ≤ 4 := by
        linarith [Real.neg_one_le_cos (r * ⟪z, u⟫)]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ‖u‖]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
      (fun r ↦ div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (Real.cos_le_one _)))
        (sq_nonneg r))
      (fun r ↦ div_le_div_of_nonneg_right
        (by linarith [Real.neg_one_le_cos (r * ⟪z, u⟫)] : 2 * (1 - Real.cos (r * ⟪z, u⟫)) ≤ 4)
        (sq_nonneg r))

/-- Quadratic asymptotic extraction of the symmetric covariance matrix from a quasi-Lévy
exponent: $-2\,\mathrm{Re}\,\Psi_\tau(r u) / r^2 \to u^{\mathsf{T}} Q u$ as $r \to \infty$. -/
theorem tendsto_quasiLevyExponent_re_div_sq (τ : QuasiLevyTriplet d)
    (u : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun r : ℝ ↦ (-2 * (quasiLevyExponent τ (r • u)).re) / r ^ 2)
      atTop (𝓝 (u.ofLp ⬝ᵥ τ.cov.mulVec u.ofLp)) := by
  have hdecomp : ∀ᶠ r : ℝ in atTop,
      (-2 * (quasiLevyExponent τ (r • u)).re) / r ^ 2 =
        u.ofLp ⬝ᵥ τ.cov.mulVec u.ofLp +
          ((-2 * (∫ z, levyKhintchineKernel (r • u) z ∂τ.posJump).re) / r ^ 2 -
            (-2 * (∫ z, levyKhintchineKernel (r • u) z ∂τ.negJump).re) / r ^ 2) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr0 : r ≠ 0 := by linarith
    have hre : (quasiLevyExponent τ (r • u)).re =
        -(1 / 2 : ℝ) * ((r • u).ofLp ⬝ᵥ τ.cov.mulVec (r • u).ofLp) +
          ((∫ z, levyKhintchineKernel (r • u) z ∂τ.posJump).re -
            (∫ z, levyKhintchineKernel (r • u) z ∂τ.negJump).re) := by
      rw [quasiLevyExponent_def]
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
        show (1 / 2 : ℂ).re = 1 / 2 by norm_num, show (1 / 2 : ℂ).im = 0 by norm_num, zero_mul]
      ring
    have hquad : (r • u).ofLp ⬝ᵥ τ.cov.mulVec (r • u).ofLp =
        r ^ 2 * (u.ofLp ⬝ᵥ τ.cov.mulVec u.ofLp) := by
      change (r • u.ofLp) ⬝ᵥ τ.cov.mulVec (r • u.ofLp) = _
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
    rw [hre, hquad]; field_simp [hr0]; ring
  refine Tendsto.congr' (EventuallyEq.symm hdecomp) ?_
  simpa using tendsto_const_nhds.add ((tendsto_jump_re_div_sq τ.posJump_isLevyMeasure u).sub
    (tendsto_jump_re_div_sq τ.negJump_isLevyMeasure u))

private lemma measure_eq_of_add_eq_of_mutuallySingular {α : Type*} [MeasurableSpace α]
    {μ₁ μ₂ ν₁ ν₂ : Measure α} (hsum : μ₁ + ν₂ = μ₂ + ν₁)
    (h₁ : μ₁ ⟂ₘ ν₁) (h₂ : μ₂ ⟂ₘ ν₂) : μ₁ = μ₂ ∧ ν₁ = ν₂ := by
  have hle : ∀ {a₁ a₂ b₁ b₂ : Measure α}, a₁ + b₂ = a₂ + b₁ → a₁ ⟂ₘ b₁ → a₂ ⟂ₘ b₂ → a₁ ≤ a₂ := by
    intro a₁ a₂ b₁ b₂ hadd ha₁ ha₂
    refine Measure.le_intro fun A hA _ ↦ ?_
    set S₁ := ha₁.nullSet; set S₂ := ha₂.nullSet
    have hS₁m := ha₁.measurableSet_nullSet; have hS₂m := ha₂.measurableSet_nullSet
    have hA1 : a₁ (A ∩ S₁) = 0 := measure_mono_null Set.inter_subset_right ha₁.measure_nullSet
    have hsplit1 : a₁ A = a₁ (A ∩ S₁ᶜ) := by
      conv_lhs => rw [← Set.inter_union_compl A S₁]
      rw [measure_union ((disjoint_compl_right.mono_left Set.inter_subset_right).mono_right
        Set.inter_subset_right) (hA.inter hS₁m.compl), hA1, zero_add]
    have hA12 : a₁ (A ∩ S₁ᶜ ∩ S₂) = 0 := by
      have heq := congrArg (· (A ∩ S₁ᶜ ∩ S₂)) hadd
      have hb₁ : b₁ (A ∩ S₁ᶜ ∩ S₂) = 0 :=
        measure_mono_null (Set.inter_subset_left.trans Set.inter_subset_right)
          ha₁.measure_compl_nullSet
      have ha₂0 : a₂ (A ∩ S₁ᶜ ∩ S₂) = 0 :=
        measure_mono_null Set.inter_subset_right ha₂.measure_nullSet
      simp only [add_apply, hb₁, ha₂0, add_zero] at heq
      exact le_antisymm (le_self_add.trans_eq heq) bot_le
    have hsplit2 : a₁ (A ∩ S₁ᶜ) = a₁ (A ∩ S₁ᶜ ∩ S₂ᶜ) := by
      conv_lhs => rw [← Set.inter_union_compl (A ∩ S₁ᶜ) S₂]
      rw [measure_union ((disjoint_compl_right.mono_left Set.inter_subset_right).mono_right
        Set.inter_subset_right) ((hA.inter hS₁m.compl).inter hS₂m.compl), hA12, zero_add]
    have hmain : a₁ (A ∩ S₁ᶜ ∩ S₂ᶜ) = a₂ (A ∩ S₁ᶜ ∩ S₂ᶜ) := by
      have heq := congrArg (· (A ∩ S₁ᶜ ∩ S₂ᶜ)) hadd
      have hb₁ : b₁ (A ∩ S₁ᶜ ∩ S₂ᶜ) = 0 :=
        measure_mono_null (Set.inter_subset_left.trans Set.inter_subset_right)
          ha₁.measure_compl_nullSet
      have hb₂ : b₂ (A ∩ S₁ᶜ ∩ S₂ᶜ) = 0 :=
        measure_mono_null Set.inter_subset_right ha₂.measure_compl_nullSet
      simpa [add_apply, hb₁, hb₂] using heq
    rw [hsplit1, hsplit2, hmain]
    exact measure_mono ((Set.inter_subset_left).trans Set.inter_subset_left)
  have hsum' : ν₁ + μ₂ = ν₂ + μ₁ := calc
    ν₁ + μ₂ = μ₂ + ν₁ := add_comm _ _
    _ = μ₁ + ν₂ := hsum.symm
    _ = ν₂ + μ₁ := add_comm _ _
  exact ⟨le_antisymm (hle hsum h₁ h₂) (hle hsum.symm h₂ h₁),
    le_antisymm (hle hsum' h₁.symm h₂.symm) (hle hsum'.symm h₂.symm h₁.symm)⟩

/-- **Uniqueness of the quasi-Lévy triplet**: two signed quasi-Lévy triplets on $\mathbb{R}^d$ with
the same quasi-Lévy characteristic exponent are equal. -/
theorem quasiLevyTriplet_eq_of_quasiLevyExponent_eq {τ₁ τ₂ : QuasiLevyTriplet d}
    (h : quasiLevyExponent τ₁ = quasiLevyExponent τ₂) : τ₁ = τ₂ := by
  have hquad : ∀ u : Euc d, u.ofLp ⬝ᵥ τ₁.cov.mulVec u.ofLp = u.ofLp ⬝ᵥ τ₂.cov.mulVec u.ofLp :=
    fun u ↦ tendsto_nhds_unique (tendsto_quasiLevyExponent_re_div_sq τ₁ u)
      (h ▸ tendsto_quasiLevyExponent_re_div_sq τ₂ u)
  have hcov : τ₁.cov = τ₂.cov := by
    ext i j; set ei := EuclideanSpace.single i (1 : ℝ); set ej := EuclideanSpace.single j (1 : ℝ)
    have hev : ∀ (Q : Matrix (Fin d) (Fin d) ℝ), Q.IsSymm →
        (ei + ej).ofLp ⬝ᵥ Q.mulVec (ei + ej).ofLp - ei.ofLp ⬝ᵥ Q.mulVec ei.ofLp -
          ej.ofLp ⬝ᵥ Q.mulVec ej.ofLp = 2 * Q i j := fun Q hQ ↦ by
      have hsym : Q j i = Q i j := hQ.apply i j
      change (ei.ofLp + ej.ofLp) ⬝ᵥ Q.mulVec (ei.ofLp + ej.ofLp) - _ - _ = _
      rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
      simp [ei, ej, dotProduct, Matrix.mulVec, EuclideanSpace.single, hsym]; ring
    linarith [hev τ₁.cov τ₁.cov_isSymm, hev τ₂.cov τ₂.cov_isSymm,
      hquad (ei + ej), hquad ei, hquad ej]
  let σ₁ : LevyTriplet d :=
    ⟨τ₁.drift, 0, Matrix.PosSemidef.zero, τ₁.posJump + τ₂.negJump,
      τ₁.posJump_isLevyMeasure.add τ₂.negJump_isLevyMeasure⟩
  let σ₂ : LevyTriplet d :=
    ⟨τ₂.drift, 0, Matrix.PosSemidef.zero, τ₂.posJump + τ₁.negJump,
      τ₂.posJump_isLevyMeasure.add τ₁.negJump_isLevyMeasure⟩
  have hexp : levyKhintchineExponent σ₁ = levyKhintchineExponent σ₂ := by
    funext u; have hu := congrFun h u
    rw [quasiLevyExponent_def, quasiLevyExponent_def, hcov] at hu
    have hc : (⟪τ₁.drift, u⟫ : ℂ) * Complex.I +
        (∫ z, levyKhintchineKernel u z ∂τ₁.posJump - ∫ z, levyKhintchineKernel u z ∂τ₁.negJump) =
        (⟪τ₂.drift, u⟫ : ℂ) * Complex.I +
          (∫ z, levyKhintchineKernel u z ∂τ₂.posJump -
            ∫ z, levyKhintchineKernel u z ∂τ₂.negJump) := by
      linear_combination hu
    rw [levyKhintchineExponent_def, levyKhintchineExponent_def]
    simp only [σ₁, σ₂, Matrix.zero_mulVec, dotProduct_zero, mul_zero, Complex.ofReal_zero, sub_zero]
    rw [integral_add_measure (integrable_levyKhintchineKernel τ₁.posJump_isLevyMeasure u)
        (integrable_levyKhintchineKernel τ₂.negJump_isLevyMeasure u),
      integral_add_measure (integrable_levyKhintchineKernel τ₂.posJump_isLevyMeasure u)
        (integrable_levyKhintchineKernel τ₁.negJump_isLevyMeasure u)]
    linear_combination hc
  have hσ := levyTriplet_eq_of_levyKhintchineExponent_eq hexp
  have hdrift : τ₁.drift = τ₂.drift := congrArg LevyTriplet.drift hσ
  have hsum : τ₁.posJump + τ₂.negJump = τ₂.posJump + τ₁.negJump :=
    congrArg LevyTriplet.levyMeasure hσ
  obtain ⟨hpos, hneg⟩ :=
    measure_eq_of_add_eq_of_mutuallySingular hsum τ₁.mutuallySingular τ₂.mutuallySingular
  exact QuasiLevyTriplet.ext hdrift hcov hpos hneg

private lemma withDensity_cancel_compl_zero {ν : Measure (Euc d)} (hν0 : ν {0} = 0) :
    ((ν.withDensity fun z ↦ ENNReal.ofReal (min (1 : ℝ) (‖z‖ ^ 2))).restrict
      {(0 : Euc d)}ᶜ).withDensity (fun z ↦ ENNReal.ofReal (min (1 : ℝ) (‖z‖ ^ 2))⁻¹) = ν := by
  set w₀ : Euc d → ℝ := fun z ↦ min (1 : ℝ) (‖z‖ ^ 2)
  have hw₀m : Measurable w₀ := (continuous_const.min (continuous_norm.pow 2)).measurable
  have hm2 : Measurable fun z : Euc d ↦ ENNReal.ofReal (w₀ z)⁻¹ := hw₀m.inv.ennreal_ofReal
  have hae : ((fun z : Euc d ↦ ENNReal.ofReal (w₀ z)) * fun z ↦ ENNReal.ofReal (w₀ z)⁻¹) =ᵐ[
      ν.restrict {(0 : Euc d)}ᶜ] 1 :=
    ae_restrict_of_forall_mem isClosed_singleton.measurableSet.compl fun z hz ↦ by
      have hp : 0 < w₀ z :=
        lt_min zero_lt_one (sq_pos_of_pos (norm_pos_iff.mpr (Set.mem_compl_singleton_iff.mp hz)))
      dsimp only [Pi.mul_apply, Pi.one_apply]
      rw [← ENNReal.ofReal_mul hp.le, mul_inv_cancel₀ hp.ne', ENNReal.ofReal_one]
  rw [restrict_withDensity isClosed_singleton.measurableSet.compl,
    ← withDensity_mul _ hw₀m.ennreal_ofReal hm2, withDensity_congr_ae hae, withDensity_one]
  conv_rhs =>
    rw [← Measure.restrict_add_restrict_compl (μ := ν) (s := {(0 : Euc d)})
      isClosed_singleton.measurableSet]
  simp [hν0]

/-- **Berger–Kutlu–Lindner (2021, Theorem 2.7)**: every quasi-infinitely divisible probability
measure $\mu$ on $\mathbb{R}^d$ admits a unique signed quasi-Lévy triplet
$\tau = (b, Q, \nu_+, \nu_-)$ such that $\widehat{\mu}(u) = \exp(\Psi_\tau(u))$ for all
$u \in \mathbb{R}^d$. -/
theorem existsUnique_quasiLevyTriplet_of_isQuasiInfinitelyDivisibleOn
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsQuasiInfinitelyDivisibleOn μ) :
    ∃! τ : QuasiLevyTriplet d, ∀ u, charFun μ u = Complex.exp (quasiLevyExponent τ u) := by
  obtain ⟨μ₁, μ₂, h₁, h₂, hconv⟩ := hμ.2
  set τ₁ := LevyTriplet.ofInfinitelyDivisible h₁
  set τ₂ := LevyTriplet.ofInfinitelyDivisible h₂
  set w₀ : Euc d → ℝ := fun z ↦ min (1 : ℝ) (‖z‖ ^ 2)
  set w : Euc d → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (w₀ z)
  set winv : Euc d → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (w₀ z)⁻¹
  have hw_fin : ∀ {ν : Measure (Euc d)}, IsLevyMeasure ν → IsFiniteMeasure (ν.withDensity w) :=
    fun {ν} hν ↦ ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      calc ∫⁻ z, w z ∂ν = ∫⁻ z, ENNReal.ofReal (min (‖z‖ ^ 2) 1) ∂ν := by
            simp_rw [w, w₀, min_comm]
        _ < ⊤ := hν.2⟩
  have := hw_fin τ₁.isLevyMeasure; have := hw_fin τ₂.isLevyMeasure
  set σ : SignedMeasure (Euc d) :=
    (τ₁.levyMeasure.withDensity w).toSignedMeasure - (τ₂.levyMeasure.withDensity w).toSignedMeasure
  set j := σ.toJordanDecomposition
  have hmeas_eq : j.posPart + τ₂.levyMeasure.withDensity w =
      τ₁.levyMeasure.withDensity w + j.negPart := by
    rw [← Measure.toSignedMeasure_eq_toSignedMeasure_iff, Measure.toSignedMeasure_add,
      Measure.toSignedMeasure_add, ← sub_eq_sub_iff_add_eq_add]
    exact SignedMeasure.toSignedMeasure_toJordanDecomposition σ
  set posJump : Measure (Euc d) := (j.posPart.restrict {(0 : Euc d)}ᶜ).withDensity winv
  set negJump : Measure (Euc d) := (j.negPart.restrict {(0 : Euc d)}ᶜ).withDensity winv
  have hw₀m : Measurable w₀ := (continuous_const.min (continuous_norm.pow 2)).measurable
  have hwinv_m : Measurable winv := hw₀m.inv.ennreal_ofReal
  have hwm : Measurable w := hw₀m.ennreal_ofReal
  have hlevy_of : ∀ m : Measure (Euc d), IsFiniteMeasure m →
      IsLevyMeasure ((m.restrict {(0 : Euc d)}ᶜ).withDensity winv) := fun m hm ↦ by
    refine ⟨by
      rw [withDensity_apply _ isClosed_singleton.measurableSet,
        Measure.restrict_restrict isClosed_singleton.measurableSet, Set.inter_compl_self,
        Measure.restrict_empty, lintegral_zero_measure], ?_⟩
    simp_rw [min_comm (‖_‖ ^ 2) (1 : ℝ)]
    rw [lintegral_withDensity_eq_lintegral_mul _ hwinv_m hwm]
    calc ∫⁻ z, (winv * w) z ∂(m.restrict {(0 : Euc d)}ᶜ)
        ≤ ∫⁻ _, 1 ∂(m.restrict {(0 : Euc d)}ᶜ) := by
            refine lintegral_mono_ae (ae_restrict_of_forall_mem
              isClosed_singleton.measurableSet.compl fun z hz ↦ ?_)
            have hp : 0 < w₀ z := lt_min zero_lt_one
              (sq_pos_of_pos (norm_pos_iff.mpr (Set.mem_compl_singleton_iff.mp hz)))
            dsimp only [Pi.mul_apply, winv, w]
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne',
              ENNReal.ofReal_one]
      _ = m {(0 : Euc d)}ᶜ := by rw [lintegral_const, Measure.restrict_apply_univ, one_mul]
      _ < ⊤ := measure_lt_top m _
  have hpos_levy : IsLevyMeasure posJump := hlevy_of j.posPart inferInstance
  have hneg_levy : IsLevyMeasure negJump := hlevy_of j.negPart inferInstance
  have hmut : posJump ⟂ₘ negJump := j.mutuallySingular.mono_ac
    ((withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous)
    ((withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous)
  have hjump_sum : posJump + τ₂.levyMeasure = τ₁.levyMeasure + negJump := by
    have hr := congrArg (fun m : Measure (Euc d) ↦
      (m.restrict {(0 : Euc d)}ᶜ).withDensity winv) hmeas_eq
    rw [Measure.restrict_add, Measure.restrict_add, withDensity_add_measure,
      withDensity_add_measure,
      withDensity_cancel_compl_zero τ₂.isLevyMeasure.measure_singleton_zero,
      withDensity_cancel_compl_zero τ₁.isLevyMeasure.measure_singleton_zero] at hr
    exact hr
  let τ : QuasiLevyTriplet d :=
    { drift := τ₁.drift - τ₂.drift
      cov := τ₁.cov - τ₂.cov
      cov_isSymm := τ₁.cov_posSemidef.isHermitian.isSymm.sub τ₂.cov_posSemidef.isHermitian.isSymm
      posJump := posJump
      negJump := negJump
      posJump_isLevyMeasure := hpos_levy
      negJump_isLevyMeasure := hneg_levy
      mutuallySingular := hmut }
  have hexp_eq : quasiLevyExponent τ = hμ.logCharFun := by
    rw [hμ.logCharFun_eq_sub h₁ h₂ hconv, ← levyKhintchineExponent_ofInfinitelyDivisible h₁,
      ← levyKhintchineExponent_ofInfinitelyDivisible h₂]
    funext u
    have hjs : ∫ z, levyKhintchineKernel u z ∂posJump - ∫ z, levyKhintchineKernel u z ∂negJump =
        ∫ z, levyKhintchineKernel u z ∂τ₁.levyMeasure -
          ∫ z, levyKhintchineKernel u z ∂τ₂.levyMeasure := by
      have heq := congrArg (fun m : Measure (Euc d) ↦ ∫ z, levyKhintchineKernel u z ∂m) hjump_sum
      rw [integral_add_measure (integrable_levyKhintchineKernel hpos_levy u)
          (integrable_levyKhintchineKernel τ₂.isLevyMeasure u),
        integral_add_measure (integrable_levyKhintchineKernel τ₁.isLevyMeasure u)
          (integrable_levyKhintchineKernel hneg_levy u)] at heq
      linear_combination heq
    rw [Pi.sub_apply, quasiLevyExponent_def, levyKhintchineExponent_def, levyKhintchineExponent_def]
    simp only [τ, inner_sub_left, Matrix.sub_mulVec, dotProduct_sub]
    rw [hjs]; push_cast; ring
  refine ⟨τ, fun u ↦ by rw [hexp_eq, hμ.exp_logCharFun], fun τ' hτ' ↦ ?_⟩
  apply quasiLevyTriplet_eq_of_quasiLevyExponent_eq
  exact (hμ.logCharFun_eq (continuous_quasiLevyExponent τ') (quasiLevyExponent_zero τ')
    hτ').trans hexp_eq.symm

/-- The unique canonical signed quasi-Lévy triplet of a quasi-infinitely divisible probability
measure on $\mathbb{R}^d$. -/
def QuasiLevyTriplet.ofQuasiInfinitelyDivisibleOn {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsQuasiInfinitelyDivisibleOn μ) : QuasiLevyTriplet d :=
  (existsUnique_quasiLevyTriplet_of_isQuasiInfinitelyDivisibleOn hμ).exists.choose

/-- Characteristic function formula in terms of `QuasiLevyTriplet.ofQuasiInfinitelyDivisibleOn`. -/
theorem charFun_eq_exp_ofQuasiInfinitelyDivisibleOn {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsQuasiInfinitelyDivisibleOn μ) (u : EuclideanSpace ℝ (Fin d)) :
    charFun μ u =
      Complex.exp (quasiLevyExponent (QuasiLevyTriplet.ofQuasiInfinitelyDivisibleOn hμ) u) :=
  (existsUnique_quasiLevyTriplet_of_isQuasiInfinitelyDivisibleOn hμ).exists.choose_spec u

/-- The quasi-Lévy exponent of `QuasiLevyTriplet.ofQuasiInfinitelyDivisibleOn hμ` equals
`hμ.logCharFun`. -/
theorem quasiLevyExponent_ofQuasiInfinitelyDivisibleOn {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsQuasiInfinitelyDivisibleOn μ) :
    quasiLevyExponent (QuasiLevyTriplet.ofQuasiInfinitelyDivisibleOn hμ) = hμ.logCharFun :=
  hμ.logCharFun_eq (continuous_quasiLevyExponent _) (quasiLevyExponent_zero _)
    (charFun_eq_exp_ofQuasiInfinitelyDivisibleOn hμ)

/-- Uniqueness characterization of `QuasiLevyTriplet.ofQuasiInfinitelyDivisibleOn`. -/
theorem ofQuasiInfinitelyDivisibleOn_eq {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsQuasiInfinitelyDivisibleOn μ) {τ : QuasiLevyTriplet d}
    (hτ : ∀ u, charFun μ u = Complex.exp (quasiLevyExponent τ u)) :
    QuasiLevyTriplet.ofQuasiInfinitelyDivisibleOn hμ = τ :=
  (existsUnique_quasiLevyTriplet_of_isQuasiInfinitelyDivisibleOn hμ).unique
    (charFun_eq_exp_ofQuasiInfinitelyDivisibleOn hμ) hτ

/-- For an infinitely divisible measure $\mu$, its canonical quasi-Lévy triplet coincides with the
embedding of its canonical Lévy triplet. -/
theorem ofQuasiInfinitelyDivisibleOn_isInfinitelyDivisible
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsInfinitelyDivisible μ) :
    QuasiLevyTriplet.ofQuasiInfinitelyDivisibleOn hμ.isQuasiInfinitelyDivisibleOn =
      QuasiLevyTriplet.ofLevyTriplet (LevyTriplet.ofInfinitelyDivisible hμ) :=
  ofQuasiInfinitelyDivisibleOn_eq _ fun u ↦ by
    rw [quasiLevyExponent_ofLevyTriplet, charFun_eq_exp_ofInfinitelyDivisible hμ u]

end QuasiLevyTriplet

/-! ### Second-difference exponential ratio bounds -/

section SecondDiffRatioBounds

variable {d : ℕ}

private lemma secondDiff_levyKernel_eq (t τ₀ u : Euc d) :
    (Complex.exp (Complex.I * (⟪t + τ₀, u⟫ : ℂ)) - 1 -
        Complex.I * (⟪t + τ₀, u⟫ : ℂ) / (1 + ‖u‖ ^ 2)) +
      (Complex.exp (Complex.I * (⟪t - τ₀, u⟫ : ℂ)) - 1 -
        Complex.I * (⟪t - τ₀, u⟫ : ℂ) / (1 + ‖u‖ ^ 2)) -
      2 * (Complex.exp (Complex.I * (⟪t, u⟫ : ℂ)) - 1 -
        Complex.I * (⟪t, u⟫ : ℂ) / (1 + ‖u‖ ^ 2)) =
      -2 * ((1 - Real.cos ⟪τ₀, u⟫ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪t, u⟫ : ℂ)) := by
  have hp : Complex.exp (Complex.I * (⟪t + τ₀, u⟫ : ℂ)) =
      Complex.exp (Complex.I * (⟪t, u⟫ : ℂ)) * Complex.exp (Complex.I * (⟪τ₀, u⟫ : ℂ)) := by
    rw [inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hm : Complex.exp (Complex.I * (⟪t - τ₀, u⟫ : ℂ)) =
      Complex.exp (Complex.I * (⟪t, u⟫ : ℂ)) *
        Complex.exp (-(Complex.I * (⟪τ₀, u⟫ : ℂ))) := by
    rw [inner_sub_left, Complex.ofReal_sub, mul_sub, sub_eq_add_neg, Complex.exp_add]
  have hcos : ((1 - Real.cos ⟪τ₀, u⟫ : ℝ) : ℂ) = 1 - (1 / 2 : ℂ) *
      (Complex.exp (Complex.I * (⟪τ₀, u⟫ : ℂ)) +
        Complex.exp (-(Complex.I * (⟪τ₀, u⟫ : ℂ)))) := by
    rw [mul_comm Complex.I _, Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cos]; ring
  have hlin : (⟪t + τ₀, u⟫ : ℂ) + (⟪t - τ₀, u⟫ : ℂ) - 2 * (⟪t, u⟫ : ℂ) = 0 := by
    rw [inner_add_left, inner_sub_left]; push_cast; ring
  have hcomp : Complex.I * (⟪t + τ₀, u⟫ : ℂ) / (1 + ‖u‖ ^ 2) +
      Complex.I * (⟪t - τ₀, u⟫ : ℂ) / (1 + ‖u‖ ^ 2) -
      2 * (Complex.I * (⟪t, u⟫ : ℂ) / (1 + ‖u‖ ^ 2)) = 0 := by
    rw [show Complex.I * (⟪t + τ₀, u⟫ : ℂ) / (1 + (‖u‖ : ℂ) ^ 2) +
        Complex.I * (⟪t - τ₀, u⟫ : ℂ) / (1 + (‖u‖ : ℂ) ^ 2) -
        2 * (Complex.I * (⟪t, u⟫ : ℂ) / (1 + (‖u‖ : ℂ) ^ 2)) =
      Complex.I * ((⟪t + τ₀, u⟫ : ℂ) + (⟪t - τ₀, u⟫ : ℂ) - 2 * (⟪t, u⟫ : ℂ)) /
        (1 + (‖u‖ : ℂ) ^ 2) by ring, hlin, mul_zero, zero_div]
  rw [hp, hm, hcos]
  linear_combination -hcomp

private lemma norm_secondDiff_levyKernel_le (t τ₀ u : Euc d) :
    ‖-2 * ((1 - Real.cos ⟪τ₀, u⟫ : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪t, u⟫ : ℂ))‖ ≤
      2 * (2 + ‖τ₀‖ ^ 2) * min (1 : ℝ) (‖u‖ ^ 2) := by
  have hexp : ‖Complex.exp (Complex.I * (⟪t, u⟫ : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, norm_mul, hexp, mul_one, norm_neg, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
  have hle := one_sub_cos_inner_le τ₀ u
  rw [real_inner_comm] at hle
  linarith

/-- **Second-difference exponential ratio bound for quasi-Lévy exponents**: if
$h(t) = \exp(\Psi_\tau(t))$, then $h$ never vanishes and for every step $\tau_0 \in \mathbb{R}^d$,
$\|h(t + \tau_0) h(t - \tau_0) / h(t)^2\|$ is uniformly bounded in $t \in \mathbb{R}^d$. -/
theorem norm_secondDiff_ratio_le_of_quasiLevyExponent (τ : QuasiLevyTriplet d)
    {h : EuclideanSpace ℝ (Fin d) → ℂ}
    (hh : ∀ t, h t = Complex.exp (quasiLevyExponent τ t)) :
    (∀ t, h t ≠ 0) ∧
      ∀ τ₀ : EuclideanSpace ℝ (Fin d),
        ∃ C : ℝ, ∀ t : EuclideanSpace ℝ (Fin d), ‖h (t + τ₀) * h (t - τ₀) / h t ^ 2‖ ≤ C := by
  refine ⟨fun t ↦ by rw [hh t]; exact Complex.exp_ne_zero _, fun τ₀ ↦ ?_⟩
  set M₀ : ℝ := ‖((τ₀.ofLp ⬝ᵥ τ.cov.mulVec τ₀.ofLp : ℝ) : ℂ)‖ +
    2 * (2 + ‖τ₀‖ ^ 2) *
      ((∫ z, min (1 : ℝ) (‖z‖ ^ 2) ∂τ.posJump) + (∫ z, min (1 : ℝ) (‖z‖ ^ 2) ∂τ.negJump))
  refine ⟨Real.exp M₀, fun t ↦ ?_⟩
  have hratio : h (t + τ₀) * h (t - τ₀) / h t ^ 2 =
      Complex.exp (quasiLevyExponent τ (t + τ₀) + quasiLevyExponent τ (t - τ₀) -
        2 * quasiLevyExponent τ t) := by
    rw [hh (t + τ₀), hh (t - τ₀), hh t, ← Complex.exp_add, sq, ← Complex.exp_add,
      ← Complex.exp_sub, two_mul]
  have hj_bound : ∀ {ν : Measure (Euc d)}, IsLevyMeasure ν →
      ‖∫ z, levyKhintchineKernel (t + τ₀) z ∂ν + ∫ z, levyKhintchineKernel (t - τ₀) z ∂ν -
        2 * ∫ z, levyKhintchineKernel t z ∂ν‖ ≤
        2 * (2 + ‖τ₀‖ ^ 2) * ∫ z, min (1 : ℝ) (‖z‖ ^ 2) ∂ν := fun {ν} hν ↦ by
    have h1 := integrable_levyKhintchineKernel hν (t + τ₀)
    have h2 := integrable_levyKhintchineKernel hν (t - τ₀)
    have h3 := integrable_levyKhintchineKernel hν t
    have hcomb : ∫ z, levyKhintchineKernel (t + τ₀) z ∂ν +
        ∫ z, levyKhintchineKernel (t - τ₀) z ∂ν - 2 * ∫ z, levyKhintchineKernel t z ∂ν =
        ∫ z, (levyKhintchineKernel (t + τ₀) z + levyKhintchineKernel (t - τ₀) z -
          2 * levyKhintchineKernel t z) ∂ν := by
      rw [← integral_const_mul]
      calc (∫ z, levyKhintchineKernel (t + τ₀) z ∂ν + ∫ z, levyKhintchineKernel (t - τ₀) z ∂ν) -
            ∫ z, (2 : ℂ) * levyKhintchineKernel t z ∂ν
          = (∫ z, (levyKhintchineKernel (t + τ₀) z + levyKhintchineKernel (t - τ₀) z) ∂ν) -
              ∫ z, (2 : ℂ) * levyKhintchineKernel t z ∂ν := by
              congr 1; exact (integral_add h1 h2).symm
        _ = ∫ z, (levyKhintchineKernel (t + τ₀) z + levyKhintchineKernel (t - τ₀) z -
              2 * levyKhintchineKernel t z) ∂ν :=
            (integral_sub (h1.add h2) (h3.const_mul (2 : ℂ))).symm
    have hint_diff : Integrable (fun z ↦ levyKhintchineKernel (t + τ₀) z +
        levyKhintchineKernel (t - τ₀) z - 2 * levyKhintchineKernel t z) ν :=
      (h1.add h2).sub (h3.const_mul (2 : ℂ))
    rw [hcomb]
    calc ‖∫ z, (levyKhintchineKernel (t + τ₀) z + levyKhintchineKernel (t - τ₀) z -
          2 * levyKhintchineKernel t z) ∂ν‖
        ≤ ∫ z, ‖levyKhintchineKernel (t + τ₀) z + levyKhintchineKernel (t - τ₀) z -
            2 * levyKhintchineKernel t z‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ z, 2 * (2 + ‖τ₀‖ ^ 2) * min (1 : ℝ) (‖z‖ ^ 2) ∂ν := by
          refine integral_mono hint_diff.norm (hν.integrable_min_one_norm_sq.const_mul _)
            fun z ↦ ?_
          have hker_eq : ∀ v : Euc d, levyKhintchineKernel v z =
              Complex.exp (Complex.I * (⟪v, z⟫ : ℂ)) - 1 -
                Complex.I * (⟪v, z⟫ : ℂ) / (1 + ‖z‖ ^ 2) := fun v ↦ by
            rw [levyKhintchineKernel_def, real_inner_comm z v, mul_comm (⟪z, v⟫ : ℂ) Complex.I]
            push_cast; ring
          rw [hker_eq, hker_eq, hker_eq, secondDiff_levyKernel_eq t τ₀ z]
          exact norm_secondDiff_levyKernel_le t τ₀ z
      _ = 2 * (2 + ‖τ₀‖ ^ 2) * ∫ z, min (1 : ℝ) (‖z‖ ^ 2) ∂ν := integral_const_mul _ _
  have hexp_eq : quasiLevyExponent τ (t + τ₀) + quasiLevyExponent τ (t - τ₀) -
      2 * quasiLevyExponent τ t =
      -((τ₀.ofLp ⬝ᵥ τ.cov.mulVec τ₀.ofLp : ℝ) : ℂ) +
        ((∫ z, levyKhintchineKernel (t + τ₀) z ∂τ.posJump +
            ∫ z, levyKhintchineKernel (t - τ₀) z ∂τ.posJump -
            2 * ∫ z, levyKhintchineKernel t z ∂τ.posJump) -
          (∫ z, levyKhintchineKernel (t + τ₀) z ∂τ.negJump +
            ∫ z, levyKhintchineKernel (t - τ₀) z ∂τ.negJump -
            2 * ∫ z, levyKhintchineKernel t z ∂τ.negJump)) := by
    have hdrift : (⟪τ.drift, t + τ₀⟫ : ℂ) * Complex.I +
        (⟪τ.drift, t - τ₀⟫ : ℂ) * Complex.I -
        2 * ((⟪τ.drift, t⟫ : ℂ) * Complex.I) = 0 := by
      rw [inner_add_right, inner_sub_right]; push_cast; ring
    have hquad : (1 / 2 : ℂ) * (((t + τ₀).ofLp ⬝ᵥ τ.cov.mulVec (t + τ₀).ofLp : ℝ) : ℂ) +
        (1 / 2 : ℂ) * (((t - τ₀).ofLp ⬝ᵥ τ.cov.mulVec (t - τ₀).ofLp : ℝ) : ℂ) -
        2 * ((1 / 2 : ℂ) * ((t.ofLp ⬝ᵥ τ.cov.mulVec t.ofLp : ℝ) : ℂ)) =
        ((τ₀.ofLp ⬝ᵥ τ.cov.mulVec τ₀.ofLp : ℝ) : ℂ) := by
      have hpara : (t + τ₀).ofLp ⬝ᵥ τ.cov.mulVec (t + τ₀).ofLp +
          (t - τ₀).ofLp ⬝ᵥ τ.cov.mulVec (t - τ₀).ofLp -
          2 * (t.ofLp ⬝ᵥ τ.cov.mulVec t.ofLp) =
          2 * (τ₀.ofLp ⬝ᵥ τ.cov.mulVec τ₀.ofLp) := by
        change (t.ofLp + τ₀.ofLp) ⬝ᵥ τ.cov.mulVec (t.ofLp + τ₀.ofLp) +
          (t.ofLp - τ₀.ofLp) ⬝ᵥ τ.cov.mulVec (t.ofLp - τ₀.ofLp) -
          2 * (t.ofLp ⬝ᵥ τ.cov.mulVec t.ofLp) = _
        rw [Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub,
          add_dotProduct, add_dotProduct, sub_dotProduct, sub_dotProduct]; ring
      have hpc := congrArg (fun r : ℝ ↦ (r : ℂ)) hpara; push_cast at hpc ⊢
      linear_combination (1 / 2 : ℂ) * hpc
    rw [quasiLevyExponent_def, quasiLevyExponent_def, quasiLevyExponent_def]
    linear_combination hdrift - hquad
  have hnorm_le : ‖quasiLevyExponent τ (t + τ₀) + quasiLevyExponent τ (t - τ₀) -
      2 * quasiLevyExponent τ t‖ ≤ M₀ := by
    rw [hexp_eq]
    calc ‖-((τ₀.ofLp ⬝ᵥ τ.cov.mulVec τ₀.ofLp : ℝ) : ℂ) + _‖
      _ ≤ ‖-((τ₀.ofLp ⬝ᵥ τ.cov.mulVec τ₀.ofLp : ℝ) : ℂ)‖ +
            (‖∫ z, levyKhintchineKernel (t + τ₀) z ∂τ.posJump +
                ∫ z, levyKhintchineKernel (t - τ₀) z ∂τ.posJump -
                2 * ∫ z, levyKhintchineKernel t z ∂τ.posJump‖ +
              ‖∫ z, levyKhintchineKernel (t + τ₀) z ∂τ.negJump +
                ∫ z, levyKhintchineKernel (t - τ₀) z ∂τ.negJump -
                2 * ∫ z, levyKhintchineKernel t z ∂τ.negJump‖) := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
      _ ≤ M₀ := by
          rw [norm_neg]
          have hp := hj_bound τ.posJump_isLevyMeasure
          have hn := hj_bound τ.negJump_isLevyMeasure
          dsimp only [M₀]; linarith
  rw [hratio, Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hnorm_le)

/-- **Second-difference exponential ratio bound for complex Lévy-type exponents**: given
$\gamma \in \mathbb{C}^d$, $Q \in \mathbb{C}^{d \times d}$, and a complex measure $\nu$ on
$\mathbb{R}^d$ with $\nu(\{0\}) = 0$, the exponential $h(t)$ of the associated complex
Lévy-type exponent never vanishes and satisfies a uniform second-difference ratio bound for every
step $\tau_0 \in \mathbb{R}^d$. -/
theorem norm_secondDiff_ratio_le_of_complexMeasure {d : ℕ} (γ : Fin d → ℂ)
    (Q : Matrix (Fin d) (Fin d) ℂ) (ν : ComplexMeasure (EuclideanSpace ℝ (Fin d)))
    (hν0 : ν {0} = 0) {h : EuclideanSpace ℝ (Fin d) → ℂ}
    (hh : ∀ t, h t = Complex.exp (Complex.I * ∑ j, (t j : ℂ) * γ j -
      (1 / 2 : ℂ) * ∑ j, ∑ k, (t j : ℂ) * Q j k * (t k : ℂ) +
      ∫ᵛ u, (Complex.exp (Complex.I * (⟪t, u⟫ : ℂ)) - 1 -
        Complex.I * (⟪t, u⟫ : ℂ) / (1 + ‖u‖ ^ 2)) ∂[ContinuousLinearMap.mul ℝ ℂ; ν])) :
    (∀ t, h t ≠ 0) ∧
      ∀ τ₀ : EuclideanSpace ℝ (Fin d),
        ∃ C : ℝ, ∀ t : EuclideanSpace ℝ (Fin d), ‖h (t + τ₀) * h (t - τ₀) / h t ^ 2‖ ≤ C := by
  refine ⟨fun t ↦ by rw [hh t]; exact Complex.exp_ne_zero _, fun τ₀ ↦ ?_⟩
  let g : Euc d → ℂ := fun t ↦ Complex.I * ∑ j, (t j : ℂ) * γ j -
    (1 / 2 : ℂ) * ∑ j, ∑ k, (t j : ℂ) * Q j k * (t k : ℂ) +
    ∫ᵛ u, (Complex.exp (Complex.I * (⟪t, u⟫ : ℂ)) - 1 -
      Complex.I * (⟪t, u⟫ : ℂ) / (1 + ‖u‖ ^ 2)) ∂[ContinuousLinearMap.mul ℝ ℂ; ν]
  let f : Euc d → Euc d → ℂ := fun t u ↦
    Complex.exp (Complex.I * (⟪t, u⟫ : ℂ)) - 1 - Complex.I * (⟪t, u⟫ : ℂ) / (1 + ‖u‖ ^ 2)
  have hf_int : ∀ t : Euc d, ν.Integrable (f t) := fun t ↦ by
    have hcont : Continuous (f t) := by
      refine ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).sub
        continuous_const).sub ((continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))).div ?_
            fun u ↦ ?_)
      · exact continuous_const.add ((Complex.continuous_ofReal.comp continuous_norm).pow 2)
      · exact_mod_cast (by positivity : (0 : ℝ) < 1 + ‖u‖ ^ 2).ne'
    refine Integrable.of_bound hcont.aestronglyMeasurable (2 + ‖t‖) (ae_of_all _ fun u ↦ ?_)
    have hexp : ‖Complex.exp (Complex.I * (⟪t, u⟫ : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hden : 0 < 1 + ‖u‖ ^ 2 := by positivity
    have hcomp : ‖Complex.I * (⟪t, u⟫ : ℂ) / (1 + ‖u‖ ^ 2)‖ ≤ ‖t‖ := by
      have hdenC : ‖(1 : ℂ) + (‖u‖ : ℂ) ^ 2‖ = 1 + ‖u‖ ^ 2 := by
        rw [show (1 : ℂ) + (‖u‖ : ℂ) ^ 2 = ((1 + ‖u‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg hden.le]
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        hdenC, div_le_iff₀ hden]
      calc |⟪t, u⟫| ≤ ‖t‖ * ‖u‖ := abs_real_inner_le_norm t u
        _ ≤ ‖t‖ * (1 + ‖u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖u‖ - 1)]) (norm_nonneg t)
    calc ‖f t u‖ ≤ ‖Complex.exp (Complex.I * (⟪t, u⟫ : ℂ)) - 1‖ +
            ‖Complex.I * (⟪t, u⟫ : ℂ) / (1 + ‖u‖ ^ 2)‖ := norm_sub_le _ _
      _ ≤ (‖Complex.exp (Complex.I * (⟪t, u⟫ : ℂ))‖ + ‖(1 : ℂ)‖) + ‖t‖ :=
            add_le_add (norm_sub_le _ _) hcomp
      _ = 2 + ‖t‖ := by rw [hexp, norm_one]; ring
  have hvar0 : ν.variation {(0 : Euc d)} = 0 :=
    (VectorMeasure.variation_apply_eq_zero isClosed_singleton.measurableSet).mpr fun t hts _ ↦ by
      rcases Set.subset_singleton_iff_eq.mp hts with rfl | rfl
      · exact ν.empty
      · exact hν0
  set quad₀ : ℂ := ∑ j, ∑ k, (τ₀ j : ℂ) * Q j k * (τ₀ k : ℂ)
  set M₀ : ℝ := ‖quad₀‖ + ‖ContinuousLinearMap.mul ℝ ℂ‖ *
    ∫ u in {(0 : Euc d)}ᶜ, 2 * (2 + ‖τ₀‖ ^ 2) * min (1 : ℝ) (‖u‖ ^ 2) ∂ν.variation
  refine ⟨Real.exp M₀, fun t ↦ ?_⟩
  have hratio : h (t + τ₀) * h (t - τ₀) / h t ^ 2 =
      Complex.exp (g (t + τ₀) + g (t - τ₀) - 2 * g t) := by
    rw [hh (t + τ₀), hh (t - τ₀), hh t, ← Complex.exp_add, sq, ← Complex.exp_add,
      ← Complex.exp_sub, two_mul]
  have hdrift : Complex.I * ∑ j, ((t + τ₀) j : ℂ) * γ j +
      Complex.I * ∑ j, ((t - τ₀) j : ℂ) * γ j -
      2 * (Complex.I * ∑ j, (t j : ℂ) * γ j) = 0 := by
    have hs : (∑ j, ((t + τ₀) j : ℂ) * γ j) + (∑ j, ((t - τ₀) j : ℂ) * γ j) -
        2 * (∑ j, (t j : ℂ) * γ j) = 0 := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [PiLp.add_apply, PiLp.sub_apply, Complex.ofReal_add, Complex.ofReal_sub]; ring
    linear_combination Complex.I * hs
  have hquad : (1 / 2 : ℂ) * ∑ j, ∑ k, ((t + τ₀) j : ℂ) * Q j k * ((t + τ₀) k : ℂ) +
      (1 / 2 : ℂ) * ∑ j, ∑ k, ((t - τ₀) j : ℂ) * Q j k * ((t - τ₀) k : ℂ) -
      2 * ((1 / 2 : ℂ) * ∑ j, ∑ k, (t j : ℂ) * Q j k * (t k : ℂ)) = quad₀ := by
    have hs : (∑ j, ∑ k, ((t + τ₀) j : ℂ) * Q j k * ((t + τ₀) k : ℂ)) +
        (∑ j, ∑ k, ((t - τ₀) j : ℂ) * Q j k * ((t - τ₀) k : ℂ)) -
        2 * (∑ j, ∑ k, (t j : ℂ) * Q j k * (t k : ℂ)) = 2 * quad₀ := by
      dsimp only [quad₀]
      have hjk : ∀ j k : Fin d,
          ((t + τ₀) j : ℂ) * Q j k * ((t + τ₀) k : ℂ) +
            ((t - τ₀) j : ℂ) * Q j k * ((t - τ₀) k : ℂ) -
            2 * ((t j : ℂ) * Q j k * (t k : ℂ)) =
          2 * ((τ₀ j : ℂ) * Q j k * (τ₀ k : ℂ)) := fun j k ↦ by
        simp only [PiLp.add_apply, PiLp.sub_apply, Complex.ofReal_add, Complex.ofReal_sub]; ring
      calc (∑ j, ∑ k, ((t + τ₀) j : ℂ) * Q j k * ((t + τ₀) k : ℂ)) +
            (∑ j, ∑ k, ((t - τ₀) j : ℂ) * Q j k * ((t - τ₀) k : ℂ)) -
            2 * (∑ j, ∑ k, (t j : ℂ) * Q j k * (t k : ℂ))
          = ∑ j, (∑ k, ((t + τ₀) j : ℂ) * Q j k * ((t + τ₀) k : ℂ) +
              ∑ k, ((t - τ₀) j : ℂ) * Q j k * ((t - τ₀) k : ℂ) -
              2 * ∑ k, (t j : ℂ) * Q j k * (t k : ℂ)) := by
            simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        _ = ∑ j, ∑ k, 2 * ((τ₀ j : ℂ) * Q j k * (τ₀ k : ℂ)) :=
            Finset.sum_congr rfl fun j _ ↦ by
              simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ hjk j k
        _ = 2 * ∑ j, ∑ k, (τ₀ j : ℂ) * Q j k * (τ₀ k : ℂ) := by simp_rw [← Finset.mul_sum]
    linear_combination (1 / 2 : ℂ) * hs
  have hint_eq : ∫ᵛ u, f (t + τ₀) u ∂[ContinuousLinearMap.mul ℝ ℂ; ν] +
      ∫ᵛ u, f (t - τ₀) u ∂[ContinuousLinearMap.mul ℝ ℂ; ν] -
      2 * ∫ᵛ u, f t u ∂[ContinuousLinearMap.mul ℝ ℂ; ν] =
      ∫ᵛ u, (-2 * ((1 - Real.cos ⟪τ₀, u⟫ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪t, u⟫ : ℂ))) ∂[ContinuousLinearMap.mul ℝ ℂ; ν] := by
    have hadd : ν.Integrable fun u ↦ f (t + τ₀) u + f (t - τ₀) u :=
      (hf_int (t + τ₀)).add (hf_int (t - τ₀))
    have hmul : ν.Integrable fun u ↦ (2 : ℂ) * f t u := (hf_int t).const_mul (2 : ℂ)
    rw [← VectorMeasure.integral_fun_add (hf_int (t + τ₀)) (hf_int (t - τ₀)),
      ← VectorMeasure.integral_const_mul, ← VectorMeasure.integral_fun_sub hadd hmul]
    congr 1; funext u
    exact secondDiff_levyKernel_eq t τ₀ u
  have hint_norm : ‖∫ᵛ u, (-2 * ((1 - Real.cos ⟪τ₀, u⟫ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪t, u⟫ : ℂ))) ∂[ContinuousLinearMap.mul ℝ ℂ; ν]‖ ≤
      ‖ContinuousLinearMap.mul ℝ ℂ‖ *
        ∫ u in {(0 : Euc d)}ᶜ, 2 * (2 + ‖τ₀‖ ^ 2) * min (1 : ℝ) (‖u‖ ^ 2) ∂ν.variation := by
    refine (VectorMeasure.norm_integral_le_integral_norm).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (ContinuousLinearMap.mul ℝ ℂ))
    have hint_dom : Integrable (fun u : Euc d ↦ 2 * (2 + ‖τ₀‖ ^ 2) * min (1 : ℝ) (‖u‖ ^ 2))
        ν.variation :=
      Integrable.of_bound ((continuous_const.mul (continuous_const.min
        (continuous_norm.pow 2))).aestronglyMeasurable) (2 * (2 + ‖τ₀‖ ^ 2))
        (ae_of_all _ fun u ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (le_min zero_le_one (sq_nonneg _)))]
          exact mul_le_of_le_one_right (by positivity) (min_le_left _ _))
    have hint_lhs : Integrable (fun u : Euc d ↦
        ‖-2 * ((1 - Real.cos ⟪τ₀, u⟫ : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪t, u⟫ : ℂ))‖) ν.variation :=
      (((hf_int (t + τ₀)).add (hf_int (t - τ₀))).sub ((hf_int t).const_mul (2 : ℂ))).norm.congr
        (ae_of_all _ fun u ↦ by simp only [Pi.sub_apply, Pi.add_apply]
                                exact congrArg norm (secondDiff_levyKernel_eq t τ₀ u))
    have hsplit := integral_add_compl (s := {(0 : Euc d)}) isClosed_singleton.measurableSet hint_dom
    rw [setIntegral_eq_zero_of_forall_eq_zero (fun x hx ↦ by simp [Set.mem_singleton_iff.mp hx]),
      zero_add] at hsplit
    rw [hsplit]
    exact integral_mono hint_lhs hint_dom fun u ↦ norm_secondDiff_levyKernel_le t τ₀ u
  have hg_eq : g (t + τ₀) + g (t - τ₀) - 2 * g t = -quad₀ +
      (∫ᵛ u, f (t + τ₀) u ∂[ContinuousLinearMap.mul ℝ ℂ; ν] +
        ∫ᵛ u, f (t - τ₀) u ∂[ContinuousLinearMap.mul ℝ ℂ; ν] -
        2 * ∫ᵛ u, f t u ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) := by
    dsimp only [g, f]; linear_combination hdrift - hquad
  have hnorm_le : ‖g (t + τ₀) + g (t - τ₀) - 2 * g t‖ ≤ M₀ := by
    rw [hg_eq, hint_eq]; refine (norm_add_le _ _).trans ?_; rw [norm_neg]
    dsimp only [M₀]; gcongr
  rw [hratio, Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hnorm_le)

end SecondDiffRatioBounds

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

private lemma isProbabilityMeasure_twoPoint {E : Type*} [MeasurableSpace E] (x y : E)
    {a b : ℝ≥0∞} (hab : a + b = 1) :
    IsProbabilityMeasure (a • Measure.dirac x + b • Measure.dirac y) :=
  ⟨by simp [hab]⟩

private lemma charFun_twoPoint {d : ℕ} (x y : Euc d) {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (u : Euc d) :
    charFun (a • Measure.dirac x + b • Measure.dirac y) u =
      (a.toReal : ℂ) * Complex.exp ((⟪x, u⟫ : ℂ) * Complex.I) +
        (b.toReal : ℂ) * Complex.exp ((⟪y, u⟫ : ℂ) * Complex.I) := by
  have hi : ∀ z : Euc d, Integrable (fun w : Euc d ↦ Complex.exp ((⟪w, u⟫ : ℂ) * Complex.I))
      (Measure.dirac z) := fun z ↦
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ by
      simp [Complex.norm_exp_ofReal_mul_I])
  rw [charFun_apply, integral_add_measure ((hi x).smul_measure ha) ((hi y).smul_measure hb),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    Complex.real_smul, Complex.real_smul]

private def witnessPosJump : Measure (EuclideanSpace ℝ (Fin 1)) :=
  let e₀ : Euc 1 := EuclideanSpace.single 0 1
  Measure.sum fun k : ℕ ↦
    ENNReal.ofReal (1 / (((2 * k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * k + 1))) •
      Measure.dirac (((2 * k + 1 : ℕ) : ℝ) • e₀)

private def witnessNegJump : Measure (EuclideanSpace ℝ (Fin 1)) :=
  let e₀ : Euc 1 := EuclideanSpace.single 0 1
  Measure.sum fun k : ℕ ↦
    ENNReal.ofReal (1 / (((2 * k + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * k + 2))) •
      Measure.dirac (((2 * k + 2 : ℕ) : ℝ) • e₀)

private lemma witnessJumps_props :
    IsFiniteMeasure witnessPosJump ∧ IsFiniteMeasure witnessNegJump ∧
      witnessPosJump {0} = 0 ∧ witnessNegJump {0} = 0 ∧ witnessPosJump ⟂ₘ witnessNegJump := by
  let e₀ : Euc 1 := EuclideanSpace.single 0 1
  have he₀0 : e₀ 0 = 1 := by simp [e₀]
  have hsmul_ne0 : ∀ m : ℕ, 0 < m → (m : ℝ) • e₀ ≠ 0 := fun m hm h0 ↦ by
    have hval := congrArg (fun x : Euc 1 ↦ x 0) h0
    simp [he₀0] at hval; omega
  have hsum_half : ∀ f : ℕ → ℝ, (∀ k, 0 ≤ f k) → (∀ k, f k ≤ (1 / 2 : ℝ) ^ k) → Summable f :=
    fun f hnn hle ↦ Summable.of_nonneg_of_le hnn hle
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hpos_summ : Summable fun k : ℕ ↦
      1 / (((2 * k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * k + 1)) := by
    refine hsum_half _ (fun k ↦ by positivity) fun k ↦ ?_
    have h1 : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [one_div, one_div_pow, one_div, inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
  have hneg_summ : Summable fun k : ℕ ↦
      1 / (((2 * k + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * k + 2)) := by
    refine hsum_half _ (fun k ↦ by positivity) fun k ↦ ?_
    have h1 : (1 : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [one_div, one_div_pow, one_div, inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
  have hfin_pos : IsFiniteMeasure witnessPosJump := ⟨by
    change (Measure.sum _) Set.univ < ⊤
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hpos_summ]
    exact ENNReal.ofReal_lt_top⟩
  have hfin_neg : IsFiniteMeasure witnessNegJump := ⟨by
    change (Measure.sum _) Set.univ < ⊤
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hneg_summ]
    exact ENNReal.ofReal_lt_top⟩
  have h0_pos : witnessPosJump {0} = 0 := by
    change (Measure.sum _) {0} = 0
    rw [Measure.sum_apply _ isClosed_singleton.measurableSet]
    refine tsum_eq_zero_iff.mpr fun k ↦ ?_
    have hnot : (((2 * k + 1 : ℕ) : ℝ) • e₀) ∉ ({0} : Set (Euc 1)) :=
      fun h ↦ hsmul_ne0 (2 * k + 1) (Nat.succ_pos _) (Set.mem_singleton_iff.mp h)
    rw [smul_apply, Measure.dirac_apply' _ isClosed_singleton.measurableSet,
      Set.indicator_of_notMem hnot, smul_eq_mul, mul_zero]
  have h0_neg : witnessNegJump {0} = 0 := by
    change (Measure.sum _) {0} = 0
    rw [Measure.sum_apply _ isClosed_singleton.measurableSet]
    refine tsum_eq_zero_iff.mpr fun k ↦ ?_
    have hnot : (((2 * k + 2 : ℕ) : ℝ) • e₀) ∉ ({0} : Set (Euc 1)) :=
      fun h ↦ hsmul_ne0 (2 * k + 2) (Nat.succ_pos _) (Set.mem_singleton_iff.mp h)
    rw [smul_apply, Measure.dirac_apply' _ isClosed_singleton.measurableSet,
      Set.indicator_of_notMem hnot, smul_eq_mul, mul_zero]
  have hmut : witnessPosJump ⟂ₘ witnessNegJump := by
    let S : Set (Euc 1) := Set.range fun k : ℕ ↦ ((2 * k + 2 : ℕ) : ℝ) • e₀
    have hSm : MeasurableSet S := (Set.countable_range _).measurableSet
    refine ⟨S, hSm, ?_, ?_⟩
    · change (Measure.sum _) S = 0
      rw [Measure.sum_apply _ hSm]
      refine tsum_eq_zero_iff.mpr fun k ↦ ?_
      have hnot : (((2 * k + 1 : ℕ) : ℝ) • e₀) ∉ S := by
        rintro ⟨m, hm⟩
        have hval := congrArg (fun x : Euc 1 ↦ x 0) hm
        simp only [PiLp.smul_apply, smul_eq_mul, he₀0, mul_one] at hval
        have hnat : 2 * m + 2 = 2 * k + 1 := by exact_mod_cast hval
        omega
      rw [smul_apply, Measure.dirac_apply' _ hSm, Set.indicator_of_notMem hnot, smul_eq_mul,
        mul_zero]
    · change (Measure.sum _) Sᶜ = 0
      rw [Measure.sum_apply _ hSm.compl]
      refine tsum_eq_zero_iff.mpr fun k ↦ ?_
      have hmem : (((2 * k + 2 : ℕ) : ℝ) • e₀) ∈ S := ⟨k, rfl⟩
      rw [smul_apply, Measure.dirac_apply' _ hSm.compl,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem), smul_eq_mul, mul_zero]
  exact ⟨hfin_pos, hfin_neg, h0_pos, h0_neg, hmut⟩

private lemma witnessJumps_charFun_eq (u : EuclideanSpace ℝ (Fin 1)) :
    Complex.exp ((∫ z, (Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1) ∂witnessPosJump) -
        (∫ z, (Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1) ∂witnessNegJump)) =
      (2 / 3 : ℂ) + (1 / 3 : ℂ) *
        Complex.exp ((⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), u⟫ : ℂ) * Complex.I) := by
  obtain ⟨hfin_pos, hfin_neg, -, -, -⟩ := witnessJumps_props
  let e₀ : Euc 1 := EuclideanSpace.single 0 1
  let θ : ℝ := ⟪e₀, u⟫
  have hint : ∀ (m : Measure (Euc 1)), IsFiniteMeasure m →
      Integrable (fun z : Euc 1 ↦ Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1) m :=
    fun _ _ ↦ Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun _ ↦
      (norm_sub_le _ _).trans (by norm_num [Complex.norm_exp_ofReal_mul_I]))
  have hsum_pos : ∫ z, (Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1) ∂witnessPosJump =
      ∑' k : ℕ, (((-1 : ℂ) ^ ((2 * k + 1) + 1) /
          (((2 * k + 1 : ℕ) : ℂ) * (2 : ℂ) ^ (2 * k + 1))) *
        (Complex.exp (((2 * k + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) - 1)) := by
    change ∫ z, _ ∂(Measure.sum _) = _
    rw [integral_sum_measure (hint _ hfin_pos)]
    refine tsum_congr fun k ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity),
      Complex.real_smul, real_inner_smul_left]
    have hsign : (-1 : ℂ) ^ ((2 * k + 1) + 1) = 1 := by
      rw [show (2 * k + 1) + 1 = 2 * (k + 1) by ring, pow_mul]; norm_num
    rw [hsign]; simp only [θ, e₀, one_div]; push_cast; ring_nf
  have hsum_neg : ∫ z, (Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1) ∂witnessNegJump =
      -∑' k : ℕ, (((-1 : ℂ) ^ ((2 * k + 2) + 1) /
          (((2 * k + 2 : ℕ) : ℂ) * (2 : ℂ) ^ (2 * k + 2))) *
        (Complex.exp (((2 * k + 2 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) - 1)) := by
    change ∫ z, _ ∂(Measure.sum _) = _
    rw [integral_sum_measure (hint _ hfin_neg), ← tsum_neg]
    refine tsum_congr fun k ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity),
      Complex.real_smul, real_inner_smul_left]
    have hsign : (-1 : ℂ) ^ ((2 * k + 2) + 1) = -1 := by
      rw [show (2 * k + 2) + 1 = 2 * (k + 1) + 1 by ring, pow_succ, pow_mul]; norm_num
    rw [hsign]; simp only [θ, e₀, one_div]; push_cast; ring_nf
  let a : ℕ → ℂ := fun n ↦
    ((-1 : ℂ) ^ (n + 1) / ((n : ℂ) * (2 : ℂ) ^ n)) *
      (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) - 1)
  have ha_summ : Summable a := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left 2) fun n ↦ ?_
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [a]
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hhexp : ‖Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
        rw [show (n : ℂ) * (θ : ℂ) * Complex.I = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I by
          push_cast; rfl, Complex.norm_exp_ofReal_mul_I]
      have hsub : ‖Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) - 1‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [hhexp, norm_one]; norm_num)
      dsimp only [a]
      rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_mul, Complex.norm_natCast,
        norm_pow, Complex.norm_ofNat]
      have hden : 1 / ((n : ℝ) * (2 : ℝ) ^ n) ≤ (1 / 2 : ℝ) ^ n := by
        rw [one_div, one_div_pow, one_div, inv_le_inv₀ (by positivity) (by positivity)]
        exact le_mul_of_one_le_left (by positivity) h1
      calc (1 : ℝ) / ((n : ℝ) * (2 : ℝ) ^ n) * ‖Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) - 1‖
          ≤ (1 / 2 : ℝ) ^ n * 2 := mul_le_mul hden hsub (norm_nonneg _) (by positivity)
        _ = 2 * (1 / 2 : ℝ) ^ n := mul_comm _ _
  have hcomb : ∫ z, (Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1) ∂witnessPosJump -
      ∫ z, (Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1) ∂witnessNegJump = ∑' n : ℕ, a n := by
    rw [hsum_pos, hsum_neg, sub_neg_eq_add, add_comm]
    have heven : ∑' k : ℕ, a (2 * k) =
        ∑' k : ℕ, (((-1 : ℂ) ^ ((2 * k + 2) + 1) /
            (((2 * k + 2 : ℕ) : ℂ) * (2 : ℂ) ^ (2 * k + 2))) *
          (Complex.exp (((2 * k + 2 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) - 1)) := by
      have hae : Summable fun k : ℕ ↦ a (2 * k) := ha_summ.comp_injective (fun _ _ h ↦ by omega)
      rw [hae.tsum_eq_zero_add, show a 0 = 0 by simp [a], zero_add]
      refine tsum_congr fun k ↦ ?_
      simp [a, show 2 * (k + 1) = 2 * k + 2 by ring]
    rw [← heven, ← tsum_even_add_odd (ha_summ.comp_injective (fun _ _ h ↦ by omega))
      (ha_summ.comp_injective (fun _ _ h ↦ by omega))]
  let z₁ : ℂ := (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz₁ : ‖z₁‖ < 1 := by
    dsimp only [z₁]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; norm_num
  have hsub := (Complex.hasSum_taylorSeries_log hz₁).sub
    (Complex.hasSum_taylorSeries_log (by norm_num : ‖(1 / 2 : ℂ)‖ < 1))
  have ha_has : HasSum a (Complex.log (1 + z₁) - Complex.log (1 + 1 / 2)) := by
    refine hsub.congr_fun fun n ↦ ?_
    dsimp only [a, z₁]
    rw [mul_pow, ← Complex.exp_nat_mul, show ((n : ℂ) * ((θ : ℂ) * Complex.I)) =
      (n : ℂ) * (θ : ℂ) * Complex.I by ring]
    simp only [one_div, inv_pow]; ring
  rw [hcomb, ha_has.tsum_eq, Complex.exp_sub]
  have hne1 : 1 + z₁ ≠ 0 := by
    intro h0
    have hnorm := norm_sub_norm_le 1 (-z₁)
    rw [sub_neg_eq_add, h0, norm_zero, norm_neg, norm_one] at hnorm
    linarith
  rw [Complex.exp_log hne1, Complex.exp_log (by norm_num : (1 : ℂ) + 1 / 2 ≠ 0)]
  dsimp only [z₁, θ, e₀]; ring

/-- **Positive QID-not-ID witness**: the two-point probability measure
$\mu = \frac{2}{3}\delta_0 + \frac{1}{3}\delta_{e_0}$ on $\mathbb{R}^1$ is quasi-infinitely
divisible, factoring as $\mu \ast P_1^{\nu_-} = P_1^{\nu_+}$ against the even and odd compound
Poisson components of $-\log(1 + \frac{1}{2} z)$. -/
theorem isQuasiInfinitelyDivisibleOn_twoThirds_oneThird :
    IsQuasiInfinitelyDivisibleOn
      ((2 / 3 : ℝ≥0∞) • Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)) +
        (1 / 3 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) := by
  obtain ⟨hfin_pos, hfin_neg, -, -, -⟩ := witnessJumps_props
  set e₀ : Euc 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  set μ : Measure (Euc 1) := (2 / 3 : ℝ≥0∞) • Measure.dirac 0 + (1 / 3 : ℝ≥0∞) • Measure.dirac e₀
  have ha : (2 / 3 : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hb : (1 / 3 : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hab : (2 / 3 : ℝ≥0∞) + 1 / 3 = 1 := by
    rw [← ENNReal.add_div, show (2 : ℝ≥0∞) + 1 = 3 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_twoPoint 0 e₀ hab
  refine ⟨hprob, compoundPoissonSemigroup witnessPosJump 1,
    compoundPoissonSemigroup witnessNegJump 1,
    (isConvSemigroup_compoundPoissonSemigroup witnessPosJump).isInfinitelyDivisible 1,
    (isConvSemigroup_compoundPoissonSemigroup witnessNegJump).isInfinitelyDivisible 1, ?_⟩
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [charFun_conv, charFun_compoundPoissonSemigroup, charFun_compoundPoissonSemigroup,
    NNReal.coe_one, Complex.ofReal_one, one_mul, one_mul, charFun_twoPoint 0 e₀ ha hb u,
    inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  have h23 : (((2 / 3 : ℝ≥0∞).toReal : ℂ)) = (2 / 3 : ℂ) := by norm_num [ENNReal.toReal_div]
  have h13 : (((1 / 3 : ℝ≥0∞).toReal : ℂ)) = (1 / 3 : ℂ) := by norm_num [ENNReal.toReal_div]
  rw [h23, h13, ← witnessJumps_charFun_eq u, Complex.exp_sub,
    div_mul_cancel₀ _ (Complex.exp_ne_zero _)]

/-- **Separation witness**: the quasi-infinitely divisible measure
$\mu = \frac{2}{3}\delta_0 + \frac{1}{3}\delta_{e_0}$ on $\mathbb{R}^1$ is not infinitely
divisible, because its unique quasi-Lévy triplet has nonzero negative jump measure. -/
theorem not_isInfinitelyDivisible_twoThirds_oneThird :
    ¬ IsInfinitelyDivisible
      ((2 / 3 : ℝ≥0∞) • Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)) +
        (1 / 3 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) := by
  intro hID
  obtain ⟨hfin_pos, hfin_neg, h0_pos, h0_neg, hmut⟩ := witnessJumps_props
  set e₀ : Euc 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  set μ : Measure (Euc 1) := (2 / 3 : ℝ≥0∞) • Measure.dirac 0 + (1 / 3 : ℝ≥0∞) • Measure.dirac e₀
  have ha : (2 / 3 : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hb : (1 / 3 : ℝ≥0∞) ≠ ⊤ := by finiteness
  let τp := LevyTriplet.compoundPoisson witnessPosJump h0_pos
  let τn := LevyTriplet.compoundPoisson witnessNegJump h0_neg
  let τ₁ : QuasiLevyTriplet 1 :=
    { drift := τp.drift - τn.drift
      cov := 0
      cov_isSymm := Matrix.isSymm_zero
      posJump := witnessPosJump
      negJump := witnessNegJump
      posJump_isLevyMeasure := isLevyMeasure_of_isFiniteMeasure h0_pos
      negJump_isLevyMeasure := isLevyMeasure_of_isFiniteMeasure h0_neg
      mutuallySingular := hmut }
  have hexp₁ : ∀ u, charFun μ u = Complex.exp (quasiLevyExponent τ₁ u) := fun u ↦ by
    have hq : quasiLevyExponent τ₁ u =
        levyKhintchineExponent τp u - levyKhintchineExponent τn u := by
      rw [quasiLevyExponent_def, levyKhintchineExponent_def, levyKhintchineExponent_def]
      simp only [τ₁, τp, τn, LevyTriplet.compoundPoisson_drift, LevyTriplet.compoundPoisson_cov,
        LevyTriplet.compoundPoisson_levyMeasure, Matrix.zero_mulVec, dotProduct_zero, mul_zero,
        Complex.ofReal_zero, sub_zero, inner_sub_left]
      push_cast; ring
    rw [hq, levyKhintchineExponent_compoundPoisson, levyKhintchineExponent_compoundPoisson,
      witnessJumps_charFun_eq u, charFun_twoPoint 0 e₀ ha hb u, inner_zero_left,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    dsimp only [e₀]
    norm_num [ENNReal.toReal_div]
  have htri : QuasiLevyTriplet.ofLevyTriplet (LevyTriplet.ofInfinitelyDivisible hID) = τ₁ := by
    rw [← ofQuasiInfinitelyDivisibleOn_isInfinitelyDivisible hID]
    exact ofQuasiInfinitelyDivisibleOn_eq _ hexp₁
  have hneg_zero : (0 : Measure (Euc 1)) = witnessNegJump := by
    simpa using congrArg QuasiLevyTriplet.negJump htri
  have hmass : witnessNegJump Set.univ ≠ 0 := by
    change (Measure.sum _) Set.univ ≠ 0
    rw [Measure.sum_apply _ MeasurableSet.univ]
    intro hsum0
    have hk0 := tsum_eq_zero_iff.mp hsum0 0
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, mul_zero, zero_add,
      Nat.cast_ofNat, pow_two] at hk0
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (2 * (2 * 2))) :=
      ENNReal.ofReal_pos.mpr (by norm_num)
    rw [hk0] at hpos; exact lt_irrefl 0 hpos
  exact hmass (by rw [← hneg_zero]; simp)

/-- **Negative witness for `IsQuasiInfinitelyDivisibleOn`**: the symmetric Bernoulli law
$\frac{1}{2}\delta_0 + \frac{1}{2}\delta_{e_0}$ on $\mathbb{R}^1$ has characteristic function
vanishing at $\pi e_0$, hence is not quasi-infinitely divisible. -/
theorem not_isQuasiInfinitelyDivisibleOn_symmBernoulli :
    ¬ IsQuasiInfinitelyDivisibleOn
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) := by
  intro h; set u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) Real.pi
  apply h.charFun_ne_zero u
  rw [charFun_twoPoint 0 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      (by finiteness) (by finiteness) u,
    inner_zero_left, show ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), u⟫ = Real.pi by
      rw [EuclideanSpace.inner_single_left]; simp [u],
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.exp_pi_mul_I]
  norm_num [ENNReal.toReal_div]

end Witnesses

end ProbabilityTheory

