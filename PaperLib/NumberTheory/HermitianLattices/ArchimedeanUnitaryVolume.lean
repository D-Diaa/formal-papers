module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Archimedean Compact Unitary Volumes and Transcendental Period Cancellation

This module develops the Archimedean Haar volume theory of compact unitary groups $\mathrm{U}(n)$
and the simultaneous cancellation of $\pi^{n(n + 1)/2}$ and quadratic discriminant radicals
$\sqrt{D}$ in the Borel--Prasad--Gross genus mass formula for definite Hermitian lattices over an
imaginary quadratic field $E = \mathbb{Q}(\sqrt{-D})$ of fundamental discriminant $-D < 0$,
following Macdonald (*Invent. Math.* **56**, 1980, 93--95), Prasad (*Publ. Math. IHES* **69**,
1989, 91--117, §3.7), and Gross (*Invent. Math.* **130**, 1997, 287--313).

## Main declarations

- `NumberTheory.HermitianLattices.unitBallMeasureComplexFin`,
  `NumberTheory.HermitianLattices.unitSphereAreaOdd`: real Lebesgue volume $\pi^j / j!$ of the
  Hermitian unit ball in `Fin j → ℂ` and odd-sphere surface area $\omega_{2j - 1}$, bridged to
  `HasDerivAt` of ball volume at $r = 1$ and `MeasureTheory.Measure.toSphere`.
- `NumberTheory.HermitianLattices.compactUnitaryVolume`,
  `NumberTheory.HermitianLattices.prasadArchimedeanPeriod`: Macdonald's Riemannian Haar volume and
  the Borel--Prasad--Gross period $\Omega_\infty(n) = 2^{n(n - 1)/2}\,\mathrm{vol}(\mathrm{U}(n))$,
  factored into `unitarySuperfactorial` quotients times $\pi^{n(n + 1)/2}$.
- `NumberTheory.HermitianLattices.oddIndexHalfDiscSum_eq`,
  `NumberTheory.HermitianLattices.triang_sub_oddIndexHalfDiscSum_eq`: closed form $m(2m - 1)$ for
  $\sum_{1 \le j \le n,\, j\text{ odd}} (2j - 1)$ and difference `if Even n then n else 0` from
  $n(n + 1)/2$.
- `NumberTheory.HermitianLattices.archimedean_pi_and_sqrt_disc_cancellation`,
  `NumberTheory.HermitianLattices.irrational_scaled_mass_iff_parity_mismatch`,
  `NumberTheory.HermitianLattices.irrational_eisenstein_omit_single_sqrt`: simultaneous
  cancellation of $\pi^{n(n + 1)/2}$ and $\sqrt{D}$ in $\mathbb{Q}$, and non-square discriminant
  irrationality dichotomy (with Eisenstein witness $D = 3$).
-/

@[expose] public section

namespace NumberTheory.HermitianLattices

/-! ### Section 1: Hermitian Unit Ball Measure and Odd-Sphere Surface Volume -/

/-- The real-valued Lebesgue Haar volume of the open Hermitian unit ball
$\{z \in \mathbb{C}^j \mid \sum_{i=1}^j \|z_i\|^2 < 1\}$ in `Fin j → ℂ`
(`\label{def:hl-hermitian-ball-and-odd-sphere-volume}`). -/
noncomputable def unitBallMeasureComplexFin (j : ℕ) : ℝ :=
  (MeasureTheory.volume : MeasureTheory.Measure (Fin j → ℂ)).real
    {z : Fin j → ℂ | ∑ i : Fin j, ‖z i‖ ^ 2 < 1}

/-- The $(2j - 1)$-dimensional Riemannian surface volume $\omega_{2j - 1}$ of the unit sphere
$S^{2j - 1} \subset \mathbb{C}^j \cong \mathbb{R}^{2j}$, equal to $0$ when $j = 0$ and to
$2\pi^j / (j - 1)!$ when $1 \le j$
(`\label{def:hl-hermitian-ball-and-odd-sphere-volume}`). -/
noncomputable def unitSphereAreaOdd (j : ℕ) : ℝ :=
  if j = 0 then 0 else 2 * Real.pi ^ j / ((j - 1).factorial : ℝ)

/-- At complex rank $j = 0$, `unitSphereAreaOdd 0` vanishes
(`\label{def:hl-hermitian-ball-and-odd-sphere-volume}`). -/
@[simp]
theorem unitSphereAreaOdd_zero : unitSphereAreaOdd 0 = 0 := by
  simp [unitSphereAreaOdd]

/-- For $1 \le j$, `unitSphereAreaOdd j = 2 * π ^ j / (j - 1)!`
(`\label{def:hl-hermitian-ball-and-odd-sphere-volume}`). -/
theorem unitSphereAreaOdd_of_one_le {j : ℕ} (hj : 1 ≤ j) :
    unitSphereAreaOdd j = 2 * Real.pi ^ j / ((j - 1).factorial : ℝ) := by
  have hj0 : j ≠ 0 := Nat.pos_iff_ne_zero.mp hj
  simp [unitSphereAreaOdd, hj0]

/-- On shifted indices $j + 1$, `unitSphereAreaOdd (j + 1) = 2 * π ^ (j + 1) / j!`
(`\label{def:hl-hermitian-ball-and-odd-sphere-volume}`). -/
@[simp]
theorem unitSphereAreaOdd_succ (j : ℕ) :
    unitSphereAreaOdd (j + 1) = 2 * Real.pi ^ (j + 1) / (j.factorial : ℝ) := by
  simp [unitSphereAreaOdd]

/-- Helper identity splitting `(j.factorial : ℝ)` for positive indices `1 ≤ j`. -/
private lemma cast_factorial_eq_mul_pred {j : ℕ} (hj : 1 ≤ j) :
    (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
  rcases j with _ | m
  · omega
  · simp [Nat.factorial_succ]

/-- Helper identity converting `(2 * j) * (π ^ j / j!)` into `2 * π ^ j / (j - 1)!` for `1 ≤ j`. -/
private lemma two_mul_dim_mul_ball_eq_sphere {j : ℕ} (hj : 1 ≤ j) :
    (2 * (j : ℝ)) * (Real.pi ^ j / (j.factorial : ℝ)) =
      2 * Real.pi ^ j / ((j - 1).factorial : ℝ) := by
  have hj0 : j ≠ 0 := Nat.pos_iff_ne_zero.mp hj
  have hjr : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj0
  rw [cast_factorial_eq_mul_pred hj]
  field_simp [hjr]

/-- Helper simplifying the complex $L^2$-ball Gamma quotient to $\pi^j / j!$. -/
private lemma complex_l2_gamma_quotient (j : ℕ) :
    (Real.pi * Real.Gamma ((2 : ℝ) / 2 + 1)) ^ j / Real.Gamma (2 * (j : ℝ) / 2 + 1) =
      Real.pi ^ j / (j.factorial : ℝ) := by
  have h1 : (2 : ℝ) / 2 + 1 = (1 : ℕ) + 1 := by norm_num
  have h2 : 2 * (j : ℝ) / 2 + 1 = (j : ℝ) + 1 := by ring
  rw [h1, h2, Real.Gamma_nat_eq_factorial 1, Real.Gamma_nat_eq_factorial j]
  simp

/-- Exact `ENNReal` Lebesgue measure of the open Hermitian unit ball in `Fin j → ℂ`
(`\label{prop:hl-hermitian-ball-measure-and-radial-derivative}`). -/
theorem volume_hermitianUnitBall (j : ℕ) :
    (MeasureTheory.volume : MeasureTheory.Measure (Fin j → ℂ))
        {z : Fin j → ℂ | ∑ i : Fin j, ‖z i‖ ^ 2 < 1} =
      ENNReal.ofReal (Real.pi ^ j / (j.factorial : ℝ)) := by
  have hset : ({z : Fin j → ℂ | ∑ i : Fin j, ‖z i‖ ^ 2 < 1} : Set (Fin j → ℂ)) =
      {z : Fin j → ℂ | ∑ i : Fin j, ‖z i‖ ^ (2 : ℝ) < 1} := by
    ext z
    simp
  rw [hset, Complex.volume_sum_rpow_lt_one (Fin j) (by norm_num : (1 : ℝ) ≤ 2)]
  rw [Fintype.card_fin, complex_l2_gamma_quotient]

/-- Closed form `unitBallMeasureComplexFin j = π ^ j / j!` for the Hermitian unit ball measure
(`\label{prop:hl-hermitian-ball-measure-and-radial-derivative}`). -/
@[simp]
theorem unitBallMeasureComplexFin_eq (j : ℕ) :
    unitBallMeasureComplexFin j = Real.pi ^ j / (j.factorial : ℝ) := by
  rw [unitBallMeasureComplexFin, MeasureTheory.measureReal_def, volume_hermitianUnitBall]
  exact ENNReal.toReal_ofReal (by positivity)

/-- Archimedean Gamma-factor expression `unitBallMeasureComplexFin j = π ^ j / Γ(j + 1)`
(`\label{prop:hl-hermitian-ball-measure-and-radial-derivative}`). -/
theorem unitBallMeasureComplexFin_eq_gamma (j : ℕ) :
    unitBallMeasureComplexFin j = Real.pi ^ j / Real.Gamma ((j : ℝ) + 1) := by
  rw [unitBallMeasureComplexFin_eq, Real.Gamma_nat_eq_factorial]

/-- At complex rank $j = 0$, `unitBallMeasureComplexFin 0 = 1`
(`\label{prop:hl-hermitian-ball-measure-and-radial-derivative}`). -/
theorem unitBallMeasureComplexFin_zero : unitBallMeasureComplexFin 0 = 1 := by simp

/-- Strict positivity of `unitBallMeasureComplexFin j` for all $j \in \mathbb{N}$
(`\label{prop:hl-hermitian-ball-measure-and-radial-derivative}`). -/
theorem unitBallMeasureComplexFin_pos (j : ℕ) : 0 < unitBallMeasureComplexFin j := by
  rw [unitBallMeasureComplexFin_eq]
  positivity

/-- Real Lebesgue measure of the open Hermitian ball of radius $r \ge 0$ in `Fin j → ℂ` ($j \ge 1$)
(`\label{prop:hl-hermitian-ball-measure-and-radial-derivative}`). -/
theorem volume_hermitianBall_of_one_le {j : ℕ} (hj : 1 ≤ j) {r : ℝ} (hr : 0 ≤ r) :
    (MeasureTheory.volume : MeasureTheory.Measure (Fin j → ℂ)).real
        {z : Fin j → ℂ | Real.sqrt (∑ i : Fin j, ‖z i‖ ^ 2) < r} =
      unitBallMeasureComplexFin j * r ^ (2 * j) := by
  have hne : Nonempty (Fin j) := Fin.pos_iff_nonempty.mp hj
  have hset : ({z : Fin j → ℂ | Real.sqrt (∑ i : Fin j, ‖z i‖ ^ 2) < r} : Set (Fin j → ℂ)) =
      {z : Fin j → ℂ | (∑ i : Fin j, ‖z i‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) < r} := by
    ext z
    simp [Real.sqrt_eq_rpow]
  rw [MeasureTheory.measureReal_def, hset]
  rw [Complex.volume_sum_rpow_lt (Fin j) (by norm_num : (1 : ℝ) ≤ 2) r, Fintype.card_fin]
  rw [complex_l2_gamma_quotient, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr _)]
  rw [ENNReal.toReal_ofReal (by positivity), unitBallMeasureComplexFin_eq, mul_comm]

/-- Real Lebesgue measure of the closed Hermitian ball of radius $r \ge 0$ in `Fin j → ℂ`
(`\label{prop:hl-hermitian-ball-measure-and-radial-derivative}`). -/
theorem volume_closedHermitianBall_of_one_le {j : ℕ} (hj : 1 ≤ j) {r : ℝ} (hr : 0 ≤ r) :
    (MeasureTheory.volume : MeasureTheory.Measure (Fin j → ℂ)).real
        {z : Fin j → ℂ | Real.sqrt (∑ i : Fin j, ‖z i‖ ^ 2) ≤ r} =
      unitBallMeasureComplexFin j * r ^ (2 * j) := by
  have hne : Nonempty (Fin j) := Fin.pos_iff_nonempty.mp hj
  have hset : ({z : Fin j → ℂ | Real.sqrt (∑ i : Fin j, ‖z i‖ ^ 2) ≤ r} : Set (Fin j → ℂ)) =
      {z : Fin j → ℂ | (∑ i : Fin j, ‖z i‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ r} := by
    ext z
    simp [Real.sqrt_eq_rpow]
  rw [MeasureTheory.measureReal_def, hset]
  rw [Complex.volume_sum_rpow_le (Fin j) (by norm_num : (1 : ℝ) ≤ 2) r, Fintype.card_fin]
  rw [complex_l2_gamma_quotient, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr _)]
  rw [ENNReal.toReal_ofReal (by positivity), unitBallMeasureComplexFin_eq, mul_comm]

/-- Real Lebesgue measure of the open ball $B(0, r) \subset \mathbb{R}^{2j}$ ($r > 0$)
(`\label{prop:hl-hermitian-ball-measure-and-radial-derivative}`). -/
theorem volume_euclideanBall_even (j : ℕ) {r : ℝ} (hr : 0 < r) :
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (2 * j)))).real
        (Metric.ball 0 r) = unitBallMeasureComplexFin j * r ^ (2 * j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hempty : IsEmpty (Fin (2 * 0)) := ⟨fun i => Nat.not_lt_zero i.1 i.2⟩
    have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * 0))) r = Set.univ := by
      ext x
      rw [Subsingleton.elim x 0]
      simp [hr]
    have huniv :
        ({x : Fin (2 * 0) → ℝ | ∑ i, |x i| ^ (2 : ℝ) < 1} : Set (Fin (2 * 0) → ℝ)) = Set.univ := by
      ext x
      simp
    have hmeas :
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (2 * 0)))) Set.univ =
          1 := by
      rw [← (PiLp.volume_preserving_toLp (Fin (2 * 0))).measure_preimage
        MeasurableSet.univ.nullMeasurableSet]
      rw [Set.preimage_univ, ← huniv]
      rw [MeasureTheory.volume_sum_rpow_lt_one (Fin (2 * 0)) (by norm_num : (1 : ℝ) ≤ 2)]
      simp
    rw [hball, MeasureTheory.measureReal_def, hmeas]
    simp
  · have hpos : 0 < 2 * j := Nat.mul_pos (by decide) hj
    have hne : Nonempty (Fin (2 * j)) := Fin.pos_iff_nonempty.mp hpos
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * j))) = 2 * j := by simp
    rw [MeasureTheory.measureReal_def, InnerProductSpace.volume_ball_of_dim_even hdim 0 r, hdim]
    rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (pow_nonneg hr.le (2 * j))]
    rw [ENNReal.toReal_ofReal (by positivity), unitBallMeasureComplexFin_eq, mul_comm]

/-- Identification of the real Euclidean unit ball measure in $\mathbb{R}^{2j}$ with the Hermitian
unit ball measure `unitBallMeasureComplexFin j` in $\mathbb{C}^j$
(`\label{prop:hl-hermitian-ball-measure-and-radial-derivative}`). -/
theorem volume_euclideanUnitBall_even (j : ℕ) :
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (2 * j)))).real
        (Metric.ball 0 1) =
      unitBallMeasureComplexFin j := by
  rw [volume_euclideanBall_even j zero_lt_one, one_pow, mul_one]

/-- Radial derivative bridge: differentiating the scaled Hermitian ball volume
$r \mapsto v_j r^{2j}$ at $r = 1$ yields `unitSphereAreaOdd j`
(`\label{prop:hl-hermitian-ball-measure-and-radial-derivative}`). -/
theorem hasDerivAt_scaledHermitianBallVolume (j : ℕ) :
    HasDerivAt (fun r : ℝ => unitBallMeasureComplexFin j * r ^ (2 * j))
      (unitSphereAreaOdd j) 1 := by
  have hd :
      HasDerivAt (fun r : ℝ => unitBallMeasureComplexFin j * r ^ (2 * j))
        (unitBallMeasureComplexFin j * (((2 * j : ℕ) : ℝ) * (1 : ℝ) ^ (2 * j - 1))) 1 :=
    (hasDerivAt_pow (2 * j) (1 : ℝ)).const_mul (unitBallMeasureComplexFin j)
  convert hd using 1
  rw [unitBallMeasureComplexFin_eq]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [unitSphereAreaOdd]
  · rw [unitSphereAreaOdd_of_one_le hj]
    simp only [one_pow, mul_one, Nat.cast_mul, Nat.cast_ofNat]
    rw [mul_comm (Real.pi ^ j / (j.factorial : ℝ)) (2 * (j : ℝ))]
    exact (two_mul_dim_mul_ball_eq_sphere hj).symm

/-- Genuine measure-theoretic radial derivative bridge: differentiating the Lebesgue ball measure
$r \mapsto \mathrm{vol}_{\mathbb{R}^{2j}}(B(0, r))$ at $r = 1$ yields `unitSphereAreaOdd j`
(`\label{prop:hl-hermitian-ball-measure-and-radial-derivative}`). -/
theorem hasDerivAt_euclideanBallVolume_at_one (j : ℕ) :
    HasDerivAt
      (fun r : ℝ =>
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (2 * j)))).real
          (Metric.ball 0 r))
      (unitSphereAreaOdd j) 1 := by
  have hev :
      (fun r : ℝ =>
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (2 * j)))).real
            (Metric.ball 0 r)) =ᶠ[nhds (1 : ℝ)]
        (fun r : ℝ => unitBallMeasureComplexFin j * r ^ (2 * j)) := by
    filter_upwards [lt_mem_nhds zero_lt_one] with r hr
    exact volume_euclideanBall_even j hr
  exact hev.hasDerivAt_iff.mpr (hasDerivAt_scaledHermitianBallVolume j)

/-- Polar surface-measure bridge: Mathlib's canonical sphere surface measure `Measure.toSphere` on
$S^{2j - 1} \subset \mathbb{R}^{2j}$ has total mass equal to `unitSphereAreaOdd j`
(`\label{prop:hl-hermitian-ball-measure-and-radial-derivative}`). -/
theorem toSphere_real_univ_even_eq_unitSphereAreaOdd (j : ℕ) :
    ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (2 * j)))).toSphere).real
        Set.univ =
      unitSphereAreaOdd j := by
  rw [MeasureTheory.Measure.toSphere_real_apply_univ]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * j))) = 2 * j := by simp
  rw [hdim, volume_euclideanUnitBall_even j, unitBallMeasureComplexFin_eq]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [unitSphereAreaOdd]
  · rw [unitSphereAreaOdd_of_one_le hj]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    exact two_mul_dim_mul_ball_eq_sphere hj

/-- Archimedean Gamma-factor expression `unitSphereAreaOdd j = 2 * π ^ j / Γ(j)` for $1 \le j$
(`\label{prop:hl-hermitian-ball-measure-and-radial-derivative}`). -/
theorem unitSphereAreaOdd_eq_gamma {j : ℕ} (hj : 1 ≤ j) :
    unitSphereAreaOdd j = 2 * Real.pi ^ j / Real.Gamma (j : ℝ) := by
  rw [unitSphereAreaOdd_of_one_le hj]
  rcases j with _ | m
  · omega
  · simp [Real.Gamma_nat_eq_factorial]

/-- Strict positivity of `unitSphereAreaOdd j` for every $1 \le j$
(`\label{prop:hl-hermitian-ball-measure-and-radial-derivative}`). -/
theorem unitSphereAreaOdd_pos {j : ℕ} (hj : 1 ≤ j) : 0 < unitSphereAreaOdd j := by
  rw [unitSphereAreaOdd_of_one_le hj]
  positivity

/-- Unit circle length $\omega_1 = 2\pi$
(`\label{prop:hl-hermitian-ball-measure-and-radial-derivative}`). -/
theorem unitSphereAreaOdd_one : unitSphereAreaOdd 1 = 2 * Real.pi := by simp

/-- Unit $3$-sphere area $\omega_3 = 2\pi^2$
(`\label{prop:hl-hermitian-ball-measure-and-radial-derivative}`). -/
theorem unitSphereAreaOdd_two : unitSphereAreaOdd 2 = 2 * Real.pi ^ 2 := by
  norm_num [unitSphereAreaOdd]

/-- Unit $5$-sphere area $\omega_5 = \pi^3$
(`\label{prop:hl-hermitian-ball-measure-and-radial-derivative}`). -/
theorem unitSphereAreaOdd_three : unitSphereAreaOdd 3 = Real.pi ^ 3 := by
  norm_num [unitSphereAreaOdd, Nat.factorial]

/-- Surface volume $\omega_7 = \pi^4 / 3$
(`\label{prop:hl-hermitian-ball-measure-and-radial-derivative}`). -/
theorem unitSphereAreaOdd_four : unitSphereAreaOdd 4 = Real.pi ^ 4 / 3 := by
  norm_num [unitSphereAreaOdd, Nat.factorial]
  ring

/-! ### Section 2: Compact Unitary Fibration Volume and Borel--Tamagawa Archimedean Period -/

/-- The Barnes superfactorial $G_{\mathrm{U}}(n) = \prod_{j=1}^n (j - 1)!$
(`\label{def:hl-compact-unitary-volume-and-prasad-period}`). -/
def unitarySuperfactorial (n : ℕ) : ℕ := ∏ j ∈ Finset.Icc 1 n, (j - 1).factorial

/-- Macdonald's Riemannian Haar volume $\prod_{j=1}^n 2\pi^j / (j - 1)!$
(`\label{def:hl-compact-unitary-volume-and-prasad-period}`). -/
noncomputable def compactUnitaryVolume (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 n, (2 * Real.pi ^ j / ((j - 1).factorial : ℝ))

/-- Borel--Prasad--Gross Archimedean period $\Omega_\infty(n) = \prod_{j=1}^n (2\pi)^j / (j - 1)!$
(`\label{def:hl-compact-unitary-volume-and-prasad-period}`). -/
noncomputable def prasadArchimedeanPeriod (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 n, ((2 * Real.pi) ^ j / ((j - 1).factorial : ℝ))

/-- Rational prefactor $2^n / \prod_{j=1}^n (j - 1)!$ of `compactUnitaryVolume n`
(`\label{def:hl-compact-unitary-volume-and-prasad-period}`). -/
def compactUnitaryRationalFactor (n : ℕ) : ℚ :=
  (2 : ℚ) ^ n / ∏ j ∈ Finset.Icc 1 n, ((j - 1).factorial : ℚ)

/-- Rational prefactor $2^{n(n + 1)/2} / \prod_{j=1}^n (j - 1)!$ of `prasadArchimedeanPeriod n`
(`\label{def:hl-compact-unitary-volume-and-prasad-period}`). -/
def prasadRationalFactor (n : ℕ) : ℚ :=
  (2 : ℚ) ^ (n * (n + 1) / 2) / ∏ j ∈ Finset.Icc 1 n, ((j - 1).factorial : ℚ)

/-- Base value `unitarySuperfactorial 0 = 1`
(`\label{def:hl-compact-unitary-volume-and-prasad-period}`). -/
@[simp]
theorem unitarySuperfactorial_zero : unitarySuperfactorial 0 = 1 := by simp [unitarySuperfactorial]

/-- Strict positivity of `unitarySuperfactorial n`
(`\label{def:hl-compact-unitary-volume-and-prasad-period}`). -/
theorem unitarySuperfactorial_pos (n : ℕ) : 0 < unitarySuperfactorial n := by
  rw [unitarySuperfactorial]
  exact Finset.prod_pos fun j _ => Nat.factorial_pos (j - 1)

/-- Base value `compactUnitaryVolume 0 = 1`
(`\label{def:hl-compact-unitary-volume-and-prasad-period}`). -/
@[simp]
theorem compactUnitaryVolume_zero : compactUnitaryVolume 0 = 1 := by simp [compactUnitaryVolume]

/-- Base value `prasadArchimedeanPeriod 0 = 1`
(`\label{def:hl-compact-unitary-volume-and-prasad-period}`). -/
@[simp]
theorem prasadArchimedeanPeriod_zero : prasadArchimedeanPeriod 0 = 1 := by
  simp [prasadArchimedeanPeriod]

/-- Helper evaluating $(k + 1)(k + 2)/2 = k(k + 1)/2 + (k + 1)$ for all $k \in \mathbb{N}$. -/
private lemma triangular_succ_eq (k : ℕ) :
    k * (k + 1) / 2 + (k + 1) = (k + 1) * (k + 2) / 2 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : (m + m) * (m + m + 1) = 2 * (m * (2 * m + 1)) := by ring
    have h2 : (m + m + 1) * (m + m + 2) = 2 * ((2 * m + 1) * (m + 1)) := by ring
    rw [h1, h2, Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_div_right _ (by decide : 0 < 2)]
    ring
  · have h1 : (2 * m + 1) * (2 * m + 1 + 1) = 2 * ((2 * m + 1) * (m + 1)) := by ring
    have h2 : (2 * m + 1 + 1) * (2 * m + 1 + 2) = 2 * ((m + 1) * (2 * m + 3)) := by ring
    rw [h1, h2, Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_div_right _ (by decide : 0 < 2)]
    ring

/-- Triangular sum $\sum_{j=1}^n j = n(n + 1)/2$ of the unitary motive weights $d_j = j$
(`\label{thm:hl-macdonald-prasad-closed-form}`). -/
theorem sum_Icc_one_eq_triangular (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, j = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), ih]
    exact triangular_succ_eq k

/-- Shifted triangular sum $\sum_{j=1}^n (j - 1) = n(n - 1)/2$ measuring the relative power of $2$
between `prasadArchimedeanPeriod` and `compactUnitaryVolume`
(`\label{thm:hl-macdonald-prasad-closed-form}`). -/
theorem sum_Icc_one_sub_one_eq (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (j - 1) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), ih]
    rcases k with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]
      have hcomm : (m + 1) * m = m * (m + 1) := Nat.mul_comm (m + 1) m
      rw [hcomm, triangular_succ_eq m]
      have hcomm2 : (m + 1) * (m + 2) = (m + 2) * (m + 1) := Nat.mul_comm (m + 1) (m + 2)
      rw [hcomm2]

/-- Identification of `compactUnitaryVolume n` with the product of odd-sphere surface volumes
$\prod_{j=1}^n \omega_{2j - 1}$ (`\label{thm:hl-macdonald-prasad-closed-form}`). -/
theorem compactUnitaryVolume_eq_prod_unitSphereAreaOdd (n : ℕ) :
    compactUnitaryVolume n = ∏ j ∈ Finset.Icc 1 n, unitSphereAreaOdd j := by
  rw [compactUnitaryVolume]
  refine Finset.prod_congr rfl fun j hj => ?_
  exact (unitSphereAreaOdd_of_one_le (Finset.mem_Icc.mp hj).1).symm

/-- Measure-theoretic sphere-fibration product: `compactUnitaryVolume n` equals the product of the
total polar surface measures `Measure.toSphere` on $S^{2j - 1} \subset \mathbb{R}^{2j}$ for
$1 \le j \le n$ (`\label{thm:hl-macdonald-prasad-closed-form}`). -/
theorem compactUnitaryVolume_eq_prod_toSphere (n : ℕ) :
    compactUnitaryVolume n =
      ∏ j ∈ Finset.Icc 1 n,
        ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (2 * j)))).toSphere
          ).real Set.univ := by
  rw [compactUnitaryVolume_eq_prod_unitSphereAreaOdd]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact (toSphere_real_univ_even_eq_unitSphereAreaOdd j).symm

/-- Fibration recurrence `compactUnitaryVolume (n + 1) = compactUnitaryVolume n * (2π^(n+1) / n!)`
(`\label{thm:hl-macdonald-prasad-closed-form}`). -/
theorem compactUnitaryVolume_succ (n : ℕ) :
    compactUnitaryVolume (n + 1) =
      compactUnitaryVolume n * (2 * Real.pi ^ (n + 1) / (n.factorial : ℝ)) := by
  rw [compactUnitaryVolume, compactUnitaryVolume]
  rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 n), Nat.add_sub_cancel]

/-- Step recurrence for `prasadArchimedeanPeriod (n + 1)`
(`\label{thm:hl-macdonald-prasad-closed-form}`). -/
theorem prasadArchimedeanPeriod_succ (n : ℕ) :
    prasadArchimedeanPeriod (n + 1) =
      prasadArchimedeanPeriod n * ((2 * Real.pi) ^ (n + 1) / (n.factorial : ℝ)) := by
  rw [prasadArchimedeanPeriod, prasadArchimedeanPeriod]
  rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 n), Nat.add_sub_cancel]

/-- Strict positivity of `compactUnitaryVolume n` for all $n \in \mathbb{N}$
(`\label{thm:hl-macdonald-prasad-closed-form}`). -/
theorem compactUnitaryVolume_pos (n : ℕ) : 0 < compactUnitaryVolume n := by
  rw [compactUnitaryVolume]
  refine Finset.prod_pos fun j _ => ?_
  positivity

/-- Strict positivity of `prasadArchimedeanPeriod n` for all $n \in \mathbb{N}$
(`\label{thm:hl-macdonald-prasad-closed-form}`). -/
theorem prasadArchimedeanPeriod_pos (n : ℕ) : 0 < prasadArchimedeanPeriod n := by
  rw [prasadArchimedeanPeriod]
  refine Finset.prod_pos fun j _ => ?_
  positivity

/-- Nonvanishing of `compactUnitaryVolume n` (`\label{thm:hl-macdonald-prasad-closed-form}`). -/
theorem compactUnitaryVolume_ne_zero (n : ℕ) : compactUnitaryVolume n ≠ 0 :=
  (compactUnitaryVolume_pos n).ne'

/-- Nonvanishing of `prasadArchimedeanPeriod n` (`\label{thm:hl-macdonald-prasad-closed-form}`). -/
theorem prasadArchimedeanPeriod_ne_zero (n : ℕ) : prasadArchimedeanPeriod n ≠ 0 :=
  (prasadArchimedeanPeriod_pos n).ne'

/-- Exact power-of-$2$ normalization bridge between the Chevalley--Tamagawa / motivic period
`prasadArchimedeanPeriod n` and Macdonald's Riemannian sphere-fibration Haar volume
`compactUnitaryVolume n`: $\Omega_\infty(n) = 2^{n(n - 1)/2}\,\mathrm{vol}(\mathrm{U}(n))$
(`\label{thm:hl-macdonald-prasad-closed-form}`). -/
theorem prasadArchimedeanPeriod_eq_two_pow_mul_compactUnitaryVolume (n : ℕ) :
    prasadArchimedeanPeriod n = (2 : ℝ) ^ (n * (n - 1) / 2) * compactUnitaryVolume n := by
  rw [prasadArchimedeanPeriod, compactUnitaryVolume]
  have hterm :
      ∀ j ∈ Finset.Icc 1 n,
        (2 * Real.pi) ^ j / ((j - 1).factorial : ℝ) =
          (2 : ℝ) ^ (j - 1) * (2 * Real.pi ^ j / ((j - 1).factorial : ℝ)) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rcases j with _ | m
    · omega
    · simp only [Nat.add_sub_cancel, mul_pow, pow_succ]
      ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [sum_Icc_one_sub_one_eq]

/-- Closed-form factorization of `compactUnitaryVolume n` separating the transcendental period
`Real.pi ^ (n * (n + 1) / 2)` from the rational superfactorial prefactor
(`\label{thm:hl-macdonald-prasad-closed-form}`). -/
theorem compactUnitaryVolume_eq_closed_form (n : ℕ) :
    compactUnitaryVolume n =
      ((2 : ℝ) ^ n / ∏ j ∈ Finset.Icc 1 n, ((j - 1).factorial : ℝ)) *
        Real.pi ^ (n * (n + 1) / 2) := by
  rw [compactUnitaryVolume, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have hcard : (Finset.Icc 1 n).card = n := by simp
  rw [Finset.prod_const, hcard, Finset.prod_pow_eq_pow_sum, sum_Icc_one_eq_triangular]
  ring

/-- Closed-form factorization of `prasadArchimedeanPeriod n` separating the transcendental period
`Real.pi ^ (n * (n + 1) / 2)` from the rational superfactorial prefactor
(`\label{thm:hl-macdonald-prasad-closed-form}`). -/
theorem prasadArchimedeanPeriod_eq_closed_form (n : ℕ) :
    prasadArchimedeanPeriod n =
      ((2 : ℝ) ^ (n * (n + 1) / 2) / ∏ j ∈ Finset.Icc 1 n, ((j - 1).factorial : ℝ)) *
        Real.pi ^ (n * (n + 1) / 2) := by
  have hmul :
      ∀ j ∈ Finset.Icc 1 n,
        (2 * Real.pi) ^ j / ((j - 1).factorial : ℝ) =
          ((2 : ℝ) ^ j * Real.pi ^ j) / ((j - 1).factorial : ℝ) := by
    intro j _
    rw [mul_pow]
  rw [prasadArchimedeanPeriod, Finset.prod_congr rfl hmul, Finset.prod_div_distrib]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  rw [sum_Icc_one_eq_triangular]
  ring

/-- Strict positivity of `compactUnitaryRationalFactor n` in `ℚ`
(`\label{thm:hl-macdonald-prasad-closed-form}`). -/
theorem compactUnitaryRationalFactor_pos (n : ℕ) : 0 < compactUnitaryRationalFactor n := by
  rw [compactUnitaryRationalFactor]
  have hden : (0 : ℚ) < ∏ j ∈ Finset.Icc 1 n, ((j - 1).factorial : ℚ) :=
    Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos (j - 1))
  positivity

/-- Strict positivity of `prasadRationalFactor n` in `ℚ`
(`\label{thm:hl-macdonald-prasad-closed-form}`). -/
theorem prasadRationalFactor_pos (n : ℕ) : 0 < prasadRationalFactor n := by
  rw [prasadRationalFactor]
  have hden : (0 : ℚ) < ∏ j ∈ Finset.Icc 1 n, ((j - 1).factorial : ℚ) :=
    Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos (j - 1))
  positivity

/-- Factorization `compactUnitaryVolume n = (compactUnitaryRationalFactor n : ℝ) * π^(n(n+1)/2)`
(`\label{thm:hl-macdonald-prasad-closed-form}`). -/
theorem compactUnitaryVolume_eq_rat_mul_pi_pow (n : ℕ) :
    compactUnitaryVolume n =
      (compactUnitaryRationalFactor n : ℝ) * Real.pi ^ (n * (n + 1) / 2) := by
  rw [compactUnitaryVolume_eq_closed_form, compactUnitaryRationalFactor]
  push_cast
  rfl

/-- Factorization `prasadArchimedeanPeriod n = (prasadRationalFactor n : ℝ) * π^(n(n+1)/2)`
(`\label{thm:hl-macdonald-prasad-closed-form}`). -/
theorem prasadArchimedeanPeriod_eq_rat_mul_pi_pow (n : ℕ) :
    prasadArchimedeanPeriod n = (prasadRationalFactor n : ℝ) * Real.pi ^ (n * (n + 1) / 2) := by
  rw [prasadArchimedeanPeriod_eq_closed_form, prasadRationalFactor]
  push_cast
  rfl

/-- Explicit Haar volume $\mathrm{vol}(\mathrm{U}(1)) = 2\pi$
(`\label{thm:hl-macdonald-prasad-closed-form}`). -/
@[simp]
theorem compactUnitaryVolume_one : compactUnitaryVolume 1 = 2 * Real.pi := by
  rw [compactUnitaryVolume_succ 0, compactUnitaryVolume_zero]
  simp

/-- Explicit Haar volume $\mathrm{vol}(\mathrm{U}(2)) = 4\pi^3$
(`\label{thm:hl-macdonald-prasad-closed-form}`). -/
theorem compactUnitaryVolume_two : compactUnitaryVolume 2 = 4 * Real.pi ^ 3 := by
  rw [compactUnitaryVolume_succ 1, compactUnitaryVolume_one]
  norm_num [Nat.factorial]
  ring

/-- Explicit Haar volume $\mathrm{vol}(\mathrm{U}(3)) = 4\pi^6$
(`\label{thm:hl-macdonald-prasad-closed-form}`). -/
theorem compactUnitaryVolume_three : compactUnitaryVolume 3 = 4 * Real.pi ^ 6 := by
  rw [compactUnitaryVolume_succ 2, compactUnitaryVolume_two]
  norm_num [Nat.factorial]
  ring

/-- Explicit Haar volume $\mathrm{vol}(\mathrm{U}(4)) = \frac{4}{3}\pi^{10}$
(`\label{thm:hl-macdonald-prasad-closed-form}`). -/
theorem compactUnitaryVolume_four : compactUnitaryVolume 4 = (4 / 3 : ℝ) * Real.pi ^ 10 := by
  rw [compactUnitaryVolume_succ 3, compactUnitaryVolume_three]
  norm_num [Nat.factorial]
  ring

/-- Explicit period $\Omega_\infty(1) = 2\pi$ (`\label{thm:hl-macdonald-prasad-closed-form}`). -/
@[simp]
theorem prasadArchimedeanPeriod_one : prasadArchimedeanPeriod 1 = 2 * Real.pi := by
  rw [prasadArchimedeanPeriod_eq_two_pow_mul_compactUnitaryVolume, compactUnitaryVolume_one]
  norm_num

/-- Explicit period $\Omega_\infty(2) = 8\pi^3$ (`\label{thm:hl-macdonald-prasad-closed-form}`). -/
theorem prasadArchimedeanPeriod_two : prasadArchimedeanPeriod 2 = 8 * Real.pi ^ 3 := by
  rw [prasadArchimedeanPeriod_eq_two_pow_mul_compactUnitaryVolume, compactUnitaryVolume_two]
  norm_num
  ring

/-- Explicit period $\Omega_\infty(3) = 32\pi^6$ (`\label{thm:hl-macdonald-prasad-closed-form}`). -/
theorem prasadArchimedeanPeriod_three : prasadArchimedeanPeriod 3 = 32 * Real.pi ^ 6 := by
  rw [prasadArchimedeanPeriod_eq_two_pow_mul_compactUnitaryVolume, compactUnitaryVolume_three]
  norm_num
  ring

/-! ### Section 3: Odd-Degree Conductor Exponents and Parity Alignment -/

/-- Odd-degree half-discriminant exponent sum $S_{\mathrm{odd}}(n)$
(`\label{lem:hl-odd-index-discriminant-exponents}`). -/
def oddIndexHalfDiscSum (n : ℕ) : ℕ := ∑ j ∈ (Finset.Icc 1 n).filter Odd, (2 * j - 1)

/-- Base value `oddIndexHalfDiscSum 0 = 0` (`\label{lem:hl-odd-index-discriminant-exponents}`). -/
@[simp]
theorem oddIndexHalfDiscSum_zero : oddIndexHalfDiscSum 0 = 0 := by simp [oddIndexHalfDiscSum]

/-- Helper decomposing `(Finset.Icc 1 (k + 1)).filter P` at `k + 1`. -/
private lemma filter_Icc_succ_top (k : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (Finset.Icc 1 (k + 1)).filter P =
      if P (k + 1) then insert (k + 1) ((Finset.Icc 1 k).filter P)
      else (Finset.Icc 1 k).filter P := by
  rw [← Finset.insert_right_Ico (Nat.le_add_left 1 k), Finset.filter_insert]
  rfl

/-- Helper confirming `k + 1 ∉ (Finset.Icc 1 k).filter P`. -/
private lemma succ_not_mem_filter_Icc (k : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    k + 1 ∉ (Finset.Icc 1 k).filter P := fun hm => by
  have hle : k + 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
  omega

/-- Exact count $\lfloor(n + 1)/2\rfloor$ of odd integers in $\{1, \dots, n\}$
(`\label{lem:hl-odd-index-discriminant-exponents}`). -/
theorem card_filter_odd_Icc_one (n : ℕ) :
    ((Finset.Icc 1 n).filter Odd).card = (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [filter_Icc_succ_top]
    rcases Nat.even_or_odd (k + 1) with hev | hodd
    · have hnot : ¬ Odd (k + 1) := Nat.not_odd_iff_even.mpr hev
      simp only [hnot, ↓reduceIte, ih]
      rcases hev with ⟨m, hm⟩
      omega
    · simp only [hodd, ↓reduceIte, Finset.card_insert_of_notMem (succ_not_mem_filter_Icc k Odd), ih]
      rcases hodd with ⟨m, hm⟩
      omega

/-- Exact count $\lfloor n/2\rfloor$ of even integers in $\{1, \dots, n\}$
(`\label{lem:hl-odd-index-discriminant-exponents}`). -/
theorem card_filter_even_Icc_one (n : ℕ) :
    ((Finset.Icc 1 n).filter Even).card = n / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [filter_Icc_succ_top]
    rcases Nat.even_or_odd (k + 1) with hev | hodd
    · simp only [hev, ↓reduceIte, Finset.card_insert_of_notMem (succ_not_mem_filter_Icc k Even), ih]
      rcases hev with ⟨m, hm⟩
      omega
    · have hnot : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr hodd
      simp only [hnot, ↓reduceIte, ih]
      rcases hodd with ⟨m, hm⟩
      omega

/-- Sum of odd integers in $\{1, \dots, n\}$ equals $\lfloor(n + 1)/2\rfloor^2$
(`\label{lem:hl-odd-index-discriminant-exponents}`). -/
theorem sum_filter_odd_Icc_one (n : ℕ) :
    ∑ j ∈ (Finset.Icc 1 n).filter Odd, j = ((n + 1) / 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [filter_Icc_succ_top]
    rcases Nat.even_or_odd (k + 1) with hev | hodd
    · have hnot : ¬ Odd (k + 1) := Nat.not_odd_iff_even.mpr hev
      simp only [hnot, ↓reduceIte, ih]
      rcases hev with ⟨m, hm⟩
      have hdiv : (k + 1 + 1) / 2 = (k + 1) / 2 := by omega
      rw [hdiv]
    · simp only [hodd, ↓reduceIte, Finset.sum_insert (succ_not_mem_filter_Icc k Odd), ih]
      rcases hodd with ⟨m, hm⟩
      have hdiv1 : (k + 1) / 2 = m := by omega
      have hdiv2 : (k + 1 + 1) / 2 = m + 1 := by omega
      rw [hdiv1, hdiv2, hm]
      ring

/-- Closed-form evaluation $\sum_{1 \le j \le n,\, j\text{ odd}} (2j - 1) = m(2m - 1)$ where
$m = \lfloor(n + 1)/2\rfloor$ (`\label{lem:hl-odd-index-discriminant-exponents}`). -/
theorem oddIndexHalfDiscSum_eq (n : ℕ) :
    ∑ j ∈ (Finset.Icc 1 n).filter Odd, (2 * j - 1) =
      ((n + 1) / 2) * (2 * ((n + 1) / 2) - 1) := by
  set s := (Finset.Icc 1 n).filter Odd
  have hpoint : ∀ j ∈ s, (2 * j - 1) + 1 = 2 * j := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
    omega
  have hcard : s.card = ∑ _ ∈ s, 1 := by simp
  have hsum : (∑ j ∈ s, (2 * j - 1)) + s.card = 2 * ∑ j ∈ s, j := by
    rw [hcard, ← Finset.sum_add_distrib, Finset.sum_congr rfl hpoint, ← Finset.mul_sum]
  rw [card_filter_odd_Icc_one, sum_filter_odd_Icc_one] at hsum
  rcases m_eq : (n + 1) / 2 with _ | r
  · rw [m_eq] at hsum
    omega
  · rw [m_eq] at hsum
    have hs : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
    have hquad : 2 * (r + 1) ^ 2 = (r + 1) * (2 * r + 1) + (r + 1) := by ring
    rw [hs]
    omega

/-- Unfolded alias of `oddIndexHalfDiscSum_eq` on `oddIndexHalfDiscSum`
(`\label{lem:hl-odd-index-discriminant-exponents}`). -/
theorem oddIndexHalfDiscSum_eq_closed_form (n : ℕ) :
    oddIndexHalfDiscSum n = ((n + 1) / 2) * (2 * ((n + 1) / 2) - 1) :=
  oddIndexHalfDiscSum_eq n

/-- Additive parity decomposition relating the odd-degree conductor exponent sum to the triangular
motive weight sum $n(n + 1)/2$: their sum with `if Even n then n else 0` equals $n(n + 1)/2$
(`\label{lem:hl-odd-index-discriminant-exponents}`). -/
theorem oddIndexHalfDiscSum_add_eq_triang (n : ℕ) :
    (∑ j ∈ (Finset.Icc 1 n).filter Odd, (2 * j - 1)) + (if Even n then n else 0) =
      n * (n + 1) / 2 := by
  rw [oddIndexHalfDiscSum_eq]
  rcases Nat.even_or_odd n with hev | hodd
  · simp only [hev, ↓reduceIte]
    rcases hev with ⟨m, rfl⟩
    have hm1 : (m + m + 1) / 2 = m := by omega
    have htri : (m + m) * (m + m + 1) / 2 = m * (2 * m + 1) := by
      have hprod : (m + m) * (m + m + 1) = 2 * (m * (2 * m + 1)) := by ring
      rw [hprod, Nat.mul_div_right _ (by decide : 0 < 2)]
    rw [hm1, htri]
    rcases m with _ | r
    · simp
    · have hs : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
      rw [hs]
      ring
  · have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
    simp only [hnot, ↓reduceIte, add_zero]
    rcases hodd with ⟨m, rfl⟩
    have hm1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have htri : (2 * m + 1) * (2 * m + 1 + 1) / 2 = (m + 1) * (2 * m + 1) := by
      have hprod : (2 * m + 1) * (2 * m + 1 + 1) = 2 * ((m + 1) * (2 * m + 1)) := by ring
      rw [hprod, Nat.mul_div_right _ (by decide : 0 < 2)]
    have hs : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hm1, htri, hs]

/-- Upper bound `∑_{j ≤ n, j odd} (2j - 1) ≤ n * (n + 1) / 2` for every $n \in \mathbb{N}$
(`\label{lem:hl-odd-index-discriminant-exponents}`). -/
theorem oddIndexHalfDiscSum_le_triang (n : ℕ) :
    ∑ j ∈ (Finset.Icc 1 n).filter Odd, (2 * j - 1) ≤ n * (n + 1) / 2 := by
  have h := oddIndexHalfDiscSum_add_eq_triang n
  omega

/-- Exact difference between the triangular unitary weight sum $n(n + 1)/2$ and the odd-degree
conductor exponent sum: $n$ when $n$ is even, and $0$ when $n$ is odd
(`\label{lem:hl-odd-index-discriminant-exponents}`). -/
theorem triang_sub_oddIndexHalfDiscSum_eq (n : ℕ) :
    n * (n + 1) / 2 - ∑ j ∈ (Finset.Icc 1 n).filter Odd, (2 * j - 1) =
      if Even n then n else 0 := by
  have h := oddIndexHalfDiscSum_add_eq_triang n
  omega

/-- Parity alignment: for every $n \in \mathbb{N}$, the triangular exponent $n(n + 1)/2$ is even if
and only if `oddIndexHalfDiscSum n` is even (`\label{lem:hl-odd-index-discriminant-exponents}`). -/
theorem even_triang_iff_even_oddIndexHalfDiscSum (n : ℕ) :
    Even (n * (n + 1) / 2) ↔ Even (oddIndexHalfDiscSum n) := by
  rw [oddIndexHalfDiscSum, ← oddIndexHalfDiscSum_add_eq_triang n]
  have hev_ite : Even (if Even n then n else 0) := by
    by_cases hn : Even n
    · simp [hn]
    · simp [hn]
  simp [Nat.even_add, hev_ite]

/-! ### Section 4: Quadratic Discriminant Radical Factorization -/

/-- For every $D \in \mathbb{N}$ and $j \ge 1$, the odd-character Gauss-sum conductor factor
$D^{j - 1}\sqrt{D}$ equals $(\sqrt{D})^{2j - 1}$
(`\label{prop:hl-quadratic-radical-product-identity}`). -/
theorem pow_pred_mul_sqrt_eq_sqrt_pow (D : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (D : ℝ) ^ (j - 1) * Real.sqrt D = (Real.sqrt D) ^ (2 * j - 1) := by
  have hsq : (Real.sqrt D) ^ 2 = (D : ℝ) := Real.sq_sqrt (Nat.cast_nonneg D)
  have hexp : 2 * (j - 1) + 1 = 2 * j - 1 := by omega
  rw [← hexp, pow_succ, pow_mul, hsq]

/-- Product of $D^{j - 1}\sqrt{D}$ over all odd degrees $1 \le j \le n$ equals
$(\sqrt{D})^{m(2m - 1)}$ where $m = \lfloor(n + 1)/2\rfloor$
(`\label{prop:hl-quadratic-radical-product-identity}`). -/
theorem odd_disc_radical_prod_eq_sqrt_pow (D n : ℕ) :
    ∏ j ∈ (Finset.Icc 1 n).filter Odd, ((D : ℝ) ^ (j - 1) * Real.sqrt D) =
      (Real.sqrt D) ^ (((n + 1) / 2) * (2 * ((n + 1) / 2) - 1)) := by
  have hcongr :
      ∀ j ∈ (Finset.Icc 1 n).filter Odd,
        (D : ℝ) ^ (j - 1) * Real.sqrt D = (Real.sqrt D) ^ (2 * j - 1) := by
    intro j hj
    exact pow_pred_mul_sqrt_eq_sqrt_pow D (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
  rw [Finset.prod_congr rfl hcongr, Finset.prod_pow_eq_pow_sum, oddIndexHalfDiscSum_eq]

/-- Multiplying the odd-degree conductor radical product by `if Even n then D ^ (n / 2) else 1`
recovers Prasad's uniform discriminant factor $(\sqrt{D})^{n(n + 1)/2}$ identically for all
$D, n \in \mathbb{N}$ (`\label{prop:hl-quadratic-radical-product-identity}`). -/
theorem odd_disc_radical_prod_mul_even_factor (D n : ℕ) :
    (∏ j ∈ (Finset.Icc 1 n).filter Odd, ((D : ℝ) ^ (j - 1) * Real.sqrt D)) *
        (if Even n then (D : ℝ) ^ (n / 2) else 1) =
      (Real.sqrt D) ^ (n * (n + 1) / 2) := by
  have hcongr :
      ∀ j ∈ (Finset.Icc 1 n).filter Odd,
        (D : ℝ) ^ (j - 1) * Real.sqrt D = (Real.sqrt D) ^ (2 * j - 1) := by
    intro j hj
    exact pow_pred_mul_sqrt_eq_sqrt_pow D (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
  have hite :
      (if Even n then (D : ℝ) ^ (n / 2) else 1) =
        (Real.sqrt D) ^ (if Even n then n else 0) := by
    by_cases hn : Even n
    · simp only [hn, ↓reduceIte]
      rcases hn with ⟨m, rfl⟩
      have hdiv : (m + m) / 2 = m := by omega
      have htwo : m + m = 2 * m := by omega
      rw [hdiv, htwo, pow_mul, Real.sq_sqrt (Nat.cast_nonneg D)]
    · simp [hn]
  rw [Finset.prod_congr rfl hcongr, Finset.prod_pow_eq_pow_sum, hite, ← pow_add]
  rw [oddIndexHalfDiscSum_add_eq_triang]

/-- Quotient of $(\sqrt{D})^{n(n + 1)/2}$ by the odd-degree radical product for $1 \le D$
(`\label{prop:hl-quadratic-radical-product-identity}`). -/
theorem sqrt_pow_triang_div_odd_disc_radical_prod {D : ℕ} (hD : 1 ≤ D) (n : ℕ) :
    (Real.sqrt D) ^ (n * (n + 1) / 2) /
        (∏ j ∈ (Finset.Icc 1 n).filter Odd, ((D : ℝ) ^ (j - 1) * Real.sqrt D)) =
      if Even n then (D : ℝ) ^ (n / 2) else 1 := by
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hprod_pos : 0 < ∏ j ∈ (Finset.Icc 1 n).filter Odd, ((D : ℝ) ^ (j - 1) * Real.sqrt D) := by
    refine Finset.prod_pos fun j _ => ?_
    positivity
  rw [← odd_disc_radical_prod_mul_even_factor D n]
  exact mul_div_cancel_left₀ _ hprod_pos.ne'

/-! ### Section 5: Archimedean L-Factor Shape and Simultaneous Period-Radical Cancellation -/

/-- Functional-equation shape of the $j$-th Artin--Dirichlet factor $L(j, \chi_E^j)$
(`\label{def:hl-archimedean-l-factor-shape}`). -/
noncomputable def archimedeanLFactor (D : ℕ) (q : ℚ) (j : ℕ) : ℝ :=
  ((2 * Real.pi) ^ j / ((j - 1).factorial : ℝ)) *
    (if Even j then 1 else ((D : ℝ) ^ (j - 1) * Real.sqrt D)⁻¹) * (q : ℝ)

/-- Simplification of `archimedeanLFactor D q j` at even weights $j$
(`\label{def:hl-archimedean-l-factor-shape}`). -/
theorem archimedeanLFactor_of_even (D : ℕ) (q : ℚ) {j : ℕ} (hj : Even j) :
    archimedeanLFactor D q j = ((2 * Real.pi) ^ j / ((j - 1).factorial : ℝ)) * (q : ℝ) := by
  simp [archimedeanLFactor, hj]

/-- Simplification of `archimedeanLFactor D q j` at odd weights $j$
(`\label{def:hl-archimedean-l-factor-shape}`). -/
theorem archimedeanLFactor_of_odd (D : ℕ) (q : ℚ) {j : ℕ} (hj : Odd j) :
    archimedeanLFactor D q j =
      ((2 * Real.pi) ^ j / ((j - 1).factorial : ℝ)) *
        ((D : ℝ) ^ (j - 1) * Real.sqrt D)⁻¹ * (q : ℝ) := by
  have hnot : ¬ Even j := Nat.not_even_iff_odd.mpr hj
  simp [archimedeanLFactor, hnot]

/-- Product decomposition of `archimedeanLFactor D (q j) j` across $1 \le j \le n$ into
`prasadArchimedeanPeriod n`, the inverse odd-degree conductor radical product, and the rational
Euler--Bernoulli--Hurwitz product $\prod_{j=1}^n q_j$
(`\label{def:hl-archimedean-l-factor-shape}`). -/
theorem prod_archimedeanLFactor_eq (D n : ℕ) (q : ℕ → ℚ) :
    ∏ j ∈ Finset.Icc 1 n, archimedeanLFactor D (q j) j =
      prasadArchimedeanPeriod n *
        (∏ j ∈ (Finset.Icc 1 n).filter Odd, ((D : ℝ) ^ (j - 1) * Real.sqrt D))⁻¹ *
        ((∏ j ∈ Finset.Icc 1 n, q j : ℚ) : ℝ) := by
  simp only [archimedeanLFactor]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← prasadArchimedeanPeriod]
  have hrad :
      (∏ j ∈ Finset.Icc 1 n,
          (if Even j then (1 : ℝ) else ((D : ℝ) ^ (j - 1) * Real.sqrt D)⁻¹)) =
        (∏ j ∈ (Finset.Icc 1 n).filter Odd, ((D : ℝ) ^ (j - 1) * Real.sqrt D))⁻¹ := by
    have hite :
        ∀ j : ℕ,
          (if Even j then (1 : ℝ) else ((D : ℝ) ^ (j - 1) * Real.sqrt D)⁻¹) =
            if Odd j then ((D : ℝ) ^ (j - 1) * Real.sqrt D)⁻¹ else 1 := by
      intro j
      rcases Nat.even_or_odd j with hev | hodd
      · have hno : ¬ Odd j := Nat.not_odd_iff_even.mpr hev
        simp [hev, hno]
      · have hne : ¬ Even j := Nat.not_even_iff_odd.mpr hodd
        simp [hodd, hne]
    simp_rw [hite]
    rw [← Finset.prod_filter, Finset.prod_inv_distrib]
  rw [hrad]
  push_cast
  rfl

/-- Exact simultaneous cancellation of $\pi^{n(n + 1)/2}$ and all odd-degree conductor radicals
$D^{j - 1}\sqrt{D}$, leaving the pure rational product $\prod_{j=1}^n q_j \in \mathbb{Q}$
(`\label{thm:hl-archimedean-pi-and-sqrt-disc-cancellation}`). -/
theorem archimedean_pi_and_sqrt_disc_cancellation_odd_prod {D : ℕ} (hD : 1 ≤ D) (n : ℕ)
    (q : ℕ → ℚ) (L : ℕ → ℝ)
    (hL : ∀ j ∈ Finset.Icc 1 n,
      L j = ((2 * Real.pi) ^ j / ((j - 1).factorial : ℝ)) *
        (if Even j then 1 else ((D : ℝ) ^ (j - 1) * Real.sqrt D)⁻¹) * (q j : ℝ)) :
    (∏ j ∈ Finset.Icc 1 n, L j) *
        (∏ j ∈ (Finset.Icc 1 n).filter Odd, ((D : ℝ) ^ (j - 1) * Real.sqrt D)) /
        prasadArchimedeanPeriod n =
      ((∏ j ∈ Finset.Icc 1 n, q j : ℚ) : ℝ) := by
  have hcongr : ∏ j ∈ Finset.Icc 1 n, L j = ∏ j ∈ Finset.Icc 1 n, archimedeanLFactor D (q j) j :=
    Finset.prod_congr rfl hL
  rw [hcongr, prod_archimedeanLFactor_eq]
  set P : ℝ := ∏ j ∈ (Finset.Icc 1 n).filter Odd, ((D : ℝ) ^ (j - 1) * Real.sqrt D)
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hrad_ne : P ≠ 0 := by
    refine (Finset.prod_pos fun j _ => ?_).ne'
    positivity
  have hper_ne : prasadArchimedeanPeriod n ≠ 0 := prasadArchimedeanPeriod_ne_zero n
  field_simp [hrad_ne, hper_ne]

/-- **Main Archimedean Period and Discriminant Radical Cancellation Theorem**
(`\label{thm:hl-archimedean-pi-and-sqrt-disc-cancellation}`). -/
theorem archimedean_pi_and_sqrt_disc_cancellation {D : ℕ} (hD : 1 ≤ D) (n : ℕ)
    (q : ℕ → ℚ) (L : ℕ → ℝ)
    (hL : ∀ j ∈ Finset.Icc 1 n,
      L j = ((2 * Real.pi) ^ j / ((j - 1).factorial : ℝ)) *
        (if Even j then 1 else ((D : ℝ) ^ (j - 1) * Real.sqrt D)⁻¹) * (q j : ℝ)) :
    (∏ j ∈ Finset.Icc 1 n, L j) * (Real.sqrt D) ^ (n * (n + 1) / 2) /
        prasadArchimedeanPeriod n =
      (((if Even n then (D : ℚ) ^ (n / 2) else 1) * ∏ j ∈ Finset.Icc 1 n, q j : ℚ) : ℝ) := by
  rw [← odd_disc_radical_prod_mul_even_factor D n]
  have hrearr :
      (∏ j ∈ Finset.Icc 1 n, L j) *
          ((∏ j ∈ (Finset.Icc 1 n).filter Odd, ((D : ℝ) ^ (j - 1) * Real.sqrt D)) *
            (if Even n then (D : ℝ) ^ (n / 2) else 1)) / prasadArchimedeanPeriod n =
        ((∏ j ∈ Finset.Icc 1 n, L j) *
            (∏ j ∈ (Finset.Icc 1 n).filter Odd, ((D : ℝ) ^ (j - 1) * Real.sqrt D)) /
            prasadArchimedeanPeriod n) * (if Even n then (D : ℝ) ^ (n / 2) else 1) := by ring
  rw [hrearr, archimedean_pi_and_sqrt_disc_cancellation_odd_prod hD n q L hL]
  have hcast : (if Even n then (D : ℝ) ^ (n / 2) else 1) =
      ((if Even n then (D : ℚ) ^ (n / 2) else 1 : ℚ) : ℝ) := by
    by_cases hn : Even n
    · simp [hn]
    · simp [hn]
  rw [hcast]
  push_cast
  ring

/-- Canonical Riemannian Haar volume counterpart of `archimedean_pi_and_sqrt_disc_cancellation`
(`\label{thm:hl-archimedean-pi-and-sqrt-disc-cancellation}`). -/
theorem archimedean_cancellation_compactUnitaryVolume {D : ℕ} (hD : 1 ≤ D) (n : ℕ)
    (q : ℕ → ℚ) (L : ℕ → ℝ)
    (hL : ∀ j ∈ Finset.Icc 1 n,
      L j = ((2 * Real.pi) ^ j / ((j - 1).factorial : ℝ)) *
        (if Even j then 1 else ((D : ℝ) ^ (j - 1) * Real.sqrt D)⁻¹) * (q j : ℝ)) :
    (∏ j ∈ Finset.Icc 1 n, L j) * (Real.sqrt D) ^ (n * (n + 1) / 2) / compactUnitaryVolume n =
      (((2 : ℚ) ^ (n * (n - 1) / 2) * (if Even n then (D : ℚ) ^ (n / 2) else 1) *
          ∏ j ∈ Finset.Icc 1 n, q j : ℚ) : ℝ) := by
  have hvol_ne : compactUnitaryVolume n ≠ 0 := compactUnitaryVolume_ne_zero n
  have htwo_ne : ((2 : ℝ) ^ (n * (n - 1) / 2)) ≠ 0 := by positivity
  have hrel :
      (∏ j ∈ Finset.Icc 1 n, L j) * (Real.sqrt D) ^ (n * (n + 1) / 2) / compactUnitaryVolume n =
        (2 : ℝ) ^ (n * (n - 1) / 2) *
          ((∏ j ∈ Finset.Icc 1 n, L j) * (Real.sqrt D) ^ (n * (n + 1) / 2) /
            prasadArchimedeanPeriod n) := by
    rw [prasadArchimedeanPeriod_eq_two_pow_mul_compactUnitaryVolume]
    field_simp [hvol_ne, htwo_ne]
  rw [hrel, archimedean_pi_and_sqrt_disc_cancellation hD n q L hL]
  push_cast
  ring

/-- Strict positivity of the rationalized Archimedean-normalized product whenever $1 \le D$ and
each rational factor $q_j$ is strictly positive
(`\label{thm:hl-archimedean-pi-and-sqrt-disc-cancellation}`). -/
theorem archimedean_cancellation_pos {D : ℕ} (hD : 1 ≤ D) (n : ℕ)
    (q : ℕ → ℚ) (hq : ∀ j ∈ Finset.Icc 1 n, 0 < q j) :
    0 < (if Even n then (D : ℚ) ^ (n / 2) else 1) * ∏ j ∈ Finset.Icc 1 n, q j := by
  have h1 : (0 : ℚ) < if Even n then (D : ℚ) ^ (n / 2) else 1 := by
    by_cases hn : Even n
    · simp only [hn, ↓reduceIte]
      have hDq : (0 : ℚ) < D := Nat.cast_pos.mpr hD
      positivity
    · simp [hn]
  exact mul_pos h1 (Finset.prod_pos hq)

/-! ### Section 6: Exponent-Mismatch Sharpness and Non-Square Discriminant Irrationality -/

/-- Uniqueness of the $\pi$-exponent $n(n + 1)/2$: replacing $\Omega_\infty(n)$ by the perturbed
period `prasadRationalFactor n * π ^ e` yields a unit quotient if and only if $e = n(n + 1)/2$
(`\label{thm:hl-exponent-mismatch-irrationality-dichotomy}`). -/
theorem pi_pow_period_ratio_eq_one_iff (n e : ℕ) :
    prasadArchimedeanPeriod n / ((prasadRationalFactor n : ℝ) * Real.pi ^ e) = 1 ↔
      e = n * (n + 1) / 2 := by
  have hrat_pos : (0 : ℝ) < (prasadRationalFactor n : ℝ) := by
    exact_mod_cast prasadRationalFactor_pos n
  have hpi1 : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  have hden_ne : (prasadRationalFactor n : ℝ) * Real.pi ^ e ≠ 0 := by positivity
  rw [prasadArchimedeanPeriod_eq_rat_mul_pi_pow, div_eq_one_iff_eq hden_ne]
  rw [mul_right_inj' hrat_pos.ne']
  constructor
  · intro hpow
    exact (pow_right_injective₀ Real.pi_pos hpi1.ne' hpow).symm
  · intro he
    rw [he]

/-- For any non-square natural number $D$ ($\neg \mathrm{IsSquare}\,D$), the power $(\sqrt{D})^e$
is irrational if and only if $e$ is odd
(`\label{thm:hl-exponent-mismatch-irrationality-dichotomy}`). -/
theorem irrational_sqrt_pow_iff_odd_of_not_isSquare {D : ℕ} (hD : ¬ IsSquare D) (e : ℕ) :
    Irrational ((Real.sqrt D) ^ e) ↔ Odd e := by
  have hsqrt : Irrational (Real.sqrt D) := irrational_sqrt_natCast_iff.mpr hD
  have hD0 : D ≠ 0 := by
    intro h0
    subst h0
    exact hD ⟨0, by ring⟩
  rcases Nat.even_or_odd e with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · constructor
    · intro hirr
      exfalso
      have heq : (Real.sqrt D) ^ (k + k) = (((D : ℚ) ^ k : ℚ) : ℝ) := by
        have hkk : k + k = 2 * k := by omega
        rw [hkk, pow_mul, Real.sq_sqrt (Nat.cast_nonneg D)]
        push_cast
        rfl
      exact hirr.ne_rat ((D : ℚ) ^ k) heq
    · intro hodd
      rcases hodd with ⟨m, hm⟩
      omega
  · constructor
    · intro _
      exact ⟨k, rfl⟩
    · intro _
      have heq : (Real.sqrt D) ^ (2 * k + 1) = (((D : ℚ) ^ k : ℚ) : ℝ) * Real.sqrt D := by
        rw [pow_succ, pow_mul, Real.sq_sqrt (Nat.cast_nonneg D)]
        push_cast
        rfl
      rw [heq, irrational_ratCast_mul_iff]
      exact ⟨pow_ne_zero k (Nat.cast_ne_zero.mpr hD0), hsqrt⟩

/-- Helper lemma: any non-square natural number $D$ satisfies $1 \le D$. -/
private lemma one_le_of_not_isSquare {D : ℕ} (hD : ¬ IsSquare D) : 1 ≤ D := by
  rcases Nat.eq_zero_or_pos D with rfl | hpos
  · exfalso
    exact hD ⟨0, by ring⟩
  · exact hpos

/-- Helper parity lemma: for $b \le a$, $a - b$ is odd iff $a$ and $b$ have opposite parity. -/
private lemma odd_sub_iff_not_even_iff {a b : ℕ} (h : b ≤ a) :
    Odd (a - b) ↔ ¬ (Even a ↔ Even b) := by
  have hadd : (a - b) + b = a := Nat.sub_add_cancel h
  rw [← Nat.not_even_iff_odd]
  have hev : Even ((a - b) + b) ↔ (Even (a - b) ↔ Even b) := Nat.even_add
  rw [hadd] at hev
  tauto

/-- **Non-Square Discriminant Irrationality Dichotomy**: when $D \in \mathbb{N}$ is not a perfect
square and every rational factor $q_j$ ($1 \le j \le n$) is nonzero, scaling $\prod_{j=1}^n L_j /
\Omega_\infty(n)$ by $(\sqrt{D})^e$ produces an irrational real number if and only if $e$ and
$n(n + 1)/2$ have opposite parity
(`\label{thm:hl-exponent-mismatch-irrationality-dichotomy}`). -/
theorem irrational_scaled_mass_iff_parity_mismatch {D : ℕ} (hD : ¬ IsSquare D) (n e : ℕ)
    (q : ℕ → ℚ) (hq : ∀ j ∈ Finset.Icc 1 n, q j ≠ 0) (L : ℕ → ℝ)
    (hL : ∀ j ∈ Finset.Icc 1 n,
      L j = ((2 * Real.pi) ^ j / ((j - 1).factorial : ℝ)) *
        (if Even j then 1 else ((D : ℝ) ^ (j - 1) * Real.sqrt D)⁻¹) * (q j : ℝ)) :
    Irrational ((∏ j ∈ Finset.Icc 1 n, L j) * (Real.sqrt D) ^ e / prasadArchimedeanPeriod n) ↔
      ¬ (Even e ↔ Even (n * (n + 1) / 2)) := by
  have hD1 : 1 ≤ D := one_le_of_not_isSquare hD
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD1
  have hsqrt_ne : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
  set t := n * (n + 1) / 2
  set R : ℚ := (if Even n then (D : ℚ) ^ (n / 2) else 1) * ∏ j ∈ Finset.Icc 1 n, q j
  have hR_ne : R ≠ 0 := by
    have h1 : (if Even n then (D : ℚ) ^ (n / 2) else 1 : ℚ) ≠ 0 := by
      by_cases hn : Even n
      · simp only [hn, ↓reduceIte]
        exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hD1))
      · simp [hn]
    exact mul_ne_zero h1 (Finset.prod_ne_zero_iff.mpr hq)
  have hbase := archimedean_pi_and_sqrt_disc_cancellation hD1 n q L hL
  have hpow_ne : (Real.sqrt D) ^ t ≠ 0 := pow_ne_zero t hsqrt_ne
  have hrewrite :
      (∏ j ∈ Finset.Icc 1 n, L j) * (Real.sqrt D) ^ e / prasadArchimedeanPeriod n =
        ((R : ℝ) * (Real.sqrt D) ^ e) / (Real.sqrt D) ^ t := by
    calc
      (∏ j ∈ Finset.Icc 1 n, L j) * (Real.sqrt D) ^ e / prasadArchimedeanPeriod n
          = (((∏ j ∈ Finset.Icc 1 n, L j) * (Real.sqrt D) ^ t / prasadArchimedeanPeriod n) *
              (Real.sqrt D) ^ e) / (Real.sqrt D) ^ t := by
            field_simp [hpow_ne, prasadArchimedeanPeriod_ne_zero n]
      _ = ((R : ℝ) * (Real.sqrt D) ^ e) / (Real.sqrt D) ^ t := by
            rw [hbase]
  rw [hrewrite]
  rcases le_or_gt t e with hle | hgt
  · have hsub : e = (e - t) + t := (Nat.sub_add_cancel hle).symm
    have hquot :
        ((R : ℝ) * (Real.sqrt D) ^ e) / (Real.sqrt D) ^ t =
          (R : ℝ) * (Real.sqrt D) ^ (e - t) := by
      nth_rw 1 [hsub]
      rw [pow_add]
      field_simp [hpow_ne]
    rw [hquot, irrational_ratCast_mul_iff, and_iff_right hR_ne]
    rw [irrational_sqrt_pow_iff_odd_of_not_isSquare hD, odd_sub_iff_not_even_iff hle]
  · have hle : e ≤ t := hgt.le
    have hsub : t = (t - e) + e := (Nat.sub_add_cancel hle).symm
    have hpow_e : (Real.sqrt D) ^ e ≠ 0 := pow_ne_zero e hsqrt_ne
    have hquot :
        ((R : ℝ) * (Real.sqrt D) ^ e) / (Real.sqrt D) ^ t =
          (R : ℝ) / (Real.sqrt D) ^ (t - e) := by
      nth_rw 1 [hsub]
      rw [pow_add]
      field_simp [hpow_e, pow_ne_zero (t - e) hsqrt_ne]
    rw [hquot, irrational_ratCast_div_iff, and_iff_right hR_ne]
    rw [irrational_sqrt_pow_iff_odd_of_not_isSquare hD, odd_sub_iff_not_even_iff hle]
    tauto

/-- Non-equality to any `r : ℚ` under parity mismatch
(`\label{thm:hl-exponent-mismatch-irrationality-dichotomy}`). -/
theorem scaled_mass_ne_rat_of_parity_mismatch {D : ℕ} (hD : ¬ IsSquare D) (n e : ℕ)
    (hpar : ¬ (Even e ↔ Even (n * (n + 1) / 2)))
    (q : ℕ → ℚ) (hq : ∀ j ∈ Finset.Icc 1 n, q j ≠ 0) (L : ℕ → ℝ)
    (hL : ∀ j ∈ Finset.Icc 1 n,
      L j = ((2 * Real.pi) ^ j / ((j - 1).factorial : ℝ)) *
        (if Even j then 1 else ((D : ℝ) ^ (j - 1) * Real.sqrt D)⁻¹) * (q j : ℝ)) (r : ℚ) :
    (∏ j ∈ Finset.Icc 1 n, L j) * (Real.sqrt D) ^ e / prasadArchimedeanPeriod n ≠ (r : ℝ) :=
  ((irrational_scaled_mass_iff_parity_mismatch hD n e q hq L hL).mpr hpar).ne_rat r

/-- **Single-$\sqrt{D}$ Omission Irrationality** for non-square $D$ and rank $n \ge 1$
(`\label{cor:hl-single-sqrt-omission-and-eisenstein-witness}`). -/
theorem irrational_of_omit_single_sqrt_disc {D : ℕ} (hD : ¬ IsSquare D) {n : ℕ} (hn : 1 ≤ n)
    (q : ℕ → ℚ) (hq : ∀ j ∈ Finset.Icc 1 n, q j ≠ 0) (L : ℕ → ℝ)
    (hL : ∀ j ∈ Finset.Icc 1 n,
      L j = ((2 * Real.pi) ^ j / ((j - 1).factorial : ℝ)) *
        (if Even j then 1 else ((D : ℝ) ^ (j - 1) * Real.sqrt D)⁻¹) * (q j : ℝ)) :
    Irrational ((∏ j ∈ Finset.Icc 1 n, L j) * (Real.sqrt D) ^ (n * (n + 1) / 2 - 1) /
      prasadArchimedeanPeriod n) := by
  rw [irrational_scaled_mass_iff_parity_mismatch hD n (n * (n + 1) / 2 - 1) q hq L hL]
  have h2 : 2 ≤ n * (n + 1) := by nlinarith
  have hodd : Odd ((n * (n + 1) / 2) - (n * (n + 1) / 2 - 1)) := ⟨0, by omega⟩
  have hmismatch := (odd_sub_iff_not_even_iff (Nat.sub_le (n * (n + 1) / 2) 1)).mp hodd
  rwa [iff_comm] at hmismatch

/-- Irrationality under an extra $\sqrt{D}$ factor
(`\label{cor:hl-single-sqrt-omission-and-eisenstein-witness}`). -/
theorem irrational_of_extra_single_sqrt_disc {D : ℕ} (hD : ¬ IsSquare D) (n : ℕ)
    (q : ℕ → ℚ) (hq : ∀ j ∈ Finset.Icc 1 n, q j ≠ 0) (L : ℕ → ℝ)
    (hL : ∀ j ∈ Finset.Icc 1 n,
      L j = ((2 * Real.pi) ^ j / ((j - 1).factorial : ℝ)) *
        (if Even j then 1 else ((D : ℝ) ^ (j - 1) * Real.sqrt D)⁻¹) * (q j : ℝ)) :
    Irrational ((∏ j ∈ Finset.Icc 1 n, L j) * (Real.sqrt D) ^ (n * (n + 1) / 2 + 1) /
      prasadArchimedeanPeriod n) := by
  rw [irrational_scaled_mass_iff_parity_mismatch hD n (n * (n + 1) / 2 + 1) q hq L hL]
  have hodd : Odd ((n * (n + 1) / 2 + 1) - (n * (n + 1) / 2)) := ⟨0, by omega⟩
  exact (odd_sub_iff_not_even_iff (Nat.le_succ _)).mp hodd

/-- Unscaled ($e = 0$) irrationality iff $n(n + 1)/2$ is odd
(`\label{cor:hl-single-sqrt-omission-and-eisenstein-witness}`). -/
theorem irrational_unscaled_iff_odd_triang {D : ℕ} (hD : ¬ IsSquare D) (n : ℕ)
    (q : ℕ → ℚ) (hq : ∀ j ∈ Finset.Icc 1 n, q j ≠ 0) (L : ℕ → ℝ)
    (hL : ∀ j ∈ Finset.Icc 1 n,
      L j = ((2 * Real.pi) ^ j / ((j - 1).factorial : ℝ)) *
        (if Even j then 1 else ((D : ℝ) ^ (j - 1) * Real.sqrt D)⁻¹) * (q j : ℝ)) :
    Irrational ((∏ j ∈ Finset.Icc 1 n, L j) / prasadArchimedeanPeriod n) ↔
      Odd (n * (n + 1) / 2) := by
  have hmul1 : (∏ j ∈ Finset.Icc 1 n, L j) / prasadArchimedeanPeriod n =
      (∏ j ∈ Finset.Icc 1 n, L j) * (Real.sqrt D) ^ 0 / prasadArchimedeanPeriod n := by simp
  rw [hmul1, irrational_scaled_mass_iff_parity_mismatch hD n 0 q hq L hL]
  simp [Nat.not_even_iff_odd]

/-- The Eisenstein discriminant $D = 3$ is not a square
(`\label{cor:hl-single-sqrt-omission-and-eisenstein-witness}`). -/
theorem not_isSquare_three : ¬ IsSquare (3 : ℕ) := by
  rintro ⟨k, hk⟩
  have hk2 : k < 2 := by nlinarith
  rcases k with _ | _ | m
  · omega
  · omega
  · omega

/-- Concrete Eisenstein witness ($D = 3$) for single-$\sqrt{3}$ omission irrationality
(`\label{cor:hl-single-sqrt-omission-and-eisenstein-witness}`). -/
theorem irrational_eisenstein_omit_single_sqrt {n : ℕ} (hn : 1 ≤ n)
    (q : ℕ → ℚ) (hq : ∀ j ∈ Finset.Icc 1 n, q j ≠ 0) :
    Irrational ((∏ j ∈ Finset.Icc 1 n, archimedeanLFactor 3 (q j) j) *
        (Real.sqrt 3) ^ (n * (n + 1) / 2 - 1) / prasadArchimedeanPeriod n) :=
  irrational_of_omit_single_sqrt_disc not_isSquare_three hn q hq
    (fun j => archimedeanLFactor 3 (q j) j) (fun _ _ => rfl)

end NumberTheory.HermitianLattices
