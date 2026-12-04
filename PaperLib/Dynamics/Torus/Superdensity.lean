module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable

import PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable
import PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Lagrange

/-!
# Khinchin's Superdensity Theorem on the Circle and the Unit Torus

This module develops time-quantitative superdensity for one-dimensional circle rotations and
unit-speed linear geodesics on the two-dimensional unit flat torus $[0, 1]^2 / \mathbb{Z}^2$,
culminating in Khinchin's superdensity characterization theorem:

- One-dimensional superdense rotations `Dynamics.IsSuperdenseRotation` on $\mathbb{R} / \mathbb{Z}$
  measured via `Real.distInt`, asserting a uniform linear time horizon $C_0 n$ for $1 / n$-density
  of $\{m \alpha \bmod 1 : 1 \le m \le C_0 n\}$ at every scale $n \ge 1$.
- Unit-speed linear geodesics `Dynamics.unitTorusGeodesic` of slope $\alpha \in \mathbb{R}$ from
  arbitrary base points $p_0 \in \mathbb{R}^2$, Euclidean $L^2$ toroidal distance
  `Dynamics.unitTorusDist`, superdense curves `Dynamics.IsSuperdenseUnitTorusCurve`, and superdense
  geodesics `Dynamics.IsSuperdenseUnitTorusGeodesic`.
- **Khinchin's Superdensity Theorem**: for every base point $p_0 \in \mathbb{R}^2$ and every slope
  $\alpha \in \mathbb{R}$, superdensity of the unit-torus geodesic from $p_0$ of slope $\alpha$,
  superdensity of the 1D rotation by $\alpha$, and bad approximability
  (`TauCeti.BadlyApproximable α`) are pairwise equivalent (`Dynamics.khinchin_superdensity_tfae`,
  `Dynamics.isSuperdenseRotation_iff_badlyApproximable`,
  `Dynamics.isSuperdenseUnitTorusGeodesic_iff_badlyApproximable`,
  `Dynamics.isSuperdenseUnitTorusGeodesic_iff_isSuperdenseRotation`).
- Non-vacuity and non-tautology witnesses at $\alpha = \sqrt{2}$, arbitrary rationals
  $r \in \mathbb{Q}$, and $\alpha = 0$, together with negation and reciprocal symmetries.

## Main declarations

- `Dynamics.IsSuperdenseRotation`: 1D rotation superdensity predicate on $\mathbb{R}$.
- `Dynamics.unitTorusGeodesic`, `Dynamics.unitTorusDist`, `Dynamics.IsSuperdenseUnitTorusCurve`,
  `Dynamics.IsSuperdenseUnitTorusGeodesic`: 2D unit-torus geodesics, Euclidean $L^2$ toroidal
  distance, and geodesic superdensity.
- `Dynamics.isSuperdenseRotation_of_badlyApproximable`,
  `Dynamics.IsSuperdenseRotation.isSuperdenseUnitTorusGeodesic`,
  `Dynamics.IsSuperdenseUnitTorusGeodesic.badlyApproximable`,
  `Dynamics.IsSuperdenseRotation.badlyApproximable`: core implications of Khinchin's theorem.
- `Dynamics.isSuperdenseRotation_iff_badlyApproximable`,
  `Dynamics.isSuperdenseUnitTorusGeodesic_iff_badlyApproximable`,
  `Dynamics.isSuperdenseUnitTorusGeodesic_iff_isSuperdenseRotation`,
  `Dynamics.khinchin_superdensity_tfae`: equivalence and `List.TFAE` formulations.
- `Dynamics.isSuperdenseRotation_sqrt_two`, `Dynamics.not_isSuperdenseRotation_ratCast`,
  `Dynamics.not_isSuperdenseRotation_zero`, `Dynamics.isSuperdenseUnitTorusGeodesic_sqrt_two`,
  `Dynamics.not_isSuperdenseUnitTorusGeodesic_ratCast`,
  `Dynamics.not_isSuperdenseUnitTorusGeodesic_zero`: non-vacuity and negative witnesses.
- `Dynamics.isSuperdenseUnitTorusGeodesic_neg_iff`,
  `Dynamics.isSuperdenseUnitTorusGeodesic_inv_iff`: reflection and slope-inversion symmetries.
-/

namespace Dynamics

/-! ### 1D rotation superdensity -/

/-- A rotation slope $\alpha \in \mathbb{R}$ is *superdense* if there exists $C_0 > 0$ such that
for every integer $n \ge 1$ and every target phase $\beta \in \mathbb{R}$, some $1 \le m \le C_0 n$
satisfies `Real.distInt ((m : ℝ) * α - β) ≤ 1 / n`. -/
@[expose] public def IsSuperdenseRotation (α : ℝ) : Prop :=
  ∃ C₀ > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ∀ β : ℝ,
    ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ C₀ * (n : ℝ) ∧
      Real.distInt ((m : ℝ) * α - β) ≤ 1 / (n : ℝ)

/-- Definitional equality for `Dynamics.IsSuperdenseRotation`. -/
public theorem isSuperdenseRotation_def (α : ℝ) :
    IsSuperdenseRotation α =
      (∃ C₀ > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ∀ β : ℝ,
        ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ C₀ * (n : ℝ) ∧
          Real.distInt ((m : ℝ) * α - β) ≤ 1 / (n : ℝ)) :=
  rfl

/-- Unfolding characterization of `Dynamics.IsSuperdenseRotation`. -/
public theorem isSuperdenseRotation_iff {α : ℝ} :
    IsSuperdenseRotation α ↔
      ∃ C₀ > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ∀ β : ℝ,
        ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ C₀ * (n : ℝ) ∧
          Real.distInt ((m : ℝ) * α - β) ≤ 1 / (n : ℝ) :=
  Iff.rfl

/-! ### 2D unit-torus geodesics, Euclidean toroidal distance, and superdensity -/

/-- Arc-length parametrized linear geodesic on the unit torus starting at $p_0 \in \mathbb{R}^2$
with slope $\alpha \in \mathbb{R}$ and unit velocity $(1, \alpha) / \sqrt{1 + \alpha^2}$. -/
@[expose] public noncomputable def unitTorusGeodesic (p₀ : ℝ × ℝ) (α t : ℝ) : ℝ × ℝ :=
  (p₀.1 + t / Real.sqrt (1 + α ^ 2), p₀.2 + α * t / Real.sqrt (1 + α ^ 2))

/-- Definitional equality for `Dynamics.unitTorusGeodesic`. -/
public theorem unitTorusGeodesic_def (p₀ : ℝ × ℝ) (α t : ℝ) :
    unitTorusGeodesic p₀ α t =
      (p₀.1 + t / Real.sqrt (1 + α ^ 2), p₀.2 + α * t / Real.sqrt (1 + α ^ 2)) :=
  rfl

/-- First coordinate of `Dynamics.unitTorusGeodesic p₀ α t`. -/
@[simp, grind =]
public theorem unitTorusGeodesic_fst (p₀ : ℝ × ℝ) (α t : ℝ) :
    (unitTorusGeodesic p₀ α t).1 = p₀.1 + t / Real.sqrt (1 + α ^ 2) :=
  rfl

/-- Second coordinate of `Dynamics.unitTorusGeodesic p₀ α t`. -/
@[simp, grind =]
public theorem unitTorusGeodesic_snd (p₀ : ℝ × ℝ) (α t : ℝ) :
    (unitTorusGeodesic p₀ α t).2 = p₀.2 + α * t / Real.sqrt (1 + α ^ 2) :=
  rfl

/-- At arc-length parameter $t = 0$, `Dynamics.unitTorusGeodesic p₀ α 0` equals the base point
$p_0$. -/
@[simp, grind =]
public theorem unitTorusGeodesic_zero (p₀ : ℝ × ℝ) (α : ℝ) :
    unitTorusGeodesic p₀ α 0 = p₀ := by
  ext <;> simp [unitTorusGeodesic]

/-- The speed normalization factor satisfies $1 \le \sqrt{1 + \alpha^2}$ for all
$\alpha \in \mathbb{R}$. -/
public theorem one_le_sqrt_one_add_sq (α : ℝ) : 1 ≤ Real.sqrt (1 + α ^ 2) := by
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + α ^ 2) := Real.sqrt_le_sqrt (by nlinarith)

/-- The speed normalization factor $\sqrt{1 + \alpha^2}$ is strictly positive for all
$\alpha \in \mathbb{R}$. -/
public theorem sqrt_one_add_sq_pos (α : ℝ) : 0 < Real.sqrt (1 + α ^ 2) :=
  zero_lt_one.trans_le (one_le_sqrt_one_add_sq α)

/-- Slope invariant along `Dynamics.unitTorusGeodesic p₀ α`: $y(t) - \alpha x(t) =
p_{0, 2} - \alpha p_{0, 1}$ for every $t \in \mathbb{R}$. -/
public theorem unitTorusGeodesic_snd_sub_mul_fst (p₀ : ℝ × ℝ) (α t : ℝ) :
    (unitTorusGeodesic p₀ α t).2 - α * (unitTorusGeodesic p₀ α t).1 =
      p₀.2 - α * p₀.1 := by
  simp only [unitTorusGeodesic_fst, unitTorusGeodesic_snd]
  ring

/-- Horizontal displacement bound along a unit-speed geodesic: $|x(t) - p_{0, 1}| \le |t|$. -/
public theorem abs_unitTorusGeodesic_fst_le (p₀ : ℝ × ℝ) (α t : ℝ) :
    |(unitTorusGeodesic p₀ α t).1 - p₀.1| ≤ |t| := by
  have hsq1 : 1 ≤ Real.sqrt (1 + α ^ 2) := one_le_sqrt_one_add_sq α
  rw [unitTorusGeodesic_fst, add_sub_cancel_left, abs_div,
    abs_of_pos (sqrt_one_add_sq_pos α)]
  exact div_le_self (abs_nonneg t) hsq1

/-- Euclidean $L^2$ toroidal distance $\sqrt{\|p_1 - q_1\|_{\mathbb{Z}}^2 +
\|p_2 - q_2\|_{\mathbb{Z}}^2}$ between $p, q \in \mathbb{R}^2$ modulo $\mathbb{Z}^2$. -/
@[expose] public noncomputable def unitTorusDist (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt (Real.distInt (p.1 - q.1) ^ 2 + Real.distInt (p.2 - q.2) ^ 2)

/-- Definitional equality for `Dynamics.unitTorusDist`. -/
public theorem unitTorusDist_def (p q : ℝ × ℝ) :
    unitTorusDist p q =
      Real.sqrt (Real.distInt (p.1 - q.1) ^ 2 + Real.distInt (p.2 - q.2) ^ 2) :=
  rfl

/-- The Euclidean toroidal distance `Dynamics.unitTorusDist` is nonnegative. -/
public theorem unitTorusDist_nonneg (p q : ℝ × ℝ) : 0 ≤ unitTorusDist p q :=
  Real.sqrt_nonneg _

/-- The Euclidean toroidal distance from any point to itself is $0$. -/
@[simp, grind =]
public theorem unitTorusDist_self (p : ℝ × ℝ) : unitTorusDist p p = 0 := by
  simp [unitTorusDist]

/-- Symmetry of the Euclidean toroidal distance `Dynamics.unitTorusDist`. -/
public theorem unitTorusDist_comm (p q : ℝ × ℝ) : unitTorusDist p q = unitTorusDist q p := by
  rw [unitTorusDist_def, unitTorusDist_def, Real.distInt_sub_comm p.1 q.1,
    Real.distInt_sub_comm p.2 q.2]

/-- The first-coordinate nearest-integer distance is bounded by `Dynamics.unitTorusDist`. -/
public theorem distInt_fst_le_unitTorusDist (p q : ℝ × ℝ) :
    Real.distInt (p.1 - q.1) ≤ unitTorusDist p q := by
  calc Real.distInt (p.1 - q.1)
      = Real.sqrt (Real.distInt (p.1 - q.1) ^ 2) :=
          (Real.sqrt_sq (Real.distInt_nonneg _)).symm
    _ ≤ Real.sqrt (Real.distInt (p.1 - q.1) ^ 2 + Real.distInt (p.2 - q.2) ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    _ = unitTorusDist p q := (unitTorusDist_def p q).symm

/-- The second-coordinate nearest-integer distance is bounded by `Dynamics.unitTorusDist`. -/
public theorem distInt_snd_le_unitTorusDist (p q : ℝ × ℝ) :
    Real.distInt (p.2 - q.2) ≤ unitTorusDist p q := by
  calc Real.distInt (p.2 - q.2)
      = Real.sqrt (Real.distInt (p.2 - q.2) ^ 2) :=
          (Real.sqrt_sq (Real.distInt_nonneg _)).symm
    _ ≤ Real.sqrt (Real.distInt (p.1 - q.1) ^ 2 + Real.distInt (p.2 - q.2) ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    _ = unitTorusDist p q := (unitTorusDist_def p q).symm

/-- When $p_1 - q_1 \in \mathbb{Z}$, the Euclidean toroidal distance reduces to
`Real.distInt (p.2 - q.2)`. -/
public theorem unitTorusDist_eq_distInt_snd_of_fst_sub_eq_intCast {p q : ℝ × ℝ} {k : ℤ}
    (hk : p.1 - q.1 = k) : unitTorusDist p q = Real.distInt (p.2 - q.2) := by
  rw [unitTorusDist_def, hk, Real.distInt_intCast, zero_pow two_ne_zero, zero_add,
    Real.sqrt_sq (Real.distInt_nonneg _)]

/-- Upper bound for `Dynamics.unitTorusDist` from coordinatewise bounds on `Real.distInt`. -/
public theorem unitTorusDist_le_sqrt_add_sq {p q : ℝ × ℝ} {a b : ℝ}
    (ha : Real.distInt (p.1 - q.1) ≤ a) (hb : Real.distInt (p.2 - q.2) ≤ b) :
    unitTorusDist p q ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [unitTorusDist_def]
  exact Real.sqrt_le_sqrt
    (add_le_add (pow_le_pow_left₀ (Real.distInt_nonneg _) ha 2)
      (pow_le_pow_left₀ (Real.distInt_nonneg _) hb 2))

/-- A curve $\gamma : \mathbb{R} \to \mathbb{R}^2$ is *superdense on the unit torus* if there
exists $C_1 > 0$ such that for every integer $n \ge 1$ and every target $q \in [0, 1]^2$, some
time $t \in [0, C_1 n]$ satisfies `unitTorusDist (γ t) q ≤ 1 / n`. -/
@[expose] public def IsSuperdenseUnitTorusCurve (γ : ℝ → ℝ × ℝ) : Prop :=
  ∃ C₁ > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ∀ q : ℝ × ℝ,
    q.1 ∈ Set.Icc (0 : ℝ) 1 → q.2 ∈ Set.Icc (0 : ℝ) 1 →
      ∃ t ∈ Set.Icc (0 : ℝ) (C₁ * (n : ℝ)), unitTorusDist (γ t) q ≤ 1 / (n : ℝ)

/-- Definitional equality for `Dynamics.IsSuperdenseUnitTorusCurve`. -/
public theorem isSuperdenseUnitTorusCurve_def (γ : ℝ → ℝ × ℝ) :
    IsSuperdenseUnitTorusCurve γ =
      (∃ C₁ > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ∀ q : ℝ × ℝ,
        q.1 ∈ Set.Icc (0 : ℝ) 1 → q.2 ∈ Set.Icc (0 : ℝ) 1 →
          ∃ t ∈ Set.Icc (0 : ℝ) (C₁ * (n : ℝ)),
            unitTorusDist (γ t) q ≤ 1 / (n : ℝ)) :=
  rfl

/-- Unfolding characterization of `Dynamics.IsSuperdenseUnitTorusCurve`. -/
public theorem isSuperdenseUnitTorusCurve_iff {γ : ℝ → ℝ × ℝ} :
    IsSuperdenseUnitTorusCurve γ ↔
      ∃ C₁ > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ∀ q : ℝ × ℝ,
        q.1 ∈ Set.Icc (0 : ℝ) 1 → q.2 ∈ Set.Icc (0 : ℝ) 1 →
          ∃ t ∈ Set.Icc (0 : ℝ) (C₁ * (n : ℝ)),
            unitTorusDist (γ t) q ≤ 1 / (n : ℝ) :=
  Iff.rfl

private lemma unitTorusDist_fract_right (p q : ℝ × ℝ) :
    unitTorusDist p (Int.fract q.1, Int.fract q.2) = unitTorusDist p q := by
  rw [unitTorusDist_def, unitTorusDist_def]
  have h1 : p.1 - Int.fract q.1 = (p.1 - q.1) + (⌊q.1⌋ : ℝ) := by
    rw [Int.fract]; ring
  have h2 : p.2 - Int.fract q.2 = (p.2 - q.2) + (⌊q.2⌋ : ℝ) := by
    rw [Int.fract]; ring
  rw [h1, h2, Real.distInt_add_intCast, Real.distInt_add_intCast]

/-- Equivalence of `Dynamics.IsSuperdenseUnitTorusCurve` with quantification over the half-open
fundamental domain $[0, 1)^2$. -/
public theorem isSuperdenseUnitTorusCurve_iff_Ico {γ : ℝ → ℝ × ℝ} :
    IsSuperdenseUnitTorusCurve γ ↔
      ∃ C₁ > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ∀ q : ℝ × ℝ,
        q.1 ∈ Set.Ico (0 : ℝ) 1 → q.2 ∈ Set.Ico (0 : ℝ) 1 →
          ∃ t ∈ Set.Icc (0 : ℝ) (C₁ * (n : ℝ)),
            unitTorusDist (γ t) q ≤ 1 / (n : ℝ) := by
  rw [isSuperdenseUnitTorusCurve_iff]
  refine ⟨fun ⟨C₁, hC₁, h⟩ ↦ ⟨C₁, hC₁, fun n hn q hq1 hq2 ↦
      h n hn q ⟨hq1.1, hq1.2.le⟩ ⟨hq2.1, hq2.2.le⟩⟩,
    fun ⟨C₁, hC₁, h⟩ ↦ ⟨C₁, hC₁, fun n hn q _ _ ↦ ?_⟩⟩
  obtain ⟨t, ht, hdist⟩ := h n hn (Int.fract q.1, Int.fract q.2)
    ⟨Int.fract_nonneg q.1, Int.fract_lt_one q.1⟩
    ⟨Int.fract_nonneg q.2, Int.fract_lt_one q.2⟩
  exact ⟨t, ht, by rwa [unitTorusDist_fract_right] at hdist⟩

/-- Equivalence of `Dynamics.IsSuperdenseUnitTorusCurve` with unrestricted quantification over all
target points $q \in \mathbb{R}^2$. -/
public theorem isSuperdenseUnitTorusCurve_iff_forall {γ : ℝ → ℝ × ℝ} :
    IsSuperdenseUnitTorusCurve γ ↔
      ∃ C₁ > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ∀ q : ℝ × ℝ,
        ∃ t ∈ Set.Icc (0 : ℝ) (C₁ * (n : ℝ)),
          unitTorusDist (γ t) q ≤ 1 / (n : ℝ) := by
  rw [isSuperdenseUnitTorusCurve_iff_Ico]
  refine ⟨fun ⟨C₁, hC₁, h⟩ ↦ ⟨C₁, hC₁, fun n hn q ↦ ?_⟩,
    fun ⟨C₁, hC₁, h⟩ ↦ ⟨C₁, hC₁, fun n hn q _ _ ↦ h n hn q⟩⟩
  obtain ⟨t, ht, hdist⟩ := h n hn (Int.fract q.1, Int.fract q.2)
    ⟨Int.fract_nonneg q.1, Int.fract_lt_one q.1⟩
    ⟨Int.fract_nonneg q.2, Int.fract_lt_one q.2⟩
  exact ⟨t, ht, by rwa [unitTorusDist_fract_right] at hdist⟩

/-- The unit-speed geodesic starting at $p_0 \in \mathbb{R}^2$ with slope $\alpha \in \mathbb{R}$
is *superdense on the unit torus* if
`Dynamics.IsSuperdenseUnitTorusCurve (unitTorusGeodesic p₀ α)` holds. -/
@[expose] public def IsSuperdenseUnitTorusGeodesic (p₀ : ℝ × ℝ) (α : ℝ) : Prop :=
  IsSuperdenseUnitTorusCurve (unitTorusGeodesic p₀ α)

/-- Definitional equality for `Dynamics.IsSuperdenseUnitTorusGeodesic`. -/
public theorem isSuperdenseUnitTorusGeodesic_def (p₀ : ℝ × ℝ) (α : ℝ) :
    IsSuperdenseUnitTorusGeodesic p₀ α =
      IsSuperdenseUnitTorusCurve (unitTorusGeodesic p₀ α) :=
  rfl

/-- Unfolding characterization of `Dynamics.IsSuperdenseUnitTorusGeodesic`. -/
@[simp, grind =]
theorem isSuperdenseUnitTorusGeodesic_iff {p₀ : ℝ × ℝ} {α : ℝ} :
    IsSuperdenseUnitTorusGeodesic p₀ α ↔
      IsSuperdenseUnitTorusCurve (unitTorusGeodesic p₀ α) :=
  Iff.rfl

/-! ### Auxiliary lemmas for Khinchin's superdensity theorem -/

private lemma exists_nat_distInt_le_three_div_two_mul_den_convergent {α : ℝ}
    (hα : Irrational α) (k : ℕ) (β : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ (α.convergent (k + 1)).den ∧
      Real.distInt ((m : ℝ) * α - β) ≤ 3 / (2 * ((α.convergent (k + 1)).den : ℝ)) := by
  set qk : ℕ := (α.convergent k).den
  set pk : ℤ := (α.convergent k).num
  set qk1 : ℕ := (α.convergent (k + 1)).den
  set pk1 : ℤ := (α.convergent (k + 1)).num
  have hqk1_pos : 0 < qk1 := (α.convergent (k + 1)).pos
  have hqk1R : (0 : ℝ) < qk1 := by exact_mod_cast hqk1_pos
  have hdet : pk * (qk1 : ℤ) - (qk : ℤ) * pk1 = (-1) ^ (k + 1) :=
    Real.num_convergent_mul_den_sub (hα.not_of_terminatedAt k)
  set r : ℤ := round (β * (qk1 : ℝ))
  have hr_dist : |β * (qk1 : ℝ) - r| ≤ 1 / 2 := abs_sub_round _
  have hβ_approx : |β - (r : ℝ) / (qk1 : ℝ)| ≤ 1 / (2 * (qk1 : ℝ)) := by
    have hmul : |β * (qk1 : ℝ) - r| = (qk1 : ℝ) * |β - (r : ℝ) / (qk1 : ℝ)| := by
      calc |β * (qk1 : ℝ) - r| = |(qk1 : ℝ) * (β - (r : ℝ) / (qk1 : ℝ))| := by
              congr 1; field_simp [hqk1R.ne']
        _ = |(qk1 : ℝ)| * |β - (r : ℝ) / (qk1 : ℝ)| := abs_mul _ _
        _ = (qk1 : ℝ) * |β - (r : ℝ) / (qk1 : ℝ)| := by rw [abs_of_pos hqk1R]
    rw [hmul] at hr_dist
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (qk1 : ℝ))]
    linarith
  set s : ℤ := (-1) ^ (k + 1)
  have hs2 : s * s = 1 := by simp only [s, ← mul_pow]; norm_num
  set m0 : ℤ := (-s * (qk : ℤ) * r) % (qk1 : ℤ)
  have hqk1Z_pos : (0 : ℤ) < (qk1 : ℤ) := by exact_mod_cast hqk1_pos
  have hm0_nonneg : 0 ≤ m0 := Int.emod_nonneg _ hqk1Z_pos.ne'
  have hm0_lt : m0 < (qk1 : ℤ) := Int.emod_lt_of_pos _ hqk1Z_pos
  set m : ℕ := if m0 = 0 then qk1 else m0.toNat
  have hm_ge1 : 1 ≤ m := by
    by_cases h0 : m0 = 0
    · simp only [m, h0, ↓reduceIte]; exact hqk1_pos
    · simp only [m, h0, ↓reduceIte]
      have hm0_pos : 0 < m0 := lt_of_le_of_ne hm0_nonneg (Ne.symm h0)
      omega
  have hm_le_qk1 : m ≤ qk1 := by
    by_cases h0 : m0 = 0
    · simp only [m, h0, ↓reduceIte]; exact le_rfl
    · simp only [m, h0, ↓reduceIte]; omega
  have hm_mod : ((m : ℤ) * pk1 - r) % (qk1 : ℤ) = 0 := by
    have hm_cong : (m : ℤ) ≡ -s * (qk : ℤ) * r [ZMOD (qk1 : ℤ)] := by
      by_cases h0 : m0 = 0
      · simp only [m, h0, ↓reduceIte]
        rw [Int.ModEq, Int.emod_self]
        exact h0.symm
      · simp only [m, h0, ↓reduceIte, Int.toNat_of_nonneg hm0_nonneg]
        exact Int.mod_modEq _ _
    have hpk1_cong : (-s * (qk : ℤ)) * pk1 ≡ 1 [ZMOD (qk1 : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨s * pk, ?_⟩
      have h1 : 1 - (-s * (qk : ℤ)) * pk1 =
          s * (pk * (qk1 : ℤ)) - s * (pk * (qk1 : ℤ) - (qk : ℤ) * pk1) + 1 := by ring
      rw [hdet] at h1
      change 1 - (-s * (qk : ℤ)) * pk1 = s * (pk * (qk1 : ℤ)) - s * s + 1 at h1
      rw [hs2] at h1
      linarith
    have hprod : (m : ℤ) * pk1 ≡ r [ZMOD (qk1 : ℤ)] := by
      calc (m : ℤ) * pk1
          ≡ (-s * (qk : ℤ) * r) * pk1 [ZMOD (qk1 : ℤ)] := hm_cong.mul_right pk1
        _ = ((-s * (qk : ℤ)) * pk1) * r := by ring
        _ ≡ 1 * r [ZMOD (qk1 : ℤ)] := hpk1_cong.mul_right r
        _ = r := one_mul r
    exact Int.emod_eq_zero_of_dvd (Int.modEq_iff_dvd.mp hprod.symm)
  obtain ⟨u, hu⟩ := Int.dvd_of_emod_eq_zero hm_mod
  have hu_eq : (m : ℝ) * ((pk1 : ℝ) / (qk1 : ℝ)) - (r : ℝ) / (qk1 : ℝ) = (u : ℝ) := by
    have huR : (m : ℝ) * (pk1 : ℝ) - (r : ℝ) = (qk1 : ℝ) * (u : ℝ) := by exact_mod_cast hu
    field_simp
    linarith
  have herr_k1 : |α - (α.convergent (k + 1) : ℝ)| ≤ 1 / ((qk1 : ℝ) ^ 2) := by
    have h1 := Real.abs_sub_convergent_le α (k + 1)
    have hq2_ge : (qk1 : ℝ) ≤ (α.convergent (k + 2)).den :=
      by exact_mod_cast Real.monotone_den_convergent α (Nat.le_succ (k + 1))
    refine h1.trans (one_div_le_one_div_of_le (by positivity) ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_left hq2_ge hqk1R.le
  refine ⟨m, hm_ge1, hm_le_qk1, ?_⟩
  have hm_leR : (m : ℝ) ≤ (qk1 : ℝ) := by exact_mod_cast hm_le_qk1
  have hdiff : ((m : ℝ) * α - β) - (u : ℝ) =
      (m : ℝ) * (α - (α.convergent (k + 1) : ℝ)) + ((r : ℝ) / (qk1 : ℝ) - β) := by
    rw [Rat.cast_def, ← hu_eq]; ring
  calc Real.distInt ((m : ℝ) * α - β)
      ≤ |((m : ℝ) * α - β) - (u : ℝ)| := Real.distInt_le_abs_sub_int _ u
    _ = |(m : ℝ) * (α - (α.convergent (k + 1) : ℝ)) + ((r : ℝ) / (qk1 : ℝ) - β)| := by
          rw [hdiff]
    _ ≤ |(m : ℝ) * (α - (α.convergent (k + 1) : ℝ))| + |(r : ℝ) / (qk1 : ℝ) - β| :=
          abs_add_le _ _
    _ = (m : ℝ) * |α - (α.convergent (k + 1) : ℝ)| + |β - (r : ℝ) / (qk1 : ℝ)| := by
        rw [abs_mul, Nat.abs_cast, abs_sub_comm ((r : ℝ) / (qk1 : ℝ)) β]
    _ ≤ (qk1 : ℝ) * (1 / ((qk1 : ℝ) ^ 2)) + 1 / (2 * (qk1 : ℝ)) := by gcongr
    _ = 3 / (2 * (qk1 : ℝ)) := by field_simp; ring

private lemma distInt_half_ge_sub_abs_linear_comb (p₀ : ℝ × ℝ) (α t : ℝ) (p : ℤ)
    {q : ℕ} (hq : 0 < q) {ε : ℝ}
    (hdist : unitTorusDist (unitTorusGeodesic p₀ α t)
      (p₀.1, p₀.2 + 1 / (2 * (q : ℝ))) ≤ ε) :
    1 / 2 ≤ ((q : ℝ) + |(p : ℝ)|) * ε +
      |((q : ℝ) * α - (p : ℝ)) * (t / Real.sqrt (1 + α ^ 2))| := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  set qstar : ℝ × ℝ := (p₀.1, p₀.2 + 1 / (2 * (q : ℝ)))
  set gx : ℝ := (unitTorusGeodesic p₀ α t).1
  set gy : ℝ := (unitTorusGeodesic p₀ α t).2
  set kx : ℤ := round (gx - qstar.1)
  set ky : ℤ := round (gy - qstar.2)
  have hdx : |gx - qstar.1 - kx| ≤ ε := by
    calc |gx - qstar.1 - kx| = Real.distInt (gx - qstar.1) := (Real.distInt_def _).symm
      _ ≤ unitTorusDist (unitTorusGeodesic p₀ α t) qstar := distInt_fst_le_unitTorusDist _ _
      _ ≤ ε := hdist
  have hdy : |gy - qstar.2 - ky| ≤ ε := by
    calc |gy - qstar.2 - ky| = Real.distInt (gy - qstar.2) := (Real.distInt_def _).symm
      _ ≤ unitTorusDist (unitTorusGeodesic p₀ α t) qstar := distInt_snd_le_unitTorusDist _ _
      _ ≤ ε := hdist
  have hinv : gy - α * gx = p₀.2 - α * p₀.1 := unitTorusGeodesic_snd_sub_mul_fst p₀ α t
  have hgx : gx - p₀.1 = t / Real.sqrt (1 + α ^ 2) := by
    simp only [gx, unitTorusGeodesic_fst, add_sub_cancel_left]
  have hq_half : (q : ℝ) * (1 / (2 * (q : ℝ))) = 1 / 2 := by field_simp [hqR.ne']
  have hlin : (q : ℝ) * (gy - qstar.2 - ky) - (p : ℝ) * (gx - qstar.1 - kx) -
      ((q : ℝ) * α - (p : ℝ)) * (t / Real.sqrt (1 + α ^ 2)) =
      -(1 / 2 : ℝ) - (((q : ℤ) * ky - p * kx : ℤ) : ℝ) := by
    have hyx : gy - p₀.2 = α * (gx - p₀.1) := by linarith
    simp only [qstar]
    push_cast
    rw [← hgx]
    linear_combination (q : ℝ) * hyx - hq_half
  have hdist_half : (1 : ℝ) / 2 ≤
      |(q : ℝ) * (gy - qstar.2 - ky) - (p : ℝ) * (gx - qstar.1 - kx) -
        ((q : ℝ) * α - (p : ℝ)) * (t / Real.sqrt (1 + α ^ 2))| := by
    rw [hlin]
    have hhalf : Real.distInt (-(1 / 2 : ℝ)) = 1 / 2 := by
      rw [Real.distInt_neg, one_div, Real.distInt_inv_two, one_div]
    calc (1 : ℝ) / 2 = Real.distInt (-(1 / 2 : ℝ)) := hhalf.symm
      _ ≤ |-(1 / 2 : ℝ) - (((q : ℤ) * ky - p * kx : ℤ) : ℝ)| :=
          Real.distInt_le_abs_sub_int _ _
  have hcomb : |(q : ℝ) * (gy - qstar.2 - ky) - (p : ℝ) * (gx - qstar.1 - kx)| ≤
      ((q : ℝ) + |(p : ℝ)|) * ε := by
    calc |(q : ℝ) * (gy - qstar.2 - ky) - (p : ℝ) * (gx - qstar.1 - kx)|
        ≤ |(q : ℝ) * (gy - qstar.2 - ky)| + |(p : ℝ) * (gx - qstar.1 - kx)| := abs_sub _ _
      _ = (q : ℝ) * |gy - qstar.2 - ky| + |(p : ℝ)| * |gx - qstar.1 - kx| := by
          rw [abs_mul, abs_mul, Nat.abs_cast]
      _ ≤ (q : ℝ) * ε + |(p : ℝ)| * ε := by gcongr
      _ = ((q : ℝ) + |(p : ℝ)|) * ε := by ring
  have htri := abs_sub ((q : ℝ) * (gy - qstar.2 - ky) - (p : ℝ) * (gx - qstar.1 - kx))
    (((q : ℝ) * α - (p : ℝ)) * (t / Real.sqrt (1 + α ^ 2)))
  linarith

/-! ### Khinchin's Superdensity Theorem -/

/-- **Khinchin's 1D superdensity theorem (sufficiency)**: every badly approximable real number
$\alpha$ induces a superdense 1D rotation. -/
theorem isSuperdenseRotation_of_badlyApproximable {α : ℝ} (hα : TauCeti.BadlyApproximable α) :
    IsSuperdenseRotation α := by
  classical
  obtain ⟨hα_irr, M, hM⟩ :=
    Real.hasBoundedPartialQuotients_iff.mp
      (TauCeti.badlyApproximable_iff_hasBoundedPartialQuotients.mp hα)
  refine isSuperdenseRotation_iff.mpr ⟨2 * ((M : ℝ) + 1), by positivity, fun n hn β ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨j₀, hj₀⟩ :=
    ((Real.tendsto_den_convergent hα_irr).eventually_ge_atTop (2 * n)).exists
  have hex : ∃ j : ℕ, 2 * n ≤ (α.convergent j).den := ⟨j₀, hj₀⟩
  let j : ℕ := Nat.find hex
  have hj_ge : 2 * n ≤ (α.convergent j).den := Nat.find_spec hex
  have hj_ne0 : j ≠ 0 := by
    intro hj0
    have hd0 : (α.convergent 0).den = 1 := by simp [Real.convergent_zero]
    rw [hj0, hd0] at hj_ge
    omega
  obtain ⟨k, hjk⟩ := Nat.exists_eq_add_one_of_ne_zero hj_ne0
  rw [hjk] at hj_ge
  have hqk_lt : (α.convergent k).den < 2 * n := not_le.mp (Nat.find_min hex (by omega : k < j))
  have hqk1_le : (α.convergent (k + 1)).den ≤ (M + 1) * (α.convergent k).den :=
    (hα_irr.den_convergent_succ_le_partialQuotient_add_one_mul k).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (hM k) 1))
  have hqk1_bound : (α.convergent (k + 1)).den ≤ 2 * (M + 1) * n := by
    calc (α.convergent (k + 1)).den ≤ (M + 1) * (α.convergent k).den := hqk1_le
      _ ≤ (M + 1) * (2 * n) := Nat.mul_le_mul_left _ hqk_lt.le
      _ = 2 * (M + 1) * n := by ring
  obtain ⟨m, hm1, hm_le_qk1, hdist⟩ :=
    exists_nat_distInt_le_three_div_two_mul_den_convergent hα_irr k β
  have hqk1_geR : 2 * (n : ℝ) ≤ ((α.convergent (k + 1)).den : ℝ) := by exact_mod_cast hj_ge
  refine ⟨m, hm1, ?_, ?_⟩
  · have hm_le_bound : m ≤ 2 * (M + 1) * n := hm_le_qk1.trans hqk1_bound
    have hm_le_boundR : (m : ℝ) ≤ ((2 * (M + 1) * n : ℕ) : ℝ) :=
      by exact_mod_cast hm_le_bound
    push_cast at hm_le_boundR
    linarith
  · calc Real.distInt ((m : ℝ) * α - β)
        ≤ 3 / (2 * ((α.convergent (k + 1)).den : ℝ)) := hdist
      _ ≤ 3 / (4 * (n : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ ≤ 1 / (n : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hn_pos]
          linarith

/-- Dot-notation alias for `Dynamics.isSuperdenseRotation_of_badlyApproximable`. -/
theorem _root_.TauCeti.BadlyApproximable.isSuperdenseRotation {α : ℝ}
    (hα : TauCeti.BadlyApproximable α) : IsSuperdenseRotation α :=
  isSuperdenseRotation_of_badlyApproximable hα

/-- **1D rotation superdensity implies 2D unit-torus geodesic superdensity** from every base point
$p_0 \in \mathbb{R}^2$. -/
theorem IsSuperdenseRotation.isSuperdenseUnitTorusGeodesic {α : ℝ}
    (hα : IsSuperdenseRotation α) (p₀ : ℝ × ℝ) :
    IsSuperdenseUnitTorusGeodesic p₀ α := by
  obtain ⟨C₀, hC₀, hrot⟩ := isSuperdenseRotation_iff.mp hα
  set L : ℝ := Real.sqrt (1 + α ^ 2)
  have hL_pos : 0 < L := sqrt_one_add_sq_pos α
  rw [isSuperdenseUnitTorusGeodesic_iff, isSuperdenseUnitTorusCurve_iff_forall]
  refine ⟨(C₀ + 1) * L, by positivity, fun n hn q ↦ ?_⟩
  have h1_le_n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set s : ℝ := Int.fract (q.1 - p₀.1)
  have hs0 : 0 ≤ s := Int.fract_nonneg _
  have hs1 : s < 1 := Int.fract_lt_one _
  set β : ℝ := q.2 - p₀.2 - α * s
  obtain ⟨m, _, hm_le, hdist⟩ := hrot n hn β
  set t : ℝ := ((m : ℝ) + s) * L
  have ht0 : 0 ≤ t := by positivity
  have ht_le : t ≤ (C₀ + 1) * L * (n : ℝ) := by
    have hms : (m : ℝ) + s ≤ (C₀ + 1) * (n : ℝ) := by nlinarith
    calc t = ((m : ℝ) + s) * L := rfl
      _ ≤ ((C₀ + 1) * (n : ℝ)) * L := mul_le_mul_of_nonneg_right hms hL_pos.le
      _ = (C₀ + 1) * L * (n : ℝ) := by ring
  refine ⟨t, ⟨ht0, ht_le⟩, ?_⟩
  have hfst_eq :
      (unitTorusGeodesic p₀ α t).1 - q.1 = (((m : ℤ) - ⌊q.1 - p₀.1⌋ : ℤ) : ℝ) := by
    rw [unitTorusGeodesic_fst]
    have htL : t / L = (m : ℝ) + s := mul_div_cancel_right₀ _ hL_pos.ne'
    change p₀.1 + t / L - q.1 = _
    rw [htL]
    simp only [s, Int.fract]
    push_cast
    ring
  have hsnd_eq : (unitTorusGeodesic p₀ α t).2 - q.2 = (m : ℝ) * α - β := by
    rw [unitTorusGeodesic_snd]
    have hαtL : α * t / L = α * ((m : ℝ) + s) := by
      simp only [t]
      field_simp [hL_pos.ne']
    change p₀.2 + α * t / L - q.2 = _
    rw [hαtL]
    simp only [β]
    ring
  rw [unitTorusDist_eq_distInt_snd_of_fst_sub_eq_intCast hfst_eq, hsnd_eq]
  exact hdist

/-- Every superdense unit-torus geodesic has an irrational slope. -/
theorem IsSuperdenseUnitTorusGeodesic.irrational {p₀ : ℝ × ℝ} {α : ℝ}
    (h : IsSuperdenseUnitTorusGeodesic p₀ α) : Irrational α := by
  intro hrat
  obtain ⟨r, rfl⟩ := hrat
  set q : ℕ := r.den
  set p : ℤ := r.num
  have hq_pos : 0 < q := r.pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq_pos
  have hr_eq : (q : ℝ) * (r : ℝ) - (p : ℝ) = 0 := by
    rw [Rat.cast_def, mul_div_cancel₀ _ hqR.ne', sub_self]
  obtain ⟨C₁, _, hcurve⟩ := isSuperdenseUnitTorusCurve_iff_forall.mp
    (isSuperdenseUnitTorusGeodesic_iff.mp h)
  set N : ℕ := max 1 (Nat.ceil (4 * ((q : ℝ) + |(p : ℝ)|)))
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN_ge : 4 * ((q : ℝ) + |(p : ℝ)|) ≤ (N : ℝ) := by
    have hle : Nat.ceil (4 * ((q : ℝ) + |(p : ℝ)|)) ≤ N := le_max_right 1 _
    exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
  obtain ⟨t, _, hdist⟩ := hcurve N hN1 (p₀.1, p₀.2 + 1 / (2 * (q : ℝ)))
  have hbound := distInt_half_ge_sub_abs_linear_comb p₀ (r : ℝ) t p hq_pos hdist
  rw [hr_eq, zero_mul, abs_zero, add_zero] at hbound
  have hle_quarter : ((q : ℝ) + |(p : ℝ)|) * (1 / (N : ℝ)) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_iff₀ hN_pos]
    linarith
  linarith

/-- **Khinchin's 2D superdensity theorem (necessity)**: every superdense unit-torus geodesic has a
badly approximable slope. -/
theorem IsSuperdenseUnitTorusGeodesic.badlyApproximable {p₀ : ℝ × ℝ} {α : ℝ}
    (h : IsSuperdenseUnitTorusGeodesic p₀ α) : TauCeti.BadlyApproximable α := by
  have hα_irr : Irrational α := h.irrational
  obtain ⟨C₁, hC₁, hcurve⟩ := isSuperdenseUnitTorusCurve_iff_forall.mp
    (isSuperdenseUnitTorusGeodesic_iff.mp h)
  rw [TauCeti.badlyApproximable_iff_hasBoundedPartialQuotients, Real.hasBoundedPartialQuotients_iff]
  refine ⟨hα_irr, ⌈36 * C₁ * (1 + |α|)⌉₊, fun k ↦ ?_⟩
  set qk : ℕ := (α.convergent k).den
  set pk : ℤ := (α.convergent k).num
  set ak : ℕ := α.partialQuotient k
  have hqk_pos : 0 < qk := (α.convergent k).pos
  have hqkR : (0 : ℝ) < qk := by exact_mod_cast hqk_pos
  have hqk1 : (1 : ℝ) ≤ qk := by exact_mod_cast hqk_pos
  have hak1 : 1 ≤ ak := hα_irr.one_le_partialQuotient k
  have hakR : (1 : ℝ) ≤ ak := by exact_mod_cast hak1
  set n : ℕ := Nat.ceil (8 * (qk : ℝ) * (1 + |α|))
  have hn_ge : 8 * (qk : ℝ) * (1 + |α|) ≤ (n : ℝ) := Nat.le_ceil _
  have hn1 : 1 ≤ n := by
    have hgt1 : (1 : ℝ) < 8 * (qk : ℝ) * (1 + |α|) := by
      have habs : 0 ≤ |α| := abs_nonneg α
      nlinarith
    have hnR : (1 : ℝ) < (n : ℝ) := hgt1.trans_le hn_ge
    have : 1 < n := by exact_mod_cast hnR
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_le : (n : ℝ) ≤ 9 * (qk : ℝ) * (1 + |α|) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 8 * (qk : ℝ) * (1 + |α|))
    have habs : 0 ≤ |α| := abs_nonneg α
    nlinarith
  obtain ⟨t, ⟨ht0, ht_le⟩, hdist⟩ := hcurve n hn1 (p₀.1, p₀.2 + 1 / (2 * (qk : ℝ)))
  have hbound := distInt_half_ge_sub_abs_linear_comb p₀ α t pk hqk_pos hdist
  set δk : ℝ := (qk : ℝ) * α - (pk : ℝ)
  have hδk_le : |δk| ≤ 1 / ((ak : ℝ) * (qk : ℝ)) := by
    have herr := hα_irr.abs_sub_convergent_le_one_div_partialQuotient_mul_sq k
    have hmul : |δk| = (qk : ℝ) * |α - (α.convergent k : ℝ)| := by
      calc |δk| = |(qk : ℝ) * (α - (α.convergent k : ℝ))| := by
              congr 1; simp only [δk, qk, pk]; rw [Rat.cast_def]; field_simp [hqkR.ne']
        _ = |(qk : ℝ)| * |α - (α.convergent k : ℝ)| := abs_mul _ _
        _ = (qk : ℝ) * |α - (α.convergent k : ℝ)| := by rw [abs_of_pos hqkR]
    calc |δk| = (qk : ℝ) * |α - (α.convergent k : ℝ)| := hmul
      _ ≤ (qk : ℝ) * (1 / ((ak : ℝ) * (qk : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left herr hqkR.le
      _ = 1 / ((ak : ℝ) * (qk : ℝ)) := by field_simp
  have hpk_le : |(pk : ℝ)| ≤ (qk : ℝ) * (|α| + 1) := by
    have hδk1 : |δk| ≤ 1 := by
      calc |δk| ≤ 1 / ((ak : ℝ) * (qk : ℝ)) := hδk_le
        _ ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    have hsub : |(pk : ℝ)| - |(qk : ℝ) * α| ≤ |δk| := by
      simpa [δk, abs_sub_comm] using abs_sub_abs_le_abs_sub (pk : ℝ) ((qk : ℝ) * α)
    rw [abs_mul, Nat.abs_cast] at hsub
    nlinarith
  have hcomb_le : ((qk : ℝ) + |(pk : ℝ)|) * (1 / (n : ℝ)) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_iff₀ hn_pos]
    have habs : 0 ≤ |α| := abs_nonneg α
    nlinarith
  have hdrift_ge : 1 / 4 ≤ |δk * (t / Real.sqrt (1 + α ^ 2))| := by
    change 1 / 2 ≤ ((qk : ℝ) + |(pk : ℝ)|) * (1 / (n : ℝ)) +
      |δk * (t / Real.sqrt (1 + α ^ 2))| at hbound
    linarith
  have htsq_le : |t / Real.sqrt (1 + α ^ 2)| ≤ C₁ * (n : ℝ) := by
    rw [abs_div, abs_of_nonneg ht0, abs_of_pos (sqrt_one_add_sq_pos α)]
    exact (div_le_self ht0 (one_le_sqrt_one_add_sq α)).trans ht_le
  have hdrift_le : |δk * (t / Real.sqrt (1 + α ^ 2))| ≤
      9 * C₁ * (1 + |α|) / (ak : ℝ) := by
    calc |δk * (t / Real.sqrt (1 + α ^ 2))|
        = |δk| * |t / Real.sqrt (1 + α ^ 2)| := abs_mul _ _
      _ ≤ (1 / ((ak : ℝ) * (qk : ℝ))) * (C₁ * (n : ℝ)) := by gcongr
      _ ≤ (1 / ((ak : ℝ) * (qk : ℝ))) * (C₁ * (9 * (qk : ℝ) * (1 + |α|))) := by gcongr
      _ = 9 * C₁ * (1 + |α|) / (ak : ℝ) := by field_simp [hqkR.ne']
  have hak_leR : (ak : ℝ) ≤ 36 * C₁ * (1 + |α|) := by
    have h14 : (1 : ℝ) / 4 ≤ 9 * C₁ * (1 + |α|) / (ak : ℝ) := hdrift_ge.trans hdrift_le
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (ak : ℝ))] at h14
    linarith
  exact_mod_cast hak_leR.trans (Nat.le_ceil _)

/-- **Khinchin's 1D superdensity theorem (necessity)**: every superdense 1D rotation has a badly
approximable slope. -/
theorem IsSuperdenseRotation.badlyApproximable {α : ℝ} (hα : IsSuperdenseRotation α) :
    TauCeti.BadlyApproximable α :=
  (hα.isSuperdenseUnitTorusGeodesic (0, 0)).badlyApproximable

/-- **Khinchin's 2D superdensity theorem (sufficiency)**: every badly approximable slope yields a
superdense unit-torus geodesic from every base point $p_0 \in \mathbb{R}^2$. -/
theorem _root_.TauCeti.BadlyApproximable.isSuperdenseUnitTorusGeodesic {α : ℝ}
    (hα : TauCeti.BadlyApproximable α) (p₀ : ℝ × ℝ) :
    IsSuperdenseUnitTorusGeodesic p₀ α :=
  hα.isSuperdenseRotation.isSuperdenseUnitTorusGeodesic p₀

/-- **2D geodesic superdensity implies 1D rotation superdensity** of the slope $\alpha$. -/
theorem IsSuperdenseUnitTorusGeodesic.isSuperdenseRotation {p₀ : ℝ × ℝ} {α : ℝ}
    (h : IsSuperdenseUnitTorusGeodesic p₀ α) : IsSuperdenseRotation α :=
  h.badlyApproximable.isSuperdenseRotation

/-- **Khinchin's 1D superdensity equivalence**: a 1D rotation by $\alpha$ is superdense if and
only if $\alpha$ is badly approximable. -/
theorem isSuperdenseRotation_iff_badlyApproximable {α : ℝ} :
    IsSuperdenseRotation α ↔ TauCeti.BadlyApproximable α :=
  ⟨IsSuperdenseRotation.badlyApproximable, isSuperdenseRotation_of_badlyApproximable⟩

/-- **Khinchin's 2D superdensity equivalence**: a unit-torus geodesic from $p_0$ of slope $\alpha$
is superdense if and only if $\alpha$ is badly approximable. -/
theorem isSuperdenseUnitTorusGeodesic_iff_badlyApproximable {p₀ : ℝ × ℝ} {α : ℝ} :
    IsSuperdenseUnitTorusGeodesic p₀ α ↔ TauCeti.BadlyApproximable α :=
  ⟨IsSuperdenseUnitTorusGeodesic.badlyApproximable,
    fun h ↦ h.isSuperdenseUnitTorusGeodesic p₀⟩

/-- **Equivalence between 2D geodesic superdensity and 1D rotation superdensity** for every base
point $p_0 \in \mathbb{R}^2$ and slope $\alpha \in \mathbb{R}$. -/
theorem isSuperdenseUnitTorusGeodesic_iff_isSuperdenseRotation {p₀ : ℝ × ℝ} {α : ℝ} :
    IsSuperdenseUnitTorusGeodesic p₀ α ↔ IsSuperdenseRotation α :=
  ⟨IsSuperdenseUnitTorusGeodesic.isSuperdenseRotation,
    fun h ↦ h.isSuperdenseUnitTorusGeodesic p₀⟩

/-- **Khinchin's Superdensity Theorem (`List.TFAE`)**: for every base point $p_0 \in \mathbb{R}^2$
and every slope $\alpha \in \mathbb{R}$, 2D unit-torus geodesic superdensity, 1D rotation
superdensity, and bad approximability of $\alpha$ are pairwise equivalent. -/
theorem khinchin_superdensity_tfae (p₀ : ℝ × ℝ) (α : ℝ) :
    List.TFAE [IsSuperdenseUnitTorusGeodesic p₀ α, IsSuperdenseRotation α,
      TauCeti.BadlyApproximable α] := by
  tfae_have 1 → 3 := IsSuperdenseUnitTorusGeodesic.badlyApproximable
  tfae_have 3 → 2 := isSuperdenseRotation_of_badlyApproximable
  tfae_have 2 → 1 := fun h ↦ h.isSuperdenseUnitTorusGeodesic p₀
  tfae_finish

/-! ### Non-vacuity witnesses and slope symmetries -/

/-- The rotation by $\sqrt{2}$ is superdense. -/
theorem isSuperdenseRotation_sqrt_two : IsSuperdenseRotation √2 :=
  TauCeti.badlyApproximable_sqrt_two.isSuperdenseRotation

/-- No rational rotation is superdense. -/
theorem not_isSuperdenseRotation_ratCast (r : ℚ) : ¬IsSuperdenseRotation (r : ℝ) :=
  fun h ↦ r.not_badlyApproximable h.badlyApproximable

/-- The zero rotation is not superdense. -/
theorem not_isSuperdenseRotation_zero : ¬IsSuperdenseRotation 0 := by
  simpa using not_isSuperdenseRotation_ratCast 0

/-- Every unit-torus geodesic of slope $\sqrt{2}$ is superdense. -/
theorem isSuperdenseUnitTorusGeodesic_sqrt_two (p₀ : ℝ × ℝ) :
    IsSuperdenseUnitTorusGeodesic p₀ √2 :=
  TauCeti.badlyApproximable_sqrt_two.isSuperdenseUnitTorusGeodesic p₀

/-- No unit-torus geodesic of rational slope is superdense. -/
theorem not_isSuperdenseUnitTorusGeodesic_ratCast (p₀ : ℝ × ℝ) (r : ℚ) :
    ¬IsSuperdenseUnitTorusGeodesic p₀ (r : ℝ) :=
  fun h ↦ r.not_badlyApproximable h.badlyApproximable

/-- No horizontal (slope $0$) unit-torus geodesic is superdense. -/
theorem not_isSuperdenseUnitTorusGeodesic_zero (p₀ : ℝ × ℝ) :
    ¬IsSuperdenseUnitTorusGeodesic p₀ 0 := by
  simpa using not_isSuperdenseUnitTorusGeodesic_ratCast p₀ 0

/-- Reflection symmetry: a unit-torus geodesic of slope $-\alpha$ is superdense if and only if
a geodesic of slope $\alpha$ is superdense. -/
theorem isSuperdenseUnitTorusGeodesic_neg_iff (p₀ : ℝ × ℝ) (α : ℝ) :
    IsSuperdenseUnitTorusGeodesic p₀ (-α) ↔ IsSuperdenseUnitTorusGeodesic p₀ α := by
  rw [isSuperdenseUnitTorusGeodesic_iff_badlyApproximable,
    isSuperdenseUnitTorusGeodesic_iff_badlyApproximable,
    TauCeti.badlyApproximable_neg_iff]

/-- Reciprocal (axis-swap) symmetry: a unit-torus geodesic of slope $\alpha^{-1}$ is superdense
if and only if a geodesic of slope $\alpha$ is superdense (holding unconditionally for all
$\alpha \in \mathbb{R}$, since $0^{-1} = 0$ is rational). -/
theorem isSuperdenseUnitTorusGeodesic_inv_iff (p₀ : ℝ × ℝ) (α : ℝ) :
    IsSuperdenseUnitTorusGeodesic p₀ α⁻¹ ↔ IsSuperdenseUnitTorusGeodesic p₀ α := by
  rw [isSuperdenseUnitTorusGeodesic_iff_badlyApproximable,
    isSuperdenseUnitTorusGeodesic_iff_badlyApproximable,
    TauCeti.badlyApproximable_inv_iff]

end Dynamics
