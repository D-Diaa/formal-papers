module

public import PaperLib.Dynamics.Hamiltonian.TwistMap.Basic
public import PaperLib.Dynamics.Hamiltonian.TwistMap.Billiard
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Diophantine Rotation Numbers, Invariant Rotational Curves, and Lazutkin Coordinates

This module develops the geometric and arithmetic foundations for invariant rotational curves
(whispering-gallery caustics) of strictly convex planar billiards:

- **1D Diophantine rotation numbers** (`Dynamics.IsDiophantineRotNum`,
  `Dynamics.diophantineRotSet`): closedness, integer-translation invariance, density of the
  complement (nowhere-dense Cantor structure), and positive Lebesgue measure inside every nonempty
  interval via Borel–Cantelli covering estimates.
- **Invariant rotational curves for cylinder twist maps**
  (`Dynamics.IsInvariantRotationalCurve`, `Dynamics.invariantRotationalCurveUnion`):
  explicit invariant circles and positive 2D Lebesgue measure of Diophantine invariant curves for
  integrable monotone twist maps, together with a non-existence sharpness counterexample for
  non-exact vertical shifts.
- **Strictly convex planar billiard curves and Lazutkin coordinates**
  (`Dynamics.signedCurvature2D`, `Dynamics.IsStrictlyConvexBilliardCurve`,
  `Dynamics.lazutkinPerimeter`, `Dynamics.lazutkinArcCoord`, `Dynamics.lazutkinHeight`,
  `Dynamics.IsBilliardCollisionPair`, `Dynamics.IsBilliardWhisperingCurve`):
  strict positivity of the Lazutkin perimeter, strict monotonicity and unit translation
  equivariance of the Lazutkin arc coordinate, positive and negative geometric sharpness witnesses,
  and explicit whispering-gallery caustics of every rotation number `ω ∈ (0, 1/2)` (including
  positive-measure Diophantine Cantor families) on the unit circle.

## Main declarations

- `Dynamics.IsDiophantineRotNum`, `Dynamics.diophantineRotSet`,
  `Dynamics.isClosed_diophantineRotSet`, `Dynamics.isDiophantineRotNum_add_int`,
  `Dynamics.not_isDiophantineRotNum_rat`, `Dynamics.interior_diophantineRotSet_eq_empty`,
  `Dynamics.exists_gamma_volume_diophantineRotSet_inter_Icc_pos`,
  `Dynamics.exists_isDiophantineRotNum_mem_Ioo`: 1D Diophantine rotation numbers and positive
  Lebesgue measure.
- `Dynamics.IsInvariantRotationalCurve`, `Dynamics.invariantRotationalCurveUnion`,
  `Dynamics.diophantineRotationalCurveUnion`,
  `Dynamics.isInvariantRotationalCurve_integrableTwist`,
  `Dynamics.volume_invariantRotationalCurveUnion_pos_of_integrable`,
  `Dynamics.not_exists_isInvariantRotationalCurve_verticalShift`: invariant rotational curves on
  the cylinder cover `ℝ × ℝ`.
- `Dynamics.signedCurvature2D`, `Dynamics.IsStrictlyConvexBilliardCurve`,
  `Dynamics.lazutkinPerimeter`, `Dynamics.lazutkinArcCoord`, `Dynamics.lazutkinHeight`,
  `Dynamics.IsBilliardCollisionPair`, `Dynamics.IsBilliardWhisperingCurve`,
  `Dynamics.unitCircleBilliard`, `Dynamics.isStrictlyConvexBilliardCurve_unitCircle`,
  `Dynamics.lazutkinPerimeter_pos`, `Dynamics.strictMono_lazutkinArcCoord`,
  `Dynamics.lazutkinArcCoord_add_period`, `Dynamics.isBilliardWhisperingCurve_unitCircle`:
  Lazutkin coordinates and whispering-gallery caustics for strictly convex planar billiards.
-/

@[expose] public section

namespace Dynamics

open Filter Function MeasureTheory Set Topology
open scoped ENNReal RealInnerProductSpace

/-! ### 1D Diophantine rotation numbers and positive-measure Cantor set -/

section DiophantineRotNum

/-- A real rotation number `ω : ℝ` is `(γ, τ)`-Diophantine if `0 < γ`, `1 < τ`, and
`γ / q ^ (τ + 1) ≤ |ω - p / q|` for every integer `p : ℤ` and positive integer `q : ℕ`. -/
def IsDiophantineRotNum (ω γ τ : ℝ) : Prop :=
  0 < γ ∧ 1 < τ ∧
    ∀ (p : ℤ) (q : ℕ), 1 ≤ q → γ / (q : ℝ) ^ (τ + 1) ≤ |ω - (p : ℝ) / (q : ℝ)|

/-- Definitional equality for `IsDiophantineRotNum`. -/
lemma isDiophantineRotNum_def (ω γ τ : ℝ) :
    IsDiophantineRotNum ω γ τ =
      (0 < γ ∧ 1 < τ ∧
        ∀ (p : ℤ) (q : ℕ), 1 ≤ q → γ / (q : ℝ) ^ (τ + 1) ≤ |ω - (p : ℝ) / (q : ℝ)|) :=
  rfl

/-- Unfolding characterization of `Dynamics.IsDiophantineRotNum`. -/
@[simp, grind =]
lemma isDiophantineRotNum_iff {ω γ τ : ℝ} :
    IsDiophantineRotNum ω γ τ ↔
      0 < γ ∧ 1 < τ ∧
        ∀ (p : ℤ) (q : ℕ), 1 ≤ q → γ / (q : ℝ) ^ (τ + 1) ≤ |ω - (p : ℝ) / (q : ℝ)| :=
  Iff.rfl

/-- Strict positivity `0 < γ` of the Diophantine constant. -/
lemma IsDiophantineRotNum.gamma_pos {ω γ τ : ℝ} (h : IsDiophantineRotNum ω γ τ) : 0 < γ :=
  h.1

/-- Strict lower bound `1 < τ` on the Diophantine exponent. -/
lemma IsDiophantineRotNum.one_lt_tau {ω γ τ : ℝ} (h : IsDiophantineRotNum ω γ τ) : 1 < τ :=
  h.2.1

/-- Small-divisor lower bound `γ / q ^ (τ + 1) ≤ |ω - p / q|` for `1 ≤ q`. -/
lemma IsDiophantineRotNum.bound {ω γ τ : ℝ} (h : IsDiophantineRotNum ω γ τ)
    (p : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    γ / (q : ℝ) ^ (τ + 1) ≤ |ω - (p : ℝ) / (q : ℝ)| :=
  h.2.2 p q hq

/-- The set of `(γ, τ)`-Diophantine rotation numbers in `ℝ`. -/
def diophantineRotSet (γ τ : ℝ) : Set ℝ :=
  {ω : ℝ | IsDiophantineRotNum ω γ τ}

/-- Definitional equality for `diophantineRotSet`. -/
lemma diophantineRotSet_def (γ τ : ℝ) :
    diophantineRotSet γ τ = {ω : ℝ | IsDiophantineRotNum ω γ τ} :=
  rfl

/-- Membership characterization for `Dynamics.diophantineRotSet`. -/
@[simp, grind =]
lemma mem_diophantineRotSet_iff {ω γ τ : ℝ} :
    ω ∈ diophantineRotSet γ τ ↔ IsDiophantineRotNum ω γ τ :=
  Iff.rfl

/-- For every `γ, τ : ℝ`, the set `diophantineRotSet γ τ` is closed in `ℝ`. -/
theorem isClosed_diophantineRotSet (γ τ : ℝ) : IsClosed (diophantineRotSet γ τ) := by
  by_cases hpar : 0 < γ ∧ 1 < τ
  · have heq : diophantineRotSet γ τ =
        ⋂ (p : ℤ) (q : ℕ) (_ : 1 ≤ q),
          {ω : ℝ | γ / (q : ℝ) ^ (τ + 1) ≤ |ω - (p : ℝ) / (q : ℝ)|} := by
      ext ω
      simp [diophantineRotSet_def, isDiophantineRotNum_iff, hpar.1, hpar.2]
    rw [heq]
    refine isClosed_iInter fun p ↦ isClosed_iInter fun q ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_le continuous_const
      (continuous_abs.comp (continuous_id.sub continuous_const))
  · have hempty : diophantineRotSet γ τ = ∅ := by
      ext ω
      simp only [mem_diophantineRotSet_iff, isDiophantineRotNum_iff, mem_empty_iff_false,
        iff_false, not_and]
      intro hγ hτ
      exact False.elim (hpar ⟨hγ, hτ⟩)
    rw [hempty]
    exact isClosed_empty

/-- For every `γ, τ : ℝ`, `diophantineRotSet γ τ` is Borel measurable. -/
theorem measurableSet_diophantineRotSet (γ τ : ℝ) : MeasurableSet (diophantineRotSet γ τ) :=
  (isClosed_diophantineRotSet γ τ).measurableSet

/-- Integer-translation invariance of `IsDiophantineRotNum`. -/
theorem isDiophantineRotNum_add_int {ω γ τ : ℝ} (h : IsDiophantineRotNum ω γ τ) (n : ℤ) :
    IsDiophantineRotNum (ω + n) γ τ := by
  refine ⟨h.gamma_pos, h.one_lt_tau, fun p q hq ↦ ?_⟩
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have hsub : |(ω + n) - (p : ℝ) / (q : ℝ)| = |ω - ((p - n * (q : ℤ) : ℤ) : ℝ) / (q : ℝ)| := by
    congr 1
    push_cast
    field_simp [hq_ne]
    ring
  rw [hsub]
  exact h.bound (p - n * (q : ℤ)) hq

/-- Equivalence `IsDiophantineRotNum (ω + n) γ τ ↔ IsDiophantineRotNum ω γ τ` for `n : ℤ`. -/
theorem isDiophantineRotNum_add_int_iff {ω γ τ : ℝ} (n : ℤ) :
    IsDiophantineRotNum (ω + n) γ τ ↔ IsDiophantineRotNum ω γ τ := by
  refine ⟨fun h ↦ ?_, fun h ↦ isDiophantineRotNum_add_int h n⟩
  simpa using isDiophantineRotNum_add_int h (-n)

/-- No rational number `p / q` (`1 ≤ q`) belongs to `diophantineRotSet γ τ`. -/
theorem not_isDiophantineRotNum_rat (p : ℤ) {q : ℕ} (hq : 1 ≤ q) (γ τ : ℝ) :
    ¬ IsDiophantineRotNum ((p : ℝ) / (q : ℝ)) γ τ := by
  intro h
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hpos : 0 < γ / (q : ℝ) ^ (τ + 1) :=
    div_pos h.gamma_pos (Real.rpow_pos_of_pos hq_pos _)
  have hb := h.bound p hq
  rw [sub_self, abs_zero] at hb
  linarith

/-- Every `(γ, τ)`-Diophantine set has empty interior (hence is nowhere dense). -/
theorem interior_diophantineRotSet_eq_empty (γ τ : ℝ) :
    interior (diophantineRotSet γ τ) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro ω hω
  obtain ⟨r, hr⟩ := Rat.denseRange_cast.exists_mem_open isOpen_interior ⟨ω, hω⟩
  have hmem : (r : ℝ) ∈ diophantineRotSet γ τ := interior_subset hr
  rw [mem_diophantineRotSet_iff, Rat.cast_def] at hmem
  exact not_isDiophantineRotNum_rat r.num r.pos γ τ hmem

/-- Denominator-`q` resonant interval union around rationals `p / q` meeting `[a - γ, b + γ]`. -/
private noncomputable def diophantineResonantLayer (a b γ τ : ℝ) (q : ℕ) : Set ℝ :=
  if 1 ≤ q then
    ⋃ p ∈ Finset.Icc ⌊(a - γ) * (q : ℝ)⌋ ⌈(b + γ) * (q : ℝ)⌉,
      Metric.ball ((p : ℝ) / (q : ℝ)) (γ / (q : ℝ) ^ (τ + 1))
  else ∅

/-- Every point of `[a, b] \ diophantineRotSet γ τ` lies in `⋃ q, diophantineResonantLayer`. -/
private lemma diff_diophantineRotSet_subset_iUnion {a b γ τ : ℝ} (hγ : 0 < γ) (hτ : 1 < τ) :
    Set.Icc a b \ diophantineRotSet γ τ ⊆ ⋃ q : ℕ, diophantineResonantLayer a b γ τ q := by
  intro ω ⟨hω_ab, hω_not⟩
  simp only [mem_diophantineRotSet_iff, isDiophantineRotNum_iff, hγ, hτ, true_and,
    not_forall, not_le] at hω_not
  obtain ⟨p, q, hq, hlt⟩ := hω_not
  refine mem_iUnion.mpr ⟨q, ?_⟩
  simp only [diophantineResonantLayer, hq, ↓reduceIte, mem_iUnion, exists_prop, Metric.mem_ball,
    Real.dist_eq]
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hpow_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (τ + 1) :=
    Real.one_le_rpow hq_ge1 (by linarith)
  have hδ_le : γ / (q : ℝ) ^ (τ + 1) ≤ γ :=
    div_le_self hγ.le hpow_ge1
  have habs := abs_lt.mp hlt
  have hp_lo : (a - γ) * (q : ℝ) ≤ (p : ℝ) := by
    have h1 : a - γ < (p : ℝ) / (q : ℝ) := by linarith [hω_ab.1]
    exact ((lt_div_iff₀ hq_pos).mp h1).le
  have hp_hi : (p : ℝ) ≤ (b + γ) * (q : ℝ) := by
    have h1 : (p : ℝ) / (q : ℝ) < b + γ := by linarith [hω_ab.2]
    exact ((div_lt_iff₀ hq_pos).mp h1).le
  have hfl : ⌊(a - γ) * (q : ℝ)⌋ ≤ p := by
    exact_mod_cast Int.floor_le ((a - γ) * (q : ℝ)) |>.trans hp_lo
  have hcl : p ≤ ⌈(b + γ) * (q : ℝ)⌉ := by
    exact_mod_cast hp_hi.trans (Int.le_ceil ((b + γ) * (q : ℝ)))
  exact ⟨p, Finset.mem_Icc.mpr ⟨hfl, hcl⟩, hlt⟩

/-- Volume bound for a single denominator layer `diophantineResonantLayer a b γ τ q`. -/
private lemma volume_diophantineResonantLayer_le {a b γ τ : ℝ} (hab : a ≤ b) (hγ : 0 < γ)
    (q : ℕ) :
    volume (diophantineResonantLayer a b γ τ q) ≤
      ENNReal.ofReal (2 * γ * (b - a + 2 * γ + 3) * ((q : ℝ) ^ τ)⁻¹) := by
  by_cases hq : 1 ≤ q
  · simp only [diophantineResonantLayer, hq, ↓reduceIte]
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    set δ : ℝ := γ / (q : ℝ) ^ (τ + 1)
    have hδ_pos : 0 < δ := div_pos hγ (Real.rpow_pos_of_pos hq_pos _)
    set P : Finset ℤ := Finset.Icc ⌊(a - γ) * (q : ℝ)⌋ ⌈(b + γ) * (q : ℝ)⌉
    have hball_vol : ∀ p ∈ P, volume (Metric.ball ((p : ℝ) / (q : ℝ)) δ) =
      ENNReal.ofReal (2 * δ) := by
      intro p _
      rw [Real.ball_eq_Ioo, Real.volume_Ioo]
      congr 1
      ring
    have hunion_le : volume (⋃ p ∈ P, Metric.ball ((p : ℝ) / (q : ℝ)) δ) ≤
        (P.card : ℝ≥0∞) * ENNReal.ofReal (2 * δ) := by
      calc volume (⋃ p ∈ P, Metric.ball ((p : ℝ) / (q : ℝ)) δ)
          ≤ ∑ p ∈ P, volume (Metric.ball ((p : ℝ) / (q : ℝ)) δ) := measure_biUnion_finset_le P _
        _ = ∑ _p ∈ P, ENNReal.ofReal (2 * δ) := Finset.sum_congr rfl hball_vol
        _ = (P.card : ℝ≥0∞) * ENNReal.ofReal (2 * δ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (P.card : ℝ) ≤ (b - a + 2 * γ + 3) * (q : ℝ) := by
      have hceil : (⌈(b + γ) * (q : ℝ)⌉ : ℝ) ≤ (b + γ) * (q : ℝ) + 1 :=
        (Int.ceil_lt_add_one _).le
      have hfloor : (a - γ) * (q : ℝ) - 1 ≤ (⌊(a - γ) * (q : ℝ)⌋ : ℝ) :=
        (Int.sub_one_lt_floor _).le
      have hnonneg_diff : (0 : ℤ) ≤ ⌈(b + γ) * (q : ℝ)⌉ + 1 - ⌊(a - γ) * (q : ℝ)⌋ := by
        have hreal : (0 : ℝ) ≤ ((⌈(b + γ) * (q : ℝ)⌉ + 1 - ⌊(a - γ) * (q : ℝ)⌋ : ℤ) : ℝ) := by
          push_cast
          have hfl : (⌊(a - γ) * (q : ℝ)⌋ : ℝ) ≤ (a - γ) * (q : ℝ) := Int.floor_le _
          have hcl : (b + γ) * (q : ℝ) ≤ (⌈(b + γ) * (q : ℝ)⌉ : ℝ) := Int.le_ceil _
          nlinarith
        exact_mod_cast hreal
      have hcard_int : (P.card : ℝ) =
          ((⌈(b + γ) * (q : ℝ)⌉ + 1 - ⌊(a - γ) * (q : ℝ)⌋ : ℤ) : ℝ) := by
        simp only [P, Int.card_Icc]
        exact_mod_cast Int.toNat_of_nonneg hnonneg_diff
      push_cast at hcard_int
      have hstep : (P.card : ℝ) ≤ (b - a + 2 * γ) * (q : ℝ) + 3 := by linarith
      have h3 : (3 : ℝ) ≤ 3 * (q : ℝ) := by linarith
      linarith
    have hprod_le : (P.card : ℝ) * (2 * δ) ≤
        2 * γ * (b - a + 2 * γ + 3) * ((q : ℝ) ^ τ)⁻¹ := by
      have hsplit : (q : ℝ) ^ (τ + 1) = (q : ℝ) ^ τ * (q : ℝ) :=
        Real.rpow_add_one hq_pos.ne' τ
      have hterm : (b - a + 2 * γ + 3) * (q : ℝ) * (2 * δ) =
          2 * γ * (b - a + 2 * γ + 3) * ((q : ℝ) ^ τ)⁻¹ := by
        dsimp only [δ]
        rw [hsplit]
        field_simp [hq_pos.ne', (Real.rpow_pos_of_pos hq_pos τ).ne']
      calc (P.card : ℝ) * (2 * δ)
          ≤ ((b - a + 2 * γ + 3) * (q : ℝ)) * (2 * δ) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 2 * γ * (b - a + 2 * γ + 3) * ((q : ℝ) ^ τ)⁻¹ := hterm
    calc volume (⋃ p ∈ P, Metric.ball ((p : ℝ) / (q : ℝ)) δ)
        ≤ (P.card : ℝ≥0∞) * ENNReal.ofReal (2 * δ) := hunion_le
      _ = ENNReal.ofReal ((P.card : ℝ) * (2 * δ)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (2 * γ * (b - a + 2 * γ + 3) * ((q : ℝ) ^ τ)⁻¹) :=
        ENNReal.ofReal_le_ofReal hprod_le
  · simp [diophantineResonantLayer, hq]

/-- Explicit upper bound on the Lebesgue measure of the non-Diophantine complement in `[a, b]`. -/
theorem volume_Icc_diff_diophantineRotSet_le {a b γ τ : ℝ} (hab : a ≤ b) (hγ : 0 < γ)
    (hτ : 1 < τ) :
    volume (Set.Icc a b \ diophantineRotSet γ τ) ≤
      ENNReal.ofReal (2 * γ * (b - a + 2 * γ + 3) * ∑' q : ℕ, ((q : ℝ) ^ τ)⁻¹) := by
  have hsum : Summable (fun q : ℕ ↦ ((q : ℝ) ^ τ)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hτ
  have hsum_scaled : Summable (fun q : ℕ ↦ 2 * γ * (b - a + 2 * γ + 3) * ((q : ℝ) ^ τ)⁻¹) :=
    hsum.mul_left _
  have hnonneg : ∀ q : ℕ, 0 ≤ 2 * γ * (b - a + 2 * γ + 3) * ((q : ℝ) ^ τ)⁻¹ := by
    intro q
    have h1 : 0 ≤ b - a + 2 * γ + 3 := by linarith
    have h2 : 0 ≤ ((q : ℝ) ^ τ)⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    positivity
  calc volume (Set.Icc a b \ diophantineRotSet γ τ)
      ≤ volume (⋃ q : ℕ, diophantineResonantLayer a b γ τ q) :=
        measure_mono (diff_diophantineRotSet_subset_iUnion hγ hτ)
    _ ≤ ∑' q : ℕ, volume (diophantineResonantLayer a b γ τ q) :=
        measure_iUnion_le _
    _ ≤ ∑' q : ℕ, ENNReal.ofReal (2 * γ * (b - a + 2 * γ + 3) * ((q : ℝ) ^ τ)⁻¹) :=
        tsum_le_tsum (volume_diophantineResonantLayer_le hab hγ)
    _ = ENNReal.ofReal (∑' q : ℕ, 2 * γ * (b - a + 2 * γ + 3) * ((q : ℝ) ^ τ)⁻¹) :=
        (ENNReal.ofReal_tsum_of_nonneg hnonneg hsum_scaled).symm
    _ = ENNReal.ofReal (2 * γ * (b - a + 2 * γ + 3) * ∑' q : ℕ, ((q : ℝ) ^ τ)⁻¹) := by
        rw [tsum_mul_left]

/-- **Positive Lebesgue measure of Diophantine rotation numbers.** For every `a < b` and every
`τ > 1`, there exists `γ > 0` such that `Set.Icc a b ∩ diophantineRotSet γ τ` has strictly
positive 1D Lebesgue measure. -/
theorem exists_gamma_volume_diophantineRotSet_inter_Icc_pos {a b τ : ℝ}
    (hab : a < b) (hτ : 1 < τ) :
    ∃ γ : ℝ, 0 < γ ∧ 0 < volume (Set.Icc a b ∩ diophantineRotSet γ τ) := by
  set S : ℝ := ∑' q : ℕ, ((q : ℝ) ^ τ)⁻¹
  have hS_nonneg : 0 ≤ S :=
    tsum_nonneg fun q ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  set denom : ℝ := 4 * (b - a + 5) * (S + 1)
  have hdenom_pos : 0 < denom := by
    have h1 : 0 < b - a + 5 := by linarith
    have h2 : 0 < S + 1 := by linarith
    positivity
  set γ : ℝ := min 1 ((b - a) / denom)
  have hγ_pos : 0 < γ := lt_min zero_lt_one (div_pos (sub_pos.mpr hab) hdenom_pos)
  have hγ_le_one : γ ≤ 1 := min_le_left _ _
  have hγ_le_div : γ ≤ (b - a) / denom := min_le_right _ _
  have hbound_lt : 2 * γ * (b - a + 2 * γ + 3) * S < b - a := by
    have hfac1 : 0 ≤ b - a + 2 * γ + 3 := by linarith
    have hfac2 : b - a + 2 * γ + 3 ≤ b - a + 5 := by linarith
    have hstep1 : 2 * γ * (b - a + 2 * γ + 3) * S ≤ 2 * γ * (b - a + 5) * (S + 1) := by
      calc 2 * γ * (b - a + 2 * γ + 3) * S
          ≤ 2 * γ * (b - a + 5) * S := by gcongr
        _ ≤ 2 * γ * (b - a + 5) * (S + 1) := by gcongr; linarith
    have hstep2 : 2 * γ * (b - a + 5) * (S + 1) ≤ (b - a) / 2 := by
      have hmul : γ * denom ≤ b - a := (le_div_iff₀ hdenom_pos).mp hγ_le_div
      dsimp only [denom] at hmul
      linarith
    linarith
  have hdiff_lt : volume (Set.Icc a b \ diophantineRotSet γ τ) < volume (Set.Icc a b) := by
    calc volume (Set.Icc a b \ diophantineRotSet γ τ)
        ≤ ENNReal.ofReal (2 * γ * (b - a + 2 * γ + 3) * S) :=
          volume_Icc_diff_diophantineRotSet_le hab.le hγ_pos hτ
      _ < ENNReal.ofReal (b - a) :=
          (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hab)).mpr hbound_lt
      _ = volume (Set.Icc a b) := Real.volume_Icc.symm
  have hsplit : volume (Set.Icc a b ∩ diophantineRotSet γ τ) +
      volume (Set.Icc a b \ diophantineRotSet γ τ) = volume (Set.Icc a b) :=
    measure_inter_add_sdiff (Set.Icc a b) (measurableSet_diophantineRotSet γ τ)
  refine ⟨γ, hγ_pos, ?_⟩
  by_contra hnot_pos
  rw [not_lt, nonpos_iff_eq_zero] at hnot_pos
  rw [hnot_pos, zero_add] at hsplit
  exact hdiff_lt.ne hsplit

/-- Positive Lebesgue measure of Diophantine rotation numbers inside any open interval `(a, b)`. -/
theorem exists_gamma_volume_diophantineRotSet_inter_Ioo_pos {a b τ : ℝ}
    (hab : a < b) (hτ : 1 < τ) :
    ∃ γ : ℝ, 0 < γ ∧ 0 < volume (Set.Ioo a b ∩ diophantineRotSet γ τ) := by
  set a' : ℝ := a + (b - a) / 4
  set b' : ℝ := b - (b - a) / 4
  have ha'b' : a' < b' := by dsimp only [a', b']; linarith
  have hsub : Set.Icc a' b' ⊆ Set.Ioo a b := by
    intro x hx
    dsimp only [a', b'] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨γ, hγ, hpos⟩ := exists_gamma_volume_diophantineRotSet_inter_Icc_pos ha'b' hτ
  exact ⟨γ, hγ, hpos.trans_le (measure_mono (Set.inter_subset_inter_left _ hsub))⟩

/-- Every nonempty open interval `(a, b)` contains a `(γ, τ)`-Diophantine rotation number for
every `τ > 1`. -/
theorem exists_isDiophantineRotNum_mem_Ioo {a b τ : ℝ} (hab : a < b) (hτ : 1 < τ) :
    ∃ (γ : ℝ) (ω : ℝ), ω ∈ Set.Ioo a b ∧ IsDiophantineRotNum ω γ τ := by
  obtain ⟨γ, _, hpos⟩ := exists_gamma_volume_diophantineRotSet_inter_Ioo_pos hab hτ
  obtain ⟨ω, hω_mem, hω_dio⟩ := nonempty_of_measure_ne_zero hpos.ne'
  exact ⟨γ, ω, hω_mem, hω_dio⟩

end DiophantineRotNum

/-! ### Invariant rotational curves for cylinder twist maps -/

section InvariantRotationalCurve

/-- A `C¹` graph `{(x, u x) : x ∈ ℝ}` with `C¹` orientation-preserving circle lift `ψ : ℝ → ℝ`
is an **invariant rotational curve** of `F : ℝ × ℝ → ℝ × ℝ` in the strip `ℝ × (a, b)` with
rotation number `ω` if `u` is `2π`-periodic with values in `(a, b)`, `ψ (x + 2π) = ψ x + 2π`,
`StrictMono ψ`, and `F (ψ x, u (ψ x)) = (ψ (x + 2π ω), u (ψ (x + 2π ω)))` for all `x : ℝ`. -/
def IsInvariantRotationalCurve (F : ℝ × ℝ → ℝ × ℝ) (a b ω : ℝ) (u ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 u ∧ ContDiff ℝ 1 ψ ∧
    (∀ x : ℝ, u (x + 2 * Real.pi) = u x) ∧
    (∀ x : ℝ, ψ (x + 2 * Real.pi) = ψ x + 2 * Real.pi) ∧
    StrictMono ψ ∧
    (∀ x : ℝ, u x ∈ Set.Ioo a b) ∧
    ∀ x : ℝ, F (ψ x, u (ψ x)) = (ψ (x + 2 * Real.pi * ω), u (ψ (x + 2 * Real.pi * ω)))

/-- Definitional equality for `IsInvariantRotationalCurve`. -/
lemma isInvariantRotationalCurve_def (F : ℝ × ℝ → ℝ × ℝ) (a b ω : ℝ) (u ψ : ℝ → ℝ) :
    IsInvariantRotationalCurve F a b ω u ψ =
      (ContDiff ℝ 1 u ∧ ContDiff ℝ 1 ψ ∧
        (∀ x : ℝ, u (x + 2 * Real.pi) = u x) ∧
        (∀ x : ℝ, ψ (x + 2 * Real.pi) = ψ x + 2 * Real.pi) ∧
        StrictMono ψ ∧
        (∀ x : ℝ, u x ∈ Set.Ioo a b) ∧
        ∀ x : ℝ, F (ψ x, u (ψ x)) = (ψ (x + 2 * Real.pi * ω), u (ψ (x + 2 * Real.pi * ω)))) :=
  rfl

/-- Unfolding characterization of `Dynamics.IsInvariantRotationalCurve`. -/
@[simp, grind =]
lemma isInvariantRotationalCurve_iff {F : ℝ × ℝ → ℝ × ℝ} {a b ω : ℝ} {u ψ : ℝ → ℝ} :
    IsInvariantRotationalCurve F a b ω u ψ ↔
      ContDiff ℝ 1 u ∧ ContDiff ℝ 1 ψ ∧
        (∀ x : ℝ, u (x + 2 * Real.pi) = u x) ∧
        (∀ x : ℝ, ψ (x + 2 * Real.pi) = ψ x + 2 * Real.pi) ∧
        StrictMono ψ ∧
        (∀ x : ℝ, u x ∈ Set.Ioo a b) ∧
        ∀ x : ℝ, F (ψ x, u (ψ x)) = (ψ (x + 2 * Real.pi * ω), u (ψ (x + 2 * Real.pi * ω))) :=
  Iff.rfl

/-- `C¹` regularity of the graph function `u`. -/
lemma IsInvariantRotationalCurve.contDiff_graph {F : ℝ × ℝ → ℝ × ℝ} {a b ω : ℝ} {u ψ : ℝ → ℝ}
    (h : IsInvariantRotationalCurve F a b ω u ψ) : ContDiff ℝ 1 u :=
  h.1

/-- `C¹` regularity of the conjugating circle lift `ψ`. -/
lemma IsInvariantRotationalCurve.contDiff_conj {F : ℝ × ℝ → ℝ × ℝ} {a b ω : ℝ} {u ψ : ℝ → ℝ}
    (h : IsInvariantRotationalCurve F a b ω u ψ) : ContDiff ℝ 1 ψ :=
  h.2.1

/-- `2π`-periodicity of the graph function `u`. -/
lemma IsInvariantRotationalCurve.graph_add_two_pi {F : ℝ × ℝ → ℝ × ℝ} {a b ω : ℝ} {u ψ : ℝ → ℝ}
    (h : IsInvariantRotationalCurve F a b ω u ψ) (x : ℝ) : u (x + 2 * Real.pi) = u x :=
  h.2.2.1 x

/-- Degree-one `2π`-equivariance of the circle lift `ψ`. -/
lemma IsInvariantRotationalCurve.conj_add_two_pi {F : ℝ × ℝ → ℝ × ℝ} {a b ω : ℝ} {u ψ : ℝ → ℝ}
    (h : IsInvariantRotationalCurve F a b ω u ψ) (x : ℝ) :
    ψ (x + 2 * Real.pi) = ψ x + 2 * Real.pi :=
  h.2.2.2.1 x

/-- Strict monotonicity of the circle lift `ψ`. -/
lemma IsInvariantRotationalCurve.strictMono_conj {F : ℝ × ℝ → ℝ × ℝ} {a b ω : ℝ} {u ψ : ℝ → ℝ}
    (h : IsInvariantRotationalCurve F a b ω u ψ) : StrictMono ψ :=
  h.2.2.2.2.1

/-- Containment `u x ∈ (a, b)` of the invariant rotational graph. -/
lemma IsInvariantRotationalCurve.graph_mem_Ioo {F : ℝ × ℝ → ℝ × ℝ} {a b ω : ℝ} {u ψ : ℝ → ℝ}
    (h : IsInvariantRotationalCurve F a b ω u ψ) (x : ℝ) : u x ∈ Set.Ioo a b :=
  h.2.2.2.2.2.1 x

/-- Conjugacy identity `F (ψ x, u (ψ x)) = (ψ (x + 2π ω), u (ψ (x + 2π ω)))`. -/
lemma IsInvariantRotationalCurve.conjugacy {F : ℝ × ℝ → ℝ × ℝ} {a b ω : ℝ} {u ψ : ℝ → ℝ}
    (h : IsInvariantRotationalCurve F a b ω u ψ) (x : ℝ) :
    F (ψ x, u (ψ x)) = (ψ (x + 2 * Real.pi * ω), u (ψ (x + 2 * Real.pi * ω))) :=
  h.2.2.2.2.2.2 x

/-- The union in `ℝ × ℝ` of all invariant rotational curves of `F` in the strip `ℝ × (a, b)`. -/
def invariantRotationalCurveUnion (F : ℝ × ℝ → ℝ × ℝ) (a b : ℝ) : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | ∃ (ω : ℝ) (u ψ : ℝ → ℝ), IsInvariantRotationalCurve F a b ω u ψ ∧ z.2 = u z.1}

/-- Definitional equality for `invariantRotationalCurveUnion`. -/
lemma invariantRotationalCurveUnion_def (F : ℝ × ℝ → ℝ × ℝ) (a b : ℝ) :
    invariantRotationalCurveUnion F a b =
      {z : ℝ × ℝ | ∃ (ω : ℝ) (u ψ : ℝ → ℝ),
        IsInvariantRotationalCurve F a b ω u ψ ∧ z.2 = u z.1} :=
  rfl

/-- Membership characterization for `Dynamics.invariantRotationalCurveUnion`. -/
@[simp, grind =]
lemma mem_invariantRotationalCurveUnion_iff {F : ℝ × ℝ → ℝ × ℝ} {a b : ℝ} {z : ℝ × ℝ} :
    z ∈ invariantRotationalCurveUnion F a b ↔
      ∃ (ω : ℝ) (u ψ : ℝ → ℝ), IsInvariantRotationalCurve F a b ω u ψ ∧ z.2 = u z.1 :=
  Iff.rfl

/-- The union in `ℝ × ℝ` of all `(γ, τ)`-Diophantine invariant rotational curves of `F` in the
strip `ℝ × (a, b)`. -/
def diophantineRotationalCurveUnion (F : ℝ × ℝ → ℝ × ℝ) (a b γ τ : ℝ) : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | ∃ (ω : ℝ) (u ψ : ℝ → ℝ),
    IsDiophantineRotNum ω γ τ ∧ IsInvariantRotationalCurve F a b ω u ψ ∧ z.2 = u z.1}

/-- Definitional equality for `diophantineRotationalCurveUnion`. -/
lemma diophantineRotationalCurveUnion_def (F : ℝ × ℝ → ℝ × ℝ) (a b γ τ : ℝ) :
    diophantineRotationalCurveUnion F a b γ τ =
      {z : ℝ × ℝ | ∃ (ω : ℝ) (u ψ : ℝ → ℝ),
        IsDiophantineRotNum ω γ τ ∧ IsInvariantRotationalCurve F a b ω u ψ ∧ z.2 = u z.1} :=
  rfl

/-- Membership characterization for `Dynamics.diophantineRotationalCurveUnion`. -/
@[simp, grind =]
lemma mem_diophantineRotationalCurveUnion_iff {F : ℝ × ℝ → ℝ × ℝ} {a b γ τ : ℝ} {z : ℝ × ℝ} :
    z ∈ diophantineRotationalCurveUnion F a b γ τ ↔
      ∃ (ω : ℝ) (u ψ : ℝ → ℝ),
        IsDiophantineRotNum ω γ τ ∧ IsInvariantRotationalCurve F a b ω u ψ ∧ z.2 = u z.1 :=
  Iff.rfl

/-- Every `(γ, τ)`-Diophantine invariant rotational curve point belongs to
`invariantRotationalCurveUnion`. -/
lemma diophantineRotationalCurveUnion_subset_invariantRotationalCurveUnion
    (F : ℝ × ℝ → ℝ × ℝ) (a b γ τ : ℝ) :
    diophantineRotationalCurveUnion F a b γ τ ⊆ invariantRotationalCurveUnion F a b := by
  rintro z ⟨ω, u, ψ, _, hcurve, hz⟩
  exact ⟨ω, u, ψ, hcurve, hz⟩

/-- **Integrable twist base case.** For any integrable twist map `(x, y) ↦ (x + α y, y)` and any
level `y₀ ∈ (a, b)` with `2π ω = α y₀`, the horizontal circle `u ≡ y₀` with identity lift
`ψ = id` is an invariant rotational curve with rotation number `ω`. -/
theorem isInvariantRotationalCurve_integrableTwist (α : ℝ → ℝ) {a b y₀ ω : ℝ}
    (hy₀ : y₀ ∈ Set.Ioo a b) (hω : 2 * Real.pi * ω = α y₀) :
    IsInvariantRotationalCurve (fun z : ℝ × ℝ ↦ (z.1 + α z.2, z.2))
      a b ω (fun _ ↦ y₀) id := by
  refine ⟨contDiff_const, contDiff_id, fun _ ↦ rfl, fun _ ↦ rfl, strictMono_id,
    fun _ ↦ hy₀, fun x ↦ ?_⟩
  simp only [id_eq]
  ext <;> simp [hω]

/-- **Positive 2D Lebesgue measure of Diophantine invariant circles for integrable twist.** For
every `a < b` and `τ > 1`, there exists `γ > 0` such that the union of `(γ, τ)`-Diophantine
invariant rotational curves of `chirikovStandardMap 0` inside `[0, 2π] × [a, b]` has strictly
positive 2D Lebesgue measure. -/
theorem exists_gamma_volume_diophantineRotationalCurveUnion_pos_of_integrable
    {a b τ : ℝ} (hab : a < b) (hτ : 1 < τ) :
    ∃ γ : ℝ, 0 < γ ∧
      0 < volume ((Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc a b) ∩
        diophantineRotationalCurveUnion (chirikovStandardMap 0) a b γ τ) := by
  set a' : ℝ := a + (b - a) / 4
  set b' : ℝ := b - (b - a) / 4
  have ha'b' : a' < b' := by dsimp only [a', b']; linarith
  have htwo_pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hdiv_lt : a' / (2 * Real.pi) < b' / (2 * Real.pi) :=
    div_lt_div_of_pos_right ha'b' htwo_pi
  obtain ⟨γ, hγ, hpos_dio⟩ := exists_gamma_volume_diophantineRotSet_inter_Icc_pos hdiv_lt hτ
  set D : Set ℝ := Set.Icc (a' / (2 * Real.pi)) (b' / (2 * Real.pi)) ∩ diophantineRotSet γ τ
  set E : Set ℝ := (fun ω : ℝ ↦ 2 * Real.pi * ω) '' D
  have hE_sub_Ioo : E ⊆ Set.Ioo a b := by
    rintro y ⟨ω, ⟨hω_ab, _⟩, rfl⟩
    have h1 : a' ≤ 2 * Real.pi * ω := by
      have := (div_le_iff₀ htwo_pi).mp hω_ab.1
      linarith
    have h2 : 2 * Real.pi * ω ≤ b' := by
      have := (le_div_iff₀ htwo_pi).mp hω_ab.2
      linarith
    dsimp only [a', b'] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hbox_sub : Set.Icc 0 (2 * Real.pi) ×ˢ E ⊆
      (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc a b) ∩
        diophantineRotationalCurveUnion (chirikovStandardMap 0) a b γ τ := by
    rintro ⟨x, y⟩ ⟨hx, ⟨ω, ⟨hω_ab, hω_dio⟩, rfl⟩⟩
    have hy_Ioo : 2 * Real.pi * ω ∈ Set.Ioo a b :=
      hE_sub_Ioo ⟨ω, ⟨hω_ab, hω_dio⟩, rfl⟩
    have hcurve : IsInvariantRotationalCurve (chirikovStandardMap 0) a b ω
        (fun _ ↦ 2 * Real.pi * ω) id := by
      have h0 : chirikovStandardMap 0 = fun z : ℝ × ℝ ↦ (z.1 + z.2, z.2) := by
        ext z <;> simp
      rw [h0]
      exact isInvariantRotationalCurve_integrableTwist id hy_Ioo rfl
    exact ⟨⟨hx, Set.Ioo_subset_Icc_self hy_Ioo⟩,
      ⟨ω, fun _ ↦ 2 * Real.pi * ω, id, hω_dio, hcurve, rfl⟩⟩
  have hE_vol : 0 < volume E := by
    have himg : E = (fun y : ℝ ↦ (2 * Real.pi)⁻¹ * y) ⁻¹' D := by
      ext y
      simp only [E, Set.mem_image, Set.mem_preimage]
      refine ⟨?_, fun hy ↦ ⟨(2 * Real.pi)⁻¹ * y, hy, by field_simp [htwo_pi.ne']⟩⟩
      rintro ⟨ω, hω, rfl⟩
      have hmul : (2 * Real.pi)⁻¹ * (2 * Real.pi * ω) = ω := by field_simp [htwo_pi.ne']
      rwa [hmul]
    rw [himg, Real.volume_preimage_mul_left (inv_ne_zero htwo_pi.ne')]
    have habs : |(2 * Real.pi)⁻¹⁻¹| = 2 * Real.pi := by
      rw [inv_inv, abs_of_pos htwo_pi]
    rw [habs]
    exact ENNReal.mul_pos ((ENNReal.ofReal_pos.mpr htwo_pi).ne') hpos_dio.ne'
  have hbox_vol : 0 < volume (Set.Icc 0 (2 * Real.pi) ×ˢ E) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero]
    exact ENNReal.mul_pos ((ENNReal.ofReal_pos.mpr htwo_pi).ne') hE_vol.ne'
  exact ⟨γ, hγ, hbox_vol.trans_le (measure_mono hbox_sub)⟩

/-- **Positive 2D Lebesgue measure of invariant rotational curves for the integrable twist map.**
For every `a < b`, the union of invariant rotational curves of `chirikovStandardMap 0` inside
`[0, 2π] × [a, b]` has strictly positive 2D Lebesgue measure. -/
theorem volume_invariantRotationalCurveUnion_pos_of_integrable {a b : ℝ} (hab : a < b) :
    0 < volume ((Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc a b) ∩
      invariantRotationalCurveUnion (chirikovStandardMap 0) a b) := by
  obtain ⟨γ, _, hpos⟩ :=
    exists_gamma_volume_diophantineRotationalCurveUnion_pos_of_integrable hab one_lt_two
  exact hpos.trans_le (measure_mono (Set.inter_subset_inter_right _
    (diophantineRotationalCurveUnion_subset_invariantRotationalCurveUnion _ a b γ 2)))

/-- **Sharpness counterexample (non-exact vertical shift).** For any `ε ≠ 0`, the map
`F_shift (x, y) = (x + y, y + ε)` admits no invariant rotational curve for any strip `(a, b)` and
rotation number `ω`. -/
theorem not_exists_isInvariantRotationalCurve_verticalShift {ε : ℝ} (hε : ε ≠ 0) :
    ¬ ∃ (a b ω : ℝ) (u ψ : ℝ → ℝ),
      IsInvariantRotationalCurve (fun z : ℝ × ℝ ↦ (z.1 + z.2, z.2 + ε)) a b ω u ψ := by
  rintro ⟨a, b, ω, u, ψ, hcurve⟩
  have hstep : ∀ x : ℝ, u (ψ (x + 2 * Real.pi * ω)) = u (ψ x) + ε := fun x ↦
    (congrArg Prod.snd (hcurve.conjugacy x)).symm
  have hiter : ∀ n : ℕ, u (ψ ((n : ℝ) * (2 * Real.pi * ω))) = u (ψ 0) + (n : ℝ) * ε := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have harg : ((n + 1 : ℕ) : ℝ) * (2 * Real.pi * ω) =
          (n : ℝ) * (2 * Real.pi * ω) + 2 * Real.pi * ω := by
        push_cast
        ring
      rw [harg, hstep, ih]
      push_cast
      ring
  have hper_nat : ∀ (n : ℕ) (y : ℝ), u (y + (n : ℝ) * (2 * Real.pi)) = u y := by
    intro n y
    induction n with
    | zero => simp
    | succ n ih =>
      have harg : y + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (y + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast
        ring
      rw [harg, hcurve.graph_add_two_pi, ih]
  have hper_int : ∀ (k : ℤ) (y : ℝ), u (y + (k : ℝ) * (2 * Real.pi)) = u y := by
    intro k y
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · simpa using hper_nat n y
    · have h1 := hper_nat n (y - (n : ℝ) * (2 * Real.pi))
      have harg : y - (n : ℝ) * (2 * Real.pi) + (n : ℝ) * (2 * Real.pi) = y := by ring
      rw [harg] at h1
      simpa [sub_eq_add_neg, neg_mul] using h1.symm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcurve.contDiff_graph.continuous.continuousOn (s := Set.Icc 0 (2 * Real.pi)))
  have hbdd : ∀ y : ℝ, ‖u y‖ ≤ M := by
    intro y
    set k : ℤ := ⌊y / (2 * Real.pi)⌋
    set r : ℝ := y - (k : ℝ) * (2 * Real.pi)
    have hr_mem : r ∈ Set.Icc 0 (2 * Real.pi) := by
      have htwo_pi : 0 < 2 * Real.pi := Real.two_pi_pos
      have hfl1 : (k : ℝ) ≤ y / (2 * Real.pi) := Int.floor_le _
      have hfl2 : y / (2 * Real.pi) - 1 ≤ (k : ℝ) := (Int.sub_one_lt_floor _).le
      have h1 : (k : ℝ) * (2 * Real.pi) ≤ y := (le_div_iff₀ htwo_pi).mp hfl1
      have h2 : y - 2 * Real.pi ≤ (k : ℝ) * (2 * Real.pi) := by
        have hdiv : (y - 2 * Real.pi) / (2 * Real.pi) ≤ (k : ℝ) := by
          rw [sub_div, div_self htwo_pi.ne']
          exact hfl2
        have := (div_le_iff₀ htwo_pi).mp hdiv
        linarith
      dsimp only [r]
      exact ⟨by linarith, by linarith⟩
    have hy_eq : y = r + (k : ℝ) * (2 * Real.pi) := by dsimp only [r]; ring
    rw [hy_eq, hper_int]
    exact hM r hr_mem
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * M) / |ε|)
  have hN_mul : 2 * M < (N : ℝ) * |ε| := (div_lt_iff₀ (abs_pos.mpr hε)).mp hN
  have hval := hiter N
  have habs_eq : |(N : ℝ) * ε| = |u (ψ ((N : ℝ) * (2 * Real.pi * ω))) - u (ψ 0)| := by
    rw [hval]
    ring_nf
  have htri : |u (ψ ((N : ℝ) * (2 * Real.pi * ω))) - u (ψ 0)| ≤ 2 * M := by
    calc |u (ψ ((N : ℝ) * (2 * Real.pi * ω))) - u (ψ 0)|
        ≤ |u (ψ ((N : ℝ) * (2 * Real.pi * ω)))| + |u (ψ 0)| := abs_sub _ _
      _ ≤ M + M := add_le_add (hbdd _) (hbdd _)
      _ = 2 * M := by ring
  rw [abs_mul, Nat.abs_cast] at habs_eq
  linarith

end InvariantRotationalCurve

/-! ### Strictly convex planar billiard curves, Lazutkin coordinates, and circle caustics -/

section LazutkinBilliard

/-- Signed Euclidean curvature `κ(s) = x'(s) y''(s) - y'(s) x''(s)` of a planar curve
`γ : ℝ → EuclideanSpace ℝ (Fin 2)` at parameter `s`. -/
noncomputable def signedCurvature2D (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) : ℝ :=
  (deriv γ s).ofLp 0 * (deriv (deriv γ) s).ofLp 1 -
    (deriv γ s).ofLp 1 * (deriv (deriv γ) s).ofLp 0

/-- Definitional equality for `signedCurvature2D`. -/
lemma signedCurvature2D_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    signedCurvature2D γ s =
      (deriv γ s).ofLp 0 * (deriv (deriv γ) s).ofLp 1 -
        (deriv γ s).ofLp 1 * (deriv (deriv γ) s).ofLp 0 :=
  rfl

/-- Pointwise evaluation of `Dynamics.signedCurvature2D`. -/
@[simp, grind =]
lemma signedCurvature2D_apply (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    signedCurvature2D γ s =
      (deriv γ s).ofLp 0 * (deriv (deriv γ) s).ofLp 1 -
        (deriv γ s).ofLp 1 * (deriv (deriv γ) s).ofLp 0 :=
  rfl

/-- A `C^∞` unit-speed `L`-periodic planar curve `γ : ℝ → EuclideanSpace ℝ (Fin 2)` is a
**strictly convex billiard curve** if `0 < L`, `γ` is injective on `[0, L)`, its signed curvature
`signedCurvature2D γ s` is strictly positive everywhere, and every distinct boundary point
`γ s₂ ≠ γ s₁` lies strictly to the left of the positively oriented tangent line at `γ s₁`. -/
def IsStrictlyConvexBilliardCurve (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ) : Prop :=
  0 < L ∧ ContDiff ℝ (⊤ : ℕ∞) γ ∧ Function.Periodic γ L ∧
    (∀ s : ℝ, ‖deriv γ s‖ = 1) ∧
    Set.InjOn γ (Set.Ico 0 L) ∧
    (∀ s : ℝ, 0 < signedCurvature2D γ s) ∧
    ∀ s₁ s₂ : ℝ, γ s₁ ≠ γ s₂ →
      0 < (deriv γ s₁).ofLp 0 * (γ s₂ - γ s₁).ofLp 1 -
        (deriv γ s₁).ofLp 1 * (γ s₂ - γ s₁).ofLp 0

/-- Definitional equality for `IsStrictlyConvexBilliardCurve`. -/
lemma isStrictlyConvexBilliardCurve_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    IsStrictlyConvexBilliardCurve γ L =
      (0 < L ∧ ContDiff ℝ (⊤ : ℕ∞) γ ∧ Function.Periodic γ L ∧
        (∀ s : ℝ, ‖deriv γ s‖ = 1) ∧
        Set.InjOn γ (Set.Ico 0 L) ∧
        (∀ s : ℝ, 0 < signedCurvature2D γ s) ∧
        ∀ s₁ s₂ : ℝ, γ s₁ ≠ γ s₂ →
          0 < (deriv γ s₁).ofLp 0 * (γ s₂ - γ s₁).ofLp 1 -
            (deriv γ s₁).ofLp 1 * (γ s₂ - γ s₁).ofLp 0) :=
  rfl

/-- Unfolding characterization of `Dynamics.IsStrictlyConvexBilliardCurve`. -/
@[simp, grind =]
lemma isStrictlyConvexBilliardCurve_iff {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ} :
    IsStrictlyConvexBilliardCurve γ L ↔
      0 < L ∧ ContDiff ℝ (⊤ : ℕ∞) γ ∧ Function.Periodic γ L ∧
        (∀ s : ℝ, ‖deriv γ s‖ = 1) ∧
        Set.InjOn γ (Set.Ico 0 L) ∧
        (∀ s : ℝ, 0 < signedCurvature2D γ s) ∧
        ∀ s₁ s₂ : ℝ, γ s₁ ≠ γ s₂ →
          0 < (deriv γ s₁).ofLp 0 * (γ s₂ - γ s₁).ofLp 1 -
            (deriv γ s₁).ofLp 1 * (γ s₂ - γ s₁).ofLp 0 :=
  Iff.rfl

/-- Strict positivity `0 < L` of the arc-length period. -/
lemma IsStrictlyConvexBilliardCurve.period_pos {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (h : IsStrictlyConvexBilliardCurve γ L) : 0 < L :=
  h.1

/-- `C^∞` smoothness of the billiard boundary curve `γ`. -/
lemma IsStrictlyConvexBilliardCurve.contDiff_curve {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (h : IsStrictlyConvexBilliardCurve γ L) : ContDiff ℝ (⊤ : ℕ∞) γ :=
  h.2.1

/-- `L`-periodicity of the billiard boundary curve `γ`. -/
lemma IsStrictlyConvexBilliardCurve.periodic {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (h : IsStrictlyConvexBilliardCurve γ L) : Function.Periodic γ L :=
  h.2.2.1

/-- Unit-speed parametrization `‖deriv γ s‖ = 1` for all `s : ℝ`. -/
lemma IsStrictlyConvexBilliardCurve.unit_speed {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (h : IsStrictlyConvexBilliardCurve γ L) (s : ℝ) : ‖deriv γ s‖ = 1 :=
  h.2.2.2.1 s

/-- Injectivity of `γ` on the fundamental domain `[0, L)`. -/
lemma IsStrictlyConvexBilliardCurve.injOn_Ico {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (h : IsStrictlyConvexBilliardCurve γ L) : Set.InjOn γ (Set.Ico 0 L) :=
  h.2.2.2.2.1

/-- Strict positivity `0 < signedCurvature2D γ s` of the signed curvature everywhere. -/
lemma IsStrictlyConvexBilliardCurve.signedCurvature2D_pos {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (h : IsStrictlyConvexBilliardCurve γ L) (s : ℝ) : 0 < signedCurvature2D γ s :=
  h.2.2.2.2.2.1 s

/-- Strict counterclockwise convexity: every distinct point `γ s₂ ≠ γ s₁` lies strictly to the left
of the positively oriented tangent at `γ s₁`. -/
lemma IsStrictlyConvexBilliardCurve.strictly_left_of_tangent {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {L : ℝ} (h : IsStrictlyConvexBilliardCurve γ L) {s₁ s₂ : ℝ} (hne : γ s₁ ≠ γ s₂) :
    0 < (deriv γ s₁).ofLp 0 * (γ s₂ - γ s₁).ofLp 1 -
      (deriv γ s₁).ofLp 1 * (γ s₂ - γ s₁).ofLp 0 :=
  h.2.2.2.2.2.2 s₁ s₂ hne

/-- The **Lazutkin perimeter** `C_γ = ∫_0^L κ(s)^{2/3} ds` normalizing the Lazutkin arc-length
coordinate to `[0, 1]` over one period `[0, L]`. -/
noncomputable def lazutkinPerimeter (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..L, (signedCurvature2D γ s) ^ ((2 : ℝ) / 3)

/-- Definitional equality for `lazutkinPerimeter`. -/
lemma lazutkinPerimeter_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    lazutkinPerimeter γ L = ∫ s in (0 : ℝ)..L, (signedCurvature2D γ s) ^ ((2 : ℝ) / 3) :=
  rfl

/-- Pointwise evaluation of `Dynamics.lazutkinPerimeter`. -/
@[simp, grind =]
lemma lazutkinPerimeter_apply (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    lazutkinPerimeter γ L = ∫ s in (0 : ℝ)..L, (signedCurvature2D γ s) ^ ((2 : ℝ) / 3) :=
  rfl

/-- The normalized **Lazutkin arc coordinate** `x(s) = C_γ⁻¹ ∫_0^s κ(u)^{2/3} du`. -/
noncomputable def lazutkinArcCoord (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L s : ℝ) : ℝ :=
  (lazutkinPerimeter γ L)⁻¹ * ∫ u in (0 : ℝ)..s, (signedCurvature2D γ u) ^ ((2 : ℝ) / 3)

/-- Definitional equality for `lazutkinArcCoord`. -/
lemma lazutkinArcCoord_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L s : ℝ) :
    lazutkinArcCoord γ L s =
      (lazutkinPerimeter γ L)⁻¹ * ∫ u in (0 : ℝ)..s, (signedCurvature2D γ u) ^ ((2 : ℝ) / 3) :=
  rfl

/-- Pointwise evaluation of `Dynamics.lazutkinArcCoord`. -/
@[simp, grind =]
lemma lazutkinArcCoord_apply (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L s : ℝ) :
    lazutkinArcCoord γ L s =
      (lazutkinPerimeter γ L)⁻¹ * ∫ u in (0 : ℝ)..s, (signedCurvature2D γ u) ^ ((2 : ℝ) / 3) :=
  rfl

/-- The **Lazutkin transverse height coordinate** `y(s, θ) = 4 C_γ⁻¹ κ(s)^{-1/3} sin(θ / 2)`. -/
noncomputable def lazutkinHeight (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L s θ : ℝ) : ℝ :=
  4 * (lazutkinPerimeter γ L)⁻¹ * (signedCurvature2D γ s) ^ (-(1 : ℝ) / 3) * Real.sin (θ / 2)

/-- Definitional equality for `lazutkinHeight`. -/
lemma lazutkinHeight_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L s θ : ℝ) :
    lazutkinHeight γ L s θ =
      4 * (lazutkinPerimeter γ L)⁻¹ * (signedCurvature2D γ s) ^ (-(1 : ℝ) / 3) *
        Real.sin (θ / 2) :=
  rfl

/-- Pointwise evaluation of `Dynamics.lazutkinHeight`. -/
@[simp, grind =]
lemma lazutkinHeight_apply (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L s θ : ℝ) :
    lazutkinHeight γ L s θ =
      4 * (lazutkinPerimeter γ L)⁻¹ * (signedCurvature2D γ s) ^ (-(1 : ℝ) / 3) *
        Real.sin (θ / 2) :=
  rfl

/-- Specular billiard chord relation `(s, θ) ↦ (s', θ')` in arc-length and reflection-angle
coordinates `θ, θ' ∈ (0, π)`: the directed unit chord `billiardUnitChord γ s s'` makes angles
`θ` with `deriv γ s` and `θ'` with `deriv γ s'`. -/
def IsBilliardCollisionPair (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s θ s' θ' : ℝ) : Prop :=
  θ ∈ Set.Ioo 0 Real.pi ∧ θ' ∈ Set.Ioo 0 Real.pi ∧ γ s ≠ γ s' ∧
    inner ℝ (deriv γ s) (billiardUnitChord γ s s') = Real.cos θ ∧
    inner ℝ (deriv γ s') (billiardUnitChord γ s s') = Real.cos θ'

/-- Definitional equality for `IsBilliardCollisionPair`. -/
lemma isBilliardCollisionPair_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s θ s' θ' : ℝ) :
    IsBilliardCollisionPair γ s θ s' θ' =
      (θ ∈ Set.Ioo 0 Real.pi ∧ θ' ∈ Set.Ioo 0 Real.pi ∧ γ s ≠ γ s' ∧
        inner ℝ (deriv γ s) (billiardUnitChord γ s s') = Real.cos θ ∧
        inner ℝ (deriv γ s') (billiardUnitChord γ s s') = Real.cos θ') :=
  rfl

/-- Unfolding characterization of `Dynamics.IsBilliardCollisionPair`. -/
@[simp, grind =]
lemma isBilliardCollisionPair_iff {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s θ s' θ' : ℝ} :
    IsBilliardCollisionPair γ s θ s' θ' ↔
      θ ∈ Set.Ioo 0 Real.pi ∧ θ' ∈ Set.Ioo 0 Real.pi ∧ γ s ≠ γ s' ∧
        inner ℝ (deriv γ s) (billiardUnitChord γ s s') = Real.cos θ ∧
        inner ℝ (deriv γ s') (billiardUnitChord γ s s') = Real.cos θ' :=
  Iff.rfl

/-- An invariant rotational curve (whispering-gallery caustic) of rotation number `ω` for the
billiard ball map of a curve `γ` of period `L`: `u` gives the grazing angle `θ = u(s) ∈ (0, π)` as
an `L`-periodic `C¹` function of arc length `s`, conjugated by an orientation-preserving `C¹`
circle lift `ψ` (`ψ (x + L) = ψ x + L`, `StrictMono ψ`) to rigid rotation `x ↦ x + L ω`. -/
def IsBilliardWhisperingCurve (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L ω : ℝ)
    (u ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 u ∧ ContDiff ℝ 1 ψ ∧
    (∀ x : ℝ, u (x + L) = u x) ∧
    (∀ x : ℝ, ψ (x + L) = ψ x + L) ∧
    StrictMono ψ ∧
    (∀ x : ℝ, u x ∈ Set.Ioo 0 Real.pi) ∧
    ∀ x : ℝ, IsBilliardCollisionPair γ (ψ x) (u (ψ x)) (ψ (x + L * ω)) (u (ψ (x + L * ω)))

/-- Definitional equality for `IsBilliardWhisperingCurve`. -/
lemma isBilliardWhisperingCurve_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L ω : ℝ)
    (u ψ : ℝ → ℝ) :
    IsBilliardWhisperingCurve γ L ω u ψ =
      (ContDiff ℝ 1 u ∧ ContDiff ℝ 1 ψ ∧
        (∀ x : ℝ, u (x + L) = u x) ∧
        (∀ x : ℝ, ψ (x + L) = ψ x + L) ∧
        StrictMono ψ ∧
        (∀ x : ℝ, u x ∈ Set.Ioo 0 Real.pi) ∧
        ∀ x : ℝ,
          IsBilliardCollisionPair γ (ψ x) (u (ψ x)) (ψ (x + L * ω)) (u (ψ (x + L * ω)))) :=
  rfl

/-- Unfolding characterization of `Dynamics.IsBilliardWhisperingCurve`. -/
@[simp, grind =]
lemma isBilliardWhisperingCurve_iff {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L ω : ℝ}
    {u ψ : ℝ → ℝ} :
    IsBilliardWhisperingCurve γ L ω u ψ ↔
      ContDiff ℝ 1 u ∧ ContDiff ℝ 1 ψ ∧
        (∀ x : ℝ, u (x + L) = u x) ∧
        (∀ x : ℝ, ψ (x + L) = ψ x + L) ∧
        StrictMono ψ ∧
        (∀ x : ℝ, u x ∈ Set.Ioo 0 Real.pi) ∧
        ∀ x : ℝ,
          IsBilliardCollisionPair γ (ψ x) (u (ψ x)) (ψ (x + L * ω)) (u (ψ (x + L * ω))) :=
  Iff.rfl

/-- The counterclockwise unit circle `s ↦ (cos s, sin s)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitCircleBilliard (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos s, Real.sin s]

/-- Definitional equality for `unitCircleBilliard`. -/
lemma unitCircleBilliard_def (s : ℝ) :
    unitCircleBilliard s = WithLp.toLp 2 ![Real.cos s, Real.sin s] :=
  rfl

/-- Pointwise evaluation of `Dynamics.unitCircleBilliard`. -/
@[simp, grind =]
lemma unitCircleBilliard_apply (s : ℝ) :
    unitCircleBilliard s = WithLp.toLp 2 ![Real.cos s, Real.sin s] :=
  rfl

/-- First derivative `deriv unitCircleBilliard s = (-sin s, cos s)`. -/
theorem deriv_unitCircleBilliard (s : ℝ) :
    deriv unitCircleBilliard s = WithLp.toLp 2 ![-Real.sin s, Real.cos s] := by
  have hd : HasStrictFDerivAt unitCircleBilliard
      (ContinuousLinearMap.toSpanSingleton ℝ
        (WithLp.toLp 2 ![-Real.sin s, Real.cos s])) s := by
    rw [hasStrictFDerivAt_euclidean]
    intro i
    fin_cases i
    · refine (Real.hasStrictDerivAt_cos s).hasStrictFDerivAt.congr_fderiv ?_
      apply ContinuousLinearMap.ext_ring
      simp
    · refine (Real.hasStrictDerivAt_sin s).hasStrictFDerivAt.congr_fderiv ?_
      apply ContinuousLinearMap.ext_ring
      simp
  simpa using hd.hasFDerivAt.hasDerivAt.deriv

/-- Second derivative `deriv (deriv unitCircleBilliard) s = (-cos s, -sin s)`. -/
theorem deriv_deriv_unitCircleBilliard (s : ℝ) :
    deriv (deriv unitCircleBilliard) s = WithLp.toLp 2 ![-Real.cos s, -Real.sin s] := by
  have heq : deriv unitCircleBilliard = fun t : ℝ ↦ WithLp.toLp 2 ![-Real.sin t, Real.cos t] :=
    funext deriv_unitCircleBilliard
  rw [heq]
  have hd : HasStrictFDerivAt (fun t : ℝ ↦ WithLp.toLp 2 ![-Real.sin t, Real.cos t])
      (ContinuousLinearMap.toSpanSingleton ℝ
        (WithLp.toLp 2 ![-Real.cos s, -Real.sin s])) s := by
    rw [hasStrictFDerivAt_euclidean]
    intro i
    fin_cases i
    · refine ((Real.hasStrictDerivAt_sin s).neg).hasStrictFDerivAt.congr_fderiv ?_
      apply ContinuousLinearMap.ext_ring
      simp
    · refine (Real.hasStrictDerivAt_cos s).hasStrictFDerivAt.congr_fderiv ?_
      apply ContinuousLinearMap.ext_ring
      simp
  simpa using hd.hasFDerivAt.hasDerivAt.deriv

/-- The unit circle has constant signed curvature `1` everywhere. -/
theorem signedCurvature2D_unitCircleBilliard (s : ℝ) :
    signedCurvature2D unitCircleBilliard s = 1 := by
  rw [signedCurvature2D_apply, deriv_unitCircleBilliard, deriv_deriv_unitCircleBilliard]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination Real.sin_sq_add_cos_sq s

/-- The Lazutkin perimeter of the unit circle of length `2π` equals `2π`. -/
theorem lazutkinPerimeter_unitCircleBilliard :
    lazutkinPerimeter unitCircleBilliard (2 * Real.pi) = 2 * Real.pi := by
  rw [lazutkinPerimeter_apply]
  simp_rw [signedCurvature2D_unitCircleBilliard]
  simp

/-- The Lazutkin arc coordinate of the unit circle is `s / (2π)`. -/
theorem lazutkinArcCoord_unitCircleBilliard (s : ℝ) :
    lazutkinArcCoord unitCircleBilliard (2 * Real.pi) s = s / (2 * Real.pi) := by
  rw [lazutkinArcCoord_apply, lazutkinPerimeter_unitCircleBilliard]
  simp_rw [signedCurvature2D_unitCircleBilliard]
  simp [div_eq_inv_mul]

/-- The Lazutkin height coordinate on the unit circle is `(2 / π) sin(θ / 2)`. -/
theorem lazutkinHeight_unitCircleBilliard (s θ : ℝ) :
    lazutkinHeight unitCircleBilliard (2 * Real.pi) s θ = (2 / Real.pi) * Real.sin (θ / 2) := by
  rw [lazutkinHeight_apply, lazutkinPerimeter_unitCircleBilliard,
    signedCurvature2D_unitCircleBilliard, Real.one_rpow, mul_one]
  ring

/-- **Positive billiard witness.** The counterclockwise unit circle `unitCircleBilliard` with
period `2π` is a strictly convex planar billiard curve. -/
theorem isStrictlyConvexBilliardCurve_unitCircle :
    IsStrictlyConvexBilliardCurve unitCircleBilliard (2 * Real.pi) := by
  refine ⟨Real.two_pi_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_euclidean]
    intro i
    fin_cases i
    · simpa [unitCircleBilliard] using Real.contDiff_cos
    · simpa [unitCircleBilliard] using Real.contDiff_sin
  · intro s
    ext i
    fin_cases i <;> simp [unitCircleBilliard, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro s
    rw [deriv_unitCircleBilliard, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs, neg_sq, Real.sin_sq_add_cos_sq, Real.sqrt_one]
  · intro s₁ hs₁ s₂ hs₂ heq
    have hcos : Real.cos s₁ = Real.cos s₂ := by
      simpa [unitCircleBilliard] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
    have hsin : Real.sin s₁ = Real.sin s₂ := by
      simpa [unitCircleBilliard] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) heq
    by_cases hsin_nonneg : 0 ≤ Real.sin s₁
    · have hs₁_le : s₁ ≤ Real.pi := by
        by_contra hgt
        have h1 : Real.pi < s₁ := not_le.mp hgt
        have h2 : s₁ < 2 * Real.pi := hs₁.2
        have hpos : 0 < Real.sin (s₁ - Real.pi) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at hpos
        linarith
      have hs₂_le : s₂ ≤ Real.pi := by
        by_contra hgt
        have h1 : Real.pi < s₂ := not_le.mp hgt
        have h2 : s₂ < 2 * Real.pi := hs₂.2
        have hpos : 0 < Real.sin (s₂ - Real.pi) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at hpos
        linarith
      exact Real.injOn_cos ⟨hs₁.1, hs₁_le⟩ ⟨hs₂.1, hs₂_le⟩ hcos
    · have hs₁_gt : Real.pi < s₁ := by
        by_contra hle
        exact hsin_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hs₁.1, not_lt.mp hle⟩)
      have hs₂_gt : Real.pi < s₂ := by
        by_contra hle
        have hnn := Real.sin_nonneg_of_mem_Icc ⟨hs₂.1, not_lt.mp hle⟩
        linarith
      have hcos_refl : Real.cos (2 * Real.pi - s₁) = Real.cos (2 * Real.pi - s₂) := by
        rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hcos]
      have heq_refl := Real.injOn_cos
        ⟨by linarith [hs₁.2], by linarith⟩ ⟨by linarith [hs₂.2], by linarith⟩ hcos_refl
      linarith
  · intro s
    rw [signedCurvature2D_unitCircleBilliard]
    exact zero_lt_one
  · intro s₁ s₂ hne
    rw [deriv_unitCircleBilliard]
    simp only [unitCircleBilliard_apply, PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hnorm_pos : 0 < ‖unitCircleBilliard s₂ - unitCircleBilliard s₁‖ ^ 2 :=
      pow_pos (norm_sub_pos_iff.mpr hne.symm) 2
    have hnorm_eq : ‖unitCircleBilliard s₂ - unitCircleBilliard s₁‖ ^ 2 =
        (Real.cos s₂ - Real.cos s₁) ^ 2 + (Real.sin s₂ - Real.sin s₁) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
        Fin.sum_univ_two]
      simp [unitCircleBilliard_apply, Real.norm_eq_abs, sq_abs]
    rw [hnorm_eq] at hnorm_pos
    linear_combination (1 / 2 : ℝ) * hnorm_pos +
      (1 / 2 : ℝ) * (Real.sin_sq_add_cos_sq s₂ - Real.sin_sq_add_cos_sq s₁)

/-- **Negative sharpness witness (constant curve).** No constant curve satisfies
`IsStrictlyConvexBilliardCurve`. -/
theorem not_isStrictlyConvexBilliardCurve_const (c : EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    ¬ IsStrictlyConvexBilliardCurve (fun _ ↦ c) L := by
  intro h
  have h1 := h.unit_speed 0
  rw [deriv_const, norm_zero] at h1
  norm_num at h1

/-- Reversing orientation `s ↦ (cos s, -sin s)` gives signed curvature `-1`. -/
theorem signedCurvature2D_reversedUnitCircle (s : ℝ) :
    signedCurvature2D (fun t ↦ WithLp.toLp 2 ![Real.cos t, -Real.sin t]) s = -1 := by
  set γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![Real.cos t, -Real.sin t]
  have hd1 : ∀ t : ℝ, deriv γ t = WithLp.toLp 2 ![-Real.sin t, -Real.cos t] := by
    intro t
    have hst : HasStrictFDerivAt γ
        (ContinuousLinearMap.toSpanSingleton ℝ
          (WithLp.toLp 2 ![-Real.sin t, -Real.cos t])) t := by
      rw [hasStrictFDerivAt_euclidean]
      intro i
      fin_cases i
      · refine (Real.hasStrictDerivAt_cos t).hasStrictFDerivAt.congr_fderiv ?_
        apply ContinuousLinearMap.ext_ring
        simp
      · refine ((Real.hasStrictDerivAt_sin t).neg).hasStrictFDerivAt.congr_fderiv ?_
        apply ContinuousLinearMap.ext_ring
        simp
    simpa using hst.hasFDerivAt.hasDerivAt.deriv
  have hd2 : deriv (deriv γ) s = WithLp.toLp 2 ![-Real.cos s, Real.sin s] := by
    rw [funext hd1]
    have hst : HasStrictFDerivAt (fun t : ℝ ↦ WithLp.toLp 2 ![-Real.sin t, -Real.cos t])
        (ContinuousLinearMap.toSpanSingleton ℝ
          (WithLp.toLp 2 ![-Real.cos s, Real.sin s])) s := by
      rw [hasStrictFDerivAt_euclidean]
      intro i
      fin_cases i
      · refine ((Real.hasStrictDerivAt_sin s).neg).hasStrictFDerivAt.congr_fderiv ?_
        apply ContinuousLinearMap.ext_ring
        simp
      · refine ((Real.hasStrictDerivAt_cos s).neg).hasStrictFDerivAt.congr_fderiv ?_
        apply ContinuousLinearMap.ext_ring
        simp
    simpa using hst.hasFDerivAt.hasDerivAt.deriv
  rw [signedCurvature2D_apply, hd1 s, hd2]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination -(Real.sin_sq_add_cos_sq s)

/-- **Negative sharpness witness (clockwise orientation).** Reversing the unit circle to clockwise
orientation fails `IsStrictlyConvexBilliardCurve` for every period `L`. -/
theorem not_isStrictlyConvexBilliardCurve_reversedUnitCircle (L : ℝ) :
    ¬ IsStrictlyConvexBilliardCurve (fun t ↦ WithLp.toLp 2 ![Real.cos t, -Real.sin t]) L := by
  intro h
  have hk := h.signedCurvature2D_pos 0
  rw [signedCurvature2D_reversedUnitCircle] at hk
  linarith

/-- Continuity of `s ↦ (signedCurvature2D γ s) ^ ((2 : ℝ) / 3)` for a strictly convex billiard
curve. -/
private lemma IsStrictlyConvexBilliardCurve.continuous_curvature_rpow
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ} (h : IsStrictlyConvexBilliardCurve γ L) :
    Continuous (fun s : ℝ ↦ (signedCurvature2D γ s) ^ ((2 : ℝ) / 3)) := by
  have hγ2 : ContDiff ℝ 2 γ := h.contDiff_curve.of_le (by simp)
  have hd1_cd : ContDiff ℝ 1 (deriv γ) := by
    have heq : deriv γ = fun s ↦ fderiv ℝ γ s 1 := rfl
    rw [heq]
    exact (hγ2.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hd2_cd : ContDiff ℝ 0 (deriv (deriv γ)) := by
    have heq : deriv (deriv γ) = fun s ↦ fderiv ℝ (deriv γ) s 1 := rfl
    rw [heq]
    exact (hd1_cd.fderiv_right (m := 0) le_rfl).clm_apply contDiff_const
  have hd1_cont : Continuous (deriv γ) := hd1_cd.continuous
  have hd2_cont : Continuous (deriv (deriv γ)) := hd2_cd.continuous
  have h0_cont : Continuous (fun s : ℝ ↦ (deriv γ s).ofLp 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp hd1_cont
  have h1_cont : Continuous (fun s : ℝ ↦ (deriv γ s).ofLp 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp hd1_cont
  have h0'_cont : Continuous (fun s : ℝ ↦ (deriv (deriv γ) s).ofLp 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp hd2_cont
  have h1'_cont : Continuous (fun s : ℝ ↦ (deriv (deriv γ) s).ofLp 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp hd2_cont
  have hκ_cont : Continuous (signedCurvature2D γ) :=
    (h0_cont.mul h1'_cont).sub (h1_cont.mul h0'_cont)
  exact hκ_cont.rpow_const fun s ↦ Or.inl (h.signedCurvature2D_pos s).ne'

/-- `L`-periodicity of `signedCurvature2D γ` for an `L`-periodic curve `γ`. -/
private lemma signedCurvature2D_add_period {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hper : Function.Periodic γ L) (s : ℝ) :
    signedCurvature2D γ (s + L) = signedCurvature2D γ s := by
  have hd1 : Function.Periodic (deriv γ) L := hper.deriv
  have hd2 : Function.Periodic (deriv (deriv γ)) L := hd1.deriv
  simp [signedCurvature2D_apply, hd1 s, hd2 s]

/-- **Positivity of the Lazutkin perimeter.** Every strictly convex planar billiard curve has
strictly positive Lazutkin perimeter `0 < lazutkinPerimeter γ L`. -/
theorem lazutkinPerimeter_pos {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (h : IsStrictlyConvexBilliardCurve γ L) :
    0 < lazutkinPerimeter γ L := by
  have hcont := h.continuous_curvature_rpow
  have hnonneg : ∀ s ∈ Set.Ioc (0 : ℝ) L, 0 ≤ (signedCurvature2D γ s) ^ ((2 : ℝ) / 3) :=
    fun s _ ↦ (Real.rpow_pos_of_pos (h.signedCurvature2D_pos s) _).le
  exact intervalIntegral.integral_pos h.period_pos hcont.continuousOn hnonneg
    ⟨0, left_mem_Icc.mpr h.period_pos.le, Real.rpow_pos_of_pos (h.signedCurvature2D_pos 0) _⟩

/-- **Strict monotonicity of the Lazutkin arc coordinate.** For every strictly convex planar
billiard curve `γ`, `s ↦ lazutkinArcCoord γ L s` is strictly increasing on `ℝ`. -/
theorem strictMono_lazutkinArcCoord {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (h : IsStrictlyConvexBilliardCurve γ L) :
    StrictMono (lazutkinArcCoord γ L) := by
  intro s₁ s₂ hs
  have hcont := h.continuous_curvature_rpow
  have hsplit : ∫ u in (0 : ℝ)..s₂, (signedCurvature2D γ u) ^ ((2 : ℝ) / 3) =
      (∫ u in (0 : ℝ)..s₁, (signedCurvature2D γ u) ^ ((2 : ℝ) / 3)) +
        ∫ u in s₁..s₂, (signedCurvature2D γ u) ^ ((2 : ℝ) / 3) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 s₁) (hcont.intervalIntegrable s₁ s₂)).symm
  have hseg_pos : 0 < ∫ u in s₁..s₂, (signedCurvature2D γ u) ^ ((2 : ℝ) / 3) :=
    intervalIntegral.integral_pos hs hcont.continuousOn
      (fun u _ ↦ (Real.rpow_pos_of_pos (h.signedCurvature2D_pos u) _).le)
      ⟨s₁, left_mem_Icc.mpr hs.le, Real.rpow_pos_of_pos (h.signedCurvature2D_pos s₁) _⟩
  have hinv_pos : 0 < (lazutkinPerimeter γ L)⁻¹ := inv_pos.mpr (lazutkinPerimeter_pos h)
  rw [lazutkinArcCoord_apply, lazutkinArcCoord_apply, hsplit, mul_add]
  linarith [mul_pos hinv_pos hseg_pos]

/-- Value of the Lazutkin arc coordinate at `s = 0`. -/
theorem lazutkinArcCoord_zero (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    lazutkinArcCoord γ L 0 = 0 := by
  simp [lazutkinArcCoord_apply]

/-- **Unit translation equivariance of the Lazutkin arc coordinate.** Advancing `s` by one
period `L` advances `lazutkinArcCoord γ L s` by `1`. -/
theorem lazutkinArcCoord_add_period {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (h : IsStrictlyConvexBilliardCurve γ L) (s : ℝ) :
    lazutkinArcCoord γ L (s + L) = lazutkinArcCoord γ L s + 1 := by
  have hcont := h.continuous_curvature_rpow
  have hper_int : ∫ u in s..(s + L), (signedCurvature2D γ u) ^ ((2 : ℝ) / 3) =
      lazutkinPerimeter γ L := by
    have hper_fn : Function.Periodic
        (fun u : ℝ ↦ (signedCurvature2D γ u) ^ ((2 : ℝ) / 3)) L := fun u ↦ by
      dsimp only
      rw [signedCurvature2D_add_period h.periodic u]
    simpa [lazutkinPerimeter_apply] using hper_fn.intervalIntegral_add_eq s 0
  have hsplit : ∫ u in (0 : ℝ)..(s + L), (signedCurvature2D γ u) ^ ((2 : ℝ) / 3) =
      (∫ u in (0 : ℝ)..s, (signedCurvature2D γ u) ^ ((2 : ℝ) / 3)) + lazutkinPerimeter γ L := by
    rw [← hper_int]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 s) (hcont.intervalIntegrable s (s + L))).symm
  rw [lazutkinArcCoord_apply, lazutkinArcCoord_apply, hsplit, mul_add,
    inv_mul_cancel₀ (lazutkinPerimeter_pos h).ne']

/-- Value of the Lazutkin arc coordinate at one full period `s = L`. -/
theorem lazutkinArcCoord_period {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (h : IsStrictlyConvexBilliardCurve γ L) :
    lazutkinArcCoord γ L L = 1 := by
  simpa [lazutkinArcCoord_zero] using lazutkinArcCoord_add_period h 0

/-- **Circle billiard whispering-gallery caustics.** For every rotation number `ω ∈ (0, 1 / 2)`,
the constant grazing angle `u ≡ π ω` and identity lift `ψ = id` form an invariant whispering-gallery
curve of rotation number `ω` on the unit circle `unitCircleBilliard`. -/
theorem isBilliardWhisperingCurve_unitCircle {ω : ℝ} (hω : ω ∈ Set.Ioo 0 (1 / 2)) :
    IsBilliardWhisperingCurve unitCircleBilliard (2 * Real.pi) ω
      (fun _ ↦ Real.pi * ω) id := by
  set θ : ℝ := Real.pi * ω
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθ_mem : θ ∈ Set.Ioo 0 Real.pi := by
    refine ⟨mul_pos hpi hω.1, ?_⟩
    nlinarith [hω.2]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ_mem
  refine ⟨contDiff_const, contDiff_id, fun _ ↦ rfl, fun _ ↦ rfl, strictMono_id,
    fun _ ↦ hθ_mem, fun x ↦ ?_⟩
  simp only [id_eq]
  have harg : x + 2 * Real.pi * ω = x + 2 * θ := by dsimp only [θ]; ring
  rw [harg]
  have hdiff_vec : unitCircleBilliard (x + 2 * θ) - unitCircleBilliard x =
      (2 * Real.sin θ) •
        WithLp.toLp 2 ![-Real.sin x * Real.cos θ - Real.cos x * Real.sin θ,
          Real.cos x * Real.cos θ - Real.sin x * Real.sin θ] := by
    ext i
    fin_cases i
    · change Real.cos (x + 2 * θ) - Real.cos x =
        (2 * Real.sin θ) * (-Real.sin x * Real.cos θ - Real.cos x * Real.sin θ)
      rw [Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
      have hid := Real.sin_sq_add_cos_sq θ
      calc Real.cos x * (2 * Real.cos θ ^ 2 - 1) - Real.sin x * (2 * Real.sin θ * Real.cos θ) -
        Real.cos x
        _ = 2 * Real.cos x * Real.cos θ ^ 2 - 2 * Real.sin x * Real.sin θ * Real.cos θ -
              2 * Real.cos x * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by rw [hid]; ring
        _ = (2 * Real.sin θ) * (-Real.sin x * Real.cos θ - Real.cos x * Real.sin θ) := by ring
    · change Real.sin (x + 2 * θ) - Real.sin x =
        (2 * Real.sin θ) * (Real.cos x * Real.cos θ - Real.sin x * Real.sin θ)
      rw [Real.sin_add, Real.cos_two_mul, Real.sin_two_mul]
      have hid := Real.sin_sq_add_cos_sq θ
      calc Real.sin x * (2 * Real.cos θ ^ 2 - 1) +
        Real.cos x * (2 * Real.sin θ * Real.cos θ) - Real.sin x
        _ = 2 * Real.sin x * Real.cos θ ^ 2 + 2 * Real.cos x * Real.sin θ * Real.cos θ -
              2 * Real.sin x * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by rw [hid]; ring
        _ = (2 * Real.sin θ) * (Real.cos x * Real.cos θ - Real.sin x * Real.sin θ) := by ring
  have hdir_norm : ‖WithLp.toLp 2 ![-Real.sin x * Real.cos θ - Real.cos x * Real.sin θ,
      Real.cos x * Real.cos θ - Real.sin x * Real.sin θ]‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have hsq : (-Real.sin x * Real.cos θ - Real.cos x * Real.sin θ) ^ 2 +
        (Real.cos x * Real.cos θ - Real.sin x * Real.sin θ) ^ 2 = 1 := by
      have hid1 := Real.sin_sq_add_cos_sq x
      have hid2 := Real.sin_sq_add_cos_sq θ
      calc (-Real.sin x * Real.cos θ - Real.cos x * Real.sin θ) ^ 2 +
            (Real.cos x * Real.cos θ - Real.sin x * Real.sin θ) ^ 2
        _ = (Real.sin x ^ 2 + Real.cos x ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = 1 * 1 := by rw [hid1, hid2]
        _ = 1 := mul_one 1
    rw [hsq, Real.sqrt_one]
  have hnorm_diff : ‖unitCircleBilliard (x + 2 * θ) - unitCircleBilliard x‖ = 2 * Real.sin θ := by
    rw [hdiff_vec, norm_smul, hdir_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hne : unitCircleBilliard x ≠ unitCircleBilliard (x + 2 * θ) := by
    intro heq
    rw [heq, sub_self, norm_zero] at hnorm_diff
    linarith
  have hchord : billiardUnitChord unitCircleBilliard x (x + 2 * θ) =
      WithLp.toLp 2 ![-Real.sin x * Real.cos θ - Real.cos x * Real.sin θ,
        Real.cos x * Real.cos θ - Real.sin x * Real.sin θ] := by
    rw [billiardUnitChord_apply, hnorm_diff, hdiff_vec, smul_smul,
      inv_mul_cancel₀ (by positivity), one_smul]
  refine ⟨hθ_mem, hθ_mem, hne, ?_, ?_⟩
  · rw [deriv_unitCircleBilliard, hchord, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
      conj_trivial]
    have hid := Real.sin_sq_add_cos_sq x
    calc (-Real.sin x * Real.cos θ - Real.cos x * Real.sin θ) * (-Real.sin x) +
          (Real.cos x * Real.cos θ - Real.sin x * Real.sin θ) * Real.cos x
      _ = Real.cos θ * (Real.sin x ^ 2 + Real.cos x ^ 2) := by ring
      _ = Real.cos θ * 1 := by rw [hid]
      _ = Real.cos θ := mul_one _
  · rw [deriv_unitCircleBilliard, hchord, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
      conj_trivial]
    rw [Real.sin_add, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul]
    have hid1 := Real.sin_sq_add_cos_sq x
    have hid2 := Real.sin_sq_add_cos_sq θ
    calc (-Real.sin x * Real.cos θ - Real.cos x * Real.sin θ) *
            -(Real.sin x * (2 * Real.cos θ ^ 2 - 1) + Real.cos x * (2 * Real.sin θ * Real.cos θ)) +
          (Real.cos x * Real.cos θ - Real.sin x * Real.sin θ) *
            (Real.cos x * (2 * Real.cos θ ^ 2 - 1) - Real.sin x * (2 * Real.sin θ * Real.cos θ))
      _ = Real.cos θ * (Real.sin x ^ 2 + Real.cos x ^ 2) *
            (2 * Real.sin θ ^ 2 + 2 * Real.cos θ ^ 2 - 1) := by ring
      _ = Real.cos θ * 1 * (2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) - 1) := by rw [hid1]; ring
      _ = Real.cos θ * 1 * (2 * 1 - 1) := by rw [hid2]
      _ = Real.cos θ := by ring

/-- **Diophantine whispering-gallery caustics near the boundary of the unit circle.** For every
`ε > 0` and every `τ > 1`, there exist `γ > 0`, a `(γ, τ)`-Diophantine rotation number
`ω ∈ (0, ε)`, and an invariant whispering-gallery caustic `(u, ψ)` of rotation number `ω` on the
unit circle. -/
theorem exists_diophantine_billiardWhisperingCurve_unitCircle {ε τ : ℝ}
    (hε : 0 < ε) (hτ : 1 < τ) :
    ∃ (γ ω : ℝ) (u ψ : ℝ → ℝ),
      0 < γ ∧ ω ∈ Set.Ioo 0 ε ∧ IsDiophantineRotNum ω γ τ ∧
        IsBilliardWhisperingCurve unitCircleBilliard (2 * Real.pi) ω u ψ := by
  have hmin : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  obtain ⟨γ, ω, hω_mem, hω_dio⟩ := exists_isDiophantineRotNum_mem_Ioo hmin hτ
  have hω_eps : ω ∈ Set.Ioo 0 ε := ⟨hω_mem.1, lt_of_lt_of_le hω_mem.2 (min_le_left _ _)⟩
  have hω_half : ω ∈ Set.Ioo 0 (1 / 2) := ⟨hω_mem.1, lt_of_lt_of_le hω_mem.2 (min_le_right _ _)⟩
  exact ⟨γ, ω, fun _ ↦ Real.pi * ω, id, hω_dio.gamma_pos, hω_eps, hω_dio,
    isBilliardWhisperingCurve_unitCircle hω_half⟩

end LazutkinBilliard

end Dynamics
