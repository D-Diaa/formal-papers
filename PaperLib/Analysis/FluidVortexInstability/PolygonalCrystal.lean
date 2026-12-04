module

public import PaperLib.Analysis.FluidVortexInstability.KirchhoffVortex
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.KummerExtension
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Polygonal Vortex Crystals and Roots-of-Unity Interaction Sums

This module develops the planar $(1 + N)$-vortex polygonal relative equilibrium (Thomson /
Cabral–Schmidt vortex crystal) on $\mathbb{C}$ via `TauCeti.PDE.IsKirchhoffVortexTrajectoryOn`,
together with its geometric parameters, roots-of-unity interaction sums $S_{n,k}$, Taylor
expansion coefficients $c_{n,k}$, and the critical central-to-outer circulation ratio $\gamma_N^*$.

## Main declarations

* `PolygonalVortexCrystal.polygonRoot`: the $N$-th root of unity
  $\zeta_N^k = \exp(2 \pi i k / N)$.
* `PolygonalVortexCrystal.polygonSideLength`, `PolygonalVortexCrystal.crystalMinDist`,
  `PolygonalVortexCrystal.crystalAngularSpeed`: regular $N$-gon side length
  $L_N = 2 r \sin(\pi / N)$, characteristic distance $d = \min\{r, L_N\}$, and crystal rotation
  speed $\frac{\Gamma}{4 \pi r^2} (N - 1 + 2 \gamma)$.
* `PolygonalVortexCrystal.crystalCirculation`, `PolygonalVortexCrystal.crystalOrbit`:
  $(N + 1)$-vortex circulation vector $(\Gamma, \dots, \Gamma, \gamma \Gamma)$ and rotating
  regular polygon trajectory with central vortex at the origin on `Fin (N + 1)`.
* `PolygonalVortexCrystal.rootDiffSum`, `PolygonalVortexCrystal.rootDiffSum_add_one`,
  `PolygonalVortexCrystal.im_rootDiffSum_eq_zero`, `PolygonalVortexCrystal.rootDiffSum_two_two`:
  roots-of-unity interaction sums $S_{n,k}$, Pascal recursion, real-valuedness, and closed-form
  evaluations for $n \le 2$.
* `PolygonalVortexCrystal.criticalCentralRatio`, `PolygonalVortexCrystal.taylorLogCoeff`:
  critical central-to-outer circulation ratio $\gamma_N^* = \frac{(N-1)(N-5)}{12} = -S_{2,2}$
  and logarithmic Taylor coefficients $c_{n,k}$.
* `PolygonalVortexCrystal.isKirchhoffVortexTrajectoryOn_crystalOrbit`,
  `PolygonalVortexCrystal.totalCirculation_crystalCirculation`,
  `PolygonalVortexCrystal.linearImpulse_crystalOrbit`,
  `PolygonalVortexCrystal.angularImpulse_crystalOrbit`,
  `PolygonalVortexCrystal.not_isKirchhoffVortexTrajectoryOn_const_crystalOrbit`: global Kirchhoff
  relative-equilibrium theorem, conserved invariants, and negative non-stationary witness.
-/

public section

noncomputable section

namespace PolygonalVortexCrystal

open Complex Finset Real
open scoped ComplexConjugate

/-! ### 1. Regular polygon roots of unity and geometric parameters -/

section Geometry

/-- The $N$-th root of unity $\zeta_N^k = \exp(2 \pi i k / N)$ on $\mathbb{C}$ for $N : \mathbb{N}$
and $k : \mathbb{Z}$. -/
def polygonRoot (N : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))

/-- Definitional formula for `PolygonalVortexCrystal.polygonRoot`. -/
theorem polygonRoot_def (N : ℕ) (k : ℤ) :
    polygonRoot N k = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) := by
  rfl

/-- Pointwise evaluation formula for `PolygonalVortexCrystal.polygonRoot`. -/
@[simp, grind =]
theorem polygonRoot_apply (N : ℕ) (k : ℤ) :
    polygonRoot N k = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) := by
  rfl

@[grind =]
theorem polygonRoot_zero (N : ℕ) : polygonRoot N 0 = 1 := by
  simp

theorem norm_polygonRoot (N : ℕ) (k : ℤ) : ‖polygonRoot N k‖ = 1 := by
  rw [polygonRoot_def, show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (N : ℂ) =
      (((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem polygonRoot_ne_zero (N : ℕ) (k : ℤ) : polygonRoot N k ≠ 0 :=
  Complex.exp_ne_zero _

theorem polygonRoot_add (N : ℕ) (j k : ℤ) :
    polygonRoot N (j + k) = polygonRoot N j * polygonRoot N k := by
  simp only [polygonRoot_def, Int.cast_add, mul_add, add_div, Complex.exp_add]

theorem polygonRoot_sub (N : ℕ) (j k : ℤ) :
    polygonRoot N (j - k) = polygonRoot N j / polygonRoot N k := by
  simp only [polygonRoot_def, Int.cast_sub, mul_sub, sub_div, Complex.exp_sub]

theorem polygonRoot_neg (N : ℕ) (k : ℤ) :
    polygonRoot N (-k) = (polygonRoot N k)⁻¹ := by
  simp only [polygonRoot_def, Int.cast_neg, mul_neg, neg_div, Complex.exp_neg]

theorem conj_polygonRoot (N : ℕ) (k : ℤ) :
    conj (polygonRoot N k) = polygonRoot N (-k) := by
  rw [polygonRoot_def, ← Complex.exp_conj, polygonRoot_def]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast, Int.cast_neg]
  ring

theorem polygonRoot_inv_eq_conj (N : ℕ) (k : ℤ) :
    (polygonRoot N k)⁻¹ = conj (polygonRoot N k) := by
  rw [conj_polygonRoot, polygonRoot_neg]

theorem polygonRoot_pow (N : ℕ) (k : ℤ) (m : ℕ) :
    (polygonRoot N k) ^ m = polygonRoot N (k * m) := by
  rw [polygonRoot_def, polygonRoot_def, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

theorem polygonRoot_one_pow (N : ℕ) (k : ℕ) :
    (polygonRoot N 1) ^ k = polygonRoot N k := by
  rw [polygonRoot_pow, one_mul]

theorem polygonRoot_nat_eq_one {N : ℕ} (hN : 1 ≤ N) :
    polygonRoot N N = 1 := by
  rw [polygonRoot_def]
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((N : ℤ) : ℂ) / (N : ℂ) =
      (1 : ℤ) * (2 * Real.pi * Complex.I) by push_cast; field_simp]
  exact Complex.exp_int_mul_two_pi_mul_I 1

theorem polygonRoot_nat_sub {N l : ℕ} (hl : l ≤ N) :
    polygonRoot N ((N - l : ℕ) : ℤ) = polygonRoot N (-l) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [Nat.le_zero.mp hl]
  · have hcast : ((N - l : ℕ) : ℤ) = (N : ℤ) - (l : ℤ) := Int.ofNat_sub hl
    rw [hcast, polygonRoot_sub, polygonRoot_nat_eq_one (Nat.one_le_iff_ne_zero.mpr hN),
      one_div, polygonRoot_neg]

theorem polygonRoot_pow_N {N : ℕ} (hN : 1 ≤ N) (k : ℤ) :
    (polygonRoot N k) ^ N = 1 := by
  rw [polygonRoot_pow, polygonRoot_def]
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((k * (N : ℕ) : ℤ) : ℂ) / (N : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp]
  exact Complex.exp_int_mul_two_pi_mul_I k

private lemma isPrimitiveRoot_polygonRoot_one {N : ℕ} (hN : 1 ≤ N) :
    IsPrimitiveRoot (polygonRoot N 1) N := by
  simpa [polygonRoot_def] using Complex.isPrimitiveRoot_exp N (by omega)

theorem polygonRoot_eq_one_iff {N l : ℕ} (hN : 1 ≤ N) (hl : l < N) :
    polygonRoot N l = 1 ↔ l = 0 := by
  constructor
  · intro h
    have hprim := isPrimitiveRoot_polygonRoot_one hN
    rw [← polygonRoot_one_pow] at h
    exact Nat.eq_zero_of_dvd_of_lt (hprim.dvd_of_pow_eq_one l h) hl
  · rintro rfl; simp

theorem polygonRoot_sub_one_ne_zero {N l : ℕ} (hl0 : 1 ≤ l) (hlN : l < N) :
    polygonRoot N l - 1 ≠ 0 := by
  rw [sub_ne_zero]
  intro h
  have := (polygonRoot_eq_one_iff (by omega) hlN).mp h
  omega

theorem polygonRoot_injOn {N : ℕ} (hN : 1 ≤ N) :
    Set.InjOn (fun l : ℕ ↦ polygonRoot N l) (Set.Iio N) := by
  intro j hj k hk hjk
  have hprim := isPrimitiveRoot_polygonRoot_one hN
  change polygonRoot N j = polygonRoot N k at hjk
  rw [← polygonRoot_one_pow, ← polygonRoot_one_pow] at hjk
  exact hprim.pow_inj hj hk hjk

theorem sum_polygonRoot_range_eq_zero {N : ℕ} (hN : 2 ≤ N) :
    ∑ j ∈ Finset.range N, polygonRoot N j = 0 := by
  have hprim := isPrimitiveRoot_polygonRoot_one (by omega : 1 ≤ N)
  simpa only [polygonRoot_one_pow] using hprim.geom_sum_eq_zero hN

theorem sum_polygonRoot_Ico_eq_neg_one {N : ℕ} (hN : 2 ≤ N) :
    ∑ l ∈ Finset.Ico 1 N, polygonRoot N l = -1 := by
  have h0 := sum_polygonRoot_range_eq_zero hN
  rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N)] at h0
  rw [Nat.cast_zero, polygonRoot_zero] at h0
  exact eq_neg_of_add_eq_zero_right h0

/-- Side length $L_N = 2 r \sin(\pi / N)$ of a regular $N$-gon inscribed in a circle of radius
$r$. -/
def polygonSideLength (r : ℝ) (N : ℕ) : ℝ :=
  2 * r * Real.sin (Real.pi / (N : ℝ))

/-- Definitional formula for `PolygonalVortexCrystal.polygonSideLength`. -/
theorem polygonSideLength_def (r : ℝ) (N : ℕ) :
    polygonSideLength r N = 2 * r * Real.sin (Real.pi / (N : ℝ)) := by
  rfl

/-- Pointwise evaluation formula for `PolygonalVortexCrystal.polygonSideLength`. -/
@[simp, grind =]
theorem polygonSideLength_apply (r : ℝ) (N : ℕ) :
    polygonSideLength r N = 2 * r * Real.sin (Real.pi / (N : ℝ)) := by
  rfl

theorem polygonSideLength_pos {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 2 ≤ N) :
    0 < polygonSideLength r N := by
  rw [polygonSideLength_def]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hpiN_pos : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos hNpos
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpiN_lt : Real.pi / (N : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hNpos]
    nlinarith [Real.pi_pos]
  exact mul_pos (mul_pos zero_lt_two hr) (Real.sin_pos_of_pos_of_lt_pi hpiN_pos hpiN_lt)

/-- Characteristic inter-vortex separation $d = \min\{r, L_N\}$ for the $(1 + N)$-vortex polygonal
configuration of radius $r$. -/
def crystalMinDist (r : ℝ) (N : ℕ) : ℝ :=
  min r (polygonSideLength r N)

/-- Definitional formula for `PolygonalVortexCrystal.crystalMinDist`. -/
theorem crystalMinDist_def (r : ℝ) (N : ℕ) :
    crystalMinDist r N = min r (polygonSideLength r N) := by
  rfl

/-- Pointwise evaluation formula for `PolygonalVortexCrystal.crystalMinDist`. -/
@[simp, grind =]
theorem crystalMinDist_apply (r : ℝ) (N : ℕ) :
    crystalMinDist r N = min r (polygonSideLength r N) := by
  rfl

theorem crystalMinDist_le_radius (r : ℝ) (N : ℕ) : crystalMinDist r N ≤ r := by
  rw [crystalMinDist_def]
  exact min_le_left _ _

theorem crystalMinDist_le_side (r : ℝ) (N : ℕ) :
    crystalMinDist r N ≤ polygonSideLength r N := by
  rw [crystalMinDist_def]
  exact min_le_right _ _

theorem crystalMinDist_pos {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 2 ≤ N) :
    0 < crystalMinDist r N := by
  rw [crystalMinDist_def]
  exact lt_min hr (polygonSideLength_pos hr hN)

/-- Angular rotation speed $\mathsf{a} = \frac{\Gamma}{4 \pi r^2} (N - 1 + 2\gamma)$ of the
$(1 + N)$-vortex polygonal relative equilibrium. -/
def crystalAngularSpeed (Γ γ r : ℝ) (N : ℕ) : ℝ :=
  Γ / (4 * Real.pi * r ^ 2) * ((N : ℝ) - 1 + 2 * γ)

/-- Definitional formula for `PolygonalVortexCrystal.crystalAngularSpeed`. -/
theorem crystalAngularSpeed_def (Γ γ r : ℝ) (N : ℕ) :
    crystalAngularSpeed Γ γ r N = Γ / (4 * Real.pi * r ^ 2) * ((N : ℝ) - 1 + 2 * γ) := by
  rfl

/-- Pointwise evaluation formula for `PolygonalVortexCrystal.crystalAngularSpeed`. -/
@[simp, grind =]
theorem crystalAngularSpeed_apply (Γ γ r : ℝ) (N : ℕ) :
    crystalAngularSpeed Γ γ r N = Γ / (4 * Real.pi * r ^ 2) * ((N : ℝ) - 1 + 2 * γ) := by
  rfl

@[grind =]
theorem crystalAngularSpeed_zero_center (Γ r : ℝ) (N : ℕ) :
    crystalAngularSpeed Γ 0 r N = Γ / (4 * Real.pi * r ^ 2) * ((N : ℝ) - 1) := by
  simp

@[grind =]
theorem crystalAngularSpeed_two_zero (Γ r : ℝ) :
    crystalAngularSpeed Γ 0 r 2 = Γ / (4 * Real.pi * r ^ 2) := by
  simp; norm_num

/-- Circulation vector $(\Gamma, \dots, \Gamma, \gamma \Gamma)$ on `Fin (N + 1)`, assigning
circulation $\Gamma$ to each of the $N$ outer polygon vortices and $\gamma \Gamma$ to the central
vortex at index `Fin.last N`. -/
def crystalCirculation (Γ γ : ℝ) (N : ℕ) : Fin (N + 1) → ℝ :=
  Fin.snoc (fun _ : Fin N ↦ Γ) (γ * Γ)

/-- Definitional formula for `PolygonalVortexCrystal.crystalCirculation`. -/
theorem crystalCirculation_def (Γ γ : ℝ) (N : ℕ) :
    crystalCirculation Γ γ N = Fin.snoc (fun _ : Fin N ↦ Γ) (γ * Γ) := by
  rfl

@[simp, grind =]
theorem crystalCirculation_castSucc (Γ γ : ℝ) {N : ℕ} (j : Fin N) :
    crystalCirculation Γ γ N j.castSucc = Γ := by
  rw [crystalCirculation_def, Fin.snoc_castSucc]

@[simp, grind =]
theorem crystalCirculation_last (Γ γ : ℝ) (N : ℕ) :
    crystalCirculation Γ γ N (Fin.last N) = γ * Γ := by
  rw [crystalCirculation_def, Fin.snoc_last]

/-- Rotating regular $(1 + N)$-vortex polygonal crystal trajectory on `Fin (N + 1)`: the outer
vortices (`j.castSucc` for `j : Fin N`) trace $r \exp(i(2\pi (j + 1)/N + \mathsf{a} t))$ and the
central vortex (`Fin.last N`) remains fixed at $0$. -/
def crystalOrbit (N : ℕ) (Γ γ r : ℝ) (t : ℝ) : Fin (N + 1) → ℂ :=
  Fin.snoc
    (fun j : Fin N ↦
      circleMap 0 r
        (2 * Real.pi * ((j : ℕ) + 1 : ℝ) / (N : ℝ) + crystalAngularSpeed Γ γ r N * t))
    0

/-- Definitional formula for `PolygonalVortexCrystal.crystalOrbit`. -/
theorem crystalOrbit_def (N : ℕ) (Γ γ r : ℝ) (t : ℝ) :
    crystalOrbit N Γ γ r t =
      Fin.snoc
        (fun j : Fin N ↦
          circleMap 0 r
            (2 * Real.pi * ((j : ℕ) + 1 : ℝ) / (N : ℝ) + crystalAngularSpeed Γ γ r N * t))
        0 := by
  rfl

@[simp, grind =]
theorem crystalOrbit_castSucc (N : ℕ) (Γ γ r t : ℝ) (j : Fin N) :
    crystalOrbit N Γ γ r t j.castSucc =
      circleMap 0 r
        (2 * Real.pi * ((j : ℕ) + 1 : ℝ) / (N : ℝ) + crystalAngularSpeed Γ γ r N * t) := by
  rw [crystalOrbit_def, Fin.snoc_castSucc]

@[simp, grind =]
theorem crystalOrbit_last (N : ℕ) (Γ γ r t : ℝ) :
    crystalOrbit N Γ γ r t (Fin.last N) = 0 := by
  rw [crystalOrbit_def, Fin.snoc_last]

theorem crystalOrbit_castSucc_eq_mul_polygonRoot (N : ℕ) (Γ γ r t : ℝ) (j : Fin N) :
    crystalOrbit N Γ γ r t j.castSucc =
      (r : ℂ) * polygonRoot N ((j : ℕ) + 1 : ℤ) *
        Complex.exp ((crystalAngularSpeed Γ γ r N * t : ℝ) * Complex.I) := by
  rw [crystalOrbit_castSucc, circleMap_zero, polygonRoot_def]
  push_cast
  have h1 : (2 * (Real.pi : ℂ) * ((j : ℂ) + 1) / (N : ℂ) +
      (crystalAngularSpeed Γ γ r N : ℂ) * (t : ℂ)) * Complex.I =
      (2 * (Real.pi : ℂ) * Complex.I * ((j : ℂ) + 1) / (N : ℂ)) +
        ((crystalAngularSpeed Γ γ r N : ℂ) * (t : ℂ) * Complex.I) := by ring
  rw [h1, Complex.exp_add]
  ring

theorem crystalOrbit_castSucc_eq_circleMap_zero_mul (N : ℕ) (Γ γ r t : ℝ) (j : Fin N) :
    crystalOrbit N Γ γ r t j.castSucc =
      polygonRoot N ((j : ℕ) + 1 : ℤ) *
        circleMap 0 r (crystalAngularSpeed Γ γ r N * t) := by
  rw [crystalOrbit_castSucc_eq_mul_polygonRoot, circleMap_zero]
  ring

theorem crystalOrbit_castSucc_eq_sub_one (N : ℕ) (Γ γ r t : ℝ) (j : Fin N) :
    crystalOrbit N Γ γ r t j.castSucc =
      circleMap 0 r (2 * Real.pi * (j : ℝ) / (N : ℝ) + crystalAngularSpeed Γ γ r N * t) *
        polygonRoot N 1 := by
  rw [crystalOrbit_castSucc_eq_mul_polygonRoot, circleMap_zero, polygonRoot_def,
    polygonRoot_def]
  push_cast
  have h1 : (2 * (Real.pi : ℂ) * Complex.I * ((j : ℂ) + 1) / (N : ℂ)) =
      (2 * (Real.pi : ℂ) * (j : ℂ) / (N : ℂ) * Complex.I) +
        (2 * (Real.pi : ℂ) * Complex.I * 1 / (N : ℂ)) := by ring
  rw [add_mul, Complex.exp_add, h1, Complex.exp_add]
  ring

end Geometry

/-! ### 2. Roots-of-unity interaction sums `S_{n,k}` and closed forms -/

section RootDiffSums

/-- The roots-of-unity interaction sum
$S_{n,k} = \sum_{l=1}^{N-1} \frac{\zeta_N^{lk}}{(\zeta_N^l - 1)^n}$. -/
def rootDiffSum (N n k : ℕ) : ℂ :=
  ∑ l ∈ Finset.Ico 1 N, (polygonRoot N l) ^ k / (polygonRoot N l - 1) ^ n

/-- Definitional formula for `PolygonalVortexCrystal.rootDiffSum`. -/
theorem rootDiffSum_def (N n k : ℕ) :
    rootDiffSum N n k =
      ∑ l ∈ Finset.Ico 1 N, (polygonRoot N l) ^ k / (polygonRoot N l - 1) ^ n := by
  rfl

/-- Pointwise evaluation formula for `PolygonalVortexCrystal.rootDiffSum`. -/
@[simp, grind =]
theorem rootDiffSum_apply (N n k : ℕ) :
    rootDiffSum N n k =
      ∑ l ∈ Finset.Ico 1 N, (polygonRoot N l) ^ k / (polygonRoot N l - 1) ^ n := by
  rfl

theorem rootDiffSum_eq_sum_Icc {N : ℕ} (hN : 1 ≤ N) (n k : ℕ) :
    rootDiffSum N n k =
      ∑ l ∈ Finset.Icc 1 (N - 1), (polygonRoot N l) ^ k / (polygonRoot N l - 1) ^ n := by
  rw [rootDiffSum_def, ← Finset.Ico_add_one_right_eq_Icc, Nat.sub_add_cancel hN]

@[grind =]
theorem rootDiffSum_zero_zero (N : ℕ) :
    rootDiffSum N 0 0 = ((N - 1 : ℕ) : ℂ) := by
  simp [Nat.card_Ico]

/-- Pascal-type recurrence $S_{n,k} = S_{n-1,k-1} + S_{n,k-1}$ for $n \ge 1$ and $k \ge 1$. -/
theorem rootDiffSum_add_one (N : ℕ) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    rootDiffSum N n k = rootDiffSum N (n - 1) (k - 1) + rootDiffSum N n (k - 1) := by
  simp only [rootDiffSum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Ico] at hl
  have hne : polygonRoot N l - 1 ≠ 0 := polygonRoot_sub_one_ne_zero hl.1 hl.2
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  rw [hk_eq, hn_eq, pow_succ, pow_succ]
  set ζ := polygonRoot N l
  have hid : ζ ^ (k - 1) * ζ / (ζ - 1) ^ ((n - 1) + 1) =
      ζ ^ (k - 1) / (ζ - 1) ^ (n - 1) + ζ ^ (k - 1) / (ζ - 1) ^ ((n - 1) + 1) := by
    rw [pow_succ]
    field_simp
    ring
  exact hid

/-- Iterated Pascal-triangle identity
$S_{n,k} = \sum_{j=0}^k \binom{k}{j} S_{n-k+j, 0}$ for $k \le n$. -/
theorem rootDiffSum_eq_sum_choose (N : ℕ) :
    ∀ k n : ℕ, k ≤ n →
      rootDiffSum N n k =
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * rootDiffSum N (n - k + j) 0
  | 0, n, _ => by simp
  | k + 1, n, hk => by
    have hn1 : 1 ≤ n := by omega
    have hkn : k ≤ n - 1 := by omega
    have hkn' : k ≤ n := by omega
    rw [rootDiffSum_add_one N hn1 (Nat.succ_pos k)]
    change rootDiffSum N (n - 1) k + rootDiffSum N n k =
      ∑ j ∈ Finset.range (k + 2), ((k + 1).choose j : ℂ) * rootDiffSum N (n - (k + 1) + j) 0
    rw [rootDiffSum_eq_sum_choose N k (n - 1) hkn, rootDiffSum_eq_sum_choose N k n hkn']
    have hshift1 :
        (∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * rootDiffSum N (n - 1 - k + j) 0) =
          rootDiffSum N (n - (k + 1)) 0 +
            ∑ j ∈ Finset.range k,
              (k.choose (j + 1) : ℂ) * rootDiffSum N (n - (k + 1) + (j + 1)) 0 := by
      rw [Finset.sum_range_succ' _ k]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero]
      rw [add_comm]
      congr 1
      · congr 1; omega
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 2; omega
    have hshift2 :
        (∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * rootDiffSum N (n - k + j) 0) =
          (∑ j ∈ Finset.range k,
              (k.choose j : ℂ) * rootDiffSum N (n - (k + 1) + (j + 1)) 0) +
            rootDiffSum N (n - (k + 1) + (k + 1)) 0 := by
      rw [Finset.sum_range_succ _ k]
      simp only [Nat.choose_self, Nat.cast_one, one_mul]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 2; omega
      · congr 1; omega
    rw [hshift1, hshift2]
    have hmid :
        (∑ j ∈ Finset.range k,
          (k.choose (j + 1) : ℂ) * rootDiffSum N (n - (k + 1) + (j + 1)) 0) +
        (∑ j ∈ Finset.range k,
          (k.choose j : ℂ) * rootDiffSum N (n - (k + 1) + (j + 1)) 0) =
        ∑ j ∈ Finset.range k,
          (((k + 1).choose (j + 1) : ℕ) : ℂ) * rootDiffSum N (n - (k + 1) + (j + 1)) 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← add_mul, Nat.choose_succ_succ k j]
      push_cast
      ring
    rw [Finset.sum_range_succ' (fun j ↦
        (((k + 1).choose j : ℕ) : ℂ) * rootDiffSum N (n - (k + 1) + j) 0) (k + 1)]
    rw [Finset.sum_range_succ (fun j ↦
        (((k + 1).choose (j + 1) : ℕ) : ℂ) * rootDiffSum N (n - (k + 1) + (j + 1)) 0) k]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, add_zero]
    rw [← hmid]
    ring

/-- Conjugation symmetry: the roots-of-unity sum $S_{n,k}$ is invariant under complex conjugation,
so its imaginary part vanishes identically. -/
theorem conj_rootDiffSum (N n k : ℕ) : conj (rootDiffSum N n k) = rootDiffSum N n k := by
  rw [rootDiffSum_def, map_sum]
  calc
    ∑ l ∈ Finset.Ico 1 N, conj ((polygonRoot N l) ^ k / (polygonRoot N l - 1) ^ n)
      = ∑ l ∈ Finset.Ico 1 N,
          (polygonRoot N ((N - l : ℕ) : ℤ)) ^ k /
            (polygonRoot N ((N - l : ℕ) : ℤ) - 1) ^ n := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          rw [Finset.mem_Ico] at hl
          simp only [map_div₀, map_pow, map_sub, map_one, conj_polygonRoot]
          rw [polygonRoot_nat_sub (Nat.le_of_lt hl.2)]
    _ = ∑ l ∈ Finset.Ico (N + 1 - N) (N + 1 - 1),
          (polygonRoot N l) ^ k / (polygonRoot N l - 1) ^ n :=
          Finset.sum_Ico_reflect
            (fun l ↦ (polygonRoot N l) ^ k / (polygonRoot N l - 1) ^ n) 1 (Nat.le_succ N)
    _ = rootDiffSum N n k := by
          rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel]
          rfl

/-- Real-valuedness of `rootDiffSum`: $\mathrm{Im}(S_{n,k}) = 0$ for all $N, n, k$. -/
@[grind =]
theorem im_rootDiffSum_eq_zero (N n k : ℕ) : (rootDiffSum N n k).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_rootDiffSum N n k)

/-- Real coercion representation $S_{n,k} = \mathrm{Re}(S_{n,k})$ in $\mathbb{C}$. -/
theorem rootDiffSum_eq_re (N n k : ℕ) :
    rootDiffSum N n k = ((rootDiffSum N n k).re : ℂ) :=
  (Complex.conj_eq_iff_re.mp (conj_rootDiffSum N n k)).symm

private lemma rootDiffSum_add_conj_pair {ζ : ℂ} (hζ0 : ζ ≠ 0) (hζ1 : ζ ≠ 1) :
    1 / (ζ - 1) + 1 / (ζ⁻¹ - 1) = -1 := by
  have hinv : ζ⁻¹ - 1 ≠ 0 := by
    intro h
    apply hζ1
    have h' : ζ⁻¹ = 1 := sub_eq_zero.mp h
    simpa using congrArg Inv.inv h'
  have hsub : ζ - 1 ≠ 0 := sub_ne_zero.mpr hζ1
  field_simp
  ring

/-- Explicit closed form $S_{1,0} = -\frac{N - 1}{2}$ for $N \ge 2$. -/
theorem rootDiffSum_one_zero {N : ℕ} (hN : 2 ≤ N) :
    rootDiffSum N 1 0 = -(((N : ℝ) - 1) / 2 : ℂ) := by
  have hrefl : rootDiffSum N 1 0 =
      ∑ l ∈ Finset.Ico 1 N, (1 : ℂ) / (polygonRoot N (-l) - 1) := by
    rw [rootDiffSum_def]
    calc
      ∑ l ∈ Finset.Ico 1 N, (polygonRoot N l) ^ 0 / (polygonRoot N l - 1) ^ 1
        = ∑ l ∈ Finset.Ico 1 N, (1 : ℂ) / (polygonRoot N l - 1) := by simp
      _ = ∑ l ∈ Finset.Ico (N + 1 - N) (N + 1 - 1), (1 : ℂ) / (polygonRoot N l - 1) := by
          simp
      _ = ∑ l ∈ Finset.Ico 1 N, (1 : ℂ) / (polygonRoot N ((N - l : ℕ) : ℤ) - 1) := by
          rw [← Finset.sum_Ico_reflect (fun l ↦ (1 : ℂ) / (polygonRoot N l - 1)) 1
            (Nat.le_succ N)]
      _ = ∑ l ∈ Finset.Ico 1 N, (1 : ℂ) / (polygonRoot N (-l) - 1) := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          rw [Finset.mem_Ico] at hl
          rw [polygonRoot_nat_sub (Nat.le_of_lt hl.2)]
  have hdouble : (2 : ℂ) * rootDiffSum N 1 0 = -((N - 1 : ℕ) : ℂ) := by
    calc
      (2 : ℂ) * rootDiffSum N 1 0 = rootDiffSum N 1 0 + rootDiffSum N 1 0 := by ring
      _ = (∑ l ∈ Finset.Ico 1 N, (1 : ℂ) / (polygonRoot N l - 1)) +
            (∑ l ∈ Finset.Ico 1 N, (1 : ℂ) / (polygonRoot N (-l) - 1)) := by
          conv_lhs =>
            lhs
            rw [rootDiffSum_def]
          conv_lhs =>
            rhs
            rw [hrefl]
          simp
      _ = ∑ l ∈ Finset.Ico 1 N,
            ((1 : ℂ) / (polygonRoot N l - 1) + (1 : ℂ) / ((polygonRoot N l)⁻¹ - 1)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [polygonRoot_neg]
      _ = ∑ _l ∈ Finset.Ico 1 N, (-1 : ℂ) := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          rw [Finset.mem_Ico] at hl
          exact rootDiffSum_add_conj_pair (polygonRoot_ne_zero N l)
            (sub_ne_zero.mp (polygonRoot_sub_one_ne_zero hl.1 hl.2))
      _ = -((N - 1 : ℕ) : ℂ) := by
          simp [Nat.card_Ico]
  have hN1 : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by
    have : 1 ≤ N := by omega
    rw [Nat.cast_sub this, Nat.cast_one]
  rw [hN1] at hdouble
  linear_combination hdouble / 2

/-- Explicit closed form $S_{1,1} = \frac{N - 1}{2}$ for $N \ge 2$. -/
theorem rootDiffSum_one_one {N : ℕ} (hN : 2 ≤ N) :
    rootDiffSum N 1 1 = (((N : ℝ) - 1) / 2 : ℂ) := by
  rw [rootDiffSum_add_one N le_rfl le_rfl, Nat.sub_self, rootDiffSum_zero_zero,
    rootDiffSum_one_zero hN]
  have hN1 : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [hN1]
  push_cast
  ring

private lemma geom_sum_poly_eq_prod_roots {N : ℕ} (hN : 1 ≤ N) :
    (∑ j ∈ Finset.range N, Polynomial.X ^ j : Polynomial ℂ) =
      ∏ l ∈ Finset.Ico 1 N, (Polynomial.X - Polynomial.C (polygonRoot N l)) := by
  have hprim := isPrimitiveRoot_polygonRoot_one hN
  have hfac := X_pow_sub_C_eq_prod hprim hN (one_pow N)
  have hleft : (Polynomial.X ^ N - Polynomial.C (1 : ℂ)) =
      (Polynomial.X - 1) * ∑ j ∈ Finset.range N, Polynomial.X ^ j := by
    rw [Polynomial.C_1, ← mul_geom_sum]
  have hright :
      (∏ i ∈ Finset.range N, (Polynomial.X - Polynomial.C (polygonRoot N 1 ^ i * 1))) =
      (Polynomial.X - 1) *
        ∏ l ∈ Finset.Ico 1 N, (Polynomial.X - Polynomial.C (polygonRoot N l)) := by
    rw [Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot hN]
    simp only [pow_zero, mul_one, Polynomial.C_1]
    congr 1
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [polygonRoot_one_pow]
  rw [hleft, hright] at hfac
  exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (1 : ℂ)) hfac

private lemma taylor_one_geom_sum_eq_prod {N : ℕ} (hN : 1 ≤ N) :
    Polynomial.taylor (1 : ℂ) (∑ j ∈ Finset.range N, Polynomial.X ^ j) =
      ∏ l ∈ Finset.Ico 1 N, (Polynomial.X + Polynomial.C (1 - polygonRoot N l)) := by
  rw [geom_sum_poly_eq_prod_roots hN, Polynomial.taylor_apply, Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_sub, map_one]
  ring

private lemma taylor_one_geom_sum_coeff (N k : ℕ) :
    (Polynomial.taylor (1 : ℂ) (∑ j ∈ Finset.range N, Polynomial.X ^ j)).coeff k =
      ((N.choose (k + 1) : ℕ) : ℂ) := by
  rw [map_sum]
  simp_rw [Polynomial.taylor_X_pow, Polynomial.finsetSum_coeff, Polynomial.coeff_X_add_C_pow,
    one_pow, one_mul, ← Nat.cast_sum]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hk : (∑ x ∈ Finset.range N, x.choose k) = N.choose (k + 1) := by
      by_cases hkn : k < N
      · have hsplit : Finset.range N = Finset.range k ∪ Finset.Ico k N := by
          ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range k) (Finset.Ico k N) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [Finset.mem_range] at hx1
          rw [Finset.mem_Ico] at hx2
          omega
        rw [hsplit, Finset.sum_union hdisj]
        have hzero : (∑ x ∈ Finset.range k, x.choose k) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hx)
        rw [hzero, zero_add]
        have hN1 : N = (N - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hN)).symm
        rw [hN1, Finset.Ico_add_one_right_eq_Icc, Nat.sum_Icc_choose]
      · have hle : N ≤ k := Nat.le_of_not_lt hkn
        have hzero : (∑ x ∈ Finset.range N, x.choose k) = 0 :=
          Finset.sum_eq_zero fun x hx ↦
            Nat.choose_eq_zero_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hx) hle)
        rw [hzero, Nat.choose_eq_zero_of_lt (by omega)]
    rw [hk]

private lemma coeff_two_prod_one_add_X {ι : Type*} (s : Finset ι) (b : ι → ℂ) :
    2 * (∏ i ∈ s, (1 + Polynomial.C (b i) * Polynomial.X)).coeff 2 =
      (∑ i ∈ s, b i) ^ 2 - ∑ i ∈ s, b i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx, Finset.sum_insert hx]
      set P : Polynomial ℂ := ∏ i ∈ s, (1 + Polynomial.C (b i) * Polynomial.X)
      have h1 : P.coeff 1 = ∑ i ∈ s, b i := by
        clear ih hx
        induction s using Finset.induction_on with
        | empty => simp [P, Polynomial.coeff_one]
        | @insert y t hy ih_t =>
            have hPt : (∏ i ∈ insert y t, (1 + Polynomial.C (b i) * Polynomial.X)).coeff 1 =
                ((1 + Polynomial.C (b y) * Polynomial.X) *
                  ∏ i ∈ t, (1 + Polynomial.C (b i) * Polynomial.X)).coeff 1 := by
              rw [Finset.prod_insert hy]
            set Q : Polynomial ℂ := ∏ i ∈ t, (1 + Polynomial.C (b i) * Polynomial.X)
            have hq0 : Q.coeff 0 = 1 := by
              rw [Polynomial.coeff_zero_prod]
              exact Finset.prod_eq_one fun i _ ↦ by simp
            have hmul1 : ((1 + Polynomial.C (b y) * Polynomial.X) * Q).coeff 1 =
                Q.coeff 1 + b y * Q.coeff 0 := by
              rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
                Polynomial.X_mul, Polynomial.coeff_mul_X, add_comm]
            rw [Finset.sum_insert hy, ← ih_t, hPt, hmul1, hq0, mul_one, add_comm]
      have hmul2 : ((1 + Polynomial.C (b x) * Polynomial.X) * P).coeff 2 =
          P.coeff 2 + b x * P.coeff 1 := by
        rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.X_mul, show (2 : ℕ) = 1 + 1 by rfl, Polynomial.coeff_mul_X]
      rw [hmul2, h1]
      linear_combination ih

private lemma prod_one_sub_polygonRoot_eq {N : ℕ} (hN : 1 ≤ N) :
    ∏ l ∈ Finset.Ico 1 N, (1 - polygonRoot N l) = (N : ℂ) := by
  have h := congrArg (Polynomial.eval (0 : ℂ)) (taylor_one_geom_sum_eq_prod hN)
  rw [Polynomial.eval_prod] at h
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add] at h
  rw [← h, ← Polynomial.coeff_zero_eq_eval_zero, taylor_one_geom_sum_coeff N 0]
  simp

private lemma coeff_two_geom_sum_div_prod {N : ℕ} (hN : 2 ≤ N) :
    ∏ l ∈ Finset.Ico 1 N, (1 + Polynomial.C ((1 - polygonRoot N l)⁻¹) * Polynomial.X) =
      Polynomial.C ((N : ℂ)⁻¹) *
        (∑ j ∈ Finset.range N, (Polynomial.C ((1 : ℂ)) + Polynomial.X) ^ j) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprod0 : ∏ l ∈ Finset.Ico 1 N, (1 - polygonRoot N l) = (N : ℂ) :=
    prod_one_sub_polygonRoot_eq (by omega)
  have hrev : ∀ l ∈ Finset.Ico 1 N,
      Polynomial.C (1 - polygonRoot N l) *
        (1 + Polynomial.C ((1 - polygonRoot N l)⁻¹) * Polynomial.X) =
          Polynomial.X + Polynomial.C (1 - polygonRoot N l) := by
    intro l hl
    rw [Finset.mem_Ico] at hl
    have hne : 1 - polygonRoot N l ≠ 0 := by
      intro h0
      apply polygonRoot_sub_one_ne_zero hl.1 hl.2
      linear_combination -h0
    rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, one_mul, add_comm]
  have hmul : Polynomial.C (N : ℂ) *
      (∏ l ∈ Finset.Ico 1 N, (1 + Polynomial.C ((1 - polygonRoot N l)⁻¹) * Polynomial.X)) =
      ∏ l ∈ Finset.Ico 1 N, (Polynomial.X + Polynomial.C (1 - polygonRoot N l)) := by
    rw [← hprod0, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl hrev
  have htay := taylor_one_geom_sum_eq_prod (by omega : 1 ≤ N)
  rw [Polynomial.taylor_apply, Polynomial.sum_comp] at htay
  simp only [Polynomial.pow_comp, Polynomial.X_comp] at htay
  rw [← htay] at hmul
  apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hN0)
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hN0, map_one, one_mul, hmul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_one, add_comm]

private lemma esymm_inv_one_sub_root {N : ℕ} (hN : 2 ≤ N) :
    (∑ l ∈ Finset.Ico 1 N, (1 : ℂ) / (1 - polygonRoot N l)) ^ 2 -
      ∑ l ∈ Finset.Ico 1 N, ((1 : ℂ) / (1 - polygonRoot N l)) ^ 2 =
        (((N : ℂ) - 1) * ((N : ℂ) - 2)) / 3 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 := coeff_two_prod_one_add_X (Finset.Ico 1 N) (fun l ↦ (1 - polygonRoot N l)⁻¹)
  rw [coeff_two_geom_sum_div_prod hN] at h2
  have hsum_eq :
      (Polynomial.C ((N : ℂ)⁻¹) *
        ∑ j ∈ Finset.range N, (Polynomial.C (1 : ℂ) + Polynomial.X) ^ j).coeff 2 =
          (N : ℂ)⁻¹ * ((N.choose 3 : ℕ) : ℂ) := by
    rw [Polynomial.coeff_C_mul]
    congr 1
    have hcomp : (∑ j ∈ Finset.range N, (Polynomial.C (1 : ℂ) + Polynomial.X) ^ j) =
        Polynomial.taylor (1 : ℂ) (∑ j ∈ Finset.range N, Polynomial.X ^ j) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.taylor_X_pow, add_comm]
    rw [hcomp, taylor_one_geom_sum_coeff N 2]
  rw [hsum_eq] at h2
  have hchoose3 : ((N.choose 3 : ℕ) : ℂ) = (N : ℂ) * ((N : ℂ) - 1) * ((N : ℂ) - 2) / 6 := by
    have hnat : 6 * N.choose 3 = N * (N - 1) * (N - 2) := by
      have hdesc := (Nat.descFactorial_eq_factorial_mul_choose N 3).symm
      rw [show Nat.factorial 3 = 6 by decide, Nat.descFactorial_succ, Nat.descFactorial_succ,
        Nat.descFactorial_one] at hdesc
      nlinarith
    have hcast : (6 : ℂ) * ((N.choose 3 : ℕ) : ℂ) = (N : ℂ) * ((N : ℂ) - 1) * ((N : ℂ) - 2) := by
      have hc := congrArg (fun k : ℕ ↦ (k : ℂ)) hnat
      push_cast [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub hN] at hc
      exact hc
    linear_combination hcast / 6
  rw [hchoose3] at h2
  simp_rw [one_div]
  rw [← h2]
  field_simp
  ring

/-- Explicit closed form $S_{2,0} = -\frac{(N - 1)(N - 5)}{12}$ for $N \ge 2$. -/
theorem rootDiffSum_two_zero {N : ℕ} (hN : 2 ≤ N) :
    rootDiffSum N 2 0 = -(((N : ℝ) - 1) * ((N : ℝ) - 5) / 12 : ℂ) := by
  have hs20 : rootDiffSum N 2 0 =
      ∑ l ∈ Finset.Ico 1 N, ((1 : ℂ) / (1 - polygonRoot N l)) ^ 2 := by
    rw [rootDiffSum_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [pow_zero]
    rw [show (polygonRoot N l - 1) ^ 2 = (1 - polygonRoot N l) ^ 2 by ring, one_div_pow]
  rw [hs20]
  have h1 := esymm_inv_one_sub_root hN
  have hs1 : (∑ l ∈ Finset.Ico 1 N, (1 : ℂ) / (1 - polygonRoot N l)) = ((N : ℂ) - 1) / 2 := by
    calc
      (∑ l ∈ Finset.Ico 1 N, (1 : ℂ) / (1 - polygonRoot N l))
        = -rootDiffSum N 1 0 := by
            rw [rootDiffSum_def, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            simp only [pow_zero, pow_one]
            rw [show polygonRoot N l - 1 = -(1 - polygonRoot N l) by ring, div_neg, neg_neg]
      _ = ((N : ℂ) - 1) / 2 := by
            rw [rootDiffSum_one_zero hN]
            push_cast
            ring
  rw [hs1] at h1
  push_cast
  linear_combination -h1

/-- Explicit closed form $S_{2,1} = \frac{1 - N^2}{12}$ for $N \ge 2$. -/
theorem rootDiffSum_two_one {N : ℕ} (hN : 2 ≤ N) :
    rootDiffSum N 2 1 = ((1 - (N : ℝ) ^ 2) / 12 : ℂ) := by
  rw [rootDiffSum_add_one N (by decide) (by decide), show (2 : ℕ) - 1 = 1 by rfl,
    show (1 : ℕ) - 1 = 0 by rfl, rootDiffSum_one_zero hN, rootDiffSum_two_zero hN]
  push_cast
  ring

/-- Explicit closed form $S_{2,2} = S_{2,0} = -\frac{(N - 1)(N - 5)}{12}$ for $N \ge 2$. -/
theorem rootDiffSum_two_two {N : ℕ} (hN : 2 ≤ N) :
    rootDiffSum N 2 2 = -(((N : ℝ) - 1) * ((N : ℝ) - 5) / 12 : ℂ) := by
  rw [rootDiffSum_eq_sum_choose N 2 2 le_rfl]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
    Nat.cast_ofNat, one_mul, tsub_self, zero_add]
  rw [rootDiffSum_zero_zero, rootDiffSum_one_zero hN, rootDiffSum_two_zero hN]
  have hN1 : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [hN1]
  push_cast
  ring

theorem rootDiffSum_two_two_eq_two_zero {N : ℕ} (hN : 2 ≤ N) :
    rootDiffSum N 2 2 = rootDiffSum N 2 0 := by
  rw [rootDiffSum_two_two hN, rootDiffSum_two_zero hN]

end RootDiffSums

/-! ### 3. Critical central-to-outer circulation ratio and logarithmic Taylor coefficients -/

section CriticalConstants

/-- The critical central-to-outer circulation ratio
$\gamma_N^* = \frac{(N - 1)(N - 5)}{12} = -S_{2,2}$ at which the second-order elliptical viscous
deformation of the outer vortices vanishes. -/
def criticalCentralRatio (N : ℕ) : ℝ :=
  ((N : ℝ) - 1) * ((N : ℝ) - 5) / 12

/-- Definitional formula for `PolygonalVortexCrystal.criticalCentralRatio`. -/
theorem criticalCentralRatio_def (N : ℕ) :
    criticalCentralRatio N = ((N : ℝ) - 1) * ((N : ℝ) - 5) / 12 := by
  rfl

/-- Pointwise evaluation formula for `PolygonalVortexCrystal.criticalCentralRatio`. -/
@[simp, grind =]
theorem criticalCentralRatio_apply (N : ℕ) :
    criticalCentralRatio N = ((N : ℝ) - 1) * ((N : ℝ) - 5) / 12 := by
  rfl

theorem criticalCentralRatio_eq_neg_re_rootDiffSum {N : ℕ} (hN : 2 ≤ N) :
    criticalCentralRatio N = -(rootDiffSum N 2 2).re := by
  rw [criticalCentralRatio_def, rootDiffSum_two_two hN]
  simp

theorem criticalCentralRatio_two : criticalCentralRatio 2 = -1 / 4 := by
  norm_num [criticalCentralRatio_def]

theorem criticalCentralRatio_five : criticalCentralRatio 5 = 0 := by
  norm_num [criticalCentralRatio_def]

theorem criticalCentralRatio_six : criticalCentralRatio 6 = 5 / 12 := by
  norm_num [criticalCentralRatio_def]

/-- Logarithmic interaction Taylor expansion coefficient
$c_{0,k} = (-1)^{k-1}$ and $c_{n,k} = \binom{n}{k} (-1)^{n + k - 1} \frac{d^n}{2 \pi n}$
for $n \ge 1$. -/
def taylorLogCoeff (d : ℝ) (n k : ℕ) : ℝ :=
  if n = 0 then (-1 : ℝ) ^ ((k : ℤ) - 1)
  else (n.choose k : ℝ) * (-1 : ℝ) ^ (((n + k : ℕ) : ℤ) - 1) * (d ^ n / (2 * Real.pi * n))

/-- Definitional formula for `PolygonalVortexCrystal.taylorLogCoeff`. -/
theorem taylorLogCoeff_def (d : ℝ) (n k : ℕ) :
    taylorLogCoeff d n k =
      if n = 0 then (-1 : ℝ) ^ ((k : ℤ) - 1)
      else (n.choose k : ℝ) * (-1 : ℝ) ^ (((n + k : ℕ) : ℤ) - 1) *
        (d ^ n / (2 * Real.pi * n)) := by
  rfl

/-- Pointwise evaluation formula for `PolygonalVortexCrystal.taylorLogCoeff`. -/
@[simp, grind =]
theorem taylorLogCoeff_apply (d : ℝ) (n k : ℕ) :
    taylorLogCoeff d n k =
      if n = 0 then (-1 : ℝ) ^ ((k : ℤ) - 1)
      else (n.choose k : ℝ) * (-1 : ℝ) ^ (((n + k : ℕ) : ℤ) - 1) *
        (d ^ n / (2 * Real.pi * n)) := by
  rfl

@[grind =]
theorem taylorLogCoeff_zero (d : ℝ) (k : ℕ) :
    taylorLogCoeff d 0 k = (-1 : ℝ) ^ ((k : ℤ) - 1) := by
  simp

@[grind =]
theorem taylorLogCoeff_succ (d : ℝ) (n k : ℕ) :
    taylorLogCoeff d (n + 1) k =
      ((n + 1).choose k : ℝ) * (-1 : ℝ) ^ (n + k) * (d ^ (n + 1) / (2 * Real.pi * (n + 1))) := by
  simp only [taylorLogCoeff_def, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  have hz : ((n + 1 + k : ℕ) : ℤ) - 1 = ((n + k : ℕ) : ℤ) := by omega
  rw [hz, zpow_natCast]
  push_cast
  ring

theorem taylorLogCoeff_one_zero (d : ℝ) :
    taylorLogCoeff d 1 0 = d / (2 * Real.pi) := by
  rw [taylorLogCoeff_succ]
  simp

end CriticalConstants

/-! ### 4. Global Kirchhoff trajectory, invariants, and negative non-stationary witness -/

section KirchhoffCrystal

private lemma crystalOrbit_pairwise_ne {N : ℕ} (hN : 2 ≤ N) (Γ γ : ℝ) {r : ℝ} (hr : 0 < r)
    (t : ℝ) :
    Pairwise fun j k : Fin (N + 1) ↦ crystalOrbit N Γ γ r t j ≠ crystalOrbit N Γ γ r t k := by
  have hN1 : 1 ≤ N := by omega
  have hexp_ne : Complex.exp ((crystalAngularSpeed Γ γ r N * t : ℝ) * Complex.I) ≠ 0 :=
    Complex.exp_ne_zero _
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hout_ne0 : ∀ j : Fin N, crystalOrbit N Γ γ r t j.castSucc ≠ 0 := by
    intro j
    rw [crystalOrbit_castSucc_eq_mul_polygonRoot]
    exact mul_ne_zero (mul_ne_zero hr_ne (polygonRoot_ne_zero N _)) hexp_ne
  intro j k hjk
  cases j using Fin.lastCases with
  | last =>
      cases k using Fin.lastCases with
      | last => exact absurd rfl hjk
      | cast k =>
          rw [crystalOrbit_last]
          exact (hout_ne0 k).symm
  | cast j =>
      cases k using Fin.lastCases with
      | last =>
          rw [crystalOrbit_last]
          exact hout_ne0 j
      | cast k =>
          intro heq
          apply hjk
          rw [crystalOrbit_castSucc_eq_mul_polygonRoot,
            crystalOrbit_castSucc_eq_mul_polygonRoot] at heq
          have hroot : polygonRoot N ((j : ℕ) + 1 : ℤ) = polygonRoot N ((k : ℕ) + 1 : ℤ) := by
            have heq' := mul_right_cancel₀ hexp_ne heq
            exact mul_left_cancel₀ hr_ne heq'
          have hpow : (polygonRoot N 1) ^ ((j : ℕ) + 1) = (polygonRoot N 1) ^ ((k : ℕ) + 1) := by
            simpa only [polygonRoot_one_pow, Nat.cast_add, Nat.cast_one] using hroot
          have hpow' : (polygonRoot N 1) ^ (j : ℕ) = (polygonRoot N 1) ^ (k : ℕ) := by
            have h1 : polygonRoot N 1 ≠ 0 := polygonRoot_ne_zero N 1
            rw [pow_succ, pow_succ] at hpow
            exact mul_right_cancel₀ h1 hpow
          have hval : (j : ℕ) = (k : ℕ) :=
            (isPrimitiveRoot_polygonRoot_one hN1).pow_inj j.isLt k.isLt hpow'
          exact congrArg Fin.castSucc (Fin.ext hval)

private lemma outer_biotSavart_pair_sum {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : 0 < r)
    (j : Fin N) (w : ℂ) (hw : ‖w‖ = r) :
    (∑ k ∈ Finset.univ.erase j,
      TauCeti.PDE.planarBiotSavartKernel
        (polygonRoot N ((j : ℕ) + 1 : ℤ) * w - polygonRoot N ((k : ℕ) + 1 : ℤ) * w)) =
      (Complex.I * (polygonRoot N ((j : ℕ) + 1 : ℤ) * w) / (2 * Real.pi * r ^ 2)) *
        (((N : ℝ) - 1) / 2 : ℂ) := by
  have hN1 : 1 ≤ N := by omega
  have hkernel : ∀ k ∈ Finset.univ.erase j,
      TauCeti.PDE.planarBiotSavartKernel
        (polygonRoot N ((j : ℕ) + 1 : ℤ) * w - polygonRoot N ((k : ℕ) + 1 : ℤ) * w) =
      (Complex.I * (polygonRoot N ((j : ℕ) + 1 : ℤ) * w) / (2 * Real.pi * r ^ 2)) *
        (polygonRoot N ((k : ℤ) - (j : ℤ)) / (polygonRoot N ((k : ℤ) - (j : ℤ)) - 1)) := by
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    set ζj := polygonRoot N ((j : ℕ) + 1 : ℤ)
    set ζk := polygonRoot N ((k : ℕ) + 1 : ℤ)
    set ζd := polygonRoot N ((k : ℤ) - (j : ℤ))
    have hmul_root : ζk = ζj * ζd := by
      simp only [ζk, ζj, ζd, ← polygonRoot_add]
      congr 1; ring
    have hdiff : ζj * w - ζk * w = (ζj * w) * (1 - ζd) := by
      rw [hmul_root]; ring
    have hζd_ne1 : 1 - ζd ≠ 0 := by
      intro h0
      have h1 : ζd = 1 := by linear_combination -h0
      have hjk' : (j : ℕ) = (k : ℕ) := by
        have hroot : polygonRoot N (j : ℕ) = polygonRoot N (k : ℕ) := by
          have hkj_eq : ζk = ζj := by rw [hmul_root, h1, mul_one]
          have hpow1 : polygonRoot N (k : ℕ) * polygonRoot N 1 =
              polygonRoot N (j : ℕ) * polygonRoot N 1 := by
            simpa only [ζk, ζj, polygonRoot_add] using hkj_eq
          exact (mul_right_cancel₀ (polygonRoot_ne_zero N 1) hpow1).symm
        exact polygonRoot_injOn hN1 j.isLt k.isLt hroot
      exact hkj (Fin.ext hjk').symm
    have hnorm_ζj : ‖ζj‖ = 1 := norm_polygonRoot N _
    have hnorm_prod : ‖ζj * w‖ = r := by rw [norm_mul, hnorm_ζj, one_mul, hw]
    have hnorm_sq : ‖(ζj * w) * (1 - ζd)‖ ^ 2 = r ^ 2 * ‖1 - ζd‖ ^ 2 := by
      rw [norm_mul, hnorm_prod, mul_pow]
    have hnorm_sub_sq : ((‖1 - ζd‖ ^ 2 : ℝ) : ℂ) = (1 - ζd) * (1 - ζd⁻¹) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_sub, map_one,
        ← polygonRoot_inv_eq_conj]
      ring
    rw [hdiff, TauCeti.PDE.planarBiotSavartKernel_def, ← Complex.ofReal_pow, hnorm_sq,
      Complex.ofReal_mul, Complex.ofReal_pow, hnorm_sub_sq]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hζd_ne0 : ζd ≠ 0 := polygonRoot_ne_zero N _
    have hζd_sub : ζd - 1 ≠ 0 := by
      intro h0; exact hζd_ne1 (by linear_combination -h0)
    have hinv_ne1 : 1 - ζd⁻¹ ≠ 0 := by
      intro h0
      apply hζd_sub
      have h1 : ζd⁻¹ = 1 := by linear_combination -h0
      have : ζd = 1 := by simpa using congrArg Inv.inv h1
      rw [this, sub_self]
    field_simp
  rw [Finset.sum_congr rfl hkernel, ← Finset.mul_sum]
  congr 1
  have hbij :
      (∑ k ∈ Finset.univ.erase j,
        polygonRoot N ((k : ℤ) - (j : ℤ)) / (polygonRoot N ((k : ℤ) - (j : ℤ)) - 1)) =
      ∑ l ∈ Finset.Ico 1 N, polygonRoot N l / (polygonRoot N l - 1) := by
    refine Finset.sum_nbij'
      (fun k : Fin N ↦ if (j : ℕ) < (k : ℕ) then (k : ℕ) - (j : ℕ) else N + (k : ℕ) - (j : ℕ))
      (fun l : ℕ ↦ ⟨((j : ℕ) + l) % N, Nat.mod_lt _ (by omega)⟩) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have hkj : (k : ℕ) ≠ (j : ℕ) := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
      rw [Finset.mem_Ico]
      split_ifs with hlt <;> omega
    · intro l hl
      rw [Finset.mem_Ico] at hl
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro hmod
      replace hmod : ((j : ℕ) + l) % N = (j : ℕ) := congrArg Fin.val hmod
      by_cases hlt : (j : ℕ) + l < N
      · rw [Nat.mod_eq_of_lt hlt] at hmod
        omega
      · have heq : (j : ℕ) + l = ((j : ℕ) + l - N) + N := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod
        omega
    · intro k hk
      have hkj : (k : ℕ) ≠ (j : ℕ) := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
      ext
      dsimp only
      split_ifs with hlt
      · have heq : (j : ℕ) + ((k : ℕ) - (j : ℕ)) = (k : ℕ) := by omega
        rw [heq, Nat.mod_eq_of_lt k.isLt]
      · have heq : (j : ℕ) + (N + (k : ℕ) - (j : ℕ)) = N + (k : ℕ) := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt k.isLt]
    · intro l hl
      rw [Finset.mem_Ico] at hl
      change (if (j : ℕ) < ((j : ℕ) + l) % N then ((j : ℕ) + l) % N - (j : ℕ)
        else N + ((j : ℕ) + l) % N - (j : ℕ)) = l
      by_cases hlt : (j : ℕ) + l < N
      · have hmod : ((j : ℕ) + l) % N = (j : ℕ) + l := Nat.mod_eq_of_lt hlt
        rw [hmod]
        split_ifs <;> omega
      · have heq : (j : ℕ) + l = ((j : ℕ) + l - N) + N := by omega
        have hmod : ((j : ℕ) + l) % N = (j : ℕ) + l - N := by
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hmod]
        split_ifs <;> omega
    · intro k hk
      have hkj : (k : ℕ) ≠ (j : ℕ) := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
      have hroot : polygonRoot N ((k : ℤ) - (j : ℤ)) =
          polygonRoot N
            (((if (j : ℕ) < (k : ℕ) then (k : ℕ) - (j : ℕ)
              else N + (k : ℕ) - (j : ℕ)) : ℕ) : ℤ) := by
        split_ifs with hlt
        · congr 1; omega
        · have hsub : ((N + (k : ℕ) - (j : ℕ) : ℕ) : ℤ) = (N : ℤ) + ((k : ℤ) - (j : ℤ)) := by
            omega
          rw [hsub, polygonRoot_add, polygonRoot_nat_eq_one hN1, one_mul]
      rw [hroot]
  rw [hbij]
  simpa only [rootDiffSum_def, pow_one] using rootDiffSum_one_one hN

/-- **Global Kirchhoff point-vortex trajectory of the $(1 + N)$-vortex polygonal crystal.**
For every $N \ge 2$, $\Gamma, \gamma \in \mathbb{R}$, and $r > 0$, `crystalOrbit N Γ γ r` solves
the Kirchhoff point-vortex system with circulations `crystalCirculation Γ γ N` on all of
$\mathbb{R}$. -/
theorem isKirchhoffVortexTrajectoryOn_crystalOrbit {N : ℕ} (hN : 2 ≤ N) (Γ γ : ℝ) {r : ℝ}
    (hr : 0 < r) :
    TauCeti.PDE.IsKirchhoffVortexTrajectoryOn (crystalCirculation Γ γ N) Set.univ
      (crystalOrbit N Γ γ r) := by
  rw [TauCeti.PDE.isKirchhoffVortexTrajectoryOn_univ_iff]
  refine ⟨crystalOrbit_pairwise_ne hN Γ γ hr, fun t j ↦ ?_⟩
  let ω := crystalAngularSpeed Γ γ r N
  cases j using Fin.lastCases with
  | last =>
      have hconst : (fun s : ℝ ↦ crystalOrbit N Γ γ r s (Fin.last N)) = fun _ ↦ 0 := by
        ext s; simp
      rw [hconst]
      suffices hv : TauCeti.PDE.kirchhoffVelocity (crystalCirculation Γ γ N)
          (crystalOrbit N Γ γ r t) (Fin.last N) = 0 by
        rw [hv]; exact hasDerivAt_const t 0
      rw [TauCeti.PDE.kirchhoffVelocity_apply, Fin.sum_univ_castSucc]
      simp only [crystalOrbit_last, crystalCirculation_castSucc, crystalCirculation_last,
        sub_self, TauCeti.PDE.planarBiotSavartKernel_zero, smul_zero, add_zero, zero_sub,
        TauCeti.PDE.planarBiotSavartKernel_neg, smul_neg, Finset.sum_neg_distrib, neg_eq_zero]
      have houter : ∀ k : Fin N,
          Γ • TauCeti.PDE.planarBiotSavartKernel (crystalOrbit N Γ γ r t k.castSucc) =
            ((Γ / (2 * Real.pi * r ^ 2) : ℝ) • Complex.I *
              circleMap 0 r (ω * t)) * polygonRoot N ((k : ℕ) + 1 : ℤ) := by
        intro k
        rw [crystalOrbit_castSucc_eq_circleMap_zero_mul, TauCeti.PDE.planarBiotSavartKernel_def]
        have hnorm : ‖polygonRoot N ((k : ℕ) + 1 : ℤ) * circleMap 0 r (ω * t)‖ = r := by
          rw [norm_mul, norm_polygonRoot, one_mul, norm_circleMap_zero, abs_of_pos hr]
        rw [hnorm, Complex.real_smul, Complex.real_smul]
        push_cast
        ring
      simp_rw [houter, ← Finset.mul_sum]
      have hsum0 : ∑ k : Fin N, polygonRoot N ((k : ℕ) + 1 : ℤ) = 0 := by
        have hrot : (∑ k : Fin N, polygonRoot N ((k : ℕ) + 1 : ℤ)) =
            polygonRoot N 1 * ∑ k : Fin N, polygonRoot N (k : ℕ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← polygonRoot_add, add_comm]
        rw [hrot, Fin.sum_univ_eq_sum_range (fun k ↦ polygonRoot N (k : ℕ)),
          sum_polygonRoot_range_eq_zero hN, mul_zero]
      rw [hsum0, mul_zero]
  | cast j =>
      have hfn : (fun s : ℝ ↦ crystalOrbit N Γ γ r s j.castSucc) = fun s ↦
          circleMap 0 r (2 * Real.pi * ((j : ℕ) + 1 : ℝ) / (N : ℝ) + ω * s) := by
        ext s; simp [ω]
      rw [hfn]
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * ((j : ℕ) + 1 : ℝ) / (N : ℝ) + ω * s)
          ω t := by
        simpa using ((hasDerivAt_id t).const_mul ω).const_add
          (2 * Real.pi * ((j : ℕ) + 1 : ℝ) / (N : ℝ))
      have hcirc := (hasDerivAt_circleMap 0 r
        (2 * Real.pi * ((j : ℕ) + 1 : ℝ) / (N : ℝ) + ω * t)).scomp t hlin
      refine hcirc.congr_deriv ?_
      rw [TauCeti.PDE.kirchhoffVelocity_apply, Fin.sum_univ_castSucc]
      simp only [crystalCirculation_castSucc, crystalCirculation_last, crystalOrbit_last, sub_zero]
      set w : ℂ := circleMap 0 r (ω * t)
      have hw : ‖w‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr]
      have horb : ∀ k : Fin N,
          crystalOrbit N Γ γ r t k.castSucc = polygonRoot N ((k : ℕ) + 1 : ℤ) * w := by
        intro k
        exact crystalOrbit_castSucc_eq_circleMap_zero_mul N Γ γ r t k
      have hsum_erase :
          (∑ k : Fin N,
            Γ • TauCeti.PDE.planarBiotSavartKernel
              (crystalOrbit N Γ γ r t j.castSucc - crystalOrbit N Γ γ r t k.castSucc)) =
          Γ • ∑ k ∈ Finset.univ.erase j,
            TauCeti.PDE.planarBiotSavartKernel
              (polygonRoot N ((j : ℕ) + 1 : ℤ) * w - polygonRoot N ((k : ℕ) + 1 : ℤ) * w) := by
        rw [← Finset.smul_sum]
        congr 1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), sub_self,
          TauCeti.PDE.planarBiotSavartKernel_zero, zero_add]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [horb j, horb k]
      rw [hsum_erase, outer_biotSavart_pair_sum hN hr j w hw, horb j]
      have hcenter :
          (γ * Γ) • TauCeti.PDE.planarBiotSavartKernel (polygonRoot N ((j : ℕ) + 1 : ℤ) * w) =
            (Complex.I * (polygonRoot N ((j : ℕ) + 1 : ℤ) * w) / (2 * Real.pi * r ^ 2)) *
              ((γ * Γ : ℝ) : ℂ) := by
        rw [TauCeti.PDE.planarBiotSavartKernel_def]
        have hnorm : ‖polygonRoot N ((j : ℕ) + 1 : ℤ) * w‖ = r := by
          rw [norm_mul, norm_polygonRoot, one_mul, hw]
        rw [hnorm, Complex.real_smul]
        push_cast
        ring
      rw [hcenter, Complex.real_smul]
      have hzj : circleMap 0 r (2 * Real.pi * ((j : ℕ) + 1 : ℝ) / (N : ℝ) + ω * t) =
          polygonRoot N ((j : ℕ) + 1 : ℤ) * w := by
        rw [← crystalOrbit_castSucc, horb j]
      rw [hzj]
      simp only [ω, crystalAngularSpeed_def, Complex.real_smul]
      push_cast
      ring

/-- Total circulation $\Gamma_{\mathrm{tot}} = \Gamma (N + \gamma)$ of the polygonal crystal. -/
theorem totalCirculation_crystalCirculation (Γ γ : ℝ) (N : ℕ) :
    TauCeti.PDE.totalCirculation (crystalCirculation Γ γ N) = Γ * ((N : ℝ) + γ) := by
  rw [TauCeti.PDE.totalCirculation_apply, Fin.sum_univ_castSucc]
  simp only [crystalCirculation_castSucc, crystalCirculation_last, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Vanishing of the complex linear impulse $M_\Gamma(z(t)) = 0$ for $N \ge 2$. -/
theorem linearImpulse_crystalOrbit {N : ℕ} (hN : 2 ≤ N) (Γ γ r t : ℝ) :
    TauCeti.PDE.linearImpulse (crystalCirculation Γ γ N) (crystalOrbit N Γ γ r t) = 0 := by
  rw [TauCeti.PDE.linearImpulse_apply, Fin.sum_univ_castSucc]
  simp only [crystalCirculation_castSucc, crystalCirculation_last, crystalOrbit_last, smul_zero,
    add_zero]
  have hterm : ∀ j : Fin N,
      Γ • crystalOrbit N Γ γ r t j.castSucc =
        ((Γ : ℂ) * circleMap 0 r (crystalAngularSpeed Γ γ r N * t)) *
          polygonRoot N ((j : ℕ) + 1 : ℤ) := by
    intro j
    rw [crystalOrbit_castSucc_eq_circleMap_zero_mul, Complex.real_smul]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hrot : (∑ j : Fin N, polygonRoot N ((j : ℕ) + 1 : ℤ)) =
      polygonRoot N 1 * ∑ j : Fin N, polygonRoot N (j : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← polygonRoot_add, add_comm]
  rw [hrot, Fin.sum_univ_eq_sum_range (fun j ↦ polygonRoot N (j : ℕ)),
    sum_polygonRoot_range_eq_zero hN, mul_zero, mul_zero]

/-- Exact angular impulse $L_\Gamma(z(t)) = \Gamma N r^2$ along the polygonal crystal orbit. -/
theorem angularImpulse_crystalOrbit (Γ γ r t : ℝ) (N : ℕ) :
    TauCeti.PDE.angularImpulse (crystalCirculation Γ γ N) (crystalOrbit N Γ γ r t) =
      Γ * (N : ℝ) * r ^ 2 := by
  rw [TauCeti.PDE.angularImpulse_apply, Fin.sum_univ_castSucc]
  simp only [crystalCirculation_castSucc, crystalCirculation_last, crystalOrbit_last, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
  have hnorm : ∀ j : Fin N, ‖crystalOrbit N Γ γ r t j.castSucc‖ ^ 2 = r ^ 2 := by
    intro j
    rw [crystalOrbit_castSucc, norm_circleMap_zero, sq_abs]
  simp_rw [hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Strict non-stationarity of rotating polygonal vortex crystals.** When $\Gamma \neq 0$,
$N \ge 2$, $r > 0$, and $N - 1 + 2\gamma \neq 0$, the stationary polygonal configuration at $t = 0$
is not a Kirchhoff point-vortex trajectory on $\mathbb{R}$. -/
theorem not_isKirchhoffVortexTrajectoryOn_const_crystalOrbit {N : ℕ} (hN : 2 ≤ N)
    {Γ γ r : ℝ} (hΓ : Γ ≠ 0) (hr : 0 < r) (hrot : (N : ℝ) - 1 + 2 * γ ≠ 0) :
    ¬ TauCeti.PDE.IsKirchhoffVortexTrajectoryOn (crystalCirculation Γ γ N) Set.univ
        (fun _ : ℝ ↦ crystalOrbit N Γ γ r 0) := by
  intro hstat
  have htraj := isKirchhoffVortexTrajectoryOn_crystalOrbit hN Γ γ hr
  rw [TauCeti.PDE.isKirchhoffVortexTrajectoryOn_univ_iff] at hstat htraj
  let j0 : Fin N := ⟨0, by omega⟩
  have hd_stat := hstat.2 0 j0.castSucc
  have hd_traj := htraj.2 0 j0.castSucc
  have hderiv_zero : HasDerivAt (fun s : ℝ ↦ crystalOrbit N Γ γ r s j0.castSucc) 0 0 := by
    have hv : TauCeti.PDE.kirchhoffVelocity (crystalCirculation Γ γ N)
        (crystalOrbit N Γ γ r 0) j0.castSucc = 0 :=
      hd_stat.unique (hasDerivAt_const 0 _)
    simpa only [hv] using hd_traj
  have hfn : (fun s : ℝ ↦ crystalOrbit N Γ γ r s j0.castSucc) = fun s ↦
      circleMap 0 r (2 * Real.pi * ((j0 : ℕ) + 1 : ℝ) / (N : ℝ) +
        crystalAngularSpeed Γ γ r N * s) := by
    ext s
    rw [crystalOrbit_castSucc]
  rw [hfn] at hderiv_zero
  have hlin : HasDerivAt
      (fun s : ℝ ↦ 2 * Real.pi * ((j0 : ℕ) + 1 : ℝ) / (N : ℝ) +
        crystalAngularSpeed Γ γ r N * s)
      (crystalAngularSpeed Γ γ r N) 0 := by
    simpa using ((hasDerivAt_id 0).const_mul (crystalAngularSpeed Γ γ r N)).const_add
      (2 * Real.pi * ((j0 : ℕ) + 1 : ℝ) / (N : ℝ))
  have hcirc := (hasDerivAt_circleMap 0 r (2 * Real.pi * ((j0 : ℕ) + 1 : ℝ) / (N : ℝ) +
      crystalAngularSpeed Γ γ r N * 0)).scomp 0 hlin
  have heq := hderiv_zero.unique hcirc
  rw [Complex.real_smul] at heq
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hω : crystalAngularSpeed Γ γ r N ≠ 0 := by
    rw [crystalAngularSpeed_def]
    exact mul_ne_zero (div_ne_zero hΓ (by positivity)) hrot
  have hcm_ne : circleMap 0 r (2 * Real.pi * ((j0 : ℕ) + 1 : ℝ) / (N : ℝ) +
      crystalAngularSpeed Γ γ r N * 0) ≠ 0 :=
    circleMap_ne_center hr.ne'
  have hprod_ne : (crystalAngularSpeed Γ γ r N : ℂ) *
      (circleMap 0 r (2 * Real.pi * ((j0 : ℕ) + 1 : ℝ) / (N : ℝ) +
        crystalAngularSpeed Γ γ r N * 0) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) (mul_ne_zero hcm_ne Complex.I_ne_zero)
  exact hprod_ne heq.symm

end KirchhoffCrystal

end PolygonalVortexCrystal

end
