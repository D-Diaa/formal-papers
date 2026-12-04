module

public import PaperLib.Analysis.HarmonicAnalysis.FiniteFieldSphere.Basic
public import PaperLib.Analysis.Interpolation.MultilinearRieszThorin
public import PaperLib.Combinatorics.Additive.FiniteFieldDistance.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

import PaperLib.Combinatorics.Additive.DotProductIncidence
import PaperLib.NumberTheory.Kloosterman.DiscriminantSum
import PaperLib.NumberTheory.Kloosterman.WeilBound.SharpBound
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Fourier Decay and Spherical Averaging over Finite Fields

General set averaging and spherical averaging operators on `Fin d → F`, sharp Kloosterman/Salié
Fourier decay on finite-field spheres, the Carbery–Stones–Wright / Koh–Shen Fourier-decay averaging
lemma, and the sharp $L^p \to L^r$ mapping polytope for spherical averaging over finite fields of
odd characteristic under standard Lean axioms.

## Main definitions

* `PaperLib.FiniteFieldSphere.setAvg`: normalized set averaging operator on `Fin d → F`.
* `PaperLib.FiniteFieldSphere.setAvgLinearMap`: `ℂ`-linear packaging of
  `PaperLib.FiniteFieldSphere.setAvg`.
* `PaperLib.FiniteFieldSphere.sphericalAvg`: normalized spherical averaging operator over $S_t$.
* `PaperLib.FiniteFieldSphere.sphericalAvgLinearMap`: `ℂ`-linear packaging of
  `PaperLib.FiniteFieldSphere.sphericalAvg`.
* `PaperLib.FiniteFieldSphere.surfaceFourier`: normalized surface inverse Fourier transform.
* `PaperLib.FiniteFieldSphere.averagingHull`: reciprocal-exponent polytope for spherical
  averaging.

## Main results

* `PaperLib.FiniteFieldSphere.probLpNorm_setAvg_le`: Young's $L^p \to L^r$ contraction for
  `PaperLib.FiniteFieldSphere.setAvg` when $1 \le r \le p \le \infty$.
* `PaperLib.FiniteFieldSphere.sphericalAvg_self_adjoint_real`,
  `PaperLib.FiniteFieldSphere.sphericalAvg_self_adjoint`,
  `PaperLib.FiniteFieldSphere.probLpNorm_sphericalAvg_le_of_le`: self-adjointness and Young's
  contraction for `PaperLib.FiniteFieldSphere.sphericalAvg`.
* `PaperLib.FiniteFieldSphere.norm_sum_addChar_sphere_le`,
  `PaperLib.FiniteFieldSphere.norm_surfaceFourier_sphere_le`: the Iosevich–Rudnev
  $2 |F|^{(d - 1) / 2}$ and $3 |F|^{-(d - 1) / 2}$ Kloosterman–Salié decay bounds on spheres
  of nonzero radius.
* `PaperLib.FiniteFieldSphere.probLpNorm_setAvg_le_of_surfaceFourier_bound`,
  `PaperLib.FiniteFieldSphere.probLpNorm_setAvg_real_le_of_surfaceFourier_bound`: general
  Fourier-decay averaging lemma at the critical pair $((k + 2) / (k + 1), k + 2)$ via
  Riesz–Thorin interpolation.
* `PaperLib.FiniteFieldSphere.mem_averagingHull_iff`,
  `PaperLib.FiniteFieldSphere.probLpNorm_sphericalAvg_critical_le`,
  `PaperLib.FiniteFieldSphere.probLpNorm_sphericalAvg_real_critical_le`,
  `PaperLib.FiniteFieldSphere.probLpNorm_sphericalAvg_le_of_mem_averagingHull`,
  `PaperLib.FiniteFieldSphere.probLpNorm_sphericalAvg_real_le_of_mem_averagingHull`,
  `PaperLib.FiniteFieldSphere.probLpNorm_sphericalAvg_real_le_of_lower_segment`,
  `PaperLib.FiniteFieldSphere.probLpNorm_sphericalAvg_real_le_of_lower_segment_le`,
  `PaperLib.FiniteFieldSphere.probLpNorm_sphericalAvg_real_le_of_upper_segment`,
  `PaperLib.FiniteFieldSphere.probLpNorm_sphericalAvg_real_le_of_upper_segment_le`: the
  spherical averaging polytope, its exact six-halfspace characterization, critical and full
  convex-hull $L^p \to L^r$ bounds with constant $4$, and lower/upper boundary segment
  corollaries.

## References

* A. Iosevich and D. Koh, *The Erdős–Falconer distance problem, exponential sums, and Fourier
  analytic approach to incidence theorems in vector spaces over finite fields*, SIAM J. Discrete
  Math. 23 (2008), no. 1, 123–135, `doi:10.1137/060669875`.
* D. Koh and C.-Y. Shen, *Sharp extension theorems and Falconer distance problems for algebraic
  curves in two dimensional vector spaces over finite fields*, Rev. Mat. Iberoam. 28 (2012),
  no. 1, 157–178, `doi:10.4171/rmi/672`.
* P. Mattila, *Spherical averages of Fourier transforms of measures with finite energy; dimensions
  of intersections and distance sets*, Mathematika 34 (1987), no. 2, 207–228,
  `doi:10.1112/s0025579300013462`.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge Univ. Press, 1996,
  `doi:10.1017/cbo9780511525926`.
-/

public noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace PaperLib.FiniteFieldSphere

open FiniteFieldDistance

/-! ### 1. General Set Averaging, Spherical Averaging, and Surface Fourier Transform -/

section SetAvgDef

variable {F E : Type*} [CommRing F] [AddCommMonoid E] [Module ℝ E] {d : ℕ}

/-- The normalized averaging operator `(A_S f)(x) = |S|⁻¹ • ∑ y ∈ S, f (x - y)` over a finite
subset `S ⊆ F^d`. -/
@[expose] def setAvg (S : Finset (Fin d → F)) (f : (Fin d → F) → E) (x : Fin d → F) : E :=
  (S.card : ℝ)⁻¹ • ∑ y ∈ S, f (x - y)

/-- Definitional unfolding of `setAvg`. -/
theorem setAvg_def (S : Finset (Fin d → F)) (f : (Fin d → F) → E) :
    setAvg S f = fun x ↦ (S.card : ℝ)⁻¹ • ∑ y ∈ S, f (x - y) := rfl

@[grind =] theorem setAvg_apply (S : Finset (Fin d → F)) (f : (Fin d → F) → E)
    (x : Fin d → F) : setAvg S f x = (S.card : ℝ)⁻¹ • ∑ y ∈ S, f (x - y) := rfl

@[simp, grind =] theorem setAvg_zero (S : Finset (Fin d → F)) :
    setAvg S (0 : (Fin d → F) → E) = 0 := by ext x; simp [setAvg_apply]

theorem setAvg_add (S : Finset (Fin d → F)) (f g : (Fin d → F) → E) :
    setAvg S (f + g) = setAvg S f + setAvg S g := by
  ext x; simp [setAvg_apply, Finset.sum_add_distrib, smul_add]

theorem setAvg_smul {𝕜 : Type*} [Semiring 𝕜] [Module 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (S : Finset (Fin d → F)) (c : 𝕜) (f : (Fin d → F) → E) :
    setAvg S (c • f) = c • setAvg S f := by
  ext x; simp [setAvg_apply, ← Finset.smul_sum, smul_comm]

/-- Averaging a constant function over a nonempty finite subset `S ⊆ F^d` returns the same
constant. -/
@[simp] theorem setAvg_const {S : Finset (Fin d → F)} (hS : S.Nonempty) (c : E) :
    setAvg S (fun _ ↦ c) = fun _ ↦ c := by
  ext x
  rw [setAvg_apply, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hS.card_pos.ne'), one_smul]

end SetAvgDef

section SetAvgReal

variable {F : Type*} [CommRing F] {d : ℕ}

/-- Pointwise nonnegativity of `setAvg` for real-valued nonnegative functions. -/
theorem setAvg_nonneg (S : Finset (Fin d → F)) {f : (Fin d → F) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (x : Fin d → F) : 0 ≤ setAvg S f x := by
  rw [setAvg_apply, smul_eq_mul]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ ↦ hf (x - y))

/-- Change-of-variables expansion of `setAvg` over a finite commutative ring:
`(A_S f)(x) = |S|⁻¹ • ∑ y : F^d, if x - y ∈ S then f y else 0`. -/
theorem setAvg_eq_sum_sub [Fintype F] [DecidableEq F] {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (S : Finset (Fin d → F)) (f : (Fin d → F) → E) (x : Fin d → F) :
    setAvg S f x = (S.card : ℝ)⁻¹ • ∑ y : Fin d → F, if x - y ∈ S then f y else 0 := by
  rw [setAvg_apply]
  congr 1
  have hbij : (∑ y : Fin d → F, if x - y ∈ S then f y else 0) =
      ∑ z : Fin d → F, if z ∈ S then f (x - z) else 0 := by
    simpa using Equiv.sum_comp (Equiv.subLeft x) fun z ↦ if z ∈ S then f (x - z) else 0
  rw [hbij, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun z _ ↦ rfl
  ext z; simp

/-- `setAvg S` packaged as a `ℂ`-linear map on `((Fin d → F) → ℂ)`. -/
@[expose] def setAvgLinearMap (S : Finset (Fin d → F)) :
    ((Fin d → F) → ℂ) →ₗ[ℂ] ((Fin d → F) → ℂ) where
  toFun := setAvg S
  map_add' := setAvg_add S
  map_smul' c f := setAvg_smul S c f

@[simp, grind =]
theorem setAvgLinearMap_apply (S : Finset (Fin d → F)) (f : (Fin d → F) → ℂ) :
    setAvgLinearMap S f = setAvg S f := rfl

end SetAvgReal

section SetAvgLp

/-- Young's convolution contraction for `setAvg`: for any nonempty `S ⊆ F^d` and exponents
`1 ≤ r ≤ p ≤ ∞`, `probLpNorm (setAvg S f) r ≤ probLpNorm f p`. -/
theorem probLpNorm_setAvg_le {F E : Type*} [CommRing F] [Fintype F] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d : ℕ} {S : Finset (Fin d → F)} (hS : S.Nonempty)
    {p r : ℝ≥0∞} (hr : 1 ≤ r) (hrp : r ≤ p) (f : (Fin d → F) → E) :
    probLpNorm (setAvg S f) r ≤ probLpNorm f p := by
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hsum_le : ∀ (g : Finset (Fin d → F)),
      probLpNorm (fun x ↦ ∑ y ∈ g, f (x - y)) p ≤ (g.card : ℝ) * probLpNorm f p := by
    intro g
    classical
    induction g using Finset.induction with
    | empty =>
      rw [show (fun _ : Fin d → F ↦ ∑ y ∈ (∅ : Finset (Fin d → F)), f (_ - y)) = 0 by
        ext; simp, probLpNorm_zero, Finset.card_empty, Nat.cast_zero, zero_mul]
    | insert a t hat ih =>
      have hfn : (fun x ↦ ∑ y ∈ insert a t, f (x - y)) =
          (fun x ↦ f (x - a)) + fun x ↦ ∑ y ∈ t, f (x - y) := by
        ext x; simp [Finset.sum_insert hat]
      have hshift : probLpNorm (fun x ↦ f (x - a)) p = probLpNorm f p :=
        probLpNorm_comp_equiv (Equiv.subRight a) f p
      calc probLpNorm (fun x ↦ ∑ y ∈ insert a t, f (x - y)) p
          ≤ probLpNorm (fun x ↦ f (x - a)) p +
              probLpNorm (fun x ↦ ∑ y ∈ t, f (x - y)) p := by
            rw [hfn]; exact probLpNorm_add_le (hr.trans hrp) _ _
        _ ≤ probLpNorm f p + (t.card : ℝ) * probLpNorm f p := by
            rw [hshift]; exact add_le_add_right ih _
        _ = ((insert a t).card : ℝ) * probLpNorm f p := by
            rw [Finset.card_insert_of_notMem hat, Nat.cast_add, Nat.cast_one]; ring
  calc probLpNorm (setAvg S f) r
      ≤ probLpNorm (setAvg S f) p := probLpNorm_mono_exponent hrp
    _ = ‖(S.card : ℝ)⁻¹‖ * probLpNorm (fun x ↦ ∑ y ∈ S, f (x - y)) p := by
        rw [setAvg_def]
        exact probLpNorm_smul (S.card : ℝ)⁻¹ (fun x ↦ ∑ y ∈ S, f (x - y)) p
    _ ≤ (S.card : ℝ)⁻¹ * ((S.card : ℝ) * probLpNorm f p) := by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hsum_le S) (by positivity)
    _ = probLpNorm f p := inv_mul_cancel_left₀ hcard_pos.ne' _

end SetAvgLp

section SphericalAvgDef

/-- The normalized spherical averaging operator `(A_t f)(x) = |S_t|⁻¹ • ∑ y ∈ S_t, f (x - y)`
associated to the sphere `S_t = sphere d t` in `F^d`. -/
@[expose] def sphericalAvg (F : Type*) [CommRing F] [Fintype F] [DecidableEq F] {E : Type*}
    [AddCommMonoid E] [Module ℝ E] {d : ℕ} (t : F) (f : (Fin d → F) → E) (x : Fin d → F) : E :=
  setAvg (sphere d t) f x

/-- Definitional unfolding of `sphericalAvg` in terms of `setAvg` on `sphere d t`. -/
theorem sphericalAvg_def (F : Type*) [CommRing F] [Fintype F] [DecidableEq F] {E : Type*}
    [AddCommMonoid E] [Module ℝ E] {d : ℕ} (t : F) (f : (Fin d → F) → E) :
    sphericalAvg F t f = setAvg (sphere d t) f := rfl

@[grind =] theorem sphericalAvg_apply (F : Type*) [CommRing F] [Fintype F] [DecidableEq F]
    {E : Type*} [AddCommMonoid E] [Module ℝ E] {d : ℕ} (t : F) (f : (Fin d → F) → E)
    (x : Fin d → F) :
    sphericalAvg F t f x = ((sphere d t).card : ℝ)⁻¹ • ∑ y ∈ sphere d t, f (x - y) := rfl

@[simp, grind =] theorem sphericalAvg_zero (F : Type*) [CommRing F] [Fintype F] [DecidableEq F]
    {E : Type*} [AddCommMonoid E] [Module ℝ E] {d : ℕ} (t : F) :
    sphericalAvg F t (0 : (Fin d → F) → E) = 0 := setAvg_zero (sphere d t)

theorem sphericalAvg_add (F : Type*) [CommRing F] [Fintype F] [DecidableEq F] {E : Type*}
    [AddCommMonoid E] [Module ℝ E] {d : ℕ} (t : F) (f g : (Fin d → F) → E) :
    sphericalAvg F t (f + g) = sphericalAvg F t f + sphericalAvg F t g :=
  setAvg_add (sphere d t) f g

theorem sphericalAvg_smul (F : Type*) [CommRing F] [Fintype F] [DecidableEq F] {𝕜 E : Type*}
    [Semiring 𝕜] [AddCommMonoid E] [Module ℝ E] [Module 𝕜 E] [SMulCommClass ℝ 𝕜 E] {d : ℕ}
    (t : F) (c : 𝕜) (f : (Fin d → F) → E) :
    sphericalAvg F t (c • f) = c • sphericalAvg F t f := setAvg_smul (sphere d t) c f

/-- Averaging a constant function over a nonempty sphere `S_t` returns the same constant. -/
theorem sphericalAvg_const {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [AddCommMonoid E]
    [Module ℝ E] {d : ℕ} (hF : ringChar F ≠ 2) (hd : 2 ≤ d) {t : F} (ht : t ≠ 0) (c : E) :
    sphericalAvg F t (fun _ : Fin d → F ↦ c) = fun _ ↦ c :=
  setAvg_const (Finset.card_pos.mp (card_sphere_pos hF hd ht)) c

/-- Pointwise nonnegativity of `sphericalAvg` for real-valued nonnegative functions. -/
theorem sphericalAvg_nonneg (F : Type*) [CommRing F] [Fintype F] [DecidableEq F] {d : ℕ}
    (t : F) {f : (Fin d → F) → ℝ} (hf : ∀ x, 0 ≤ f x) (x : Fin d → F) :
    0 ≤ sphericalAvg F t f x := setAvg_nonneg (sphere d t) hf x

/-- Change-of-variables expansion of `sphericalAvg`:
`(A_t f)(x) = |S_t|⁻¹ • ∑ y : F^d, if x - y ∈ S_t then f y else 0`. -/
theorem sphericalAvg_eq_sum_sub (F : Type*) [CommRing F] [Fintype F] [DecidableEq F] {E : Type*}
    [AddCommMonoid E] [Module ℝ E] {d : ℕ} (t : F) (f : (Fin d → F) → E) (x : Fin d → F) :
    sphericalAvg F t f x =
      ((sphere d t).card : ℝ)⁻¹ • ∑ y : Fin d → F, if x - y ∈ sphere d t then f y else 0 :=
  setAvg_eq_sum_sub (sphere d t) f x

private lemma sum_mul_ite_mem_sphere_comm {F R : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    [CommSemiring R] {d : ℕ} (t : F) (f g : (Fin d → F) → R) :
    (∑ x : Fin d → F, f x * ∑ y : Fin d → F, if x - y ∈ sphere d t then g y else 0) =
      ∑ x : Fin d → F, (∑ y : Fin d → F, if x - y ∈ sphere d t then f y else 0) * g x := by
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hsymm : x - y ∈ sphere d t ↔ y - x ∈ sphere d t := by
    rw [← neg_mem_sphere_iff, neg_sub]
  by_cases h : x - y ∈ sphere d t <;> simp [h, hsymm.mp, mt hsymm.mpr, mul_comm]

/-- Symmetry (self-adjointness) of `sphericalAvg` with respect to the unnormalized real bilinear
pairing `∑ x, f x * g x`, using `S_t = -S_t`. -/
theorem sphericalAvg_self_adjoint_real (F : Type*) [CommRing F] [Fintype F] [DecidableEq F]
    {d : ℕ} (t : F) (f g : (Fin d → F) → ℝ) :
    ∑ x : Fin d → F, f x * sphericalAvg F t g x =
      ∑ x : Fin d → F, sphericalAvg F t f x * g x := by
  simp_rw [sphericalAvg_eq_sum_sub, smul_eq_mul, ← mul_assoc, mul_comm (f _), mul_assoc,
    ← Finset.mul_sum]
  exact congrArg _ (sum_mul_ite_mem_sphere_comm t f g)

/-- Symmetry of `sphericalAvg` with respect to the complex bilinear pairing `∑ x, f x * g x`,
using `S_t = -S_t`. -/
theorem sphericalAvg_self_adjoint (F : Type*) [CommRing F] [Fintype F] [DecidableEq F]
    {d : ℕ} (t : F) (f g : (Fin d → F) → ℂ) :
    ∑ x : Fin d → F, f x * sphericalAvg F t g x =
      ∑ x : Fin d → F, sphericalAvg F t f x * g x := by
  simp_rw [sphericalAvg_eq_sum_sub, Complex.real_smul, ← mul_assoc, mul_comm (f _), mul_assoc,
    ← Finset.mul_sum]
  exact congrArg _ (sum_mul_ite_mem_sphere_comm t f g)

/-- `sphericalAvg F t` packaged as a `ℂ`-linear map on `((Fin d → F) → ℂ)`. -/
@[expose] def sphericalAvgLinearMap (F : Type*) [CommRing F] [Fintype F] [DecidableEq F]
    {d : ℕ} (t : F) :
    ((Fin d → F) → ℂ) →ₗ[ℂ] ((Fin d → F) → ℂ) :=
  setAvgLinearMap (sphere d t)

@[simp, grind =] theorem sphericalAvgLinearMap_apply (F : Type*) [CommRing F] [Fintype F]
    [DecidableEq F] {d : ℕ} (t : F) (f : (Fin d → F) → ℂ) :
    sphericalAvgLinearMap F t f = sphericalAvg F t f := rfl

/-- Young's convolution contraction for `sphericalAvg`: for `ringChar F ≠ 2`, `d ≥ 2`, `t ≠ 0`,
and `1 ≤ r ≤ p ≤ ∞`, `probLpNorm (sphericalAvg F t f) r ≤ probLpNorm f p`. -/
theorem probLpNorm_sphericalAvg_le_of_le {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ} (hF : ringChar F ≠ 2) (hd : 2 ≤ d)
    {t : F} (ht : t ≠ 0) {p r : ℝ≥0∞} (hr : 1 ≤ r) (hrp : r ≤ p) (f : (Fin d → F) → E) :
    probLpNorm (sphericalAvg F t f) r ≤ probLpNorm f p :=
  probLpNorm_setAvg_le (Finset.card_pos.mp (card_sphere_pos hF hd ht)) hr hrp f

end SphericalAvgDef

section SurfaceFourierDef

/-- The normalized inverse Fourier transform `(dσ_S)^∨(m) = |S|⁻¹ * ∑ x ∈ S, e(m · x)` of the
normalized counting measure on a finite subset `S ⊆ F^d`. -/
@[expose] def surfaceFourier {F : Type*} [CommSemiring F] {d : ℕ} (e : AddChar F ℂ)
    (S : Finset (Fin d → F)) (m : Fin d → F) : ℂ :=
  (S.card : ℂ)⁻¹ * ∑ x ∈ S, e (m ⬝ᵥ x)

/-- Definitional unfolding of `surfaceFourier`. -/
theorem surfaceFourier_def {F : Type*} [CommSemiring F] {d : ℕ} (e : AddChar F ℂ)
    (S : Finset (Fin d → F)) :
    surfaceFourier e S = fun m ↦ (S.card : ℂ)⁻¹ * ∑ x ∈ S, e (m ⬝ᵥ x) := rfl

@[grind =] theorem surfaceFourier_apply {F : Type*} [CommSemiring F] {d : ℕ}
    (e : AddChar F ℂ) (S : Finset (Fin d → F)) (m : Fin d → F) :
    surfaceFourier e S m = (S.card : ℂ)⁻¹ * ∑ x ∈ S, e (m ⬝ᵥ x) := rfl

/-- At `m = 0`, `surfaceFourier e S 0 = 1` for every nonempty finite subset `S ⊆ F^d`. -/
theorem surfaceFourier_zero {F : Type*} [CommSemiring F] {d : ℕ} (e : AddChar F ℂ)
    {S : Finset (Fin d → F)} (hS : S.Nonempty) : surfaceFourier e S 0 = 1 := by
  simp [surfaceFourier_apply, Nat.cast_ne_zero.mpr hS.card_pos.ne']

end SurfaceFourierDef

/-! ### 2. Kloosterman–Salié Fourier Decay on Finite-Field Spheres -/

private lemma addChar_map_sum_finset {A ι : Type*} [AddCommMonoid A] (e : AddChar A ℂ)
    (s : Finset ι) (f : ι → A) : e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    simp [Finset.sum_insert hat, Finset.prod_insert hat, e.map_add_eq_mul, ih]

private lemma four_ne_zero_of_ringChar_ne_two {F : Type*} [Field F] (hF : ringChar F ≠ 2) :
    (4 : F) ≠ 0 := by
  rw [show (4 : F) = 2 * 2 by norm_num]
  exact mul_ne_zero (Ring.two_ne_zero hF) (Ring.two_ne_zero hF)

private lemma norm_addChar_eq_one {A : Type*} [AddGroup A] [Finite A] (e : AddChar A ℂ) (a : A) :
    ‖e a‖ = 1 := by
  let _ : Fintype A := Fintype.ofFinite A
  have hpow : (e a) ^ Fintype.card A = 1 := by
    rw [← e.map_nsmul_eq_pow, card_nsmul_eq_zero, e.map_zero_eq_one]
  have hnorm : ‖e a‖ ^ Fintype.card A = 1 := by rw [← norm_pow, hpow, norm_one]
  have hpos : 0 < Fintype.card A := Fintype.card_pos
  have hle : ‖e a‖ ≤ 1 := by
    by_contra hgt; push Not at hgt
    exact (one_lt_pow₀ hgt hpos.ne').ne' hnorm
  have hge : 1 ≤ ‖e a‖ := by
    by_contra hlt; push Not at hlt
    exact (pow_lt_one₀ (norm_nonneg _) hlt hpos.ne').ne hnorm
  exact le_antisymm hle hge

private lemma star_addChar_eq_neg {A : Type*} [AddGroup A] [Finite A] (e : AddChar A ℂ) (a : A) :
    star (e a) = e (-a) := by
  have hinv : (e a)⁻¹ = star (e a) := Complex.inv_eq_conj (norm_addChar_eq_one e a)
  rw [← hinv, ← AddChar.map_neg_eq_inv]

section SphereFourierDecay

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma sum_addChar_mul_eq_ite_card {e : AddChar F ℂ} (he : e.IsPrimitive) (a : F) :
    ∑ x : F, e (a * x) = if a = 0 then (Fintype.card F : ℂ) else 0 := by
  split_ifs with ha
  · subst ha; simp
  · rw [show (∑ x : F, e (a * x)) = ∑ x : F, (e.mulShift a) x from
      Finset.sum_congr rfl fun x _ ↦ by rw [AddChar.mulShift_apply, mul_comm]]
    exact AddChar.sum_eq_zero_of_ne_one (he ha)

private lemma sum_addChar_dotProduct_eq_ite_card {d : ℕ} {e : AddChar F ℂ} (he : e.IsPrimitive)
    (m : Fin d → F) :
    ∑ x : Fin d → F, e (m ⬝ᵥ x) =
      if m = 0 then (Fintype.card F : ℂ) ^ d else 0 := by
  have hprod : ∑ x : Fin d → F, e (m ⬝ᵥ x) = ∏ i : Fin d, ∑ u : F, e (m i * u) := by
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [dotProduct, addChar_map_sum_finset]
  rw [hprod]
  split_ifs with hm
  · subst hm; simp
  · obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, m i ≠ 0 := by
      by_contra hall; push Not at hall; exact hm (funext hall)
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [sum_addChar_mul_eq_ite_card he]; simp [hi₀]

private lemma sum_addChar_quad_linear_one (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) {s : F} (hs : s ≠ 0) (c : F) :
    ∑ u : F, e (s * u ^ 2 + c * u) =
      e (-(c ^ 2 / (4 * s))) * (quadraticChar F s : ℂ) * e.quadGaussSum 1 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := four_ne_zero_of_ringChar_ne_two hF
  calc
    ∑ u : F, e (s * u ^ 2 + c * u)
        = e (-(c ^ 2 / (4 * s))) * ∑ u : F, e (s * (u + c / (2 * s)) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← e.map_add_eq_mul]; congr 1; field_simp; ring
    _ = e (-(c ^ 2 / (4 * s))) * e.quadGaussSum s := by
          congr 1; rw [AddChar.quadGaussSum_def]
          exact Equiv.sum_comp (Equiv.addRight (c / (2 * s))) fun v : F ↦ e (s * v ^ 2)
    _ = e (-(c ^ 2 / (4 * s))) * (quadraticChar F s : ℂ) * e.quadGaussSum 1 := by
          rw [AddChar.quadGaussSum_eq_quadraticChar_mul hF he.ne_one hs, mul_assoc]

private lemma sum_addChar_quadNormSq_add_dotProduct (hF : ringChar F ≠ 2) {d : ℕ}
    {e : AddChar F ℂ} (he : e.IsPrimitive) (m : Fin d → F) {s : F} (hs : s ≠ 0) :
    ∑ x : Fin d → F, e (s * quadNormSq x + m ⬝ᵥ x) =
      e (-(quadNormSq m / (4 * s))) * (quadraticChar F s : ℂ) ^ d * e.quadGaussSum 1 ^ d := by
  have hsplit : ∑ x : Fin d → F, e (s * quadNormSq x + m ⬝ᵥ x) =
      ∏ i : Fin d, ∑ u : F, e (s * u ^ 2 + m i * u) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [quadNormSq_def, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib,
      addChar_map_sum_finset]
  have hcoord : ∀ i : Fin d, ∑ u : F, e (s * u ^ 2 + m i * u) =
      e (-(m i ^ 2 / (4 * s))) * ((quadraticChar F s : ℂ) * e.quadGaussSum 1) :=
    fun i ↦ by rw [sum_addChar_quad_linear_one hF he hs (m i), mul_assoc]
  rw [hsplit]
  simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← addChar_map_sum_finset]
  rw [← mul_assoc]; congr 2
  rw [quadNormSq_def, Finset.sum_div, ← Finset.sum_neg_distrib]

private lemma sum_addChar_sphere_mul_card_eq (hF : ringChar F ≠ 2) {d : ℕ} {e : AddChar F ℂ}
    (he : e.IsPrimitive) {m : Fin d → F} (hm : m ≠ 0) (t : F) :
    (∑ x ∈ sphere d t, e (m ⬝ᵥ x)) * (Fintype.card F : ℂ) =
      e.quadGaussSum 1 ^ d *
        ∑ u : Fˣ, (quadraticChar F (u : F) : ℂ) ^ d *
          e ((-t) * (u : F) + (-(quadNormSq m / 4)) * ↑u⁻¹) := by
  have horth : (∑ x ∈ sphere d t, e (m ⬝ᵥ x)) * (Fintype.card F : ℂ) =
      ∑ s : F, e ((-t) * s) * ∑ x : Fin d → F, e (s * quadNormSq x + m ⬝ᵥ x) := by
    calc
      (∑ x ∈ sphere d t, e (m ⬝ᵥ x)) * (Fintype.card F : ℂ)
          = ∑ x : Fin d → F,
              if quadNormSq x = t then e (m ⬝ᵥ x) * (Fintype.card F : ℂ) else 0 := by
            rw [Finset.sum_mul, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun x _ ↦ rfl
            ext x; simp [mem_sphere_iff]
      _ = ∑ x : Fin d → F, ∑ s : F, e ((-t) * s) * e (s * quadNormSq x + m ⬝ᵥ x) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have h1 : e (m ⬝ᵥ x) * ∑ s : F, e ((quadNormSq x - t) * s) =
                if quadNormSq x = t then e (m ⬝ᵥ x) * (Fintype.card F : ℂ) else 0 := by
              rw [sum_addChar_mul_eq_ite_card he]
              by_cases hx : quadNormSq x = t <;> simp [sub_eq_zero, hx]
            rw [← h1, Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ ↦ by
              rw [← e.map_add_eq_mul, ← e.map_add_eq_mul]; congr 1; ring
      _ = ∑ s : F, e ((-t) * s) * ∑ x : Fin d → F, e (s * quadNormSq x + m ⬝ᵥ x) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum ..).symm
  rw [horth, Fintype.sum_eq_zero_add_sum_units]
  have hzero : e ((-t) * 0) * ∑ x : Fin d → F, e ((0 : F) * quadNormSq x + m ⬝ᵥ x) = 0 := by
    simp [sum_addChar_dotProduct_eq_ite_card he m, hm]
  rw [hzero, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [sum_addChar_quadNormSq_add_dotProduct hF he m u.ne_zero]
  have hphase : e ((-t) * (u : F)) * e (-(quadNormSq m / (4 * (u : F)))) =
      e ((-t) * (u : F) + (-(quadNormSq m / 4)) * ↑u⁻¹) := by
    rw [← e.map_add_eq_mul]; congr 1
    rw [Units.val_inv_eq_inv_val]; ring
  linear_combination ((quadraticChar F (u : F) : ℂ) ^ d * e.quadGaussSum 1 ^ d) * hphase

/-- **Iosevich–Rudnev Kloosterman–Salié Sphere Character Sum Bound.**
Over a finite field `F` of odd characteristic in any dimension `d`, for every nonzero radius
`t ∈ F`, primitive additive character `e : AddChar F ℂ`, and nonzero frequency `m ∈ F^d`,
`‖∑ x ∈ sphere d t, e (m ⬝ᵥ x)‖ ≤ 2 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2)`. -/
theorem norm_sum_addChar_sphere_le (hF : ringChar F ≠ 2) {d : ℕ}
    {t : F} (ht : t ≠ 0) {e : AddChar F ℂ} (he : e.IsPrimitive) {m : Fin d → F} (hm : m ≠ 0) :
    ‖∑ x ∈ sphere d t, e (m ⬝ᵥ x)‖ ≤
      2 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hmaster := congrArg norm (sum_addChar_sphere_mul_card_eq hF he hm t)
  rw [norm_mul, Complex.norm_natCast, norm_mul, norm_pow,
    AddChar.norm_quadGaussSum_eq_rpow_half hF he.ne_one one_ne_zero] at hmaster
  have hunit_le :
      ‖∑ u : Fˣ, (quadraticChar F (u : F) : ℂ) ^ d *
          e ((-t) * (u : F) + (-(quadNormSq m / 4)) * ↑u⁻¹)‖ ≤ 2 * q ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hkloost : (∑ u : Fˣ, (quadraticChar F (u : F) : ℂ) ^ (k + k) *
          e ((-t) * (u : F) + (-(quadNormSq m / 4)) * ↑u⁻¹)) =
          AddChar.kloostermanSum e (-t) (-(quadNormSq m / 4)) := by
        rw [AddChar.kloostermanSum_def]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hpow : (quadraticChar F (u : F) : ℤ) ^ (k + k) = 1 := by
          rw [← two_mul, pow_mul, quadraticChar_sq_one u.ne_zero, one_pow]
        rw [show (quadraticChar F (u : F) : ℂ) ^ (k + k) =
            ((quadraticChar F (u : F) ^ (k + k) : ℤ) : ℂ) by push_cast; rfl,
          hpow, Int.cast_one, one_mul]
      rw [hkloost]
      exact AddChar.norm_kloostermanSum_le_two_mul_sqrt_card he.ne_one (Or.inl (neg_ne_zero.mpr ht))
    · have hsalie : (∑ u : Fˣ, (quadraticChar F (u : F) : ℂ) ^ (2 * k + 1) *
          e ((-t) * (u : F) + (-(quadNormSq m / 4)) * ↑u⁻¹)) =
          AddChar.salieSum e (-t) (-(quadNormSq m / 4)) := by
        rw [AddChar.salieSum_eq_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hpow : (quadraticChar F (u : F) : ℤ) ^ (2 * k + 1) = quadraticChar F (u : F) := by
          rw [pow_succ, pow_mul, quadraticChar_sq_one u.ne_zero, one_pow, one_mul]
        rw [show (quadraticChar F (u : F) : ℂ) ^ (2 * k + 1) =
            ((quadraticChar F (u : F) ^ (2 * k + 1) : ℤ) : ℂ) by push_cast; rfl, hpow]
      rw [hsalie]
      exact AddChar.norm_salieSum_le_two_mul_sqrt_card hF he.ne_one (-t) (-(quadNormSq m / 4))
  have hprod : ‖∑ x ∈ sphere d t, e (m ⬝ᵥ x)‖ * q ≤
      2 * q ^ (((d : ℝ) - 1) / 2) * q := by
    calc ‖∑ x ∈ sphere d t, e (m ⬝ᵥ x)‖ * q
        ≤ (q ^ ((1 : ℝ) / 2)) ^ d * (2 * q ^ ((1 : ℝ) / 2)) := by
          rw [hmaster]; exact mul_le_mul_of_nonneg_left hunit_le (by positivity)
      _ = 2 * ((q ^ ((1 : ℝ) / 2)) ^ (d : ℝ) * q ^ ((1 : ℝ) / 2)) := by
          rw [Real.rpow_natCast]; ring
      _ = 2 * q ^ (((d : ℝ) + 1) / 2) := by
          rw [← Real.rpow_mul hq_pos.le, ← Real.rpow_add hq_pos]
          congr 2; ring
      _ = 2 * (q ^ (((d : ℝ) - 1) / 2) * q ^ (1 : ℝ)) := by
          rw [← Real.rpow_add hq_pos]; congr 2; ring
      _ = 2 * q ^ (((d : ℝ) - 1) / 2) * q := by rw [Real.rpow_one]; ring
  exact le_of_mul_le_mul_right hprod hq_pos

/-- **Normalized Surface Fourier Decay on Finite-Field Spheres.**
For `ringChar F ≠ 2`, `d ≥ 2`, `t ≠ 0`, `e.IsPrimitive`, and `m ≠ 0`,
`‖surfaceFourier e (sphere d t) m‖ ≤ 3 * (Fintype.card F : ℝ) ^ (-((d : ℝ) - 1) / 2)`. -/
theorem norm_surfaceFourier_sphere_le (hF : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d)
    {t : F} (ht : t ≠ 0) {e : AddChar F ℂ} (he : e.IsPrimitive) {m : Fin d → F} (hm : m ≠ 0) :
    ‖surfaceFourier e (sphere d t) m‖ ≤
      3 * (Fintype.card F : ℝ) ^ (-((d : ℝ) - 1) / 2) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ge := two_thirds_mul_card_pow_le_card_sphere hF hd ht
  have hpow_pos : 0 < (2 / 3 : ℝ) * q ^ (d - 1) := by positivity
  rw [surfaceFourier_apply, norm_mul, norm_inv, Complex.norm_natCast]
  calc ((sphere d t).card : ℝ)⁻¹ * ‖∑ x ∈ sphere d t, e (m ⬝ᵥ x)‖
      ≤ ((2 / 3 : ℝ) * q ^ (d - 1))⁻¹ * (2 * q ^ (((d : ℝ) - 1) / 2)) :=
        mul_le_mul (inv_anti₀ hpow_pos hcard_ge) (norm_sum_addChar_sphere_le hF ht he hm)
          (norm_nonneg _) (by positivity)
    _ = 3 * ((q ^ ((d - 1 : ℕ) : ℝ))⁻¹ * q ^ (((d : ℝ) - 1) / 2)) := by
        rw [Real.rpow_natCast, mul_inv]; ring
    _ = 3 * (q ^ (-((d : ℝ) - 1)) * q ^ (((d : ℝ) - 1) / 2)) := by
        rw [← Real.rpow_neg hq_pos.le, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    _ = 3 * q ^ (-((d : ℝ) - 1) / 2) := by
        rw [← Real.rpow_add hq_pos]; congr 2; ring

end SphereFourierDecay

/-! ### 3. General Carbery–Stones–Wright / Koh–Shen Averaging Lemma -/

section CarberyAveraging

variable {F : Type*} [Field F] [Fintype F]

private def vecFourier {d : ℕ} (e : AddChar F ℂ) (f : (Fin d → F) → ℂ) (m : Fin d → F) : ℂ :=
  ∑ x : Fin d → F, f x * e (-(m ⬝ᵥ x))

private lemma sum_norm_vecFourier_sq {d : ℕ} {e : AddChar F ℂ} (he : e.IsPrimitive)
    (f : (Fin d → F) → ℂ) :
    ∑ m : Fin d → F, ‖vecFourier e f m‖ ^ 2 =
      (Fintype.card F : ℝ) ^ d * ∑ x : Fin d → F, ‖f x‖ ^ 2 := by
  classical
  have hterm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  suffices hC : ((∑ m : Fin d → F, ‖vecFourier e f m‖ ^ 2 : ℝ) : ℂ) =
      (((Fintype.card F : ℝ) ^ d * ∑ x : Fin d → F, ‖f x‖ ^ 2 : ℝ) : ℂ) by exact_mod_cast hC
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_sum]
  simp_rw [hterm]
  have hexp : ∀ m : Fin d → F, vecFourier e f m * star (vecFourier e f m) =
      ∑ x : Fin d → F, ∑ y : Fin d → F, f x * star (f y) * e (m ⬝ᵥ (y - x)) := fun m ↦ by
    rw [vecFourier, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [star_mul', star_addChar_eq_neg, neg_neg, dotProduct_sub, sub_eq_neg_add,
      e.map_add_eq_mul]; ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∀ x : Fin d → F,
      ∑ m : Fin d → F, ∑ y : Fin d → F, f x * star (f y) * e (m ⬝ᵥ (y - x)) =
        (Fintype.card F : ℂ) ^ d * (f x * star (f x)) := fun x ↦ by
    rw [Finset.sum_comm]
    have hinner : ∀ y : Fin d → F,
        ∑ m : Fin d → F, f x * star (f y) * e (m ⬝ᵥ (y - x)) =
          if y = x then (Fintype.card F : ℂ) ^ d * (f x * star (f y)) else 0 := fun y ↦ by
      rw [← Finset.mul_sum,
        show (∑ m : Fin d → F, e (m ⬝ᵥ (y - x))) = ∑ m : Fin d → F, e ((y - x) ⬝ᵥ m)
          from Finset.sum_congr rfl fun m _ ↦ by rw [dotProduct_comm],
        sum_addChar_dotProduct_eq_ite_card he (y - x)]
      by_cases hyx : y = x
      · simp [hyx, mul_comm]
      · simp [hyx, sub_ne_zero.mpr hyx]
    simp_rw [hinner]; simp
  simp_rw [hswap, ← Finset.mul_sum]

private def setAvgMeanZero {d : ℕ} (S : Finset (Fin d → F)) :
    ((Fin d → F) → ℂ) →ₗ[ℂ] ((Fin d → F) → ℂ) where
  toFun f x := setAvg S f x - ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ y : Fin d → F, f y
  map_add' f g := by
    ext x
    simp only [setAvg_add, Pi.add_apply, Finset.sum_add_distrib, mul_add]
    ring
  map_smul' c f := by
    ext x
    simp only [setAvg_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    ring

private lemma vecFourier_setAvgMeanZero [DecidableEq F] {d : ℕ} {e : AddChar F ℂ}
    (he : e.IsPrimitive) {S : Finset (Fin d → F)} (hS : S.Nonempty) (f : (Fin d → F) → ℂ)
    (m : Fin d → F) :
    vecFourier e (setAvgMeanZero S f) m =
      if m = 0 then 0 else surfaceFourier e S (-m) * vecFourier e f m := by
  have hfourier_setAvg : vecFourier e (setAvg S f) m =
      surfaceFourier e S (-m) * vecFourier e f m := by
    rw [vecFourier, surfaceFourier_apply, vecFourier]
    have hlhs : ∀ x : Fin d → F, setAvg S f x * e (-(m ⬝ᵥ x)) =
        (S.card : ℂ)⁻¹ * ∑ y ∈ S, f (x - y) * e (-(m ⬝ᵥ x)) := fun x ↦ by
      rw [setAvg_apply, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, mul_assoc,
        Finset.sum_mul]
    simp_rw [hlhs, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hshift : ∀ y ∈ S, (∑ x : Fin d → F, f (x - y) * e (-(m ⬝ᵥ x))) =
        e ((-m) ⬝ᵥ y) * ∑ z : Fin d → F, f z * e (-(m ⬝ᵥ z)) := fun y _ ↦ by
      rw [← Equiv.sum_comp (Equiv.subRight y)
        (fun z : Fin d → F ↦ f z * e (-(m ⬝ᵥ z))), Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hexp : e (-(m ⬝ᵥ x)) = e ((-m) ⬝ᵥ y) * e (-(m ⬝ᵥ (x - y))) := by
        rw [← e.map_add_eq_mul]; congr 1
        rw [neg_dotProduct, dotProduct_sub]; ring
      change f (x - y) * e (-(m ⬝ᵥ x)) =
        e ((-m) ⬝ᵥ y) * (f (x - y) * e (-(m ⬝ᵥ (x - y))))
      rw [hexp]; ring
    rw [Finset.sum_congr rfl hshift, ← Finset.sum_mul, ← mul_assoc]
  have hconst_fourier : vecFourier e
      (fun _ : Fin d → F ↦ ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ y : Fin d → F, f y) m =
      if m = 0 then ∑ y : Fin d → F, f y else 0 := by
    rw [vecFourier, ← Finset.mul_sum,
      show (∑ x : Fin d → F, e (-(m ⬝ᵥ x))) = ∑ x : Fin d → F, e ((-m) ⬝ᵥ x) from
        Finset.sum_congr rfl fun x _ ↦ by rw [neg_dotProduct],
      sum_addChar_dotProduct_eq_ite_card he (-m)]
    have hq0 : (Fintype.card F : ℂ) ^ d ≠ 0 :=
      pow_ne_zero d (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    by_cases hm : m = 0
    · subst hm
      simp only [neg_zero, ↓reduceIte]
      rw [mul_comm, mul_inv_cancel_left₀ hq0]
    · simp [hm]
  have hdiff : vecFourier e (setAvgMeanZero S f) m =
      vecFourier e (setAvg S f) m -
        vecFourier e (fun _ : Fin d → F ↦
          ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ y : Fin d → F, f y) m := by
    simp only [vecFourier, setAvgMeanZero, LinearMap.coe_mk, AddHom.coe_mk, sub_mul,
      Finset.sum_sub_distrib]
  rw [hdiff, hfourier_setAvg, hconst_fourier]
  by_cases hm : m = 0
  · subst hm
    rw [neg_zero, surfaceFourier_zero e hS, one_mul]
    simp [vecFourier]
  · simp [hm]

private lemma probLpNorm_two_setAvgMeanZero_le {d : ℕ} {e : AddChar F ℂ} (he : e.IsPrimitive)
    {S : Finset (Fin d → F)} (hS : S.Nonempty) {B : ℝ} (hB : 0 ≤ B)
    (hfourier : ∀ m ≠ 0, ‖surfaceFourier e S m‖ ≤ B) (f : (Fin d → F) → ℂ) :
    probLpNorm (setAvgMeanZero S f) 2 ≤ B * probLpNorm f 2 := by
  classical
  have hq_pos : (0 : ℝ) < Fintype.card (Fin d → F) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_eq : (Fintype.card (Fin d → F) : ℝ) = (Fintype.card F : ℝ) ^ d := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  have hpt : ∀ m : Fin d → F,
      ‖vecFourier e (setAvgMeanZero S f) m‖ ^ 2 ≤ B ^ 2 * ‖vecFourier e f m‖ ^ 2 := fun m ↦ by
    rw [vecFourier_setAvgMeanZero he hS f m]
    by_cases hm : m = 0
    · subst hm
      simp only [↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · simp only [hm, ↓reduceIte, norm_mul, mul_pow]
      have hBm : ‖surfaceFourier e S (-m)‖ ≤ B := hfourier (-m) (neg_ne_zero.mpr hm)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hBm 2) (sq_nonneg _)
  have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ hpt m
  rw [← Finset.mul_sum, sum_norm_vecFourier_sq he, sum_norm_vecFourier_sq he] at hsum
  have hsq : probLpNorm (setAvgMeanZero S f) 2 ^ 2 ≤ (B * probLpNorm f 2) ^ 2 := by
    rw [probLpNorm_two_sq, mul_pow, probLpNorm_two_sq, hcard_eq]
    have hpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ d := by rw [← hcard_eq]; exact hq_pos
    calc ((Fintype.card F : ℝ) ^ d)⁻¹ * ∑ x : Fin d → F, ‖setAvgMeanZero S f x‖ ^ 2
        = (((Fintype.card F : ℝ) ^ d)⁻¹) ^ 2 *
            ((Fintype.card F : ℝ) ^ d * ∑ x : Fin d → F, ‖setAvgMeanZero S f x‖ ^ 2) := by
          rw [sq, mul_assoc, inv_mul_cancel_left₀ hpos.ne']
      _ ≤ (((Fintype.card F : ℝ) ^ d)⁻¹) ^ 2 *
            (B ^ 2 * ((Fintype.card F : ℝ) ^ d * ∑ x : Fin d → F, ‖f x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = B ^ 2 * (((Fintype.card F : ℝ) ^ d)⁻¹ * ∑ x : Fin d → F, ‖f x‖ ^ 2) := by
          have hne : (Fintype.card F : ℝ) ^ d ≠ 0 := hpos.ne'
          field_simp
  have hnonneg : 0 ≤ B * probLpNorm f 2 := mul_nonneg hB (probLpNorm_nonneg _ _)
  nlinarith [probLpNorm_nonneg (setAvgMeanZero S f) 2]

private lemma probLpNorm_top_setAvgMeanZero_le {d : ℕ} (hd : 1 ≤ d) {S : Finset (Fin d → F)}
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hcard : c₁ * (Fintype.card F : ℝ) ^ (d - 1) ≤ S.card)
    (f : (Fin d → F) → ℂ) :
    probLpNorm (setAvgMeanZero S f) ∞ ≤ (c₁⁻¹ + 1) * (Fintype.card F : ℝ) * probLpNorm f 1 := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq1 : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hcard_fun : (Fintype.card (Fin d → F) : ℝ) = q ^ d := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  have hinv_S : (S.card : ℝ)⁻¹ ≤ c₁⁻¹ * (q ^ (d - 1))⁻¹ := by
    rw [← mul_inv]
    exact inv_anti₀ (by positivity) hcard
  have hqd : (q ^ (d - 1))⁻¹ * q ^ d = q := by
    have hpow : q ^ d = q ^ (d - 1) * q := by rw [← pow_succ, show d - 1 + 1 = d by omega]
    rw [hpow, inv_mul_cancel_left₀ (pow_ne_zero _ hq_pos.ne')]
  have hrhs_nn : 0 ≤ (c₁⁻¹ + 1) * q * probLpNorm f 1 :=
    mul_nonneg (mul_nonneg (by positivity) hq_pos.le) (probLpNorm_nonneg f 1)
  refine (probLpNorm_top_le_iff hrhs_nn).mpr fun x ↦ ?_
  have h1 : ‖setAvg S f x‖ ≤ c₁⁻¹ * q * probLpNorm f 1 := by
    rw [setAvg_eq_sum_sub, Complex.real_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hsum_le : ‖∑ y : Fin d → F, if x - y ∈ S then f y else 0‖ ≤ ∑ y : Fin d → F, ‖f y‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ by split_ifs <;> simp)
    calc (S.card : ℝ)⁻¹ * ‖∑ y : Fin d → F, if x - y ∈ S then f y else 0‖
        ≤ (c₁⁻¹ * (q ^ (d - 1))⁻¹) * ∑ y : Fin d → F, ‖f y‖ :=
          mul_le_mul hinv_S hsum_le (norm_nonneg _) (by positivity)
      _ = c₁⁻¹ * ((q ^ (d - 1))⁻¹ * q ^ d) * ((q ^ d)⁻¹ * ∑ y : Fin d → F, ‖f y‖) := by
          have hne : q ^ d ≠ 0 := pow_ne_zero _ hq_pos.ne'
          field_simp
      _ = c₁⁻¹ * q * probLpNorm f 1 := by rw [hqd, probLpNorm_one_eq_avg, hcard_fun]
  have h2 : ‖((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ y : Fin d → F, f y‖ ≤ q * probLpNorm f 1 := by
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    calc (q ^ d)⁻¹ * ‖∑ y : Fin d → F, f y‖
        ≤ (q ^ d)⁻¹ * ∑ y : Fin d → F, ‖f y‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = 1 * probLpNorm f 1 := by rw [one_mul, probLpNorm_one_eq_avg, hcard_fun]
      _ ≤ q * probLpNorm f 1 := mul_le_mul_of_nonneg_right hq1 (probLpNorm_nonneg _ _)
  calc ‖setAvgMeanZero S f x‖
      = ‖setAvg S f x - ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ y : Fin d → F, f y‖ := rfl
    _ ≤ ‖setAvg S f x‖ + ‖((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ y : Fin d → F, f y‖ :=
        norm_sub_le _ _
    _ ≤ c₁⁻¹ * q * probLpNorm f 1 + q * probLpNorm f 1 := add_le_add h1 h2
    _ = (c₁⁻¹ + 1) * q * probLpNorm f 1 := by ring

/-- **Carbery–Stones–Wright / Koh–Shen Fourier-Decay Averaging Lemma (Complex Form).**
Let `F` be a finite field, `d ≥ 1`, `e : AddChar F ℂ` a primitive additive character, and
`S ⊆ F^d` a nonempty finite subset with `|S| ≥ c₁ |F|^{d - 1}` (`c₁ > 0`). If the off-origin
surface Fourier transform satisfies `‖surfaceFourier e S m‖ ≤ c₂ |F|^{-k / 2}` for all `m ≠ 0`
(`c₂ > 0`, `k > 0`), then for `p = (k + 2) / (k + 1)` and `r = k + 2`,
`probLpNorm (setAvg S f) r ≤
  (1 + c₂ ^ (2 / (k + 2)) * (c₁⁻¹ + 1) ^ (k / (k + 2))) * probLpNorm f p`. -/
theorem probLpNorm_setAvg_le_of_surfaceFourier_bound {d : ℕ} (hd : 1 ≤ d)
    {e : AddChar F ℂ} (he : e.IsPrimitive) {S : Finset (Fin d → F)} (hS : S.Nonempty)
    {c₁ c₂ k : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hk : 0 < k)
    (hcard : c₁ * (Fintype.card F : ℝ) ^ (d - 1) ≤ S.card)
    (hfourier : ∀ m ≠ 0, ‖surfaceFourier e S m‖ ≤ c₂ * (Fintype.card F : ℝ) ^ (-k / 2))
    (f : (Fin d → F) → ℂ) :
    probLpNorm (setAvg S f) (ENNReal.ofReal (k + 2)) ≤
      (1 + c₂ ^ (2 / (k + 2)) * (c₁⁻¹ + 1) ^ (k / (k + 2))) *
        probLpNorm f (ENNReal.ofReal ((k + 2) / (k + 1))) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  set p : ℝ≥0∞ := ENNReal.ofReal ((k + 2) / (k + 1))
  set r : ℝ≥0∞ := ENNReal.ofReal (k + 2)
  set θ : ℝ := k / (k + 2)
  have hk1 : 0 < k + 1 := by linarith
  have hk2 : 0 < k + 2 := by linarith
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mpr ((one_le_div hk1).mpr (by linarith))
  have hr1 : 1 ≤ r := ENNReal.one_le_ofReal.mpr (by linarith)
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hk2).mpr (by linarith)⟩
  have h1θ : 1 - θ = 2 / (k + 2) := by dsimp [θ]; field_simp; ring
  have hexp_p : (p⁻¹).toReal =
      (1 - θ) * ((2 : ℝ≥0∞)⁻¹).toReal + θ * ((1 : ℝ≥0∞)⁻¹).toReal := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, inv_one, ENNReal.toReal_one, h1θ]
    dsimp [θ]; field_simp; ring
  have hexp_r : (r⁻¹).toReal =
      (1 - θ) * ((2 : ℝ≥0∞)⁻¹).toReal + θ * ((∞ : ℝ≥0∞)⁻¹).toReal := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hk2.le, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, ENNReal.inv_top, ENNReal.toReal_zero, h1θ]
    field_simp; ring
  set M₀ : ℝ := c₂ * q ^ (-k / 2)
  set M₁ : ℝ := (c₁⁻¹ + 1) * q
  have hM₀ : 0 ≤ M₀ := by positivity
  have hM₁ : 0 ≤ M₁ := by positivity
  have hinterp := linear_rieszThorin_finite (setAvgMeanZero S)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) le_rfl hp1
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) le_top hr1
    hθ hexp_p hexp_r hM₀ hM₁
    (probLpNorm_two_setAvgMeanZero_le he hS hM₀ hfourier)
    (probLpNorm_top_setAvgMeanZero_le hd hc₁ hcard) f
  have hM_prod : M₀ ^ (1 - θ) * M₁ ^ θ = c₂ ^ (2 / (k + 2)) * (c₁⁻¹ + 1) ^ (k / (k + 2)) := by
    dsimp [M₀, M₁]
    rw [h1θ, Real.mul_rpow hc₂.le (by positivity), Real.mul_rpow (by positivity) hq_pos.le,
      ← Real.rpow_mul hq_pos.le, mul_assoc, mul_comm (q ^ _), mul_assoc]
    have hq_cancel :
        (c₁⁻¹ + 1) ^ θ * (q ^ θ * q ^ (-k / 2 * (2 / (k + 2)))) = (c₁⁻¹ + 1) ^ θ := by
      rw [← Real.rpow_add hq_pos,
        show θ + -k / 2 * (2 / (k + 2)) = 0 by dsimp [θ]; field_simp; ring,
        Real.rpow_zero, mul_one]
    rw [hq_cancel]
  rw [hM_prod] at hinterp
  let avgVal : ℂ := ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ y : Fin d → F, f y
  have hdecomp : setAvg S f = (fun _ : Fin d → F ↦ avgVal) + setAvgMeanZero S f := by
    ext x; simp [setAvgMeanZero, avgVal]
  have hconst_le : probLpNorm (fun _ : Fin d → F ↦ avgVal) r ≤ probLpNorm f p := by
    have hcard_fun : (Fintype.card (Fin d → F) : ℝ) = q ^ d := by
      rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
    rw [probLpNorm_const avgVal (zero_lt_one.trans_le hr1).ne']
    have havg_norm : ‖avgVal‖ ≤ probLpNorm f 1 := by
      dsimp [avgVal]
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, probLpNorm_one_eq_avg, hcard_fun]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    exact havg_norm.trans (probLpNorm_mono_exponent hp1)
  calc probLpNorm (setAvg S f) r
      ≤ probLpNorm (fun _ : Fin d → F ↦ avgVal) r + probLpNorm (setAvgMeanZero S f) r := by
        rw [hdecomp]; exact probLpNorm_add_le hr1 _ _
    _ ≤ probLpNorm f p +
          c₂ ^ (2 / (k + 2)) * (c₁⁻¹ + 1) ^ (k / (k + 2)) * probLpNorm f p :=
        add_le_add hconst_le hinterp
    _ = (1 + c₂ ^ (2 / (k + 2)) * (c₁⁻¹ + 1) ^ (k / (k + 2))) * probLpNorm f p := by ring

end CarberyAveraging

private lemma setAvg_ofReal_eq {F : Type*} [CommRing F] {d : ℕ} (S : Finset (Fin d → F))
    (f : (Fin d → F) → ℝ) :
    setAvg (E := ℂ) S (fun y ↦ (f y : ℂ)) = fun x ↦ ((setAvg (E := ℝ) S f x : ℝ) : ℂ) := by
  ext x
  rw [setAvg_apply, setAvg_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_sum]

private lemma probLpNorm_ofReal_complex {X : Type*} [Fintype X] (f : X → ℝ) (p : ℝ≥0∞) :
    probLpNorm (fun x ↦ (f x : ℂ)) p = probLpNorm f p := by
  rw [← probLpNorm_norm (fun x ↦ (f x : ℂ)), ← probLpNorm_norm f]
  simp

/-- **Carbery–Stones–Wright / Koh–Shen Fourier-Decay Averaging Lemma (Real Form).**
Real-valued specialization of `probLpNorm_setAvg_le_of_surfaceFourier_bound`. -/
theorem probLpNorm_setAvg_real_le_of_surfaceFourier_bound {F : Type*} [Field F] [Fintype F]
    {d : ℕ} (hd : 1 ≤ d) {e : AddChar F ℂ} (he : e.IsPrimitive) {S : Finset (Fin d → F)}
    (hS : S.Nonempty) {c₁ c₂ k : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hk : 0 < k)
    (hcard : c₁ * (Fintype.card F : ℝ) ^ (d - 1) ≤ S.card)
    (hfourier : ∀ m ≠ 0, ‖surfaceFourier e S m‖ ≤ c₂ * (Fintype.card F : ℝ) ^ (-k / 2))
    (f : (Fin d → F) → ℝ) :
    probLpNorm (setAvg S f) (ENNReal.ofReal (k + 2)) ≤
      (1 + c₂ ^ (2 / (k + 2)) * (c₁⁻¹ + 1) ^ (k / (k + 2))) *
        probLpNorm f (ENNReal.ofReal ((k + 2) / (k + 1))) := by
  have hc := probLpNorm_setAvg_le_of_surfaceFourier_bound hd he hS hc₁ hc₂ hk hcard hfourier
    (fun y ↦ (f y : ℂ))
  rwa [setAvg_ofReal_eq S f, probLpNorm_ofReal_complex, probLpNorm_ofReal_complex] at hc

/-! ### 4. Sharp Spherical Averaging Polytope and Boundedness Theorem -/

section AveragingHull

/-- The reciprocal-exponent polytope `(1/p, 1/r)` for sharp spherical averaging in dimension `d`:
the convex hull in `ℝ × ℝ` of `(0, 0)`, `(0, 1)`, `(1, 1)`, and `(d / (d + 1), 1 / (d + 1))`. -/
@[expose] def averagingHull (d : ℕ) : Set (ℝ × ℝ) :=
  convexHull ℝ {(0, 0), (0, 1), (1, 1), ((d : ℝ) / (d + 1), (1 : ℝ) / (d + 1))}

/-- Definitional unfolding of `averagingHull`. -/
theorem averagingHull_def (d : ℕ) :
    averagingHull d =
      convexHull ℝ {(0, 0), (0, 1), (1, 1), ((d : ℝ) / (d + 1), (1 : ℝ) / (d + 1))} := rfl

/-- Exact six-halfspace (H-representation) characterization of `averagingHull d` for `d ≥ 2`:
`(u, v) ∈ averagingHull d` if and only if `0 ≤ u ≤ 1`, `0 ≤ v ≤ 1`, `u ≤ d * v`, and
`d * u - d + 1 ≤ v`. -/
theorem mem_averagingHull_iff {d : ℕ} (hd : 2 ≤ d) (w : ℝ × ℝ) :
    w ∈ averagingHull d ↔
      0 ≤ w.1 ∧ w.1 ≤ 1 ∧ 0 ≤ w.2 ∧ w.2 ≤ 1 ∧
        w.1 ≤ (d : ℝ) * w.2 ∧ (d : ℝ) * w.1 - (d : ℝ) + 1 ≤ w.2 := by
  set P : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 ∧
    z.1 ≤ (d : ℝ) * z.2 ∧ (d : ℝ) * z.1 - (d : ℝ) + 1 ≤ z.2}
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hd1_ge : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  constructor
  · intro hw
    have hP_conv : Convex ℝ P := fun x hx y hy a b ha hb hab ↦ by
      dsimp [P] at hx hy ⊢
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_, ?_⟩
      · nlinarith [mul_nonneg ha (sub_nonneg.mpr hx.2.2.2.2.1),
          mul_nonneg hb (sub_nonneg.mpr hy.2.2.2.2.1)]
      · nlinarith [mul_nonneg ha (sub_nonneg.mpr hx.2.2.2.2.2),
          mul_nonneg hb (sub_nonneg.mpr hy.2.2.2.2.2)]
    have hsub : ({(0, 0), (0, 1), (1, 1), ((d : ℝ) / (d + 1), (1 : ℝ) / (d + 1))} :
        Set (ℝ × ℝ)) ⊆ P := by
      rintro z (rfl | rfl | rfl | rfl)
      · dsimp [P]; refine ⟨le_rfl, zero_le_one, le_rfl, zero_le_one, by linarith, by linarith⟩
      · dsimp [P]; refine ⟨le_rfl, zero_le_one, zero_le_one, le_rfl, by linarith, by linarith⟩
      · dsimp [P]; refine ⟨zero_le_one, le_rfl, zero_le_one, le_rfl, by linarith, by linarith⟩
      · dsimp [P]
        refine ⟨by positivity, (div_le_one hd1_pos).mpr (by linarith), by positivity,
          (div_le_one hd1_pos).mpr (by linarith), ?_, ?_⟩
        · rw [mul_one_div]
        · have h_eq : (d : ℝ) * ((d : ℝ) / ((d : ℝ) + 1)) - (d : ℝ) + 1 =
              (1 : ℝ) / ((d : ℝ) + 1) := by field_simp; ring
          linarith
    exact convexHull_min hsub hP_conv hw
  · rintro ⟨hu0, _hu1, hv0, hv1, hudv, hv_low⟩
    let V : Set (ℝ × ℝ) := {(0, 0), (0, 1), (1, 1), ((d : ℝ) / (d + 1), (1 : ℝ) / (d + 1))}
    have hv00 : ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have hv01 : ((0 : ℝ), (1 : ℝ)) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have hv11 : ((1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have hvc : ((d : ℝ) / (d + 1), (1 : ℝ) / (d + 1)) ∈ convexHull ℝ V :=
      subset_convexHull ℝ V (by simp [V])
    by_cases hdiag : w.1 ≤ w.2
    · by_cases hv_zero : w.2 = 0
      · have hu_zero : w.1 = 0 := by linarith
        have hw_eq : w = (0, 0) := Prod.ext hu_zero hv_zero
        rw [hw_eq]; exact hv00
      · have hv_pos : 0 < w.2 := lt_of_le_of_ne hv0 (Ne.symm hv_zero)
        set t : ℝ := w.1 / w.2
        have ht0 : 0 ≤ t := div_nonneg hu0 hv_pos.le
        have ht1 : t ≤ 1 := (div_le_one hv_pos).mpr hdiag
        have hp_seg := convex_convexHull ℝ V hv01 hv11 (a := 1 - t) (b := t)
          (by linarith) ht0 (by ring)
        have hp_all := convex_convexHull ℝ V hv00 hp_seg (a := 1 - w.2) (b := w.2)
          (by linarith) hv_pos.le (by ring)
        have h_eq : (1 - w.2) • ((0 : ℝ), (0 : ℝ)) +
            w.2 • ((1 - t) • ((0 : ℝ), (1 : ℝ)) + t • ((1 : ℝ), (1 : ℝ))) = w := by
          have hv_ne : w.2 ≠ 0 := hv_pos.ne'
          ext
          · change (1 - w.2) * 0 + w.2 * ((1 - w.1 / w.2) * 0 + w.1 / w.2 * 1) = w.1
            field_simp; ring
          · change (1 - w.2) * 0 + w.2 * ((1 - t) * 1 + t * 1) = w.2
            ring
        rwa [h_eq] at hp_all
    · push Not at hdiag
      have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast hd
      have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
      set c₁ : ℝ := (((d : ℝ) + 1) / ((d : ℝ) - 1)) * (w.1 - w.2)
      set c₂ : ℝ := (w.2 * (d : ℝ) - w.1) / ((d : ℝ) - 1)
      have hc₁_pos : 0 < c₁ := mul_pos (div_pos hd1_pos hd_sub_pos) (sub_pos.mpr hdiag)
      have hc₂_nonneg : 0 ≤ c₂ := div_nonneg (by linarith) hd_sub_pos.le
      have hc_sum_pos : 0 < c₁ + c₂ := by linarith
      have hc_sum_le : c₁ + c₂ ≤ 1 := by
        rw [show c₁ + c₂ = ((d : ℝ) * w.1 - w.2) / ((d : ℝ) - 1) by
          dsimp [c₁, c₂]; field_simp; ring]
        exact (div_le_one hd_sub_pos).mpr (by linarith)
      have hp_edge := convex_convexHull ℝ V hvc hv11
        (a := c₁ / (c₁ + c₂)) (b := c₂ / (c₁ + c₂))
        (div_nonneg hc₁_pos.le hc_sum_pos.le) (div_nonneg hc₂_nonneg hc_sum_pos.le)
        (by field_simp)
      have hp_tri := convex_convexHull ℝ V hv00 hp_edge
        (a := 1 - (c₁ + c₂)) (b := c₁ + c₂)
        (by linarith) hc_sum_pos.le (by ring)
      have h_eq : (1 - (c₁ + c₂)) • ((0 : ℝ), (0 : ℝ)) +
          (c₁ + c₂) • ((c₁ / (c₁ + c₂)) • ((d : ℝ) / (d + 1), (1 : ℝ) / (d + 1)) +
            (c₂ / (c₁ + c₂)) • ((1 : ℝ), (1 : ℝ))) = w := by
        have hcs_ne : c₁ + c₂ ≠ 0 := hc_sum_pos.ne'
        have hd_sub_ne : (d : ℝ) - 1 ≠ 0 := hd_sub_pos.ne'
        have hd1_ne : (d : ℝ) + 1 ≠ 0 := hd1_pos.ne'
        ext
        · change (1 - (c₁ + c₂)) * 0 +
              (c₁ + c₂) * (c₁ / (c₁ + c₂) * ((d : ℝ) / ((d : ℝ) + 1)) + c₂ / (c₁ + c₂) * 1) = w.1
          have hmul : (c₁ + c₂) *
              (c₁ / (c₁ + c₂) * ((d : ℝ) / ((d : ℝ) + 1)) + c₂ / (c₁ + c₂) * 1) =
              c₁ * ((d : ℝ) / ((d : ℝ) + 1)) + c₂ := by field_simp
          rw [mul_zero, zero_add, hmul]; dsimp [c₁, c₂]; field_simp; ring
        · change (1 - (c₁ + c₂)) * 0 +
              (c₁ + c₂) * (c₁ / (c₁ + c₂) * ((1 : ℝ) / ((d : ℝ) + 1)) + c₂ / (c₁ + c₂) * 1) = w.2
          have hmul : (c₁ + c₂) *
              (c₁ / (c₁ + c₂) * ((1 : ℝ) / ((d : ℝ) + 1)) + c₂ / (c₁ + c₂) * 1) =
              c₁ * ((1 : ℝ) / ((d : ℝ) + 1)) + c₂ := by field_simp
          rw [mul_zero, zero_add, hmul]; dsimp [c₁, c₂]; field_simp; ring
      rwa [h_eq] at hp_tri

end AveragingHull

private lemma exists_primitive_addChar {F : Type*} [Field F] [Finite F] :
    ∃ e : AddChar F ℂ, e.IsPrimitive := by
  let p := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hne : NeZero p := ⟨hp.1.ne_zero⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let ψ : AddChar F ℂ :=
    (ZMod.stdAddChar (N := p)).compAddMonoidHom (Algebra.trace (ZMod p) F).toAddMonoidHom
  have hψ_ne : ψ ≠ 1 := by
    obtain ⟨a, ha⟩ := FiniteField.trace_to_zmod_nondegenerate F one_ne_zero
    rw [one_mul] at ha
    exact AddChar.ne_one_iff.mpr ⟨a, fun h ↦
      ha (((ZMod.isPrimitive_stdAddChar p).zmod_char_eq_one_iff p _).mp h)⟩
  exact ⟨ψ, AddChar.IsPrimitive.of_ne_one hψ_ne⟩

section SharpSphericalAveraging

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma one_add_three_rpow_mul_five_halves_rpow_le_four {d : ℕ} (hd : 2 ≤ d) :
    1 + (3 : ℝ) ^ (2 / (((d : ℝ) - 1) + 2)) *
      (((2 / 3 : ℝ)⁻¹ + 1) ^ (((d : ℝ) - 1) / (((d : ℝ) - 1) + 2))) ≤ 4 := by
  set α : ℝ := 2 / ((d : ℝ) + 1)
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hα1 : α ≤ 1 := (div_le_one hd1).mpr (by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith)
  have h1α : 1 - α = ((d : ℝ) - 1) / ((d : ℝ) + 1) := by dsimp [α]; field_simp; ring
  have hrew : ((d : ℝ) - 1) + 2 = (d : ℝ) + 1 := by ring
  rw [hrew, show (2 / 3 : ℝ)⁻¹ + 1 = 5 / 2 by norm_num, ← h1α]
  have h52 : (5 / 2 : ℝ) ^ (1 - α) ≤ 3 ^ (1 - α) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by linarith)
  have hprod : (3 : ℝ) ^ α * (5 / 2 : ℝ) ^ (1 - α) ≤ 3 := by
    calc (3 : ℝ) ^ α * (5 / 2 : ℝ) ^ (1 - α)
        ≤ (3 : ℝ) ^ α * (3 : ℝ) ^ (1 - α) := mul_le_mul_of_nonneg_left h52 (by positivity)
      _ = (3 : ℝ) ^ (α + (1 - α)) := (Real.rpow_add (by norm_num) α (1 - α)).symm
      _ = 3 := by norm_num
  linarith

/-- **Critical Spherical Averaging Estimate (Complex Form).**
Over a finite field `F` of odd characteristic in dimension `d ≥ 2`, for every nonzero radius
`t ∈ F` and `f : (Fin d → F) → ℂ`,
`probLpNorm (sphericalAvg F t f) (d + 1) ≤ 4 * probLpNorm f ((d + 1) / d)`. -/
theorem probLpNorm_sphericalAvg_critical_le (hF : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d)
    {t : F} (ht : t ≠ 0) (f : (Fin d → F) → ℂ) :
    probLpNorm (sphericalAvg F t f) (ENNReal.ofReal (d + 1)) ≤
      4 * probLpNorm f (ENNReal.ofReal (((d : ℝ) + 1) / d)) := by
  obtain ⟨e, he⟩ := exists_primitive_addChar (F := F)
  have hk : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hS : (sphere d t).Nonempty := Finset.card_pos.mp (card_sphere_pos hF hd ht)
  have hfourier : ∀ m ≠ 0,
      ‖surfaceFourier e (sphere d t) m‖ ≤
        3 * (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 1)) / 2) :=
    fun m hm ↦ norm_surfaceFourier_sphere_le hF hd ht he hm
  have hcarbery := probLpNorm_setAvg_le_of_surfaceFourier_bound (by omega) he hS
    (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (0 : ℝ) < 3) hk
    (two_thirds_mul_card_pow_le_card_sphere hF hd ht) hfourier f
  have hconst_le := one_add_three_rpow_mul_five_halves_rpow_le_four hd
  rw [← sphericalAvg_def, show ((d : ℝ) - 1) + 2 = (d : ℝ) + 1 by ring,
    show ((d : ℝ) - 1) + 1 = (d : ℝ) by ring] at hcarbery
  rw [show ((d : ℝ) - 1) + 2 = (d : ℝ) + 1 by ring] at hconst_le
  exact hcarbery.trans (mul_le_mul_of_nonneg_right hconst_le (probLpNorm_nonneg _ _))

/-- **Critical Spherical Averaging Estimate (Real Form).**
Over a finite field `F` of odd characteristic in dimension `d ≥ 2`, for every nonzero radius
`t ∈ F` and `f : (Fin d → F) → ℝ`,
`probLpNorm (sphericalAvg F t f) (d + 1) ≤ 4 * probLpNorm f ((d + 1) / d)`. -/
theorem probLpNorm_sphericalAvg_real_critical_le (hF : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d)
    {t : F} (ht : t ≠ 0) (f : (Fin d → F) → ℝ) :
    probLpNorm (sphericalAvg F t f) (ENNReal.ofReal (d + 1)) ≤
      4 * probLpNorm f (ENNReal.ofReal (((d : ℝ) + 1) / d)) := by
  have hc := probLpNorm_sphericalAvg_critical_le hF hd ht (fun y ↦ (f y : ℂ))
  rw [sphericalAvg_def, setAvg_ofReal_eq (sphere d t) f, probLpNorm_ofReal_complex,
    probLpNorm_ofReal_complex] at hc
  rwa [sphericalAvg_def]

/-- **Sharp Spherical Averaging Theorem (Complex Form).**
Over a finite field `F` of odd characteristic in dimension `d ≥ 2`, for every nonzero radius
`t ∈ F` and exponents `1 ≤ p, r ≤ ∞` whose reciprocal pair `((p⁻¹).toReal, (r⁻¹).toReal)` lies in
`averagingHull d`,
`probLpNorm (sphericalAvg F t f) r ≤ 4 * probLpNorm f p`. -/
theorem probLpNorm_sphericalAvg_le_of_mem_averagingHull (hF : ringChar F ≠ 2) {d : ℕ}
    (hd : 2 ≤ d) {t : F} (ht : t ≠ 0) {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hmem : ((p⁻¹).toReal, (r⁻¹).toReal) ∈ averagingHull d) (f : (Fin d → F) → ℂ) :
    probLpNorm (sphericalAvg F t f) r ≤ 4 * probLpNorm f p := by
  let V : Set (ℝ × ℝ) := {(0, 0), (0, 1), (1, 1), ((d : ℝ) / (d + 1), (1 : ℝ) / (d + 1))}
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hV : ∀ w ∈ V, w.1 ∈ Set.Icc (0 : ℝ) 1 ∧ w.2 ∈ Set.Icc (0 : ℝ) 1 := by
    rintro w (rfl | rfl | rfl | rfl)
    · exact ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
    · exact ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩
    · exact ⟨⟨by positivity, (div_le_one hd1_pos).mpr (by linarith)⟩,
        ⟨by positivity, (div_le_one hd1_pos).mpr (by linarith)⟩⟩
  have hbound : ∀ w ∈ V, ∀ g : (Fin d → F) → ℂ,
      probLpNorm (sphericalAvgLinearMap F t g) (ENNReal.ofReal w.2)⁻¹ ≤
        4 * probLpNorm g (ENNReal.ofReal w.1)⁻¹ := by
    rintro w (rfl | rfl | rfl | rfl) g
    · simp only [ENNReal.ofReal_zero, ENNReal.inv_zero, sphericalAvgLinearMap_apply]
      exact (probLpNorm_sphericalAvg_le_of_le hF hd ht le_top le_rfl g).trans
        (by linarith [probLpNorm_nonneg g ∞])
    · simp only [ENNReal.ofReal_zero, ENNReal.inv_zero, ENNReal.ofReal_one, inv_one,
        sphericalAvgLinearMap_apply]
      exact (probLpNorm_sphericalAvg_le_of_le hF hd ht le_rfl le_top g).trans
        (by linarith [probLpNorm_nonneg g ∞])
    · simp only [ENNReal.ofReal_one, inv_one, sphericalAvgLinearMap_apply]
      exact (probLpNorm_sphericalAvg_le_of_le hF hd ht le_rfl le_rfl g).trans
        (by linarith [probLpNorm_nonneg g 1])
    · simp only [sphericalAvgLinearMap_apply]
      have hexp1 :
          (ENNReal.ofReal ((d : ℝ) / (d + 1)))⁻¹ = ENNReal.ofReal (((d : ℝ) + 1) / d) := by
        rw [← ENNReal.ofReal_inv_of_pos (div_pos hd_pos hd1_pos), inv_div]
      have hexp2 : (ENNReal.ofReal ((1 : ℝ) / (d + 1)))⁻¹ = ENNReal.ofReal (d + 1) := by
        rw [← ENNReal.ofReal_inv_of_pos (div_pos one_pos hd1_pos), one_div, inv_inv]
      rw [hexp1, hexp2]
      exact probLpNorm_sphericalAvg_critical_le hF hd ht g
  exact linear_convexHull_interp (sphericalAvgLinearMap F t) V hV (by norm_num) hbound
    hmem hp hr rfl rfl f

/-- **Sharp Spherical Averaging Theorem (Real Form).**
Real-valued specialization of `probLpNorm_sphericalAvg_le_of_mem_averagingHull`. -/
theorem probLpNorm_sphericalAvg_real_le_of_mem_averagingHull (hF : ringChar F ≠ 2) {d : ℕ}
    (hd : 2 ≤ d) {t : F} (ht : t ≠ 0) {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hmem : ((p⁻¹).toReal, (r⁻¹).toReal) ∈ averagingHull d) (f : (Fin d → F) → ℝ) :
    probLpNorm (sphericalAvg F t f) r ≤ 4 * probLpNorm f p := by
  have hc := probLpNorm_sphericalAvg_le_of_mem_averagingHull hF hd ht hp hr hmem
    (fun y ↦ (f y : ℂ))
  rw [sphericalAvg_def, setAvg_ofReal_eq (sphere d t) f, probLpNorm_ofReal_complex,
    probLpNorm_ofReal_complex] at hc
  rwa [sphericalAvg_def]

/-- **Lower Boundary Segment Averaging Bound (Inequality Form).**
If `1 ≤ p, r ≤ ∞`, `(p⁻¹).toReal ≤ d / (d + 1)`, and `(p⁻¹).toReal / d ≤ (r⁻¹).toReal`, then
`probLpNorm (sphericalAvg F t f) r ≤ 4 * probLpNorm f p`. -/
theorem probLpNorm_sphericalAvg_real_le_of_lower_segment_le (hF : ringChar F ≠ 2) {d : ℕ}
    (hd : 2 ≤ d) {t : F} (ht : t ≠ 0) {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hpu : (p⁻¹).toReal ≤ (d : ℝ) / (d + 1))
    (hrv : (p⁻¹).toReal / (d : ℝ) ≤ (r⁻¹).toReal) (f : (Fin d → F) → ℝ) :
    probLpNorm (sphericalAvg F t f) r ≤ 4 * probLpNorm f p := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1_ge : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hu0 : 0 ≤ (p⁻¹).toReal := ENNReal.toReal_nonneg
  have hv0 : 0 ≤ (r⁻¹).toReal := ENNReal.toReal_nonneg
  have hv1 : (r⁻¹).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hr)).trans_eq ENNReal.toReal_one
  have hu1 : (p⁻¹).toReal ≤ 1 := hpu.trans ((div_le_one (by positivity)).mpr (by linarith))
  have hudv : (p⁻¹).toReal ≤ (d : ℝ) * (r⁻¹).toReal := by
    have := (div_le_iff₀ hd_pos).mp hrv
    linarith
  have hv_low : (d : ℝ) * (p⁻¹).toReal - (d : ℝ) + 1 ≤ (r⁻¹).toReal := by
    have hnonpos : (d : ℝ) * (p⁻¹).toReal - (d : ℝ) + 1 ≤ (p⁻¹).toReal / (d : ℝ) := by
      have h1 : ((d : ℝ) ^ 2 - 1) * (p⁻¹).toReal ≤ ((d : ℝ) - 1) * (d : ℝ) := by
        have hsub_nn : 0 ≤ (d : ℝ) - 1 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hpu hsub_nn
        have hcancel : ((d : ℝ) - 1) * ((d : ℝ) / ((d : ℝ) + 1)) * ((d : ℝ) + 1) =
            ((d : ℝ) - 1) * (d : ℝ) := by field_simp
        nlinarith [mul_le_mul_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)]
      exact (le_div_iff₀ hd_pos).mpr (by nlinarith)
    linarith
  exact probLpNorm_sphericalAvg_real_le_of_mem_averagingHull hF hd ht hp hr
    ((mem_averagingHull_iff hd _).mpr ⟨hu0, hu1, hv0, hv1, hudv, hv_low⟩) f

/-- **Lower Boundary Segment Averaging Bound (Exact Segment `1 / r = 1 / (d * p)`).**
Along the lower boundary segment `L₁` connecting `(0, 0)` and `(d / (d + 1), 1 / (d + 1))`,
`probLpNorm (sphericalAvg F t f) r ≤ 4 * probLpNorm f p`. -/
theorem probLpNorm_sphericalAvg_real_le_of_lower_segment (hF : ringChar F ≠ 2) {d : ℕ}
    (hd : 2 ≤ d) {t : F} (ht : t ≠ 0) {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hpu : (p⁻¹).toReal ≤ (d : ℝ) / (d + 1))
    (hrv : (r⁻¹).toReal = (p⁻¹).toReal / (d : ℝ)) (f : (Fin d → F) → ℝ) :
    probLpNorm (sphericalAvg F t f) r ≤ 4 * probLpNorm f p :=
  probLpNorm_sphericalAvg_real_le_of_lower_segment_le hF hd ht hp hr hpu hrv.symm.le f

/-- **Upper Boundary Segment Averaging Bound (Inequality Form).**
If `1 ≤ p, r ≤ ∞`, `d / (d + 1) ≤ (p⁻¹).toReal`, and `d * (p⁻¹).toReal - d + 1 ≤ (r⁻¹).toReal`,
then `probLpNorm (sphericalAvg F t f) r ≤ 4 * probLpNorm f p`. -/
theorem probLpNorm_sphericalAvg_real_le_of_upper_segment_le (hF : ringChar F ≠ 2) {d : ℕ}
    (hd : 2 ≤ d) {t : F} (ht : t ≠ 0) {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hpl : (d : ℝ) / (d + 1) ≤ (p⁻¹).toReal)
    (hrv : (d : ℝ) * (p⁻¹).toReal - (d : ℝ) + 1 ≤ (r⁻¹).toReal) (f : (Fin d → F) → ℝ) :
    probLpNorm (sphericalAvg F t f) r ≤ 4 * probLpNorm f p := by
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hu0 : 0 ≤ (p⁻¹).toReal := ENNReal.toReal_nonneg
  have hv0 : 0 ≤ (r⁻¹).toReal := ENNReal.toReal_nonneg
  have hu1 : (p⁻¹).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hp)).trans_eq ENNReal.toReal_one
  have hv1 : (r⁻¹).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hr)).trans_eq ENNReal.toReal_one
  have hudv : (p⁻¹).toReal ≤ (d : ℝ) * (r⁻¹).toReal := by
    have hmul : (d : ℝ) ≤ (p⁻¹).toReal * ((d : ℝ) + 1) := (div_le_iff₀ hd1_pos).mp hpl
    nlinarith
  exact probLpNorm_sphericalAvg_real_le_of_mem_averagingHull hF hd ht hp hr
    ((mem_averagingHull_iff hd _).mpr ⟨hu0, hu1, hv0, hv1, hudv, hrv⟩) f

/-- **Upper Boundary Segment Averaging Bound (Exact Segment `1 / r = d / p - d + 1`).**
Along the upper boundary segment `L₂` connecting `(d / (d + 1), 1 / (d + 1))` and `(1, 1)`,
`probLpNorm (sphericalAvg F t f) r ≤ 4 * probLpNorm f p`. -/
theorem probLpNorm_sphericalAvg_real_le_of_upper_segment (hF : ringChar F ≠ 2) {d : ℕ}
    (hd : 2 ≤ d) {t : F} (ht : t ≠ 0) {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hpl : (d : ℝ) / (d + 1) ≤ (p⁻¹).toReal)
    (hrv : (r⁻¹).toReal = (d : ℝ) * (p⁻¹).toReal - (d : ℝ) + 1) (f : (Fin d → F) → ℝ) :
    probLpNorm (sphericalAvg F t f) r ≤ 4 * probLpNorm f p :=
  probLpNorm_sphericalAvg_real_le_of_upper_segment_le hF hd ht hp hr hpl hrv.symm.le f

end SharpSphericalAveraging

/-! ### 5. Concrete Non-Vacuity Witness -/

section Witnesses

-- Concrete non-vacuity witness over `ZMod 5`, `d = 2`, `t = 1`: at the critical exponents
-- `p = 3 / 2` and `r = 3`, the single-point indicator `δ₀` on `(ZMod 5)^2` has strictly positive
-- spherical average `L^3` norm and satisfies the critical spherical averaging bound
-- `probLpNorm (sphericalAvg (ZMod 5) 1 f) 3 ≤ 4 * probLpNorm f (3 / 2)` for all
-- `f : (Fin 2 → ZMod 5) → ℝ`.
example :
    let δ₀ : (Fin 2 → ZMod 5) → ℝ := fun x ↦ if x = 0 then 1 else 0
    0 < probLpNorm (sphericalAvg (ZMod 5) 1 δ₀) 3 ∧
      ∀ f : (Fin 2 → ZMod 5) → ℝ,
        probLpNorm (sphericalAvg (ZMod 5) 1 f) 3 ≤
          4 * probLpNorm f (ENNReal.ofReal (3 / 2 : ℝ)) := by
  intro δ₀
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  constructor
  · have hne : probLpNorm (sphericalAvg (ZMod 5) 1 δ₀) 3 ≠ 0 := by
      rw [ne_eq, probLpNorm_eq_zero_iff (by norm_num)]
      intro hzero
      let x₀ : Fin 2 → ZMod 5 := fun i ↦ if i = 0 then 1 else 0
      have hval := congrFun hzero x₀
      have hmem : x₀ ∈ sphere (F := ZMod 5) 2 1 := by
        rw [mem_sphere_iff, quadNormSq_def, Fin.sum_univ_two]
        simp [x₀]
      have hpos : 0 < sphericalAvg (ZMod 5) 1 δ₀ x₀ := by
        rw [sphericalAvg_apply, smul_eq_mul]
        have hc : (0 : ℝ) < (sphere (F := ZMod 5) 2 1).card :=
          Nat.cast_pos.mpr (card_sphere_pos h5 le_rfl one_ne_zero)
        refine mul_pos (inv_pos.mpr hc) ?_
        refine Finset.sum_pos' (fun y _ ↦ by dsimp [δ₀]; split_ifs <;> positivity)
          ⟨x₀, hmem, ?_⟩
        simp [δ₀]
      rw [Pi.zero_apply] at hval
      linarith
    exact lt_of_le_of_ne (probLpNorm_nonneg _ _) hne.symm
  · intro f
    have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal ((2 : ℕ) + 1) := by norm_num
    have h32 : ENNReal.ofReal (3 / 2 : ℝ) = ENNReal.ofReal (((2 : ℕ) + 1 : ℝ) / (2 : ℕ)) := by
      norm_num
    rw [h3, h32]
    exact probLpNorm_sphericalAvg_real_critical_le h5 le_rfl one_ne_zero f

end Witnesses

end PaperLib.FiniteFieldSphere
