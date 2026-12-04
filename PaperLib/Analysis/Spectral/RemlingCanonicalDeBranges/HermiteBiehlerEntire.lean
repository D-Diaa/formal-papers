module

public import PaperLib.Analysis.Complex.DeBranges.HermiteBiehler
public import Mathlib.Analysis.Calculus.DSlope

import PaperLib.Analysis.Spectral.CanonicalSystem.SymplecticProjection
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Hermite–Biehler Entire Functions and De Branges Phase Theory

This module develops complex-analytic foundations for entire Hermite–Biehler functions
`E : ℂ → ℂ` and their real-axis phase functions in `namespace PaperLib.DeBranges`, extending
`PaperLib.Analysis.Complex.DeBranges.HermiteBiehler` (`Complex.conjMirror`,
`PaperLib.Complex.openUpperHalfPlane`, `PaperLib.Complex.openLowerHalfPlane`,
`PaperLib.Complex.IsHermiteBiehler`, `PaperLib.Complex.deBrangesA`,
`PaperLib.Complex.deBrangesB`, and `PaperLib.Complex.IsDeBrangesPhase`) under standard Lean
axioms.

## Main definitions

* `PaperLib.DeBranges.openUpperHalfPlane`, `PaperLib.DeBranges.openLowerHalfPlane`,
  `PaperLib.DeBranges.closedUpperHalfPlane`: upper and lower half-planes in `ℂ`.
* `PaperLib.DeBranges.IsHermiteBiehler`, `PaperLib.DeBranges.deBrangesA`,
  `PaperLib.DeBranges.deBrangesB`, `PaperLib.DeBranges.hermiteBiehlerRatio`: Hermite–Biehler
  predicate, real-entire decomposition `E = A - i B`, and Herglotz ratio `B / A`.
* `PaperLib.DeBranges.sl2RealTransform`: real `2 × 2` matrix action on entire functions via
  `(A, B)`.
* `PaperLib.DeBranges.IsDeBrangesPhase`, `PaperLib.DeBranges.IsPositiveDeBrangesPhase`: `C¹`
  phase functions and positive phase functions on `ℝ`.

## Main results

* `PaperLib.DeBranges.conjMirror_eq_self_iff_ofReal_im`, `PaperLib.DeBranges.conjMirror_dslope`,
  `PaperLib.DeBranges.dslope_ofReal`: Schwarz reflection and difference-quotient rules.
* `PaperLib.DeBranges.isHermiteBiehler_iff_im_deBrangesB_div_deBrangesA_pos`,
  `PaperLib.DeBranges.isHermiteBiehler_of_real_entire_im_div_pos`: Herglotz characterization.
* `PaperLib.DeBranges.pick_norm_le_of_im_pos`,
  `PaperLib.DeBranges.norm_deBrangesB_div_deBrangesA_le`,
  `PaperLib.DeBranges.IsHermiteBiehler.sl2Real_action`: half-plane Schwarz–Pick bound and
  `SL₂(ℝ)` covariance.
* `PaperLib.DeBranges.exists_isPositiveDeBrangesPhase`,
  `PaperLib.DeBranges.exists_isDeBrangesPhase`,
  `PaperLib.DeBranges.isDeBrangesPhase_of_continuous`,
  `PaperLib.DeBranges.IsDeBrangesPhase.deriv_eq`,
  `PaperLib.DeBranges.IsDeBrangesPhase.deriv_pos`,
  `PaperLib.DeBranges.IsDeBrangesPhase.strictMono`,
  `PaperLib.DeBranges.IsDeBrangesPhase.sub_eq_pi_of_consecutive_zeros`,
  `PaperLib.DeBranges.exists_zero_deBrangesB_between_zeros_deBrangesA`: existence, regularity,
  derivative positivity, and zero interlacing of `deBrangesA E` and `deBrangesB E`.

## References

* L. de Branges, *Hilbert Spaces of Entire Functions*, Prentice–Hall, 1968.
* C. Remling, *Spectral Theory of Canonical Systems*, De Gruyter Studies in Mathematics 70, 2018.
-/

public section
noncomputable section

open Filter Metric Set Topology

/-! ### 1. Extended API for Schwarz Reflection `Complex.conjMirror` -/

namespace PaperLib.DeBranges

section ConjMirror

/-- Schwarz reflection maps the zero function to zero. -/
@[simp]
theorem conjMirror_zero : Complex.conjMirror (0 : ℂ → ℂ) = 0 := by
  ext z; simp

/-- Schwarz reflection conjugates constant functions. -/
theorem conjMirror_const (c : ℂ) :
    Complex.conjMirror (fun _ : ℂ ↦ c) = fun _ : ℂ ↦ starRingEnd ℂ c := by
  ext; simp

/-- Schwarz reflection distributes over addition. -/
@[simp]
theorem conjMirror_add (f g : ℂ → ℂ) :
    Complex.conjMirror (f + g) = Complex.conjMirror f + Complex.conjMirror g := by
  ext z; simp

/-- Schwarz reflection distributes over subtraction. -/
@[simp]
theorem conjMirror_sub (f g : ℂ → ℂ) :
    Complex.conjMirror (f - g) = Complex.conjMirror f - Complex.conjMirror g := by
  ext z; simp

/-- Schwarz reflection commutes with negation. -/
@[simp]
theorem conjMirror_neg (f : ℂ → ℂ) :
    Complex.conjMirror (-f) = -Complex.conjMirror f := by
  ext z; simp

/-- Schwarz reflection acts semilinearly under complex scalar multiplication. -/
@[simp]
theorem conjMirror_smul (c : ℂ) (f : ℂ → ℂ) :
    Complex.conjMirror (c • f) = starRingEnd ℂ c • Complex.conjMirror f := by
  ext z; simp

/-- Schwarz reflection distributes over pointwise multiplication. -/
@[simp]
theorem conjMirror_mul (f g : ℂ → ℂ) :
    Complex.conjMirror (f * g) = Complex.conjMirror f * Complex.conjMirror g := by
  ext z; simp

/-- Complex derivative of the Schwarz reflection `g#`. -/
theorem deriv_conjMirror (g : ℂ → ℂ) (z : ℂ) :
    deriv (Complex.conjMirror g) z = starRingEnd ℂ (deriv g (starRingEnd ℂ z)) := by
  simpa using Complex.iteratedDeriv_conjMirror g 1 z

/-- Schwarz reflection commutes with `dslope` up to conjugation of the basepoint. -/
theorem conjMirror_dslope (g : ℂ → ℂ) (a : ℂ) :
    Complex.conjMirror (dslope g a) = dslope (Complex.conjMirror g) (starRingEnd ℂ a) := by
  ext z
  rw [Complex.conjMirror_apply]
  by_cases hz : z = starRingEnd ℂ a
  · subst hz
    simp [dslope_same, deriv_conjMirror]
  · have hzs : starRingEnd ℂ z ≠ a := fun h ↦ hz (by simpa using congrArg (starRingEnd ℂ) h)
    rw [dslope_of_ne _ hzs, dslope_of_ne _ hz, slope_def_field, slope_def_field]
    simp [map_sub, map_div₀]

/-- An entire function is self-conjugate-mirror if and only if it is real-valued on `ℝ`. -/
theorem conjMirror_eq_self_iff_ofReal_im {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    Complex.conjMirror F = F ↔ ∀ x : ℝ, (F (x : ℂ)).im = 0 := by
  constructor
  · intro h x
    have hx := congrFun h (x : ℂ)
    rw [Complex.conjMirror_apply, Complex.conj_ofReal] at hx
    exact Complex.conj_eq_iff_im.mp hx
  · intro him
    refine Differentiable.eq_of_ofReal_eq (Complex.differentiable_conjMirror hF) hF fun x ↦ ?_
    rw [Complex.conjMirror_apply, Complex.conj_ofReal, Complex.conj_eq_iff_im.mpr (him x)]

end ConjMirror

/-! ### 2. Half-Planes, Hermite–Biehler Entire Functions, and `SL₂(ℝ)` Covariance -/

section HermiteBiehler

/-- The open upper half-plane `{z : ℂ | 0 < z.im}`. -/
public abbrev openUpperHalfPlane : Set ℂ := Complex.openUpperHalfPlane

/-- The open lower half-plane `{z : ℂ | z.im < 0}`. -/
public abbrev openLowerHalfPlane : Set ℂ := Complex.openLowerHalfPlane

/-- The closed upper half-plane `{z : ℂ | 0 ≤ z.im}`. -/
def closedUpperHalfPlane : Set ℂ := {z : ℂ | 0 ≤ z.im}

/-- Definitional unfolding of `PaperLib.DeBranges.openUpperHalfPlane`. -/
theorem openUpperHalfPlane_def : openUpperHalfPlane = {z : ℂ | 0 < z.im} :=
  Complex.openUpperHalfPlane_def

/-- Definitional unfolding of `PaperLib.DeBranges.openLowerHalfPlane`. -/
theorem openLowerHalfPlane_def : openLowerHalfPlane = {z : ℂ | z.im < 0} :=
  Complex.openLowerHalfPlane_def

/-- Definitional unfolding of `PaperLib.DeBranges.closedUpperHalfPlane`. -/
theorem closedUpperHalfPlane_def : closedUpperHalfPlane = {z : ℂ | 0 ≤ z.im} := by rfl

/-- Membership characterization for `PaperLib.DeBranges.openUpperHalfPlane`. -/
@[grind =]
theorem mem_openUpperHalfPlane {z : ℂ} : z ∈ openUpperHalfPlane ↔ 0 < z.im :=
  Complex.mem_openUpperHalfPlane_iff

/-- Membership characterization for `PaperLib.DeBranges.openLowerHalfPlane`. -/
@[grind =]
theorem mem_openLowerHalfPlane {z : ℂ} : z ∈ openLowerHalfPlane ↔ z.im < 0 :=
  Complex.mem_openLowerHalfPlane_iff

/-- Membership characterization for `PaperLib.DeBranges.closedUpperHalfPlane`. -/
@[simp, grind =]
theorem mem_closedUpperHalfPlane {z : ℂ} : z ∈ closedUpperHalfPlane ↔ 0 ≤ z.im := by rfl

/-- `PaperLib.DeBranges.openUpperHalfPlane` is open in `ℂ`. -/
theorem isOpen_openUpperHalfPlane : IsOpen openUpperHalfPlane :=
  Complex.isOpen_openUpperHalfPlane

/-- `PaperLib.DeBranges.openLowerHalfPlane` is open in `ℂ`. -/
theorem isOpen_openLowerHalfPlane : IsOpen openLowerHalfPlane :=
  Complex.isOpen_openLowerHalfPlane

/-- `PaperLib.DeBranges.closedUpperHalfPlane` is closed in `ℂ`. -/
theorem isClosed_closedUpperHalfPlane : IsClosed closedUpperHalfPlane :=
  isClosed_le continuous_const Complex.continuous_im

/-- Inclusion of the open upper half-plane in the closed upper half-plane. -/
theorem openUpperHalfPlane_subset_closedUpperHalfPlane :
    openUpperHalfPlane ⊆ closedUpperHalfPlane :=
  fun _ hz ↦ mem_closedUpperHalfPlane.mpr (mem_openUpperHalfPlane.mp hz).le

/-- Complex conjugation maps `openUpperHalfPlane` to `openLowerHalfPlane`. -/
theorem star_mem_openLowerHalfPlane_iff {z : ℂ} :
    starRingEnd ℂ z ∈ openLowerHalfPlane ↔ z ∈ openUpperHalfPlane :=
  Complex.star_mem_openLowerHalfPlane_iff

/-- Complex conjugation maps `openLowerHalfPlane` to `openUpperHalfPlane`. -/
theorem star_mem_openUpperHalfPlane_iff {z : ℂ} :
    starRingEnd ℂ z ∈ openUpperHalfPlane ↔ z ∈ openLowerHalfPlane :=
  Complex.star_mem_openUpperHalfPlane_iff

/-- An entire function `E : ℂ → ℂ` is *Hermite–Biehler* if `|E(z̄)| < |E(z)|` throughout the open
upper half-plane `openUpperHalfPlane`. Note that zeros on the real axis `ℝ` are allowed by this
strict half-plane inequality and must be excluded separately when needed. -/
public abbrev IsHermiteBiehler : (ℂ → ℂ) → Prop := Complex.IsHermiteBiehler

/-- Definitional unfolding of `PaperLib.DeBranges.IsHermiteBiehler`. -/
theorem isHermiteBiehler_def (E : ℂ → ℂ) :
    IsHermiteBiehler E ↔
      Differentiable ℂ E ∧ ∀ z : ℂ, 0 < z.im → ‖E (starRingEnd ℂ z)‖ < ‖E z‖ :=
  Complex.isHermiteBiehler_def E

/-- Every Hermite–Biehler function is entire. -/
theorem IsHermiteBiehler.differentiable {E : ℂ → ℂ} (hE : IsHermiteBiehler E) :
    Differentiable ℂ E :=
  Complex.IsHermiteBiehler.differentiable hE

/-- The Hermite–Biehler inequality `‖E (star z)‖ < ‖E z‖` for `0 < z.im`. -/
theorem IsHermiteBiehler.norm_conj_lt {E : ℂ → ℂ} (hE : IsHermiteBiehler E) {z : ℂ}
    (hz : 0 < z.im) : ‖E (starRingEnd ℂ z)‖ < ‖E z‖ :=
  Complex.IsHermiteBiehler.norm_conj_lt hE hz

/-- The Hermite–Biehler inequality in terms of `Complex.conjMirror E`. -/
theorem IsHermiteBiehler.norm_conjMirror_lt {E : ℂ → ℂ} (hE : IsHermiteBiehler E) {z : ℂ}
    (hz : 0 < z.im) : ‖Complex.conjMirror E z‖ < ‖E z‖ :=
  Complex.IsHermiteBiehler.norm_conjMirror_lt hE (mem_openUpperHalfPlane.mpr hz)

/-- A Hermite–Biehler function has no zeros in the open upper half-plane. -/
theorem IsHermiteBiehler.ne_zero_of_im_pos {E : ℂ → ℂ} (hE : IsHermiteBiehler E) {z : ℂ}
    (hz : 0 < z.im) : E z ≠ 0 :=
  Complex.IsHermiteBiehler.ne_zero_of_mem_openUpperHalfPlane hE (mem_openUpperHalfPlane.mpr hz)

/-- Any zero of a Hermite–Biehler function lies in the closed lower half-plane. -/
theorem IsHermiteBiehler.im_nonpos_of_eq_zero {E : ℂ → ℂ} (hE : IsHermiteBiehler E) {z : ℂ}
    (hz : E z = 0) : z.im ≤ 0 := by
  by_contra! hpos
  exact hE.ne_zero_of_im_pos hpos hz

/-- No constant function is Hermite–Biehler. -/
theorem not_isHermiteBiehler_const (c : ℂ) : ¬ IsHermiteBiehler (fun _ : ℂ ↦ c) := by
  rw [isHermiteBiehler_def]
  rintro ⟨_, h⟩
  exact (lt_irrefl ‖c‖) (h Complex.I (by simp))

/-- The real-entire cosine-like component `A = (E + E#) / 2` of an entire function `E`. -/
public abbrev deBrangesA : (ℂ → ℂ) → ℂ → ℂ := Complex.deBrangesA

/-- The real-entire sine-like component `B = i (E - E#) / 2` of an entire function `E`, so that
`E = A - i B`. -/
public abbrev deBrangesB : (ℂ → ℂ) → ℂ → ℂ := Complex.deBrangesB

/-- The ratio `B / A` associated with an entire function `E`. -/
def hermiteBiehlerRatio (E : ℂ → ℂ) (z : ℂ) : ℂ :=
  deBrangesB E z / deBrangesA E z

/-- Pointwise evaluation formula for `PaperLib.DeBranges.deBrangesA`. -/
theorem deBrangesA_def (E : ℂ → ℂ) (z : ℂ) :
    deBrangesA E z = (E z + Complex.conjMirror E z) / 2 :=
  Complex.deBrangesA_apply E z

/-- Pointwise evaluation formula for `PaperLib.DeBranges.deBrangesB`. -/
theorem deBrangesB_def (E : ℂ → ℂ) (z : ℂ) :
    deBrangesB E z = Complex.I * (E z - Complex.conjMirror E z) / 2 :=
  Complex.deBrangesB_apply E z

/-- Definitional unfolding of `PaperLib.DeBranges.hermiteBiehlerRatio`. -/
theorem hermiteBiehlerRatio_def (E : ℂ → ℂ) (z : ℂ) :
    hermiteBiehlerRatio E z = deBrangesB E z / deBrangesA E z := by rfl

/-- Entireness of `deBrangesA E` for entire `E`. -/
theorem differentiable_deBrangesA {E : ℂ → ℂ} (hE : Differentiable ℂ E) :
    Differentiable ℂ (deBrangesA E) :=
  Complex.differentiable_deBrangesA hE

/-- Entireness of `deBrangesB E` for entire `E`. -/
theorem differentiable_deBrangesB {E : ℂ → ℂ} (hE : Differentiable ℂ E) :
    Differentiable ℂ (deBrangesB E) :=
  Complex.differentiable_deBrangesB hE

/-- Reconstruction identity `deBrangesA E z - I * deBrangesB E z = E z`. -/
theorem deBrangesA_sub_I_mul_deBrangesB (E : ℂ → ℂ) (z : ℂ) :
    deBrangesA E z - Complex.I * deBrangesB E z = E z :=
  Complex.deBrangesA_sub_I_mul_deBrangesB E z

/-- Conjugate-mirror reconstruction identity
`deBrangesA E z + I * deBrangesB E z = Complex.conjMirror E z`. -/
theorem deBrangesA_add_I_mul_deBrangesB (E : ℂ → ℂ) (z : ℂ) :
    deBrangesA E z + Complex.I * deBrangesB E z = Complex.conjMirror E z :=
  Complex.deBrangesA_add_I_mul_deBrangesB E z

/-- `deBrangesA E` is invariant under Schwarz reflection. -/
theorem conjMirror_deBrangesA (E : ℂ → ℂ) :
    Complex.conjMirror (deBrangesA E) = deBrangesA E :=
  Complex.conjMirror_deBrangesA E

/-- `deBrangesB E` is invariant under Schwarz reflection. -/
theorem conjMirror_deBrangesB (E : ℂ → ℂ) :
    Complex.conjMirror (deBrangesB E) = deBrangesB E :=
  Complex.conjMirror_deBrangesB E

/-- On `ℝ`, `deBrangesA E x` equals `(E x).re`. -/
theorem deBrangesA_ofReal (E : ℂ → ℂ) (x : ℝ) :
    deBrangesA E (x : ℂ) = ((E (x : ℂ)).re : ℂ) := by
  simp only [deBrangesA_def, Complex.conjMirror_apply, Complex.conj_ofReal]
  rw [← Complex.re_add_im (E (x : ℂ))]
  apply Complex.ext <;> simp

/-- On `ℝ`, `deBrangesB E x` equals `-(E x).im`. -/
theorem deBrangesB_ofReal (E : ℂ → ℂ) (x : ℝ) :
    deBrangesB E (x : ℂ) = ((-(E (x : ℂ)).im : ℝ) : ℂ) := by
  simp only [deBrangesB_def, Complex.conjMirror_apply, Complex.conj_ofReal]
  apply Complex.ext <;> simp

/-- `deBrangesA E` is real-valued on `ℝ`. -/
theorem im_deBrangesA_ofReal (E : ℂ → ℂ) (x : ℝ) : (deBrangesA E (x : ℂ)).im = 0 :=
  Complex.deBrangesA_ofReal_im E x

/-- `deBrangesB E` is real-valued on `ℝ`. -/
theorem im_deBrangesB_ofReal (E : ℂ → ℂ) (x : ℝ) : (deBrangesB E (x : ℂ)).im = 0 :=
  Complex.deBrangesB_ofReal_im E x

/-- Fundamental identity `|E(z)|^2 - |E#(z)|^2 = 4 Im(star(A(z)) * B(z))`. -/
theorem norm_sq_sub_norm_sq_conjMirror (E : ℂ → ℂ) (z : ℂ) :
    ‖E z‖ ^ 2 - ‖Complex.conjMirror E z‖ ^ 2 =
      4 * (starRingEnd ℂ (deBrangesA E z) * deBrangesB E z).im := by
  set a := deBrangesA E z
  set b := deBrangesB E z
  have h1 : E z = a - Complex.I * b := (deBrangesA_sub_I_mul_deBrangesB E z).symm
  have h2 : Complex.conjMirror E z = a + Complex.I * b :=
    (deBrangesA_add_I_mul_deBrangesB E z).symm
  rw [h1, h2, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Hermite–Biehler characterization via positivity of `Im (star(A(z)) * B(z))` on `ℂ₊`. -/
theorem isHermiteBiehler_iff_im_star_deBrangesA_mul_deBrangesB_pos (E : ℂ → ℂ) :
    IsHermiteBiehler E ↔
      Differentiable ℂ E ∧
        ∀ z : ℂ, 0 < z.im → 0 < (starRingEnd ℂ (deBrangesA E z) * deBrangesB E z).im := by
  rw [isHermiteBiehler_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  rw [← Complex.norm_conj (E (starRingEnd ℂ z)), ← Complex.conjMirror_apply]
  have hsq : ‖Complex.conjMirror E z‖ < ‖E z‖ ↔
      0 < ‖E z‖ ^ 2 - ‖Complex.conjMirror E z‖ ^ 2 := by
    constructor
    · intro h
      nlinarith [norm_nonneg (E z), norm_nonneg (Complex.conjMirror E z)]
    · intro h
      have hlt : ‖Complex.conjMirror E z‖ ^ 2 < ‖E z‖ ^ 2 := sub_pos.mp h
      exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hlt
  rw [hsq, norm_sq_sub_norm_sq_conjMirror]
  constructor <;> intro h <;> linarith

/-- Herglotz characterization of Hermite–Biehler entire functions in terms of `B / A`. -/
theorem isHermiteBiehler_iff_im_deBrangesB_div_deBrangesA_pos (E : ℂ → ℂ) :
    IsHermiteBiehler E ↔
      Differentiable ℂ E ∧
        ∀ z : ℂ, 0 < z.im →
          deBrangesA E z ≠ 0 ∧ 0 < (deBrangesB E z / deBrangesA E z).im := by
  rw [isHermiteBiehler_iff_im_star_deBrangesA_mul_deBrangesB_pos]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  have him_div :
      (deBrangesB E z / deBrangesA E z).im =
        (starRingEnd ℂ (deBrangesA E z) * deBrangesB E z).im / ‖deBrangesA E z‖ ^ 2 := by
    by_cases hA : deBrangesA E z = 0
    · rw [hA, div_zero, Complex.zero_im, map_zero, zero_mul, Complex.zero_im, zero_div]
    · have hmul : deBrangesB E z / deBrangesA E z =
          (starRingEnd ℂ (deBrangesA E z) * deBrangesB E z) /
            ((‖deBrangesA E z‖ ^ 2 : ℝ) : ℂ) := by
        rw [div_eq_div_iff hA
          (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hA)))]
        have hcs : deBrangesA E z * starRingEnd ℂ (deBrangesA E z) =
            ((‖deBrangesA E z‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        linear_combination deBrangesB E z * hcs.symm
      rw [hmul, Complex.div_ofReal_im]
  constructor
  · intro him
    have hA : deBrangesA E z ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_mul, Complex.zero_im] at him
      exact lt_irrefl 0 him
    refine ⟨hA, ?_⟩
    rw [him_div]
    exact div_pos him (pow_pos (norm_pos_iff.mpr hA) 2)
  · rintro ⟨hA, him⟩
    rw [him_div] at him
    exact (div_pos_iff_of_pos_right (pow_pos (norm_pos_iff.mpr hA) 2)).mp him

/-- Converse Herglotz construction: real entire functions `A, B` with `Im (B / A) > 0` on `ℂ₊`
yield a Hermite–Biehler function `A - i B` with components `A` and `B`. -/
theorem isHermiteBiehler_of_real_entire_im_div_pos {A B : ℂ → ℂ} (hA : Differentiable ℂ A)
    (hB : Differentiable ℂ B) (hAr : ∀ x : ℝ, (A (x : ℂ)).im = 0)
    (hBr : ∀ x : ℝ, (B (x : ℂ)).im = 0)
    (him : ∀ z : ℂ, 0 < z.im → A z ≠ 0 ∧ 0 < (B z / A z).im) :
    IsHermiteBiehler (fun z ↦ A z - Complex.I * B z) ∧
      deBrangesA (fun z ↦ A z - Complex.I * B z) = A ∧
      deBrangesB (fun z ↦ A z - Complex.I * B z) = B := by
  have hcmA : Complex.conjMirror A = A := (conjMirror_eq_self_iff_ofReal_im hA).mpr hAr
  have hcmB : Complex.conjMirror B = B := (conjMirror_eq_self_iff_ofReal_im hB).mpr hBr
  have hE : Differentiable ℂ (fun z ↦ A z - Complex.I * B z) := hA.sub (hB.const_mul Complex.I)
  have hda : deBrangesA (fun z ↦ A z - Complex.I * B z) = A := by
    ext z
    have hAz : starRingEnd ℂ (A (starRingEnd ℂ z)) = A z :=
      congrFun hcmA z
    have hBz : starRingEnd ℂ (B (starRingEnd ℂ z)) = B z :=
      congrFun hcmB z
    simp only [deBrangesA_def, Complex.conjMirror_apply, map_sub, map_mul, Complex.conj_I,
      hAz, hBz]
    ring
  have hdb : deBrangesB (fun z ↦ A z - Complex.I * B z) = B := by
    ext z
    have hAz : starRingEnd ℂ (A (starRingEnd ℂ z)) = A z :=
      congrFun hcmA z
    have hBz : starRingEnd ℂ (B (starRingEnd ℂ z)) = B z :=
      congrFun hcmB z
    simp only [deBrangesB_def, Complex.conjMirror_apply, map_sub, map_mul, Complex.conj_I,
      hAz, hBz]
    ring_nf
    simp [Complex.I_sq]
  refine ⟨(isHermiteBiehler_iff_im_deBrangesB_div_deBrangesA_pos _).mpr ?_, hda, hdb⟩
  refine ⟨hE, fun z hz ↦ ?_⟩
  rw [hda, hdb]
  exact him z hz

private lemma norm_sub_div_sub_star_eq_pseudoHyperbolic (u v : ℂ) (hu : 0 < u.im) (hv : 0 < v.im) :
    ‖(u - v) / (u - starRingEnd ℂ v)‖ =
      TauCeti.pseudoHyperbolicExpr ((u - Complex.I) / (u + Complex.I))
        ((v - Complex.I) / (v + Complex.I)) := by
  have huI : u + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hu.le
  have hvI : v + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hv.le
  have hvsI : starRingEnd ℂ v - Complex.I ≠ 0 := by
    intro h
    have := congrArg (starRingEnd ℂ) h
    simp only [map_sub, starRingEnd_self_apply, Complex.conj_I, map_zero] at this
    exact hvI (by linear_combination this)
  have husv : u - starRingEnd ℂ v ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at him
    linarith
  have hnorm : ‖v + Complex.I‖ = ‖starRingEnd ℂ v - Complex.I‖ := by
    have hconj : starRingEnd ℂ (v + Complex.I) = starRingEnd ℂ v - Complex.I := by
      simp [sub_eq_add_neg]
    rw [← hconj, Complex.norm_conj]
  have hid :
      ((u - Complex.I) / (u + Complex.I) - (v - Complex.I) / (v + Complex.I)) /
        (1 - starRingEnd ℂ ((v - Complex.I) / (v + Complex.I)) *
          ((u - Complex.I) / (u + Complex.I))) =
      ((Complex.I - starRingEnd ℂ v) / (v + Complex.I)) *
        ((u - v) / (u - starRingEnd ℂ v)) := by
    have hconj : starRingEnd ℂ ((v - Complex.I) / (v + Complex.I)) =
        (starRingEnd ℂ v + Complex.I) / (starRingEnd ℂ v - Complex.I) := by
      simp [map_div₀, map_sub, map_add, ← sub_eq_add_neg]
    rw [hconj]
    have hden1 : 1 - (starRingEnd ℂ v + Complex.I) / (starRingEnd ℂ v - Complex.I) *
        ((u - Complex.I) / (u + Complex.I)) =
        (-2 * Complex.I * (u - starRingEnd ℂ v)) /
          ((starRingEnd ℂ v - Complex.I) * (u + Complex.I)) := by
      field_simp [hvsI, huI]
      ring_nf
    have hnum1 : (u - Complex.I) / (u + Complex.I) - (v - Complex.I) / (v + Complex.I) =
        (2 * Complex.I * (u - v)) / ((u + Complex.I) * (v + Complex.I)) := by
      field_simp [huI, hvI]
      ring
    rw [hnum1, hden1]
    field_simp [huI, hvI, hvsI, husv, Complex.I_ne_zero]
    ring
  have hnorm' : ‖Complex.I - starRingEnd ℂ v‖ = ‖v + Complex.I‖ := by
    rw [norm_sub_rev, hnorm]
  simp only [TauCeti.pseudoHyperbolicExpr_def, hid, norm_mul, norm_div, hnorm',
    div_self (norm_ne_zero_iff.mpr hvI), one_mul]

/-- Schwarz–Pick inequality in the open upper half-plane for Herglotz maps. -/
theorem pick_norm_le_of_im_pos {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f openUpperHalfPlane)
    (him : ∀ z ∈ openUpperHalfPlane, 0 < (f z).im) {z w : ℂ} (hz : z ∈ openUpperHalfPlane)
    (hw : w ∈ openUpperHalfPlane) :
    ‖(f z - f w) / (f z - starRingEnd ℂ (f w))‖ ≤ ‖(z - w) / (z - starRingEnd ℂ w)‖ := by
  let φ : ℂ → ℂ := fun u ↦ (u - Complex.I) / (u + Complex.I)
  let ψ : ℂ → ℂ := fun ζ ↦ Complex.I * (1 + ζ) / (1 - ζ)
  let g : ℂ → ℂ := fun ζ ↦ φ (f (ψ ζ))
  have hz_im : 0 < z.im := mem_openUpperHalfPlane.mp hz
  have hw_im : 0 < w.im := mem_openUpperHalfPlane.mp hw
  have hmaps_ψ : MapsTo ψ (ball 0 1) openUpperHalfPlane := fun ζ hζ ↦
    mem_openUpperHalfPlane.mpr (TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hζ)
  have hdiff_ψ : DifferentiableOn ℂ ψ (ball 0 1) := by
    intro ζ hζ
    have hne : 1 - ζ ≠ 0 := sub_ne_zero.mpr (fun h ↦ by
      rw [← h, mem_ball_zero_iff, norm_one] at hζ
      exact (lt_irrefl 1) hζ)
    exact ((differentiableAt_const Complex.I).mul ((differentiableAt_const 1).add
      differentiableAt_id)).div ((differentiableAt_const 1).sub differentiableAt_id) hne
      |>.differentiableWithinAt
  have hdiff_φ : DifferentiableOn ℂ φ openUpperHalfPlane :=
    TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono fun _ hu ↦
      (mem_openUpperHalfPlane.mp hu).le
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) := by
    refine hdiff_φ.comp (hf.comp hdiff_ψ hmaps_ψ) ?_
    intro ζ hζ
    exact mem_openUpperHalfPlane.mpr (him _ (hmaps_ψ hζ))
  have hg_maps : MapsTo g (ball 0 1) (ball 0 1) := by
    intro ζ hζ
    exact TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo (him _ (hmaps_ψ hζ))
  have hζz : φ z ∈ ball 0 1 := TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hz_im
  have hζw : φ w ∈ ball 0 1 := TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hw_im
  have hψφz : ψ (φ z) = z :=
    TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub (TauCeti.add_I_ne_zero_of_im_nonneg hz_im.le)
  have hψφw : ψ (φ w) = w :=
    TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub (TauCeti.add_I_ne_zero_of_im_nonneg hw_im.le)
  have hsp := TauCeti.pseudoHyperbolicExpr_map_le hg_diff hg_maps hζz hζw
  change TauCeti.pseudoHyperbolicExpr (φ (f (ψ (φ z)))) (φ (f (ψ (φ w)))) ≤
    TauCeti.pseudoHyperbolicExpr (φ z) (φ w) at hsp
  rw [hψφz, hψφw] at hsp
  rw [norm_sub_div_sub_star_eq_pseudoHyperbolic (f z) (f w) (him z hz) (him w hw),
    norm_sub_div_sub_star_eq_pseudoHyperbolic z w hz_im hw_im]
  exact hsp

/-- Upper bound on the Herglotz ratio `hermiteBiehlerRatio E z = B(z) / A(z)` at `z ∈ ℂ₊` in
terms of its value at `I` and `|(z - I) / (z + I)|`. -/
theorem norm_deBrangesB_div_deBrangesA_le {E : ℂ → ℂ} (hE : IsHermiteBiehler E) {z : ℂ}
    (hz : z ∈ openUpperHalfPlane) :
    ‖hermiteBiehlerRatio E z‖ ≤
      ((1 + ‖(z - Complex.I) / (z + Complex.I)‖) /
        (1 - ‖(z - Complex.I) / (z + Complex.I)‖)) * ‖hermiteBiehlerRatio E Complex.I‖ := by
  have hz_im : 0 < z.im := mem_openUpperHalfPlane.mp hz
  have hdiff_ratio : DifferentiableOn ℂ (hermiteBiehlerRatio E) openUpperHalfPlane := by
    intro w hw
    have hAw : deBrangesA E w ≠ 0 :=
      hE.deBrangesA_ne_zero_of_im_ne_zero (mem_openUpperHalfPlane.mp hw).ne'
    exact ((differentiable_deBrangesB hE.differentiable w).div
      (differentiable_deBrangesA hE.differentiable w) hAw).differentiableWithinAt
  have him_ratio : ∀ w ∈ openUpperHalfPlane, 0 < (hermiteBiehlerRatio E w).im :=
    fun w hw ↦ hE.im_deBrangesB_div_deBrangesA_pos hw
  have hI : Complex.I ∈ openUpperHalfPlane := mem_openUpperHalfPlane.mpr (by simp)
  have hsp := pick_norm_le_of_im_pos hdiff_ratio him_ratio hz hI
  set m₀ := hermiteBiehlerRatio E Complex.I
  set m := hermiteBiehlerRatio E z
  set r := ‖(z - Complex.I) / (z + Complex.I)‖
  have hr_lt : r < 1 :=
    (TauCeti.norm_sub_I_div_add_I_lt_one_iff
      (TauCeti.add_I_ne_zero_of_im_nonneg hz_im.le)).mpr hz_im
  have hr1 : 0 < 1 - r := sub_pos.mpr hr_lt
  have hden : m - starRingEnd ℂ m₀ ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at him
    have hm1 := him_ratio z hz
    have hm0 := him_ratio Complex.I hI
    linarith
  have hr_nonneg : 0 ≤ r := norm_nonneg _
  have hsp' : ‖m - m₀‖ / ‖m - starRingEnd ℂ m₀‖ ≤ r := by
    rw [Complex.conj_I, sub_neg_eq_add] at hsp
    simpa [r, m, m₀, norm_div] using hsp
  have hle : ‖m - m₀‖ ≤ r * ‖m - starRingEnd ℂ m₀‖ :=
    (div_le_iff₀ (norm_pos_iff.mpr hden)).mp hsp'
  have htri1 : ‖m‖ - ‖m₀‖ ≤ ‖m - m₀‖ := norm_sub_norm_le m m₀
  have htri2 : ‖m - starRingEnd ℂ m₀‖ ≤ ‖m‖ + ‖m₀‖ := by
    calc ‖m - starRingEnd ℂ m₀‖
        ≤ ‖m‖ + ‖starRingEnd ℂ m₀‖ := norm_sub_le _ _
      _ = ‖m‖ + ‖m₀‖ := by rw [Complex.norm_conj]
  have hmul : (1 - r) * ‖m‖ ≤ (1 + r) * ‖m₀‖ := by
    have hmul_r : r * ‖m - starRingEnd ℂ m₀‖ ≤ r * (‖m‖ + ‖m₀‖) :=
      mul_le_mul_of_nonneg_left htri2 hr_nonneg
    linarith
  change ‖m‖ ≤ (1 + r) / (1 - r) * ‖m₀‖
  rw [div_mul_eq_mul_div, le_div_iff₀ hr1]
  linarith [hmul]

/-- The divided difference `dslope F a` at a real point `a` of a real-valued entire function `F`
remains real-valued on `ℝ`. -/
theorem dslope_ofReal {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hFr : ∀ x : ℝ, (F (x : ℂ)).im = 0) (a : ℝ) :
    ∀ x : ℝ, (dslope F (a : ℂ) (x : ℂ)).im = 0 := by
  have hdiff : Differentiable ℂ (dslope F (a : ℂ)) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr hF.differentiableOn)
  refine (conjMirror_eq_self_iff_ofReal_im hdiff).mp ?_
  rw [conjMirror_dslope, Complex.conj_ofReal,
    (conjMirror_eq_self_iff_ofReal_im hF).mpr hFr]

/-- Action of a real matrix `S` on an entire function `E = A - i B` via `(A', B')ᵀ = S (A, B)ᵀ`. -/
def sl2RealTransform (S : Matrix (Fin 2) (Fin 2) ℝ) (E : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((S 0 0 : ℂ) * deBrangesA E z + (S 0 1 : ℂ) * deBrangesB E z) -
    Complex.I * ((S 1 0 : ℂ) * deBrangesA E z + (S 1 1 : ℂ) * deBrangesB E z)

/-- Definitional unfolding of `PaperLib.DeBranges.sl2RealTransform`. -/
theorem sl2RealTransform_def (S : Matrix (Fin 2) (Fin 2) ℝ) (E : ℂ → ℂ) (z : ℂ) :
    sl2RealTransform S E z =
      ((S 0 0 : ℂ) * deBrangesA E z + (S 0 1 : ℂ) * deBrangesB E z) -
        Complex.I * ((S 1 0 : ℂ) * deBrangesA E z + (S 1 1 : ℂ) * deBrangesB E z) := by
  rfl

/-- `sl2RealTransform S E` is entire whenever `E` is entire. -/
theorem differentiable_sl2RealTransform (S : Matrix (Fin 2) (Fin 2) ℝ) {E : ℂ → ℂ}
    (hE : Differentiable ℂ E) : Differentiable ℂ (sl2RealTransform S E) := by
  have hA := differentiable_deBrangesA hE
  have hB := differentiable_deBrangesB hE
  exact ((hA.const_mul _).add (hB.const_mul _)).sub
    (((hA.const_mul _).add (hB.const_mul _)).const_mul Complex.I)

/-- First de Branges component of `sl2RealTransform S E`. -/
theorem deBrangesA_sl2RealTransform (S : Matrix (Fin 2) (Fin 2) ℝ) (E : ℂ → ℂ) (z : ℂ) :
    deBrangesA (sl2RealTransform S E) z =
      (S 0 0 : ℂ) * deBrangesA E z + (S 0 1 : ℂ) * deBrangesB E z := by
  have hA1 : starRingEnd ℂ ((S 0 0 : ℂ) * deBrangesA E (starRingEnd ℂ z) +
      (S 0 1 : ℂ) * deBrangesB E (starRingEnd ℂ z)) =
      (S 0 0 : ℂ) * deBrangesA E z + (S 0 1 : ℂ) * deBrangesB E z := by
    simp only [map_add, map_mul, Complex.conj_ofReal]
    rw [show starRingEnd ℂ (deBrangesA E (starRingEnd ℂ z)) = deBrangesA E z from
      congrFun (conjMirror_deBrangesA E) z]
    rw [show starRingEnd ℂ (deBrangesB E (starRingEnd ℂ z)) = deBrangesB E z from
      congrFun (conjMirror_deBrangesB E) z]
  have hB1 : starRingEnd ℂ ((S 1 0 : ℂ) * deBrangesA E (starRingEnd ℂ z) +
      (S 1 1 : ℂ) * deBrangesB E (starRingEnd ℂ z)) =
      (S 1 0 : ℂ) * deBrangesA E z + (S 1 1 : ℂ) * deBrangesB E z := by
    simp only [map_add, map_mul, Complex.conj_ofReal]
    rw [show starRingEnd ℂ (deBrangesA E (starRingEnd ℂ z)) = deBrangesA E z from
      congrFun (conjMirror_deBrangesA E) z]
    rw [show starRingEnd ℂ (deBrangesB E (starRingEnd ℂ z)) = deBrangesB E z from
      congrFun (conjMirror_deBrangesB E) z]
  rw [deBrangesA_def, Complex.conjMirror_apply, sl2RealTransform_def, sl2RealTransform_def]
  simp only [map_sub, map_mul, Complex.conj_I]
  rw [hA1, hB1]
  ring

/-- Second de Branges component of `sl2RealTransform S E`. -/
theorem deBrangesB_sl2RealTransform (S : Matrix (Fin 2) (Fin 2) ℝ) (E : ℂ → ℂ) (z : ℂ) :
    deBrangesB (sl2RealTransform S E) z =
      (S 1 0 : ℂ) * deBrangesA E z + (S 1 1 : ℂ) * deBrangesB E z := by
  have hA1 : starRingEnd ℂ ((S 0 0 : ℂ) * deBrangesA E (starRingEnd ℂ z) +
      (S 0 1 : ℂ) * deBrangesB E (starRingEnd ℂ z)) =
      (S 0 0 : ℂ) * deBrangesA E z + (S 0 1 : ℂ) * deBrangesB E z := by
    simp only [map_add, map_mul, Complex.conj_ofReal]
    rw [show starRingEnd ℂ (deBrangesA E (starRingEnd ℂ z)) = deBrangesA E z from
      congrFun (conjMirror_deBrangesA E) z]
    rw [show starRingEnd ℂ (deBrangesB E (starRingEnd ℂ z)) = deBrangesB E z from
      congrFun (conjMirror_deBrangesB E) z]
  have hB1 : starRingEnd ℂ ((S 1 0 : ℂ) * deBrangesA E (starRingEnd ℂ z) +
      (S 1 1 : ℂ) * deBrangesB E (starRingEnd ℂ z)) =
      (S 1 0 : ℂ) * deBrangesA E z + (S 1 1 : ℂ) * deBrangesB E z := by
    simp only [map_add, map_mul, Complex.conj_ofReal]
    rw [show starRingEnd ℂ (deBrangesA E (starRingEnd ℂ z)) = deBrangesA E z from
      congrFun (conjMirror_deBrangesA E) z]
    rw [show starRingEnd ℂ (deBrangesB E (starRingEnd ℂ z)) = deBrangesB E z from
      congrFun (conjMirror_deBrangesB E) z]
  rw [deBrangesB_def, Complex.conjMirror_apply, sl2RealTransform_def, sl2RealTransform_def]
  simp only [map_sub, map_mul, Complex.conj_I]
  rw [hA1, hB1]
  ring_nf
  simp [Complex.I_sq]

/-- The identity matrix acts trivially via `sl2RealTransform`. -/
@[simp]
theorem sl2RealTransform_one (E : ℂ → ℂ) : sl2RealTransform 1 E = E := by
  ext z
  rw [sl2RealTransform_def]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Complex.ofReal_one, Complex.ofReal_zero,
    one_mul, zero_mul, add_zero, zero_add, deBrangesA_sub_I_mul_deBrangesB]

/-- Multiplicativity of the `M₂(ℝ)` action `sl2RealTransform`. -/
theorem sl2RealTransform_mul (S T : Matrix (Fin 2) (Fin 2) ℝ) (E : ℂ → ℂ) :
    sl2RealTransform (S * T) E = sl2RealTransform S (sl2RealTransform T E) := by
  ext z
  simp only [sl2RealTransform_def, deBrangesA_sl2RealTransform, deBrangesB_sl2RealTransform,
    Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_add, Complex.ofReal_mul]
  ring

/-- `SL₂(ℝ)` covariance: if `S.det = 1` and `E` is Hermite–Biehler, then `sl2RealTransform S E`
is Hermite–Biehler. -/
theorem IsHermiteBiehler.sl2Real_action {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.det = 1)
    {E : ℂ → ℂ} (hE : IsHermiteBiehler E) : IsHermiteBiehler (sl2RealTransform S E) := by
  rw [isHermiteBiehler_iff_im_star_deBrangesA_mul_deBrangesB_pos] at hE ⊢
  refine ⟨differentiable_sl2RealTransform S hE.1, fun z hz ↦ ?_⟩
  have hJ := congrFun (congrFun (CanonicalSystem.transpose_mul_symplecticJReal_mul_of_det_eq_one hS)
    0) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    CanonicalSystem.symplecticJReal_zero_zero, CanonicalSystem.symplecticJReal_zero_one,
    CanonicalSystem.symplecticJReal_one_zero, CanonicalSystem.symplecticJReal_one_one] at hJ
  have hdet : S 0 0 * S 1 1 - S 1 0 * S 0 1 = 1 := by linarith
  have him_eq :
      (starRingEnd ℂ (deBrangesA (sl2RealTransform S E) z) *
        deBrangesB (sl2RealTransform S E) z).im =
      (S 0 0 * S 1 1 - S 1 0 * S 0 1) *
        (starRingEnd ℂ (deBrangesA E z) * deBrangesB E z).im := by
    simp only [deBrangesA_sl2RealTransform, deBrangesB_sl2RealTransform, map_add, map_mul,
      Complex.conj_ofReal]
    set a := deBrangesA E z
    set b := deBrangesB E z
    have hsym1 : (starRingEnd ℂ a * a).im = 0 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_im]
    have hsym2 : (starRingEnd ℂ b * b).im = 0 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_im]
    have hconj : (starRingEnd ℂ b * a).im = -(starRingEnd ℂ a * b).im := by
      have : starRingEnd ℂ b * a = starRingEnd ℂ (starRingEnd ℂ a * b) := by
        simp [mul_comm]
      rw [this, Complex.conj_im]
    have h1 : (starRingEnd ℂ a * ((S 1 0 : ℂ) * a)).im = 0 := by
      rw [mul_left_comm, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hsym1]; ring
    have h2 : (starRingEnd ℂ b * ((S 1 1 : ℂ) * b)).im = 0 := by
      rw [mul_left_comm, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hsym2]; ring
    have h3 : (starRingEnd ℂ a * ((S 1 1 : ℂ) * b)).im =
        S 1 1 * (starRingEnd ℂ a * b).im := by
      rw [mul_left_comm, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    have h4 : (starRingEnd ℂ b * ((S 1 0 : ℂ) * a)).im =
        -S 1 0 * (starRingEnd ℂ a * b).im := by
      rw [mul_left_comm, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hconj]; ring
    have h5 : (S 0 0 : ℂ) * starRingEnd ℂ a * ((S 1 0 : ℂ) * a) =
        (S 0 0 : ℂ) * (starRingEnd ℂ a * ((S 1 0 : ℂ) * a)) := by ring
    have h6 : (S 0 0 : ℂ) * starRingEnd ℂ a * ((S 1 1 : ℂ) * b) =
        (S 0 0 : ℂ) * (starRingEnd ℂ a * ((S 1 1 : ℂ) * b)) := by ring
    have h7 : (S 0 1 : ℂ) * starRingEnd ℂ b * ((S 1 0 : ℂ) * a) =
        (S 0 1 : ℂ) * (starRingEnd ℂ b * ((S 1 0 : ℂ) * a)) := by ring
    have h8 : (S 0 1 : ℂ) * starRingEnd ℂ b * ((S 1 1 : ℂ) * b) =
        (S 0 1 : ℂ) * (starRingEnd ℂ b * ((S 1 1 : ℂ) * b)) := by ring
    have h_im_real : ∀ (r : ℝ) (w : ℂ), ((r : ℂ) * w).im = r * w.im := fun r w ↦ by
      simp [Complex.mul_im]
    rw [mul_add, add_mul, add_mul, Complex.add_im, Complex.add_im, Complex.add_im,
      h5, h6, h7, h8, h_im_real, h_im_real, h_im_real, h_im_real, h1, h2, h3, h4]
    ring
  rw [him_eq, hdet, one_mul]
  exact hE.2 z hz

end HermiteBiehler

/-! ### 3. Phase Functions, Derivative Positivity, and Zero Interlacing -/

section PhaseFunction

/-- A `C¹` real function `φ : ℝ → ℝ` is a *phase function* of `E : ℂ → ℂ` if
`E(x) * exp(i φ(x)) ∈ ℝ` for every `x ∈ ℝ`. -/
public abbrev IsDeBrangesPhase : (ℂ → ℂ) → (ℝ → ℝ) → Prop := Complex.IsDeBrangesPhase

/-- A `C¹` real function `φ : ℝ → ℝ` is a *positive phase function* of `E` if
`E(x) * exp(i φ(x)) = ‖E(x)‖` for every `x ∈ ℝ`. -/
def IsPositiveDeBrangesPhase (E : ℂ → ℂ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ ∀ x : ℝ, E (x : ℂ) * Complex.exp (Complex.I * (φ x : ℂ)) = (‖E (x : ℂ)‖ : ℂ)

/-- Definitional unfolding of `PaperLib.DeBranges.IsDeBrangesPhase`. -/
theorem isDeBrangesPhase_def (E : ℂ → ℂ) (φ : ℝ → ℝ) :
    IsDeBrangesPhase E φ ↔
      ContDiff ℝ 1 φ ∧ ∀ x : ℝ, (E (x : ℂ) * Complex.exp (Complex.I * (φ x : ℂ))).im = 0 :=
  Complex.isDeBrangesPhase_def E φ

/-- Definitional unfolding of `PaperLib.DeBranges.IsPositiveDeBrangesPhase`. -/
theorem isPositiveDeBrangesPhase_def (E : ℂ → ℂ) (φ : ℝ → ℝ) :
    IsPositiveDeBrangesPhase E φ ↔
      ContDiff ℝ 1 φ ∧
        ∀ x : ℝ, E (x : ℂ) * Complex.exp (Complex.I * (φ x : ℂ)) = (‖E (x : ℂ)‖ : ℂ) := by
  rfl

/-- Every positive de Branges phase function is a de Branges phase function. -/
theorem IsPositiveDeBrangesPhase.isDeBrangesPhase {E : ℂ → ℂ} {φ : ℝ → ℝ}
    (hφ : IsPositiveDeBrangesPhase E φ) : IsDeBrangesPhase E φ :=
  (isDeBrangesPhase_def E φ).mpr ⟨hφ.1, fun x ↦ by rw [hφ.2 x, Complex.ofReal_im]⟩

private lemma contDiff_normSq_comp_ofReal {E : ℂ → ℂ} (hE : Differentiable ℂ E) :
    ContDiff ℝ ⊤ (fun z : ℂ ↦ (E (z.re : ℂ)).re ^ 2 + (E (z.re : ℂ)).im ^ 2) := by
  have hE_real : ContDiff ℝ ⊤ E :=
    (hE.differentiableOn.analyticOnNhd isOpen_univ).contDiff.restrict_scalars ℝ
  have hre : ContDiff ℝ ⊤ (fun z : ℂ ↦ (z.re : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff
  have hcomp : ContDiff ℝ ⊤ (fun z : ℂ ↦ E (z.re : ℂ)) := hE_real.comp hre
  exact ((Complex.reCLM.contDiff.comp hcomp).pow 2).add
    ((Complex.imCLM.contDiff.comp hcomp).pow 2)

/-- Existence of a `C^∞` positive phase function for any entire function with no real zeros. -/
theorem exists_isPositiveDeBrangesPhase {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    (h₀ : ∀ x : ℝ, E (x : ℂ) ≠ 0) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ⊤ φ ∧ IsPositiveDeBrangesPhase E φ := by
  let g : ℂ → ℝ := fun z ↦ (E (z.re : ℂ)).re ^ 2 + (E (z.re : ℂ)).im ^ 2
  have hg_pos : ∀ z : ℂ, 0 < g z := fun z ↦ by
    have hpos := Complex.normSq_pos.mpr (h₀ z.re)
    simpa [g, Complex.normSq_apply, ← sq] using hpos
  have hg_cd : ContDiff ℝ ⊤ g := contDiff_normSq_comp_ofReal hE
  have hsqrt_cd : ContDiff ℝ ⊤ (fun z : ℂ ↦ Real.sqrt (g z)) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact (hg_cd.contDiffAt).sqrt (hg_pos z).ne'
  have hE_real : ContDiff ℝ ⊤ E :=
    (hE.differentiableOn.analyticOnNhd isOpen_univ).contDiff.restrict_scalars ℝ
  have hcomp : ContDiff ℝ ⊤ (fun z : ℂ ↦ E (z.re : ℂ)) :=
    hE_real.comp (Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff)
  let h : ℂ → ℂ := fun z ↦ E (z.re : ℂ) / ((Real.sqrt (g z) : ℝ) : ℂ)
  have h_eq : h = fun z ↦ (Real.sqrt (g z))⁻¹ • E (z.re : ℂ) := by
    ext z
    simp only [h]
    rw [Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]
  have hh_cd : ContDiff ℝ ⊤ h := by
    rw [h_eq]
    exact (hsqrt_cd.inv fun z ↦ (Real.sqrt_pos.mpr (hg_pos z)).ne').smul hcomp
  have hsq : ∀ z : ℂ, Real.sqrt (g z) = ‖E (z.re : ℂ)‖ := fun z ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (E (z.re : ℂ))), Complex.sq_norm, Complex.normSq_apply]
    simp [g, sq]
  have hh_norm : ∀ z : ℂ, ‖h z‖ = 1 := fun z ↦ by
    simp only [h, norm_div, Complex.norm_real, norm_norm, hsq z]
    exact div_self (norm_ne_zero_iff.mpr (h₀ z.re))
  obtain ⟨f, hf_cd, hf_exp⟩ := TauCeti.exists_contDiff_eq_exp_ofReal_mul_I hh_cd hh_norm
  let φ : ℝ → ℝ := fun x ↦ -f (x : ℂ)
  have hφ_cd : ContDiff ℝ ⊤ φ := (hf_cd.comp Complex.ofRealCLM.contDiff).neg
  refine ⟨φ, hφ_cd, hφ_cd.of_le (by simp), fun x ↦ ?_⟩
  have hx := hf_exp (x : ℂ)
  have hsqx : Real.sqrt (g (x : ℂ)) = ‖E (x : ℂ)‖ := by simpa using hsq (x : ℂ)
  have hne : (‖E (x : ℂ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (h₀ x))
  have hhx : E (x : ℂ) / (‖E (x : ℂ)‖ : ℂ) = Complex.exp (-(Complex.I * (φ x : ℂ))) := by
    simpa [h, hsqx, φ, mul_comm] using hx
  calc E (x : ℂ) * Complex.exp (Complex.I * (φ x : ℂ))
      = (‖E (x : ℂ)‖ : ℂ) * (E (x : ℂ) / (‖E (x : ℂ)‖ : ℂ)) *
          Complex.exp (Complex.I * (φ x : ℂ)) := by
          rw [mul_div_cancel₀ _ hne]
    _ = (‖E (x : ℂ)‖ : ℂ) * (Complex.exp (-(Complex.I * (φ x : ℂ))) *
          Complex.exp (Complex.I * (φ x : ℂ))) := by rw [hhx]; ring
    _ = (‖E (x : ℂ)‖ : ℂ) := by
          rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- Existence of a `C^∞` de Branges phase function for any entire function with no real zeros. -/
theorem exists_isDeBrangesPhase {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    (h₀ : ∀ x : ℝ, E (x : ℂ) ≠ 0) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ⊤ φ ∧ IsDeBrangesPhase E φ := by
  obtain ⟨φ, hcd, hpos⟩ := exists_isPositiveDeBrangesPhase hE h₀
  exact ⟨φ, hcd, hpos.isDeBrangesPhase⟩

private lemma continuous_phase_sub_eq_const_mul_pi {E : ℂ → ℂ} (h₀ : ∀ x : ℝ, E (x : ℂ) ≠ 0)
    {φ ψ : ℝ → ℝ} (hφc : Continuous φ)
    (hφim : ∀ x : ℝ, (E (x : ℂ) * Complex.exp (Complex.I * (φ x : ℂ))).im = 0)
    (hψc : Continuous ψ)
    (hψim : ∀ x : ℝ, (E (x : ℂ) * Complex.exp (Complex.I * (ψ x : ℂ))).im = 0) :
    ∃ k : ℤ, ∀ x : ℝ, φ x - ψ x = k * Real.pi := by
  let θ : ℝ → ℝ := fun x ↦ φ x - ψ x
  have hθ_cont : Continuous θ := hφc.sub hψc
  have hsin : ∀ x : ℝ, Real.sin (θ x) = 0 := fun x ↦ by
    set u := E (x : ℂ) * Complex.exp (Complex.I * (φ x : ℂ))
    set v := E (x : ℂ) * Complex.exp (Complex.I * (ψ x : ℂ))
    have hu_im : u.im = 0 := hφim x
    have hv_im : v.im = 0 := hψim x
    have hdiv_im : (u / v).im = 0 := by
      have : u / v = ((u.re / v.re : ℝ) : ℂ) := by
        rw [← Complex.re_add_im u, ← Complex.re_add_im v, hu_im, hv_im]
        simp [Complex.ofReal_div]
      rw [this, Complex.ofReal_im]
    have hdiv : u / v = Complex.exp (Complex.I * (θ x : ℂ)) := by
      simp only [u, v, θ]
      rw [mul_div_mul_left _ _ (h₀ x), ← Complex.exp_sub]
      congr 1; push_cast; ring
    rw [hdiv] at hdiv_im
    simpa [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im] using hdiv_im
  have hloc : ∀ x : ℝ, ∃ U ∈ 𝓝 x, ∀ y ∈ U, θ y = θ x := fun x ↦ by
    have hnear : ∀ᶠ y in 𝓝 x, |θ y - θ x| < Real.pi / 2 :=
      hθ_cont.continuousAt.tendsto (Metric.ball_mem_nhds _ (by positivity))
    refine ⟨{y | |θ y - θ x| < Real.pi / 2}, hnear, fun y hy ↦ ?_⟩
    have hsin_sub : Real.sin (θ y - θ x) = 0 := by
      rw [Real.sin_sub, hsin y, hsin x]; ring
    rcases Real.sin_eq_zero_iff.mp hsin_sub with ⟨k, hk⟩
    have hkpi : |(k : ℝ) * Real.pi| < Real.pi / 2 := by simpa [hk] using hy
    have hk0 : k = 0 := by
      by_contra hkne
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
      rw [abs_mul, abs_of_pos Real.pi_pos] at hkpi
      nlinarith [Real.pi_pos]
    subst hk0
    have hzero : θ y - θ x = 0 := by simpa using hk.symm
    linarith
  have hθ_eq : ∀ x : ℝ, θ x = θ 0 := fun x ↦ by
    have hpre : IsPreconnected (univ : Set ℝ) := isPreconnected_univ
    have hopen_eq : IsOpen {x : ℝ | θ x = θ 0} := by
      rw [isOpen_iff_mem_nhds]
      intro y hy
      obtain ⟨U, hU, hUU⟩ := hloc y
      exact mem_of_superset hU fun z hz ↦ (hUU z hz).trans hy
    have hopen_ne : IsOpen {x : ℝ | θ x ≠ θ 0} := by
      rw [isOpen_iff_mem_nhds]
      intro y hy
      obtain ⟨U, hU, hUU⟩ := hloc y
      exact mem_of_superset hU fun z hz h0 ↦ hy ((hUU z hz).symm.trans h0)
    have hsub : univ ⊆ {x : ℝ | θ x = θ 0} := by
      by_contra hnot
      rcases hpre.subset_or_subset hopen_eq hopen_ne (Set.disjoint_left.mpr fun _ a b ↦ b a)
        (fun y _ ↦ eq_or_ne (θ y) (θ 0)) with h1 | h2
      · exact hnot h1
      · exact h2 (mem_univ 0) rfl
    exact hsub (mem_univ x)
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp (hsin 0)
  exact ⟨k, fun x ↦ (hθ_eq x).trans hk.symm⟩

/-- Every continuous function `φ : ℝ → ℝ` with `Im (E(x) * exp(i φ(x))) = 0` for an entire
function `E` without real zeros is `C¹` (in fact `C^∞`) and hence a de Branges phase function. -/
theorem isDeBrangesPhase_of_continuous {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    (h₀ : ∀ x : ℝ, E (x : ℂ) ≠ 0) {φ : ℝ → ℝ} (hcont : Continuous φ)
    (him : ∀ x : ℝ, (E (x : ℂ) * Complex.exp (Complex.I * (φ x : ℂ))).im = 0) :
    IsDeBrangesPhase E φ := by
  obtain ⟨φ₀, hφ₀_cd, hφ₀_pos⟩ := exists_isPositiveDeBrangesPhase hE h₀
  have hφ₀_im := ((isDeBrangesPhase_def E φ₀).mp hφ₀_pos.isDeBrangesPhase).2
  obtain ⟨k, hk⟩ :=
    continuous_phase_sub_eq_const_mul_pi h₀ hcont him hφ₀_pos.1.continuous hφ₀_im
  have heq : φ = fun x ↦ φ₀ x + k * Real.pi := funext fun x ↦ by linarith [hk x]
  have hcd : ContDiff ℝ 1 φ := by
    rw [heq]
    exact (hφ₀_cd.add contDiff_const).of_le (by simp)
  exact (isDeBrangesPhase_def E φ).mpr ⟨hcd, him⟩

/-- Any two phase functions of `E` differ by a constant integer multiple of `π`. -/
theorem IsDeBrangesPhase.exists_const_sub_eq_ofReal {E : ℂ → ℂ} (h₀ : ∀ x : ℝ, E (x : ℂ) ≠ 0)
    {φ ψ : ℝ → ℝ} (hφ : IsDeBrangesPhase E φ) (hψ : IsDeBrangesPhase E ψ) :
    ∃ k : ℤ, ∀ x : ℝ, φ x - ψ x = k * Real.pi := by
  obtain ⟨hφ_cd, hφ_im⟩ := (isDeBrangesPhase_def E φ).mp hφ
  obtain ⟨hψ_cd, hψ_im⟩ := (isDeBrangesPhase_def E ψ).mp hψ
  exact continuous_phase_sub_eq_const_mul_pi h₀ hφ_cd.continuous hφ_im hψ_cd.continuous hψ_im

/-- Every de Branges phase function of a nowhere-real-vanishing entire function is `C^∞`. -/
theorem IsDeBrangesPhase.contDiff {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    (h₀ : ∀ x : ℝ, E (x : ℂ) ≠ 0) {φ : ℝ → ℝ} (hφ : IsDeBrangesPhase E φ) :
    ContDiff ℝ ⊤ φ := by
  obtain ⟨φ₀, hφ₀_cd, hφ₀_pos⟩ := exists_isPositiveDeBrangesPhase hE h₀
  obtain ⟨k, hk⟩ := hφ.exists_const_sub_eq_ofReal h₀ hφ₀_pos.isDeBrangesPhase
  have heq : φ = fun x ↦ φ₀ x + k * Real.pi := funext fun x ↦ by linarith [hk x]
  rw [heq]
  exact hφ₀_cd.add contDiff_const

/-- Every de Branges phase function of a nowhere-real-vanishing entire function is
differentiable. -/
theorem IsDeBrangesPhase.differentiable {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    (h₀ : ∀ x : ℝ, E (x : ℂ) ≠ 0) {φ : ℝ → ℝ} (hφ : IsDeBrangesPhase E φ) :
    Differentiable ℝ φ :=
  (hφ.contDiff hE h₀).differentiable (by simp)

/-- Exact derivative formula `φ'(x) = (A(x) B'(x) - A'(x) B(x)).re / ‖E(x)‖²` for a de Branges
phase function. -/
theorem IsDeBrangesPhase.deriv_eq {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    (h₀ : ∀ x : ℝ, E (x : ℂ) ≠ 0) {φ : ℝ → ℝ} (hφ : IsDeBrangesPhase E φ) (x : ℝ) :
    deriv φ x =
      (deBrangesA E (x : ℂ) * deriv (deBrangesB E) (x : ℂ) -
        deriv (deBrangesA E) (x : ℂ) * deBrangesB E (x : ℂ)).re / ‖E (x : ℂ)‖ ^ 2 := by
  have h := Complex.IsDeBrangesPhase.deriv_eq hE h₀ hφ x
  rwa [← Complex.ofReal_pow, Complex.div_ofReal_re] at h

/-- Strict positivity of the phase derivative `deriv φ x > 0` for any Hermite–Biehler function
without real zeros. -/
theorem IsDeBrangesPhase.deriv_pos {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (h₀ : ∀ x : ℝ, E (x : ℂ) ≠ 0) {φ : ℝ → ℝ} (hφ : IsDeBrangesPhase E φ) (x : ℝ) :
    0 < deriv φ x :=
  Complex.IsDeBrangesPhase.deriv_pos hE h₀ hφ x

/-- Every de Branges phase function of a Hermite–Biehler function without real zeros is strictly
increasing on `ℝ`. -/
theorem IsDeBrangesPhase.strictMono {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (h₀ : ∀ x : ℝ, E (x : ℂ) ≠ 0) {φ : ℝ → ℝ} (hφ : IsDeBrangesPhase E φ) : StrictMono φ :=
  Complex.IsDeBrangesPhase.strictMono hE h₀ hφ

/-- Consecutive-zero `π`-spacing: if `x₁ < x₂` are consecutive real zeros of `deBrangesA E`, then
`φ x₂ - φ x₁ = Real.pi`. -/
theorem IsDeBrangesPhase.sub_eq_pi_of_consecutive_zeros {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (h₀ : ∀ x : ℝ, E (x : ℂ) ≠ 0) {φ : ℝ → ℝ} (hφ : IsDeBrangesPhase E φ)
    {x₁ x₂ : ℝ} (hx : x₁ < x₂) (hz₁ : deBrangesA E (x₁ : ℂ) = 0)
    (hz₂ : deBrangesA E (x₂ : ℂ) = 0)
    (hcons : ∀ x ∈ Ioo x₁ x₂, deBrangesA E (x : ℂ) ≠ 0) :
    φ x₂ - φ x₁ = Real.pi :=
  Complex.IsDeBrangesPhase.sub_eq_pi_of_consecutive_zeros hE h₀ hφ hx hz₁ hz₂ hcons

/-- Interlacing theorem: between any two real zeros of `deBrangesA E`, `deBrangesB E` has at
least one real zero (provided `E` has no zeros on `ℝ`). -/
theorem exists_zero_deBrangesB_between_zeros_deBrangesA {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (h₀ : ∀ x : ℝ, E (x : ℂ) ≠ 0) {x₁ x₂ : ℝ} (hx : x₁ < x₂)
    (hz₁ : deBrangesA E (x₁ : ℂ) = 0) (hz₂ : deBrangesA E (x₂ : ℂ) = 0) :
    ∃ y ∈ Ioo x₁ x₂, deBrangesB E (y : ℂ) = 0 := by
  obtain ⟨φ₀, _, hφ₀_pos⟩ := exists_isPositiveDeBrangesPhase hE.differentiable h₀
  have hAB : ∀ x : ℝ, (E (x : ℂ)).re = ‖E (x : ℂ)‖ * Real.cos (φ₀ x) ∧
      -(E (x : ℂ)).im = ‖E (x : ℂ)‖ * Real.sin (φ₀ x) := fun x ↦ by
    have hprod := hφ₀_pos.2 x
    have hre := congrArg Complex.re hprod
    have him := congrArg Complex.im hprod
    have hre' : (E (x : ℂ)).re * Real.cos (φ₀ x) - (E (x : ℂ)).im * Real.sin (φ₀ x) =
        ‖E (x : ℂ)‖ := by
      simpa [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using hre
    have him' : (E (x : ℂ)).re * Real.sin (φ₀ x) + (E (x : ℂ)).im * Real.cos (φ₀ x) = 0 := by
      simpa [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using him
    have hsc := Real.sin_sq_add_cos_sq (φ₀ x)
    constructor
    · linear_combination Real.cos (φ₀ x) * hre' + Real.sin (φ₀ x) * him' - (E (x : ℂ)).re * hsc
    · linear_combination Real.sin (φ₀ x) * hre' - Real.cos (φ₀ x) * him' + (E (x : ℂ)).im * hsc
  have hcos1 : Real.cos (φ₀ x₁) = 0 := by
    have hre0 : (E (x₁ : ℂ)).re = 0 := by
      have := congrArg Complex.re hz₁
      simpa [deBrangesA_ofReal] using this
    have h := (hAB x₁).1
    rw [hre0] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (norm_ne_zero_iff.mpr (h₀ x₁))
  have hcos2 : Real.cos (φ₀ x₂) = 0 := by
    have hre0 : (E (x₂ : ℂ)).re = 0 := by
      have := congrArg Complex.re hz₂
      simpa [deBrangesA_ofReal] using this
    have h := (hAB x₂).1
    rw [hre0] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (norm_ne_zero_iff.mpr (h₀ x₂))
  obtain ⟨k₁, hk₁⟩ := Real.cos_eq_zero_iff.mp hcos1
  obtain ⟨k₂, hk₂⟩ := Real.cos_eq_zero_iff.mp hcos2
  have hmono := hφ₀_pos.isDeBrangesPhase.strictMono hE h₀
  have hlt_φ : φ₀ x₁ < φ₀ x₂ := hmono hx
  have hk_lt : k₁ < k₂ := by
    by_contra hle
    push Not at hle
    have hle' : (k₂ : ℝ) ≤ k₁ := by exact_mod_cast hle
    nlinarith [Real.pi_pos]
  have hmid1 : φ₀ x₁ < (k₁ + 1 : ℤ) * Real.pi := by
    rw [hk₁]; push_cast; nlinarith [Real.pi_pos]
  have hmid2 : (k₁ + 1 : ℤ) * Real.pi < φ₀ x₂ := by
    rw [hk₂]
    have : (k₁ + 1 : ℝ) ≤ k₂ := by exact_mod_cast (by omega : k₁ + 1 ≤ k₂)
    push_cast; nlinarith [Real.pi_pos]
  obtain ⟨y, hy_mem, hy_val⟩ :=
    intermediate_value_Ioo hx.le hφ₀_pos.1.continuous.continuousOn ⟨hmid1, hmid2⟩
  refine ⟨y, hy_mem, ?_⟩
  have hsin_y : Real.sin (φ₀ y) = 0 := by
    rw [hy_val]
    exact Real.sin_eq_zero_iff.mpr ⟨k₁ + 1, rfl⟩
  rw [deBrangesB_ofReal, (hAB y).2, hsin_y, mul_zero, Complex.ofReal_zero]

end PhaseFunction

/-! ### 4. Concrete Hermite–Biehler and Phase Witnesses -/

section Witnesses

/-- For `a > 0`, `z ↦ exp (-i a z)` is a Hermite–Biehler entire function. -/
theorem isHermiteBiehler_exp_neg_I_mul {a : ℝ} (ha : 0 < a) :
    IsHermiteBiehler (fun z : ℂ ↦ Complex.exp (-Complex.I * (a : ℂ) * z)) := by
  refine (isHermiteBiehler_def _).mpr ⟨(differentiable_id.const_mul _).cexp, fun z hz ↦ ?_⟩
  have hn1 : ‖Complex.exp (-Complex.I * (a : ℂ) * starRingEnd ℂ z)‖ =
      Real.exp (-a * z.im) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  have hn2 : ‖Complex.exp (-Complex.I * (a : ℂ) * z)‖ = Real.exp (a * z.im) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re]
  rw [hn1, hn2, Real.exp_lt_exp]
  nlinarith

/-- Sharpness witness: for `a > 0`, `z ↦ exp (i a z)` is not Hermite–Biehler. -/
theorem not_isHermiteBiehler_exp_I_mul {a : ℝ} (ha : 0 < a) :
    ¬ IsHermiteBiehler (fun z : ℂ ↦ Complex.exp (Complex.I * (a : ℂ) * z)) := by
  rw [isHermiteBiehler_def]
  rintro ⟨_, h⟩
  have hI := h Complex.I (by simp)
  have h1 : ‖Complex.exp (Complex.I * (a : ℂ) * starRingEnd ℂ Complex.I)‖ = Real.exp a := by
    rw [Complex.conj_I, Complex.norm_exp]
    simp [Complex.mul_re]
  have h2 : ‖Complex.exp (Complex.I * (a : ℂ) * Complex.I)‖ = Real.exp (-a) := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  rw [h1, h2, Real.exp_lt_exp] at hI
  linarith

/-- For any `a : ℝ`, `x ↦ a * x` is a positive de Branges phase function of `z ↦ exp (-i a z)`. -/
theorem isPositiveDeBrangesPhase_exp_neg_I_mul (a : ℝ) :
    IsPositiveDeBrangesPhase (fun z : ℂ ↦ Complex.exp (-Complex.I * (a : ℂ) * z))
      (fun x : ℝ ↦ a * x) := by
  refine ⟨contDiff_const.mul contDiff_id, fun x ↦ ?_⟩
  have hnorm : ‖Complex.exp (-Complex.I * (a : ℂ) * (x : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  rw [hnorm, Complex.ofReal_one, ← Complex.exp_add]
  have hsum : -Complex.I * (a : ℂ) * (x : ℂ) + Complex.I * ((a * x : ℝ) : ℂ) = 0 := by
    push_cast; ring
  rw [hsum, Complex.exp_zero]

end Witnesses

end PaperLib.DeBranges
