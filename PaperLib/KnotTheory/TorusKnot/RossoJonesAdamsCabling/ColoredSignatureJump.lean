module

public import PaperLib.KnotTheory.TorusKnot.RossoJonesAdamsCabling.BidiagDiagonalization
public import PaperLib.KnotTheory.TorusSkein.ColoredJones
public import PaperLib.KnotTheory.TristramLevine.Jump
public import PaperLib.RepresentationTheory.RepresentationRing.PreLambdaRing

import PaperLib.KnotTheory.TristramLevine.Basic
import PaperLib.KnotTheory.TristramLevine.Nullity
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Basic.Real.Sign
import Mathlib.Order.Filter.Finite
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Analysis.Complex.Circle
import TauCeti.Analysis.Matrix.HermitianSignature.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
import TauCeti.KnotTheory.Signature
import TauCeti.KnotTheory.TristramLevine.Basic
import TauCeti.KnotTheory.TristramLevine.Continuity
import TauCeti.RingTheory.Polynomial.Chebyshev.Divisibility

/-!
# Torus Knot Tristram–Levine Signature Jumps and Rosso–Jones Adams Cabling

Building on the bidiagonal Seifert matrix diagonalization in
`PaperLib.KnotTheory.TorusKnot.RossoJonesAdamsCabling.BidiagDiagonalization`, this module
formalizes three classical packages of invariants for $(p, q)$ torus knots under standard Lean
axioms:

1. **Brieskorn–Hirzebruch–Gordon–Litherland signature, nullity, and jump classification**:
   `tristramLevineSignature_torusSeifertMatrix_exp`,
   `signature_torusSeifertMatrix_eq_lattice_count`,
   `tristramLevineNullity_torusSeifertMatrix_at_root`,
   `tristramLevineNullity_torusSeifertMatrix_of_ne`,
   `tristramLevineJump_torusSeifertMatrix_at_root`, and
   `torusKnot_litherlandBrieskorn_signatureSum`.
2. **Rosso–Jones Adams-operator cabling and Jones polynomial formula**:
   `adamsLaurent`, `laurentPreLambdaRing`, `laurentIsAdamsLambdaRing`, `sl2Char`,
   `adamsLaurent_sl2Char_chebyshev_S`, `torusJonesLaurent`, and
   `rossoJones_chebyshevAdams_torusJonesFormula`.
3. **Concrete $(3, 5)$ verification**: private verification of the genus, Alexander polynomial,
   signature, Seifert unimodularity, and $2$-colored Jones polynomial for the $(3, 5)$ torus knot.
-/

public section

namespace PaperLib.KnotTheory.CrowellBlochRossoJones

open Matrix Polynomial LaurentPolynomial
open scoped BigOperators ComplexConjugate Kronecker Topology

/-! ### 1. Brieskorn–Hirzebruch–Gordon–Litherland Signature, Nullity, and Jumps -/

private lemma circle_exp_eq_exp_iff (x y : ℝ) :
    Circle.exp x = Circle.exp y ↔ ∃ k : ℤ, x - y = 2 * k * Real.pi := by
  have hcoe : Circle.exp x = Circle.exp y ↔ (Circle.exp x : ℂ) = (Circle.exp y : ℂ) :=
    ⟨congrArg (fun ω : Circle ↦ (ω : ℂ)), Subtype.ext⟩
  rw [hcoe, Circle.coe_exp, Circle.coe_exp]
  have h1 : Complex.exp ((x : ℂ) * Complex.I) = Complex.exp ((y : ℂ) * Complex.I) ↔
      Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
  rw [h1, Complex.exp_eq_one_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  · have := mul_right_cancel₀ Complex.I_ne_zero (by push_cast at hk ⊢; linear_combination hk :
      ((x - y : ℝ) : ℂ) * Complex.I = ((2 * k * Real.pi : ℝ) : ℂ) * Complex.I)
    exact Complex.ofReal_inj.mp this
  · rw [hk]; push_cast; ring

private lemma circle_exp_eq_one_iff (x : ℝ) : Circle.exp x = 1 ↔ Real.sin (x / 2) = 0 := by
  rw [← Circle.exp_zero, circle_exp_eq_exp_iff, Real.sin_eq_zero_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩⟩

private lemma circle_surj_exp (ω : Circle) : ∃ θ : ℝ, Circle.exp θ = ω :=
  ⟨Complex.arg (ω : ℂ), Subtype.ext (by
    rw [Circle.coe_exp]
    simpa [mul_comm Complex.I] using Complex.norm_mul_exp_arg_mul_I (ω : ℂ))⟩

private lemma torusAngle_props {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (a : Fin (p - 1)) (b : Fin (q - 1)) :
    let s : ℝ := ((a.1 + 1 : ℕ) : ℝ) / p + ((b.1 + 1 : ℕ) : ℝ) / q
    0 < s ∧ s < 2 ∧ s ≠ 1 / 2 ∧ s ≠ 1 ∧ s ≠ 3 / 2 := by
  intro s
  have hp0 : (0 : ℝ) < p := by positivity
  have hq0 : (0 : ℝ) < q := by positivity
  have ha_lt : ((a.1 + 1 : ℕ) : ℝ) < p := by exact_mod_cast (by have := a.isLt; omega : a.1 + 1 < p)
  have hb_lt : ((b.1 + 1 : ℕ) : ℝ) < q := by exact_mod_cast (by have := b.isLt; omega : b.1 + 1 < q)
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hs2 : s < 2 := by
    dsimp [s]
    linarith [(div_lt_one hp0).mpr ha_lt, (div_lt_one hq0).mpr hb_lt]
  have hcopZ : IsCoprime (p : ℤ) (q : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)
  have hne1 : s ≠ 1 := fun h ↦ by
    have hZ : ((a.1 + 1 : ℕ) : ℤ) * q + ((b.1 + 1 : ℕ) : ℤ) * p = p * q :=
      Int.cast_injective (α := ℝ) (by
        dsimp [s] at h; field_simp [hp0.ne', hq0.ne'] at h; push_cast at h ⊢; linarith)
    have hdvd : (p : ℤ) ∣ ((a.1 + 1 : ℕ) : ℤ) :=
      hcopZ.dvd_of_dvd_mul_right ⟨(q : ℤ) - ((b.1 + 1 : ℕ) : ℤ), by linarith⟩
    obtain ⟨t, ht⟩ := hdvd
    have ha_pos : (0 : ℤ) < ((a.1 + 1 : ℕ) : ℤ) := by omega
    have ha_up : ((a.1 + 1 : ℕ) : ℤ) < p := by
      exact_mod_cast (by have := a.isLt; omega : a.1 + 1 < p)
    by_cases ht1 : 1 ≤ t
    · nlinarith
    · nlinarith [show t ≤ 0 by omega]
  have hne_half (k : ℤ) (hk : k = 1 ∨ k = 3) : s ≠ (k : ℝ) / 2 := fun h ↦ by
    have hZ : 2 * (((a.1 + 1 : ℕ) : ℤ) * q + ((b.1 + 1 : ℕ) : ℤ) * p) = k * (p * q) :=
      Int.cast_injective (α := ℝ) (by
        dsimp [s] at h; field_simp [hp0.ne', hq0.ne'] at h; push_cast at h ⊢; linarith)
    have hdvd : (p : ℤ) ∣ (2 * ((a.1 + 1 : ℕ) : ℤ)) :=
      hcopZ.dvd_of_dvd_mul_right ⟨k * (q : ℤ) - 2 * ((b.1 + 1 : ℕ) : ℤ), by linarith⟩
    obtain ⟨t, ht⟩ := hdvd
    have ha_pos : (0 : ℤ) < 2 * ((a.1 + 1 : ℕ) : ℤ) := by omega
    have ha_up : 2 * ((a.1 + 1 : ℕ) : ℤ) < 2 * p := by have := a.isLt; omega
    have ht1 : t = 1 := by nlinarith
    rw [ht1, mul_one] at ht
    have hbZ : 2 * ((b.1 + 1 : ℕ) : ℤ) = (k - 1) * q :=
      mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) (by linear_combination hZ - (q : ℤ) * ht)
    have := b.isLt
    rcases hk with rfl | rfl <;> omega
  exact ⟨hs0, hs2, by simpa using hne_half 1 (Or.inl rfl), hne1,
    by simpa using hne_half 3 (Or.inr rfl)⟩

private lemma circle_exp_torusAngle_inj {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) :
    Function.Injective (fun ab : Fin (p - 1) × Fin (q - 1) ↦
      Circle.exp (2 * Real.pi * (((ab.1.1 + 1 : ℕ) : ℝ) / p + ((ab.2.1 + 1 : ℕ) : ℝ) / q))) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  obtain ⟨k, hk⟩ := (circle_exp_eq_exp_iff _ _).mp h
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff : 2 * Real.pi * ((((a₁.1 : ℤ) - a₂.1 : ℤ) : ℝ) / p +
      (((b₁.1 : ℤ) - b₂.1 : ℤ) : ℝ) / q) = 2 * Real.pi * k := by
    calc 2 * Real.pi * ((((a₁.1 : ℤ) - a₂.1 : ℤ) : ℝ) / p +
            (((b₁.1 : ℤ) - b₂.1 : ℤ) : ℝ) / q)
        = 2 * Real.pi * (((a₁.1 + 1 : ℕ) : ℝ) / p + ((b₁.1 + 1 : ℕ) : ℝ) / q) -
            2 * Real.pi * (((a₂.1 + 1 : ℕ) : ℝ) / p + ((b₂.1 + 1 : ℕ) : ℝ) / q) := by
          push_cast; ring
      _ = 2 * Real.pi * k := by rw [hk]; ring
  have hdiv : (((a₁.1 : ℤ) - a₂.1 : ℤ) : ℝ) / p + (((b₁.1 : ℤ) - b₂.1 : ℤ) : ℝ) / q = k :=
    mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hdiff
  have hZ : ((a₁.1 : ℤ) - a₂.1) * q + ((b₁.1 : ℤ) - b₂.1) * p = k * (p * q) :=
    Int.cast_injective (α := ℝ) (by
      calc ((((a₁.1 : ℤ) - a₂.1) * q + ((b₁.1 : ℤ) - b₂.1) * p : ℤ) : ℝ)
          = ((((a₁.1 : ℤ) - a₂.1 : ℤ) : ℝ) / p +
              (((b₁.1 : ℤ) - b₂.1 : ℤ) : ℝ) / q) * (p * q) := by
            push_cast; field_simp [hp0, hq0]
        _ = ((k * (p * q) : ℤ) : ℝ) := by rw [hdiv]; push_cast; ring)
  have hcopZ : IsCoprime (p : ℤ) (q : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)
  obtain ⟨t, ht⟩ := (hcopZ.dvd_of_dvd_mul_right ⟨k * q - (b₁.1 - b₂.1), by linarith⟩ :
    (p : ℤ) ∣ ((a₁.1 : ℤ) - a₂.1))
  have ha1 : (a₁.1 : ℤ) < p := by have := a₁.isLt; omega
  have ha2 : (a₂.1 : ℤ) < p := by have := a₂.isLt; omega
  have ht0 : t = 0 := by nlinarith
  rw [ht0, mul_zero] at ht
  have ha : a₁ = a₂ := Fin.ext (by omega)
  subst ha
  obtain ⟨s, hs⟩ := (⟨k, mul_right_cancel₀ (by omega : (p : ℤ) ≠ 0) (by linarith)⟩ :
    (q : ℤ) ∣ ((b₁.1 : ℤ) - b₂.1))
  have hb1 : (b₁.1 : ℤ) < q := by have := b₁.isLt; omega
  have hb2 : (b₂.1 : ℤ) < q := by have := b₂.isLt; omega
  have hs0 : s = 0 := by nlinarith
  rw [hs0, mul_zero] at hs
  have hb : b₁ = b₂ := Fin.ext (by omega)
  exact Prod.ext rfl hb

private lemma tristramLevineNullity_torusSeifertMatrix_exp_eq_card (p q : ℕ) (θ : ℝ) :
    TauCeti.KnotTheory.tristramLevineNullity
        ((torusSeifertMatrix p q).map ((↑) : ℤ → ℝ)) (Circle.exp θ) =
      (Finset.filter (fun ab : Fin (p - 1) × Fin (q - 1) ↦
        (p : ℝ) * q * Real.sin (Real.pi * ((ab.1.1 + 1 : ℕ) : ℝ) / p) *
          Real.sin (Real.pi * ((ab.2.1 + 1 : ℕ) : ℝ) / q) * Real.sin (θ / 2) *
          Real.sin (θ / 2 - Real.pi * (((ab.1.1 + 1 : ℕ) : ℝ) / p +
            ((ab.2.1 + 1 : ℕ) : ℝ) / q)) = 0) Finset.univ).card := by
  classical
  have hP_ne := det_kronecker_bidiagEigenvectorMatrix_ne_zero p q
  have hPconj_ne : (bidiagEigenvectorMatrix p ⊗ₖ bidiagEigenvectorMatrix q)ᴴ.det ≠ 0 := by
    simpa [Matrix.det_conjTranspose] using hP_ne
  rw [TauCeti.KnotTheory.tristramLevineNullity_def,
    ← Matrix.nullity_congr hPconj_ne.isUnit hP_ne.isUnit,
    conjTranspose_kronecker_mul_tristramLevineForm_torusSeifertMatrix,
    Matrix.diagonal_map (f := ((↑) : ℝ → ℂ)) rfl, Matrix.nullity_diagonal]
  simp only [Complex.ofReal_eq_zero]

private lemma torus_diag_prefactor_ne_zero {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (a : Fin (p - 1)) (b : Fin (q - 1)) {θ : ℝ} (hsin_θ : Real.sin (θ / 2) ≠ 0) :
    (p : ℝ) * q * Real.sin (Real.pi * ((a.1 + 1 : ℕ) : ℝ) / p) *
      Real.sin (Real.pi * ((b.1 + 1 : ℕ) : ℝ) / q) * Real.sin (θ / 2) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) (by positivity))
    (sin_rootAngle_pos a).ne') (sin_rootAngle_pos b).ne') hsin_θ

/-- Brieskorn–Hirzebruch–Gordon–Litherland trigonometric signature formula for the `(p, q)` torus
knot Seifert matrix at `ω = Circle.exp θ`. -/
theorem tristramLevineSignature_torusSeifertMatrix_exp (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (θ : ℝ) :
    TauCeti.KnotTheory.tristramLevineSignature
        ((torusSeifertMatrix p q).map ((↑) : ℤ → ℝ)) (Circle.exp θ) =
      ∑ a : Fin (p - 1), ∑ b : Fin (q - 1),
        (SignType.sign (Real.sin (θ / 2) *
          Real.sin (θ / 2 - Real.pi * (((a.1 + 1 : ℝ) / p) + ((b.1 + 1 : ℝ) / q)))) : ℤ) := by
  have hPconj_unit : IsUnit (bidiagEigenvectorMatrix p ⊗ₖ bidiagEigenvectorMatrix q)ᴴ.det :=
    (by simpa [Matrix.det_conjTranspose] using
      det_kronecker_bidiagEigenvectorMatrix_ne_zero p q :
        (bidiagEigenvectorMatrix p ⊗ₖ bidiagEigenvectorMatrix q)ᴴ.det ≠ 0).isUnit
  have hsig := (TauCeti.KnotTheory.isHermitian_tristramLevineForm
      ((torusSeifertMatrix p q).map ((↑) : ℤ → ℝ)) (Circle.exp θ)).signature_eq_of_congr_diagonal
      hPconj_unit (by
        rw [Matrix.conjTranspose_conjTranspose,
          conjTranspose_kronecker_mul_tristramLevineForm_torusSeifertMatrix]
        rfl)
  rw [TauCeti.KnotTheory.tristramLevineSignature_def, hsig, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hsin_a := sin_rootAngle_pos a
  have hsin_b := sin_rootAngle_pos b
  set c : ℝ := (p : ℝ) * q * Real.sin (Real.pi * ((a.1 + 1 : ℕ) : ℝ) / p) *
      Real.sin (Real.pi * ((b.1 + 1 : ℕ) : ℝ) / q)
  have hc : 0 < c := by positivity
  set s : ℝ := Real.sin (θ / 2) *
      Real.sin (θ / 2 - Real.pi * (((a.1 + 1 : ℝ) / p) + ((b.1 + 1 : ℝ) / q)))
  have hprod_eq :
      (p : ℝ) * q * Real.sin (Real.pi * ((a.1 + 1 : ℕ) : ℝ) / p) *
        Real.sin (Real.pi * ((b.1 + 1 : ℕ) : ℝ) / q) * Real.sin (θ / 2) *
        Real.sin (θ / 2 - Real.pi * (((a.1 + 1 : ℕ) : ℝ) / p + ((b.1 + 1 : ℕ) : ℝ) / q)) =
      c * s := by
    dsimp [c, s]; push_cast; ring
  rw [hprod_eq]
  rcases lt_trichotomy s 0 with hs | hs | hs
  · have hcs : c * s < 0 := mul_neg_of_pos_of_neg hc hs
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hcs.le)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hcs h), _root_.sign_neg hs]; rfl
  · rw [hs]; simp
  · have hcs : 0 < c * s := mul_pos hc hs
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcs h), _root_.sign_pos hs]; rfl

/-- Exact Tristram–Levine nullity at Alexander roots of `torusSeifertMatrix p q`. -/
theorem tristramLevineNullity_torusSeifertMatrix_at_root {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) (a₀ : Fin (p - 1)) (b₀ : Fin (q - 1)) :
    TauCeti.KnotTheory.tristramLevineNullity
        ((torusSeifertMatrix p q).map ((↑) : ℤ → ℝ))
        (Circle.exp (2 * Real.pi * (((a₀.1 + 1 : ℝ) / p) + ((b₀.1 + 1 : ℝ) / q)))) = 1 := by
  classical
  let θ : ℝ := 2 * Real.pi * (((a₀.1 + 1 : ℝ) / p) + ((b₀.1 + 1 : ℝ) / q))
  rw [tristramLevineNullity_torusSeifertMatrix_exp_eq_card]
  have hθ_ne1 : Circle.exp θ ≠ 1 := fun h ↦ by
    have hsin0 := (circle_exp_eq_one_iff θ).mp h
    have hmul : θ / 2 = Real.pi * (((a₀.1 + 1 : ℕ) : ℝ) / p + ((b₀.1 + 1 : ℕ) : ℝ) / q) := by
      dsimp [θ]; push_cast; ring
    obtain ⟨hs0, hs2, _, hne1, _⟩ := torusAngle_props hp hq hcop a₀ b₀
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
    rw [hmul] at hk
    have hk' : ((a₀.1 + 1 : ℕ) : ℝ) / p + ((b₀.1 + 1 : ℕ) : ℝ) / q = k :=
      mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    have hk1 : k = 1 := by
      have h1 : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < k)
      have h2 : k < (2 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 2)
      omega
    exact hne1 (hk'.trans (by simp [hk1]))
  have hsin_θ : Real.sin (θ / 2) ≠ 0 := fun h ↦ hθ_ne1 ((circle_exp_eq_one_iff θ).mpr h)
  have hfilter : Finset.filter (fun ab : Fin (p - 1) × Fin (q - 1) ↦
      (p : ℝ) * q * Real.sin (Real.pi * ((ab.1.1 + 1 : ℕ) : ℝ) / p) *
        Real.sin (Real.pi * ((ab.2.1 + 1 : ℕ) : ℝ) / q) * Real.sin (θ / 2) *
        Real.sin (θ / 2 - Real.pi * (((ab.1.1 + 1 : ℕ) : ℝ) / p +
          ((ab.2.1 + 1 : ℕ) : ℝ) / q)) = 0) Finset.univ = {(a₀, b₀)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [mul_eq_zero, or_iff_right (torus_diag_prefactor_ne_zero hp hq a b hsin_θ),
      Real.sin_eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩
      have hce : Circle.exp (2 * Real.pi * (((a.1 + 1 : ℕ) : ℝ) / p + ((b.1 + 1 : ℕ) : ℝ) / q)) =
          Circle.exp (2 * Real.pi * (((a₀.1 + 1 : ℕ) : ℝ) / p + ((b₀.1 + 1 : ℕ) : ℝ) / q)) :=
        (circle_exp_eq_exp_iff _ _).mpr ⟨-k, by dsimp [θ] at hk; push_cast at hk ⊢; linarith⟩
      exact circle_exp_torusAngle_inj hp hq hcop hce
    · rintro h; cases h; refine ⟨0, ?_⟩; dsimp [θ]; push_cast; ring
  rw [hfilter, Finset.card_singleton]

/-- Off `1` and all Alexander roots, the Tristram–Levine nullity vanishes. -/
theorem tristramLevineNullity_torusSeifertMatrix_of_ne {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {ω : Circle} (h1 : ω ≠ 1)
    (hroot : ∀ a : Fin (p - 1), ∀ b : Fin (q - 1),
      ω ≠ Circle.exp (2 * Real.pi * (((a.1 + 1 : ℝ) / p) + ((b.1 + 1 : ℝ) / q)))) :
    TauCeti.KnotTheory.tristramLevineNullity
      ((torusSeifertMatrix p q).map ((↑) : ℤ → ℝ)) ω = 0 := by
  classical
  obtain ⟨θ, rfl⟩ := circle_surj_exp ω
  rw [tristramLevineNullity_torusSeifertMatrix_exp_eq_card, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro ⟨a, b⟩ _ h0
  have hsin_θ : Real.sin (θ / 2) ≠ 0 := fun h ↦ h1 ((circle_exp_eq_one_iff θ).mpr h)
  have hsin0 : Real.sin (θ / 2 - Real.pi * (((a.1 + 1 : ℕ) : ℝ) / p +
      ((b.1 + 1 : ℕ) : ℝ) / q)) = 0 :=
    (mul_eq_zero.mp h0).resolve_left (torus_diag_prefactor_ne_zero hp hq a b hsin_θ)
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
  exact hroot a b ((circle_exp_eq_exp_iff _ _).mpr ⟨k, by push_cast at hk ⊢; linarith⟩)

/-- At `ω = -1` (`θ = π`), the torus knot signature equals the signed lattice-point excess
`-(#{1/2 < (a+1)/p + (b+1)/q < 3/2} - #{outside})`. -/
theorem signature_torusSeifertMatrix_eq_lattice_count {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) :
    TauCeti.KnotTheory.tristramLevineSignature ((torusSeifertMatrix p q).map ((↑) : ℤ → ℝ)) (-1) =
      -(((Finset.univ.filter fun ab : Fin (p - 1) × Fin (q - 1) ↦
          (1 / 2 : ℚ) < ((ab.1.1 + 1 : ℚ) / p) + ((ab.2.1 + 1 : ℚ) / q) ∧
            ((ab.1.1 + 1 : ℚ) / p) + ((ab.2.1 + 1 : ℚ) / q) < 3 / 2).card : ℤ) -
        ((Finset.univ.filter fun ab : Fin (p - 1) × Fin (q - 1) ↦
          ¬ ((1 / 2 : ℚ) < ((ab.1.1 + 1 : ℚ) / p) + ((ab.2.1 + 1 : ℚ) / q) ∧
            ((ab.1.1 + 1 : ℚ) / p) + ((ab.2.1 + 1 : ℚ) / q) < 3 / 2)).card : ℤ)) := by
  have hsig := tristramLevineSignature_torusSeifertMatrix_exp p q hp hq Real.pi
  have hpi : (Circle.exp Real.pi : ℂ) = -1 := by rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  rw [hpi] at hsig
  rw [hsig, ← Fintype.sum_prod_type (f := fun ab : Fin (p - 1) × Fin (q - 1) ↦
    (SignType.sign (Real.sin (Real.pi / 2) *
      Real.sin (Real.pi / 2 - Real.pi * (((ab.1.1 + 1 : ℝ) / p) + ((ab.2.1 + 1 : ℝ) / q)))) : ℤ))]
  have hterm (ab : Fin (p - 1) × Fin (q - 1)) :
      (SignType.sign (Real.sin (Real.pi / 2) *
          Real.sin (Real.pi / 2 - Real.pi * (((ab.1.1 + 1 : ℝ) / p) + ((ab.2.1 +
            1 : ℝ) / q)))) : ℤ) =
        if (1 / 2 : ℚ) < ((ab.1.1 + 1 : ℚ) / p) + ((ab.2.1 + 1 : ℚ) / q) ∧
            ((ab.1.1 + 1 : ℚ) / p) + ((ab.2.1 + 1 : ℚ) / q) < 3 / 2 then -1 else 1 := by
    rw [Real.sin_pi_div_two, one_mul]
    set sQ : ℚ := ((ab.1.1 + 1 : ℚ) / p) + ((ab.2.1 + 1 : ℚ) / q)
    set s : ℝ := ((ab.1.1 + 1 : ℝ) / p) + ((ab.2.1 + 1 : ℝ) / q)
    have hsQ_cast : (sQ : ℝ) = s := by dsimp [sQ, s]; push_cast; rfl
    have hmid_iff : ((1 / 2 : ℚ) < sQ ∧ sQ < 3 / 2) ↔ (1 / 2 < s ∧ s < 3 / 2) := by
      rw [← hsQ_cast, ← Rat.cast_lt (K := ℝ) (p := (1 / 2 : ℚ)) (q := sQ),
        ← Rat.cast_lt (K := ℝ) (p := sQ) (q := (3 / 2 : ℚ))]
      norm_num
    have hprops := torusAngle_props hp hq hcop ab.1 ab.2
    have hs_eq : ((ab.1.1 + 1 : ℕ) : ℝ) / p + ((ab.2.1 + 1 : ℕ) : ℝ) / q = s := by
      dsimp [s]; push_cast; rfl
    rw [hs_eq] at hprops
    obtain ⟨hs0, hs2, hne_half, _, hne_three⟩ := hprops
    by_cases hmidQ : (1 / 2 : ℚ) < sQ ∧ sQ < 3 / 2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmidQ h)]
      have hmid := hmid_iff.mp hmidQ
      have hneg : Real.sin (Real.pi / 2 - Real.pi * s) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos, hmid.2])
          (by nlinarith [Real.pi_pos, hmid.1])
      rw [_root_.sign_neg hneg]; rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmidQ)]
      have hmid : ¬ (1 / 2 < s ∧ s < 3 / 2) := fun h ↦ hmidQ (hmid_iff.mpr h)
      rcases lt_or_gt_of_ne hne_half with hlt | hgt
      · have hpos : 0 < Real.sin (Real.pi / 2 - Real.pi * s) :=
          Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
        rw [_root_.sign_pos hpos]; rfl
      · have hgt3 : 3 / 2 < s := lt_of_le_of_ne (not_lt.mp (fun h ↦ hmid ⟨hgt, h⟩)) hne_three.symm
        have hpos : 0 < Real.sin (Real.pi / 2 - Real.pi * s) := by
          have : Real.sin (Real.pi / 2 - Real.pi * s) =
            Real.sin (Real.pi / 2 - Real.pi * s + 2 * Real.pi) :=
            (Real.sin_add_two_pi _).symm
          rw [this]
          exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos])
            (by nlinarith [Real.pi_pos])
        rw [_root_.sign_pos hpos]; rfl
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one]
  ring

/-- Exact jump classification of `torusSeifertMatrix p q` at an Alexander root
`Circle.exp (2π s₀)`. -/
theorem tristramLevineJump_torusSeifertMatrix_at_root {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) (a₀ : Fin (p - 1)) (b₀ : Fin (q - 1)) :
    TauCeti.KnotTheory.tristramLevineJump
        ((torusSeifertMatrix p q).map ((↑) : ℤ → ℝ))
        (Circle.exp (2 * Real.pi * (((a₀.1 + 1 : ℝ) / p) + ((b₀.1 + 1 : ℝ) / q)))) =
      if ((a₀.1 + 1 : ℝ) / p) + ((b₀.1 + 1 : ℝ) / q) < 1 then 2 else -2 := by
  let s₀ : ℝ := ((a₀.1 + 1 : ℝ) / p) + ((b₀.1 + 1 : ℝ) / q)
  let θ₀ : ℝ := 2 * Real.pi * s₀
  let rest : Fin (p - 1) × Fin (q - 1) → ℝ → ℝ := fun ab t ↦
    Real.sin ((θ₀ + t) / 2) *
      Real.sin ((θ₀ + t) / 2 - Real.pi * (((ab.1.1 + 1 : ℝ) / p) + ((ab.2.1 + 1 : ℝ) / q)))
  have hθ0_half : θ₀ / 2 = Real.pi * s₀ := by dsimp [θ₀]; ring
  have hprops := torusAngle_props hp hq hcop a₀ b₀
  have hs0_eq : ((a₀.1 + 1 : ℕ) : ℝ) / p + ((b₀.1 + 1 : ℕ) : ℝ) / q = s₀ := by
    dsimp [s₀]; push_cast; rfl
  rw [hs0_eq] at hprops
  obtain ⟨hs0_pos, hs0_lt2, _, hs0_ne1, _⟩ := hprops
  have hsin_s0 : Real.sin (Real.pi * s₀) ≠ 0 := fun h ↦ by
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
    have hk' : s₀ = k := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    have hk1 : k = 1 := by
      have : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < k)
      have : k < (2 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 2)
      omega
    exact hs0_ne1 (hk'.trans (by simp [hk1]))
  have hrest_ev (ab : Fin (p - 1) × Fin (q - 1)) (hab : ab ≠ (a₀, b₀)) :
      ∀ᶠ t : ℝ in 𝓝 0, (SignType.sign (rest ab t) : ℤ) = (SignType.sign (rest ab 0) : ℤ) := by
    have hne0 : rest ab 0 ≠ 0 := fun h ↦ by
      rcases mul_eq_zero.mp h with h1 | h2
      · rw [add_zero, hθ0_half] at h1
        exact hsin_s0 h1
      · rw [add_zero] at h2
        obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h2
        have hce : Circle.exp (2 * Real.pi * (((ab.1.1 + 1 : ℕ) : ℝ) / p + ((ab.2.1 +
          1 : ℕ) : ℝ) / q)) =
            Circle.exp (2 * Real.pi * (((a₀.1 + 1 : ℕ) : ℝ) / p + ((b₀.1 + 1 : ℕ) : ℝ) / q)) :=
          (circle_exp_eq_exp_iff _ _).mpr ⟨-k, by dsimp [θ₀, s₀] at hk; push_cast at hk ⊢; linarith⟩
        exact hab (circle_exp_torusAngle_inj hp hq hcop hce)
    have hcont : ContinuousAt (rest ab) 0 := by fun_prop
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · filter_upwards [hcont.tendsto.eventually (Iio_mem_nhds hlt)] with t ht
      rw [_root_.sign_neg hlt, _root_.sign_neg ht]
    · filter_upwards [hcont.tendsto.eventually (Ioi_mem_nhds hgt)] with t ht
      rw [_root_.sign_pos hgt, _root_.sign_pos ht]
  have hAll_rest : ∀ᶠ t : ℝ in 𝓝 0,
      ∀ ab ∈ (Finset.univ : Finset (Fin (p - 1) × Fin (q - 1))).erase (a₀, b₀),
        (SignType.sign (rest ab t) : ℤ) = (SignType.sign (rest ab 0) : ℤ) :=
    (Filter.eventually_all_finset _).mpr fun ab hab ↦ hrest_ev ab (Finset.mem_erase.mp hab).1
  let C : ℤ := ∑ ab ∈ (Finset.univ : Finset (Fin (p - 1) × Fin (q - 1))).erase (a₀, b₀),
    (SignType.sign (rest ab 0) : ℤ)
  have hleft_sin : ∀ᶠ t : ℝ in 𝓝[<] 0, Real.sin (t / 2) < 0 := by
    have hmem : Set.Ioo (-Real.pi) 0 ∈ 𝓝[<] (0 : ℝ) := Ioo_mem_nhdsLT (by linarith [Real.pi_pos])
    filter_upwards [hmem] with t ⟨ht1, ht2⟩
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_pos]) (by linarith)
  have hright_sin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < Real.sin (t / 2) := by
    have hmem : Set.Ioo 0 Real.pi ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT Real.pi_pos
    filter_upwards [hmem] with t ⟨ht1, ht2⟩
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcenter_cont : ContinuousAt (fun t : ℝ ↦ Real.sin ((θ₀ + t) / 2)) 0 := by fun_prop
  have hsig_eq (t : ℝ) :
      TauCeti.KnotTheory.tristramLevineSignature ((torusSeifertMatrix p q).map ((↑) : ℤ → ℝ))
          (Circle.exp θ₀ * Circle.exp t : Circle) =
        (SignType.sign (rest (a₀, b₀) t) : ℤ) +
          ∑ ab ∈ (Finset.univ : Finset (Fin (p - 1) × Fin (q - 1))).erase (a₀, b₀),
            (SignType.sign (rest ab t) : ℤ) := by
    rw [← Circle.exp_add, tristramLevineSignature_torusSeifertMatrix_exp p q hp hq,
      ← Fintype.sum_prod_type (f := fun ab : Fin (p - 1) × Fin (q - 1) ↦
        (SignType.sign (rest ab t) : ℤ))]
    exact (Finset.add_sum_erase Finset.univ (fun ab ↦ (SignType.sign (rest ab t) : ℤ))
      (Finset.mem_univ (a₀, b₀))).symm
  have hr_eq (t : ℝ) : rest (a₀, b₀) t = Real.sin ((θ₀ + t) / 2) * Real.sin (t / 2) := by
    dsimp [rest, θ₀, s₀]; ring_nf
  rcases lt_or_gt_of_ne hs0_ne1 with hs_lt | hs_gt
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs_lt h)]
    have hpos0 : 0 < Real.sin ((θ₀ + 0) / 2) := by
      rw [add_zero, hθ0_half]
      exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs0_pos) (by nlinarith [Real.pi_pos])
    have hpos_ev : ∀ᶠ t : ℝ in 𝓝 0, 0 < Real.sin ((θ₀ + t) / 2) :=
      hcenter_cont.tendsto.eventually (Ioi_mem_nhds hpos0)
    have hL : ∀ᶠ t : ℝ in 𝓝[<] 0,
        TauCeti.KnotTheory.tristramLevineSignature ((torusSeifertMatrix p q).map ((↑) : ℤ → ℝ))
          ↑(Circle.exp θ₀ * Circle.exp t) = -1 + C := by
      filter_upwards [hAll_rest.filter_mono nhdsWithin_le_nhds,
        hpos_ev.filter_mono nhdsWithin_le_nhds, hleft_sin] with t hR hc hs
      rw [hsig_eq, hr_eq, _root_.sign_neg (mul_neg_of_pos_of_neg hc hs), Finset.sum_congr rfl hR]
      rfl
    have hR : ∀ᶠ t : ℝ in 𝓝[>] 0,
        TauCeti.KnotTheory.tristramLevineSignature ((torusSeifertMatrix p q).map ((↑) : ℤ → ℝ))
          ↑(Circle.exp θ₀ * Circle.exp t) = 1 + C := by
      filter_upwards [hAll_rest.filter_mono nhdsWithin_le_nhds,
        hpos_ev.filter_mono nhdsWithin_le_nhds, hright_sin] with t hR hc hs
      rw [hsig_eq, hr_eq, _root_.sign_pos (mul_pos hc hs), Finset.sum_congr rfl hR]
      rfl
    rw [TauCeti.KnotTheory.tristramLevineJump_eq_of_eventually hL hR]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hs_gt.le))]
    have hneg0 : Real.sin ((θ₀ + 0) / 2) < 0 := by
      rw [add_zero, hθ0_half, ← Real.sin_sub_two_pi]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
    have hneg_ev : ∀ᶠ t : ℝ in 𝓝 0, Real.sin ((θ₀ + t) / 2) < 0 :=
      hcenter_cont.tendsto.eventually (Iio_mem_nhds hneg0)
    have hL : ∀ᶠ t : ℝ in 𝓝[<] 0,
        TauCeti.KnotTheory.tristramLevineSignature ((torusSeifertMatrix p q).map ((↑) : ℤ → ℝ))
          ↑(Circle.exp θ₀ * Circle.exp t) = 1 + C := by
      filter_upwards [hAll_rest.filter_mono nhdsWithin_le_nhds,
        hneg_ev.filter_mono nhdsWithin_le_nhds, hleft_sin] with t hR hc hs
      rw [hsig_eq, hr_eq, _root_.sign_pos (mul_pos_of_neg_of_neg hc hs), Finset.sum_congr rfl hR]
      rfl
    have hR : ∀ᶠ t : ℝ in 𝓝[>] 0,
        TauCeti.KnotTheory.tristramLevineSignature ((torusSeifertMatrix p q).map ((↑) : ℤ → ℝ))
          ↑(Circle.exp θ₀ * Circle.exp t) = -1 + C := by
      filter_upwards [hAll_rest.filter_mono nhdsWithin_le_nhds,
        hneg_ev.filter_mono nhdsWithin_le_nhds, hright_sin] with t hR hc hs
      rw [hsig_eq, hr_eq, _root_.sign_neg (mul_neg_of_neg_of_pos hc hs), Finset.sum_congr rfl hR]
      rfl
    rw [TauCeti.KnotTheory.tristramLevineJump_eq_of_eventually hL hR]; ring

/-- Complete Brieskorn–Hirzebruch–Gordon–Litherland signature, lattice-point count, nullity, and
jump classification for `(p, q)` torus knots. -/
theorem torusKnot_litherlandBrieskorn_signatureSum {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) :
    (∀ θ : ℝ, TauCeti.KnotTheory.tristramLevineSignature
        ((torusSeifertMatrix p q).map ((↑) : ℤ → ℝ)) (Circle.exp θ) =
      ∑ a : Fin (p - 1), ∑ b : Fin (q - 1),
        (SignType.sign (Real.sin (θ / 2) *
          Real.sin (θ / 2 - Real.pi * (((a.1 + 1 : ℝ) / p) + ((b.1 + 1 : ℝ) / q)))) : ℤ)) ∧
    TauCeti.KnotTheory.tristramLevineSignature ((torusSeifertMatrix p q).map ((↑) : ℤ → ℝ)) (-1) =
      -(((Finset.univ.filter fun ab : Fin (p - 1) × Fin (q - 1) ↦
          (1 / 2 : ℚ) < ((ab.1.1 + 1 : ℚ) / p) + ((ab.2.1 + 1 : ℚ) / q) ∧
            ((ab.1.1 + 1 : ℚ) / p) + ((ab.2.1 + 1 : ℚ) / q) < 3 / 2).card : ℤ) -
        ((Finset.univ.filter fun ab : Fin (p - 1) × Fin (q - 1) ↦
          ¬ ((1 / 2 : ℚ) < ((ab.1.1 + 1 : ℚ) / p) + ((ab.2.1 + 1 : ℚ) / q) ∧
            ((ab.1.1 + 1 : ℚ) / p) + ((ab.2.1 + 1 : ℚ) / q) < 3 / 2)).card : ℤ)) ∧
    TauCeti.KnotTheory.tristramLevineNullity ((torusSeifertMatrix p q).map ((↑) : ℤ → ℝ)) 1 =
      (p - 1) * (q - 1) ∧
    (∀ a : Fin (p - 1), ∀ b : Fin (q - 1),
      TauCeti.KnotTheory.tristramLevineNullity ((torusSeifertMatrix p q).map ((↑) : ℤ → ℝ))
        (Circle.exp (2 * Real.pi * (((a.1 + 1 : ℝ) / p) + ((b.1 + 1 : ℝ) / q)))) = 1) ∧
    (∀ ω : Circle, ω ≠ 1 →
      (∀ a : Fin (p - 1), ∀ b : Fin (q - 1),
        ω ≠ Circle.exp (2 * Real.pi * (((a.1 + 1 : ℝ) / p) + ((b.1 + 1 : ℝ) / q)))) →
      TauCeti.KnotTheory.tristramLevineNullity ((torusSeifertMatrix p q).map ((↑) : ℤ → ℝ)) ω = 0) ∧
    (∀ a : Fin (p - 1), ∀ b : Fin (q - 1),
      TauCeti.KnotTheory.tristramLevineJump ((torusSeifertMatrix p q).map ((↑) : ℤ → ℝ))
        (Circle.exp (2 * Real.pi * (((a.1 + 1 : ℝ) / p) + ((b.1 + 1 : ℝ) / q)))) =
      if ((a.1 + 1 : ℝ) / p) + ((b.1 + 1 : ℝ) / q) < 1 then 2 else -2) ∧
    (∀ ω : Circle,
      (∀ a : Fin (p - 1), ∀ b : Fin (q - 1),
        ω ≠ Circle.exp (2 * Real.pi * (((a.1 + 1 : ℝ) / p) + ((b.1 + 1 : ℝ) / q)))) →
      TauCeti.KnotTheory.tristramLevineJump ((torusSeifertMatrix p q).map ((↑) : ℤ →
        ℝ)) ω = 0) := by
  refine ⟨fun θ ↦ tristramLevineSignature_torusSeifertMatrix_exp p q hp hq θ,
    signature_torusSeifertMatrix_eq_lattice_count hp hq hcop,
    by simp [TauCeti.KnotTheory.tristramLevineNullity_one],
    fun a b ↦ tristramLevineNullity_torusSeifertMatrix_at_root hp hq hcop a b,
    fun ω h1 hr ↦ tristramLevineNullity_torusSeifertMatrix_of_ne hp hq h1 hr,
    fun a b ↦ tristramLevineJump_torusSeifertMatrix_at_root hp hq hcop a b,
    fun ω hr ↦ ?_⟩
  by_cases h1 : ω = 1
  · subst h1; exact TauCeti.KnotTheory.tristramLevineJump_one _
  · have hnul := tristramLevineNullity_torusSeifertMatrix_of_ne hp hq h1 hr
    rw [TauCeti.KnotTheory.tristramLevineNullity_def,
      Matrix.nullity_eq_zero_iff_det_ne_zero] at hnul
    exact TauCeti.KnotTheory.tristramLevineJump_eq_zero_of_det_ne_zero hnul

/-! ### 2. Rosso–Jones Adams-Operator Colored Jones Cabling -/

/-- Canonical `m`-th Adams ring endomorphism on Laurent polynomials `R[T;T⁻¹]`, sending
`T k ↦ T (m * k)`. -/
@[expose] noncomputable def adamsLaurent {R : Type*} [CommRing R] (m : ℕ) :
    R[T;T⁻¹] →+* R[T;T⁻¹] :=
  (AddMonoidAlgebra.mapDomainAlgHom R R (AddMonoidHom.mulRight (m : ℤ))).toRingHom

/-- Definitional expansion of `adamsLaurent`. -/
theorem adamsLaurent_def {R : Type*} [CommRing R] (m : ℕ) :
    adamsLaurent (R := R) m =
      (AddMonoidAlgebra.mapDomainAlgHom R R (AddMonoidHom.mulRight (m : ℤ))).toRingHom := rfl

/-- Action of `adamsLaurent m` on a Laurent monomial `T k`. -/
@[simp, grind =]
theorem adamsLaurent_T {R : Type*} [CommRing R] (m : ℕ) (k : ℤ) :
    adamsLaurent m (T k : R[T;T⁻¹]) = T ((m : ℤ) * k) := by
  rw [adamsLaurent_def]
  exact (LaurentPolynomial.mapDomainAlgHom_mulRight_T (m : ℤ) k).trans (by rw [mul_comm])

/-- Action of `adamsLaurent m` on constants `LaurentPolynomial.C r`. -/
@[simp, grind =]
theorem adamsLaurent_C {R : Type*} [CommRing R] (m : ℕ) (r : R) :
    adamsLaurent m (LaurentPolynomial.C r : R[T;T⁻¹]) = LaurentPolynomial.C r :=
  AlgHom.commutes _ r

/-- Identity law `adamsLaurent 1 = RingHom.id _`. -/
@[simp, grind =]
theorem adamsLaurent_one {R : Type*} [CommRing R] :
    adamsLaurent (R := R) 1 = RingHom.id R[T;T⁻¹] := by
  ext1
  · ext r; simp
  · ext k; simp

/-- Composition law `(adamsLaurent m₁).comp (adamsLaurent m₂) = adamsLaurent (m₁ * m₂)`. -/
theorem adamsLaurent_comp {R : Type*} [CommRing R] (m₁ m₂ : ℕ) :
    (adamsLaurent (R := R) m₁).comp (adamsLaurent m₂) = adamsLaurent (m₁ * m₂) := by
  ext1
  · ext r; simp
  · ext k; simp

private noncomputable def monomialLambdaUnit (k : ℤ) : (PowerSeries ℤ[T;T⁻¹])ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (by
    simp : IsUnit (PowerSeries.constantCoeff
      (1 + PowerSeries.C (T k : ℤ[T;T⁻¹]) * PowerSeries.X)))).unit

private noncomputable def laurentLambdaSeries (p : ℤ[T;T⁻¹]) : PowerSeries ℤ[T;T⁻¹] :=
  (p.coeff.prod (fun k c ↦ monomialLambdaUnit k ^ c) : (PowerSeries ℤ[T;T⁻¹])ˣ)

private lemma laurentLambdaSeries_add (p q : ℤ[T;T⁻¹]) :
    laurentLambdaSeries (p + q) = laurentLambdaSeries p * laurentLambdaSeries q := by
  dsimp [laurentLambdaSeries]
  rw [Finsupp.prod_add_index' (fun k ↦ _root_.zpow_zero _) (fun k c₁ c₂ ↦ _root_.zpow_add _ _ _),
    Units.val_mul]

private lemma constantCoeff_laurentLambdaSeries (p : ℤ[T;T⁻¹]) :
    PowerSeries.constantCoeff (laurentLambdaSeries p) = 1 := by
  dsimp [laurentLambdaSeries]
  let φ : (PowerSeries ℤ[T;T⁻¹])ˣ →* (ℤ[T;T⁻¹])ˣ :=
    Units.map (PowerSeries.constantCoeff (R := ℤ[T;T⁻¹])).toMonoidHom
  have h1 (k : ℤ) : φ (monomialLambdaUnit k) = 1 := by
    ext; simp [φ, monomialLambdaUnit]
  have hφ := map_finsuppProd φ p.coeff (fun k c ↦ monomialLambdaUnit k ^ c)
  have hprod : p.coeff.prod (fun k c ↦ φ (monomialLambdaUnit k ^ c)) = 1 := by
    dsimp [Finsupp.prod]
    simp only [map_zpow, h1, _root_.one_zpow]
    exact Finset.prod_eq_one (fun _ _ ↦ rfl)
  exact congrArg Units.val (hφ.trans hprod)

private lemma coeff_one_laurentLambdaSeries_add (f g : ℤ[T;T⁻¹]) :
    PowerSeries.coeff 1 (laurentLambdaSeries (f + g)) =
      PowerSeries.coeff 1 (laurentLambdaSeries f) +
        PowerSeries.coeff 1 (laurentLambdaSeries g) := by
  rw [laurentLambdaSeries_add, PowerSeries.coeff_mul,
    show Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide, Finset.sum_pair (by decide)]
  dsimp only
  rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_laurentLambdaSeries,
    constantCoeff_laurentLambdaSeries, one_mul, mul_one, add_comm]

private lemma laurentLambdaSeries_T (k : ℤ) :
    laurentLambdaSeries (T k) = 1 + PowerSeries.C (T k : ℤ[T;T⁻¹]) * PowerSeries.X := by
  dsimp [laurentLambdaSeries, T]
  rw [Finsupp.prod_single_index (_root_.zpow_zero _), zpow_one]
  rfl

private lemma coeff_one_laurentLambdaSeries (p : ℤ[T;T⁻¹]) :
    PowerSeries.coeff 1 (laurentLambdaSeries p) = p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero =>
    dsimp [laurentLambdaSeries]; simp
  | add f g ihf ihg =>
    rw [coeff_one_laurentLambdaSeries_add, ihf, ihg]
  | single k a =>
    let F : ℤ[T;T⁻¹] →+ ℤ[T;T⁻¹] :=
      AddMonoidHom.mk' (fun x : ℤ[T;T⁻¹] ↦ PowerSeries.coeff 1 (laurentLambdaSeries x))
        coeff_one_laurentLambdaSeries_add
    have hT1 : F (T k) = T k := by
      change PowerSeries.coeff 1 (laurentLambdaSeries (T k)) = T k
      rw [laurentLambdaSeries_T]; simp
    have hsmul : LaurentPolynomial.C a * T k = a • T k := by rw [zsmul_eq_mul]; rfl
    rw [LaurentPolynomial.single_eq_C_mul_T, hsmul]
    exact (map_zsmul F a (T k)).trans (by rw [hT1])

/-- Toric `PreLambdaRing` structure on `ℤ[T;T⁻¹]` defined by `λ_t(T^k) = 1 + T^k t`. -/
@[instance_reducible] noncomputable def laurentPreLambdaRing : PreLambdaRing ℤ[T;T⁻¹] where
  lambda n p := PowerSeries.coeff n (laurentLambdaSeries p)
  lambda_zero p := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_laurentLambdaSeries]
  lambda_one p := coeff_one_laurentLambdaSeries p
  lambda_add n x y := by rw [laurentLambdaSeries_add, PowerSeries.coeff_mul]

/-- The positive Adams operations of `laurentPreLambdaRing` coincide with `adamsLaurent r`. -/
theorem adamsOp_laurentPreLambdaRing {r : ℕ} (hr : 1 ≤ r) (x : ℤ[T;T⁻¹]) :
    @PreLambdaRing.adamsOp ℤ[T;T⁻¹] _ laurentPreLambdaRing r x = adamsLaurent r x := by
  let _ : PreLambdaRing ℤ[T;T⁻¹] := laurentPreLambdaRing
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [PreLambdaRing.adamsOp_zero_right, map_zero]
  | add f g ihf ihg => rw [PreLambdaRing.adamsOp_add, map_add, ihf, ihg]
  | single k a =>
    have hT : PreLambdaRing.adamsOp r (T k : ℤ[T;T⁻¹]) = adamsLaurent r (T k) := by
      have hlam (n : ℕ) (hn : 2 ≤ n) : PreLambdaRing.lambda n (T k : ℤ[T;T⁻¹]) = 0 := by
        change PowerSeries.coeff n (laurentLambdaSeries (T k)) = 0
        rw [laurentLambdaSeries_T, map_add, PowerSeries.coeff_one,
          ite_eq_right_iff.mpr (by omega), zero_add,
          show (PowerSeries.X : PowerSeries ℤ[T;T⁻¹]) = PowerSeries.X ^ 1 from (pow_one _).symm,
          PowerSeries.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (by omega)]
      rw [PreLambdaRing.adamsOp_eq_pow_of_lambda_eq_zero hlam hr, adamsLaurent_T]
      induction r with
      | zero => omega
      | succ m ih =>
        rcases eq_or_ne m 0 with rfl | hm
        · simp
        · rw [pow_succ, ih (by omega), ← T_add]; congr 1; push_cast; ring
    have hsmul : LaurentPolynomial.C a * T k = a • T k := by rw [zsmul_eq_mul]; rfl
    rw [LaurentPolynomial.single_eq_C_mul_T, hsmul,
      ← PreLambdaRing.adamsAddHom_apply (R := ℤ[T;T⁻¹]), map_zsmul, map_zsmul,
      PreLambdaRing.adamsAddHom_apply, hT]

/-- `laurentPreLambdaRing` makes `ℤ[T;T⁻¹]` an Adams `λ`-ring. -/
theorem laurentIsAdamsLambdaRing :
    @IsAdamsLambdaRing ℤ[T;T⁻¹] _ laurentPreLambdaRing := by
  let _ : PreLambdaRing ℤ[T;T⁻¹] := laurentPreLambdaRing
  rw [isAdamsLambdaRing_iff]
  refine ⟨fun {n} hn ↦ ?_, fun {n} hn x y ↦ ?_, fun {m n} hm hn x ↦ ?_⟩
  · rw [adamsOp_laurentPreLambdaRing hn, map_one]
  · rw [adamsOp_laurentPreLambdaRing hn, adamsOp_laurentPreLambdaRing hn,
      adamsOp_laurentPreLambdaRing hn, map_mul]
  · rw [adamsOp_laurentPreLambdaRing hm, adamsOp_laurentPreLambdaRing hn,
      adamsOp_laurentPreLambdaRing (Nat.mul_pos hm hn)]
    exact congrArg (fun φ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] ↦ φ x) (adamsLaurent_comp m n)

/-- The `sl₂` character homomorphism `R[X] →+* R[T;T⁻¹]` sending `X ↦ T 1 + T (-1)`. -/
@[expose] noncomputable def sl2Char {R : Type*} [CommRing R] : R[X] →+* R[T;T⁻¹] :=
  (Polynomial.aeval (T 1 + T (-1) : R[T;T⁻¹])).toRingHom

/-- Definitional formula for `sl2Char`. -/
theorem sl2Char_def {R : Type*} [CommRing R] :
    sl2Char (R := R) = (Polynomial.aeval (T 1 + T (-1) : R[T;T⁻¹])).toRingHom := rfl

/-- Evaluation of `sl2Char` on `X`. -/
@[simp, grind =]
theorem sl2Char_X {R : Type*} [CommRing R] :
    sl2Char (Polynomial.X : R[X]) = T 1 + T (-1) :=
  Polynomial.aeval_X _

/-- Evaluation of `sl2Char` on constants `Polynomial.C r`. -/
@[simp, grind =]
theorem sl2Char_C {R : Type*} [CommRing R] (r : R) :
    sl2Char (Polynomial.C r : R[X]) = LaurentPolynomial.C r :=
  Polynomial.aeval_C _ r

private lemma T_pow_mul_eq_self_imp_zero {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m)
    {h : R[T;T⁻¹]} (hh : (T (m : ℤ) : R[T;T⁻¹]) * h = h) : h = 0 := by
  by_contra hne
  have hne' : h.coeff ≠ 0 := fun h0 ↦ hne (AddMonoidAlgebra.ext h0)
  let M : ℤ := h.coeff.support.max' (Finsupp.support_nonempty_iff.mpr hne')
  have hM : M ∈ h.coeff.support := Finset.max'_mem _ _
  have hM2 : M + m ∉ h.coeff.support := fun hm2 ↦ by
    have := Finset.le_max' _ _ hm2
    dsimp [M] at this; omega
  have hcoeff := congrArg (fun f : R[T;T⁻¹] ↦ f.coeff (M + m)) hh
  rw [LaurentPolynomial.coeff_T_mul, add_sub_cancel_right] at hcoeff
  have hz : h.coeff (M + m) = 0 := Finsupp.notMem_support_iff.mp hM2
  rw [hz] at hcoeff
  exact (Finsupp.mem_support_iff.mp hM) hcoeff

private lemma T_one_sub_T_neg_one_mul_left_cancel {R : Type*} [CommRing R] {f g : R[T;T⁻¹]}
    (h : (T 1 - T (-1) : R[T;T⁻¹]) * f = (T 1 - T (-1) : R[T;T⁻¹]) * g) : f = g := by
  have h1 : (T 1 : R[T;T⁻¹]) * (T 1 - T (-1)) = T 2 - 1 := by
    rw [mul_sub, ← T_add, ← T_add, show (1 : ℤ) + 1 = 2 by norm_num,
      show (1 : ℤ) + -1 = 0 by norm_num, T_zero]
  have h0 : (T 2 : R[T;T⁻¹]) * (f - g) = f - g := by
    have hmul : (T 2 - 1 : R[T;T⁻¹]) * (f - g) = 0 := by
      rw [← h1, mul_assoc, mul_sub, h, sub_self, mul_zero]
    rw [sub_mul, one_mul] at hmul
    exact sub_eq_zero.mp hmul
  exact sub_eq_zero.mp (T_pow_mul_eq_self_imp_zero (by omega : 0 < 2) h0)

private lemma one_sub_T_two_mul_left_cancel {R : Type*} [CommRing R] {f g : R[T;T⁻¹]}
    (h : (1 - T 2 : R[T;T⁻¹]) * f = (1 - T 2 : R[T;T⁻¹]) * g) : f = g := by
  have h0 : (T 2 : R[T;T⁻¹]) * (f - g) = f - g := by
    have hsub := sub_eq_zero.mpr h
    rw [← mul_sub, sub_mul, one_mul] at hsub
    exact (sub_eq_zero.mp hsub).symm
  exact sub_eq_zero.mp (T_pow_mul_eq_self_imp_zero (by omega : 0 < 2) h0)

private lemma sl2Char_chebyshev_S_mul_sub {R : Type*} [CommRing R] (n : ℤ) :
    (T 1 - T (-1) : R[T;T⁻¹]) * sl2Char (Polynomial.Chebyshev.S R n) =
      T (n + 1) - T (-(n + 1)) := by
  have hrec (k : ℤ)
      (h0 : (T 1 - T (-1) : R[T;T⁻¹]) * sl2Char (Polynomial.Chebyshev.S R k) =
        T (k + 1) - T (-(k + 1)))
      (h1 : (T 1 - T (-1) : R[T;T⁻¹]) * sl2Char (Polynomial.Chebyshev.S R (k + 1)) =
        T (k + 2) - T (-(k + 2))) :
      (T 1 - T (-1) : R[T;T⁻¹]) * sl2Char (Polynomial.Chebyshev.S R (k + 2)) =
        T (k + 3) - T (-(k + 3)) := by
    rw [Polynomial.Chebyshev.S_add_two, map_sub, map_mul, sl2Char_X, mul_sub,
      mul_left_comm (T 1 - T (-1)), h1, h0]
    rw [add_mul, mul_sub, mul_sub, ← T_add, ← T_add, ← T_add, ← T_add]
    rw [show 1 + (k + 2) = k + 3 by ring, show 1 + -(k + 2) = -(k + 1) by ring,
      show -1 + (k + 2) = k + 1 by ring, show -1 + -(k + 2) = -(k + 3) by ring]
    ring
  have hrec_neg (k : ℤ)
      (h1 : (T 1 - T (-1) : R[T;T⁻¹]) * sl2Char (Polynomial.Chebyshev.S R (k + 1)) =
        T (k + 2) - T (-(k + 2)))
      (h2 : (T 1 - T (-1) : R[T;T⁻¹]) * sl2Char (Polynomial.Chebyshev.S R (k + 2)) =
        T (k + 3) - T (-(k + 3))) :
      (T 1 - T (-1) : R[T;T⁻¹]) * sl2Char (Polynomial.Chebyshev.S R k) =
        T (k + 1) - T (-(k + 1)) := by
    have hS : Polynomial.Chebyshev.S R k =
        Polynomial.X * Polynomial.Chebyshev.S R (k + 1) - Polynomial.Chebyshev.S R (k + 2) := by
      linear_combination Polynomial.Chebyshev.S_add_two R k
    rw [hS, map_sub, map_mul, sl2Char_X, mul_sub, mul_left_comm (T 1 - T (-1)), h1, h2]
    rw [add_mul, mul_sub, mul_sub, ← T_add, ← T_add, ← T_add, ← T_add]
    rw [show 1 + (k + 2) = k + 3 by ring, show 1 + -(k + 2) = -(k + 1) by ring,
      show -1 + (k + 2) = k + 1 by ring, show -1 + -(k + 2) = -(k + 3) by ring]
    ring
  have hbase0 : (T 1 - T (-1) : R[T;T⁻¹]) * sl2Char (Polynomial.Chebyshev.S R 0) =
      T 1 - T (-1) := by simp [Polynomial.Chebyshev.S_zero]
  have hbase1 : (T 1 - T (-1) : R[T;T⁻¹]) * sl2Char (Polynomial.Chebyshev.S R 1) =
      T 2 - T (-2) := by
    rw [Polynomial.Chebyshev.S_one, sl2Char_X, mul_add, sub_mul, sub_mul, ← T_add, ← T_add,
      ← T_add, ← T_add]
    rw [show (1 : ℤ) + 1 = 2 by norm_num, show (-1 : ℤ) + 1 = 0 by norm_num,
      show (1 : ℤ) + -1 = 0 by norm_num, show (-1 : ℤ) + -1 = -2 by norm_num]
    ring
  have hnat : ∀ m : ℕ,
      ((T 1 - T (-1) : R[T;T⁻¹]) * sl2Char (Polynomial.Chebyshev.S R (m : ℤ)) =
        T ((m : ℤ) + 1) - T (-((m : ℤ) + 1))) ∧
      ((T 1 - T (-1) : R[T;T⁻¹]) * sl2Char (Polynomial.Chebyshev.S R ((m : ℤ) + 1)) =
        T ((m : ℤ) + 2) - T (-((m : ℤ) + 2))) := by
    intro m; induction m with
    | zero => simpa using And.intro hbase0 hbase1
    | succ k ih =>
      refine ⟨by push_cast; exact ih.2, ?_⟩
      push_cast
      rw [show (k : ℤ) + 1 + 1 = k + 2 by ring, show (k : ℤ) + 1 + 2 = k + 3 by ring]
      exact hrec k ih.1 ih.2
  have hneg : ∀ m : ℕ,
      ((T 1 - T (-1) : R[T;T⁻¹]) * sl2Char (Polynomial.Chebyshev.S R (-(m : ℤ))) =
        T (-(m : ℤ) + 1) - T (-(-(m : ℤ) + 1))) ∧
      ((T 1 - T (-1) : R[T;T⁻¹]) * sl2Char (Polynomial.Chebyshev.S R (-(m : ℤ) + 1)) =
        T (-(m : ℤ) + 2) - T (-(-(m : ℤ) + 2))) := by
    intro m; induction m with
    | zero => simpa using And.intro hbase0 hbase1
    | succ k ih =>
      have heq1 : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
      have heq2 : -((k + 1 : ℕ) : ℤ) + 2 = -(k : ℤ) + 1 := by push_cast; ring
      have heq3 : -((k + 1 : ℕ) : ℤ) + 3 = -(k : ℤ) + 2 := by push_cast; ring
      refine ⟨?_, ?_⟩
      · exact hrec_neg (-((k + 1 : ℕ) : ℤ)) (by rw [heq1, heq2]; exact ih.1)
          (by rw [heq2, heq3]; exact ih.2)
      · rw [heq1, heq2]; exact ih.1
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact (hnat m).1
  · exact (hneg m).1

/-- Laurent character expansion `sl2Char (S_{n-1}) = ∑_{k ∈ I_n} T^k`. -/
theorem sl2Char_chebyshev_S {R : Type*} [CommRing R] (n : ℕ) :
    sl2Char (Polynomial.Chebyshev.S R ((n : ℤ) - 1)) =
      ∑ k ∈ KnotTheory.cablingIndexSet n, (T k : R[T;T⁻¹]) := by
  apply T_one_sub_T_neg_one_mul_left_cancel
  rw [sl2Char_chebyshev_S_mul_sub, sub_add_cancel, KnotTheory.sum_cablingIndexSet, Finset.mul_sum]
  have hstep : ∀ i ∈ Finset.range n,
      (T 1 - T (-1) : R[T;T⁻¹]) * T (2 * (i : ℤ) - ((n : ℤ) - 1)) =
        T (2 * ((i + 1 : ℕ) : ℤ) - ((n : ℤ) - 1) - 1) -
          T (2 * (i : ℤ) - ((n : ℤ) - 1) - 1) := fun i _ ↦ by
    rw [sub_mul, ← T_add, ← T_add]; congr 2 <;> push_cast <;> ring
  rw [Finset.sum_congr rfl hstep,
    Finset.sum_range_sub (fun i : ℕ ↦ (T (2 * (i : ℤ) - ((n : ℤ) - 1) - 1) : R[T;T⁻¹])) n]
  congr 2 <;> push_cast <;> ring

/-- **Chebyshev–Adams Rosso–Jones identity**:
`adamsLaurent r (sl2Char (S R (n - 1))) = ∑ k ∈ cablingIndexSet n, sl2Char (S R (r * k))`. -/
theorem adamsLaurent_sl2Char_chebyshev_S {R : Type*} [CommRing R] (r n : ℕ) :
    adamsLaurent r (sl2Char (Polynomial.Chebyshev.S R ((n : ℤ) - 1))) =
      ∑ k ∈ KnotTheory.cablingIndexSet n, sl2Char (Polynomial.Chebyshev.S R ((r : ℤ) * k)) := by
  apply T_one_sub_T_neg_one_mul_left_cancel
  rw [sl2Char_chebyshev_S, map_sum, Finset.mul_sum, Finset.mul_sum]
  have hlhs :
      (∑ k ∈ KnotTheory.cablingIndexSet n,
        (T 1 - T (-1) : R[T;T⁻¹]) * adamsLaurent r (T k : R[T;T⁻¹])) =
      ∑ k ∈ KnotTheory.cablingIndexSet n, (T ((r : ℤ) * k + 1) - T ((r : ℤ) * k - 1)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [adamsLaurent_T, sub_mul, ← T_add, ← T_add]; congr 2 <;> ring
  have hrhs :
      (∑ k ∈ KnotTheory.cablingIndexSet n,
        (T 1 - T (-1) : R[T;T⁻¹]) * sl2Char (Polynomial.Chebyshev.S R ((r : ℤ) * k))) =
      (∑ k ∈ KnotTheory.cablingIndexSet n, (T ((r : ℤ) * k + 1) : R[T;T⁻¹])) -
        ∑ k ∈ KnotTheory.cablingIndexSet n, (T (-((r : ℤ) * k + 1)) : R[T;T⁻¹]) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ sl2Char_chebyshev_S_mul_sub ((r : ℤ) * k)
  have hflip :
      (∑ k ∈ KnotTheory.cablingIndexSet n, (T (-((r : ℤ) * k + 1)) : R[T;T⁻¹])) =
      ∑ k ∈ KnotTheory.cablingIndexSet n, (T ((r : ℤ) * k - 1) : R[T;T⁻¹]) := by
    rw [KnotTheory.sum_cablingIndexSet, KnotTheory.sum_cablingIndexSet, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < n := Finset.mem_range.mp hi
    have hsub : ((n - 1 - i : ℕ) : ℤ) = (n : ℤ) - 1 - (i : ℤ) := by omega
    congr 1; rw [hsub]; ring
  rw [hlhs, Finset.sum_sub_distrib, hrhs, hflip]

private noncomputable def oddDivStep (a b : ℕ) : ℤ[T;T⁻¹] :=
  (∑ i ∈ Finset.range ((a + 1) / 2), T (2 * (i : ℤ))) -
    T ((b + 1 : ℕ) : ℤ) * ∑ i ∈ Finset.range ((a - 1) / 2), T (2 * (i : ℤ))

private lemma one_sub_T_two_mul_oddDivStep {a b : ℕ} (ha : Odd a) :
    (1 - T 2 : ℤ[T;T⁻¹]) * oddDivStep a b =
      1 - T ((a + 1 : ℕ) : ℤ) - T ((b + 1 : ℕ) : ℤ) + T ((a + b : ℕ) : ℤ) := by
  have hgeom (k : ℕ) : (1 - T 2 : ℤ[T;T⁻¹]) * ∑ i ∈ Finset.range k, T (2 * (i : ℤ)) =
      1 - T (2 * (k : ℤ)) := by
    rw [Finset.mul_sum]
    have hs : ∀ i ∈ Finset.range k,
        (1 - T 2 : ℤ[T;T⁻¹]) * T (2 * (i : ℤ)) = T (2 * (i : ℤ)) - T (2 * ((i + 1 : ℕ) : ℤ)) :=
      fun i _ ↦ by rw [sub_mul, one_mul, ← T_add]; congr 2; push_cast; ring
    rw [Finset.sum_congr rfl hs,
      Finset.sum_range_sub' (fun i : ℕ ↦ (T (2 * (i : ℤ)) : ℤ[T;T⁻¹])) k,
      Nat.cast_zero, mul_zero, T_zero]
  obtain ⟨k, rfl⟩ := ha
  have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have h2 : 2 * k / 2 = k := by omega
  dsimp [oddDivStep]
  rw [h1, h2, mul_sub, hgeom (k + 1), mul_left_comm, hgeom k, mul_sub, mul_one, ← T_add]
  push_cast
  rw [show 2 * ((k : ℤ) + 1) = 2 * k + 1 + 1 by ring,
    show (b : ℤ) + 1 + 2 * (k : ℤ) = 2 * k + 1 + b by ring]
  ring

/-- Normalized Jones polynomial `V_{T(p, r)}(t)` in `ℤ[T;T⁻¹]` for coprime `p, r ≥ 1`. -/
noncomputable def torusJonesLaurent (p r : ℕ) : ℤ[T;T⁻¹] :=
  T (torusGenus p r : ℤ) * (if Odd p then oddDivStep p r else oddDivStep r p)

/-- Defining rational-function equation `(1 - T^2) V_{T(p, r)} = T^g (1 - T^{p+1} - T^{r+1} +
T^{p+r})` for coprime `p, r ≥ 1`. -/
theorem one_sub_T_two_mul_torusJonesLaurent {p r : ℕ} (hodd : Odd p ∨ Odd r) :
    (1 - T 2 : ℤ[T;T⁻¹]) * torusJonesLaurent p r =
      T (torusGenus p r : ℤ) *
        (1 - T ((p + 1 : ℕ) : ℤ) - T ((r + 1 : ℕ) : ℤ) + T ((p + r : ℕ) : ℤ)) := by
  rw [torusJonesLaurent, mul_left_comm]
  split_ifs with hp
  · rw [one_sub_T_two_mul_oddDivStep hp]
  · rw [one_sub_T_two_mul_oddDivStep (hodd.resolve_left hp), add_comm r p]; ring

/-- Symmetry `torusJonesLaurent p r = torusJonesLaurent r p`. -/
theorem torusJonesLaurent_comm {p r : ℕ} (hodd : Odd p ∨ Odd r) :
    torusJonesLaurent p r = torusJonesLaurent r p := by
  apply one_sub_T_two_mul_left_cancel
  rw [one_sub_T_two_mul_torusJonesLaurent hodd, one_sub_T_two_mul_torusJonesLaurent hodd.symm,
    torusGenus_comm, add_comm p r]
  ring

private lemma unit_neg_one_zpow_parity {R : Type*} [CommRing R] (k : ℕ) (m : ℕ) (i : ℕ) :
    (((-1 : Rˣ) ^ ((m : ℤ) * (2 * (i : ℤ) - ((k : ℤ) - 1))) : Rˣ) : R) =
      (((-1 : Rˣ) ^ (((k : ℤ) - 1) * (m : ℤ)) : Rˣ) : R) := by
  congr 1
  rw [show (m : ℤ) * (2 * (i : ℤ) - ((k : ℤ) - 1)) =
      2 * ((m : ℤ) * i - ((k : ℤ) - 1) * m) + ((k : ℤ) - 1) * m by ring,
    _root_.zpow_add, _root_.zpow_mul, show ((-1 : Rˣ) ^ (2 : ℤ) : Rˣ) = 1 by ext; simp,
    _root_.one_zpow, one_mul]

/-- **Rosso–Jones Adams-operator cabling and Jones polynomial theorem**:
1. The Chebyshev–Adams identity `adamsLaurent r (sl2Char (S_{n-1})) = ∑_{k ∈ I_n} sl2Char (S_{rk})`.
2. The framing-weighted quantum-integer cabling identity for `cabledColoredJones`.
3. The exact `n = 2` Jones polynomial identity via `torusJonesLaurent p r` and `t = q^4`, plus
   `p ↔ r` symmetry. -/
theorem rossoJones_chebyshevAdams_torusJonesFormula (R : Type*) [CommRing R] (q : Rˣ)
    {p r : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hcop : Nat.Coprime p r) (n : ℕ) :
    (adamsLaurent r (sl2Char (Polynomial.Chebyshev.S R ((n : ℤ) - 1))) =
      ∑ k ∈ KnotTheory.cablingIndexSet n, sl2Char (Polynomial.Chebyshev.S R ((r : ℤ) * k))) ∧
    ((((q ^ 2 : Rˣ) : R) - ((q ^ (-2 : ℤ) : Rˣ) : R)) *
        KnotTheory.cabledColoredJones R q (KnotTheory.unknotPairing R q) p r n =
      ((((-1 : Rˣ) ^ (((n : ℤ) - 1) * ((p : ℤ) + r)) *
          (-q) ^ ((p : ℤ) * r * ((n : ℤ) ^ 2 - 1))) : Rˣ) : R) *
        ∑ k ∈ KnotTheory.cablingIndexSet n,
          (((q ^ (-k * (p : ℤ) * ((r : ℤ) * k + 2)) : Rˣ) : R) *
            (((q ^ (2 * ((r : ℤ) * k + 1)) : Rˣ) : R) -
              ((q ^ (-(2 * ((r : ℤ) * k + 1))) : Rˣ) : R)))) ∧
    ((((q ^ 4 : Rˣ) : R) - ((q ^ (-4 : ℤ) : Rˣ) : R)) *
        KnotTheory.cabledColoredJones R q (KnotTheory.unknotPairing R q) p r 2 =
      (((q ^ 4 : Rˣ) : R) - ((q ^ (-4 : ℤ) : Rˣ) : R)) *
        (KnotTheory.unknotPairing R q).coloredJones 2 *
        LaurentPolynomial.eval₂ (Int.castRingHom R) (q ^ 4) (torusJonesLaurent p r)) ∧
    ((((q ^ 4 : Rˣ) : R) - ((q ^ (-4 : ℤ) : Rˣ) : R)) *
        KnotTheory.cabledColoredJones R q (KnotTheory.unknotPairing R q) p r 2 =
      (KnotTheory.unknotPairing R q).coloredJones 2 * (-((q ^ (-4 : ℤ) : Rˣ) : R)) *
        ((q ^ (4 * (torusGenus p r : ℤ)) : Rˣ) : R) *
        (1 - ((q ^ (4 * ((p + 1 : ℕ) : ℤ)) : Rˣ) : R) -
          ((q ^ (4 * ((r + 1 : ℕ) : ℤ)) : Rˣ) : R) +
          ((q ^ (4 * ((p + r : ℕ) : ℤ)) : Rˣ) : R))) ∧
    torusJonesLaurent p r = torusJonesLaurent r p := by
  have hodd : Odd p ∨ Odd r := by
    by_contra h
    rw [not_or, Nat.not_odd_iff_even, Nat.not_odd_iff_even] at h
    have h2 : 2 ∣ Nat.gcd p r := Nat.dvd_gcd h.1.two_dvd h.2.two_dvd
    rw [hcop] at h2; omega
  have hquant : ∀ m : ℕ,
      (((q ^ 2 : Rˣ) : R) - ((q ^ (-2 : ℤ) : Rˣ) : R)) *
          KnotTheory.cabledColoredJones R q (KnotTheory.unknotPairing R q) p r m =
        ((((-1 : Rˣ) ^ (((m : ℤ) - 1) * ((p : ℤ) + r)) *
            (-q) ^ ((p : ℤ) * r * ((m : ℤ) ^ 2 - 1))) : Rˣ) : R) *
          ∑ k ∈ KnotTheory.cablingIndexSet m,
            (((q ^ (-k * (p : ℤ) * ((r : ℤ) * k + 2)) : Rˣ) : R) *
              (((q ^ (2 * ((r : ℤ) * k + 1)) : Rˣ) : R) -
                ((q ^ (-(2 * ((r : ℤ) * k + 1))) : Rˣ) : R))) := by
    intro m
    rw [KnotTheory.cabledColoredJones_eq_sum]
    calc (((q ^ 2 : Rˣ) : R) - ((q ^ (-2 : ℤ) : Rˣ) : R)) *
          (((((-1 : Rˣ) ^ (((m : ℤ) - 1) * p) : Rˣ) : R) *
            ((((-q) ^ ((p : ℤ) * r * ((m : ℤ) ^ 2 - 1)) : Rˣ) : R) *
              ∑ k ∈ KnotTheory.cablingIndexSet m,
                (((q ^ (-k * p * (r * k + 2)) : Rˣ) : R) *
                  (KnotTheory.unknotPairing R q).coloredJones (r * k + 1)))))
        = ((((-1 : Rˣ) ^ (((m : ℤ) - 1) * p) : Rˣ) : R) *
            ((((-q) ^ ((p : ℤ) * r * ((m : ℤ) ^ 2 - 1)) : Rˣ) : R) *
              ∑ k ∈ KnotTheory.cablingIndexSet m,
                (((q ^ (-k * p * (r * k + 2)) : Rˣ) : R) *
                  ((((q ^ 2 : Rˣ) : R) - ((q ^ (-2 : ℤ) : Rˣ) : R)) *
                    (KnotTheory.unknotPairing R q).coloredJones (r * k + 1))))) := by
            rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; ring_nf
      _ = _ := by
            simp_rw [KnotTheory.coloredJones_unknotPairing_mul_sub, add_sub_cancel_right,
              KnotTheory.sum_cablingIndexSet]
            have hterm (i : ℕ) :
                (((-1 : Rˣ) ^ (((m : ℤ) - 1) * p) : Rˣ) : R) *
                  ((((-q) ^ ((p : ℤ) * r * ((m : ℤ) ^ 2 - 1)) : Rˣ) : R) *
                    (((q ^ (-(2 * (i : ℤ) - ((m : ℤ) - 1)) * p *
                        (r * (2 * (i : ℤ) - ((m : ℤ) - 1)) + 2)) : Rˣ) : R) *
                      ((((-1 : Rˣ) ^ ((r : ℤ) * (2 * (i : ℤ) - ((m : ℤ) - 1))) : Rˣ) : R) *
                        (((q ^ (2 * ((r : ℤ) * (2 * (i : ℤ) - ((m : ℤ) - 1)) + 1)) : Rˣ) : R) -
                          ((q ^ (-(2 * ((r : ℤ) * (2 * (i : ℤ) - ((m : ℤ) - 1)) +
                            1))) : Rˣ) : R))))) =
                ((((-1 : Rˣ) ^ (((m : ℤ) - 1) * ((p : ℤ) + r)) *
                    (-q) ^ ((p : ℤ) * r * ((m : ℤ) ^ 2 - 1))) : Rˣ) : R) *
                  (((q ^ (-(2 * (i : ℤ) - ((m : ℤ) - 1)) * (p : ℤ) *
                      ((r : ℤ) * (2 * (i : ℤ) - ((m : ℤ) - 1)) + 2)) : Rˣ) : R) *
                    (((q ^ (2 * ((r : ℤ) * (2 * (i : ℤ) - ((m : ℤ) - 1)) + 1)) : Rˣ) : R) -
                      ((q ^ (-(2 * ((r : ℤ) * (2 * (i : ℤ) - ((m : ℤ) - 1)) +
                        1))) : Rˣ) : R))) := by
              have hsign :
                  (((-1 : Rˣ) ^ (((m : ℤ) - 1) * p) : Rˣ) : R) *
                    (((-1 : Rˣ) ^ ((r : ℤ) * (2 * (i : ℤ) - ((m : ℤ) - 1))) : Rˣ) : R) =
                  (((-1 : Rˣ) ^ (((m : ℤ) - 1) * ((p : ℤ) + r)) : Rˣ) : R) := by
                rw [unit_neg_one_zpow_parity m r i, ← Units.val_mul, ← _root_.zpow_add]
                congr 2; ring
              rw [Units.val_mul]
              linear_combination hsign *
                ((((-q) ^ ((p : ℤ) * r * ((m : ℤ) ^ 2 - 1)) : Rˣ) : R) *
                  (((q ^ (-(2 * (i : ℤ) - ((m : ℤ) - 1)) * (p : ℤ) *
                      ((r : ℤ) * (2 * (i : ℤ) - ((m : ℤ) - 1)) + 2)) : Rˣ) : R) *
                    (((q ^ (2 * ((r : ℤ) * (2 * (i : ℤ) - ((m : ℤ) - 1)) + 1)) : Rˣ) : R) -
                      ((q ^ (-(2 * ((r : ℤ) * (2 * (i : ℤ) - ((m : ℤ) - 1)) +
                        1))) : Rˣ) : R))))
            simp_rw [Finset.mul_sum, hterm]
  have h2_explicit :
      (((q ^ 4 : Rˣ) : R) - ((q ^ (-4 : ℤ) : Rˣ) : R)) *
          KnotTheory.cabledColoredJones R q (KnotTheory.unknotPairing R q) p r 2 =
        (KnotTheory.unknotPairing R q).coloredJones 2 * (-((q ^ (-4 : ℤ) : Rˣ) : R)) *
          ((q ^ (4 * (torusGenus p r : ℤ)) : Rˣ) : R) *
          (1 - ((q ^ (4 * ((p + 1 : ℕ) : ℤ)) : Rˣ) : R) -
            ((q ^ (4 * ((r + 1 : ℕ) : ℤ)) : Rˣ) : R) +
            ((q ^ (4 * ((p + r : ℕ) : ℤ)) : Rˣ) : R)) := by
    have hq2 := hquant 2
    simp only [Nat.cast_ofNat] at hq2
    have hJ2 : (KnotTheory.unknotPairing R q).coloredJones 2 =
        -(((q ^ 2 : Rˣ) : R) + ((q ^ (-2 : ℤ) : Rˣ) : R)) := by
      rw [KnotTheory.coloredJones_unknotPairing]; simp [Polynomial.Chebyshev.S_one]
    have hq4 : (((q ^ 4 : Rˣ) : R) - ((q ^ (-4 : ℤ) : Rˣ) : R)) =
        -(KnotTheory.unknotPairing R q).coloredJones 2 *
          (((q ^ 2 : Rˣ) : R) - ((q ^ (-2 : ℤ) : Rˣ) : R)) := by
      rw [hJ2, neg_neg, add_mul, mul_sub, mul_sub]
      simp only [← Units.val_mul, ← zpow_natCast q, ← _root_.zpow_add]
      norm_num
    have hsign_odd : ((-1 : Rˣ) ^ ((2 - 1 : ℤ) * ((p : ℤ) + r)) * (-1 : Rˣ) ^ ((p : ℤ) * r * 3)) =
        (-1 : Rˣ) := by
      have hoddZ : ∃ k : ℤ, (p : ℤ) + r + (p : ℤ) * r * 3 = 2 * k + 1 := by
        rcases hodd with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · exact ⟨(a : ℤ) + 2 * (r : ℤ) + 3 * (a : ℤ) * r, by push_cast; ring⟩
        · exact ⟨2 * (p : ℤ) + (b : ℤ) + 3 * (p : ℤ) * b, by push_cast; ring⟩
      obtain ⟨k, hk⟩ := hoddZ
      rw [show (2 - 1 : ℤ) * ((p : ℤ) + r) = (p : ℤ) + r by ring, ← _root_.zpow_add, hk,
        _root_.zpow_add, _root_.zpow_mul, show ((-1 : Rˣ) ^ (2 : ℤ) : Rˣ) = 1 by ext; simp,
        _root_.one_zpow, one_mul, zpow_one]
    have hneg_q : (-q : Rˣ) ^ ((p : ℤ) * r * ((2 : ℤ) ^ 2 - 1)) =
        (-1 : Rˣ) ^ ((p : ℤ) * r * 3) * q ^ ((p : ℤ) * r * 3) := by
      rw [show (-q : Rˣ) = (-1 : Rˣ) * q by ext; simp, mul_zpow,
        show ((2 : ℤ) ^ 2 - 1) = 3 by ring]
    have hsum2 : ∑ k ∈ KnotTheory.cablingIndexSet 2,
          (((q ^ (-k * (p : ℤ) * ((r : ℤ) * k + 2)) : Rˣ) : R) *
            (((q ^ (2 * ((r : ℤ) * k + 1)) : Rˣ) : R) -
              ((q ^ (-(2 * ((r : ℤ) * k + 1))) : Rˣ) : R))) =
        ((q ^ (-(p : ℤ) * r + 2 * p) : Rˣ) : R) *
            (((q ^ (-2 * (r : ℤ) + 2) : Rˣ) : R) - ((q ^ (2 * (r : ℤ) - 2) : Rˣ) : R)) +
          ((q ^ (-(p : ℤ) * r - 2 * p) : Rˣ) : R) *
            (((q ^ (2 * (r : ℤ) + 2) : Rˣ) : R) - ((q ^ (-2 * (r : ℤ) - 2) : Rˣ) : R)) := by
      rw [KnotTheory.sum_cablingIndexSet, Finset.sum_range_succ, Finset.sum_range_one]
      congr 1
      · congr 1 <;> [congr 2; congr 1 <;> congr 2] <;> ring
      · congr 1 <;> [congr 2; congr 1 <;> congr 2] <;> ring
    have hg2 : 2 * (torusGenus p r : ℤ) = (p : ℤ) * r - p - r + 1 := by
      have h2 : (2 * torusGenus p r : ℤ) = ((p - 1 : ℕ) : ℤ) * ((r - 1 : ℕ) : ℤ) := by
        exact_mod_cast two_mul_torusGenus hcop
      rw [Nat.cast_sub hp, Nat.cast_sub hr, Nat.cast_one] at h2; linarith
    let u : ℤ → R := fun k ↦ ((q ^ k : Rˣ) : R)
    have hu_mul (a b : ℤ) : u a * u b = u (a + b) := by
      dsimp [u]; rw [← Units.val_mul, ← _root_.zpow_add]
    rw [hq4, mul_assoc, hq2, hneg_q, ← mul_assoc ((-1 : Rˣ) ^ _), hsign_odd, hsum2, Units.val_mul,
      Units.val_neg, Units.val_one]
    change -(KnotTheory.unknotPairing R q).coloredJones 2 *
        (-1 * u ((p : ℤ) * r * 3) *
          (u (-(p : ℤ) * r + 2 * p) * (u (-2 * (r : ℤ) + 2) - u (2 * (r : ℤ) - 2)) +
            u (-(p : ℤ) * r - 2 * p) * (u (2 * (r : ℤ) + 2) - u (-2 * (r : ℤ) - 2)))) =
      (KnotTheory.unknotPairing R q).coloredJones 2 * (-u (-4)) * u (4 * (torusGenus p r : ℤ)) *
        (1 - u (4 * ((p + 1 : ℕ) : ℤ)) - u (4 * ((r + 1 : ℕ) : ℤ)) + u (4 * ((p + r : ℕ) : ℤ)))
    have hLexp :
        -(KnotTheory.unknotPairing R q).coloredJones 2 *
          (-1 * u ((p : ℤ) * r * 3) *
            (u (-(p : ℤ) * r + 2 * p) * (u (-2 * (r : ℤ) + 2) - u (2 * (r : ℤ) - 2)) +
              u (-(p : ℤ) * r - 2 * p) * (u (2 * (r : ℤ) + 2) - u (-2 * (r : ℤ) - 2)))) =
        (KnotTheory.unknotPairing R q).coloredJones 2 *
          (u ((p : ℤ) * r * 3) * (u (-(p : ℤ) * r + 2 * p) * u (-2 * (r : ℤ) + 2)) -
            u ((p : ℤ) * r * 3) * (u (-(p : ℤ) * r + 2 * p) * u (2 * (r : ℤ) - 2)) +
            u ((p : ℤ) * r * 3) * (u (-(p : ℤ) * r - 2 * p) * u (2 * (r : ℤ) + 2)) -
            u ((p : ℤ) * r * 3) * (u (-(p : ℤ) * r - 2 * p) * u (-2 * (r : ℤ) - 2))) := by ring
    have hRexp :
        (KnotTheory.unknotPairing R q).coloredJones 2 * (-u (-4)) * u (4 * (torusGenus p r : ℤ)) *
          (1 - u (4 * ((p + 1 : ℕ) : ℤ)) - u (4 * ((r + 1 : ℕ) : ℤ)) +
            u (4 * ((p + r : ℕ) : ℤ))) =
        (KnotTheory.unknotPairing R q).coloredJones 2 *
          (-(u (-4) * u (4 * (torusGenus p r : ℤ))) +
            (u (-4) * u (4 * (torusGenus p r : ℤ))) * u (4 * ((p + 1 : ℕ) : ℤ)) +
            (u (-4) * u (4 * (torusGenus p r : ℤ))) * u (4 * ((r + 1 : ℕ) : ℤ)) -
            (u (-4) * u (4 * (torusGenus p r : ℤ))) * u (4 * ((p + r : ℕ) : ℤ))) := by ring
    rw [hLexp, hRexp]
    simp only [hu_mul]
    rw [show (p : ℤ) * r * 3 + (-(p : ℤ) * r + 2 * p + (-2 * r + 2)) =
        2 * (p * r + p - r + 1) by ring,
      show (p : ℤ) * r * 3 + (-(p : ℤ) * r + 2 * p + (2 * r - 2)) =
        2 * (p * r + p + r - 1) by ring,
      show (p : ℤ) * r * 3 + (-(p : ℤ) * r - 2 * p + (2 * r + 2)) =
        2 * (p * r - p + r + 1) by ring,
      show (p : ℤ) * r * 3 + (-(p : ℤ) * r - 2 * p + (-2 * r - 2)) =
        2 * (p * r - p - r - 1) by ring,
      show -4 + 4 * (torusGenus p r : ℤ) = 2 * (p * r - p - r - 1) by linarith,
      show 2 * ((p : ℤ) * r - p - r - 1) + 4 * ((p + 1 : ℕ) : ℤ) = 2 * (p * r + p - r + 1) by
        push_cast; ring,
      show 2 * ((p : ℤ) * r - p - r - 1) + 4 * ((r + 1 : ℕ) : ℤ) = 2 * (p * r - p + r + 1) by
        push_cast; ring,
      show 2 * ((p : ℤ) * r - p - r - 1) + 4 * ((p + r : ℕ) : ℤ) = 2 * (p * r + p + r - 1) by
        push_cast; ring]
    ring
  have h2_laurent :
      (((q ^ 4 : Rˣ) : R) - ((q ^ (-4 : ℤ) : Rˣ) : R)) *
          KnotTheory.cabledColoredJones R q (KnotTheory.unknotPairing R q) p r 2 =
        (((q ^ 4 : Rˣ) : R) - ((q ^ (-4 : ℤ) : Rˣ) : R)) *
          (KnotTheory.unknotPairing R q).coloredJones 2 *
          LaurentPolynomial.eval₂ (Int.castRingHom R) (q ^ 4) (torusJonesLaurent p r) := by
    rw [h2_explicit]
    have hev := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom R) (q ^ 4))
      (one_sub_T_two_mul_torusJonesLaurent hodd)
    simp only [map_mul, map_sub, map_add, map_one, LaurentPolynomial.eval₂_T, ← zpow_natCast q,
      ← _root_.zpow_mul, Nat.cast_ofNat] at hev
    have h1q8 : (((q ^ 4 : Rˣ) : R) - ((q ^ (-4 : ℤ) : Rˣ) : R)) =
        (-((q ^ (-4 : ℤ) : Rˣ) : R)) * (1 - ((q ^ (4 * (2 : ℤ)) : Rˣ) : R)) := by
      rw [mul_sub, mul_one, neg_mul, ← Units.val_mul, ← _root_.zpow_add]
      rw [show (-4 : ℤ) + 4 * 2 = 4 by norm_num, zpow_ofNat]; ring
    calc (KnotTheory.unknotPairing R q).coloredJones 2 * (-((q ^ (-4 : ℤ) : Rˣ) : R)) *
          ((q ^ (4 * (torusGenus p r : ℤ)) : Rˣ) : R) *
          (1 - ((q ^ (4 * ((p + 1 : ℕ) : ℤ)) : Rˣ) : R) -
            ((q ^ (4 * ((r + 1 : ℕ) : ℤ)) : Rˣ) : R) +
            ((q ^ (4 * ((p + r : ℕ) : ℤ)) : Rˣ) : R))
        = (KnotTheory.unknotPairing R q).coloredJones 2 * (-((q ^ (-4 : ℤ) : Rˣ) : R)) *
            (((q ^ (4 * (torusGenus p r : ℤ)) : Rˣ) : R) *
              (1 - ((q ^ (4 * ((p + 1 : ℕ) : ℤ)) : Rˣ) : R) -
                ((q ^ (4 * ((r + 1 : ℕ) : ℤ)) : Rˣ) : R) +
                ((q ^ (4 * ((p + r : ℕ) : ℤ)) : Rˣ) : R))) := by ring
      _ = (KnotTheory.unknotPairing R q).coloredJones 2 * (-((q ^ (-4 : ℤ) : Rˣ) : R)) *
            ((1 - ((q ^ (4 * (2 : ℤ)) : Rˣ) : R)) *
              LaurentPolynomial.eval₂ (Int.castRingHom R) (q ^ 4) (torusJonesLaurent p r)) := by
            rw [← hev]; rfl
      _ = _ := by rw [h1q8]; ring
  exact ⟨adamsLaurent_sl2Char_chebyshev_S r n, hquant n, h2_laurent, h2_explicit,
    torusJonesLaurent_comm hodd⟩

/-! ### 3. Concrete `(3, 5)` Torus Knot Witness -/

/-- Concrete `(3, 5)` witness verifying coprimality, genus `4`, Alexander polynomial
`1 - X + X^3 - X^4 + X^5 - X^7 + X^8`, signature `-8`, Seifert unimodularity, and `2`-colored
Jones polynomial `q^16 * (1 + q^8 - q^24) * J_2(U; q)`. -/
private theorem torusT35_genusFourSignatureEight_witness :
    Nat.Coprime 3 5 ∧
    torusGenus 3 5 = 4 ∧
    torusAlexanderPoly 3 5 = 1 - X + X ^ 3 - X ^ 4 + X ^ 5 - X ^ 7 + X ^ 8 ∧
    TauCeti.KnotTheory.tristramLevineSignature ((torusSeifertMatrix 3 5).map ((↑) : ℤ →
      ℝ)) (-1) = -8 ∧
    (torusSeifertMatrix 3 5 - (torusSeifertMatrix 3 5)ᵀ).det = 1 ∧
    (torusSeifertMatrix 3 5).det = 1 ∧
    (∀ (R : Type*) [CommRing R] (q : Rˣ),
      KnotTheory.cabledColoredJones R q (KnotTheory.unknotPairing R q) 3 5 2 =
        ((q ^ (16 : ℤ) : Rˣ) : R) * (1 + ((q ^ (8 : ℤ) : Rˣ) : R) - ((q ^ (24 : ℤ) : Rˣ) : R)) *
          (KnotTheory.unknotPairing R q).coloredJones 2) := by
  have hcop : Nat.Coprime 3 5 := by decide
  have hpoly : torusAlexanderPoly 3 5 = 1 - X + X ^ 3 - X ^ 4 + X ^ 5 - X ^ 7 + X ^ 8 := by
    have hid := torusAlexanderPoly_mul_X_pow_sub_one (p := 3) (q := 5) (by decide) (by decide) hcop
    have hfac : ((X : ℤ[X]) ^ 3 - 1) * (X ^ 5 - 1) ≠ 0 := by
      intro h0
      have hd := congrArg (fun f : ℤ[X] ↦ f.natDegree) h0
      have hm3 : ((X : ℤ[X]) ^ 3 - 1).Monic := by
        simpa using Polynomial.monic_X_pow_sub_C (1 : ℤ) (by decide)
      have hm5 : ((X : ℤ[X]) ^ 5 - 1).Monic := by
        simpa using Polynomial.monic_X_pow_sub_C (1 : ℤ) (by decide)
      have hd3 : ((X : ℤ[X]) ^ 3 - 1).natDegree = 3 := by
        simpa using Polynomial.natDegree_X_pow_sub_C (R := ℤ) (n := 3) (a := 1)
      rw [hm3.natDegree_mul hm5, hd3] at hd
      simp at hd
    exact mul_left_cancel₀ hfac (hid.trans (by ring))
  have hsig :
      TauCeti.KnotTheory.tristramLevineSignature ((torusSeifertMatrix 3 5).map ((↑) : ℤ → ℝ)) (-1) =
        -8 := by
    rw [signature_torusSeifertMatrix_eq_lattice_count (by decide) (by decide) hcop]
    simp only [Nat.cast_ofNat]
    have hall : ∀ ab : Fin (3 - 1) × Fin (5 - 1),
        (1 / 2 : ℚ) < ((ab.1.1 + 1 : ℚ) / 3) + ((ab.2.1 + 1 : ℚ) / 5) ∧
          ((ab.1.1 + 1 : ℚ) / 3) + ((ab.2.1 + 1 : ℚ) / 5) < 3 / 2 := by
      rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> norm_num
    rw [Finset.filter_true_of_mem (fun ab _ ↦ hall ab),
      Finset.filter_false_of_mem (fun ab _ ↦ not_not.mpr (hall ab))]
    simp
  refine ⟨hcop, by decide, hpoly, hsig,
    det_sub_transpose_torusSeifertMatrix (by decide) (by decide) hcop,
    det_torusSeifertMatrix hcop, fun R _ q ↦ ?_⟩
  let u : ℤ → R := fun k ↦ ((q ^ k : Rˣ) : R)
  have hu_mul (a b : ℤ) : u a * u b = u (a + b) := by
    dsimp [u]; rw [← Units.val_mul, ← _root_.zpow_add]
  have hu0 : u 0 = 1 := by dsimp [u]; simp
  have hu2 : ((q ^ (2 : ℕ) : Rˣ) : R) = u 2 := congrArg Units.val (zpow_ofNat q 2).symm
  rw [KnotTheory.cabledColoredJones_eq_sum, KnotTheory.sum_cablingIndexSet,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hJ2 : (KnotTheory.unknotPairing R q).coloredJones 2 = -(u 2 + u (-2)) := by
    rw [KnotTheory.coloredJones_unknotPairing]
    simp only [show (2 - 1 : ℤ) = 1 by norm_num, Polynomial.Chebyshev.S_one, Polynomial.eval_X, hu2]
    rfl
  have hS3 : Polynomial.Chebyshev.S R 3 = Polynomial.X ^ 3 - 2 * Polynomial.X := by
    have h1 := Polynomial.Chebyshev.S_add_two R 1
    rw [show (1 + 2 : ℤ) = 3 by norm_num, show (1 + 1 : ℤ) = 2 by norm_num,
      Polynomial.Chebyshev.S_two, Polynomial.Chebyshev.S_one] at h1
    rw [h1]; ring
  have hS5 : Polynomial.Chebyshev.S R 5 =
      Polynomial.X ^ 5 - 4 * Polynomial.X ^ 3 + 3 * Polynomial.X := by
    have h2 := Polynomial.Chebyshev.S_add_two R 2
    have h3 := Polynomial.Chebyshev.S_add_two R 3
    rw [show (2 + 2 : ℤ) = 4 by norm_num, show (2 + 1 : ℤ) = 3 by norm_num,
      hS3, Polynomial.Chebyshev.S_two] at h2
    rw [show (3 + 2 : ℤ) = 5 by norm_num, show (3 + 1 : ℤ) = 4 by norm_num, h2, hS3] at h3
    rw [h3]; ring
  have hsq : (u 2 + u (-2)) ^ 2 = u 4 + 2 + u (-4) := by
    calc (u 2 + u (-2)) ^ 2 = u 2 * u 2 + 2 * (u 2 * u (-2)) + u (-2) * u (-2) := by ring
      _ = u 4 + 2 + u (-4) := by
        rw [hu_mul, hu_mul, hu_mul, show (2 : ℤ) + 2 = 4 by norm_num,
          show (2 : ℤ) + -2 = 0 by norm_num, show (-2 : ℤ) + -2 = -4 by norm_num, hu0]; ring
  have hJ4 : (KnotTheory.unknotPairing R q).coloredJones (5 * (-1 : ℤ) + 1) =
      -((KnotTheory.unknotPairing R q).coloredJones 2 * (u 4 + u (-4))) := by
    rw [show (5 * (-1 : ℤ) + 1 : ℤ) = -4 by ring, KnotTheory.KnotSkeinPairing.coloredJones_neg,
      KnotTheory.coloredJones_unknotPairing, hJ2, show (4 - 1 : ℤ) = 3 by ring, hS3]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_ofNat, hu2]
    change -((-(u 2 + u (-2))) ^ 3 - 2 * -(u 2 + u (-2))) = -(-(u 2 + u (-2)) * (u 4 + u (-4)))
    linear_combination (u 2 + u (-2)) * hsq
  have hJ6 : (KnotTheory.unknotPairing R q).coloredJones (5 * (1 : ℤ) + 1) =
      (KnotTheory.unknotPairing R q).coloredJones 2 * (u 8 + 1 + u (-8)) := by
    rw [show (5 * (1 : ℤ) + 1 : ℤ) = 6 by ring, KnotTheory.coloredJones_unknotPairing, hJ2,
      show (6 - 1 : ℤ) = 5 by ring, hS5]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_ofNat, hu2]
    change (-(u 2 + u (-2))) ^ 5 - 4 * (-(u 2 + u (-2))) ^ 3 + 3 * -(u 2 + u (-2)) =
      -(u 2 + u (-2)) * (u 8 + 1 + u (-8))
    have hsq4 : (u 4 + 2 + u (-4)) ^ 2 - 4 * (u 4 + 2 + u (-4)) + 3 = u 8 + 1 + u (-8) := by
      calc (u 4 + 2 + u (-4)) ^ 2 - 4 * (u 4 + 2 + u (-4)) + 3
          = u 4 * u 4 + 2 * (u 4 * u (-4)) + u (-4) * u (-4) - 1 := by ring
        _ = u 8 + 1 + u (-8) := by
          rw [hu_mul, hu_mul, hu_mul, show (4 : ℤ) + 4 = 8 by norm_num,
            show (4 : ℤ) + -4 = 0 by norm_num, show (-4 : ℤ) + -4 = -8 by norm_num, hu0]; ring
    have hpow4 : (u 2 + u (-2)) ^ 4 - 4 * (u 2 + u (-2)) ^ 2 + 3 = u 8 + 1 + u (-8) := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq, hsq4]
    linear_combination -(u 2 + u (-2)) * hpow4
  have hpref : ((((-1 : Rˣ) ^ (((2 : ℤ) - 1) * 3) : Rˣ) : R) *
      ((((-q) ^ ((3 : ℤ) * 5 * ((2 : ℤ) ^ 2 - 1)) : Rˣ) : R))) = u 45 := by
    have h1 : (-1 : Rˣ) ^ (((2 : ℤ) - 1) * 3) = -1 := by
      rw [show ((2 : ℤ) - 1) * 3 = 2 * 1 + 1 by ring, _root_.zpow_add]; simp
    have h2 : (-q : Rˣ) ^ ((3 : ℤ) * 5 * ((2 : ℤ) ^ 2 - 1)) = -(q ^ (45 : ℤ)) := by
      rw [show (-q : Rˣ) = (-1 : Rˣ) * q by ext; simp, mul_zpow,
        show (3 : ℤ) * 5 * ((2 : ℤ) ^ 2 - 1) = 45 by ring,
        show (45 : ℤ) = 2 * 22 + 1 by ring, _root_.zpow_add, _root_.zpow_mul,
        show ((-1 : Rˣ) ^ (2 : ℤ) : Rˣ) = 1 by ext; simp, _root_.one_zpow, one_mul, zpow_one,
        neg_one_mul]
    rw [h1, h2]; simp [u]
  simp only [Nat.cast_zero, mul_zero, zero_sub, Nat.cast_one, Nat.cast_ofNat]
  rw [show -(-(2 - 1 : ℤ)) * 3 * (5 * -(2 - 1 : ℤ) + 2) = -9 by norm_num,
    show -(2 * 1 - (2 - 1 : ℤ)) * 3 * (5 * (2 * 1 - (2 - 1 : ℤ)) + 2) = -21 by norm_num,
    show 5 * -(2 - 1 : ℤ) + 1 = 5 * (-1 : ℤ) + 1 by norm_num,
    show 5 * (2 * 1 - (2 - 1 : ℤ)) + 1 = 5 * (1 : ℤ) + 1 by norm_num,
    hJ4, hJ6, ← mul_assoc, hpref]
  change u 45 * (u (-9) * -((KnotTheory.unknotPairing R q).coloredJones 2 * (u 4 + u (-4))) +
      u (-21) * ((KnotTheory.unknotPairing R q).coloredJones 2 * (u 8 + 1 + u (-8)))) =
    u 16 * (1 + u 8 - u 24) * (KnotTheory.unknotPairing R q).coloredJones 2
  have hfactor :
      u 45 * (u (-9) * -((KnotTheory.unknotPairing R q).coloredJones 2 * (u 4 + u (-4))) +
        u (-21) * ((KnotTheory.unknotPairing R q).coloredJones 2 * (u 8 + 1 + u (-8)))) =
      (KnotTheory.unknotPairing R q).coloredJones 2 *
        (-(u 45 * (u (-9) * u 4)) - u 45 * (u (-9) * u (-4)) +
          u 45 * (u (-21) * u 8) + u 45 * u (-21) + u 45 * (u (-21) * u (-8))) := by ring
  rw [hfactor]
  simp only [hu_mul, show (-9 : ℤ) + 4 = -5 by norm_num, show (45 : ℤ) + -5 = 40 by norm_num,
    show (-9 : ℤ) + -4 = -13 by norm_num, show (45 : ℤ) + -13 = 32 by norm_num,
    show (-21 : ℤ) + 8 = -13 by norm_num, show (45 : ℤ) + -21 = 24 by norm_num,
    show (-21 : ℤ) + -8 = -29 by norm_num, show (45 : ℤ) + -29 = 16 by norm_num]
  have hrhs : u 16 * (1 + u 8 - u 24) = u 16 + u 24 - u 40 := by
    rw [mul_sub, mul_add, mul_one, hu_mul, hu_mul]
    norm_num
  rw [hrhs]
  ring

end PaperLib.KnotTheory.CrowellBlochRossoJones
