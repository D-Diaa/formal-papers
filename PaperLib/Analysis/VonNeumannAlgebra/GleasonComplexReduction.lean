module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.InnerProductSpace.Trace.Free

/-!
# Complex Reduction and Polarization for Gleason's Theorem

This module proves the complex-Hilbert-space reduction and operator reconstruction
steps used in Gleason's theorem, unconditionally under standard Lean axioms on
universe-polymorphic Hilbert spaces `H : Type u`.

## Main definitions

* `PaperLib.VonNeumannAlgebra.projMeasureQuad`: quadratic extension of a function `μ` on
  `*`-projections to a quadratically homogeneous function on `H`.

## Main results

* `PaperLib.VonNeumannAlgebra.exists_isPositive_of_parallelogram`: Jordan–von Neumann Hermitian
  polarization representing any nonnegative, quadratically homogeneous function `F : H → ℝ`
  satisfying the parallelogram law as `(F x : ℂ) = ⟪x, ρ x⟫_ℂ` for a positive operator `ρ`.
* `PaperLib.VonNeumannAlgebra.parallelogram_of_real_inner_parallelogram`: complexification of the
  parallelogram law from pairs with real inner product (`(⟪x, y⟫_ℂ).im = 0`) to all pairs in `H`.
* `PaperLib.VonNeumannAlgebra.exists_orthonormal_triple_containing_real_pair`,
  `PaperLib.VonNeumannAlgebra.projMeasureQuad_sum_orthonormal_triple`,
  `PaperLib.VonNeumannAlgebra.trace_comp_eq_of_projMeasureQuad_eq_inner`: embedding of
  real-inner-product pairs into orthonormal triples, restriction to frame functions on
  `S² ⊂ ℝ³`, and conversion of the quadratic representation into the finite-dimensional trace
  formula `(μ p : ℂ) = LinearMap.trace ℂ H ((ρ : H →ₗ[ℂ] H) ∘ₗ (p.1 : H →ₗ[ℂ] H))`.

## References

* A. M. Gleason, *Measures on the closed subspaces of a Hilbert space*, J. Math. Mech. **6**
  (1957), 885–893.
-/

public section

noncomputable section

namespace PaperLib.VonNeumannAlgebra

open scoped InnerProductSpace Matrix

universe u

/-! ### Real Jordan–von Neumann Polarization -/

private def realPolar {V : Type*} [AddCommGroup V] (G : V → ℝ) (x y : V) : ℝ :=
  (G (x + y) - G (x - y)) / 4

private lemma quad_zero_of_scale {V : Type*} [AddCommGroup V] [Module ℝ V] {G : V → ℝ}
    (hscale : ∀ (r : ℝ) (x : V), G (r • x) = r ^ 2 * G x) : G 0 = 0 := by
  have h := hscale 0 0
  simpa using h

private lemma quad_neg_of_scale {V : Type*} [AddCommGroup V] [Module ℝ V] {G : V → ℝ}
    (hscale : ∀ (r : ℝ) (x : V), G (r • x) = r ^ 2 * G x) (x : V) : G (-x) = G x := by
  have h := hscale (-1) x
  simpa using h

private lemma realPolar_symm {V : Type*} [AddCommGroup V] [Module ℝ V] {G : V → ℝ}
    (hscale : ∀ (r : ℝ) (x : V), G (r • x) = r ^ 2 * G x) (x y : V) :
    realPolar G y x = realPolar G x y := by
  unfold realPolar
  have h1 : y + x = x + y := add_comm y x
  have h2 : G (y - x) = G (x - y) := by
    rw [← neg_sub x y, quad_neg_of_scale hscale]
  rw [h1, h2]

private lemma quad_add_eq_of_parallelogram {V : Type*} [AddCommGroup V] {G : V → ℝ}
    (hpara : ∀ x y : V, G (x + y) + G (x - y) = 2 * G x + 2 * G y) (x y : V) :
    G (x + y) = G x + G y + 2 * realPolar G x y := by
  unfold realPolar
  linarith [hpara x y]

private lemma quad_sub_eq_of_parallelogram {V : Type*} [AddCommGroup V] {G : V → ℝ}
    (hpara : ∀ x y : V, G (x + y) + G (x - y) = 2 * G x + 2 * G y) (x y : V) :
    G (x - y) = G x + G y - 2 * realPolar G x y := by
  unfold realPolar
  linarith [hpara x y]

private lemma realPolar_zero_right {V : Type*} [AddCommGroup V] (G : V → ℝ) (x : V) :
    realPolar G x 0 = 0 := by
  unfold realPolar
  simp

private lemma realPolar_neg_right {V : Type*} [AddCommGroup V] (G : V → ℝ) (x y : V) :
    realPolar G x (-y) = -realPolar G x y := by
  unfold realPolar
  rw [sub_neg_eq_add, ← sub_eq_add_neg]
  ring

private lemma realPolar_add_right {V : Type*} [AddCommGroup V] {G : V → ℝ}
    (hpara : ∀ x y : V, G (x + y) + G (x - y) = 2 * G x + 2 * G y) (x y₁ y₂ : V) :
    realPolar G x (y₁ + y₂) = realPolar G x y₁ + realPolar G x y₂ := by
  have hmid : ∀ a b : V, realPolar G x (a + b) + realPolar G x (a - b) = 2 * realPolar G x a := by
    intro a b
    unfold realPolar
    have h1 := hpara (x + a) b
    have h2 := hpara (x - a) b
    have he1 : x + a + b = x + (a + b) := by abel
    have he2 : x + a - b = x + (a - b) := by abel
    have he3 : x - a + b = x - (a - b) := by abel
    have he4 : x - a - b = x - (a + b) := by abel
    rw [he1, he2] at h1
    rw [he3, he4] at h2
    linarith
  have hA := hmid y₁ y₂
  have hB := hmid y₂ y₁
  have hcomm : y₂ + y₁ = y₁ + y₂ := add_comm y₂ y₁
  have hneg : realPolar G x (y₂ - y₁) = -realPolar G x (y₁ - y₂) := by
    rw [← neg_sub y₁ y₂, realPolar_neg_right]
  rw [hcomm, hneg] at hB
  linarith

private lemma realPolar_nsmul_right {V : Type*} [AddCommGroup V] {G : V → ℝ}
    (hpara : ∀ x y : V, G (x + y) + G (x - y) = 2 * G x + 2 * G y) (x y : V) (n : ℕ) :
    realPolar G x (n • y) = n * realPolar G x y := by
  induction n with
  | zero => simp [realPolar_zero_right]
  | succ k ih =>
    rw [succ_nsmul, realPolar_add_right hpara, ih]
    push_cast
    ring

private lemma realPolar_zsmul_right {V : Type*} [AddCommGroup V] {G : V → ℝ}
    (hpara : ∀ x y : V, G (x + y) + G (x - y) = 2 * G x + 2 * G y) (x y : V) (z : ℤ) :
    realPolar G x (z • y) = z * realPolar G x y := by
  cases z with
  | ofNat n =>
    simpa using realPolar_nsmul_right hpara x y n
  | negSucc n =>
    rw [negSucc_zsmul, realPolar_neg_right, realPolar_nsmul_right hpara]
    push_cast
    ring

private lemma realPolar_ratCast_smul_right {V : Type*} [AddCommGroup V] [Module ℝ V] {G : V → ℝ}
    (hpara : ∀ x y : V, G (x + y) + G (x - y) = 2 * G x + 2 * G y) (x y : V) (q : ℚ) :
    realPolar G x ((q : ℝ) • y) = (q : ℝ) * realPolar G x y := by
  have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : (q.den : ℝ) * realPolar G x ((q : ℝ) • y) = (q.num : ℝ) * realPolar G x y := by
    have h1 := realPolar_nsmul_right hpara x ((q : ℝ) • y) q.den
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul] at h1
    have hq : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
      exact_mod_cast q.mul_den_eq_num.symm ▸ mul_comm (q.den : ℚ) q
    rw [hq, Int.cast_smul_eq_zsmul ℝ, realPolar_zsmul_right hpara] at h1
    exact h1.symm
  have hq' : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by exact_mod_cast q.num_div_den.symm
  conv_rhs => rw [hq']
  rw [div_mul_eq_mul_div, eq_div_iff hden]; linarith

private lemma abs_two_mul_realPolar_le {V : Type*} [AddCommGroup V] {G : V → ℝ}
    (hnonneg : ∀ x : V, 0 ≤ G x)
    (hpara : ∀ x y : V, G (x + y) + G (x - y) = 2 * G x + 2 * G y) (u v : V) :
    |2 * realPolar G u v| ≤ G u + G v := by
  rw [abs_le]
  constructor
  · linarith [hnonneg (u + v), quad_add_eq_of_parallelogram hpara u v]
  · linarith [hnonneg (u - v), quad_sub_eq_of_parallelogram hpara u v]

private lemma realPolar_smul_right {V : Type*} [AddCommGroup V] [Module ℝ V] {G : V → ℝ}
    (hnonneg : ∀ x : V, 0 ≤ G x)
    (hscale : ∀ (r : ℝ) (x : V), G (r • x) = r ^ 2 * G x)
    (hpara : ∀ x y : V, G (x + y) + G (x - y) = 2 * G x + 2 * G y)
    (x y : V) (t : ℝ) :
    realPolar G x (t • y) = t * realPolar G x y := by
  by_contra hne
  set ε : ℝ := |realPolar G x (t • y) - t * realPolar G x y|
  have hε : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (G x / (2 * (ε / 3)))
  have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hterm1 : G x / (2 * ((n + 1 : ℕ) : ℝ)) < ε / 3 := by
    rw [div_lt_iff₀ (by positivity)]
    have hlt : G x / (2 * (ε / 3)) < ((n + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    rw [div_lt_iff₀ (by positivity)] at hlt
    linarith
  set N : ℝ := ((n + 1 : ℕ) : ℝ)
  set δ : ℝ := min 1 (min (ε / (3 * (N * G y / 2 + 1))) (ε / (3 * (|realPolar G x y| + 1))))
  have hGy : 0 ≤ G y := hnonneg y
  have hδ : 0 < δ := by
    apply lt_min zero_lt_one
    apply lt_min
    · positivity
    · positivity
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show t - δ < t + δ by linarith)
  have habs_tr : |t - (r : ℝ)| < δ := by
    rw [abs_lt]
    constructor <;> linarith
  have hdiff :
      realPolar G x (t • y) - t * realPolar G x y =
        realPolar G x ((t - (r : ℝ)) • y) - (t - (r : ℝ)) * realPolar G x y := by
    have hsplit : t • y = (t - (r : ℝ)) • y + (r : ℝ) • y := by
      rw [← add_smul, sub_add_cancel]
    rw [hsplit, realPolar_add_right hpara, realPolar_ratCast_smul_right hpara]
    ring
  have hbound_s :
      |realPolar G x ((t - (r : ℝ)) • y)| ≤
        G x / (2 * N) + N * (t - (r : ℝ)) ^ 2 * G y / 2 := by
    have haux := abs_two_mul_realPolar_le hnonneg hpara x ((n + 1) • ((t - (r : ℝ)) • y))
    rw [realPolar_nsmul_right hpara] at haux
    have hG : G ((n + 1) • ((t - (r : ℝ)) • y)) = N ^ 2 * (t - (r : ℝ)) ^ 2 * G y := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hscale]
      ring
    rw [hG] at haux
    have h2N : |2 * (N * realPolar G x ((t - (r : ℝ)) • y))| =
        (2 * N) * |realPolar G x ((t - (r : ℝ)) • y)| := by
      rw [← mul_assoc, abs_mul, abs_of_pos (by positivity : 0 < 2 * N)]
    rw [h2N] at haux
    have hdiv : (2 * N) * |realPolar G x ((t - (r : ℝ)) • y)| ≤
        (2 * N) * (G x / (2 * N) + N * (t - (r : ℝ)) ^ 2 * G y / 2) := by
      have hNne : (2 * N) ≠ 0 := by positivity
      calc (2 * N) * |realPolar G x ((t - (r : ℝ)) • y)|
          ≤ G x + N ^ 2 * (t - (r : ℝ)) ^ 2 * G y := haux
        _ = (2 * N) * (G x / (2 * N) + N * (t - (r : ℝ)) ^ 2 * G y / 2) := by
            field_simp [hNne]
    exact le_of_mul_le_mul_left hdiv (by positivity : 0 < 2 * N)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hsq : (t - (r : ℝ)) ^ 2 < δ := by
    have h1 : |t - (r : ℝ)| < 1 := lt_of_lt_of_le habs_tr hδ1
    calc (t - (r : ℝ)) ^ 2 = |t - (r : ℝ)| * |t - (r : ℝ)| := by rw [← sq_abs, sq]
      _ ≤ 1 * |t - (r : ℝ)| := by
          apply mul_le_mul_of_nonneg_right (le_of_lt h1) (abs_nonneg _)
      _ = |t - (r : ℝ)| := one_mul _
      _ < δ := habs_tr
  have hterm2 : N * (t - (r : ℝ)) ^ 2 * G y / 2 < ε / 3 := by
    have hδ2 : δ ≤ ε / (3 * (N * G y / 2 + 1)) :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have hle1 : N * (t - (r : ℝ)) ^ 2 * G y / 2 ≤ δ * (N * G y / 2) := by
      have : (t - (r : ℝ)) ^ 2 ≤ δ := le_of_lt hsq
      have hcoef : 0 ≤ N * G y / 2 := by positivity
      linarith [mul_le_mul_of_nonneg_right this hcoef]
    have hlt2 : δ * (N * G y / 2) < δ * (N * G y / 2 + 1) := by nlinarith
    have hle3 : δ * (N * G y / 2 + 1) ≤ ε / 3 := by
      have hpos : 0 < N * G y / 2 + 1 := by positivity
      calc δ * (N * G y / 2 + 1)
          ≤ (ε / (3 * (N * G y / 2 + 1))) * (N * G y / 2 + 1) :=
            mul_le_mul_of_nonneg_right hδ2 (le_of_lt hpos)
        _ = ε / 3 := by field_simp [ne_of_gt hpos]
    linarith
  have hterm3 : |t - (r : ℝ)| * |realPolar G x y| < ε / 3 := by
    have hδ3 : δ ≤ ε / (3 * (|realPolar G x y| + 1)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hlt1 : |t - (r : ℝ)| * |realPolar G x y| < δ * (|realPolar G x y| + 1) := by
      have h1 : |t - (r : ℝ)| * |realPolar G x y| ≤ δ * |realPolar G x y| :=
        mul_le_mul_of_nonneg_right (le_of_lt habs_tr) (abs_nonneg _)
      linarith
    have hle2 : δ * (|realPolar G x y| + 1) ≤ ε / 3 := by
      have hpos : 0 < |realPolar G x y| + 1 := by positivity
      calc δ * (|realPolar G x y| + 1)
          ≤ (ε / (3 * (|realPolar G x y| + 1))) * (|realPolar G x y| + 1) :=
            mul_le_mul_of_nonneg_right hδ3 (le_of_lt hpos)
        _ = ε / 3 := by field_simp [ne_of_gt hpos]
    linarith
  have hfinal : ε < ε := by
    calc ε = |realPolar G x ((t - (r : ℝ)) • y) - (t - (r : ℝ)) * realPolar G x y| := by
            simp only [ε, hdiff]
      _ ≤ |realPolar G x ((t - (r : ℝ)) • y)| + |(t - (r : ℝ)) * realPolar G x y| :=
            abs_sub _ _
      _ = |realPolar G x ((t - (r : ℝ)) • y)| + |t - (r : ℝ)| * |realPolar G x y| := by
            rw [abs_mul]
      _ ≤ (G x / (2 * N) + N * (t - (r : ℝ)) ^ 2 * G y / 2) +
            |t - (r : ℝ)| * |realPolar G x y| := by linarith
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  exact lt_irrefl ε hfinal

/-! ### Complex Hermitian Polarization and Positive Operator Reconstruction -/

private def complexPolar {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (F : H → ℝ) (x y : H) : ℂ :=
  (realPolar F x y : ℂ) - Complex.I * (realPolar F x (Complex.I • y) : ℂ)

private lemma realScale_of_complexScale {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {F : H → ℝ}
    (hscale : ∀ (c : ℂ) (x : H), F (c • x) = ‖c‖ ^ 2 * F x) (r : ℝ) (x : H) :
    F (r • x) = r ^ 2 * F x := by
  have h := hscale (r : ℂ) x
  rw [Complex.coe_smul] at h
  simpa [Complex.norm_real, sq_abs] using h

private lemma realPolar_I_left {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {F : H → ℝ} (hscale : ∀ (c : ℂ) (x : H), F (c • x) = ‖c‖ ^ 2 * F x) (x y : H) :
    realPolar F (Complex.I • x) y = -realPolar F x (Complex.I • y) := by
  unfold realPolar
  have h1 : F (Complex.I • x + y) = F (x - Complex.I • y) := by
    have heq : Complex.I • x + y = Complex.I • (x - Complex.I • y) := by
      rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]
    rw [heq, hscale, Complex.norm_I]
    ring
  have h2 : F (Complex.I • x - y) = F (x + Complex.I • y) := by
    have heq : Complex.I • x - y = Complex.I • (x + Complex.I • y) := by
      rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, ← sub_eq_add_neg]
    rw [heq, hscale, Complex.norm_I]
    ring
  rw [h1, h2]
  ring

private lemma complexPolar_add_right {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {F : H → ℝ} (hpara : ∀ x y : H, F (x + y) + F (x - y) = 2 * F x + 2 * F y)
    (x y₁ y₂ : H) :
    complexPolar F x (y₁ + y₂) = complexPolar F x y₁ + complexPolar F x y₂ := by
  unfold complexPolar
  rw [smul_add, realPolar_add_right hpara, realPolar_add_right hpara]
  push_cast
  ring

private lemma complexPolar_smul_right {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {F : H → ℝ} (hnonneg : ∀ x : H, 0 ≤ F x)
    (hscale : ∀ (c : ℂ) (x : H), F (c • x) = ‖c‖ ^ 2 * F x)
    (hpara : ∀ x y : H, F (x + y) + F (x - y) = 2 * F x + 2 * F y)
    (x y : H) (c : ℂ) :
    complexPolar F x (c • y) = c * complexPolar F x y := by
  have hrscale := realScale_of_complexScale hscale
  have hR_real : ∀ (r : ℝ) (z : H), realPolar F x ((r : ℂ) • z) = r * realPolar F x z := by
    intro r z
    rw [Complex.coe_smul]
    exact realPolar_smul_right hnonneg hrscale hpara x z r
  have hI : complexPolar F x (Complex.I • y) = Complex.I * complexPolar F x y := by
    unfold complexPolar
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, realPolar_neg_right]
    push_cast
    ring_nf
    simp [Complex.I_sq]
  have hre : complexPolar F x ((c.re : ℂ) • y) = (c.re : ℂ) * complexPolar F x y := by
    unfold complexPolar
    have hsm : Complex.I • ((c.re : ℂ) • y) = (c.re : ℂ) • (Complex.I • y) := by
      rw [smul_smul, smul_smul, mul_comm]
    rw [hsm, hR_real, hR_real]
    push_cast
    ring
  have him : complexPolar F x (((c.im : ℂ) * Complex.I) • y) =
      ((c.im : ℂ) * Complex.I) * complexPolar F x y := by
    rw [mul_smul, mul_assoc]
    have h1 : complexPolar F x ((c.im : ℂ) • (Complex.I • y)) =
        (c.im : ℂ) * complexPolar F x (Complex.I • y) := by
      unfold complexPolar
      have hsm : Complex.I • ((c.im : ℂ) • (Complex.I • y)) =
          (c.im : ℂ) • (Complex.I • (Complex.I • y)) := by
        module
      rw [hsm, hR_real, hR_real]
      push_cast
      ring
    rw [h1, hI]
  have hdecomp : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
  conv_lhs => rw [hdecomp, add_smul]
  rw [complexPolar_add_right hpara, hre, him, ← add_mul, ← hdecomp]

private lemma complexPolar_symm {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {F : H → ℝ} (hscale : ∀ (c : ℂ) (x : H), F (c • x) = ‖c‖ ^ 2 * F x) (x y : H) :
    complexPolar F y x = star (complexPolar F x y) := by
  have hrscale := realScale_of_complexScale hscale
  unfold complexPolar
  rw [realPolar_symm hrscale y x, realPolar_symm hrscale (Complex.I • x) y,
    realPolar_I_left hscale x y]
  simp [Complex.conj_ofReal, Complex.conj_I]

private lemma complexPolar_self {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {F : H → ℝ} (hscale : ∀ (c : ℂ) (x : H), F (c • x) = ‖c‖ ^ 2 * F x) (x : H) :
    complexPolar F x x = (F x : ℂ) := by
  have hRxx : realPolar F x x = F x := by
    unfold realPolar
    have h2 : F (x + x) = 4 * F x := by
      have : x + x = (2 : ℂ) • x := by rw [two_smul]
      rw [this, hscale]
      norm_num
    have h0 : F (x - x) = 0 := by
      rw [sub_self]
      exact quad_zero_of_scale (realScale_of_complexScale hscale)
    rw [h2, h0]
    ring
  have hRI : realPolar F x (Complex.I • x) = 0 := by
    unfold realPolar
    have h1 : F (x + Complex.I • x) = ‖(1 : ℂ) + Complex.I‖ ^ 2 * F x := by
      have : x + Complex.I • x = ((1 : ℂ) + Complex.I) • x := by rw [add_smul, one_smul]
      rw [this, hscale]
    have h2 : F (x - Complex.I • x) = ‖(1 : ℂ) - Complex.I‖ ^ 2 * F x := by
      have : x - Complex.I • x = ((1 : ℂ) - Complex.I) • x := by rw [sub_smul, one_smul]
      rw [this, hscale]
    have hnorm : ‖(1 : ℂ) + Complex.I‖ = ‖(1 : ℂ) - Complex.I‖ := by
      have hconj : star ((1 : ℂ) + Complex.I) = (1 : ℂ) - Complex.I := by
        simp [sub_eq_add_neg]
      rw [← hconj, norm_star]
    rw [h1, h2, hnorm]
    ring
  unfold complexPolar
  rw [hRxx, hRI]
  simp

/-- **Jordan–von Neumann Hermitian polarization and positive operator reconstruction.**
Every nonnegative, quadratically homogeneous functional `F : H → ℝ` on a finite-dimensional
complex Hilbert space that satisfies the parallelogram law is represented by a positive
bounded linear operator `ρ : H →L[ℂ] H` via `(F x : ℂ) = ⟪x, ρ x⟫_ℂ`. -/
theorem exists_isPositive_of_parallelogram
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H]
    {F : H → ℝ}
    (hnonneg : ∀ x : H, 0 ≤ F x)
    (hscale : ∀ (c : ℂ) (x : H), F (c • x) = ‖c‖ ^ 2 * F x)
    (hpara : ∀ x y : H, F (x + y) + F (x - y) = 2 * F x + 2 * F y) :
    ∃ ρ : H →L[ℂ] H, ρ.IsPositive ∧ ∀ x : H, (F x : ℂ) = ⟪x, ρ x⟫_ℂ := by
  let b := stdOrthonormalBasis ℂ H
  let ρL : H →ₗ[ℂ] H :=
    { toFun := fun y ↦ ∑ i, complexPolar F (b i) y • b i
      map_add' := fun y₁ y₂ ↦ by
        simp only [complexPolar_add_right hpara, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c y ↦ by
        simp only [complexPolar_smul_right hnonneg hscale hpara, RingHom.id_apply, mul_smul,
          Finset.smul_sum] }
  let ρ : H →L[ℂ] H := ρL.toContinuousLinearMap
  have hinner_basis : ∀ (j : Fin (Module.finrank ℂ H)) (y : H),
      ⟪b j, ρ y⟫_ℂ = complexPolar F (b j) y := by
    intro j y
    change ⟪b j, ∑ i, complexPolar F (b i) y • b i⟫_ℂ = complexPolar F (b j) y
    rw [inner_sum]
    simp_rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero]
    simp
  have hinner : ∀ x y : H, ⟪x, ρ y⟫_ℂ = complexPolar F x y := by
    intro x y
    have hx : ∑ j, b.repr x j • b j = x := b.sum_repr x
    conv_lhs => rw [← hx]
    rw [sum_inner]
    simp_rw [inner_smul_left, hinner_basis]
    have hB : complexPolar F x y =
        ∑ j, (starRingEnd ℂ) (b.repr x j) * complexPolar F (b j) y := by
      rw [← star_star (complexPolar F x y), ← complexPolar_symm hscale x y]
      conv_lhs => rw [← hx]
      have hsum : ∀ (s : Finset (Fin (Module.finrank ℂ H))),
          complexPolar F y (∑ j ∈ s, b.repr x j • b j) =
            ∑ j ∈ s, b.repr x j * complexPolar F y (b j) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          unfold complexPolar
          rw [smul_zero, realPolar_zero_right]
          simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, complexPolar_add_right hpara,
            complexPolar_smul_right hnonneg hscale hpara, ih, Finset.sum_insert ha]
      rw [hsum, star_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_mul, mul_comm, complexPolar_symm hscale (b j) y, star_star]
      rfl
    exact hB.symm
  refine ⟨ρ, ?_, fun x ↦ ?_⟩
  · rw [ContinuousLinearMap.isPositive_iff_complex]
    intro x
    have hxx : ⟪ρ x, x⟫_ℂ = (F x : ℂ) := by
      rw [← inner_conj_symm, hinner, complexPolar_self hscale]
      simp
    rw [hxx]
    exact ⟨by simp, by simpa using hnonneg x⟩
  · rw [hinner, complexPolar_self hscale]

/-! ### Gleason's Complexification Lemma -/

private lemma real_plane_quadratic_formula {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {F : H → ℝ}
    (hnonneg : ∀ x : H, 0 ≤ F x)
    (hscale : ∀ (c : ℂ) (x : H), F (c • x) = ‖c‖ ^ 2 * F x)
    (hreal : ∀ x y : H, (⟪x, y⟫_ℂ).im = 0 → F (x + y) + F (x - y) = 2 * F x + 2 * F y)
    {u v : H} (huv : ⟪u, v⟫_ℂ = 0) (r₁ r₂ : ℝ) :
    F ((r₁ : ℂ) • u + (r₂ : ℂ) • v) =
      r₁ ^ 2 * F u + r₂ ^ 2 * F v + 2 * r₁ * r₂ * ((F (u + v) - F (u - v)) / 4) := by
  let G : ℝ × ℝ → ℝ := fun p ↦ F ((p.1 : ℂ) • u + (p.2 : ℂ) • v)
  have hG_nonneg : ∀ p : ℝ × ℝ, 0 ≤ G p := fun p ↦ hnonneg _
  have hG_scale : ∀ (r : ℝ) (p : ℝ × ℝ), G (r • p) = r ^ 2 * G p := by
    intro r p
    change F (((r * p.1 : ℝ) : ℂ) • u + ((r * p.2 : ℝ) : ℂ) • v) =
      r ^ 2 * F ((p.1 : ℂ) • u + (p.2 : ℂ) • v)
    have heq : ((r * p.1 : ℝ) : ℂ) • u + ((r * p.2 : ℝ) : ℂ) • v =
        (r : ℂ) • ((p.1 : ℂ) • u + (p.2 : ℂ) • v) := by
      push_cast
      rw [smul_add, smul_smul, smul_smul]
    rw [heq, hscale]
    simp [Complex.norm_real, sq_abs]
  have hG_para : ∀ p q : ℝ × ℝ, G (p + q) + G (p - q) = 2 * G p + 2 * G q := by
    intro p q
    have him : (⟪(p.1 : ℂ) • u + (p.2 : ℂ) • v, (q.1 : ℂ) • u + (q.2 : ℂ) • v⟫_ℂ).im = 0 := by
      have hvu : ⟪v, u⟫_ℂ = 0 := by rw [← inner_conj_symm, huv, map_zero]
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, huv, hvu]
      simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    have h := hreal ((p.1 : ℂ) • u + (p.2 : ℂ) • v) ((q.1 : ℂ) • u + (q.2 : ℂ) • v) him
    have hadd : ((p.1 : ℂ) • u + (p.2 : ℂ) • v) + ((q.1 : ℂ) • u + (q.2 : ℂ) • v) =
        (((p + q).1 : ℝ) : ℂ) • u + (((p + q).2 : ℝ) : ℂ) • v := by
      simp only [Prod.fst_add, Prod.snd_add, Complex.ofReal_add, add_smul]
      abel
    have hsub : ((p.1 : ℂ) • u + (p.2 : ℂ) • v) - ((q.1 : ℂ) • u + (q.2 : ℂ) • v) =
        (((p - q).1 : ℝ) : ℂ) • u + (((p - q).2 : ℝ) : ℂ) • v := by
      simp only [Prod.fst_sub, Prod.snd_sub, Complex.ofReal_sub, sub_smul]
      abel
    rw [hadd, hsub] at h
    exact h
  have hsplit : (r₁, r₂) = r₁ • ((1 : ℝ), (0 : ℝ)) + r₂ • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hstep := quad_add_eq_of_parallelogram hG_para
    (r₁ • ((1 : ℝ), (0 : ℝ))) (r₂ • ((0 : ℝ), (1 : ℝ)))
  rw [← hsplit, hG_scale, hG_scale,
    realPolar_smul_right hG_nonneg hG_scale hG_para,
    realPolar_symm hG_scale,
    realPolar_smul_right hG_nonneg hG_scale hG_para,
    realPolar_symm hG_scale] at hstep
  have hG10 : G (1, 0) = F u := by simp [G]
  have hG01 : G (0, 1) = F v := by simp [G]
  have hR : realPolar G (1, 0) (0, 1) = (F (u + v) - F (u - v)) / 4 := by
    unfold realPolar G
    simp [sub_eq_add_neg]
  rw [hG10, hG01, hR] at hstep
  change G (r₁, r₂) = _
  linarith

private lemma cross_even_identity {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {F : H → ℝ}
    (hscale : ∀ (c : ℂ) (x : H), F (c • x) = ‖c‖ ^ 2 * F x)
    (hreal : ∀ x y : H, (⟪x, y⟫_ℂ).im = 0 → F (x + y) + F (x - y) = 2 * F x + 2 * F y)
    {e₁ e₂ : H} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫_ℂ = 0) (γ : ℝ) :
    let c : ℝ → ℝ := fun θ ↦
      (F (e₁ + Complex.exp ((θ : ℂ) * Complex.I) • e₂) -
        F (e₁ - Complex.exp ((θ : ℂ) * Complex.I) • e₂)) / 4
    c γ + c (-γ) = 2 * c 0 * Real.cos γ := by
  intro c
  have hF_add : ∀ θ : ℝ,
      F (e₁ + Complex.exp ((θ : ℂ) * Complex.I) • e₂) = F e₁ + F e₂ + 2 * c θ := by
    intro θ
    have him : (⟪e₁, Complex.exp ((θ : ℂ) * Complex.I) • e₂⟫_ℂ).im = 0 := by
      rw [inner_smul_right, h12, mul_zero, Complex.zero_im]
    have hp := hreal e₁ (Complex.exp ((θ : ℂ) * Complex.I) • e₂) him
    rw [hscale, Complex.norm_exp_ofReal_mul_I] at hp
    dsimp only [c]
    linarith
  have hF_sub0 : F (e₁ - e₂) = F e₁ + F e₂ - 2 * c 0 := by
    have him : (⟪e₁, e₂⟫_ℂ).im = 0 := by rw [h12, Complex.zero_im]
    have hp := hreal e₁ e₂ him
    have hc0 : c 0 = (F (e₁ + e₂) - F (e₁ - e₂)) / 4 := by simp [c]
    linarith
  set s : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  have hs_norm : ‖s‖ ^ 2 = (1 / 2 : ℝ) := by
    dsimp only [s]
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  set u : H := s • (e₁ + e₂)
  set v : H := s • (-e₁ + e₂)
  have huv : ⟪u, v⟫_ℂ = 0 := by
    have h21 : ⟪e₂, e₁⟫_ℂ = 0 := by rw [← inner_conj_symm, h12, map_zero]
    simp only [u, v, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      inner_neg_right, inner_self_eq_norm_sq_to_K, he₁, he₂, h12, h21]
    ring
  set a : ℝ := Real.cos (γ / 2)
  set b : ℝ := Real.sin (γ / 2)
  have him : (⟪(a : ℂ) • u, ((b : ℂ) * Complex.I) • v⟫_ℂ).im = 0 := by
    rw [inner_smul_left, inner_smul_right, huv, mul_zero, mul_zero, Complex.zero_im]
  have hpara := hreal ((a : ℂ) • u) (((b : ℂ) * Complex.I) • v) him
  have hexp_pos : (a : ℂ) + (b : ℂ) * Complex.I = Complex.exp (((γ / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I]
    simp [a, b, Complex.ofReal_cos, Complex.ofReal_sin]
  have hexp_neg : (a : ℂ) - (b : ℂ) * Complex.I =
      Complex.exp (((-(γ / 2) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I]
    simp [a, b, Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]
  have hlhs1 : (a : ℂ) • u + ((b : ℂ) * Complex.I) • v =
      (s * Complex.exp (((-(γ / 2) : ℝ) : ℂ) * Complex.I)) •
        (e₁ + Complex.exp ((γ : ℂ) * Complex.I) • e₂) := by
    have hmul : Complex.exp (((-(γ / 2) : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((γ : ℂ) * Complex.I) =
        Complex.exp (((γ / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [u, v, smul_add, smul_neg, smul_smul]
    rw [mul_assoc s, hmul, ← hexp_pos, ← hexp_neg]
    module
  have hlhs2 : (a : ℂ) • u - ((b : ℂ) * Complex.I) • v =
      (s * Complex.exp (((γ / 2 : ℝ) : ℂ) * Complex.I)) •
        (e₁ + Complex.exp (((-γ : ℝ) : ℂ) * Complex.I) • e₂) := by
    have hmul : Complex.exp (((γ / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-γ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-(γ / 2) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [u, v, smul_add, smul_neg, smul_smul]
    rw [mul_assoc s, hmul, ← hexp_pos, ← hexp_neg]
    module
  rw [hlhs1, hlhs2, hscale, hscale, norm_mul, norm_mul, mul_pow, mul_pow,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, hs_norm,
    hF_add γ, hF_add (-γ)] at hpara
  have hFu : F ((a : ℂ) • u) = a ^ 2 * (1 / 2) * (F e₁ + F e₂ + 2 * c 0) := by
    rw [hscale]
    simp only [u, hscale, hs_norm, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h0 := hF_add 0
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at h0
    rw [h0]
    ring
  have hFv : F (((b : ℂ) * Complex.I) • v) = b ^ 2 * (1 / 2) * (F e₁ + F e₂ - 2 * c 0) := by
    rw [hscale]
    simp only [v, hscale, hs_norm, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, sq_abs]
    have hneg : F (-e₁ + e₂) = F (e₁ - e₂) := by
      have : -e₁ + e₂ = -(e₁ - e₂) := by abel
      rw [this, quad_neg_of_scale (realScale_of_complexScale hscale)]
    rw [hneg, hF_sub0]
    ring
  rw [hFu, hFv] at hpara
  have htrig1 : a ^ 2 + b ^ 2 = 1 := by
    dsimp only [a, b]
    exact Real.cos_sq_add_sin_sq (γ / 2)
  have htrig2 : a ^ 2 - b ^ 2 = Real.cos γ := by
    dsimp only [a, b]
    have h := Real.cos_two_mul' (γ / 2)
    have h2 : 2 * (γ / 2) = γ := by ring
    rw [h2] at h
    exact h.symm
  linear_combination hpara + (F e₁ + F e₂) * htrig1 + 2 * c 0 * htrig2

private lemma orthonormal_pair_formula {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {F : H → ℝ}
    (hnonneg : ∀ x : H, 0 ≤ F x)
    (hscale : ∀ (c : ℂ) (x : H), F (c • x) = ‖c‖ ^ 2 * F x)
    (hreal : ∀ x y : H, (⟪x, y⟫_ℂ).im = 0 → F (x + y) + F (x - y) = 2 * F x + 2 * F y)
    {e₁ e₂ : H} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫_ℂ = 0) :
    ∃ α β : ℝ, ∀ a b : ℂ,
      F (a • e₁ + b • e₂) =
        ‖a‖ ^ 2 * F e₁ + ‖b‖ ^ 2 * F e₂ +
          2 * (α * (star a * b).re + β * (star a * b).im) := by
  let c : ℝ → ℝ := fun θ ↦
    (F (e₁ + Complex.exp ((θ : ℂ) * Complex.I) • e₂) -
      F (e₁ - Complex.exp ((θ : ℂ) * Complex.I) • e₂)) / 4
  have heven : ∀ γ : ℝ, c γ + c (-γ) = 2 * c 0 * Real.cos γ :=
    fun γ ↦ cross_even_identity hscale hreal he₁ he₂ h12 γ
  have hshift : ∀ γ : ℝ,
      c (γ + Real.pi / 2) + c (-γ + Real.pi / 2) = 2 * c (Real.pi / 2) * Real.cos γ := by
    intro γ
    have he₂' : ‖Complex.I • e₂‖ = 1 := by rw [norm_smul, Complex.norm_I, one_mul, he₂]
    have h12' : ⟪e₁, Complex.I • e₂⟫_ℂ = 0 := by rw [inner_smul_right, h12, mul_zero]
    have h := cross_even_identity hscale hreal he₁ he₂' h12' γ
    have hEq : ∀ θ : ℝ,
        Complex.exp ((θ : ℂ) * Complex.I) • (Complex.I • e₂) =
          Complex.exp (((θ + Real.pi / 2 : ℝ) : ℂ) * Complex.I) • e₂ := by
      intro θ
      rw [smul_smul]
      congr 1
      have hI : Complex.I = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.exp_mul_I]
        simp
      conv_lhs => arg 2; rw [hI]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simpa only [c, hEq, zero_add] using h
  have hpi : ∀ θ : ℝ, c (θ + Real.pi) = -c θ := by
    intro θ
    dsimp only [c]
    have hexp : Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) =
        -Complex.exp ((θ : ℂ) * Complex.I) := by
      have : ((θ + Real.pi : ℝ) : ℂ) * Complex.I =
          (θ : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    rw [hexp, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg]
    ring
  have hc_trig : ∀ γ : ℝ, c γ = c 0 * Real.cos γ + c (Real.pi / 2) * Real.sin γ := by
    intro γ
    have h1 := heven γ
    have h2 := hshift (γ - Real.pi / 2)
    have ha1 : γ - Real.pi / 2 + Real.pi / 2 = γ := by ring
    have ha2 : -(γ - Real.pi / 2) + Real.pi / 2 = -γ + Real.pi := by ring
    rw [ha1, ha2, hpi (-γ)] at h2
    have hcos : Real.cos (γ - Real.pi / 2) = Real.sin γ := by
      rw [← Real.cos_neg, neg_sub, Real.cos_pi_div_two_sub]
    rw [hcos] at h2
    linarith
  refine ⟨c 0, c (Real.pi / 2), fun a b ↦ ?_⟩
  by_cases ha : a = 0
  · subst ha
    simp [hscale]
  · set u : ℂ := a / (‖a‖ : ℂ)
    have hna : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_ne_zero_iff.mpr ha]
    have hu_mul_star : u * star u = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]
      simp
    set w : ℂ := b * star u
    have hpull : a • e₁ + b • e₂ = u • ((‖a‖ : ℂ) • e₁ + w • e₂) := by
      rw [smul_add, smul_smul, smul_smul]
      have h1 : u * (‖a‖ : ℂ) = a := div_mul_cancel₀ a hna
      have h2 : u * w = b := by
        dsimp only [w]
        rw [← mul_assoc, mul_comm u b, mul_assoc, hu_mul_star, mul_one]
      rw [h1, h2]
    rw [hpull, hscale, hu_norm, one_pow, one_mul]
    have hw : w = (‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I w).symm
    have hplane := real_plane_quadratic_formula hnonneg hscale hreal
      (u := e₁) (v := Complex.exp ((w.arg : ℂ) * Complex.I) • e₂)
      (by rw [inner_smul_right, h12, mul_zero]) ‖a‖ ‖w‖
    have hrew : (‖a‖ : ℂ) • e₁ + w • e₂ =
        (‖a‖ : ℂ) • e₁ + (‖w‖ : ℂ) • (Complex.exp ((w.arg : ℂ) * Complex.I) • e₂) := by
      rw [smul_smul, ← hw]
    rw [hrew, hplane, hscale, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
    have hnorm_w : ‖w‖ = ‖b‖ := by
      simp [w, hu_norm]
    have hstar_ab : (‖a‖ : ℂ) * w = star a * b := by
      dsimp only [w, u]
      rw [Complex.star_def, map_div₀, Complex.conj_ofReal]
      have : (‖a‖ : ℂ) * (b * ((starRingEnd ℂ) a / (‖a‖ : ℂ))) = (starRingEnd ℂ) a * b := by
        field_simp [hna]
      simpa [Complex.star_def] using this
    have hre : ‖a‖ * ‖w‖ * Real.cos w.arg = (star a * b).re := by
      have h1 : ‖w‖ * Real.cos w.arg = w.re := by
        have := congr_arg Complex.re hw
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.exp_ofReal_mul_I_re] at this
        exact this.symm
      calc ‖a‖ * ‖w‖ * Real.cos w.arg = ‖a‖ * (‖w‖ * Real.cos w.arg) := by ring
        _ = ‖a‖ * w.re := by rw [h1]
        _ = ((‖a‖ : ℂ) * w).re := by simp
        _ = (star a * b).re := by rw [hstar_ab]
    have him : ‖a‖ * ‖w‖ * Real.sin w.arg = (star a * b).im := by
      have h1 : ‖w‖ * Real.sin w.arg = w.im := by
        have := congr_arg Complex.im hw
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.exp_ofReal_mul_I_im] at this
        exact this.symm
      calc ‖a‖ * ‖w‖ * Real.sin w.arg = ‖a‖ * (‖w‖ * Real.sin w.arg) := by ring
        _ = ‖a‖ * w.im := by rw [h1]
        _ = ((‖a‖ : ℂ) * w).im := by simp
        _ = (star a * b).im := by rw [hstar_ab]
    have hc_val : (F (e₁ + Complex.exp ((w.arg : ℂ) * Complex.I) • e₂) -
        F (e₁ - Complex.exp ((w.arg : ℂ) * Complex.I) • e₂)) / 4 = c w.arg := rfl
    rw [hc_val, hc_trig w.arg, hnorm_w]
    rw [← hnorm_w] at *
    linear_combination 2 * c 0 * hre + 2 * c (Real.pi / 2) * him

/-- **Gleason's complexification lemma.**
If a nonnegative, quadratically homogeneous functional `F : H → ℝ` on a complex inner product
space satisfies the parallelogram law on every pair of vectors whose inner product is real,
then `F` satisfies the parallelogram law on all pairs of vectors in `H`. -/
theorem parallelogram_of_real_inner_parallelogram
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {F : H → ℝ}
    (hnonneg : ∀ x : H, 0 ≤ F x)
    (hscale : ∀ (c : ℂ) (x : H), F (c • x) = ‖c‖ ^ 2 * F x)
    (hreal : ∀ x y : H, (⟪x, y⟫_ℂ).im = 0 → F (x + y) + F (x - y) = 2 * F x + 2 * F y) :
    ∀ x y : H, F (x + y) + F (x - y) = 2 * F x + 2 * F y := by
  intro x y
  by_cases hx : x = 0
  · subst hx
    simp [quad_zero_of_scale (realScale_of_complexScale hscale),
      quad_neg_of_scale (realScale_of_complexScale hscale)]
    ring
  · set e₁ : H := ((‖x‖ : ℂ)⁻¹) • x
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have he₁ : ‖e₁‖ = 1 := by
      simp [e₁, norm_smul, hnx]
    have hx_eq : x = (‖x‖ : ℂ) • e₁ := by
      simp [e₁, smul_smul, Complex.ofReal_ne_zero.mpr hnx]
    set y' : H := y - ⟪e₁, y⟫_ℂ • e₁
    by_cases hy' : y' = 0
    · have hy_eq : y = (⟪e₁, y⟫_ℂ * (‖x‖ : ℂ)⁻¹) • x := by
        have hy1 : y = ⟪e₁, y⟫_ℂ • e₁ := sub_eq_zero.mp hy'
        calc y = ⟪e₁, y⟫_ℂ • e₁ := hy1
          _ = (⟪e₁, y⟫_ℂ * (‖x‖ : ℂ)⁻¹) • x := by simp only [e₁, smul_smul]
      set c : ℂ := ⟪e₁, y⟫_ℂ * (‖x‖ : ℂ)⁻¹
      have h1 : x + y = (1 + c) • x := by rw [hy_eq, add_smul, one_smul]
      have h2 : x - y = (1 - c) • x := by rw [hy_eq, sub_smul, one_smul]
      rw [h1, h2, hy_eq, hscale, hscale, hscale]
      have hnorm : ‖(1 : ℂ) + c‖ ^ 2 + ‖(1 : ℂ) - c‖ ^ 2 = 2 + 2 * ‖c‖ ^ 2 := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp
        ring
      linear_combination F x * hnorm
    · set e₂ : H := ((‖y'‖ : ℂ)⁻¹) • y'
      have hny' : ‖y'‖ ≠ 0 := norm_ne_zero_iff.mpr hy'
      have he₂ : ‖e₂‖ = 1 := by
        simp [e₂, norm_smul, hny']
      have h12 : ⟪e₁, e₂⟫_ℂ = 0 := by
        simp only [e₂, y', inner_smul_right, inner_sub_right, inner_self_eq_norm_sq_to_K, he₁]
        push_cast
        ring
      have hy_eq : y = ⟪e₁, y⟫_ℂ • e₁ + (‖y'‖ : ℂ) • e₂ := by
        have hy'eq : (‖y'‖ : ℂ) • e₂ = y' := by
          simp [e₂, smul_smul, Complex.ofReal_ne_zero.mpr hny']
        rw [hy'eq]
        dsimp only [y']
        abel
      obtain ⟨α, β, hform⟩ := orthonormal_pair_formula hnonneg hscale hreal he₁ he₂ h12
      set a₁ : ℂ := (‖x‖ : ℂ)
      set b₁ : ℂ := 0
      set a₂ : ℂ := ⟪e₁, y⟫_ℂ
      set b₂ : ℂ := (‖y'‖ : ℂ)
      have hx' : x = a₁ • e₁ + b₁ • e₂ := by simp [a₁, b₁, ← hx_eq]
      have hxy_add : x + y = (a₁ + a₂) • e₁ + (b₁ + b₂) • e₂ := by
        rw [hx', hy_eq]
        module
      have hxy_sub : x - y = (a₁ - a₂) • e₁ + (b₁ - b₂) • e₂ := by
        rw [hx', hy_eq]
        module
      rw [hxy_add, hxy_sub, hform, hform]
      conv_rhs => rw [hx', hy_eq, hform, hform]
      have hpa : ‖a₁ + a₂‖ ^ 2 + ‖a₁ - a₂‖ ^ 2 = 2 * ‖a₁‖ ^ 2 + 2 * ‖a₂‖ ^ 2 := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp
        ring
      have hpb : ‖b₁ + b₂‖ ^ 2 + ‖b₁ - b₂‖ ^ 2 = 2 * ‖b₁‖ ^ 2 + 2 * ‖b₂‖ ^ 2 := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp
        ring
      have hcross : star (a₁ + a₂) * (b₁ + b₂) + star (a₁ - a₂) * (b₁ - b₂) =
          2 * (star a₁ * b₁) + 2 * (star a₂ * b₂) := by
        simp only [star_add, star_sub]
        ring
      have hcre : (star (a₁ + a₂) * (b₁ + b₂)).re + (star (a₁ - a₂) * (b₁ - b₂)).re =
          2 * (star a₁ * b₁).re + 2 * (star a₂ * b₂).re := by
        have := congr_arg Complex.re hcross
        simpa using this
      have hcim : (star (a₁ + a₂) * (b₁ + b₂)).im + (star (a₁ - a₂) * (b₁ - b₂)).im =
          2 * (star a₁ * b₁).im + 2 * (star a₂ * b₂).im := by
        have := congr_arg Complex.im hcross
        simpa using this
      linear_combination F e₁ * hpa + F e₂ * hpb + 2 * α * hcre + 2 * β * hcim

/-! ### Homogeneous Quadratic Extension of a Projection Measure and Trace Dictionary -/

section ProjMeasureQuad

/-- The homogeneous quadratic extension of a function `μ` on `*`-projections of `H`:
`projMeasureQuad μ 0 = 0`, and for `v ≠ 0`, `projMeasureQuad μ v = ‖v‖ ^ 2 * μ P_v`,
where `P_v` is the rank-one orthogonal projection onto `ℂ ∙ v`. -/
def projMeasureQuad
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ) (v : H) : ℝ :=
  @dite ℝ (v = 0) (Classical.propDecidable _) (fun _ ↦ 0) fun hv ↦
    ‖v‖ ^ 2 *
      μ ⟨InnerProductSpace.rankOne ℂ (((‖v‖ : ℂ)⁻¹) • v) (((‖v‖ : ℂ)⁻¹) • v),
        InnerProductSpace.isStarProjection_rankOne_self
          (by simp [norm_smul, norm_ne_zero_iff.mpr hv])⟩

/-- Explicit defining formula for `projMeasureQuad`. -/
theorem projMeasureQuad_def
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ) (v : H) :
    projMeasureQuad μ v =
      @dite ℝ (v = 0) (Classical.propDecidable _) (fun _ ↦ 0) fun hv ↦
        ‖v‖ ^ 2 *
          μ ⟨InnerProductSpace.rankOne ℂ (((‖v‖ : ℂ)⁻¹) • v) (((‖v‖ : ℂ)⁻¹) • v),
            InnerProductSpace.isStarProjection_rankOne_self
              (by simp [norm_smul, norm_ne_zero_iff.mpr hv])⟩ := by
  unfold projMeasureQuad; rfl

/-- `projMeasureQuad μ` vanishes at `0`. -/
@[simp]
theorem projMeasureQuad_zero
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ) :
    projMeasureQuad μ 0 = 0 := by
  simp [projMeasureQuad_def]

/-- `projMeasureQuad μ` is nonnegative whenever `μ` is nonnegative. -/
theorem projMeasureQuad_nonneg
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ}
    (hnonneg : ∀ p, 0 ≤ μ p) (v : H) :
    0 ≤ projMeasureQuad μ v := by
  rw [projMeasureQuad_def]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (sq_nonneg _) (hnonneg _)

/-- `projMeasureQuad μ` is quadratically homogeneous under complex scalar multiplication. -/
@[simp]
theorem projMeasureQuad_smul
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ) (c : ℂ) (v : H) :
    projMeasureQuad μ (c • v) = ‖c‖ ^ 2 * projMeasureQuad μ v := by
  by_cases hc : c = 0
  · subst hc
    simp
  · by_cases hv : v = 0
    · subst hv
      simp
    · have hcv : c • v ≠ 0 := smul_ne_zero hc hv
      simp only [projMeasureQuad_def, hcv, hv, ↓reduceDIte]
      have hproj :
          InnerProductSpace.rankOne ℂ (((‖c • v‖ : ℂ)⁻¹) • (c • v))
            (((‖c • v‖ : ℂ)⁻¹) • (c • v)) =
          InnerProductSpace.rankOne ℂ (((‖v‖ : ℂ)⁻¹) • v) (((‖v‖ : ℂ)⁻¹) • v) := by
        set ζ : ℂ := c * ((‖c‖ : ℂ)⁻¹)
        have hnc : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
        have hζ_mul : ζ * star ζ = 1 := by
          dsimp only [ζ]
          rw [Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal]
          have hcc : c * (starRingEnd ℂ) c = (‖c‖ : ℂ) ^ 2 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast
            rfl
          calc (c * (‖c‖ : ℂ)⁻¹) * ((starRingEnd ℂ) c * (‖c‖ : ℂ)⁻¹)
              = (c * (starRingEnd ℂ) c) * ((‖c‖ : ℂ)⁻¹ * (‖c‖ : ℂ)⁻¹) := by ring
            _ = (‖c‖ : ℂ) ^ 2 * ((‖c‖ : ℂ)⁻¹ * (‖c‖ : ℂ)⁻¹) := by rw [hcc]
            _ = 1 := by field_simp [hnc]
        have hvec : ((‖c • v‖ : ℂ)⁻¹) • (c • v) = ζ • (((‖v‖ : ℂ)⁻¹) • v) := by
          rw [norm_smul, Complex.ofReal_mul, mul_inv, smul_smul, smul_smul]
          congr 1
          dsimp only [ζ]
          ring
        ext z
        simp only [hvec, InnerProductSpace.rankOne_apply, inner_smul_left, smul_smul]
        congr 1
        rw [map_mul]
        have h1 : (starRingEnd ℂ) ζ * ζ = 1 := by rw [mul_comm]; exact hζ_mul
        linear_combination ((starRingEnd ℂ) ((‖v‖ : ℂ)⁻¹) * ⟪v, z⟫_ℂ * (‖v‖ : ℂ)⁻¹) * h1
      have hsub :
          (⟨InnerProductSpace.rankOne ℂ (((‖c • v‖ : ℂ)⁻¹) • (c • v))
            (((‖c • v‖ : ℂ)⁻¹) • (c • v)),
            InnerProductSpace.isStarProjection_rankOne_self
              (by rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
                inv_mul_cancel₀ (norm_ne_zero_iff.mpr hcv)])⟩ :
            {p : H →L[ℂ] H // IsStarProjection p}) =
          ⟨InnerProductSpace.rankOne ℂ (((‖v‖ : ℂ)⁻¹) • v) (((‖v‖ : ℂ)⁻¹) • v),
            InnerProductSpace.isStarProjection_rankOne_self
              (by simp [norm_smul, norm_ne_zero_iff.mpr hv])⟩ :=
        Subtype.ext hproj
      rw [hsub, norm_smul, mul_pow, mul_assoc]

/-- On unit vectors, `projMeasureQuad μ` agrees with `μ` on the rank-one projection. -/
theorem projMeasureQuad_of_norm_eq_one
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ) {v : H} (hv : ‖v‖ = 1) :
    projMeasureQuad μ v =
      μ ⟨InnerProductSpace.rankOne ℂ v v,
        InnerProductSpace.isStarProjection_rankOne_self hv⟩ := by
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, norm_zero] at hv
    exact zero_ne_one hv
  simp only [projMeasureQuad_def, hv0, ↓reduceDIte]
  have hsub :
      (⟨InnerProductSpace.rankOne ℂ (((‖v‖ : ℂ)⁻¹) • v) (((‖v‖ : ℂ)⁻¹) • v),
        InnerProductSpace.isStarProjection_rankOne_self
          (by simp [norm_smul, norm_ne_zero_iff.mpr hv0])⟩ :
        {p : H →L[ℂ] H // IsStarProjection p}) =
      ⟨InnerProductSpace.rankOne ℂ v v,
        InnerProductSpace.isStarProjection_rankOne_self hv⟩ := by
    apply Subtype.ext
    simp [hv]
  rw [hsub, hv]
  ring

private lemma exists_orthonormal_triple_from_one
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (hdim : 3 ≤ Module.finrank ℂ H) {e₀ : H} (he₀ : ‖e₀‖ = 1) :
    ∃ e : Fin 3 → H, Orthonormal ℂ e ∧ e 0 = e₀ := by
  let U : Submodule ℂ H := Submodule.span ℂ {e₀}
  have hfinU : Module.finrank ℂ U ≤ 1 := by
    have he0 : e₀ ≠ 0 := by intro h; rw [h, norm_zero] at he₀; norm_num at he₀
    exact (finrank_span_singleton he0).le
  have hadd : Module.finrank ℂ U + Module.finrank ℂ Uᗮ = Module.finrank ℂ H :=
    Submodule.finrank_add_finrank_orthogonal U
  have hfinUorth : 2 ≤ Module.finrank ℂ Uᗮ := by omega
  let b := stdOrthonormalBasis ℂ Uᗮ
  let e₁ : H := (b ⟨0, by omega⟩ : H)
  let e₂ : H := (b ⟨1, by omega⟩ : H)
  refine ⟨![e₀, e₁, e₂], ?_, rfl⟩
  have h10 : ⟪e₀, e₁⟫_ℂ = 0 := by
    have hmem : (b ⟨0, by omega⟩ : H) ∈ Uᗮ := (b ⟨0, by omega⟩).2
    rw [Submodule.mem_orthogonal] at hmem
    exact hmem e₀ (Submodule.subset_span (Set.mem_singleton e₀))
  have h20 : ⟪e₀, e₂⟫_ℂ = 0 := by
    have hmem : (b ⟨1, by omega⟩ : H) ∈ Uᗮ := (b ⟨1, by omega⟩).2
    rw [Submodule.mem_orthogonal] at hmem
    exact hmem e₀ (Submodule.subset_span (Set.mem_singleton e₀))
  have h12 : ⟪e₁, e₂⟫_ℂ = 0 :=
    b.orthonormal.2 (show (⟨0, by omega⟩ : Fin (Module.finrank ℂ Uᗮ)) ≠ ⟨1, by omega⟩ by simp)
  have hne₁ : ‖e₁‖ = 1 := b.orthonormal.1 ⟨0, by omega⟩
  have hne₂ : ‖e₂‖ = 1 := b.orthonormal.1 ⟨1, by omega⟩
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [he₀, hne₁, hne₂, h10, h20, h12, inner_self_eq_norm_sq_to_K,
      ← inner_conj_symm]

private lemma exists_orthonormal_triple_from_two
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (hdim : 3 ≤ Module.finrank ℂ H) {e₀ e₁ : H}
    (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (h01 : ⟪e₀, e₁⟫_ℂ = 0) :
    ∃ e : Fin 3 → H, Orthonormal ℂ e ∧ e 0 = e₀ ∧ e 1 = e₁ := by
  classical
  let U : Submodule ℂ H := Submodule.span ℂ ({e₀, e₁} : Set H)
  have hfinU : Module.finrank ℂ U ≤ 2 := by
    calc Module.finrank ℂ U
        ≤ ({e₀, e₁} : Finset H).card := by
          simpa [U, Finset.coe_insert, Finset.coe_singleton] using
            finrank_span_le_card ({e₀, e₁} : Set H)
      _ ≤ 2 := by
          exact Finset.card_insert_le _ _ |>.trans (by simp)
  have hadd : Module.finrank ℂ U + Module.finrank ℂ Uᗮ = Module.finrank ℂ H :=
    Submodule.finrank_add_finrank_orthogonal U
  have hfinUorth : 1 ≤ Module.finrank ℂ Uᗮ := by omega
  let b := stdOrthonormalBasis ℂ Uᗮ
  let e₂ : H := (b ⟨0, by omega⟩ : H)
  refine ⟨![e₀, e₁, e₂], ?_, rfl, rfl⟩
  have h02 : ⟪e₀, e₂⟫_ℂ = 0 := by
    have hmem : (b ⟨0, by omega⟩ : H) ∈ Uᗮ := (b ⟨0, by omega⟩).2
    rw [Submodule.mem_orthogonal] at hmem
    exact hmem e₀ (Submodule.subset_span (by simp))
  have h12 : ⟪e₁, e₂⟫_ℂ = 0 := by
    have hmem : (b ⟨0, by omega⟩ : H) ∈ Uᗮ := (b ⟨0, by omega⟩).2
    rw [Submodule.mem_orthogonal] at hmem
    exact hmem e₁ (Submodule.subset_span (by simp))
  have hne₂ : ‖e₂‖ = 1 := b.orthonormal.1 ⟨0, by omega⟩
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [he₀, he₁, hne₂, h01, h02, h12, inner_self_eq_norm_sq_to_K,
      ← inner_conj_symm]

/-- Any two vectors `x, y` with real inner product in a finite-dimensional complex Hilbert space
of dimension at least `3` lie in the real linear span of the first two vectors of some
orthonormal triple `e : Fin 3 → H`. -/
theorem exists_orthonormal_triple_containing_real_pair
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (hdim : 3 ≤ Module.finrank ℂ H) {x y : H} (hxy : (⟪x, y⟫_ℂ).im = 0) :
    ∃ (e : Fin 3 → H), Orthonormal ℂ e ∧
      ∃ (a₀ a₁ b₀ b₁ : ℝ),
        x = (a₀ : ℂ) • e 0 + (a₁ : ℂ) • e 1 ∧
        y = (b₀ : ℂ) • e 0 + (b₁ : ℂ) • e 1 := by
  by_cases hx : x = 0
  · subst hx
    by_cases hy : y = 0
    · subst hy
      let b := stdOrthonormalBasis ℂ H
      refine ⟨fun i ↦ b ⟨i.1, by omega⟩, ?_, 0, 0, 0, 0, by simp, by simp⟩
      rw [orthonormal_iff_ite]
      intro i j
      have h := (orthonormal_iff_ite.mp b.orthonormal) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
      simpa [Fin.ext_iff] using h
    · set e₀ : H := ((‖y‖ : ℂ)⁻¹) • y
      have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
      have he₀ : ‖e₀‖ = 1 := by simp [e₀, norm_smul, hny]
      obtain ⟨e, he, h0⟩ := exists_orthonormal_triple_from_one hdim he₀
      refine ⟨e, he, 0, 0, ‖y‖, 0, by simp, ?_⟩
      simp [h0, e₀, smul_smul, Complex.ofReal_ne_zero.mpr hny]
  · set e₀ : H := ((‖x‖ : ℂ)⁻¹) • x
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, norm_smul, hnx]
    have hx_eq : x = (‖x‖ : ℂ) • e₀ := by
      simp [e₀, smul_smul, Complex.ofReal_ne_zero.mpr hnx]
    set c : ℂ := ⟪e₀, y⟫_ℂ
    have hc_im : c.im = 0 := by
      simp only [c, e₀, inner_smul_left, map_inv₀, Complex.conj_ofReal]
      rw [Complex.mul_im]
      simp [hxy]
    have hc_eq : c = (c.re : ℂ) := by
      apply Complex.ext <;> simp [hc_im]
    set y' : H := y - c • e₀
    by_cases hy' : y' = 0
    · obtain ⟨e, he, h0⟩ := exists_orthonormal_triple_from_one hdim he₀
      refine ⟨e, he, ‖x‖, 0, c.re, 0, ?_, ?_⟩
      · rw [h0]; simp [← hx_eq]
      · have hy1 : y = c • e₀ := sub_eq_zero.mp hy'
        rw [h0, ← hc_eq, ← hy1]; simp
    · set e₁ : H := ((‖y'‖ : ℂ)⁻¹) • y'
      have hny' : ‖y'‖ ≠ 0 := norm_ne_zero_iff.mpr hy'
      have he₁ : ‖e₁‖ = 1 := by simp [e₁, norm_smul, hny']
      have h01 : ⟪e₀, e₁⟫_ℂ = 0 := by
        simp only [e₁, y', c, inner_smul_right, inner_sub_right,
          inner_self_eq_norm_sq_to_K, he₀]
        push_cast
        ring
      obtain ⟨e, he, h0, h1⟩ := exists_orthonormal_triple_from_two hdim he₀ he₁ h01
      refine ⟨e, he, ‖x‖, 0, c.re, ‖y'‖, ?_, ?_⟩
      · rw [h0]; simp [← hx_eq]
      · have hy'eq : (‖y'‖ : ℂ) • e₁ = y' := by
          simp [e₁, smul_smul, Complex.ofReal_ne_zero.mpr hny']
        rw [h0, h1, hy'eq, ← hc_eq]
        dsimp only [y']
        abel

private lemma projMeasure_sum_of_pairwise_orth
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ}
    (hadd : ∀ (p q : {p : H →L[ℂ] H // IsStarProjection p}) (hpq : p.1 * q.1 = 0),
      μ ⟨p.1 + q.1, p.2.add q.2 hpq⟩ = μ p + μ q)
    {ι : Type*} (s : Finset ι) (q : ι → H →L[ℂ] H)
    (hq : ∀ i, IsStarProjection (q i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → q i * q j = 0) :
    ∃ hsum : IsStarProjection (∑ i ∈ s, q i),
      μ ⟨∑ i ∈ s, q i, hsum⟩ = ∑ i ∈ s, μ ⟨q i, hq i⟩ := by
  classical
  have hzero : μ ⟨0, IsStarProjection.zero _⟩ = 0 := by
    have h0 := hadd ⟨0, IsStarProjection.zero _⟩ ⟨0, IsStarProjection.zero _⟩ (mul_zero 0)
    have hsub : (⟨0 + 0, (IsStarProjection.zero _).add (IsStarProjection.zero _) (mul_zero 0)⟩ :
        {p : H →L[ℂ] H // IsStarProjection p}) = ⟨0, IsStarProjection.zero _⟩ := by
      apply Subtype.ext; simp
    rw [hsub] at h0
    linarith
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    simpa using hzero
  | insert a t ha ih =>
    have hortht : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → q i * q j = 0 :=
      fun i hi j hj hij ↦
        horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    obtain ⟨hsumt, hμt⟩ := ih hortht
    have hqa : IsStarProjection (q a) := hq a
    have hmul : q a * (∑ i ∈ t, q i) = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      exact horth a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi)
        (fun h ↦ ha (h ▸ hi))
    refine ⟨by rw [Finset.sum_insert ha]; exact hqa.add hsumt hmul, ?_⟩
    have hstep := hadd ⟨q a, hqa⟩ ⟨∑ i ∈ t, q i, hsumt⟩ hmul
    have hsub : (⟨∑ i ∈ insert a t, q i,
        by rw [Finset.sum_insert ha]; exact hqa.add hsumt hmul⟩ :
        {p : H →L[ℂ] H // IsStarProjection p}) =
        ⟨q a + ∑ i ∈ t, q i, hqa.add hsumt hmul⟩ := by
      apply Subtype.ext
      exact Finset.sum_insert ha
    rw [hsub, hstep, hμt, Finset.sum_insert ha]

/-- Restricting `projMeasureQuad μ` along an orthonormal triple `e : Fin 3 → H` produces a
nonnegative, even frame function on the unit sphere `S² ⊂ ℝ³` whose sum over every orthonormal
triple in `ℝ³` equals
`projMeasureQuad μ (e 0) + projMeasureQuad μ (e 1) + projMeasureQuad μ (e 2)`. -/
theorem projMeasureQuad_sum_orthonormal_triple
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ}
    (hnonneg : ∀ p, 0 ≤ μ p)
    (hadd : ∀ (p q : {p : H →L[ℂ] H // IsStarProjection p}) (hpq : p.1 * q.1 = 0),
      μ ⟨p.1 + q.1, p.2.add q.2 hpq⟩ = μ p + μ q)
    {e : Fin 3 → H} (he : Orthonormal ℂ e) :
    let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
      fun u ↦ projMeasureQuad μ (∑ i : Fin 3, (u.1 i : ℂ) • e i)
    (∀ u, 0 ≤ f u) ∧
    (∀ u, f ⟨-u.1, by simp⟩ = f u) ∧
    (∀ (u₁ u₂ u₃ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ⟪u₁.1, u₂.1⟫_ℝ = 0 → ⟪u₁.1, u₃.1⟫_ℝ = 0 → ⟪u₂.1, u₃.1⟫_ℝ = 0 →
      f u₁ + f u₂ + f u₃ =
        projMeasureQuad μ (e 0) + projMeasureQuad μ (e 1) + projMeasureQuad μ (e 2)) := by
  intro f
  refine ⟨fun u ↦ projMeasureQuad_nonneg hnonneg _, fun u ↦ ?_, fun u₁ u₂ u₃ h12 h13 h23 ↦ ?_⟩
  · have hneg : (∑ i : Fin 3, ((-u.1) i : ℂ) • e i) =
        (-1 : ℂ) • (∑ i : Fin 3, (u.1 i : ℂ) • e i) := by
      simp [Finset.smul_sum]
    dsimp only [f]
    rw [hneg, projMeasureQuad_smul]
    simp
  · let u : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![u₁.1, u₂.1, u₃.1]
    have hu_inner : ∀ j k : Fin 3, ⟪u j, u k⟫_ℝ = if j = k then 1 else 0 := by
      have hu1 : ‖u₁.1‖ = 1 := mem_sphere_zero_iff_norm.mp u₁.2
      have hu2 : ‖u₂.1‖ = 1 := mem_sphere_zero_iff_norm.mp u₂.2
      have hu3 : ‖u₃.1‖ = 1 := mem_sphere_zero_iff_norm.mp u₃.2
      intro j k
      fin_cases j <;> fin_cases k <;>
        simp [u, hu1, hu2, hu3, h12, h13, h23, real_inner_comm]
    let w : Fin 3 → H := fun k ↦ ∑ i : Fin 3, (u k i : ℂ) • e i
    have hw_inner : ∀ j k : Fin 3, ⟪w j, w k⟫_ℂ = if j = k then 1 else 0 := by
      intro j k
      dsimp only [w]
      rw [sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        orthonormal_iff_ite.mp he, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ]
      simp only [↓reduceIte]
      have hreal_in : ⟪u j, u k⟫_ℝ = ∑ i : Fin 3, u j i * u k i := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, mul_comm]
      have hcast : (∑ i : Fin 3, (u j i : ℂ) * (u k i : ℂ)) = ((⟪u j, u k⟫_ℝ : ℝ) : ℂ) := by
        rw [hreal_in]
        push_cast
        rfl
      rw [hcast, hu_inner j k]
      split_ifs <;> simp
    have hw_norm : ∀ k : Fin 3, ‖w k‖ = 1 := by
      intro k
      have h := hw_inner k k
      simp only [↓reduceIte, inner_self_eq_norm_sq_to_K] at h
      have hsq : ‖w k‖ ^ 2 = 1 := by
        exact_mod_cast (show ((‖w k‖ ^ 2 : ℝ) : ℂ) = (1 : ℂ) by simpa using h)
      nlinarith [norm_nonneg (w k)]
    let M : Matrix (Fin 3) (Fin 3) ℝ := fun k i ↦ u k i
    have hMMt : M * Mᵀ = 1 := by
      ext j k
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply, Matrix.one_apply]
      dsimp only [M]
      have hreal_in : ⟪u j, u k⟫_ℝ = ∑ i : Fin 3, u j i * u k i := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, mul_comm]
      rw [← hreal_in, hu_inner j k]
    have hMtM : Mᵀ * M = 1 :=
      (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 3))).mp hMMt
    have hcol : ∀ i j : Fin 3, (∑ k : Fin 3, u k i * u k j) = if i = j then 1 else 0 := by
      intro i j
      have := congr_fun (congr_fun hMtM i) j
      rw [Matrix.mul_apply] at this
      simp only [Matrix.transpose_apply, Matrix.one_apply] at this
      simpa [M] using this
    let P : Fin 3 → H →L[ℂ] H := fun k ↦ InnerProductSpace.rankOne ℂ (w k) (w k)
    let Q : Fin 3 → H →L[ℂ] H := fun i ↦ InnerProductSpace.rankOne ℂ (e i) (e i)
    have hP_proj : ∀ k : Fin 3, IsStarProjection (P k) :=
      fun k ↦ InnerProductSpace.isStarProjection_rankOne_self (hw_norm k)
    have hQ_proj : ∀ i : Fin 3, IsStarProjection (Q i) :=
      fun i ↦ InnerProductSpace.isStarProjection_rankOne_self (he.1 i)
    have hP_orth : ∀ j ∈ (Finset.univ : Finset (Fin 3)), ∀ k ∈ (Finset.univ : Finset (Fin 3)),
        j ≠ k → P j * P k = 0 := by
      intro j _ k _ hjk
      change InnerProductSpace.rankOne ℂ (w j) (w j) ∘L
        InnerProductSpace.rankOne ℂ (w k) (w k) = 0
      rw [InnerProductSpace.rankOne_comp_rankOne, hw_inner j k,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hjk), zero_smul]
    have hQ_orth : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ∀ j ∈ (Finset.univ : Finset (Fin 3)),
        i ≠ j → Q i * Q j = 0 := by
      intro i _ j _ hij
      change InnerProductSpace.rankOne ℂ (e i) (e i) ∘L
        InnerProductSpace.rankOne ℂ (e j) (e j) = 0
      rw [InnerProductSpace.rankOne_comp_rankOne, he.2 hij, zero_smul]
    have hsum_eq : ∑ k : Fin 3, P k = ∑ i : Fin 3, Q i := by
      ext z
      simp only [FunLike.coe_sum, Finset.sum_apply, P, Q,
        InnerProductSpace.rankOne_apply]
      calc ∑ k : Fin 3, ⟪w k, z⟫_ℂ • w k
          = ∑ k : Fin 3, (∑ j : Fin 3, (u k j : ℂ) * ⟪e j, z⟫_ℂ) •
              (∑ i : Fin 3, (u k i : ℂ) • e i) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [w, sum_inner, inner_smul_left, Complex.conj_ofReal]
        _ = ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
              (((u k i * u k j : ℝ) : ℂ) * ⟪e j, z⟫_ℂ) • e i := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_smul, Finset.sum_mul, Finset.sum_smul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            push_cast
            ring_nf
        _ = ∑ i : Fin 3, ∑ j : Fin 3,
              ((((∑ k : Fin 3, u k i * u k j : ℝ) : ℂ) * ⟪e j, z⟫_ℂ) • e i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_smul, ← Finset.sum_mul]
            push_cast
            rfl
        _ = ∑ i : Fin 3, ⟪e i, z⟫_ℂ • e i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp_rw [hcol i]
            have : ∀ j : Fin 3,
                (((if i = j then (1 : ℝ) else 0 : ℝ) : ℂ) * ⟪e j, z⟫_ℂ) • e i =
                  if j = i then ⟪e i, z⟫_ℂ • e i else 0 := by
              intro j
              by_cases hij : j = i
              · subst hij; simp
              · have hne : i ≠ j := Ne.symm hij
                simp [hij, hne]
            simp_rw [this]
            simp
    obtain ⟨hPsum, hμP⟩ := projMeasure_sum_of_pairwise_orth hadd Finset.univ P hP_proj hP_orth
    obtain ⟨hQsum, hμQ⟩ := projMeasure_sum_of_pairwise_orth hadd Finset.univ Q hQ_proj hQ_orth
    have hμ_eq : μ ⟨∑ k : Fin 3, P k, hPsum⟩ = μ ⟨∑ i : Fin 3, Q i, hQsum⟩ := by
      congr 1
      exact Subtype.ext hsum_eq
    rw [hμP, hμQ] at hμ_eq
    have hP_val : ∀ k : Fin 3,
        μ ⟨P k, hP_proj k⟩ = projMeasureQuad μ (w k) :=
      fun k ↦ (projMeasureQuad_of_norm_eq_one μ (hw_norm k)).symm
    have hQ_val : ∀ i : Fin 3,
        μ ⟨Q i, hQ_proj i⟩ = projMeasureQuad μ (e i) :=
      fun i ↦ (projMeasureQuad_of_norm_eq_one μ (he.1 i)).symm
    simp_rw [hP_val, hQ_val, Fin.sum_univ_three] at hμ_eq
    simpa [f, w, u] using hμ_eq

/-- If an orthogonally additive function `μ` on `*`-projections of a finite-dimensional complex
Hilbert space has quadratic extension represented by `ρ : H →L[ℂ] H` via
`(projMeasureQuad μ x : ℂ) = ⟪x, ρ x⟫_ℂ`, then `μ` is given on every `*`-projection `p` by
`(μ p : ℂ) = LinearMap.trace ℂ H ((ρ : H →ₗ[ℂ] H) ∘ₗ (p.1 : H →ₗ[ℂ] H))`. -/
theorem trace_comp_eq_of_projMeasureQuad_eq_inner
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]
    {μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ}
    (hadd : ∀ (p q : {p : H →L[ℂ] H // IsStarProjection p}) (hpq : p.1 * q.1 = 0),
      μ ⟨p.1 + q.1, p.2.add q.2 hpq⟩ = μ p + μ q)
    {ρ : H →L[ℂ] H}
    (hF : ∀ x : H, (projMeasureQuad μ x : ℂ) = ⟪x, ρ x⟫_ℂ) :
    ∀ p : {p : H →L[ℂ] H // IsStarProjection p},
      (μ p : ℂ) = LinearMap.trace ℂ H ((ρ : H →ₗ[ℂ] H) ∘ₗ (p.1 : H →ₗ[ℂ] H)) := by
  intro p
  obtain ⟨_, hp_eq⟩ := isStarProjection_iff_eq_starProjection_range.mp p.2
  let b := stdOrthonormalBasis ℂ p.1.range
  have hp_sum : p.1 = ∑ i, InnerProductSpace.rankOne ℂ (b i : H) (b i : H) :=
    hp_eq.trans b.starProjection_eq_sum_rankOne
  let q : Fin (Module.finrank ℂ p.1.range) → H →L[ℂ] H :=
    fun i ↦ InnerProductSpace.rankOne ℂ (b i : H) (b i : H)
  have hb_norm : ∀ i, ‖(b i : H)‖ = 1 := fun i ↦ b.orthonormal.1 i
  have hq_proj : ∀ i, IsStarProjection (q i) :=
    fun i ↦ InnerProductSpace.isStarProjection_rankOne_self (hb_norm i)
  have hq_orth : ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ, i ≠ j → q i * q j = 0 := by
    intro i _ j _ hij
    change InnerProductSpace.rankOne ℂ (b i : H) (b i : H) ∘L
      InnerProductSpace.rankOne ℂ (b j : H) (b j : H) = 0
    rw [InnerProductSpace.rankOne_comp_rankOne]
    have h0 : ⟪(b i : H), (b j : H)⟫_ℂ = 0 := by
      simpa using b.orthonormal.2 hij
    rw [h0, zero_smul]
  obtain ⟨hsum, hμ_sum⟩ := projMeasure_sum_of_pairwise_orth hadd Finset.univ q hq_proj hq_orth
  have hp_sub : p = ⟨∑ i, q i, hsum⟩ := Subtype.ext hp_sum
  have hμp : μ p = ∑ i, projMeasureQuad μ (b i : H) := by
    calc μ p = μ ⟨∑ i, q i, hsum⟩ := congrArg μ hp_sub
      _ = ∑ i, μ ⟨q i, hq_proj i⟩ := hμ_sum
      _ = ∑ i, projMeasureQuad μ (b i : H) :=
          Finset.sum_congr rfl fun i _ ↦ (projMeasureQuad_of_norm_eq_one μ (hb_norm i)).symm
  rw [hμp]
  push_cast
  have htr : ∀ i, (projMeasureQuad μ (b i : H) : ℂ) =
      LinearMap.trace ℂ H ((ρ : H →ₗ[ℂ] H) ∘ₗ (q i : H →ₗ[ℂ] H)) := by
    intro i
    rw [hF (b i : H)]
    have h := InnerProductSpace.trace_mul_rankOne ρ (b i : H) (b i : H)
    simpa [q, Module.End.mul_eq_comp] using h.symm
  simp_rw [htr]
  rw [← map_sum]
  congr 1
  ext z
  simp [hp_sum, q]

end ProjMeasureQuad

end PaperLib.VonNeumannAlgebra
