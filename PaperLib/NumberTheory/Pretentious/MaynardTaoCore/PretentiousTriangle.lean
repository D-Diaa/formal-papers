module

public import PaperLib.NumberTheory.Pretentious.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.LSeries.DirichletEulerLog
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Weighted Pretentious Pseudometric and Euler-Product Bounds

Self-contained pretentious analytic number theory built on `Pretentious.Basic`,
`EulerProduct.MeisselMertens`, and `TauCeti` / `Mathlib` L-function foundations:

* **Part A — Weighted Halász–Granville–Soundararajan pseudometric**: arbitrary nonnegative weights
  `w` on finite sets `S : Finset ℕ`, exact recovery of `distanceSqOn`/`distanceOn`, weighted,
  reverse, quadratic, multiplicative, finite-product, and power inequalities, plus unimodular
  twisting and conjugation invariance.
* **Part B — Euler-product L-series bounds**: Halász–Granville–Soundararajan Euler-product upper
  bounds for `LSeries f` and character-twisted `LSeries (f * conj χ)`, and logarithmic
  Euler-product bridges for `χ.LFunction` and `riemannZeta`.
* **Sharpness witnesses**: concrete collinear equality and orthogonal strict inequality witnesses
  on $S = \{2, 3\}$.

All results are proved unconditionally from standard Lean axioms.
-/

public section

open Filter Topology
open scoped BigOperators

namespace Pretentious

/-! ### Part A: Weighted Halász–Granville–Soundararajan pretentious pseudometric -/

section WeightedPseudometric

private lemma norm_mul_conj_le_one' {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖u * starRingEnd ℂ v‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_conj]
  simpa only [mul_one] using mul_le_mul hu hv (norm_nonneg v) zero_le_one

private lemma one_sub_re_mul_conj_nonneg' {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    0 ≤ 1 - (u * starRingEnd ℂ v).re := by
  linarith [(Complex.re_le_norm _).trans (norm_mul_conj_le_one' hu hv)]

private lemma re_mul_conj_comm' (u v : ℂ) :
    (u * starRingEnd ℂ v).re = (v * starRingEnd ℂ u).re := by
  rw [← show starRingEnd ℂ (u * starRingEnd ℂ v) = v * starRingEnd ℂ u by simp [mul_comm],
    Complex.conj_re]

private lemma mul_conj_self_eq_one' {z : ℂ} (hz : ‖z‖ = 1) : z * starRingEnd ℂ z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]

private lemma conj_dirichletCharacter_eq_inv' {Q : ℕ} (ψ : DirichletCharacter ℂ Q) (a : ZMod Q) :
    starRingEnd ℂ (ψ a) = ψ⁻¹ a := by
  rw [MulChar.inv_apply_eq_inv']
  by_cases ha : IsUnit a
  · exact eq_inv_of_mul_eq_one_right (mul_conj_self_eq_one' <| by
      simpa only [IsUnit.unit_spec] using ψ.unit_norm_eq_one ha.unit)
  · rw [MulChar.map_nonunit ψ ha, map_zero, inv_zero]

private lemma sqrt_sum_two_add_sq_le (x₁ x₂ y₁ y₂ : ℝ) :
    Real.sqrt ((x₁ + y₁) ^ 2 + (x₂ + y₂) ^ 2) ≤
      Real.sqrt (x₁ ^ 2 + x₂ ^ 2) + Real.sqrt (y₁ ^ 2 + y₂ ^ 2) := by
  let X := x₁ ^ 2 + x₂ ^ 2; let Y := y₁ ^ 2 + y₂ ^ 2
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  have hcs : x₁ * y₁ + x₂ * y₂ ≤ Real.sqrt X * Real.sqrt Y := by
    rw [← Real.sqrt_mul hX]
    have hcs_sq : (x₁ * y₁ + x₂ * y₂) ^ 2 ≤ X * Y := by
      dsimp only [X, Y]; nlinarith [sq_nonneg (x₁ * y₂ - x₂ * y₁)]
    exact (le_abs_self _).trans (by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs_sq)
  have hsq : (x₁ + y₁) ^ 2 + (x₂ + y₂) ^ 2 ≤ (Real.sqrt X + Real.sqrt Y) ^ 2 := by
    have h1 : Real.sqrt X ^ 2 = x₁ ^ 2 + x₂ ^ 2 := Real.sq_sqrt hX
    have h2 : Real.sqrt Y ^ 2 = y₁ ^ 2 + y₂ ^ 2 := Real.sq_sqrt hY
    nlinarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

private lemma sqrt_sum_sq_le_of_le_add' {ι : Type*} (s : Finset ι) {a b c : ι → ℝ}
    (hc0 : ∀ i ∈ s, 0 ≤ c i) (hc : ∀ i ∈ s, c i ≤ a i + b i) :
    Real.sqrt (∑ i ∈ s, c i ^ 2) ≤
      Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hxs ih =>
    simp only [Finset.sum_insert hxs]
    let A := Real.sqrt (∑ i ∈ s, a i ^ 2); let B := Real.sqrt (∑ i ∈ s, b i ^ 2)
    have hsum_le : c x ^ 2 + ∑ i ∈ s, c i ^ 2 ≤ (a x + b x) ^ 2 + (A + B) ^ 2 := by
      rw [← Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (c i))]
      exact add_le_add (pow_le_pow_left₀ (hc0 x (Finset.mem_insert_self x s))
          (hc x (Finset.mem_insert_self x s)) 2)
        (pow_le_pow_left₀ (Real.sqrt_nonneg _)
          (ih (fun i hi ↦ hc0 i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))) 2)
    refine ((Real.sqrt_le_sqrt hsum_le).trans
      (sqrt_sum_two_add_sq_le (a x) A (b x) B)).trans_eq ?_
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i)),
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (b i))]

/-- Weighted squared pretentious distance
$\mathbb{D}_w^2(f, g; S) = \sum_{p \in S} w(p)\bigl(1 - \mathrm{Re}(f(p)\overline{g(p)})\bigr)$. -/
noncomputable def weightedDistanceSq (w : ℕ → ℝ) (S : Finset ℕ) (f g : ℕ → ℂ) : ℝ :=
  ∑ p ∈ S, w p * (1 - (f p * starRingEnd ℂ (g p)).re)

theorem weightedDistanceSq_def (w : ℕ → ℝ) (S : Finset ℕ) (f g : ℕ → ℂ) :
    weightedDistanceSq w S f g = ∑ p ∈ S, w p * (1 - (f p * starRingEnd ℂ (g p)).re) := by rfl

/-- Weighted pretentious distance $\mathbb{D}_w(f, g; S) = \sqrt{\mathbb{D}_w^2(f, g; S)}$. -/
noncomputable def weightedDistance (w : ℕ → ℝ) (S : Finset ℕ) (f g : ℕ → ℂ) : ℝ :=
  Real.sqrt (weightedDistanceSq w S f g)

theorem weightedDistance_def (w : ℕ → ℝ) (S : Finset ℕ) (f g : ℕ → ℂ) :
    weightedDistance w S f g = Real.sqrt (weightedDistanceSq w S f g) := by rfl

@[simp] theorem weightedDistanceSq_empty (w : ℕ → ℝ) (f g : ℕ → ℂ) :
    weightedDistanceSq w ∅ f g = 0 := by simp [weightedDistanceSq_def]

@[simp] theorem weightedDistance_empty (w : ℕ → ℝ) (f g : ℕ → ℂ) :
    weightedDistance w ∅ f g = 0 := by simp [weightedDistance_def]

/-- Symmetry of `weightedDistanceSq`. -/
theorem weightedDistanceSq_symm (w : ℕ → ℝ) (S : Finset ℕ) (f g : ℕ → ℂ) :
    weightedDistanceSq w S f g = weightedDistanceSq w S g f :=
  Finset.sum_congr rfl fun _ _ ↦ by rw [re_mul_conj_comm']

/-- Symmetry of `weightedDistance`. -/
theorem weightedDistance_symm (w : ℕ → ℝ) (S : Finset ℕ) (f g : ℕ → ℂ) :
    weightedDistance w S f g = weightedDistance w S g f := by
  rw [weightedDistance_def, weightedDistance_def, weightedDistanceSq_symm]

/-- Nonnegativity of `weightedDistanceSq` for nonnegative weights and `1`-bounded functions. -/
theorem weightedDistanceSq_nonneg {w : ℕ → ℝ} {S : Finset ℕ} {f g : ℕ → ℂ}
    (hw : ∀ p ∈ S, 0 ≤ w p) (hf : ∀ p ∈ S, ‖f p‖ ≤ 1) (hg : ∀ p ∈ S, ‖g p‖ ≤ 1) :
    0 ≤ weightedDistanceSq w S f g :=
  Finset.sum_nonneg fun p hp ↦
    mul_nonneg (hw p hp) (one_sub_re_mul_conj_nonneg' (hf p hp) (hg p hp))

/-- `weightedDistance` is always nonnegative. -/
theorem weightedDistance_nonneg (w : ℕ → ℝ) (S : Finset ℕ) (f g : ℕ → ℂ) :
    0 ≤ weightedDistance w S f g := Real.sqrt_nonneg _

/-- Squaring `weightedDistance` recovers `weightedDistanceSq`. -/
theorem sq_weightedDistance {w : ℕ → ℝ} {S : Finset ℕ} {f g : ℕ → ℂ}
    (hw : ∀ p ∈ S, 0 ≤ w p) (hf : ∀ p ∈ S, ‖f p‖ ≤ 1) (hg : ∀ p ∈ S, ‖g p‖ ≤ 1) :
    (weightedDistance w S f g) ^ 2 = weightedDistanceSq w S f g :=
  Real.sq_sqrt (weightedDistanceSq_nonneg hw hf hg)

/-- If `‖f p‖ = 1` on `S`, then `weightedDistanceSq w S f f = 0`. -/
theorem weightedDistanceSq_self_of_norm_eq_one {w : ℕ → ℝ} {S : Finset ℕ} {f : ℕ → ℂ}
    (hf : ∀ p ∈ S, ‖f p‖ = 1) : weightedDistanceSq w S f f = 0 :=
  Finset.sum_eq_zero fun p hp ↦ by
    rw [mul_conj_self_eq_one' (hf p hp), Complex.one_re, sub_self, mul_zero]

/-- If `‖f p‖ = 1` on `S`, then `weightedDistance w S f f = 0`. -/
theorem weightedDistance_self_of_norm_eq_one {w : ℕ → ℝ} {S : Finset ℕ} {f : ℕ → ℂ}
    (hf : ∀ p ∈ S, ‖f p‖ = 1) : weightedDistance w S f f = 0 := by
  rw [weightedDistance_def, weightedDistanceSq_self_of_norm_eq_one hf, Real.sqrt_zero]

/-- Monotonicity of `weightedDistanceSq` in the index set `S`. -/
theorem weightedDistanceSq_mono_set {w : ℕ → ℝ} {S T : Finset ℕ} {f g : ℕ → ℂ}
    (hST : S ⊆ T) (hw : ∀ p ∈ T, 0 ≤ w p)
    (hf : ∀ p ∈ T, ‖f p‖ ≤ 1) (hg : ∀ p ∈ T, ‖g p‖ ≤ 1) :
    weightedDistanceSq w S f g ≤ weightedDistanceSq w T f g :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun p hp _ ↦
    mul_nonneg (hw p hp) (one_sub_re_mul_conj_nonneg' (hf p hp) (hg p hp))

/-- Monotonicity of `weightedDistance` in the index set `S`. -/
theorem weightedDistance_mono_set {w : ℕ → ℝ} {S T : Finset ℕ} {f g : ℕ → ℂ}
    (hST : S ⊆ T) (hw : ∀ p ∈ T, 0 ≤ w p)
    (hf : ∀ p ∈ T, ‖f p‖ ≤ 1) (hg : ∀ p ∈ T, ‖g p‖ ≤ 1) :
    weightedDistance w S f g ≤ weightedDistance w T f g :=
  Real.sqrt_le_sqrt (weightedDistanceSq_mono_set hST hw hf hg)

/-- Monotonicity of `weightedDistanceSq` in the weight function `w`. -/
theorem weightedDistanceSq_mono_weight {w₁ w₂ : ℕ → ℝ} {S : Finset ℕ} {f g : ℕ → ℂ}
    (hw : ∀ p ∈ S, w₁ p ≤ w₂ p) (hf : ∀ p ∈ S, ‖f p‖ ≤ 1) (hg : ∀ p ∈ S, ‖g p‖ ≤ 1) :
    weightedDistanceSq w₁ S f g ≤ weightedDistanceSq w₂ S f g :=
  Finset.sum_le_sum fun p hp ↦
    mul_le_mul_of_nonneg_right (hw p hp) (one_sub_re_mul_conj_nonneg' (hf p hp) (hg p hp))

/-- Monotonicity of `weightedDistance` in the weight function `w`. -/
theorem weightedDistance_mono_weight {w₁ w₂ : ℕ → ℝ} {S : Finset ℕ} {f g : ℕ → ℂ}
    (hw : ∀ p ∈ S, w₁ p ≤ w₂ p) (hf : ∀ p ∈ S, ‖f p‖ ≤ 1) (hg : ∀ p ∈ S, ‖g p‖ ≤ 1) :
    weightedDistance w₁ S f g ≤ weightedDistance w₂ S f g :=
  Real.sqrt_le_sqrt (weightedDistanceSq_mono_weight hw hf hg)

/-- Additivity of `weightedDistanceSq` over disjoint unions. -/
theorem weightedDistanceSq_union_of_disjoint (w : ℕ → ℝ) {S T : Finset ℕ}
    (hdisj : Disjoint S T) (f g : ℕ → ℂ) :
    weightedDistanceSq w (S ∪ T) f g = weightedDistanceSq w S f g + weightedDistanceSq w T f g :=
  Finset.sum_union hdisj

/-- Exact recovery of `distanceSqOn` from `weightedDistanceSq` with weight $p \mapsto p^{-1}$. -/
theorem weightedDistanceSq_inv_primesInRange (f g : ℕ → ℂ) (y x : ℝ) :
    weightedDistanceSq (fun p ↦ (p : ℝ)⁻¹) (primesInRange y x) f g = distanceSqOn f g y x := by
  rw [weightedDistanceSq_def, distanceSqOn_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [inv_mul_eq_div]

/-- Exact recovery of `distanceOn` from `weightedDistance` with weight $p \mapsto p^{-1}$. -/
theorem weightedDistance_inv_primesInRange (f g : ℕ → ℂ) (y x : ℝ) :
    weightedDistance (fun p ↦ (p : ℝ)⁻¹) (primesInRange y x) f g = distanceOn f g y x := by
  rw [weightedDistance_def, distanceOn_def, weightedDistanceSq_inv_primesInRange]

private lemma weightedDistance_le_add_of_pointwise {w : ℕ → ℝ} {S : Finset ℕ}
    {f₁ g₁ f₂ g₂ f₃ g₃ : ℕ → ℂ} (hw : ∀ p ∈ S, 0 ≤ w p)
    (h1 : ∀ p ∈ S, ‖f₁ p‖ ≤ 1 ∧ ‖g₁ p‖ ≤ 1) (h2 : ∀ p ∈ S, ‖f₂ p‖ ≤ 1 ∧ ‖g₂ p‖ ≤ 1)
    (h3 : ∀ p ∈ S, ‖f₃ p‖ ≤ 1 ∧ ‖g₃ p‖ ≤ 1)
    (hpt : ∀ p ∈ S, Real.sqrt (1 - (f₃ p * starRingEnd ℂ (g₃ p)).re) ≤
      Real.sqrt (1 - (f₁ p * starRingEnd ℂ (g₁ p)).re) +
        Real.sqrt (1 - (f₂ p * starRingEnd ℂ (g₂ p)).re)) :
    weightedDistance w S f₃ g₃ ≤ weightedDistance w S f₁ g₁ + weightedDistance w S f₂ g₂ := by
  have hsq : ∀ (u v : ℕ → ℂ), (∀ p ∈ S, ‖u p‖ ≤ 1 ∧ ‖v p‖ ≤ 1) → weightedDistanceSq w S u v =
      ∑ p ∈ S, (Real.sqrt (w p * (1 - (u p * starRingEnd ℂ (v p)).re))) ^ 2 := fun u v huv ↦
    Finset.sum_congr rfl fun p hp ↦ (Real.sq_sqrt (mul_nonneg (hw p hp)
      (one_sub_re_mul_conj_nonneg' (huv p hp).1 (huv p hp).2))).symm
  rw [weightedDistance_def, weightedDistance_def, weightedDistance_def,
    hsq f₃ g₃ h3, hsq f₁ g₁ h1, hsq f₂ g₂ h2]
  refine sqrt_sum_sq_le_of_le_add' S (fun _ _ ↦ Real.sqrt_nonneg _) fun p hp ↦ ?_
  rw [Real.sqrt_mul (hw p hp), Real.sqrt_mul (hw p hp), Real.sqrt_mul (hw p hp), ← mul_add]
  exact mul_le_mul_of_nonneg_left (hpt p hp) (Real.sqrt_nonneg _)

/-- **Weighted Granville–Soundararajan triangle inequality**. -/
theorem weightedDistance_triangle {w : ℕ → ℝ} {S : Finset ℕ} {f g h : ℕ → ℂ}
    (hw : ∀ p ∈ S, 0 ≤ w p) (hf : ∀ p ∈ S, ‖f p‖ ≤ 1) (hg : ∀ p ∈ S, ‖g p‖ ≤ 1)
    (hh : ∀ p ∈ S, ‖h p‖ ≤ 1) :
    weightedDistance w S f h ≤ weightedDistance w S f g + weightedDistance w S g h :=
  weightedDistance_le_add_of_pointwise hw (fun p hp ↦ ⟨hf p hp, hg p hp⟩)
    (fun p hp ↦ ⟨hg p hp, hh p hp⟩) (fun p hp ↦ ⟨hf p hp, hh p hp⟩) fun p hp ↦
      sqrt_one_sub_re_mul_conj_le (hf p hp) (hg p hp) (hh p hp)

/-- **Reverse triangle inequality** for `weightedDistance`. -/
theorem abs_weightedDistance_sub_le {w : ℕ → ℝ} {S : Finset ℕ} {f g h : ℕ → ℂ}
    (hw : ∀ p ∈ S, 0 ≤ w p) (hf : ∀ p ∈ S, ‖f p‖ ≤ 1) (hg : ∀ p ∈ S, ‖g p‖ ≤ 1)
    (hh : ∀ p ∈ S, ‖h p‖ ≤ 1) :
    |weightedDistance w S f g - weightedDistance w S f h| ≤ weightedDistance w S g h :=
  abs_sub_le_iff.mpr ⟨by
      have h1 := weightedDistance_triangle hw hf hh hg
      rw [weightedDistance_symm w S h g] at h1; linarith,
    by linarith [weightedDistance_triangle hw hf hg hh]⟩

/-- **Quadratic triangle inequality** for `weightedDistanceSq`. -/
theorem weightedDistanceSq_le_two_mul_add {w : ℕ → ℝ} {S : Finset ℕ} {f g h : ℕ → ℂ}
    (hw : ∀ p ∈ S, 0 ≤ w p) (hf : ∀ p ∈ S, ‖f p‖ ≤ 1) (hg : ∀ p ∈ S, ‖g p‖ ≤ 1)
    (hh : ∀ p ∈ S, ‖h p‖ ≤ 1) :
    weightedDistanceSq w S f h ≤ 2 * (weightedDistanceSq w S f g + weightedDistanceSq w S g h) := by
  have hsq := pow_le_pow_left₀ (weightedDistance_nonneg w S f h)
    (weightedDistance_triangle hw hf hg hh) 2
  rw [sq_weightedDistance hw hf hh] at hsq
  have hfg := sq_weightedDistance hw hf hg; have hgh := sq_weightedDistance hw hg hh
  nlinarith [sq_nonneg (weightedDistance w S f g - weightedDistance w S g h)]

/-- **Weighted multiplicative triangle inequality**. -/
theorem weightedDistance_mul_le {w : ℕ → ℝ} {S : Finset ℕ} {f₁ f₂ g₁ g₂ : ℕ → ℂ}
    (hw : ∀ p ∈ S, 0 ≤ w p) (hf₁ : ∀ p ∈ S, ‖f₁ p‖ ≤ 1) (hf₂ : ∀ p ∈ S, ‖f₂ p‖ ≤ 1)
    (hg₁ : ∀ p ∈ S, ‖g₁ p‖ ≤ 1) (hg₂ : ∀ p ∈ S, ‖g₂ p‖ ≤ 1) :
    weightedDistance w S (fun n ↦ f₁ n * f₂ n) (fun n ↦ g₁ n * g₂ n) ≤
      weightedDistance w S f₁ g₁ + weightedDistance w S f₂ g₂ := by
  have hb : ∀ (u v : ℕ → ℂ), (∀ p ∈ S, ‖u p‖ ≤ 1) → (∀ p ∈ S, ‖v p‖ ≤ 1) →
      ∀ p ∈ S, ‖u p * v p‖ ≤ 1 := fun u v hu hv p hp ↦ by
    rw [norm_mul]
    exact (mul_le_mul (hu p hp) (hv p hp) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  refine weightedDistance_le_add_of_pointwise hw (fun p hp ↦ ⟨hf₁ p hp, hg₁ p hp⟩)
    (fun p hp ↦ ⟨hf₂ p hp, hg₂ p hp⟩)
    (fun p hp ↦ ⟨hb f₁ f₂ hf₁ hf₂ p hp, hb g₁ g₂ hg₁ hg₂ p hp⟩) fun p hp ↦ ?_
  rw [show (f₁ p * f₂ p) * starRingEnd ℂ (g₁ p * g₂ p) =
    (f₁ p * starRingEnd ℂ (g₁ p)) * (f₂ p * starRingEnd ℂ (g₂ p)) by rw [map_mul]; ring]
  exact sqrt_one_sub_re_mul_le (norm_mul_conj_le_one' (hf₁ p hp) (hg₁ p hp))
    (norm_mul_conj_le_one' (hf₂ p hp) (hg₂ p hp))

/-- **Weighted finite-product subadditivity**. -/
theorem weightedDistance_prod_le_sum {ι : Type*} (I : Finset ι) {w : ℕ → ℝ} {S : Finset ℕ}
    {f g : ι → ℕ → ℂ} (hw : ∀ p ∈ S, 0 ≤ w p)
    (hf : ∀ i ∈ I, ∀ p ∈ S, ‖f i p‖ ≤ 1) (hg : ∀ i ∈ I, ∀ p ∈ S, ‖g i p‖ ≤ 1) :
    weightedDistance w S (fun n ↦ ∏ i ∈ I, f i n) (fun n ↦ ∏ i ∈ I, g i n) ≤
      ∑ i ∈ I, weightedDistance w S (f i) (g i) := by
  classical
  induction I using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact (weightedDistance_self_of_norm_eq_one (fun _ _ ↦ norm_one)).le
  | @insert a s has ih =>
    simp only [Finset.prod_insert has, Finset.sum_insert has]
    have hpb : ∀ (u : ι → ℕ → ℂ), (∀ i ∈ insert a s, ∀ p ∈ S, ‖u i p‖ ≤ 1) →
        ∀ p ∈ S, ‖∏ i ∈ s, u i p‖ ≤ 1 := fun u hu p hp ↦ by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
        (fun i hi ↦ hu i (Finset.mem_insert_of_mem hi) p hp)
    linarith [weightedDistance_mul_le hw (hf a (Finset.mem_insert_self a s)) (hpb f hf)
      (hg a (Finset.mem_insert_self a s)) (hpb g hg),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]

/-- **Weighted power inequality**: $\mathbb{D}_w(1, g^k; S) \le k\,\mathbb{D}_w(1, g; S)$. -/
theorem weightedDistance_one_pow_le {w : ℕ → ℝ} {S : Finset ℕ} {g : ℕ → ℂ}
    (hw : ∀ p ∈ S, 0 ≤ w p) (hg : ∀ p ∈ S, ‖g p‖ ≤ 1) (k : ℕ) :
    weightedDistance w S (fun _ ↦ 1) (fun n ↦ g n ^ k) ≤
      (k : ℝ) * weightedDistance w S (fun _ ↦ 1) g := by
  simpa only [Finset.prod_const, Finset.card_range, one_pow, Finset.sum_const, nsmul_eq_mul] using
    weightedDistance_prod_le_sum (Finset.range k) (w := w) (S := S)
      (f := fun _ _ ↦ (1 : ℂ)) (g := fun _ n ↦ g n) hw (fun _ _ _ _ ↦ norm_one.le) (fun _ _ ↦ hg)

/-- Right-multiplying both arguments by a unimodular function preserves `weightedDistanceSq`. -/
theorem weightedDistanceSq_mul_right_of_norm_eq_one {w : ℕ → ℝ} {S : Finset ℕ}
    {f g u : ℕ → ℂ} (hu : ∀ p ∈ S, ‖u p‖ = 1) :
    weightedDistanceSq w S (fun n ↦ f n * u n) (fun n ↦ g n * u n) =
      weightedDistanceSq w S f g := by
  rw [weightedDistanceSq_def, weightedDistanceSq_def]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [show (f p * u p) * starRingEnd ℂ (g p * u p) = f p * starRingEnd ℂ (g p) by
    rw [map_mul, show (f p * u p) * (starRingEnd ℂ (g p) * starRingEnd ℂ (u p)) =
      (f p * starRingEnd ℂ (g p)) * (u p * starRingEnd ℂ (u p)) by ring,
      mul_conj_self_eq_one' (hu p hp), mul_one]]

/-- Right-multiplying both arguments by a unimodular function preserves `weightedDistance`. -/
theorem weightedDistance_mul_right_of_norm_eq_one {w : ℕ → ℝ} {S : Finset ℕ}
    {f g u : ℕ → ℂ} (hu : ∀ p ∈ S, ‖u p‖ = 1) :
    weightedDistance w S (fun n ↦ f n * u n) (fun n ↦ g n * u n) = weightedDistance w S f g := by
  rw [weightedDistance_def, weightedDistance_def, weightedDistanceSq_mul_right_of_norm_eq_one hu]

/-- Twisting `f` by `starRingEnd ℂ ∘ g` reduces `weightedDistanceSq w S f g` to distance to `1`. -/
theorem weightedDistanceSq_mul_conj_one (w : ℕ → ℝ) (S : Finset ℕ) (f g : ℕ → ℂ) :
    weightedDistanceSq w S (fun n ↦ f n * starRingEnd ℂ (g n)) (fun _ ↦ 1) =
      weightedDistanceSq w S f g := by
  rw [weightedDistanceSq_def, weightedDistanceSq_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Twisting `f` by `starRingEnd ℂ ∘ g` reduces `weightedDistance w S f g` to distance to `1`. -/
theorem weightedDistance_mul_conj_one (w : ℕ → ℝ) (S : Finset ℕ) (f g : ℕ → ℂ) :
    weightedDistance w S (fun n ↦ f n * starRingEnd ℂ (g n)) (fun _ ↦ 1) =
      weightedDistance w S f g := by
  rw [weightedDistance_def, weightedDistance_def, weightedDistanceSq_mul_conj_one]

/-- Twisting both arguments of `distanceSqOn` by `archTwist t` preserves `distanceSqOn`. -/
theorem distanceSqOn_mul_archTwist (f g : ℕ → ℂ) (t y x : ℝ) :
    distanceSqOn (fun n ↦ f n * archTwist t n) (fun n ↦ g n * archTwist t n) y x =
      distanceSqOn f g y x := by
  rw [← weightedDistanceSq_inv_primesInRange, ← weightedDistanceSq_inv_primesInRange]
  exact weightedDistanceSq_mul_right_of_norm_eq_one fun p hp ↦
    norm_archTwist_of_ne_zero t (mem_primesInRange.mp hp).1.ne_zero

/-- Twisting both arguments of `distanceOn` by `archTwist t` preserves `distanceOn`. -/
theorem distanceOn_mul_archTwist (f g : ℕ → ℂ) (t y x : ℝ) :
    distanceOn (fun n ↦ f n * archTwist t n) (fun n ↦ g n * archTwist t n) y x =
      distanceOn f g y x := by
  rw [distanceOn_def, distanceOn_def, distanceSqOn_mul_archTwist]

/-- $\mathbb{D}^2(n^{it_1}, n^{it_2}; y, x) = \mathbb{D}^2(1, n^{i(t_2 - t_1)}; y, x)$. -/
theorem distanceSqOn_archTwist_eq_one_sub (t₁ t₂ y x : ℝ) :
    distanceSqOn (archTwist t₁) (archTwist t₂) y x =
      distanceSqOn (fun _ ↦ 1) (archTwist (t₂ - t₁)) y x := by
  rw [distanceSqOn_def, distanceSqOn_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [show archTwist t₁ p * starRingEnd ℂ (archTwist t₂ p) =
    1 * starRingEnd ℂ (archTwist (t₂ - t₁) p) by
      rw [one_mul, star_archTwist, star_archTwist, ← archTwist_add,
        show t₁ + -t₂ = -(t₂ - t₁) by ring]]

/-- Twisting `f` by `starRingEnd ℂ ∘ χ` translates `distanceSqOn` against `dirichletTwist χ t`
exactly into `distanceSqOn` against `archTwist t`. -/
theorem distanceSqOn_dirichletTwist_mul_conj {q : ℕ} (χ : DirichletCharacter ℂ q)
    (f : ℕ → ℂ) (t y x : ℝ) :
    distanceSqOn (fun n ↦ f n * starRingEnd ℂ (χ (n : ZMod q))) (archTwist t) y x =
      distanceSqOn f (dirichletTwist χ t) y x := by
  rw [distanceSqOn_def, distanceSqOn_def]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp0 : p ≠ 0 := (mem_primesInRange.mp hp).1.ne_zero
  rw [show f p * starRingEnd ℂ (χ (p : ZMod q)) * starRingEnd ℂ (archTwist t p) =
    f p * starRingEnd ℂ (dirichletTwist χ t p) by
      rw [dirichletTwist_apply_of_ne_zero χ t hp0, ← archTwist_apply_of_ne_zero t hp0,
        map_mul, mul_assoc]]

/-- On primes coprime to `q`, multiplying both arguments by `dirichletTwist χ t` preserves
`distanceSqOn`. -/
theorem distanceSqOn_mul_dirichletTwist_of_coprime {q : ℕ} (χ : DirichletCharacter ℂ q)
    (f g : ℕ → ℂ) (t y x : ℝ) (hcop : ∀ p ∈ primesInRange y x, p.Coprime q) :
    distanceSqOn (fun n ↦ f n * dirichletTwist χ t n) (fun n ↦ g n * dirichletTwist χ t n) y x =
      distanceSqOn f g y x := by
  rw [← weightedDistanceSq_inv_primesInRange, ← weightedDistanceSq_inv_primesInRange]
  exact weightedDistanceSq_mul_right_of_norm_eq_one fun p hp ↦
    norm_dirichletTwist_eq_one_of_coprime χ t (mem_primesInRange.mp hp).1.ne_zero (hcop p hp)

end WeightedPseudometric

/-! ### Part B: Euler-product L-series bounds and logarithmic bridges -/

section EulerProductBounds

private lemma primesInRange_zero_eq_filter_Icc' {x : ℝ} (hx : 0 ≤ x) :
    primesInRange 0 x = (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime := by
  ext p; simp only [mem_primesInRange, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨hp, _, hpx⟩ ↦ ⟨⟨hp.one_lt.le, (Nat.le_floor_iff hx).mpr hpx⟩, hp⟩,
    fun ⟨⟨_, hpx⟩, hp⟩ ↦ ⟨hp, Nat.cast_pos.mpr hp.pos, (Nat.le_floor_iff hx).mp hpx⟩⟩

private lemma riemannZeta_re_le_one_add_inv {σ : ℝ} (hσ : 1 < σ) :
    (riemannZeta (σ : ℂ)).re ≤ 1 + 1 / (σ - 1) := by
  refine le_of_tendsto (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hσ).tendsto_sum_nat
    (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  have hstep : ∀ k : ℕ, 1 ≤ k → ((k : ℝ) + 1) ^ (-σ) ≤
      ((k : ℝ) ^ (1 - σ) - ((k : ℝ) + 1) ^ (1 - σ)) / (σ - 1) := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    let g : ℝ → ℝ := fun u ↦ -u ^ (1 - σ) / (σ - 1)
    have hderiv : ∀ x ∈ Set.Ioo (k : ℝ) (k + 1), HasDerivAt g (x ^ (-σ)) x := fun x hx ↦ by
      convert ((Real.hasDerivAt_rpow_const (p := 1 - σ)
        (Or.inl (hk_pos.trans hx.1).ne')).neg).div_const (σ - 1) using 1
      have hne : σ - 1 ≠ 0 := by linarith
      rw [show (1 - σ) - 1 = -σ by ring]; field_simp [hne]; ring
    have hcont : ContinuousOn g (Set.Icc (k : ℝ) (k + 1)) := fun x hx ↦
      ((Real.continuousAt_rpow_const x (1 - σ)
        (Or.inl (hk_pos.trans_le hx.1).ne')).neg.div_const (σ - 1)).continuousWithinAt
    obtain ⟨c, ⟨hck, hck1⟩, hc⟩ := exists_hasDerivAt_eq_slope g _ (by linarith) hcont hderiv
    have hle := Real.rpow_le_rpow_of_nonpos (hk_pos.trans hck) hck1.le (by linarith : -σ ≤ 0)
    rw [hc] at hle; exact hle.trans_eq (by dsimp only [g]; ring)
  have hsum_le : ∀ m : ℕ, 1 ≤ m → ∑ n ∈ Finset.range m, ((n : ℝ) + 1) ^ (-σ) ≤
      1 + (1 - (m : ℝ) ^ (1 - σ)) / (σ - 1) := fun m hm ↦ by
    induction m with
    | zero => omega
    | succ j ih =>
      rcases eq_or_ne j 0 with rfl | hj
      · simp
      · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
        rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
        linarith [ih hj1, hstep j hj1, show (1 - (j : ℝ) ^ (1 - σ)) / (σ - 1) +
            ((j : ℝ) ^ (1 - σ) - ((j : ℝ) + 1) ^ (1 - σ)) / (σ - 1) =
            (1 - ((j : ℝ) + 1) ^ (1 - σ)) / (σ - 1) by ring]
  have hnn : 0 ≤ (N : ℝ) ^ (1 - σ) / (σ - 1) :=
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (by linarith)
  linarith [hsum_le N hN, show (1 - (N : ℝ) ^ (1 - σ)) / (σ - 1) =
    1 / (σ - 1) - (N : ℝ) ^ (1 - σ) / (σ - 1) by ring]

private lemma log_norm_riemannZeta_one_add_inv_log_le {v : ℝ} (hv : 2 ≤ v) :
    Real.log ‖riemannZeta ((1 + 1 / Real.log v : ℝ) : ℂ)‖ ≤
      Real.log 3 + Real.log (Real.log v) := by
  have hlogv_pos : 0 < Real.log v := Real.log_pos (by linarith)
  have hlogv_ge : (1 / 2 : ℝ) < Real.log v :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
      (Real.log_le_log two_pos hv)
  set σ : ℝ := 1 + 1 / Real.log v
  have hσ : 1 < σ := by
    dsimp only [σ]; linarith [show (0 : ℝ) < 1 / Real.log v by positivity]
  have hζ_pos : 0 < ‖riemannZeta (σ : ℂ)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_le_re (by simpa using hσ.le))
  have hζ_norm : ‖riemannZeta (σ : ℂ)‖ ≤ 3 * Real.log v := by
    rw [← TauCeti.ofReal_riemannZeta_ofReal_re σ, Complex.norm_real, Real.norm_of_nonneg
      ((TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hσ).nonneg fun _ ↦ by positivity)]
    have hbd := riemannZeta_re_le_one_add_inv hσ
    rw [show σ - 1 = 1 / Real.log v by dsimp only [σ]; ring, one_div_one_div] at hbd; linarith
  exact (Real.log_le_log hζ_pos hζ_norm).trans_eq (Real.log_mul (by norm_num) hlogv_pos.ne')

private lemma sum_primes_inv_sub_rpow_le {v : ℝ} (hv : 2 ≤ v) :
    ∑ p ∈ primesInRange 0 v, ((1 : ℝ) / (p : ℝ) - 1 / (p : ℝ) ^ (1 + 1 / Real.log v)) ≤ 15 := by
  have hlogv_pos : 0 < Real.log v := Real.log_pos (by linarith)
  have hlogv_ge : (1 / 2 : ℝ) < Real.log v :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
      (Real.log_le_log two_pos hv)
  refine (Finset.sum_le_sum fun p hp ↦ ?_ : _ ≤ ∑ p ∈ primesInRange 0 v,
      (Real.log (p : ℝ) / (p : ℝ)) / Real.log v).trans ?_
  · have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (mem_primesInRange.mp hp).1.pos
    have hps : (p : ℝ) ^ (1 + 1 / Real.log v) = (p : ℝ) * (p : ℝ) ^ (1 / Real.log v) := by
      rw [Real.rpow_add hp_pos, Real.rpow_one]
    have he : 1 - ((p : ℝ) ^ (1 / Real.log v))⁻¹ ≤ Real.log (p : ℝ) / Real.log v := by
      rw [Real.rpow_def_of_pos hp_pos, ← Real.exp_neg,
        show Real.log (p : ℝ) * (1 / Real.log v) = Real.log (p : ℝ) / Real.log v by ring]
      linarith [Real.add_one_le_exp (-(Real.log (p : ℝ) / Real.log v))]
    rw [show (1 : ℝ) / (p : ℝ) - 1 / (p : ℝ) ^ (1 + 1 / Real.log v) =
      (1 - ((p : ℝ) ^ (1 / Real.log v))⁻¹) / (p : ℝ) by rw [hps]; field_simp]
    exact (div_le_div_of_nonneg_right he hp_pos.le).trans_eq (by ring)
  · rw [← Finset.sum_div, primesInRange_zero_eq_filter_Icc' (by linarith),
      ← Nat.primesLE_eq_filter_Icc_one, div_le_iff₀ hlogv_pos]
    linarith [(abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le hv)).2]

private lemma eulerLog_term_one_re {σ : ℝ} {n : ℕ} (hn : n ≠ 0) :
    (LSeries.term (1 : DirichletCharacter ℂ 1).eulerLogCoeff (σ : ℂ) n).re =
      (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) / (n : ℝ) ^ σ := by
  rw [LSeries.term_of_ne_zero hn, (1 : DirichletCharacter ℂ 1).eulerLogCoeff_apply,
    show (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 by
      rw [Subsingleton.elim (n : ZMod 1) 1, map_one],
    one_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
    ← Complex.ofReal_div, ← Complex.ofReal_div, Complex.ofReal_re]

private lemma natCast_cpow_add_I {p : ℕ} (hp : p ≠ 0) (σ t : ℝ) :
    (p : ℂ) ^ ((σ : ℂ) + Complex.I * t) = (((p : ℝ) ^ σ : ℝ) : ℂ) * archTwist t p := by
  rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hp), archTwist_apply_of_ne_zero t hp,
    ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg p) σ]

private lemma inv_archTwist_eq_conj {p : ℕ} (hp : p ≠ 0) (t : ℝ) :
    (archTwist t p)⁻¹ = starRingEnd ℂ (archTwist t p) := by
  rw [star_archTwist, archTwist_apply_of_ne_zero _ hp, archTwist_apply_of_ne_zero _ hp,
    Complex.ofReal_neg, mul_neg, Complex.cpow_neg]

private lemma sum_primes_rpow_neg_le_log_three_mul_log {v : ℝ} (hv : 2 ≤ v)
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ^ (1 + 1 / Real.log v) ≤
      Real.log 3 + Real.log (Real.log v) := by
  have hlogv_pos : 0 < Real.log v := Real.log_pos (by linarith)
  set σ : ℝ := 1 + 1 / Real.log v
  have hσ : 1 < σ := by
    dsimp only [σ]; linarith [show (0 : ℝ) < 1 / Real.log v by positivity]
  have hs_re : 1 < (σ : ℂ).re := by simpa using hσ
  let χ₁ : DirichletCharacter ℂ 1 := 1
  have hsumC : LSeriesSummable χ₁.eulerLogCoeff (σ : ℂ) := χ₁.LSeriesSummable_eulerLogCoeff hs_re
  have hQ_le : ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ^ σ ≤ (LSeries χ₁.eulerLogCoeff (σ : ℂ)).re := by
    have heq : ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ^ σ =
        ∑ p ∈ Q, (LSeries.term χ₁.eulerLogCoeff (σ : ℂ) p).re :=
      Finset.sum_congr rfl fun p hp ↦ by
        have hpr := hQ p hp
        rw [LSeries.term_of_ne_zero hpr.ne_zero, χ₁.eulerLogCoeff_prime hpr,
          show χ₁ (p : ZMod 1) = 1 by rw [Subsingleton.elim (p : ZMod 1) 1, map_one],
          ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg _),
          ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [heq, LSeries, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hsumC]
    exact (Complex.reCLM.summable hsumC).sum_le_tsum Q fun n _ ↦ by
      by_cases hn : n = 0
      · subst hn; simp
      · rw [eulerLog_term_one_re hn]
        exact div_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (Real.log_natCast_nonneg n)) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hre_eq : (LSeries χ₁.eulerLogCoeff (σ : ℂ)).re = Real.log ‖riemannZeta (σ : ℂ)‖ := by
    rw [← DirichletCharacter.LFunction_modOne_eq, ← χ₁.exp_LSeries_eulerLogCoeff hs_re,
      Complex.norm_exp, Real.log_exp]
  exact hQ_le.trans (hre_eq.le.trans (log_norm_riemannZeta_one_add_inv_log_le hv))

private lemma euler_factor_bound {f : ArithmeticFunction ℂ} (hf1 : f 1 = 1)
    (hf : ∀ n, ‖f n‖ ≤ 1) {σ t : ℝ} (hσ : 1 < σ) (p : Nat.Primes) :
    let s : ℂ := (σ : ℂ) + Complex.I * t
    ‖∑' e : ℕ, LSeries.term (fun k ↦ f k) s ((p : ℕ) ^ e)‖ ≤
      Real.exp ((f p * starRingEnd ℂ (archTwist t p)).re / ((p : ℕ) : ℝ) ^ σ +
        5 / ((p : ℕ) : ℝ) ^ 2) := by
  intro s; have hs_re : s.re = σ := by simp [s]
  set q : ℕ := (p : ℕ); have hpr : q.Prime := p.2
  have hp2 : (2 : ℝ) ≤ q := by exact_mod_cast hpr.two_le
  have hp_pos : (0 : ℝ) < q := by linarith
  let a : ℕ → ℂ := fun n ↦ LSeries.term (fun k ↦ f k) s n
  have ha_norm : ∀ e : ℕ, ‖a (q ^ e)‖ ≤ (1 / (q : ℝ)) ^ e := fun e ↦ by
    dsimp only [a]
    rw [LSeries.term_of_ne_zero (pow_ne_zero e hpr.ne_zero), norm_div,
      Complex.norm_natCast_cpow_of_pos (pow_pos hpr.pos e), hs_re, Nat.cast_pow]
    have h1 : (q : ℝ) ^ e ≤ ((q : ℝ) ^ e) ^ σ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith)
        (by nlinarith [Nat.cast_nonneg (α := ℝ) e])
    exact (div_le_div_of_nonneg_right (hf _) (by positivity)).trans
      ((div_le_div_of_nonneg_left zero_le_one (by positivity) h1).trans_eq (one_div_pow _ _).symm)
  have hgeom : Summable (fun e : ℕ ↦ (1 / (q : ℝ)) ^ e) :=
    summable_geometric_of_lt_one (by positivity) (by rw [div_lt_one hp_pos]; linarith)
  have hsum_e : Summable (fun e : ℕ ↦ a (q ^ e)) := Summable.of_norm_bounded hgeom ha_norm
  have hsplit : ∑' e : ℕ, a (q ^ e) = 1 + a q + ∑' k : ℕ, a (q ^ (k + 2)) := by
    have h2 := (hsum_e.comp_injective Nat.succ_injective).tsum_eq_zero_add
    simp only [Function.comp_def, Nat.succ_eq_add_one] at h2
    rw [hsum_e.tsum_eq_zero_add, h2]
    simp only [pow_zero, pow_one, zero_add, add_assoc, a, LSeries.term_of_ne_zero one_ne_zero,
      hf1, Nat.cast_one, Complex.one_cpow, div_one]
  have htail : ‖∑' k : ℕ, a (q ^ (k + 2))‖ ≤ 2 / (q : ℝ) ^ 2 := by
    have h1m : 1 / 2 ≤ 1 - 1 / (q : ℝ) := by
      linarith [div_le_div_of_nonneg_left zero_le_one two_pos hp2]
    calc _ ≤ ∑' k : ℕ, ‖a (q ^ (k + 2))‖ :=
          norm_tsum_le_tsum_norm (hsum_e.norm.comp_injective (add_left_injective 2))
      _ ≤ ∑' k : ℕ, (1 / (q : ℝ)) ^ (k + 2) :=
          (hsum_e.norm.comp_injective (add_left_injective 2)).tsum_le_tsum
            (fun k ↦ ha_norm (k + 2)) (hgeom.comp_injective (add_left_injective 2))
      _ = (1 / (q : ℝ)) ^ 2 * (1 - 1 / (q : ℝ))⁻¹ := by
          simp_rw [pow_add, mul_comm _ ((1 / (q : ℝ)) ^ 2), tsum_mul_left,
            tsum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
              (by rw [div_lt_one hp_pos]; linarith)]
      _ ≤ (1 / (q : ℝ)) ^ 2 * 2 := by
          gcongr; rw [inv_le_comm₀ (by linarith) two_pos]; norm_num; rw [← one_div]; linarith
      _ = 2 / (q : ℝ) ^ 2 := by ring
  set z : ℂ := a q; have hz_norm : ‖z‖ ≤ 1 / (q : ℝ) := by simpa [z] using ha_norm 1
  have hz_re : z.re = (f q * starRingEnd ℂ (archTwist t q)).re / (q : ℝ) ^ σ := by
    rw [show z = (f q * starRingEnd ℂ (archTwist t q)) / (((q : ℝ) ^ σ : ℝ) : ℂ) by
      simp only [z, a, LSeries.term_of_ne_zero hpr.ne_zero, s,
        natCast_cpow_add_I hpr.ne_zero σ t, ← inv_archTwist_eq_conj hpr.ne_zero t]; ring,
      Complex.div_ofReal_re]
  have h1z : ‖1 + z‖ ≤ Real.exp (z.re + ‖z‖ ^ 2 / 2) := by
    have hsq : ‖1 + z‖ ^ 2 ≤ (Real.exp (z.re + ‖z‖ ^ 2 / 2)) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_one,
        Complex.normSq_eq_norm_sq, one_mul, Complex.conj_re, ← Real.exp_nat_mul,
        show 1 + ‖z‖ ^ 2 + 2 * z.re = (2 * (z.re + ‖z‖ ^ 2 / 2)) + 1 by ring]
      simpa [Nat.cast_ofNat] using Real.add_one_le_exp (2 * (z.re + ‖z‖ ^ 2 / 2))
    nlinarith [norm_nonneg (1 + z), Real.exp_pos (z.re + ‖z‖ ^ 2 / 2)]
  have hexp_ge : 1 / 2 ≤ Real.exp (z.re + ‖z‖ ^ 2 / 2) := by
    have hz_re_ge : -(1 / 2 : ℝ) ≤ z.re := by
      linarith [(abs_le.mp ((Complex.abs_re_le_norm z).trans hz_norm)).1,
        div_le_div_of_nonneg_left zero_le_one two_pos hp2]
    refine (le_trans (b := Real.exp (-(1 / 2 : ℝ))) ?_
      (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖z‖])))
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_one_lt_d9]
  have hz_sq : ‖z‖ ^ 2 / 2 ≤ 1 / (q : ℝ) ^ 2 :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz_norm 2) zero_le_two).trans
      (by rw [one_div_pow]; linarith [show (0 : ℝ) ≤ 1 / (q : ℝ) ^ 2 by positivity])
  have h4q : (2 / (q : ℝ) ^ 2) / Real.exp (z.re + ‖z‖ ^ 2 / 2) ≤ 4 / (q : ℝ) ^ 2 :=
    (div_le_div_of_nonneg_left (by positivity) (by norm_num) hexp_ge).trans_eq (by ring)
  change ‖∑' e : ℕ, a (q ^ e)‖ ≤ _; rw [hsplit]
  calc ‖1 + z + ∑' k : ℕ, a (q ^ (k + 2))‖
      ≤ Real.exp (z.re + ‖z‖ ^ 2 / 2) + 2 / (q : ℝ) ^ 2 :=
        (norm_add_le _ _).trans (add_le_add h1z htail)
    _ = Real.exp (z.re + ‖z‖ ^ 2 / 2) *
          (1 + (2 / (q : ℝ) ^ 2) / Real.exp (z.re + ‖z‖ ^ 2 / 2)) := by
        field_simp [ne_of_gt (Real.exp_pos _)]
    _ ≤ Real.exp (z.re + ‖z‖ ^ 2 / 2) * Real.exp (4 / (q : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (4 / (q : ℝ) ^ 2)])
          (Real.exp_pos _).le
    _ ≤ Real.exp ((f q * starRingEnd ℂ (archTwist t q)).re / (q : ℝ) ^ σ +
          5 / (q : ℝ) ^ 2) := by
        rw [← Real.exp_add, hz_re]
        exact Real.exp_le_exp.mpr (by
          linarith [hz_sq, show 1 / (q : ℝ) ^ 2 + 4 / (q : ℝ) ^ 2 = 5 / (q : ℝ) ^ 2 by ring])

/-- **Halász–Granville–Soundararajan Euler-product L-series upper bound**:
$\|L(f, 1 + 1/\log x + it)\| \le C (\log x) \exp(-\mathbb{D}^2(f, n^{it}; x))$. -/
theorem exists_norm_LSeries_le_log_mul_exp_neg_distanceSq_archTwist :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ArithmeticFunction ℂ}, f.IsMultiplicative →
      (∀ n, ‖f n‖ ≤ 1) → ∀ {x : ℝ}, 2 ≤ x → ∀ t : ℝ,
        ‖LSeries (fun n ↦ f n) (1 + 1 / Real.log x + Complex.I * t)‖ ≤
          C * Real.log x * Real.exp (-distanceSq f (archTwist t) x) := by
  let S2 : ℝ := ∑' p : ℕ, if p.Prime then (1 : ℝ) / (p : ℝ) ^ 2 else 0
  refine ⟨Real.exp (Real.log 3 + 30 + 5 * S2), Real.exp_pos _, fun {f} hmul hf {v} hv t ↦ ?_⟩
  have hlogv_pos : 0 < Real.log v := Real.log_pos (by linarith)
  set σ : ℝ := 1 + 1 / Real.log v; set s : ℂ := (σ : ℂ) + Complex.I * t
  rw [show (1 : ℂ) + 1 / Real.log v + Complex.I * t = s by dsimp only [s, σ]; push_cast; ring]
  have hs_re : s.re = σ := by simp [s]
  have hσ_gt1 : 1 < σ := by
    dsimp only [σ]; linarith [show (0 : ℝ) < 1 / Real.log v by positivity]
  let a : ℕ → ℂ := fun n ↦ LSeries.term (fun k ↦ f k) s n
  have hamul : ∀ {m n : ℕ}, m.Coprime n → a (m * n) = a m * a n := fun {m n} hcop ↦ by
    by_cases hm : m = 0; · subst hm; simp [a]
    by_cases hn : n = 0; · subst hn; simp [a]
    simp only [a, LSeries.term_of_ne_zero (mul_ne_zero hm hn), LSeries.term_of_ne_zero hm,
      LSeries.term_of_ne_zero hn, hmul.2 hcop, Nat.cast_mul]
    rw [show ((m : ℂ) * (n : ℂ)) ^ s = (m : ℂ) ^ s * (n : ℂ) ^ s by
      simpa only [Complex.ofReal_natCast] using
        Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) s]; ring
  have hprod := EulerProduct.eulerProduct_hasProd (by simp [a, LSeries.term_of_ne_zero, hmul.1])
    hamul ((LSeriesSummable_of_bounded_of_one_lt_re (f := fun n ↦ f n) (m := 1)
      (fun n _ ↦ hf n) (by rwa [hs_re])).norm) (by simp [a])
  let emb : {q // q ∈ primesInRange 0 v} ↪ Nat.Primes :=
    ⟨fun q ↦ ⟨q.1, (mem_primesInRange.mp q.2).1⟩,
     fun _ _ h ↦ Subtype.ext (congrArg (fun x : Nat.Primes ↦ (x : ℕ)) h)⟩
  let P₀ : Finset Nat.Primes := (primesInRange 0 v).attach.map emb
  refine le_of_tendsto hprod.norm (Filter.eventually_atTop.mpr ⟨P₀, fun P hP₀ ↦ ?_⟩)
  let Q : Finset ℕ := P.image (fun p : Nat.Primes ↦ (p : ℕ))
  have hQ_pr : ∀ p ∈ Q, p.Prime := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨q, _, rfl⟩; exact q.2
  have hsub_Q : primesInRange 0 v ⊆ Q := fun p hp ↦ Finset.mem_image.mpr
    ⟨⟨p, (mem_primesInRange.mp hp).1⟩,
      hP₀ (Finset.mem_map.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩), rfl⟩
  have hS2_Q : ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ^ 2 ≤ S2 := by
    rw [show ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ^ 2 =
        ∑ p ∈ Q, if p.Prime then (1 : ℝ) / (p : ℝ) ^ 2 else 0 from
      Finset.sum_congr rfl fun p hp ↦ by simp [hQ_pr p hp]]
    exact EulerProduct.summable_prime_one_div_sq.sum_le_tsum Q
      (fun _ _ ↦ by split_ifs <;> positivity)
  have hQ_inv := sum_primes_rpow_neg_le_log_three_mul_log hv Q hQ_pr
  have hdiff_le : distanceSq f (archTwist t) v -
      ∑ p ∈ primesInRange 0 v,
        (1 - (f p * starRingEnd ℂ (archTwist t p)).re) / (p : ℝ) ^ σ ≤ 30 := by
    rw [distanceSq_def, distanceSqOn_def, ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun p hp ↦ ?_ : _ ≤ ∑ p ∈ primesInRange 0 v,
        2 * ((1 : ℝ) / (p : ℝ) - 1 / (p : ℝ) ^ σ)).trans
      (by rw [← Finset.mul_sum]; linarith [sum_primes_inv_sub_rpow_le hv])
    have hpr := (mem_primesInRange.mp hp).1
    have hsub_nn : 0 ≤ (1 : ℝ) / (p : ℝ) - 1 / (p : ℝ) ^ σ := sub_nonneg.mpr <|
      div_le_div_of_nonneg_left zero_le_one (Nat.cast_pos.mpr hpr.pos) (by
        conv_lhs => rw [← Real.rpow_one (p : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpr.one_lt.le) hσ_gt1.le)
    have h2 : 1 - (f p * starRingEnd ℂ (archTwist t p)).re ≤ 2 := by
      linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans
        (norm_mul_conj_le_one' (hf p) (norm_archTwist_le_one t p)))).1]
    rw [show (1 - (f p * starRingEnd ℂ (archTwist t p)).re) / (p : ℝ) -
        (1 - (f p * starRingEnd ℂ (archTwist t p)).re) / (p : ℝ) ^ σ =
        (1 - (f p * starRingEnd ℂ (archTwist t p)).re) *
          ((1 : ℝ) / (p : ℝ) - 1 / (p : ℝ) ^ σ) by ring]
    nlinarith
  have hre_Q : ∑ p ∈ Q, (f p * starRingEnd ℂ (archTwist t p)).re / (p : ℝ) ^ σ ≤
      Real.log 3 + 30 + Real.log (Real.log v) - distanceSq f (archTwist t) v := by
    have hsplit : ∑ p ∈ Q, (f p * starRingEnd ℂ (archTwist t p)).re / (p : ℝ) ^ σ =
        (∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ^ σ) -
          ∑ p ∈ Q, (1 - (f p * starRingEnd ℂ (archTwist t p)).re) / (p : ℝ) ^ σ := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsub_sum := Finset.sum_le_sum_of_subset_of_nonneg hsub_Q (f := fun p : ℕ ↦
      (1 - (f p * starRingEnd ℂ (archTwist t p)).re) / (p : ℝ) ^ σ) fun p _ _ ↦
        div_nonneg (one_sub_re_mul_conj_nonneg' (hf p) (norm_archTwist_le_one t p)) (by positivity)
    linarith
  have hP_sum : ∑ p ∈ P, ((f p * starRingEnd ℂ (archTwist t p)).re / ((p : ℕ) : ℝ) ^ σ +
      5 / ((p : ℕ) : ℝ) ^ 2) ≤
      Real.log 3 + 30 + 5 * S2 + Real.log (Real.log v) - distanceSq f (archTwist t) v := by
    have hPQ : ∑ p ∈ P, ((f p * starRingEnd ℂ (archTwist t p)).re / ((p : ℕ) : ℝ) ^ σ +
        5 / ((p : ℕ) : ℝ) ^ 2) =
        ∑ p ∈ Q, ((f p * starRingEnd ℂ (archTwist t p)).re / (p : ℝ) ^ σ + 5 / (p : ℝ) ^ 2) :=
      Finset.sum_nbij (fun p : Nat.Primes ↦ (p : ℕ))
        (fun p hp ↦ Finset.mem_image.mpr ⟨p, hp, rfl⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun _ hn ↦ by rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩)
        fun _ _ ↦ rfl
    rw [hPQ, Finset.sum_add_distrib, show ∑ p ∈ Q, 5 / (p : ℝ) ^ 2 =
      5 * ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    linarith
  calc ‖∏ p ∈ P, ∑' e : ℕ, a ((p : ℕ) ^ e)‖
      = ∏ p ∈ P, ‖∑' e : ℕ, a ((p : ℕ) ^ e)‖ := norm_prod _ _
    _ ≤ ∏ p ∈ P, Real.exp ((f p * starRingEnd ℂ (archTwist t p)).re / ((p : ℕ) : ℝ) ^ σ +
          5 / ((p : ℕ) : ℝ) ^ 2) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          (fun p _ ↦ euler_factor_bound hmul.1 hf hσ_gt1 p)
    _ = Real.exp (∑ p ∈ P, ((f p * starRingEnd ℂ (archTwist t p)).re / ((p : ℕ) : ℝ) ^ σ +
          5 / ((p : ℕ) : ℝ) ^ 2)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (Real.log 3 + 30 + 5 * S2 + Real.log (Real.log v) -
          distanceSq f (archTwist t) v) := Real.exp_le_exp.mpr hP_sum
    _ = Real.exp (Real.log 3 + 30 + 5 * S2) * Real.log v *
          Real.exp (-distanceSq f (archTwist t) v) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hlogv_pos]

private lemma isMultiplicative_pmul' {f g : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative) : (f.pmul g).IsMultiplicative :=
  ⟨by rw [ArithmeticFunction.pmul_apply, hf.1, hg.1, mul_one], fun hcop ↦ by
    simp only [ArithmeticFunction.pmul_apply, hf.2 hcop, hg.2 hcop]; ring⟩

/-- **Character-twisted Halász–Granville–Soundararajan Euler-product L-series upper bound**:
$\|L(f\overline{\chi}, 1 + 1/\log x + it)\| \le
C (\log x) \exp(-\mathbb{D}^2(f, \chi(\cdot)(\cdot)^{it}; x))$. -/
theorem exists_norm_LSeries_twisted_le_log_mul_exp_neg_distanceSq :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ArithmeticFunction ℂ}, f.IsMultiplicative →
      (∀ n, ‖f n‖ ≤ 1) → ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ}, 2 ≤ x → ∀ t : ℝ,
        ‖LSeries (fun n ↦ f n * starRingEnd ℂ (χ (n : ZMod q)))
            (1 + 1 / Real.log x + Complex.I * t)‖ ≤
          C * Real.log x * Real.exp (-distanceSq f (dirichletTwist χ t) x) := by
  obtain ⟨C, hC, hL⟩ := exists_norm_LSeries_le_log_mul_exp_neg_distanceSq_archTwist
  refine ⟨C, hC, fun {f} hf_mult hf {q} χ {x} hx t ↦ ?_⟩
  let g : ArithmeticFunction ℂ := f.pmul (toArithmeticFunction (fun n : ℕ ↦ χ⁻¹ (n : ZMod q)))
  have hg_mult : g.IsMultiplicative := isMultiplicative_pmul' hf_mult
    χ⁻¹.isCompletelyMultiplicative_toArithmeticFunction.isMultiplicative
  have hg_apply : ∀ n : ℕ, n ≠ 0 → g n = f n * starRingEnd ℂ (χ (n : ZMod q)) := fun n hn ↦ by
    rw [ArithmeticFunction.pmul_apply, ← χ⁻¹.apply_eq_toArithmeticFunction_apply hn,
      conj_dirichletCharacter_eq_inv']
  have hg_bdd : ∀ n : ℕ, ‖g n‖ ≤ 1 := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; simp [g]
    · rw [hg_apply n hn, norm_mul, Complex.norm_conj]
      simpa only [mul_one] using mul_le_mul (hf n) (χ.norm_le_one (n : ZMod q))
        (norm_nonneg _) zero_le_one
  have hL_eq : LSeries (fun n ↦ g n) (1 + 1 / Real.log x + Complex.I * t) =
      LSeries (fun n ↦ f n * starRingEnd ℂ (χ (n : ZMod q)))
        (1 + 1 / Real.log x + Complex.I * t) := LSeries_congr (fun hn ↦ hg_apply _ hn) _
  have hD_eq : distanceSq g (archTwist t) x = distanceSq f (dirichletTwist χ t) x := by
    rw [distanceSq_def, distanceSq_def, ← distanceSqOn_dirichletTwist_mul_conj χ f t 0 x,
      distanceSqOn_def, distanceSqOn_def]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [hg_apply p (mem_primesInRange.mp hp).1.ne_zero]
  simpa only [hL_eq, hD_eq] using hL hg_mult hg_bdd hx t

/-- **Euler-log pretentious distance lower bound for Dirichlet $L$-functions**:
$\log\log x - \log \|L(\psi^{-1}, 1 + 1/\log x + it)\| - C_1 \le
\mathbb{D}^2(1, \psi(\cdot)(\cdot)^{it}; x)$. -/
theorem exists_log_log_sub_log_norm_LFunction_le_distanceSq :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {Q : ℕ} [NeZero Q] (ψ : DirichletCharacter ℂ Q) (t : ℝ) {x : ℝ},
      3 ≤ x →
      Real.log (Real.log x) -
          Real.log ‖ψ⁻¹.LFunction (1 + 1 / Real.log x + Complex.I * t)‖ - C₁ ≤
        distanceSq (fun _ ↦ 1) (dirichletTwist ψ t) x := by
  let M₀ : ℝ := EulerProduct.meisselMertensConstant
  refine ⟨max 0 (Real.log 3 + 90 - 2 * M₀), le_max_left _ _, fun {Q} _ ψ t {x} hx ↦ ?_⟩
  have hx2 : 2 ≤ x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx_ge : (1 / 2 : ℝ) < Real.log x :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
      (Real.log_le_log two_pos hx2)
  set σ : ℝ := 1 + 1 / Real.log x; set s : ℂ := (σ : ℂ) + Complex.I * (t : ℂ)
  have hs_eq : (1 : ℂ) + 1 / (Real.log x : ℂ) + Complex.I * (t : ℂ) = s := by
    dsimp only [s, σ]; push_cast; ring
  have hσ : 1 < σ := by
    dsimp only [σ]; linarith [show (0 : ℝ) < 1 / Real.log x by positivity]
  have hs_re : 1 < s.re := by rw [show s.re = σ by simp [s]]; exact hσ
  have hσ_re : 1 < (σ : ℂ).re := by simpa using hσ
  let χ₁ : DirichletCharacter ℂ 1 := 1
  let a : ℕ → ℝ := fun n ↦ (LSeries.term χ₁.eulerLogCoeff (σ : ℂ) n).re
  let b : ℕ → ℝ := fun n ↦ (LSeries.term ψ⁻¹.eulerLogCoeff s n).re
  have ha_sum : Summable a := Complex.reCLM.summable (χ₁.LSeriesSummable_eulerLogCoeff hσ_re)
  have hb_sum : Summable b := Complex.reCLM.summable (ψ⁻¹.LSeriesSummable_eulerLogCoeff hs_re)
  have ha_tsum : ∑' n, a n = Real.log ‖riemannZeta (σ : ℂ)‖ := by
    have hre : ∑' n, a n = (LSeries χ₁.eulerLogCoeff (σ : ℂ)).re := by
      rw [LSeries, ← Complex.reCLM_apply,
        Complex.reCLM.map_tsum (χ₁.LSeriesSummable_eulerLogCoeff hσ_re)]; rfl
    rw [hre, ← DirichletCharacter.LFunction_modOne_eq, ← χ₁.exp_LSeries_eulerLogCoeff hσ_re,
      Complex.norm_exp, Real.log_exp]
  have hb_tsum : ∑' n, b n = Real.log ‖ψ⁻¹.LFunction s‖ := by
    have hre : ∑' n, b n = (LSeries ψ⁻¹.eulerLogCoeff s).re := by
      rw [LSeries, ← Complex.reCLM_apply,
        Complex.reCLM.map_tsum (ψ⁻¹.LSeriesSummable_eulerLogCoeff hs_re)]; rfl
    rw [hre, ← ψ⁻¹.exp_LSeries_eulerLogCoeff hs_re, Complex.norm_exp, Real.log_exp]
  have hab_nn : ∀ n : ℕ, 0 ≤ a n + b n := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; simp [a, b]
    · have hbn : ‖LSeries.term ψ⁻¹.eulerLogCoeff s n‖ ≤ a n := by
        rw [LSeries.term_of_ne_zero hn, ψ⁻¹.eulerLogCoeff_apply, norm_div, norm_div, norm_mul,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), show s.re = σ by simp [s],
          Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n)),
          Real.norm_of_nonneg (Real.log_natCast_nonneg n),
          show a n = _ from eulerLog_term_one_re hn]
        have h1 : ‖ψ⁻¹ (n : ZMod Q)‖ * ArithmeticFunction.vonMangoldt n ≤
            1 * ArithmeticFunction.vonMangoldt n :=
          mul_le_mul_of_nonneg_right (ψ⁻¹.norm_le_one (n : ZMod Q))
            (ArithmeticFunction.vonMangoldt_nonneg (n := n))
        rw [one_mul] at h1
        exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1
          (Real.log_natCast_nonneg n)) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      linarith [(neg_le_abs (b n)).trans ((Complex.abs_re_le_norm _).trans hbn)]
  have hsum_add : ∑ p ∈ primesInRange 0 x, (a p + b p) ≤
      Real.log ‖riemannZeta (σ : ℂ)‖ + Real.log ‖ψ⁻¹.LFunction s‖ := by
    have h1 := (ha_sum.add hb_sum).sum_le_tsum (primesInRange 0 x) fun n _ ↦ hab_nn n
    rwa [ha_sum.tsum_add hb_sum, ha_tsum, hb_tsum] at h1
  have hap : ∀ p ∈ primesInRange 0 x, a p = 1 / (p : ℝ) ^ σ := fun p hp ↦ by
    have hpr := (mem_primesInRange.mp hp).1
    rw [show a p = (LSeries.term χ₁.eulerLogCoeff (σ : ℂ) p).re from rfl,
      LSeries.term_of_ne_zero hpr.ne_zero, χ₁.eulerLogCoeff_prime hpr,
      show χ₁ (p : ZMod 1) = 1 by rw [Subsingleton.elim (p : ZMod 1) 1, map_one],
      ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg p),
      ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  have hsum_sub : ∑ p ∈ primesInRange 0 x, (a p - b p) ≤
      distanceSq (fun _ ↦ 1) (dirichletTwist ψ t) x := by
    rw [distanceSq_def, distanceSqOn_def]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hpr := (mem_primesInRange.mp hp).1
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
    have hbp : b p = (1 * starRingEnd ℂ (dirichletTwist ψ t p)).re / (p : ℝ) ^ σ := by
      have hterm : LSeries.term ψ⁻¹.eulerLogCoeff s p =
          (1 * starRingEnd ℂ (dirichletTwist ψ t p)) / (((p : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [LSeries.term_of_ne_zero hpr.ne_zero, ψ⁻¹.eulerLogCoeff_prime hpr,
          natCast_cpow_add_I hpr.ne_zero σ t, dirichletTwist_apply_of_ne_zero ψ t hpr.ne_zero,
          ← archTwist_apply_of_ne_zero t hpr.ne_zero, map_mul, conj_dirichletCharacter_eq_inv',
          one_mul, ← inv_archTwist_eq_conj hpr.ne_zero t]; ring
      rw [show b p = (LSeries.term ψ⁻¹.eulerLogCoeff s p).re from rfl, hterm,
        Complex.div_ofReal_re]
    rw [hap p hp, hbp, ← sub_div]
    refine div_le_div_of_nonneg_left
      (one_sub_re_mul_conj_nonneg' norm_one.le (norm_dirichletTwist_le_one ψ t p)) hp_pos ?_
    conv_lhs => rw [← Real.rpow_one (p : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpr.one_lt.le) hσ.le
  have hcomb : 2 * ∑ p ∈ primesInRange 0 x, (1 : ℝ) / (p : ℝ) ^ σ =
      (∑ p ∈ primesInRange 0 x, (a p + b p)) + ∑ p ∈ primesInRange 0 x, (a p - b p) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [hap p hp]; ring
  have hmert : Real.log (Real.log x) + M₀ - 30 ≤ ∑ p ∈ primesInRange 0 x, (1 : ℝ) / (p : ℝ) := by
    have hm := (abs_le.mp
      (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hx2)).1
    have h30 : 15 / Real.log x ≤ 30 := (div_le_iff₀ hlogx_pos).mpr (by linarith)
    rw [EulerProduct.mertensSecondSum_eq, Nat.primesLE_eq_filter_Icc_one,
      ← primesInRange_zero_eq_filter_Icc' (by linarith)] at hm
    dsimp only [M₀]; linarith
  have hdiff : (∑ p ∈ primesInRange 0 x, (1 : ℝ) / (p : ℝ)) -
      ∑ p ∈ primesInRange 0 x, (1 : ℝ) / (p : ℝ) ^ σ ≤ 15 := by
    rw [← Finset.sum_sub_distrib]; exact sum_primes_inv_sub_rpow_le hx2
  have hζ := log_norm_riemannZeta_one_add_inv_log_le hx2
  have hmax : Real.log 3 + 90 - 2 * M₀ ≤ max 0 (Real.log 3 + 90 - 2 * M₀) := le_max_right _ _
  rw [hs_eq]; linarith

private lemma distanceSq_one_dirichletTwist_one (τ x : ℝ) :
    distanceSq (fun _ ↦ 1) (dirichletTwist (1 : DirichletCharacter ℂ 1) τ) x =
      distanceSq (fun _ ↦ 1) (archTwist τ) x := by
  rw [distanceSq_def, distanceSq_def, distanceSqOn_def, distanceSqOn_def]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hne : p ≠ 0 := (mem_primesInRange.mp hp).1.ne_zero
  rw [dirichletTwist_apply_of_ne_zero _ τ hne, archTwist_apply_of_ne_zero τ hne,
    show (1 : DirichletCharacter ℂ 1) (p : ZMod 1) = 1 by
      rw [Subsingleton.elim (p : ZMod 1) 1, map_one], one_mul, one_mul, one_mul]

/-- **Euler-log pretentious distance lower bound for the Riemann zeta function**:
$\log\log x - \log \|\zeta(1 + 1/\log x + it)\| - C_1 \le \mathbb{D}^2(1, n^{it}; x)$. -/
theorem exists_log_log_sub_log_norm_riemannZeta_le_distanceSq :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (t : ℝ) {x : ℝ}, 3 ≤ x →
      Real.log (Real.log x) -
          Real.log ‖riemannZeta (1 + 1 / Real.log x + Complex.I * t)‖ - C₁ ≤
        distanceSq (fun _ ↦ 1) (archTwist t) x := by
  obtain ⟨C₁, hC₁, hL⟩ := exists_log_log_sub_log_norm_LFunction_le_distanceSq
  refine ⟨C₁, hC₁, fun t {x} hx ↦ ?_⟩
  have h1 := hL (1 : DirichletCharacter ℂ 1) t hx
  rw [inv_one, DirichletCharacter.LFunction_modOne_eq, distanceSq_one_dirichletTwist_one] at h1
  exact h1

end EulerProductBounds

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete sharpness witness: collinear unimodular values $(1, 1, -1)$ on $\{2, 3\}$ attain exact
triangle equality with strictly positive distance $\sqrt{5/3}$. -/
theorem weightedDistance_triangle_eq_collinear_two_three :
    let w : ℕ → ℝ := fun p ↦ (p : ℝ)⁻¹
    let S : Finset ℕ := {2, 3}
    0 < weightedDistance w S (fun _ ↦ 1) (fun _ ↦ -1) ∧
      weightedDistance w S (fun _ ↦ 1) (fun _ ↦ -1) =
        weightedDistance w S (fun _ ↦ 1) (fun _ ↦ 1) +
          weightedDistance w S (fun _ ↦ 1) (fun _ ↦ -1) := by
  intro w S
  have h11 : weightedDistance w S (fun _ ↦ 1) (fun _ ↦ 1) = 0 :=
    weightedDistance_self_of_norm_eq_one fun _ _ ↦ norm_one
  have hsq : weightedDistanceSq w S (fun _ ↦ 1) (fun _ ↦ -1) = (5 / 3 : ℝ) := by
    rw [weightedDistanceSq_def]; simp [w, S]; norm_num
  exact ⟨by rw [weightedDistance_def, hsq]; exact Real.sqrt_pos.mpr (by norm_num),
    by rw [h11, zero_add]⟩

/-- Concrete non-degeneracy witness: orthogonal unimodular values $(1, i, -1)$ on $\{2, 3\}$
satisfy strict triangle inequality $\sqrt{5/3} < \sqrt{5/6} + \sqrt{5/6}$. -/
theorem weightedDistance_triangle_lt_orthogonal_two_three :
    let w : ℕ → ℝ := fun p ↦ (p : ℝ)⁻¹
    let S : Finset ℕ := {2, 3}
    weightedDistance w S (fun _ ↦ 1) (fun _ ↦ -1) <
      weightedDistance w S (fun _ ↦ 1) (fun _ ↦ Complex.I) +
        weightedDistance w S (fun _ ↦ Complex.I) (fun _ ↦ -1) := by
  intro w S
  have hfh : weightedDistanceSq w S (fun _ ↦ 1) (fun _ ↦ -1) = (5 / 3 : ℝ) := by
    rw [weightedDistanceSq_def]; simp [w, S]; norm_num
  have hfg : weightedDistanceSq w S (fun _ ↦ 1) (fun _ ↦ Complex.I) = (5 / 6 : ℝ) := by
    rw [weightedDistanceSq_def]; simp [w, S]; norm_num
  have hgh : weightedDistanceSq w S (fun _ ↦ Complex.I) (fun _ ↦ -1) = (5 / 6 : ℝ) := by
    rw [weightedDistanceSq_def]; simp [w, S]; norm_num
  rw [weightedDistance_def, weightedDistance_def, weightedDistance_def, hfh, hfg, hgh]
  exact (Real.sqrt_lt' (by positivity)).mpr (by
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 6); nlinarith)

end Witnesses

end Pretentious
