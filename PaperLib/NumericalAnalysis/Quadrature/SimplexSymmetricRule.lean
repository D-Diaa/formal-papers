module

public import PaperLib.NumericalAnalysis.Quadrature.SimplexPrism
import PaperLib.NumericalAnalysis.Quadrature.SimplexDirichlet
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Symmetric and Conical-Product Simplex Quadrature Rules

Constructs and verifies symmetric quadrature rules on the unit reference triangle and unit
reference tetrahedron alongside anisotropic conical-product Gauss–Jacobi quadrature on the
reference triangle:

* **Hammer–Marlowe–Stroud / Dunavant 6-point degree-4 rule on the reference triangle**
  (`Fin 2 × Fin 3`): two 3-point cyclic orbits with strictly interior nodes, strictly positive
  weights summing to `1 / 2`, and exact integration of all bivariate polynomials of total
  degree `≤ 4`.
* **Anisotropic conical-product Gauss–Jacobi quadrature on the reference triangle**
  (`Fin m₁ × Fin m₂`): unequal-order Duffy product of `m₁`-point `(1 - u) ^ 1` and `m₂`-point
  unit-interval Jacobi rules, with strictly interior nodes, node injectivity, strictly positive
  weights summing to `1 / 2`, and exactness whenever `P.totalDegree < 2 * m₁` and every
  monomial degree in `x 1` is `< 2 * m₂`.
* **Keast (1986) 11-point degree-4 rule on the reference tetrahedron** (`Fin 11`):
  centroid, 4-orbit, and 6-orbit symmetric nodes strictly inside the open unit tetrahedron,
  weights summing to `1 / 6`, and exact integration of all trivariate polynomials of total
  degree `≤ 4`.
* **Positive-weight 11-point degree-3 rule on the reference tetrahedron** (`Fin 11`):
  rational 3-orbit rule with strictly interior nodes, strictly positive weights summing to `1 / 6`,
  and exact integration of all trivariate polynomials of total degree `≤ 3`.

## Main declarations

* Triangle 6-point degree-4 rule: `Quadrature.triangleSixPointNode`,
  `Quadrature.triangleSixPointNode_def`, `Quadrature.triangleSixPointNode_zero`,
  `Quadrature.triangleSixPointNode_one`, `Quadrature.triangleSixPointWeight`,
  `Quadrature.triangleSixPointWeight_def`, `Quadrature.triangleSixPointQuad`,
  `Quadrature.triangleSixPointQuad_def`, `Quadrature.triangleSixPointNode_mem_interior`,
  `Quadrature.triangleSixPointWeight_pos`, `Quadrature.sum_triangleSixPointWeight`,
  `Quadrature.triangleSixPointQuad_zero`, `Quadrature.triangleSixPointQuad_add`,
  `Quadrature.triangleSixPointQuad_smul`, `Quadrature.triangleSixPointQuad_const`,
  `Quadrature.triangleSixPointQuad_nonneg`,
  `Quadrature.triangleIntegral_mvPolynomial_eq_sixPointQuad`.
* Triangle anisotropic conical-product rule: `Quadrature.triangleConicalNode`,
  `Quadrature.triangleConicalNode_def`, `Quadrature.triangleConicalNode_zero`,
  `Quadrature.triangleConicalNode_one`, `Quadrature.triangleConicalWeight`,
  `Quadrature.triangleConicalWeight_def`, `Quadrature.triangleConicalQuad`,
  `Quadrature.triangleConicalQuad_def`, `Quadrature.triangleConicalNode_mem_interior`,
  `Quadrature.triangleConicalNode_injective`, `Quadrature.triangleConicalWeight_pos`,
  `Quadrature.sum_triangleConicalWeight`, `Quadrature.card_triangleConicalIndex`,
  `Quadrature.card_image_triangleConicalNode`, `Quadrature.triangleConicalQuad_zero`,
  `Quadrature.triangleConicalQuad_add`, `Quadrature.triangleConicalQuad_smul`,
  `Quadrature.triangleConicalQuad_const`, `Quadrature.triangleConicalQuad_nonneg`,
  `Quadrature.triangleIntegral_monomial_eq_conicalQuad`,
  `Quadrature.triangleIntegral_mvPolynomial_eq_conicalQuad`.
* Tetrahedron Keast 11-point degree-4 rule: `Quadrature.tetraKeastElevenNode`,
  `Quadrature.tetraKeastElevenNode_def`, `Quadrature.tetraKeastElevenWeight`,
  `Quadrature.tetraKeastElevenWeight_def`, `Quadrature.tetraKeastElevenQuad`,
  `Quadrature.tetraKeastElevenQuad_def`, `Quadrature.tetraKeastElevenNode_mem_interior`,
  `Quadrature.sum_tetraKeastElevenWeight`, `Quadrature.tetraKeastElevenQuad_zero`,
  `Quadrature.tetraKeastElevenQuad_add`, `Quadrature.tetraKeastElevenQuad_smul`,
  `Quadrature.tetraKeastElevenQuad_const`,
  `Quadrature.tetraIntegral_mvPolynomial_eq_keastElevenQuad`.
* Tetrahedron positive-weight 11-point degree-3 rule: `Quadrature.tetraElevenPosNode`,
  `Quadrature.tetraElevenPosNode_def`, `Quadrature.tetraElevenPosWeight`,
  `Quadrature.tetraElevenPosWeight_def`, `Quadrature.tetraElevenPosQuad`,
  `Quadrature.tetraElevenPosQuad_def`, `Quadrature.tetraElevenPosNode_mem_interior`,
  `Quadrature.tetraElevenPosWeight_pos`, `Quadrature.sum_tetraElevenPosWeight`,
  `Quadrature.tetraElevenPosQuad_zero`, `Quadrature.tetraElevenPosQuad_add`,
  `Quadrature.tetraElevenPosQuad_smul`, `Quadrature.tetraElevenPosQuad_const`,
  `Quadrature.tetraElevenPosQuad_nonneg`,
  `Quadrature.tetraIntegral_mvPolynomial_eq_elevenPosQuad`.
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped Polynomial

namespace Quadrature

/-! ### Private integration, polynomial, and radical helpers -/

private lemma vec2_zero (x y : ℝ) : ![x, y] 0 = x := rfl

private lemma vec2_one (x y : ℝ) : ![x, y] 1 = y := rfl

private lemma vec3_zero (x y z : ℝ) : ![x, y, z] 0 = x := rfl

private lemma vec3_one (x y z : ℝ) : ![x, y, z] 1 = y := rfl

private lemma vec3_two (x y z : ℝ) : ![x, y, z] 2 = z := rfl

private lemma integral_pow_zero_right (r : ℝ) (n : ℕ) :
    ∫ t in (0 : ℝ)..r, t ^ n = r ^ (n + 1) / ((n : ℝ) + 1) := by
  rw [integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]

private lemma integral_pow_mul_sub_pow (r : ℝ) (b c : ℕ) :
    ∫ y in (0 : ℝ)..r, y ^ b * (r - y) ^ c =
      r ^ (b + c + 1) * ∫ v in (0 : ℝ)..1, v ^ b * (1 - v) ^ c := by
  by_cases hr : r = 0
  · subst hr; simp
  · have hcomp := intervalIntegral.integral_comp_mul_left
      (fun y : ℝ ↦ y ^ b * (r - y) ^ c) hr (a := (0 : ℝ)) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    have hfun : (fun v : ℝ ↦ (r * v) ^ b * (r - r * v) ^ c) =
        fun v ↦ r ^ (b + c) * (v ^ b * (1 - v) ^ c) := by
      ext v; rw [mul_pow, show r - r * v = r * (1 - v) by ring, mul_pow, pow_add]; ring
    rw [hfun, intervalIntegral.integral_const_mul] at hcomp
    have hmul := congrArg (r * ·) hcomp.symm
    rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul, ← mul_assoc, ← pow_succ'] at hmul
    exact hmul

private lemma integral_sum_mul_of_cont {ι : Type*} (s : Finset ι) (a b : ℝ) (c : ι → ℝ)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ x in a..b, ∑ i ∈ s, c i * f i x = ∑ i ∈ s, c i * ∫ x in a..b, f i x := by
  rw [intervalIntegral.integral_finsetSum fun i hi ↦
    ((hf i hi).const_mul (c i)).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun _ _ ↦ intervalIntegral.integral_const_mul _ _

private lemma natDegree_X_pow_mul_one_sub_X_pow_le (a b : ℕ) :
    (Polynomial.X ^ a * (1 - Polynomial.X : ℝ[X]) ^ b).natDegree ≤ a + b := by
  have h1 : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have h2 : ((1 - Polynomial.X : ℝ[X]) ^ b).natDegree ≤ b :=
    Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left b h1)
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (Polynomial.natDegree_X_pow_le a) h2)

private lemma eval_mvPoly_fin2 (P : MvPolynomial (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    MvPolynomial.eval x P = ∑ d ∈ P.support, P.coeff d * (x 0 ^ d 0 * x 1 ^ d 1) := by
  rw [MvPolynomial.eval_eq']; exact Finset.sum_congr rfl fun d _ ↦ by rw [Fin.prod_univ_two]

private lemma eval_mvPoly_fin3 (P : MvPolynomial (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    MvPolynomial.eval x P = ∑ d ∈ P.support, P.coeff d * (x 0 ^ d 0 * x 1 ^ d 1 * x 2 ^ d 2) := by
  rw [MvPolynomial.eval_eq']; exact Finset.sum_congr rfl fun d _ ↦ by rw [Fin.prod_univ_three]

private lemma sum_weighted_finsetSum {ι κ : Type*} [Fintype ι] (s : Finset κ) (w : ι → ℝ)
    (c : κ → ℝ) (g : κ → ι → ℝ) :
    ∑ p : ι, w p * (∑ d ∈ s, c d * g d p) = ∑ d ∈ s, c d * (∑ p : ι, w p * g d p) := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_le_totalDegree_fin2 {P : MvPolynomial (Fin 2) ℝ} {d : Fin 2 →₀ ℕ}
    (hd : d ∈ P.support) : d 0 + d 1 ≤ P.totalDegree := by
  have hsum : d.sum (fun _ e ↦ e) = d 0 + d 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  rw [← hsum]; exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ e ↦ e) hd

private lemma sum_le_totalDegree_fin3 {P : MvPolynomial (Fin 3) ℝ} {d : Fin 3 →₀ ℕ}
    (hd : d ∈ P.support) : d 0 + d 1 + d 2 ≤ P.totalDegree := by
  have hsum : d.sum (fun _ e ↦ e) = d 0 + d 1 + d 2 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
  rw [← hsum]; exact Finset.le_sup (f := fun s : Fin 3 →₀ ℕ ↦ s.sum fun _ e ↦ e) hd

private lemma triangleIntegral_eq_sum_support (P : MvPolynomial (Fin 2) ℝ) :
    triangleIntegral (fun x ↦ MvPolynomial.eval x P) =
      ∑ d ∈ P.support, P.coeff d * triangleIntegral (fun x ↦ x 0 ^ d 0 * x 1 ^ d 1) := by
  rw [triangleIntegral_def]
  have hinner : ∀ x : ℝ, ∫ y in (0 : ℝ)..(1 - x), MvPolynomial.eval ![x, y] P =
      ∑ d ∈ P.support, P.coeff d * ∫ y in (0 : ℝ)..(1 - x), x ^ d 0 * y ^ d 1 := fun x ↦ by
    simp_rw [eval_mvPoly_fin2, vec2_zero, vec2_one]
    exact integral_sum_mul_of_cont P.support 0 (1 - x) P.coeff
      (fun d y ↦ x ^ d 0 * y ^ d 1) (fun _ _ ↦ by fun_prop)
  simp_rw [hinner]
  rw [integral_sum_mul_of_cont P.support 0 1 P.coeff
    (fun d x ↦ ∫ y in (0 : ℝ)..(1 - x), x ^ d 0 * y ^ d 1) (fun d _ ↦ by
      simp_rw [intervalIntegral.integral_const_mul, integral_pow_zero_right]; fun_prop)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [triangleIntegral_def]; simp_rw [vec2_zero, vec2_one]

private lemma tetraIntegral_eq_sum_support (P : MvPolynomial (Fin 3) ℝ) :
    tetraIntegral (fun x ↦ MvPolynomial.eval x P) =
      ∑ d ∈ P.support, P.coeff d *
        tetraIntegral (fun x ↦ x 0 ^ d 0 * x 1 ^ d 1 * x 2 ^ d 2) := by
  rw [tetraIntegral_def]
  have hz : ∀ x y : ℝ, ∫ z in (0 : ℝ)..(1 - x - y), MvPolynomial.eval ![x, y, z] P =
      ∑ d ∈ P.support, P.coeff d *
        ∫ z in (0 : ℝ)..(1 - x - y), x ^ d 0 * y ^ d 1 * z ^ d 2 := fun x y ↦ by
    simp_rw [eval_mvPoly_fin3, vec3_zero, vec3_one, vec3_two]
    exact integral_sum_mul_of_cont P.support 0 (1 - x - y) P.coeff
      (fun d z ↦ x ^ d 0 * y ^ d 1 * z ^ d 2) (fun _ _ ↦ by fun_prop)
  have hy : ∀ x : ℝ, ∫ y in (0 : ℝ)..(1 - x), ∫ z in (0 : ℝ)..(1 - x - y),
      MvPolynomial.eval ![x, y, z] P =
      ∑ d ∈ P.support, P.coeff d * ∫ y in (0 : ℝ)..(1 - x),
        ∫ z in (0 : ℝ)..(1 - x - y), x ^ d 0 * y ^ d 1 * z ^ d 2 := fun x ↦ by
    simp_rw [hz]
    exact integral_sum_mul_of_cont P.support 0 (1 - x) P.coeff
      (fun d y ↦ ∫ z in (0 : ℝ)..(1 - x - y), x ^ d 0 * y ^ d 1 * z ^ d 2) (fun d _ ↦ by
        simp_rw [intervalIntegral.integral_const_mul, integral_pow_zero_right]; fun_prop)
  simp_rw [hy]
  rw [integral_sum_mul_of_cont P.support 0 1 P.coeff
    (fun d x ↦ ∫ y in (0 : ℝ)..(1 - x), ∫ z in (0 : ℝ)..(1 - x - y), x ^ d 0 * y ^ d 1 * z ^ d 2)
    (fun d _ ↦ by
      have hzin : ∀ x y : ℝ, ∫ z in (0 : ℝ)..(1 - x - y), x ^ d 0 * y ^ d 1 * z ^ d 2 =
          (x ^ d 0 / ((d 2 : ℝ) + 1)) * (y ^ d 1 * ((1 - x) - y) ^ (d 2 + 1)) := fun x y ↦ by
        rw [intervalIntegral.integral_const_mul, integral_pow_zero_right]; ring
      simp_rw [hzin, intervalIntegral.integral_const_mul,
        integral_pow_mul_sub_pow (1 - _) (d 1) (d 2 + 1)]
      fun_prop)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [tetraIntegral_def]; simp_rw [vec3_zero, vec3_one, vec3_two]

private lemma triangleIntegral_monomial_eq_factorial (a b : ℕ) :
    triangleIntegral (fun x ↦ x 0 ^ a * x 1 ^ b) =
      ((a.factorial * b.factorial : ℕ) : ℝ) / (((a + b + 2).factorial : ℕ) : ℝ) := by
  rw [triangleIntegral_def]
  have hinner : ∀ x : ℝ, ∫ y in (0 : ℝ)..(1 - x), x ^ a * y ^ b =
      (1 / ((b : ℝ) + 1)) * (x ^ a * (1 - x) ^ (b + 1)) := fun x ↦ by
    rw [intervalIntegral.integral_const_mul, integral_pow_zero_right]; ring
  simp_rw [vec2_zero, vec2_one, hinner, intervalIntegral.integral_const_mul,
    intervalIntegral_pow_mul_one_sub_pow a (b + 1)]
  have hb1 : (b : ℝ) + 1 ≠ 0 := by positivity
  have hfac : a + (b + 1) + 1 = a + b + 2 := by omega
  rw [hfac, Nat.factorial_succ b]
  push_cast
  field_simp [hb1]

private lemma tetraIntegral_monomial_eq_factorial (a b c : ℕ) :
    tetraIntegral (fun x ↦ x 0 ^ a * x 1 ^ b * x 2 ^ c) =
      ((a.factorial * b.factorial * c.factorial : ℕ) : ℝ) /
        (((a + b + c + 3).factorial : ℕ) : ℝ) := by
  rw [tetraIntegral_def]
  have hz : ∀ x y : ℝ, ∫ z in (0 : ℝ)..(1 - x - y), x ^ a * y ^ b * z ^ c =
      (x ^ a / ((c : ℝ) + 1)) * (y ^ b * ((1 - x) - y) ^ (c + 1)) := fun x y ↦ by
    rw [intervalIntegral.integral_const_mul, integral_pow_zero_right]; ring
  have hy : ∀ x : ℝ, ∫ y in (0 : ℝ)..(1 - x), ∫ z in (0 : ℝ)..(1 - x - y),
      x ^ a * y ^ b * z ^ c =
      ((∫ v in (0 : ℝ)..1, v ^ b * (1 - v) ^ (c + 1)) / ((c : ℝ) + 1)) *
        (x ^ a * (1 - x) ^ (b + c + 2)) := fun x ↦ by
    simp_rw [hz, intervalIntegral.integral_const_mul, integral_pow_mul_sub_pow (1 - x) b (c + 1)]
    ring
  simp_rw [vec3_zero, vec3_one, vec3_two, hy, intervalIntegral.integral_const_mul,
    intervalIntegral_pow_mul_one_sub_pow b (c + 1),
    intervalIntegral_pow_mul_one_sub_pow a (b + c + 2)]
  have hc1 : (c : ℝ) + 1 ≠ 0 := by positivity
  have hden : (((b + (c + 1) + 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h1 : b + (c + 1) + 1 = b + c + 2 := by omega
  have h2 : a + (b + c + 2) + 1 = a + b + c + 3 := by omega
  rw [h1, h2, Nat.factorial_succ c]
  push_cast
  field_simp [hc1, hden]

/-! ### Hammer–Marlowe–Stroud / Dunavant 6-Point Degree-4 Rule on the Unit Triangle -/

private noncomputable def sixPointU : ℝ := Real.sqrt 10

private noncomputable def sixPointD : ℝ := Real.sqrt (950 - 220 * sixPointU)

private noncomputable def sixPointA1 : ℝ := (8 - sixPointU) / 18 - sixPointD / 90

private noncomputable def sixPointA2 : ℝ := (8 - sixPointU) / 18 + sixPointD / 90

private noncomputable def sixPointW1 : ℝ :=
  1 / 12 + sixPointD * (1 / 7440 - 3 * sixPointU / 4960)

private noncomputable def sixPointW2 : ℝ :=
  1 / 12 - sixPointD * (1 / 7440 - 3 * sixPointU / 4960)

private noncomputable def symOrbit2 (a : ℝ) (j : Fin 3) : Fin 2 → ℝ :=
  ![if j = 1 then 1 - 2 * a else a, if j = 2 then 1 - 2 * a else a]

/-- The `p`-th Hammer–Marlowe–Stroud / Dunavant 6-point degree-4 quadrature node on the unit
reference triangle `{(x, y) | 0 ≤ x, 0 ≤ y, x + y ≤ 1}`, indexed by `p : Fin 2 × Fin 3` across
two cyclic 3-point orbits. -/
@[expose] def triangleSixPointNode (p : Fin 2 × Fin 3) : Fin 2 → ℝ :=
  let u := Real.sqrt 10
  let d := Real.sqrt (950 - 220 * u)
  let a := if p.1 = 0 then (8 - u) / 18 - d / 90 else (8 - u) / 18 + d / 90
  ![if p.2 = 1 then 1 - 2 * a else a, if p.2 = 2 then 1 - 2 * a else a]

theorem triangleSixPointNode_def (p : Fin 2 × Fin 3) :
    triangleSixPointNode p =
      let u := Real.sqrt 10
      let d := Real.sqrt (950 - 220 * u)
      let a := if p.1 = 0 then (8 - u) / 18 - d / 90 else (8 - u) / 18 + d / 90
      ![if p.2 = 1 then 1 - 2 * a else a, if p.2 = 2 then 1 - 2 * a else a] := rfl

@[simp, grind =] theorem triangleSixPointNode_zero (p : Fin 2 × Fin 3) :
    triangleSixPointNode p 0 =
      let u := Real.sqrt 10
      let d := Real.sqrt (950 - 220 * u)
      let a := if p.1 = 0 then (8 - u) / 18 - d / 90 else (8 - u) / 18 + d / 90
      if p.2 = 1 then 1 - 2 * a else a := rfl

@[simp, grind =] theorem triangleSixPointNode_one (p : Fin 2 × Fin 3) :
    triangleSixPointNode p 1 =
      let u := Real.sqrt 10
      let d := Real.sqrt (950 - 220 * u)
      let a := if p.1 = 0 then (8 - u) / 18 - d / 90 else (8 - u) / 18 + d / 90
      if p.2 = 2 then 1 - 2 * a else a := rfl

/-- The `p`-th Hammer–Marlowe–Stroud / Dunavant 6-point degree-4 quadrature weight on the unit
reference triangle. -/
@[expose] def triangleSixPointWeight (p : Fin 2 × Fin 3) : ℝ :=
  let u := Real.sqrt 10
  let d := Real.sqrt (950 - 220 * u)
  if p.1 = 0 then 1 / 12 + d * (1 / 7440 - 3 * u / 4960)
  else 1 / 12 - d * (1 / 7440 - 3 * u / 4960)

theorem triangleSixPointWeight_def (p : Fin 2 × Fin 3) :
    triangleSixPointWeight p =
      let u := Real.sqrt 10
      let d := Real.sqrt (950 - 220 * u)
      if p.1 = 0 then 1 / 12 + d * (1 / 7440 - 3 * u / 4960)
      else 1 / 12 - d * (1 / 7440 - 3 * u / 4960) := rfl

/-- The 6-point Hammer–Marlowe–Stroud / Dunavant quadrature functional of polynomial degree 4 on
the unit reference triangle. -/
@[expose] def triangleSixPointQuad (f : (Fin 2 → ℝ) → ℝ) : ℝ :=
  ∑ p : Fin 2 × Fin 3, triangleSixPointWeight p * f (triangleSixPointNode p)

theorem triangleSixPointQuad_def (f : (Fin 2 → ℝ) → ℝ) :
    triangleSixPointQuad f =
      ∑ p : Fin 2 × Fin 3, triangleSixPointWeight p * f (triangleSixPointNode p) := rfl

private lemma triangleSixPointNode_eq_orbit (p : Fin 2 × Fin 3) :
    triangleSixPointNode p =
      if p.1 = 0 then symOrbit2 sixPointA1 p.2 else symOrbit2 sixPointA2 p.2 := by
  rcases p with ⟨i, j⟩
  fin_cases i <;> rfl

private lemma triangleSixPointWeight_eq_orbit (p : Fin 2 × Fin 3) :
    triangleSixPointWeight p = if p.1 = 0 then sixPointW1 else sixPointW2 := rfl

private lemma sixPointU_sq : sixPointU ^ 2 = 10 := by
  rw [sixPointU, Real.sq_sqrt (by norm_num)]

private lemma sixPointU_bounds : 3 < sixPointU ∧ sixPointU < 16 / 5 := by
  refine ⟨?_, ?_⟩
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [sixPointU, Real.sqrt_lt' (by norm_num)]; norm_num

private lemma sixPointD_sq : sixPointD ^ 2 = 950 - 220 * sixPointU := by
  rw [sixPointD, Real.sq_sqrt]
  linarith [sixPointU_bounds.2]

private lemma sixPointD_bounds : 0 < sixPointD ∧ sixPointD < 18 := by
  have hu := sixPointU_bounds
  have hpos : 0 < 950 - 220 * sixPointU := by linarith
  have hd0 : 0 < sixPointD := Real.sqrt_pos.mpr hpos
  have hd18 : sixPointD < 18 := by
    rw [sixPointD, Real.sqrt_lt' (by norm_num)]
    linarith
  exact ⟨hd0, hd18⟩

private lemma sixPointA_bounds :
    0 < sixPointA1 ∧ sixPointA1 < 1 / 2 ∧ 0 < sixPointA2 ∧ sixPointA2 < 1 / 2 := by
  have hu := sixPointU_bounds
  have hd := sixPointD_bounds
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [sixPointA1, sixPointA2] <;> linarith

private lemma symOrbit2_mem_interior {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) (j : Fin 3) :
    0 < symOrbit2 a j 0 ∧ 0 < symOrbit2 a j 1 ∧ symOrbit2 a j 0 + symOrbit2 a j 1 < 1 := by
  fin_cases j <;>
    simp only [symOrbit2, Fin.isValue, vec2_zero, vec2_one, Fin.ext_iff,
      Fin.val_one, Fin.val_two] <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    norm_num <;>
    linarith

/-- Every node of `triangleSixPointQuad` lies strictly in the interior of the unit reference
triangle: `0 < x`, `0 < y`, and `x + y < 1`. -/
theorem triangleSixPointNode_mem_interior (p : Fin 2 × Fin 3) :
    0 < triangleSixPointNode p 0 ∧ 0 < triangleSixPointNode p 1 ∧
      triangleSixPointNode p 0 + triangleSixPointNode p 1 < 1 := by
  rw [triangleSixPointNode_eq_orbit]
  obtain ⟨ha10, ha11, ha20, ha21⟩ := sixPointA_bounds
  rcases p with ⟨i, j⟩
  fin_cases i
  · exact symOrbit2_mem_interior ha10 ha11 j
  · exact symOrbit2_mem_interior ha20 ha21 j

/-- Every weight of `triangleSixPointQuad` is strictly positive. -/
theorem triangleSixPointWeight_pos (p : Fin 2 × Fin 3) : 0 < triangleSixPointWeight p := by
  rw [triangleSixPointWeight_eq_orbit]
  have hu := sixPointU_bounds
  have hd := sixPointD_bounds
  have hmul : sixPointD * (9 * sixPointU - 2) < 1240 := by
    have h9u : 0 < 9 * sixPointU - 2 := by linarith
    have h9u_lt : 9 * sixPointU - 2 < 134 / 5 := by linarith
    nlinarith
  have h1 : 0 < sixPointW1 := by
    have hrew : sixPointW1 = (1240 - sixPointD * (9 * sixPointU - 2)) / 14880 := by
      dsimp [sixPointW1]; ring
    linarith
  have h2 : 0 < sixPointW2 := by
    have hpos : 0 < sixPointD * (9 * sixPointU - 2) := mul_pos hd.1 (by linarith)
    have hrew : sixPointW2 = (1240 + sixPointD * (9 * sixPointU - 2)) / 14880 := by
      dsimp [sixPointW2]; ring
    linarith
  rcases p with ⟨i, _⟩
  fin_cases i
  · exact h1
  · exact h2

/-- The 6 weights of `triangleSixPointQuad` sum to `1 / 2`, the exact area of the unit reference
triangle. -/
theorem sum_triangleSixPointWeight : ∑ p : Fin 2 × Fin 3, triangleSixPointWeight p = 1 / 2 := by
  simp_rw [triangleSixPointWeight_eq_orbit]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
  dsimp [sixPointW1, sixPointW2]
  ring

@[simp] theorem triangleSixPointQuad_zero : triangleSixPointQuad (fun _ ↦ 0) = 0 := by
  simp [triangleSixPointQuad_def]

/-- Additivity of `triangleSixPointQuad`. -/
theorem triangleSixPointQuad_add (f g : (Fin 2 → ℝ) → ℝ) :
    triangleSixPointQuad (fun x ↦ f x + g x) =
      triangleSixPointQuad f + triangleSixPointQuad g := by
  simp only [triangleSixPointQuad_def, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `triangleSixPointQuad`. -/
theorem triangleSixPointQuad_smul (c : ℝ) (f : (Fin 2 → ℝ) → ℝ) :
    triangleSixPointQuad (fun x ↦ c * f x) = c * triangleSixPointQuad f := by
  simp only [triangleSixPointQuad_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Constant integration by `triangleSixPointQuad`. -/
theorem triangleSixPointQuad_const (c : ℝ) : triangleSixPointQuad (fun _ ↦ c) = c / 2 := by
  rw [triangleSixPointQuad_def, ← Finset.sum_mul, sum_triangleSixPointWeight]; ring

/-- Nonnegativity of `triangleSixPointQuad` on functions nonnegative on the open unit triangle. -/
theorem triangleSixPointQuad_nonneg {f : (Fin 2 → ℝ) → ℝ}
    (hf : ∀ x : Fin 2 → ℝ, 0 < x 0 → 0 < x 1 → x 0 + x 1 < 1 → 0 ≤ f x) :
    0 ≤ triangleSixPointQuad f :=
  Finset.sum_nonneg fun p _ ↦ by
    obtain ⟨h0, h1, hsum⟩ := triangleSixPointNode_mem_interior p
    exact mul_nonneg (triangleSixPointWeight_pos p).le (hf _ h0 h1 hsum)

private noncomputable def sixPointOrbitSum (a : ℝ) (p q : ℕ) : ℝ :=
  a ^ p * a ^ q + (1 - 2 * a) ^ p * a ^ q + a ^ p * (1 - 2 * a) ^ q

private lemma sixPointOrbitSum_comm (a : ℝ) (p q : ℕ) :
    sixPointOrbitSum a p q = sixPointOrbitSum a q p := by
  dsimp [sixPointOrbitSum]; ring

private lemma triangleSixPointQuad_monomial_eq (p q : ℕ) :
    triangleSixPointQuad (fun x ↦ x 0 ^ p * x 1 ^ q) =
      sixPointW1 * sixPointOrbitSum sixPointA1 p q +
        sixPointW2 * sixPointOrbitSum sixPointA2 p q := by
  simp_rw [triangleSixPointQuad_def, triangleSixPointWeight_eq_orbit, triangleSixPointNode_eq_orbit]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [symOrbit2, Fin.isValue, ↓reduceIte, one_ne_zero, vec2_zero, vec2_one, sixPointOrbitSum]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [h01, h02, h12, h21, ↓reduceIte]
  ring

private lemma triangleSixPointQuad_monomial_comm (p q : ℕ) :
    triangleSixPointQuad (fun x ↦ x 0 ^ p * x 1 ^ q) =
      triangleSixPointQuad (fun x ↦ x 0 ^ q * x 1 ^ p) := by
  rw [triangleSixPointQuad_monomial_eq, triangleSixPointQuad_monomial_eq,
    sixPointOrbitSum_comm sixPointA1 p q, sixPointOrbitSum_comm sixPointA2 p q]

private lemma sixPoint_moments :
    sixPointW1 + sixPointW2 = 1 / 6 ∧
    sixPointW1 * sixPointA1 + sixPointW2 * sixPointA2 = sixPointU / 240 + 1 / 24 ∧
    sixPointW1 * sixPointA1 ^ 2 + sixPointW2 * sixPointA2 ^ 2 = sixPointU / 360 + 1 / 72 ∧
    sixPointW1 * sixPointA1 ^ 3 + sixPointW2 * sixPointA2 ^ 3 = sixPointU / 720 + 1 / 180 ∧
    sixPointW1 * sixPointA1 ^ 4 + sixPointW2 * sixPointA2 ^ 4 = sixPointU / 1620 + 1 / 405 := by
  have hu2 : sixPointU ^ 2 = 10 := sixPointU_sq
  have hd2 : sixPointD ^ 2 = 950 - 220 * sixPointU := sixPointD_sq
  have hm0 : sixPointW1 + sixPointW2 = 1 / 6 := by
    dsimp [sixPointW1, sixPointW2]; ring
  have hm1 : sixPointW1 * sixPointA1 + sixPointW2 * sixPointA2 = sixPointU / 240 + 1 / 24 := by
    calc sixPointW1 * sixPointA1 + sixPointW2 * sixPointA2
        = sixPointD ^ 2 * (sixPointU / 74400 - 1 / 334800) - sixPointU / 108 + 2 / 27 := by
            dsimp [sixPointW1, sixPointW2, sixPointA1, sixPointA2]; ring
      _ = (950 - 220 * sixPointU) * (sixPointU / 74400 - 1 / 334800) -
            sixPointU / 108 + 2 / 27 := by rw [hd2]
      _ = -11 / 3720 * sixPointU ^ 2 + sixPointU / 240 + 53 / 744 := by ring
      _ = sixPointU / 240 + 1 / 24 := by rw [hu2]; ring
  have ha1 : 45 * sixPointA1 ^ 2 = (40 - 5 * sixPointU) * sixPointA1 + (sixPointU - 5) := by
    have h : 45 * sixPointA1 ^ 2 - (40 - 5 * sixPointU) * sixPointA1 - (sixPointU - 5) =
        sixPointD ^ 2 / 180 - 5 * sixPointU ^ 2 / 36 + 11 * sixPointU / 9 - 35 / 9 := by
      dsimp [sixPointA1]; ring
    rw [hd2, hu2] at h; linarith
  have ha2 : 45 * sixPointA2 ^ 2 = (40 - 5 * sixPointU) * sixPointA2 + (sixPointU - 5) := by
    have h : 45 * sixPointA2 ^ 2 - (40 - 5 * sixPointU) * sixPointA2 - (sixPointU - 5) =
        sixPointD ^ 2 / 180 - 5 * sixPointU ^ 2 / 36 + 11 * sixPointU / 9 - 35 / 9 := by
      dsimp [sixPointA2]; ring
    rw [hd2, hu2] at h; linarith
  have hm2 : sixPointW1 * sixPointA1 ^ 2 + sixPointW2 * sixPointA2 ^ 2 =
      sixPointU / 360 + 1 / 72 := by
    have h45 : 45 * (sixPointW1 * sixPointA1 ^ 2 + sixPointW2 * sixPointA2 ^ 2) =
        (40 - 5 * sixPointU) * (sixPointW1 * sixPointA1 + sixPointW2 * sixPointA2) +
          (sixPointU - 5) * (sixPointW1 + sixPointW2) := by
      calc 45 * (sixPointW1 * sixPointA1 ^ 2 + sixPointW2 * sixPointA2 ^ 2)
          = sixPointW1 * (45 * sixPointA1 ^ 2) + sixPointW2 * (45 * sixPointA2 ^ 2) := by ring
        _ = sixPointW1 * ((40 - 5 * sixPointU) * sixPointA1 + (sixPointU - 5)) +
              sixPointW2 * ((40 - 5 * sixPointU) * sixPointA2 + (sixPointU - 5)) := by
            rw [ha1, ha2]
        _ = (40 - 5 * sixPointU) * (sixPointW1 * sixPointA1 + sixPointW2 * sixPointA2) +
              (sixPointU - 5) * (sixPointW1 + sixPointW2) := by ring
    have h45' : 45 * (sixPointW1 * sixPointA1 ^ 2 + sixPointW2 * sixPointA2 ^ 2) =
        -1 / 48 * sixPointU ^ 2 + sixPointU / 8 + 5 / 6 := by
      rw [h45, hm1, hm0]; ring
    rw [hu2] at h45'; linarith
  have hm3 : sixPointW1 * sixPointA1 ^ 3 + sixPointW2 * sixPointA2 ^ 3 =
      sixPointU / 720 + 1 / 180 := by
    have h45 : 45 * (sixPointW1 * sixPointA1 ^ 3 + sixPointW2 * sixPointA2 ^ 3) =
        (40 - 5 * sixPointU) * (sixPointW1 * sixPointA1 ^ 2 + sixPointW2 * sixPointA2 ^ 2) +
          (sixPointU - 5) * (sixPointW1 * sixPointA1 + sixPointW2 * sixPointA2) := by
      calc 45 * (sixPointW1 * sixPointA1 ^ 3 + sixPointW2 * sixPointA2 ^ 3)
          = sixPointW1 * sixPointA1 * (45 * sixPointA1 ^ 2) +
              sixPointW2 * sixPointA2 * (45 * sixPointA2 ^ 2) := by ring
        _ = sixPointW1 * sixPointA1 * ((40 - 5 * sixPointU) * sixPointA1 + (sixPointU - 5)) +
              sixPointW2 * sixPointA2 * ((40 - 5 * sixPointU) * sixPointA2 + (sixPointU - 5)) := by
            rw [ha1, ha2]
        _ = (40 - 5 * sixPointU) * (sixPointW1 * sixPointA1 ^ 2 + sixPointW2 * sixPointA2 ^ 2) +
              (sixPointU - 5) * (sixPointW1 * sixPointA1 + sixPointW2 * sixPointA2) := by ring
    have h45' : 45 * (sixPointW1 * sixPointA1 ^ 3 + sixPointW2 * sixPointA2 ^ 3) =
        -7 / 720 * sixPointU ^ 2 + sixPointU / 16 + 25 / 72 := by
      rw [h45, hm2, hm1]; ring
    rw [hu2] at h45'; linarith
  have hm4 : sixPointW1 * sixPointA1 ^ 4 + sixPointW2 * sixPointA2 ^ 4 =
      sixPointU / 1620 + 1 / 405 := by
    have h45 : 45 * (sixPointW1 * sixPointA1 ^ 4 + sixPointW2 * sixPointA2 ^ 4) =
        (40 - 5 * sixPointU) * (sixPointW1 * sixPointA1 ^ 3 + sixPointW2 * sixPointA2 ^ 3) +
          (sixPointU - 5) * (sixPointW1 * sixPointA1 ^ 2 + sixPointW2 * sixPointA2 ^ 2) := by
      calc 45 * (sixPointW1 * sixPointA1 ^ 4 + sixPointW2 * sixPointA2 ^ 4)
          = sixPointW1 * sixPointA1 ^ 2 * (45 * sixPointA1 ^ 2) +
              sixPointW2 * sixPointA2 ^ 2 * (45 * sixPointA2 ^ 2) := by ring
        _ = sixPointW1 * sixPointA1 ^ 2 * ((40 - 5 * sixPointU) * sixPointA1 + (sixPointU - 5)) +
              sixPointW2 * sixPointA2 ^ 2 *
                ((40 - 5 * sixPointU) * sixPointA2 + (sixPointU - 5)) := by rw [ha1, ha2]
        _ = (40 - 5 * sixPointU) * (sixPointW1 * sixPointA1 ^ 3 + sixPointW2 * sixPointA2 ^ 3) +
              (sixPointU - 5) * (sixPointW1 * sixPointA1 ^ 2 + sixPointW2 * sixPointA2 ^ 2) := by
            ring
    have h45' : 45 * (sixPointW1 * sixPointA1 ^ 4 + sixPointW2 * sixPointA2 ^ 4) =
        -1 / 240 * sixPointU ^ 2 + sixPointU / 36 + 11 / 72 := by
      rw [h45, hm3, hm2]; ring
    rw [hu2] at h45'; linarith
  exact ⟨hm0, hm1, hm2, hm3, hm4⟩

private lemma triangleSixPointQuad_monomial_of_le {p q : ℕ} (hpq : p ≤ q) (hdeg : p + q ≤ 4) :
    triangleIntegral (fun x ↦ x 0 ^ p * x 1 ^ q) =
      triangleSixPointQuad (fun x ↦ x 0 ^ p * x 1 ^ q) := by
  rw [triangleIntegral_monomial_eq_factorial, triangleSixPointQuad_monomial_eq]
  obtain ⟨hm0, hm1, hm2, hm3, hm4⟩ := sixPoint_moments
  have hcomb : ∀ c0 c1 c2 c3 c4 : ℝ,
      (∀ a : ℝ, sixPointOrbitSum a p q = c0 + c1 * a + c2 * a ^ 2 + c3 * a ^ 3 + c4 * a ^ 4) →
      sixPointW1 * sixPointOrbitSum sixPointA1 p q +
        sixPointW2 * sixPointOrbitSum sixPointA2 p q =
        c0 * (1 / 6) + c1 * (sixPointU / 240 + 1 / 24) + c2 * (sixPointU / 360 + 1 / 72) +
          c3 * (sixPointU / 720 + 1 / 180) + c4 * (sixPointU / 1620 + 1 / 405) := by
    intro c0 c1 c2 c3 c4 hpoly
    rw [hpoly sixPointA1, hpoly sixPointA2]
    calc sixPointW1 * (c0 + c1 * sixPointA1 + c2 * sixPointA1 ^ 2 + c3 * sixPointA1 ^ 3 +
            c4 * sixPointA1 ^ 4) +
          sixPointW2 * (c0 + c1 * sixPointA2 + c2 * sixPointA2 ^ 2 + c3 * sixPointA2 ^ 3 +
            c4 * sixPointA2 ^ 4)
        = c0 * (sixPointW1 + sixPointW2) +
          c1 * (sixPointW1 * sixPointA1 + sixPointW2 * sixPointA2) +
          c2 * (sixPointW1 * sixPointA1 ^ 2 + sixPointW2 * sixPointA2 ^ 2) +
          c3 * (sixPointW1 * sixPointA1 ^ 3 + sixPointW2 * sixPointA2 ^ 3) +
          c4 * (sixPointW1 * sixPointA1 ^ 4 + sixPointW2 * sixPointA2 ^ 4) := by ring
      _ = _ := by rw [hm0, hm1, hm2, hm3, hm4]
  have hp4 : p ≤ 4 := by omega
  have hq4 : q ≤ 4 := by omega
  interval_cases p <;> interval_cases q <;> (try omega) <;> simp only [Nat.factorial]
  · rw [hcomb 3 0 0 0 0 (fun a ↦ by dsimp [sixPointOrbitSum]; ring)]; norm_num
  · rw [hcomb 1 0 0 0 0 (fun a ↦ by dsimp [sixPointOrbitSum]; ring)]; norm_num
  · rw [hcomb 1 (-4) 6 0 0 (fun a ↦ by dsimp [sixPointOrbitSum]; ring)]; ring
  · rw [hcomb 1 (-6) 12 (-6) 0 (fun a ↦ by dsimp [sixPointOrbitSum]; ring)]; ring
  · rw [hcomb 1 (-8) 24 (-32) 18 (fun a ↦ by dsimp [sixPointOrbitSum]; ring)]; ring
  · rw [hcomb 0 2 (-3) 0 0 (fun a ↦ by dsimp [sixPointOrbitSum]; ring)]; ring
  · rw [hcomb 0 1 (-3) 3 0 (fun a ↦ by dsimp [sixPointOrbitSum]; ring)]; ring
  · rw [hcomb 0 1 (-6) 13 (-9) (fun a ↦ by dsimp [sixPointOrbitSum]; ring)]; ring
  · rw [hcomb 0 0 2 (-8) 9 (fun a ↦ by dsimp [sixPointOrbitSum]; ring)]; ring

private lemma triangleIntegral_monomial_eq_sixPointQuad {p q : ℕ} (hdeg : p + q ≤ 4) :
    triangleIntegral (fun x ↦ x 0 ^ p * x 1 ^ q) =
      triangleSixPointQuad (fun x ↦ x 0 ^ p * x 1 ^ q) := by
  rcases le_total p q with hpq | hqp
  · exact triangleSixPointQuad_monomial_of_le hpq hdeg
  · rw [triangleIntegral_monomial_eq_factorial, mul_comm p.factorial, Nat.add_comm p q,
      ← triangleIntegral_monomial_eq_factorial, triangleSixPointQuad_monomial_comm]
    exact triangleSixPointQuad_monomial_of_le hqp (by omega)

/-- **Hammer–Marlowe–Stroud / Dunavant 6-point degree-4 polynomial exactness**: for every
bivariate polynomial `P : MvPolynomial (Fin 2) ℝ` with `P.totalDegree ≤ 4`, `triangleSixPointQuad`
integrates `P` exactly over the unit reference triangle. -/
theorem triangleIntegral_mvPolynomial_eq_sixPointQuad {P : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree ≤ 4) :
    triangleIntegral (fun x ↦ MvPolynomial.eval x P) =
      triangleSixPointQuad (fun x ↦ MvPolynomial.eval x P) := by
  have hRHS : triangleSixPointQuad (fun x ↦ MvPolynomial.eval x P) =
      ∑ d ∈ P.support, P.coeff d * triangleSixPointQuad (fun x ↦ x 0 ^ d 0 * x 1 ^ d 1) := by
    simp only [triangleSixPointQuad_def, eval_mvPoly_fin2]
    exact sum_weighted_finsetSum P.support triangleSixPointWeight P.coeff
      (fun d p ↦ triangleSixPointNode p 0 ^ d 0 * triangleSixPointNode p 1 ^ d 1)
  rw [triangleIntegral_eq_sum_support P, hRHS]
  exact Finset.sum_congr rfl fun d hd ↦ by
    rw [triangleIntegral_monomial_eq_sixPointQuad ((sum_le_totalDegree_fin2 hd).trans hP)]

/-! ### Anisotropic Conical-Product Gauss–Jacobi Rule on the Unit Triangle -/

/-- The `p`-th anisotropic conical-product quadrature node on the unit reference triangle
`{(x, y) | 0 ≤ x, 0 ≤ y, x + y ≤ 1}` with `m₁` nodes in the outer Duffy coordinate `u` and
`m₂` nodes in the inner coordinate `v`, mapped by `(u, v) ↦ (u, (1 - u) * v)`. -/
@[expose] def triangleConicalNode (m₁ m₂ : ℕ) (p : Fin m₁ × Fin m₂) : Fin 2 → ℝ :=
  ![unitJacobiNode 1 m₁ p.1, (1 - unitJacobiNode 1 m₁ p.1) * unitJacobiNode 0 m₂ p.2]

theorem triangleConicalNode_def (m₁ m₂ : ℕ) (p : Fin m₁ × Fin m₂) :
    triangleConicalNode m₁ m₂ p =
      ![unitJacobiNode 1 m₁ p.1,
        (1 - unitJacobiNode 1 m₁ p.1) * unitJacobiNode 0 m₂ p.2] := rfl

@[simp, grind =] theorem triangleConicalNode_zero (m₁ m₂ : ℕ) (p : Fin m₁ × Fin m₂) :
    triangleConicalNode m₁ m₂ p 0 = unitJacobiNode 1 m₁ p.1 := rfl

@[simp, grind =] theorem triangleConicalNode_one (m₁ m₂ : ℕ) (p : Fin m₁ × Fin m₂) :
    triangleConicalNode m₁ m₂ p 1 =
      (1 - unitJacobiNode 1 m₁ p.1) * unitJacobiNode 0 m₂ p.2 := rfl

/-- The `p`-th anisotropic conical-product quadrature weight on the unit reference triangle. -/
@[expose] def triangleConicalWeight (m₁ m₂ : ℕ) (p : Fin m₁ × Fin m₂) : ℝ :=
  unitJacobiWeight 1 m₁ p.1 * unitJacobiWeight 0 m₂ p.2

theorem triangleConicalWeight_def (m₁ m₂ : ℕ) (p : Fin m₁ × Fin m₂) :
    triangleConicalWeight m₁ m₂ p =
      unitJacobiWeight 1 m₁ p.1 * unitJacobiWeight 0 m₂ p.2 := rfl

/-- The `(m₁ * m₂)`-point anisotropic conical-product Gauss–Jacobi quadrature functional on the
unit reference triangle. -/
@[expose] def triangleConicalQuad (m₁ m₂ : ℕ) (f : (Fin 2 → ℝ) → ℝ) : ℝ :=
  ∑ p : Fin m₁ × Fin m₂, triangleConicalWeight m₁ m₂ p * f (triangleConicalNode m₁ m₂ p)

theorem triangleConicalQuad_def (m₁ m₂ : ℕ) (f : (Fin 2 → ℝ) → ℝ) :
    triangleConicalQuad m₁ m₂ f =
      ∑ p : Fin m₁ × Fin m₂, triangleConicalWeight m₁ m₂ p * f (triangleConicalNode m₁ m₂ p) := rfl

/-- Every node of `triangleConicalQuad` lies strictly in the interior of the unit reference
triangle: `0 < x`, `0 < y`, and `x + y < 1`. -/
theorem triangleConicalNode_mem_interior (m₁ m₂ : ℕ) (p : Fin m₁ × Fin m₂) :
    0 < triangleConicalNode m₁ m₂ p 0 ∧ 0 < triangleConicalNode m₁ m₂ p 1 ∧
      triangleConicalNode m₁ m₂ p 0 + triangleConicalNode m₁ m₂ p 1 < 1 := by
  have hu := unitJacobiNode_mem_Ioo 1 m₁ p.1
  have hv := unitJacobiNode_mem_Ioo 0 m₂ p.2
  have h1u : 0 < 1 - unitJacobiNode 1 m₁ p.1 := sub_pos.mpr hu.2
  have hprod : 0 < (1 - unitJacobiNode 1 m₁ p.1) * (1 - unitJacobiNode 0 m₂ p.2) :=
    mul_pos h1u (sub_pos.mpr hv.2)
  refine ⟨hu.1, mul_pos h1u hv.1, ?_⟩
  simp only [triangleConicalNode_zero, triangleConicalNode_one]; linarith

/-- The anisotropic conical-product triangle quadrature nodes are pairwise distinct. -/
theorem triangleConicalNode_injective (m₁ m₂ : ℕ) :
    Function.Injective (triangleConicalNode m₁ m₂) := by
  intro p q hpq
  have hp1 : p.1 = q.1 := injective_unitJacobiNode 1 m₁ (congrFun hpq 0)
  have h1 : (1 - unitJacobiNode 1 m₁ p.1) * unitJacobiNode 0 m₂ p.2 =
      (1 - unitJacobiNode 1 m₁ q.1) * unitJacobiNode 0 m₂ q.2 := congrFun hpq 1
  rw [hp1] at h1
  have hne : 1 - unitJacobiNode 1 m₁ q.1 ≠ 0 :=
    (sub_pos.mpr (unitJacobiNode_lt_one 1 m₁ q.1)).ne'
  exact Prod.ext hp1 (injective_unitJacobiNode 0 m₂ (mul_left_cancel₀ hne h1))

/-- Strict positivity of every anisotropic conical-product weight on the unit reference triangle. -/
theorem triangleConicalWeight_pos (m₁ m₂ : ℕ) (p : Fin m₁ × Fin m₂) :
    0 < triangleConicalWeight m₁ m₂ p :=
  mul_pos (unitJacobiWeight_pos 1 m₁ p.1) (unitJacobiWeight_pos 0 m₂ p.2)

/-- The anisotropic conical-product triangle weights sum to `1 / 2` whenever `0 < m₁` and `0 < m₂`.
-/
theorem sum_triangleConicalWeight {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    ∑ p : Fin m₁ × Fin m₂, triangleConicalWeight m₁ m₂ p = 1 / 2 := by
  simp only [triangleConicalWeight_def]
  rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum,
    sum_unitJacobiWeight 1 hm₁, sum_unitJacobiWeight 0 hm₂]
  norm_num

/-- Cardinality of the anisotropic conical-product index set `Fin m₁ × Fin m₂`. -/
theorem card_triangleConicalIndex (m₁ m₂ : ℕ) : Fintype.card (Fin m₁ × Fin m₂) = m₁ * m₂ := by
  simp

/-- The `(m₁, m₂)` anisotropic conical-product triangle rule has `m₁ * m₂` distinct nodes. -/
theorem card_image_triangleConicalNode (m₁ m₂ : ℕ) :
    (Finset.univ.image (triangleConicalNode m₁ m₂)).card = m₁ * m₂ := by
  rw [Finset.card_image_of_injective _ (triangleConicalNode_injective m₁ m₂), Finset.card_univ,
    card_triangleConicalIndex]

@[simp] theorem triangleConicalQuad_zero (m₁ m₂ : ℕ) :
    triangleConicalQuad m₁ m₂ (fun _ ↦ 0) = 0 := by
  simp [triangleConicalQuad_def]

/-- Additivity of `triangleConicalQuad`. -/
theorem triangleConicalQuad_add (m₁ m₂ : ℕ) (f g : (Fin 2 → ℝ) → ℝ) :
    triangleConicalQuad m₁ m₂ (fun x ↦ f x + g x) =
      triangleConicalQuad m₁ m₂ f + triangleConicalQuad m₁ m₂ g := by
  simp only [triangleConicalQuad_def, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `triangleConicalQuad`. -/
theorem triangleConicalQuad_smul (m₁ m₂ : ℕ) (c : ℝ) (f : (Fin 2 → ℝ) → ℝ) :
    triangleConicalQuad m₁ m₂ (fun x ↦ c * f x) = c * triangleConicalQuad m₁ m₂ f := by
  simp only [triangleConicalQuad_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Constant integration by `triangleConicalQuad` for `0 < m₁` and `0 < m₂`. -/
theorem triangleConicalQuad_const {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (c : ℝ) :
    triangleConicalQuad m₁ m₂ (fun _ ↦ c) = c / 2 := by
  rw [triangleConicalQuad_def, ← Finset.sum_mul, sum_triangleConicalWeight hm₁ hm₂]; ring

/-- Nonnegativity of `triangleConicalQuad` on functions nonnegative on the open unit triangle. -/
theorem triangleConicalQuad_nonneg (m₁ m₂ : ℕ) {f : (Fin 2 → ℝ) → ℝ}
    (hf : ∀ x : Fin 2 → ℝ, 0 < x 0 → 0 < x 1 → x 0 + x 1 < 1 → 0 ≤ f x) :
    0 ≤ triangleConicalQuad m₁ m₂ f :=
  Finset.sum_nonneg fun p _ ↦ by
    obtain ⟨h0, h1, hsum⟩ := triangleConicalNode_mem_interior m₁ m₂ p
    exact mul_nonneg (triangleConicalWeight_pos m₁ m₂ p).le (hf _ h0 h1 hsum)

/-- Anisotropic monomial exactness of `triangleConicalQuad m₁ m₂`: exact on `x 0 ^ a * x 1 ^ b`
whenever `a + b < 2 * m₁` and `b < 2 * m₂`. -/
theorem triangleIntegral_monomial_eq_conicalQuad {m₁ m₂ a b : ℕ}
    (hab : a + b < 2 * m₁) (hb : b < 2 * m₂) :
    triangleIntegral (fun x ↦ x 0 ^ a * x 1 ^ b) =
      triangleConicalQuad m₁ m₂ (fun x ↦ x 0 ^ a * x 1 ^ b) := by
  have hLHS : triangleIntegral (fun x ↦ x 0 ^ a * x 1 ^ b) =
      (∫ u in (0 : ℝ)..1, (1 - u) ^ 1 * (u ^ a * (1 - u) ^ b)) * (1 / ((b : ℝ) + 1)) := by
    rw [triangleIntegral_def]
    have hinner : ∀ x : ℝ, ∫ y in (0 : ℝ)..(1 - x), x ^ a * y ^ b =
        (1 - x) ^ 1 * (x ^ a * (1 - x) ^ b) * (1 / ((b : ℝ) + 1)) := fun x ↦ by
      rw [intervalIntegral.integral_const_mul, integral_pow_zero_right, pow_one, pow_succ']; ring
    simp_rw [vec2_zero, vec2_one, hinner, intervalIntegral.integral_mul_const]
  have hRHS : triangleConicalQuad m₁ m₂ (fun x ↦ x 0 ^ a * x 1 ^ b) =
      (∑ i : Fin m₁, unitJacobiWeight 1 m₁ i *
        (unitJacobiNode 1 m₁ i ^ a * (1 - unitJacobiNode 1 m₁ i) ^ b)) *
      (∑ j : Fin m₂, unitJacobiWeight 0 m₂ j * unitJacobiNode 0 m₂ j ^ b) := by
    rw [triangleConicalQuad_def, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [triangleConicalWeight_def, triangleConicalNode_zero, triangleConicalNode_one,
      mul_pow]
    ring
  have h1 := integral_one_sub_pow_mul_eq_sum_unitJacobi (k := 1) (m := m₁)
    (p := Polynomial.X ^ a * (1 - Polynomial.X : ℝ[X]) ^ b)
    ((natDegree_X_pow_mul_one_sub_X_pow_le a b).trans_lt hab)
  have h2 := integral_one_sub_pow_mul_eq_sum_unitJacobi (k := 0) (m := m₂)
    (p := (Polynomial.X ^ b : ℝ[X])) ((Polynomial.natDegree_X_pow_le b).trans_lt hb)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, pow_zero, one_mul] at h1 h2
  have hb_int : ∫ s in (0 : ℝ)..1, s ^ b = 1 / ((b : ℝ) + 1) := by rw [integral_pow]; simp
  rw [hLHS, hRHS, ← h1, ← h2, hb_int]

/-- **Anisotropic conical-product polynomial exactness**: for every `m₁ m₂ : ℕ` and every
bivariate polynomial `P : MvPolynomial (Fin 2) ℝ` with `P.totalDegree < 2 * m₁` and
`∀ d ∈ P.support, d 1 < 2 * m₂`, `triangleConicalQuad m₁ m₂` integrates `P` exactly over the
unit reference triangle. -/
theorem triangleIntegral_mvPolynomial_eq_conicalQuad {m₁ m₂ : ℕ} {P : MvPolynomial (Fin 2) ℝ}
    (hP₁ : P.totalDegree < 2 * m₁) (hP₂ : ∀ d ∈ P.support, d 1 < 2 * m₂) :
    triangleIntegral (fun x ↦ MvPolynomial.eval x P) =
      triangleConicalQuad m₁ m₂ (fun x ↦ MvPolynomial.eval x P) := by
  have hRHS : triangleConicalQuad m₁ m₂ (fun x ↦ MvPolynomial.eval x P) =
      ∑ d ∈ P.support, P.coeff d * triangleConicalQuad m₁ m₂ (fun x ↦ x 0 ^ d 0 * x 1 ^ d 1) := by
    simp only [triangleConicalQuad_def, eval_mvPoly_fin2]
    exact sum_weighted_finsetSum P.support (triangleConicalWeight m₁ m₂) P.coeff
      (fun d p ↦ triangleConicalNode m₁ m₂ p 0 ^ d 0 * triangleConicalNode m₁ m₂ p 1 ^ d 1)
  rw [triangleIntegral_eq_sum_support P, hRHS]
  exact Finset.sum_congr rfl fun d hd ↦ by
    rw [triangleIntegral_monomial_eq_conicalQuad
      ((sum_le_totalDegree_fin2 hd).trans_lt hP₁) (hP₂ d hd)]

/-! ### Keast (1986) 11-Point Degree-4 Rule on the Unit Tetrahedron -/

private noncomputable def keastV : ℝ := Real.sqrt 70

private noncomputable def keastB : ℝ := (14 - keastV) / 56

private noncomputable def keastC : ℝ := 1 / 2 - keastB

/-- The `p`-th Keast (1986) 11-point degree-4 quadrature node on the unit reference tetrahedron
`{(x, y, z) | 0 ≤ x, 0 ≤ y, 0 ≤ z, x + y + z ≤ 1}`, indexed by `p : Fin 11` across the centroid,
a 4-point vertex orbit, and a 6-point edge-pair orbit. -/
@[expose] def tetraKeastElevenNode (p : Fin 11) : Fin 3 → ℝ :=
  let b := (14 - Real.sqrt 70) / 56
  let c := 1 / 2 - b
  match p.1 with
  | 0 => ![1 / 4, 1 / 4, 1 / 4]
  | 1 => ![1 / 14, 1 / 14, 1 / 14]
  | 2 => ![11 / 14, 1 / 14, 1 / 14]
  | 3 => ![1 / 14, 11 / 14, 1 / 14]
  | 4 => ![1 / 14, 1 / 14, 11 / 14]
  | 5 => ![b, b, c]
  | 6 => ![b, c, b]
  | 7 => ![c, b, b]
  | 8 => ![b, c, c]
  | 9 => ![c, b, c]
  | _ => ![c, c, b]

theorem tetraKeastElevenNode_def (p : Fin 11) :
    tetraKeastElevenNode p =
      let b := (14 - Real.sqrt 70) / 56
      let c := 1 / 2 - b
      match p.1 with
      | 0 => ![1 / 4, 1 / 4, 1 / 4]
      | 1 => ![1 / 14, 1 / 14, 1 / 14]
      | 2 => ![11 / 14, 1 / 14, 1 / 14]
      | 3 => ![1 / 14, 11 / 14, 1 / 14]
      | 4 => ![1 / 14, 1 / 14, 11 / 14]
      | 5 => ![b, b, c]
      | 6 => ![b, c, b]
      | 7 => ![c, b, b]
      | 8 => ![b, c, c]
      | 9 => ![c, b, c]
      | _ => ![c, c, b] := rfl

/-- The `p`-th Keast (1986) 11-point degree-4 quadrature weight on the unit reference
tetrahedron. -/
@[expose] def tetraKeastElevenWeight (p : Fin 11) : ℝ :=
  match p.1 with
  | 0 => -74 / 5625
  | 1 => 343 / 45000
  | 2 => 343 / 45000
  | 3 => 343 / 45000
  | 4 => 343 / 45000
  | _ => 28 / 1125

theorem tetraKeastElevenWeight_def (p : Fin 11) :
    tetraKeastElevenWeight p =
      match p.1 with
      | 0 => -74 / 5625
      | 1 => 343 / 45000
      | 2 => 343 / 45000
      | 3 => 343 / 45000
      | 4 => 343 / 45000
      | _ => 28 / 1125 := rfl

/-- The 11-point Keast (1986) quadrature functional of polynomial degree 4 on the unit reference
tetrahedron. -/
@[expose] def tetraKeastElevenQuad (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  ∑ p : Fin 11, tetraKeastElevenWeight p * f (tetraKeastElevenNode p)

theorem tetraKeastElevenQuad_def (f : (Fin 3 → ℝ) → ℝ) :
    tetraKeastElevenQuad f =
      ∑ p : Fin 11, tetraKeastElevenWeight p * f (tetraKeastElevenNode p) := rfl

private lemma tetraKeastElevenNode_eq (p : Fin 11) :
    tetraKeastElevenNode p =
      match p.1 with
      | 0 => ![1 / 4, 1 / 4, 1 / 4]
      | 1 => ![1 / 14, 1 / 14, 1 / 14]
      | 2 => ![11 / 14, 1 / 14, 1 / 14]
      | 3 => ![1 / 14, 11 / 14, 1 / 14]
      | 4 => ![1 / 14, 1 / 14, 11 / 14]
      | 5 => ![keastB, keastB, keastC]
      | 6 => ![keastB, keastC, keastB]
      | 7 => ![keastC, keastB, keastB]
      | 8 => ![keastB, keastC, keastC]
      | 9 => ![keastC, keastB, keastC]
      | _ => ![keastC, keastC, keastB] := rfl

private lemma keastV_sq : keastV ^ 2 = 70 := by
  rw [keastV, Real.sq_sqrt (by norm_num)]

private lemma keastBC_bounds : 0 < keastB ∧ keastB < 1 / 4 ∧ 0 < keastC ∧ keastC < 1 / 2 := by
  have hv8 : 8 < keastV := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hv9 : keastV < 9 := by rw [keastV, Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [keastC, keastB] <;> linarith

/-- Every node of `tetraKeastElevenQuad` lies strictly in the interior of the unit reference
tetrahedron: `0 < x`, `0 < y`, `0 < z`, and `x + y + z < 1`. -/
theorem tetraKeastElevenNode_mem_interior (p : Fin 11) :
    0 < tetraKeastElevenNode p 0 ∧ 0 < tetraKeastElevenNode p 1 ∧
      0 < tetraKeastElevenNode p 2 ∧
      tetraKeastElevenNode p 0 + tetraKeastElevenNode p 1 + tetraKeastElevenNode p 2 < 1 := by
  rw [tetraKeastElevenNode_eq]
  obtain ⟨hb0, hb1, hc0, hc1⟩ := keastBC_bounds
  have hsum : keastB + keastC = 1 / 2 := by dsimp [keastC]; ring
  fin_cases p <;>
    simp only [vec3_zero, vec3_one, vec3_two] <;>
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The 11 weights of `tetraKeastElevenQuad` sum to `1 / 6`, the exact volume of the unit reference
tetrahedron. -/
theorem sum_tetraKeastElevenWeight :
    ∑ p : Fin 11, tetraKeastElevenWeight p = 1 / 6 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ,
    tetraKeastElevenWeight]
  norm_num

@[simp] theorem tetraKeastElevenQuad_zero : tetraKeastElevenQuad (fun _ ↦ 0) = 0 := by
  simp [tetraKeastElevenQuad_def]

/-- Additivity of `tetraKeastElevenQuad`. -/
theorem tetraKeastElevenQuad_add (f g : (Fin 3 → ℝ) → ℝ) :
    tetraKeastElevenQuad (fun x ↦ f x + g x) =
      tetraKeastElevenQuad f + tetraKeastElevenQuad g := by
  simp only [tetraKeastElevenQuad_def, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `tetraKeastElevenQuad`. -/
theorem tetraKeastElevenQuad_smul (c : ℝ) (f : (Fin 3 → ℝ) → ℝ) :
    tetraKeastElevenQuad (fun x ↦ c * f x) = c * tetraKeastElevenQuad f := by
  simp only [tetraKeastElevenQuad_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Constant integration by `tetraKeastElevenQuad`. -/
theorem tetraKeastElevenQuad_const (c : ℝ) : tetraKeastElevenQuad (fun _ ↦ c) = c / 6 := by
  rw [tetraKeastElevenQuad_def, ← Finset.sum_mul, sum_tetraKeastElevenWeight]; ring

private noncomputable def keastS4 (p q r : ℕ) : ℝ :=
  (1 / 14 : ℝ) ^ (p + q + r) +
  (11 / 14 : ℝ) ^ p * (1 / 14 : ℝ) ^ (q + r) +
  (11 / 14 : ℝ) ^ q * (1 / 14 : ℝ) ^ (p + r) +
  (11 / 14 : ℝ) ^ r * (1 / 14 : ℝ) ^ (p + q)

private noncomputable def keastS6 (p q r : ℕ) : ℝ :=
  keastB ^ p * keastB ^ q * keastC ^ r +
  keastB ^ p * keastC ^ q * keastB ^ r +
  keastC ^ p * keastB ^ q * keastB ^ r +
  keastB ^ p * keastC ^ q * keastC ^ r +
  keastC ^ p * keastB ^ q * keastC ^ r +
  keastC ^ p * keastC ^ q * keastB ^ r

private lemma keastS4_swap01 (p q r : ℕ) : keastS4 q p r = keastS4 p q r := by
  dsimp [keastS4]; ring

private lemma keastS4_swap12 (p q r : ℕ) : keastS4 p r q = keastS4 p q r := by
  dsimp [keastS4]; ring

private lemma keastS6_swap01 (p q r : ℕ) : keastS6 q p r = keastS6 p q r := by
  dsimp [keastS6]; ring

private lemma keastS6_swap12 (p q r : ℕ) : keastS6 p r q = keastS6 p q r := by
  dsimp [keastS6]; ring

private lemma tetraKeastElevenQuad_monomial_eq (p q r : ℕ) :
    tetraKeastElevenQuad (fun x ↦ x 0 ^ p * x 1 ^ q * x 2 ^ r) =
      (-74 / 5625 : ℝ) * (1 / 4 : ℝ) ^ (p + q + r) +
        (343 / 45000 : ℝ) * keastS4 p q r +
        (28 / 1125 : ℝ) * keastS6 p q r := by
  simp_rw [tetraKeastElevenQuad_def, tetraKeastElevenNode_eq]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ,
    tetraKeastElevenWeight, vec3_zero, vec3_one, vec3_two, keastS4, keastS6]
  ring

private lemma tetraKeastElevenQuad_monomial_swap01 (p q r : ℕ) :
    tetraKeastElevenQuad (fun x ↦ x 0 ^ q * x 1 ^ p * x 2 ^ r) =
      tetraKeastElevenQuad (fun x ↦ x 0 ^ p * x 1 ^ q * x 2 ^ r) := by
  rw [tetraKeastElevenQuad_monomial_eq, tetraKeastElevenQuad_monomial_eq,
    keastS4_swap01, keastS6_swap01, Nat.add_comm q p]

private lemma tetraKeastElevenQuad_monomial_swap12 (p q r : ℕ) :
    tetraKeastElevenQuad (fun x ↦ x 0 ^ p * x 1 ^ r * x 2 ^ q) =
      tetraKeastElevenQuad (fun x ↦ x 0 ^ p * x 1 ^ q * x 2 ^ r) := by
  rw [tetraKeastElevenQuad_monomial_eq, tetraKeastElevenQuad_monomial_eq,
    keastS4_swap12, keastS6_swap12, show p + r + q = p + q + r by omega]

private lemma keastB_mul_keastC : keastB * keastC = 9 / 224 := by
  have h : keastB * keastC = (196 - keastV ^ 2) / 3136 := by
    dsimp [keastC, keastB]; ring
  rw [h, keastV_sq]; norm_num

private lemma keastS6_eq_of_le {p q r : ℕ} (hpq : p ≤ q) (hqr : q ≤ r) (hdeg : p + q + r ≤ 4) :
    keastS6 p q r =
      match p, q, r with
      | 0, 0, 0 => 6
      | 0, 0, 1 => 3 / 2
      | 0, 0, 2 => 57 / 112
      | 0, 0, 3 => 87 / 448
      | 0, 0, 4 => 1923 / 25088
      | 0, 1, 1 => 37 / 112
      | 0, 1, 2 => 47 / 448
      | 0, 1, 3 => 983 / 25088
      | 0, 2, 2 => 803 / 25088
      | 1, 1, 1 => 27 / 448
      | _, _, _ => 423 / 25088 := by
  have hsum : keastB + keastC = 1 / 2 := by dsimp [keastC]; ring
  have hmul : keastB * keastC = 9 / 224 := keastB_mul_keastC
  have hp4 : p ≤ 4 := by omega
  have hq4 : q ≤ 4 := by omega
  have hr4 : r ≤ 4 := by omega
  interval_cases p <;> interval_cases q <;> interval_cases r <;> (try omega)
  · dsimp [keastS6]; norm_num
  · calc keastS6 0 0 1 = 3 * (keastB + keastC) := by dsimp [keastS6]; ring
      _ = 3 / 2 := by rw [hsum]; norm_num
  · calc keastS6 0 0 2 = 3 * (keastB + keastC) ^ 2 - 6 * (keastB * keastC) := by
          dsimp [keastS6]; ring
      _ = 57 / 112 := by rw [hsum, hmul]; norm_num
  · calc keastS6 0 0 3 =
          3 * (keastB + keastC) ^ 3 - 9 * (keastB * keastC) * (keastB + keastC) := by
          dsimp [keastS6]; ring
      _ = 87 / 448 := by rw [hsum, hmul]; norm_num
  · calc keastS6 0 0 4 =
          3 * (keastB + keastC) ^ 4 - 12 * (keastB * keastC) * (keastB + keastC) ^ 2 +
            6 * (keastB * keastC) ^ 2 := by dsimp [keastS6]; ring
      _ = 1923 / 25088 := by rw [hsum, hmul]; norm_num
  · calc keastS6 0 1 1 = (keastB + keastC) ^ 2 + 2 * (keastB * keastC) := by
          dsimp [keastS6]; ring
      _ = 37 / 112 := by rw [hsum, hmul]; norm_num
  · calc keastS6 0 1 2 = (keastB + keastC) ^ 3 - (keastB * keastC) * (keastB + keastC) := by
          dsimp [keastS6]; ring
      _ = 47 / 448 := by rw [hsum, hmul]; norm_num
  · calc keastS6 0 1 3 =
          (keastB + keastC) ^ 4 - 2 * (keastB * keastC) * (keastB + keastC) ^ 2 -
            2 * (keastB * keastC) ^ 2 := by dsimp [keastS6]; ring
      _ = 983 / 25088 := by rw [hsum, hmul]; norm_num
  · calc keastS6 0 2 2 =
          (keastB + keastC) ^ 4 - 4 * (keastB * keastC) * (keastB + keastC) ^ 2 +
            6 * (keastB * keastC) ^ 2 := by dsimp [keastS6]; ring
      _ = 803 / 25088 := by rw [hsum, hmul]; norm_num
  · calc keastS6 1 1 1 = 3 * (keastB * keastC) * (keastB + keastC) := by
          dsimp [keastS6]; ring
      _ = 27 / 448 := by rw [hsum, hmul]; norm_num
  · calc keastS6 1 1 2 =
          2 * (keastB * keastC) * (keastB + keastC) ^ 2 - 2 * (keastB * keastC) ^ 2 := by
          dsimp [keastS6]; ring
      _ = 423 / 25088 := by rw [hsum, hmul]; norm_num

private lemma tetraIntegral_monomial_eq_keastElevenQuad_of_le
    {p q r : ℕ} (hpq : p ≤ q) (hqr : q ≤ r) (hdeg : p + q + r ≤ 4) :
    tetraIntegral (fun x ↦ x 0 ^ p * x 1 ^ q * x 2 ^ r) =
      tetraKeastElevenQuad (fun x ↦ x 0 ^ p * x 1 ^ q * x 2 ^ r) := by
  rw [tetraIntegral_monomial_eq_factorial, tetraKeastElevenQuad_monomial_eq,
    keastS6_eq_of_le hpq hqr hdeg]
  have hp4 : p ≤ 4 := by omega
  have hq4 : q ≤ 4 := by omega
  have hr4 : r ≤ 4 := by omega
  interval_cases p <;> interval_cases q <;> interval_cases r <;> (try omega) <;>
    simp [keastS4] <;> norm_num

private lemma tetraIntegral_monomial_eq_keastElevenQuad_swap01 {p q r : ℕ}
    (h : tetraIntegral (fun x ↦ x 0 ^ p * x 1 ^ q * x 2 ^ r) =
      tetraKeastElevenQuad (fun x ↦ x 0 ^ p * x 1 ^ q * x 2 ^ r)) :
    tetraIntegral (fun x ↦ x 0 ^ q * x 1 ^ p * x 2 ^ r) =
      tetraKeastElevenQuad (fun x ↦ x 0 ^ q * x 1 ^ p * x 2 ^ r) := by
  rw [tetraKeastElevenQuad_monomial_swap01, ← h,
    tetraIntegral_monomial_eq_factorial, tetraIntegral_monomial_eq_factorial,
    mul_comm q.factorial p.factorial, Nat.add_comm q p]

private lemma tetraIntegral_monomial_eq_keastElevenQuad_swap12 {p q r : ℕ}
    (h : tetraIntegral (fun x ↦ x 0 ^ p * x 1 ^ q * x 2 ^ r) =
      tetraKeastElevenQuad (fun x ↦ x 0 ^ p * x 1 ^ q * x 2 ^ r)) :
    tetraIntegral (fun x ↦ x 0 ^ p * x 1 ^ r * x 2 ^ q) =
      tetraKeastElevenQuad (fun x ↦ x 0 ^ p * x 1 ^ r * x 2 ^ q) := by
  rw [tetraKeastElevenQuad_monomial_swap12, ← h,
    tetraIntegral_monomial_eq_factorial, tetraIntegral_monomial_eq_factorial,
    mul_right_comm p.factorial r.factorial q.factorial, show p + r + q = p + q + r by omega]

private lemma tetraIntegral_monomial_eq_keastElevenQuad {p q r : ℕ} (hdeg : p + q + r ≤ 4) :
    tetraIntegral (fun x ↦ x 0 ^ p * x 1 ^ q * x 2 ^ r) =
      tetraKeastElevenQuad (fun x ↦ x 0 ^ p * x 1 ^ q * x 2 ^ r) := by
  rcases le_total p q with hpq | hqp <;> rcases le_total q r with hqr | hrq
  · exact tetraIntegral_monomial_eq_keastElevenQuad_of_le hpq hqr hdeg
  · rcases le_total p r with hpr | hrp
    · exact tetraIntegral_monomial_eq_keastElevenQuad_swap12
        (tetraIntegral_monomial_eq_keastElevenQuad_of_le hpr hrq (by omega))
    · exact tetraIntegral_monomial_eq_keastElevenQuad_swap12
        (tetraIntegral_monomial_eq_keastElevenQuad_swap01
          (tetraIntegral_monomial_eq_keastElevenQuad_of_le hrp hpq (by omega)))
  · rcases le_total p r with hpr | hrp
    · exact tetraIntegral_monomial_eq_keastElevenQuad_swap01
        (tetraIntegral_monomial_eq_keastElevenQuad_of_le hqp hpr (by omega))
    · exact tetraIntegral_monomial_eq_keastElevenQuad_swap01
        (tetraIntegral_monomial_eq_keastElevenQuad_swap12
          (tetraIntegral_monomial_eq_keastElevenQuad_of_le hqr hrp (by omega)))
  · exact tetraIntegral_monomial_eq_keastElevenQuad_swap01
      (tetraIntegral_monomial_eq_keastElevenQuad_swap12
        (tetraIntegral_monomial_eq_keastElevenQuad_swap01
          (tetraIntegral_monomial_eq_keastElevenQuad_of_le hrq hqp (by omega))))

/-- **Keast (1986) 11-point degree-4 polynomial exactness**: for every trivariate polynomial
`P : MvPolynomial (Fin 3) ℝ` with `P.totalDegree ≤ 4`, `tetraKeastElevenQuad` integrates `P`
exactly over the unit reference tetrahedron. -/
theorem tetraIntegral_mvPolynomial_eq_keastElevenQuad {P : MvPolynomial (Fin 3) ℝ}
    (hP : P.totalDegree ≤ 4) :
    tetraIntegral (fun x ↦ MvPolynomial.eval x P) =
      tetraKeastElevenQuad (fun x ↦ MvPolynomial.eval x P) := by
  have hRHS : tetraKeastElevenQuad (fun x ↦ MvPolynomial.eval x P) =
      ∑ d ∈ P.support, P.coeff d *
        tetraKeastElevenQuad (fun x ↦ x 0 ^ d 0 * x 1 ^ d 1 * x 2 ^ d 2) := by
    simp only [tetraKeastElevenQuad_def, eval_mvPoly_fin3]
    exact sum_weighted_finsetSum P.support tetraKeastElevenWeight P.coeff
      (fun d p ↦ tetraKeastElevenNode p 0 ^ d 0 * tetraKeastElevenNode p 1 ^ d 1 *
        tetraKeastElevenNode p 2 ^ d 2)
  rw [tetraIntegral_eq_sum_support P, hRHS]
  exact Finset.sum_congr rfl fun d hd ↦ by
    rw [tetraIntegral_monomial_eq_keastElevenQuad ((sum_le_totalDegree_fin3 hd).trans hP)]

/-! ### Positive-Weight 11-Point Degree-3 Rule on the Unit Tetrahedron -/

/-- The `p`-th node of the strictly positive-weight 11-point degree-3 quadrature rule on the unit
reference tetrahedron, indexed by `p : Fin 11` across the centroid `(1/4, 1/4, 1/4)`, the 4-orbit
of `(1/12, 1/12, 1/12, 3/4)`, and the 6-orbit of `(1/12, 1/12, 5/12, 5/12)`. -/
@[expose] def tetraElevenPosNode (p : Fin 11) : Fin 3 → ℝ :=
  match p.1 with
  | 0 => ![1 / 4, 1 / 4, 1 / 4]
  | 1 => ![1 / 12, 1 / 12, 1 / 12]
  | 2 => ![3 / 4, 1 / 12, 1 / 12]
  | 3 => ![1 / 12, 3 / 4, 1 / 12]
  | 4 => ![1 / 12, 1 / 12, 3 / 4]
  | 5 => ![1 / 12, 1 / 12, 5 / 12]
  | 6 => ![1 / 12, 5 / 12, 1 / 12]
  | 7 => ![5 / 12, 1 / 12, 1 / 12]
  | 8 => ![1 / 12, 5 / 12, 5 / 12]
  | 9 => ![5 / 12, 1 / 12, 5 / 12]
  | _ => ![5 / 12, 5 / 12, 1 / 12]

theorem tetraElevenPosNode_def (p : Fin 11) :
    tetraElevenPosNode p =
      match p.1 with
      | 0 => ![1 / 4, 1 / 4, 1 / 4]
      | 1 => ![1 / 12, 1 / 12, 1 / 12]
      | 2 => ![3 / 4, 1 / 12, 1 / 12]
      | 3 => ![1 / 12, 3 / 4, 1 / 12]
      | 4 => ![1 / 12, 1 / 12, 3 / 4]
      | 5 => ![1 / 12, 1 / 12, 5 / 12]
      | 6 => ![1 / 12, 5 / 12, 1 / 12]
      | 7 => ![5 / 12, 1 / 12, 1 / 12]
      | 8 => ![1 / 12, 5 / 12, 5 / 12]
      | 9 => ![5 / 12, 1 / 12, 5 / 12]
      | _ => ![5 / 12, 5 / 12, 1 / 12] := rfl

/-- The `p`-th weight of the strictly positive-weight 11-point degree-3 quadrature rule on the
unit reference tetrahedron. -/
@[expose] def tetraElevenPosWeight (p : Fin 11) : ℝ :=
  match p.1 with
  | 0 => 1 / 60
  | 1 => 3 / 320
  | 2 => 3 / 320
  | 3 => 3 / 320
  | 4 => 3 / 320
  | _ => 3 / 160

theorem tetraElevenPosWeight_def (p : Fin 11) :
    tetraElevenPosWeight p =
      match p.1 with
      | 0 => 1 / 60
      | 1 => 3 / 320
      | 2 => 3 / 320
      | 3 => 3 / 320
      | 4 => 3 / 320
      | _ => 3 / 160 := rfl

/-- The strictly positive-weight 11-point degree-3 quadrature functional on the unit reference
tetrahedron. -/
@[expose] def tetraElevenPosQuad (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  ∑ p : Fin 11, tetraElevenPosWeight p * f (tetraElevenPosNode p)

theorem tetraElevenPosQuad_def (f : (Fin 3 → ℝ) → ℝ) :
    tetraElevenPosQuad f =
      ∑ p : Fin 11, tetraElevenPosWeight p * f (tetraElevenPosNode p) := rfl

/-- Every node of `tetraElevenPosQuad` lies strictly in the interior of the unit reference
tetrahedron: `0 < x`, `0 < y`, `0 < z`, and `x + y + z < 1`. -/
theorem tetraElevenPosNode_mem_interior (p : Fin 11) :
    0 < tetraElevenPosNode p 0 ∧ 0 < tetraElevenPosNode p 1 ∧
      0 < tetraElevenPosNode p 2 ∧
      tetraElevenPosNode p 0 + tetraElevenPosNode p 1 + tetraElevenPosNode p 2 < 1 := by
  fin_cases p <;>
    simp only [tetraElevenPosNode, vec3_zero, vec3_one, vec3_two] <;>
    norm_num

/-- Strict positivity of every weight of `tetraElevenPosQuad`. -/
theorem tetraElevenPosWeight_pos (p : Fin 11) : 0 < tetraElevenPosWeight p := by
  fin_cases p <;> simp only [tetraElevenPosWeight] <;> norm_num

/-- The 11 weights of `tetraElevenPosQuad` sum to `1 / 6`, the exact volume of the unit reference
tetrahedron. -/
theorem sum_tetraElevenPosWeight : ∑ p : Fin 11, tetraElevenPosWeight p = 1 / 6 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ,
    tetraElevenPosWeight]
  norm_num

@[simp] theorem tetraElevenPosQuad_zero : tetraElevenPosQuad (fun _ ↦ 0) = 0 := by
  simp [tetraElevenPosQuad_def]

/-- Additivity of `tetraElevenPosQuad`. -/
theorem tetraElevenPosQuad_add (f g : (Fin 3 → ℝ) → ℝ) :
    tetraElevenPosQuad (fun x ↦ f x + g x) = tetraElevenPosQuad f + tetraElevenPosQuad g := by
  simp only [tetraElevenPosQuad_def, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `tetraElevenPosQuad`. -/
theorem tetraElevenPosQuad_smul (c : ℝ) (f : (Fin 3 → ℝ) → ℝ) :
    tetraElevenPosQuad (fun x ↦ c * f x) = c * tetraElevenPosQuad f := by
  simp only [tetraElevenPosQuad_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Constant integration by `tetraElevenPosQuad`. -/
theorem tetraElevenPosQuad_const (c : ℝ) : tetraElevenPosQuad (fun _ ↦ c) = c / 6 := by
  rw [tetraElevenPosQuad_def, ← Finset.sum_mul, sum_tetraElevenPosWeight]; ring

/-- Nonnegativity of `tetraElevenPosQuad` on functions nonnegative on the open unit tetrahedron. -/
theorem tetraElevenPosQuad_nonneg {f : (Fin 3 → ℝ) → ℝ}
    (hf : ∀ x : Fin 3 → ℝ, 0 < x 0 → 0 < x 1 → 0 < x 2 → x 0 + x 1 + x 2 < 1 → 0 ≤ f x) :
    0 ≤ tetraElevenPosQuad f :=
  Finset.sum_nonneg fun p _ ↦ by
    obtain ⟨h0, h1, h2, hsum⟩ := tetraElevenPosNode_mem_interior p
    exact mul_nonneg (tetraElevenPosWeight_pos p).le (hf _ h0 h1 h2 hsum)

private noncomputable def elevenPosS4 (p q r : ℕ) : ℝ :=
  (1 / 12 : ℝ) ^ (p + q + r) +
  (3 / 4 : ℝ) ^ p * (1 / 12 : ℝ) ^ (q + r) +
  (3 / 4 : ℝ) ^ q * (1 / 12 : ℝ) ^ (p + r) +
  (3 / 4 : ℝ) ^ r * (1 / 12 : ℝ) ^ (p + q)

private noncomputable def elevenPosS6 (p q r : ℕ) : ℝ :=
  (1 / 12 : ℝ) ^ p * (1 / 12 : ℝ) ^ q * (5 / 12 : ℝ) ^ r +
  (1 / 12 : ℝ) ^ p * (5 / 12 : ℝ) ^ q * (1 / 12 : ℝ) ^ r +
  (5 / 12 : ℝ) ^ p * (1 / 12 : ℝ) ^ q * (1 / 12 : ℝ) ^ r +
  (1 / 12 : ℝ) ^ p * (5 / 12 : ℝ) ^ q * (5 / 12 : ℝ) ^ r +
  (5 / 12 : ℝ) ^ p * (1 / 12 : ℝ) ^ q * (5 / 12 : ℝ) ^ r +
  (5 / 12 : ℝ) ^ p * (5 / 12 : ℝ) ^ q * (1 / 12 : ℝ) ^ r

private lemma elevenPosS4_swap01 (p q r : ℕ) : elevenPosS4 q p r = elevenPosS4 p q r := by
  dsimp [elevenPosS4]; ring

private lemma elevenPosS4_swap12 (p q r : ℕ) : elevenPosS4 p r q = elevenPosS4 p q r := by
  dsimp [elevenPosS4]; ring

private lemma elevenPosS6_swap01 (p q r : ℕ) : elevenPosS6 q p r = elevenPosS6 p q r := by
  dsimp [elevenPosS6]; ring

private lemma elevenPosS6_swap12 (p q r : ℕ) : elevenPosS6 p r q = elevenPosS6 p q r := by
  dsimp [elevenPosS6]; ring

private lemma tetraElevenPosQuad_monomial_eq (p q r : ℕ) :
    tetraElevenPosQuad (fun x ↦ x 0 ^ p * x 1 ^ q * x 2 ^ r) =
      (1 / 60 : ℝ) * (1 / 4 : ℝ) ^ (p + q + r) +
        (3 / 320 : ℝ) * elevenPosS4 p q r +
        (3 / 160 : ℝ) * elevenPosS6 p q r := by
  rw [tetraElevenPosQuad_def]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ,
    tetraElevenPosWeight, tetraElevenPosNode, vec3_zero, vec3_one, vec3_two,
    elevenPosS4, elevenPosS6]
  ring

private lemma tetraElevenPosQuad_monomial_swap01 (p q r : ℕ) :
    tetraElevenPosQuad (fun x ↦ x 0 ^ q * x 1 ^ p * x 2 ^ r) =
      tetraElevenPosQuad (fun x ↦ x 0 ^ p * x 1 ^ q * x 2 ^ r) := by
  rw [tetraElevenPosQuad_monomial_eq, tetraElevenPosQuad_monomial_eq,
    elevenPosS4_swap01, elevenPosS6_swap01, Nat.add_comm q p]

private lemma tetraElevenPosQuad_monomial_swap12 (p q r : ℕ) :
    tetraElevenPosQuad (fun x ↦ x 0 ^ p * x 1 ^ r * x 2 ^ q) =
      tetraElevenPosQuad (fun x ↦ x 0 ^ p * x 1 ^ q * x 2 ^ r) := by
  rw [tetraElevenPosQuad_monomial_eq, tetraElevenPosQuad_monomial_eq,
    elevenPosS4_swap12, elevenPosS6_swap12, show p + r + q = p + q + r by omega]

private lemma tetraIntegral_monomial_eq_elevenPosQuad_of_le
    {p q r : ℕ} (hpq : p ≤ q) (hqr : q ≤ r) (hdeg : p + q + r ≤ 3) :
    tetraIntegral (fun x ↦ x 0 ^ p * x 1 ^ q * x 2 ^ r) =
      tetraElevenPosQuad (fun x ↦ x 0 ^ p * x 1 ^ q * x 2 ^ r) := by
  rw [tetraIntegral_monomial_eq_factorial, tetraElevenPosQuad_monomial_eq]
  have hp3 : p ≤ 3 := by omega
  have hq3 : q ≤ 3 := by omega
  have hr3 : r ≤ 3 := by omega
  interval_cases p <;> interval_cases q <;> interval_cases r <;> (try omega) <;>
    simp [elevenPosS4, elevenPosS6] <;> norm_num

private lemma tetraIntegral_monomial_eq_elevenPosQuad_swap01 {p q r : ℕ}
    (h : tetraIntegral (fun x ↦ x 0 ^ p * x 1 ^ q * x 2 ^ r) =
      tetraElevenPosQuad (fun x ↦ x 0 ^ p * x 1 ^ q * x 2 ^ r)) :
    tetraIntegral (fun x ↦ x 0 ^ q * x 1 ^ p * x 2 ^ r) =
      tetraElevenPosQuad (fun x ↦ x 0 ^ q * x 1 ^ p * x 2 ^ r) := by
  rw [tetraElevenPosQuad_monomial_swap01, ← h,
    tetraIntegral_monomial_eq_factorial, tetraIntegral_monomial_eq_factorial,
    mul_comm q.factorial p.factorial, Nat.add_comm q p]

private lemma tetraIntegral_monomial_eq_elevenPosQuad_swap12 {p q r : ℕ}
    (h : tetraIntegral (fun x ↦ x 0 ^ p * x 1 ^ q * x 2 ^ r) =
      tetraElevenPosQuad (fun x ↦ x 0 ^ p * x 1 ^ q * x 2 ^ r)) :
    tetraIntegral (fun x ↦ x 0 ^ p * x 1 ^ r * x 2 ^ q) =
      tetraElevenPosQuad (fun x ↦ x 0 ^ p * x 1 ^ r * x 2 ^ q) := by
  rw [tetraElevenPosQuad_monomial_swap12, ← h,
    tetraIntegral_monomial_eq_factorial, tetraIntegral_monomial_eq_factorial,
    mul_right_comm p.factorial r.factorial q.factorial, show p + r + q = p + q + r by omega]

private lemma tetraIntegral_monomial_eq_elevenPosQuad {p q r : ℕ} (hdeg : p + q + r ≤ 3) :
    tetraIntegral (fun x ↦ x 0 ^ p * x 1 ^ q * x 2 ^ r) =
      tetraElevenPosQuad (fun x ↦ x 0 ^ p * x 1 ^ q * x 2 ^ r) := by
  rcases le_total p q with hpq | hqp <;> rcases le_total q r with hqr | hrq
  · exact tetraIntegral_monomial_eq_elevenPosQuad_of_le hpq hqr hdeg
  · rcases le_total p r with hpr | hrp
    · exact tetraIntegral_monomial_eq_elevenPosQuad_swap12
        (tetraIntegral_monomial_eq_elevenPosQuad_of_le hpr hrq (by omega))
    · exact tetraIntegral_monomial_eq_elevenPosQuad_swap12
        (tetraIntegral_monomial_eq_elevenPosQuad_swap01
          (tetraIntegral_monomial_eq_elevenPosQuad_of_le hrp hpq (by omega)))
  · rcases le_total p r with hpr | hrp
    · exact tetraIntegral_monomial_eq_elevenPosQuad_swap01
        (tetraIntegral_monomial_eq_elevenPosQuad_of_le hqp hpr (by omega))
    · exact tetraIntegral_monomial_eq_elevenPosQuad_swap01
        (tetraIntegral_monomial_eq_elevenPosQuad_swap12
          (tetraIntegral_monomial_eq_elevenPosQuad_of_le hqr hrp (by omega)))
  · exact tetraIntegral_monomial_eq_elevenPosQuad_swap01
      (tetraIntegral_monomial_eq_elevenPosQuad_swap12
        (tetraIntegral_monomial_eq_elevenPosQuad_swap01
          (tetraIntegral_monomial_eq_elevenPosQuad_of_le hrq hqp (by omega))))

/-- **Positive-weight 11-point degree-3 polynomial exactness**: for every trivariate polynomial
`P : MvPolynomial (Fin 3) ℝ` with `P.totalDegree ≤ 3`, `tetraElevenPosQuad` integrates `P`
exactly over the unit reference tetrahedron. -/
theorem tetraIntegral_mvPolynomial_eq_elevenPosQuad {P : MvPolynomial (Fin 3) ℝ}
    (hP : P.totalDegree ≤ 3) :
    tetraIntegral (fun x ↦ MvPolynomial.eval x P) =
      tetraElevenPosQuad (fun x ↦ MvPolynomial.eval x P) := by
  have hRHS : tetraElevenPosQuad (fun x ↦ MvPolynomial.eval x P) =
      ∑ d ∈ P.support, P.coeff d *
        tetraElevenPosQuad (fun x ↦ x 0 ^ d 0 * x 1 ^ d 1 * x 2 ^ d 2) := by
    simp only [tetraElevenPosQuad_def, eval_mvPoly_fin3]
    exact sum_weighted_finsetSum P.support tetraElevenPosWeight P.coeff
      (fun d p ↦ tetraElevenPosNode p 0 ^ d 0 * tetraElevenPosNode p 1 ^ d 1 *
        tetraElevenPosNode p 2 ^ d 2)
  rw [tetraIntegral_eq_sum_support P, hRHS]
  exact Finset.sum_congr rfl fun d hd ↦ by
    rw [tetraIntegral_monomial_eq_elevenPosQuad ((sum_le_totalDegree_fin3 hd).trans hP)]

end Quadrature
