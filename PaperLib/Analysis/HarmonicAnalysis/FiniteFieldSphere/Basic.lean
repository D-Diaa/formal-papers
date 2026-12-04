module

public import PaperLib.Combinatorics.Additive.FiniteFieldDistance.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import PaperLib.Analysis.FiniteFieldRestriction.GaussKernel
import PaperLib.Combinatorics.Additive.DotProductIncidence
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Quadric

/-!
# Spheres, Hyperplane Sections, and Two-Sphere Intersections over Finite Fields

Foundational geometry and exact point-counting formulas for canonical spheres
$S_t = \{x \in F^d : \|x\|^2 = t\}$ (`PaperLib.FiniteFieldDistance.sphere`), sphere--hyperplane
sections $\{x \in F^d : \|x\|^2 = t,\, m \cdot x = b\}$, and two-sphere intersections
$\{x \in S_t : \|x - m\|^2 = j\}$ over finite fields $F$ of odd characteristic, built on
Mathlib's `dotProduct` (`x ⬝ᵥ y`) and `PaperLib.FiniteFieldDistance.quadNormSq` under standard Lean
axioms.

## Main definitions

* `PaperLib.FiniteFieldSphere.spherePlaneFinset`: sphere--hyperplane intersection finset.
* `PaperLib.FiniteFieldSphere.spherePlaneCount`: cardinality $N(m, t, b)$ of
  `PaperLib.FiniteFieldSphere.spherePlaneFinset`.
* `PaperLib.FiniteFieldSphere.sphereInterFinset`: two-sphere intersection finset
  $S_t \cap (m + S_j)$.

## Main results

* `PaperLib.FiniteFieldSphere.card_sphere_odd`, `PaperLib.FiniteFieldSphere.card_sphere_even`,
  `PaperLib.FiniteFieldSphere.card_sphere_two`,
  `PaperLib.FiniteFieldSphere.two_thirds_mul_card_pow_le_card_sphere`,
  `PaperLib.FiniteFieldSphere.card_sphere_le_four_thirds_mul_card_pow`,
  `PaperLib.FiniteFieldSphere.card_sphere_pos`: exact sphere cardinalities and sharp uniform
  bounds $\frac{2}{3} |F|^{d - 1} \le |S_t| \le \frac{4}{3} |F|^{d - 1}$ for $d \ge 2$, $t \ne 0$.
* `PaperLib.FiniteFieldSphere.spherePlaneCount_even_of_sqNorm_ne_zero`,
  `PaperLib.FiniteFieldSphere.spherePlaneCount_even_of_sqNorm_ne_zero_of_disc_eq_zero`,
  `PaperLib.FiniteFieldSphere.spherePlaneCount_odd_of_sqNorm_ne_zero_of_disc_eq_zero`,
  `PaperLib.FiniteFieldSphere.spherePlaneCount_odd_of_sqNorm_ne_zero_of_disc_ne_zero`,
  `PaperLib.FiniteFieldSphere.spherePlaneCount_of_sqNorm_eq_zero_of_ne_zero`,
  `PaperLib.FiniteFieldSphere.spherePlaneCount_even_of_sqNorm_eq_zero`,
  `PaperLib.FiniteFieldSphere.spherePlaneCount_odd_of_sqNorm_eq_zero`: exact four-case counts for
  sphere--hyperplane intersections proved via quadratic Gauss sums.
* `PaperLib.FiniteFieldSphere.card_sphereInterFinset_eq_spherePlaneCount`,
  `PaperLib.FiniteFieldSphere.card_sphereInter_same_le`,
  `PaperLib.FiniteFieldSphere.card_sphereInter_same_le_real`,
  `PaperLib.FiniteFieldSphere.card_sphereInter_same_eq_two_of_dim_two`,
  `PaperLib.FiniteFieldSphere.card_sphereInter_same_eq_two_of_mem_sphere_dim_two`,
  `PaperLib.FiniteFieldSphere.card_sphereInter_same_eq_zero_of_dim_two_nonsquare`,
  `PaperLib.FiniteFieldSphere.card_sphereInter_same_eq_zero_of_dim_two_isotropic`,
  `PaperLib.FiniteFieldSphere.card_sphereInter_same_eq_zero_of_dim_three_isotropic`,
  `PaperLib.FiniteFieldSphere.card_sphereInter_same_ge_half`,
  `PaperLib.FiniteFieldSphere.card_sphereInter_same_of_mem_sphere_ge_half`: hyperplane reduction,
  uniform upper bound $2 |F|^{d - 2}$, exact low-rank characterizations, and uniform lower bound
  $\frac{1}{2} |F|^{d - 2}$ outside the four exceptional regimes.

## References

* R. Lidl and H. Niederreiter, *Introduction to Finite Fields and their Applications*,
  Cambridge University Press, 1994, doi:10.1017/cbo9781139172769.
* W. M. Schmidt, *Equations over Finite Fields: An Elementary Approach*,
  Springer, 1976, doi:10.1007/bfb0080437.
* D. Koh and C.-Y. Shen, *Sharp extension theorems and Falconer distance problems for algebraic
  curves in two dimensional vector spaces over finite fields*, Rev. Mat. Iberoam. **28** (2012),
  no. 1, 157--178, doi:10.4171/rmi/672.
* A. Iosevich and D. Koh, *Extension theorems for paraboloids in the finite field setting*,
  Math. Z. **266** (2009), no. 2, 471--487, doi:10.1007/s00209-009-0580-1.
* P. Mattila, *Spherical averages of Fourier transforms of measures with finite energy; dimensions
  of intersections and distance sets*, Mathematika **34** (1987), no. 2, 207--228,
  doi:10.1112/s0025579300013462.
-/

public section

open scoped BigOperators Matrix

namespace PaperLib.FiniteFieldSphere

open FiniteFieldDistance

/-! ### 2. Exact Sphere Cardinalities and Uniform Bounds -/

private lemma four_ne_zero {F : Type*} [Field F] (hF : ringChar F ≠ 2) : (4 : F) ≠ 0 := by
  rw [show (4 : F) = 2 * 2 by norm_num]
  exact mul_ne_zero (Ring.two_ne_zero hF) (Ring.two_ne_zero hF)

private lemma three_le_card_of_ringChar_ne_two {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) : 3 ≤ Fintype.card F := by
  classical
  have hcard : ({0, 1, -1} : Finset F).card = 3 := by
    simp [(one_ne_zero : (1 : F) ≠ 0).symm, (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)).symm,
      (Ring.neg_one_ne_one_of_char_ne_two hF).symm]
  simpa [hcard] using Finset.card_le_card (Finset.subset_univ ({0, 1, -1} : Finset F))

private lemma three_mul_card_pow_le {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {a b : ℕ} (hab : a + 1 ≤ b) :
    (3 : ℤ) * (Fintype.card F : ℤ) ^ a ≤ (Fintype.card F : ℤ) ^ b := by
  have hq3 : (3 : ℤ) ≤ Fintype.card F := by exact_mod_cast three_le_card_of_ringChar_ne_two hF
  have hq0 : (0 : ℤ) ≤ Fintype.card F := by omega
  calc
    (3 : ℤ) * (Fintype.card F : ℤ) ^ a ≤ (Fintype.card F : ℤ) * (Fintype.card F : ℤ) ^ (b - 1) :=
      mul_le_mul hq3 (pow_le_pow_right₀ (by omega) (by omega)) (pow_nonneg hq0 a) hq0
    _ = (Fintype.card F : ℤ) ^ b := by rw [← pow_succ', show b - 1 + 1 = b by omega]

private lemma exists_primitive_addChar_complex {F : Type*} [Field F] [Finite F] :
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

private lemma addChar_map_sum {A ι : Type*} [AddCommMonoid A] (e : AddChar A ℂ)
    (s : Finset ι) (f : ι → A) : e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    simp [Finset.sum_insert hat, Finset.prod_insert hat, e.map_add_eq_mul, ih]

private lemma disc_same_eq {F : Type*} [Field F] (hF : ringChar F ≠ 2) (t ℓ : F) :
    (ℓ / 2) ^ 2 - t * ℓ = -(t * ℓ - ℓ ^ 2 / 4) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := four_ne_zero hF
  field_simp; ring

private lemma disc_same_eq_zero_iff {F : Type*} [Field F] (hF : ringChar F ≠ 2)
    {t ℓ : F} (hℓ : ℓ ≠ 0) : (ℓ / 2) ^ 2 - t * ℓ = 0 ↔ ℓ = 4 * t := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := four_ne_zero hF
  rw [show (ℓ / 2) ^ 2 - t * ℓ = ℓ * (ℓ - 4 * t) / 4 by field_simp; ring,
    div_eq_zero_iff, or_iff_left h4, mul_eq_zero, or_iff_right hℓ, sub_eq_zero]

private lemma card_pow_mul_sq_eq {F : Type*} [Fintype F] {a b : ℕ} (h : a + 2 = b) :
    (Fintype.card F : ℂ) ^ a * (Fintype.card F : ℂ) ^ 2 = (Fintype.card F : ℂ) ^ b := by
  rw [← pow_add, h]

section SphereCard

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma abs_quadraticChar_le_one (a : F) : |quadraticChar F a| ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · rcases quadraticChar_dichotomy ha with h | h <;> simp [h]

private lemma sphere_eq_sum_one_mul_sq (d : ℕ) (t : F) :
    sphere d t = Finset.univ.filter fun x : Fin d → F ↦ ∑ i, (1 : F) * x i ^ 2 = t := by
  ext x
  simp only [mem_sphere_iff, Finset.mem_filter, Finset.mem_univ, true_and, quadNormSq_def, one_mul]

/-- Exact cardinality of the sphere $S_t \subset F^{2 m + 1}$ in odd dimension over a finite field
of odd characteristic. -/
theorem card_sphere_odd (hF : ringChar F ≠ 2) (m : ℕ) (t : F) :
    ((sphere (2 * m + 1) t).card : ℤ) =
      (Fintype.card F : ℤ) ^ (2 * m) +
        quadraticChar F ((-1) ^ m * t) * (Fintype.card F : ℤ) ^ m := by
  rw [sphere_eq_sum_one_mul_sq]
  simpa using TauCeti.card_sum_mul_sq_eq_of_card_eq_two_mul_add_one hF
    (Fintype.card_fin (2 * m + 1)) (w := fun _ : Fin (2 * m + 1) ↦ (1 : F))
    (fun _ ↦ one_ne_zero) t

/-- Exact cardinality of the sphere $S_t \subset F^{2 m + 2}$ in even dimension over a finite field
of odd characteristic. -/
theorem card_sphere_even (hF : ringChar F ≠ 2) (m : ℕ) (t : F) :
    ((sphere (2 * m + 2) t).card : ℤ) =
      (Fintype.card F : ℤ) ^ (2 * m + 1) +
        quadraticChar F ((-1) ^ (m + 1)) * (Fintype.card F : ℤ) ^ m *
          (if t = 0 then (Fintype.card F : ℤ) - 1 else -1) := by
  rw [sphere_eq_sum_one_mul_sq]
  simpa using TauCeti.card_sum_mul_sq_eq_of_card_eq_two_mul_add_two hF
    (Fintype.card_fin (2 * m + 2)) (w := fun _ : Fin (2 * m + 2) ↦ (1 : F))
    (fun _ ↦ one_ne_zero) t

/-- Exact cardinality of the circle $S_t \subset F^2$ for nonzero $t$ over a finite field of odd
characteristic: $|S_t| = |F| - \eta(-1)$. -/
theorem card_sphere_two (hF : ringChar F ≠ 2) {t : F} (ht : t ≠ 0) :
    ((sphere 2 t).card : ℤ) = (Fintype.card F : ℤ) - quadraticChar F (-1) := by
  have h := card_sphere_even hF 0 t
  simp only [Nat.mul_zero, zero_add, pow_one, pow_zero, mul_one, ht, ite_false] at h
  linarith

private lemma abs_card_sphere_sub_le (hF : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d)
    {t : F} (ht : t ≠ 0) :
    3 * |((sphere d t).card : ℤ) - (Fintype.card F : ℤ) ^ (d - 1)| ≤
      (Fintype.card F : ℤ) ^ (d - 1) := by
  have hq0 : (0 : ℤ) ≤ Fintype.card F := Nat.cast_nonneg _
  rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨m, rfl⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [show m + 1 + (m + 1) = 2 * m + 2 by omega, show 2 * m + 2 - 1 = 2 * m + 1 by omega]
    have hcard := card_sphere_even hF m t; simp only [ht, ↓reduceIte] at hcard
    rw [show ((sphere (2 * m + 2) t).card : ℤ) - (Fintype.card F : ℤ) ^ (2 * m + 1) =
        -(quadraticChar F ((-1) ^ (m + 1)) * (Fintype.card F : ℤ) ^ m) by linarith,
      abs_neg, abs_mul, abs_of_nonneg (pow_nonneg hq0 m)]
    nlinarith [abs_quadraticChar_le_one ((-1 : F) ^ (m + 1)),
      three_mul_card_pow_le hF (a := m) (b := 2 * m + 1) (by omega), pow_nonneg hq0 m]
  · rw [show 2 * m + 1 - 1 = 2 * m by omega]
    have hcard := card_sphere_odd hF m t
    rw [show ((sphere (2 * m + 1) t).card : ℤ) - (Fintype.card F : ℤ) ^ (2 * m) =
        quadraticChar F ((-1) ^ m * t) * (Fintype.card F : ℤ) ^ m by linarith,
      abs_mul, abs_of_nonneg (pow_nonneg hq0 m)]
    nlinarith [abs_quadraticChar_le_one ((-1 : F) ^ m * t),
      three_mul_card_pow_le hF (a := m) (b := 2 * m) (by omega), pow_nonneg hq0 m]

/-- Uniform lower bound $\frac{2}{3} |F|^{d - 1} \le |S_t|$ for every nonzero radius $t \in F$
in dimension $d \ge 2$ over a finite field of odd characteristic. -/
theorem two_thirds_mul_card_pow_le_card_sphere (hF : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d)
    {t : F} (ht : t ≠ 0) :
    (2 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (d - 1) ≤ (sphere d t).card := by
  have hR : (3 : ℝ) * |((sphere d t).card : ℝ) - (Fintype.card F : ℝ) ^ (d - 1)| ≤
      (Fintype.card F : ℝ) ^ (d - 1) := by exact_mod_cast abs_card_sphere_sub_le hF hd ht
  linarith [(abs_le.mp (show |((sphere d t).card : ℝ) - (Fintype.card F : ℝ) ^ (d - 1)| ≤
    (Fintype.card F : ℝ) ^ (d - 1) / 3 by linarith)).1]

/-- Uniform upper bound $|S_t| \le \frac{4}{3} |F|^{d - 1}$ for every nonzero radius $t \in F$
in dimension $d \ge 2$ over a finite field of odd characteristic. -/
theorem card_sphere_le_four_thirds_mul_card_pow (hF : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d)
    {t : F} (ht : t ≠ 0) :
    ((sphere d t).card : ℝ) ≤ (4 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (d - 1) := by
  have hR : (3 : ℝ) * |((sphere d t).card : ℝ) - (Fintype.card F : ℝ) ^ (d - 1)| ≤
      (Fintype.card F : ℝ) ^ (d - 1) := by exact_mod_cast abs_card_sphere_sub_le hF hd ht
  linarith [(abs_le.mp (show |((sphere d t).card : ℝ) - (Fintype.card F : ℝ) ^ (d - 1)| ≤
    (Fintype.card F : ℝ) ^ (d - 1) / 3 by linarith)).2]

/-- Every sphere $S_t \subset F^d$ with $d \ge 2$ and $t \ne 0$ over a finite field of odd
characteristic is nonempty. -/
theorem card_sphere_pos (hF : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d) {t : F} (ht : t ≠ 0) :
    0 < (sphere d t).card := by
  have h := two_thirds_mul_card_pow_le_card_sphere hF hd ht
  exact_mod_cast (show (0 : ℝ) < (sphere d t).card by
    linarith [show (0 : ℝ) < (2 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (d - 1) by positivity])

end SphereCard

/-! ### 3. Sphere--Hyperplane Intersection Counts -/

section SpherePlaneDef

/-- The finite intersection $\{x \in F^d : \|x\|^2 = t \text{ and } m \cdot x = b\}$ of a sphere
with an affine hyperplane. -/
@[expose] def spherePlaneFinset (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F] {d : ℕ}
    (m : Fin d → F) (t b : F) : Finset (Fin d → F) :=
  Finset.univ.filter fun x ↦ quadNormSq x = t ∧ m ⬝ᵥ x = b

theorem spherePlaneFinset_def (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F] {d : ℕ}
    (m : Fin d → F) (t b : F) :
    spherePlaneFinset F m t b =
      Finset.univ.filter (fun x ↦ quadNormSq x = t ∧ m ⬝ᵥ x = b) := rfl

@[grind =] theorem mem_spherePlaneFinset_iff {F : Type*} [CommSemiring F] [Fintype F]
    [DecidableEq F] {d : ℕ} {m : Fin d → F} {t b : F} {x : Fin d → F} :
    x ∈ spherePlaneFinset F m t b ↔ quadNormSq x = t ∧ m ⬝ᵥ x = b := by simp [spherePlaneFinset]

/-- The number $N(m, t, b)$ of points $x \in F^d$ satisfying $\|x\|^2 = t$ and $m \cdot x = b$. -/
@[expose] def spherePlaneCount (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F] {d : ℕ}
    (m : Fin d → F) (t b : F) : ℕ := (spherePlaneFinset F m t b).card

theorem spherePlaneCount_def (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F] {d : ℕ}
    (m : Fin d → F) (t b : F) :
    spherePlaneCount F m t b = (spherePlaneFinset F m t b).card := rfl

end SpherePlaneDef

section SpherePlaneCount

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma quadraticChar_neg_one_pow_succ_mul_neg (k : ℕ) (a : F) :
    (quadraticChar F ((-1) ^ (k + 1)) : ℂ) * (quadraticChar F (-a) : ℂ) =
      (quadraticChar F ((-1) ^ k * a) : ℂ) := by
  have h : quadraticChar F ((-1) ^ (k + 1)) * quadraticChar F (-a) =
      quadraticChar F ((-1) ^ k * a) := by rw [← map_mul]; congr 1; ring
  exact_mod_cast h

private lemma sum_addChar_mul_eq_ite {e : AddChar F ℂ} (he : e.IsPrimitive) (a : F) :
    ∑ x : F, e (a * x) = if a = 0 then (Fintype.card F : ℂ) else 0 := by
  split_ifs with ha
  · subst ha; simp
  · rw [show (∑ x : F, e (a * x)) = ∑ x : F, (e.mulShift a) x from
      Finset.sum_congr rfl fun x _ ↦ by rw [AddChar.mulShift_apply, mul_comm]]
    exact AddChar.sum_eq_zero_of_ne_one (he ha)

private lemma sum_erase_zero_quadraticChar_pow_two_mul {e : AddChar F ℂ} (he : e.IsPrimitive)
    (r : ℕ) (a : F) :
    ∑ s ∈ Finset.univ.erase (0 : F), (quadraticChar F s : ℂ) ^ (2 * r) * e (a * s) =
      ((if a = 0 then (Fintype.card F : ℤ) - 1 else -1 : ℤ) : ℂ) := by
  have h1 : ∀ s ∈ Finset.univ.erase (0 : F),
      (quadraticChar F s : ℂ) ^ (2 * r) * e (a * s) = e (a * s) := fun s hs ↦ by
    have hpow : (quadraticChar F s : ℤ) ^ (2 * r) = 1 := by
      rw [pow_mul, quadraticChar_sq_one (Finset.mem_erase.mp hs).1, one_pow]
    rw [show (quadraticChar F s : ℂ) ^ (2 * r) = ((quadraticChar F s ^ (2 * r) : ℤ) : ℂ)
      by push_cast; rfl, hpow, Int.cast_one, one_mul]
  rw [Finset.sum_congr rfl h1]
  have hadd := Finset.add_sum_erase Finset.univ (fun s : F ↦ e (a * s)) (Finset.mem_univ (0 : F))
  rw [mul_zero, e.map_zero_eq_one, sum_addChar_mul_eq_ite he] at hadd
  split_ifs with ha
  · subst ha; simp only [↓reduceIte] at hadd; push_cast; linear_combination hadd
  · simp only [ha, ↓reduceIte] at hadd; push_cast; linear_combination hadd

private lemma sum_erase_zero_quadraticChar_pow_odd (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) (r : ℕ) (a : F) :
    ∑ s ∈ Finset.univ.erase (0 : F), (quadraticChar F s : ℂ) ^ (2 * r + 1) * e (a * s) =
      (quadraticChar F a : ℂ) * e.quadGaussSum 1 := by
  have h1 : ∀ s ∈ Finset.univ.erase (0 : F),
      (quadraticChar F s : ℂ) ^ (2 * r + 1) * e (a * s) = (quadraticChar F s : ℂ) * e (a * s) :=
    fun s hs ↦ by
      have hpow : (quadraticChar F s : ℤ) ^ (2 * r + 1) = quadraticChar F s := by
        rw [pow_succ, pow_mul, quadraticChar_sq_one (Finset.mem_erase.mp hs).1, one_pow, one_mul]
      rw [show (quadraticChar F s : ℂ) ^ (2 * r + 1) = ((quadraticChar F s ^ (2 * r + 1) : ℤ) : ℂ)
        by push_cast; rfl, hpow]
  have hadd := Finset.add_sum_erase Finset.univ
    (fun s : F ↦ (quadraticChar F s : ℂ) * e (a * s)) (Finset.mem_univ (0 : F))
  simp only [quadraticChar_zero, Int.cast_zero, zero_mul, zero_add] at hadd
  rw [Finset.sum_congr rfl h1, hadd,
    AddChar.sum_quadraticChar_mul_apply_mul_eq_of_ringChar_ne_two hF e a]
  exact AddChar.quadraticChar_mul_sum_eq_quadraticChar_mul_quadGaussSum hF he.ne_one a

private lemma addChar_quadGaussSum_one_pow_two_mul (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) (k : ℕ) :
    e.quadGaussSum 1 ^ (2 * k) =
      (quadraticChar F ((-1) ^ k) : ℂ) * (Fintype.card F : ℂ) ^ k := by
  have hsq : e.quadGaussSum 1 ^ 2 = (quadraticChar F (-1) : ℂ) * (Fintype.card F : ℂ) := by
    rw [show e.quadGaussSum 1 = FiniteFieldRestriction.quadGaussSum e 1 by
      rw [AddChar.quadGaussSum_def, FiniteFieldRestriction.quadGaussSum_def]]
    exact FiniteFieldRestriction.quadGaussSum_sq hF he one_ne_zero
  rw [pow_mul, hsq, mul_pow, map_pow]; push_cast; rfl

private lemma addChar_quadGaussSum_one_pow_odd_mul_self (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) (k : ℕ) :
    e.quadGaussSum 1 ^ (2 * k + 1) * e.quadGaussSum 1 =
      (quadraticChar F ((-1) ^ (k + 1)) : ℂ) * (Fintype.card F : ℂ) ^ (k + 1) := by
  rw [← pow_succ, show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
    addChar_quadGaussSum_one_pow_two_mul hF he (k + 1)]

private lemma sum_addChar_quad_linear (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {a : F} (ha : a ≠ 0) (c : F) :
    ∑ r : F, e (a * r ^ 2 + c * r) =
      e (-(c ^ 2 / (4 * a))) * (quadraticChar F a : ℂ) * e.quadGaussSum 1 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := four_ne_zero hF
  calc
    ∑ r : F, e (a * r ^ 2 + c * r)
        = e (-(c ^ 2 / (4 * a))) * ∑ r : F, e (a * (r + c / (2 * a)) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← e.map_add_eq_mul]; congr 1; field_simp; ring
    _ = e (-(c ^ 2 / (4 * a))) * e.quadGaussSum a := by
          congr 1; rw [AddChar.quadGaussSum_def]
          exact Equiv.sum_comp (Equiv.addRight (c / (2 * a))) fun u : F ↦ e (a * u ^ 2)
    _ = e (-(c ^ 2 / (4 * a))) * (quadraticChar F a : ℂ) * e.quadGaussSum 1 := by
          rw [AddChar.quadGaussSum_eq_quadraticChar_mul hF he.ne_one ha, mul_assoc]

private lemma sum_addChar_vec_linear {d : ℕ} {e : AddChar F ℂ} (he : e.IsPrimitive)
    {m : Fin d → F} (hm : m ≠ 0) (r : F) :
    ∑ x : Fin d → F, e (r * (m ⬝ᵥ x)) = if r = 0 then (Fintype.card F : ℂ) ^ d else 0 := by
  have hprod : ∑ x : Fin d → F, e (r * (m ⬝ᵥ x)) =
      ∏ i : Fin d, ∑ u : F, e ((r * m i) * u) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [dotProduct, Finset.mul_sum, addChar_map_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_assoc]
  rw [hprod]
  split_ifs with hr
  · subst hr; simp
  · obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, m i ≠ 0 := by
      by_contra hall; push Not at hall; exact hm (funext hall)
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [sum_addChar_mul_eq_ite he]; simp [mul_ne_zero hr hi₀]

private lemma sum_addChar_vec_quad_linear (hF : ringChar F ≠ 2) {d : ℕ} {e : AddChar F ℂ}
    (he : e.IsPrimitive) (m : Fin d → F) {s : F} (hs : s ≠ 0) (r : F) :
    ∑ x : Fin d → F, e (s * quadNormSq x + r * (m ⬝ᵥ x)) =
      e (-(r ^ 2 * quadNormSq m / (4 * s))) * (quadraticChar F s : ℂ) ^ d *
        e.quadGaussSum 1 ^ d := by
  have hsplit : ∑ x : Fin d → F, e (s * quadNormSq x + r * (m ⬝ᵥ x)) =
      ∏ i : Fin d, ∑ u : F, e (s * u ^ 2 + (r * m i) * u) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [quadNormSq_def, dotProduct, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      addChar_map_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by ring_nf
  have hcoord : ∀ i : Fin d, ∑ u : F, e (s * u ^ 2 + (r * m i) * u) =
      e (-((r * m i) ^ 2 / (4 * s))) * ((quadraticChar F s : ℂ) * e.quadGaussSum 1) :=
    fun i ↦ by rw [sum_addChar_quad_linear hF he hs (r * m i), mul_assoc]
  rw [hsplit]
  simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_pow, ← addChar_map_sum]
  rw [← mul_assoc]; congr 2
  rw [quadNormSq_def, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]

private lemma spherePlaneCount_mul_card_sq_eq (hF : ringChar F ≠ 2) {d : ℕ} {e : AddChar F ℂ}
    (he : e.IsPrimitive) {m : Fin d → F} (hm : m ≠ 0) (t b : F) :
    ((spherePlaneCount F m t b : ℤ) : ℂ) * (Fintype.card F : ℂ) ^ 2 =
      (Fintype.card F : ℂ) ^ d + e.quadGaussSum 1 ^ d *
        ∑ s ∈ Finset.univ.erase (0 : F), (quadraticChar F s : ℂ) ^ d * e (-(s * t)) *
          ∑ r : F, e (-(quadNormSq m / (4 * s)) * r ^ 2 + (-b) * r) := by
  have hchar : ((spherePlaneCount F m t b : ℤ) : ℂ) * (Fintype.card F : ℂ) ^ 2 =
      ∑ s : F, ∑ r : F, e (-(s * t + r * b)) *
        ∑ x : Fin d → F, e (s * quadNormSq x + r * (m ⬝ᵥ x)) := by
    calc
      ((spherePlaneCount F m t b : ℤ) : ℂ) * (Fintype.card F : ℂ) ^ 2
          = ∑ x : Fin d → F,
              if quadNormSq x = t ∧ m ⬝ᵥ x = b then (Fintype.card F : ℂ) ^ 2 else 0 := by
            rw [spherePlaneCount_def, spherePlaneFinset_def, Finset.sum_ite, Finset.sum_const_zero,
              add_zero, Finset.sum_const, nsmul_eq_mul]; push_cast; rfl
      _ = ∑ x : Fin d → F, ∑ s : F, ∑ r : F,
            e (-(s * t + r * b)) * e (s * quadNormSq x + r * (m ⬝ᵥ x)) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have h1 : (∑ s : F, e ((quadNormSq x - t) * s)) *
                  (∑ r : F, e ((m ⬝ᵥ x - b) * r)) =
                if quadNormSq x = t ∧ m ⬝ᵥ x = b then (Fintype.card F : ℂ) ^ 2 else 0 := by
              rw [sum_addChar_mul_eq_ite he, sum_addChar_mul_eq_ite he]
              by_cases hx : quadNormSq x = t <;> by_cases hm' : m ⬝ᵥ x = b <;>
                simp [sub_eq_zero, hx, hm', pow_two]
            rw [← h1, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ by
              rw [← e.map_add_eq_mul, ← e.map_add_eq_mul]; congr 1; ring
      _ = ∑ s : F, ∑ r : F, e (-(s * t + r * b)) *
            ∑ x : Fin d → F, e (s * quadNormSq x + r * (m ⬝ᵥ x)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum ..).symm
  rw [hchar, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]; congr 1
  · simp [sum_addChar_vec_linear he hm]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hinner : ∀ r : F,
        e (-(s * t + r * b)) * ∑ x : Fin d → F, e (s * quadNormSq x + r * (m ⬝ᵥ x)) =
          e.quadGaussSum 1 ^ d * ((quadraticChar F s : ℂ) ^ d * e (-(s * t))) *
            e (-(quadNormSq m / (4 * s)) * r ^ 2 + (-b) * r) := fun r ↦ by
      rw [sum_addChar_vec_quad_linear hF he m (Finset.mem_erase.mp hs).1 r]
      have hphase : e (-(s * t + r * b)) * e (-(r ^ 2 * quadNormSq m / (4 * s))) =
          e (-(s * t)) * e (-(quadNormSq m / (4 * s)) * r ^ 2 + (-b) * r) := by
        rw [← e.map_add_eq_mul, ← e.map_add_eq_mul]; congr 1; ring
      linear_combination ((quadraticChar F s : ℂ) ^ d * e.quadGaussSum 1 ^ d) * hphase
    simp_rw [hinner, ← Finset.mul_sum]; ring

private lemma spherePlaneCount_eq_of_mul_card_sq_eq {d : ℕ} {m : Fin d → F} {t b : F} {rhs : ℤ}
    (h : ((spherePlaneCount F m t b : ℤ) : ℂ) * (Fintype.card F : ℂ) ^ 2 =
      (rhs : ℂ) * (Fintype.card F : ℂ) ^ 2) : (spherePlaneCount F m t b : ℤ) = rhs :=
  Int.cast_injective (mul_right_cancel₀
    (pow_ne_zero 2 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) h)

private lemma spherePlaneCount_sqNorm_ne_zero_master (hF : ringChar F ≠ 2) {d : ℕ}
    {e : AddChar F ℂ} (he : e.IsPrimitive) {m : Fin d → F} (hsq : quadNormSq m ≠ 0) (t b : F) :
    ((spherePlaneCount F m t b : ℤ) : ℂ) * (Fintype.card F : ℂ) ^ 2 =
      (Fintype.card F : ℂ) ^ d +
        e.quadGaussSum 1 ^ (d + 1) * (quadraticChar F (-quadNormSq m) : ℂ) *
          ∑ s ∈ Finset.univ.erase (0 : F),
            (quadraticChar F s : ℂ) ^ (d + 1) *
              e (((b ^ 2 - t * quadNormSq m) / quadNormSq m) * s) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := four_ne_zero hF
  rw [spherePlaneCount_mul_card_sq_eq hF he (fun h0 ↦ hsq (by simp [h0])) t b]; congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
  have ha : -(quadNormSq m / (4 * s)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero hsq (mul_ne_zero h4 hs0))
  have hχ : quadraticChar F (-(quadNormSq m / (4 * s))) =
      quadraticChar F (-quadNormSq m) * quadraticChar F s := by
    rw [show -(quadNormSq m / (4 * s)) = (-quadNormSq m) * s * ((2 * s)⁻¹) ^ 2 by field_simp; ring,
      map_mul, map_mul, quadraticChar_sq_one' (inv_ne_zero (mul_ne_zero h2 hs0)), mul_one]
  rw [sum_addChar_quad_linear hF he ha (-b), hχ]
  have hexp : e (-(s * t)) * e (-((-b) ^ 2 / (4 * -(quadNormSq m / (4 * s))))) =
      e (((b ^ 2 - t * quadNormSq m) / quadNormSq m) * s) := by
    rw [← e.map_add_eq_mul]; congr 1; field_simp; ring
  push_cast
  rw [pow_succ (e.quadGaussSum 1), pow_succ (quadraticChar F s : ℂ)]
  linear_combination
    (e.quadGaussSum 1 ^ d * e.quadGaussSum 1 * (quadraticChar F (-quadNormSq m) : ℂ) *
      (quadraticChar F s : ℂ) ^ d * (quadraticChar F s : ℂ)) * hexp

private lemma spherePlaneCount_sqNorm_eq_zero_zero_master (hF : ringChar F ≠ 2) {d : ℕ}
    {e : AddChar F ℂ} (he : e.IsPrimitive) {m : Fin d → F} (hm : m ≠ 0) (hsq : quadNormSq m = 0)
    (t : F) :
    ((spherePlaneCount F m t 0 : ℤ) : ℂ) * (Fintype.card F : ℂ) ^ 2 =
      (Fintype.card F : ℂ) ^ d + (Fintype.card F : ℂ) * e.quadGaussSum 1 ^ d *
        ∑ s ∈ Finset.univ.erase (0 : F), (quadraticChar F s : ℂ) ^ d * e ((-t) * s) := by
  rw [spherePlaneCount_mul_card_sq_eq hF he hm t 0, hsq]; congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [zero_div, neg_zero, zero_mul, add_zero, e.map_zero_eq_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [show -(s * t) = (-t) * s by ring]; ring

/-- Exact sphere--hyperplane count for even dimension $d \ge 2$ and non-isotropic normal $m$
($m \cdot m \ne 0$). Covers both zero and nonzero discriminant $b^2 - t (m \cdot m)$. -/
theorem spherePlaneCount_even_of_sqNorm_ne_zero (hF : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d)
    (heven : Even d) {m : Fin d → F} (hsq : quadNormSq m ≠ 0) (t b : F) :
    (spherePlaneCount F m t b : ℤ) =
      (Fintype.card F : ℤ) ^ (d - 2) +
        (Fintype.card F : ℤ) ^ ((d - 2) / 2) *
          quadraticChar F ((-1) ^ (d / 2) * (b ^ 2 - t * quadNormSq m)) := by
  obtain ⟨e, he⟩ := exists_primitive_addChar_complex (F := F)
  obtain ⟨k, rfl⟩ := heven
  set ℓ : F := quadNormSq m
  have hχC : (quadraticChar F ((-1) ^ (k + 1)) : ℂ) * (quadraticChar F (-ℓ) : ℂ) *
      (quadraticChar F ((b ^ 2 - t * ℓ) / ℓ) : ℂ) =
      (quadraticChar F ((-1) ^ k * (b ^ 2 - t * ℓ)) : ℂ) := by
    have h : quadraticChar F ((-1) ^ (k + 1)) * quadraticChar F (-ℓ) *
        quadraticChar F ((b ^ 2 - t * ℓ) / ℓ) =
        quadraticChar F ((-1) ^ k * (b ^ 2 - t * ℓ)) := by
      rw [← map_mul, ← map_mul]; congr 1; field_simp; ring
    exact_mod_cast h
  refine spherePlaneCount_eq_of_mul_card_sq_eq ?_
  rw [spherePlaneCount_sqNorm_ne_zero_master hF he hsq t b, show k + k + 1 = 2 * k + 1 by omega,
    sum_erase_zero_quadraticChar_pow_odd hF he k, show (k + k) / 2 = k by omega]
  change (Fintype.card F : ℂ) ^ (k + k) +
    e.quadGaussSum 1 ^ (2 * k + 1) * (quadraticChar F (-ℓ) : ℂ) *
      ((quadraticChar F ((b ^ 2 - t * ℓ) / ℓ) : ℂ) * e.quadGaussSum 1) = _
  push_cast
  linear_combination
    ((quadraticChar F (-ℓ) : ℂ) * (quadraticChar F ((b ^ 2 - t * ℓ) / ℓ) : ℂ)) *
      addChar_quadGaussSum_one_pow_odd_mul_self hF he k +
    (Fintype.card F : ℂ) ^ (k + 1) * hχC -
    card_pow_mul_sq_eq (F := F) (a := k + k - 2) (b := k + k) (by omega) -
    (quadraticChar F ((-1) ^ k * (b ^ 2 - t * ℓ)) : ℂ) *
      card_pow_mul_sq_eq (F := F) (a := (k + k - 2) / 2) (b := k + 1) (by omega)

/-- Exact sphere--hyperplane count for even dimension $d \ge 2$, non-isotropic normal $m$, and
vanishing discriminant $b^2 - t (m \cdot m) = 0$: $N(m, t, b) = |F|^{d - 2}$. -/
theorem spherePlaneCount_even_of_sqNorm_ne_zero_of_disc_eq_zero (hF : ringChar F ≠ 2) {d : ℕ}
    (hd : 2 ≤ d) (heven : Even d) {m : Fin d → F} (hsq : quadNormSq m ≠ 0) {t b : F}
    (hdisc : b ^ 2 - t * quadNormSq m = 0) :
    (spherePlaneCount F m t b : ℤ) = (Fintype.card F : ℤ) ^ (d - 2) := by
  rw [spherePlaneCount_even_of_sqNorm_ne_zero hF hd heven hsq t b, hdisc, mul_zero,
    quadraticChar_zero, mul_zero, add_zero]

private lemma spherePlaneCount_odd_of_sqNorm_ne_zero (hF : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d)
    (hodd : Odd d) {m : Fin d → F} (hsq : quadNormSq m ≠ 0) (t b : F) :
    (spherePlaneCount F m t b : ℤ) =
      (Fintype.card F : ℤ) ^ (d - 2) +
        (Fintype.card F : ℤ) ^ ((d - 3) / 2) *
          (if b ^ 2 - t * quadNormSq m = 0 then (Fintype.card F : ℤ) - 1 else -1) *
          quadraticChar F ((-1) ^ ((d - 1) / 2) * quadNormSq m) := by
  obtain ⟨e, he⟩ := exists_primitive_addChar_complex (F := F)
  obtain ⟨k, rfl⟩ := hodd
  have hite : (if (b ^ 2 - t * quadNormSq m) / quadNormSq m = 0 then (Fintype.card F : ℤ) - 1
        else -1) =
      (if b ^ 2 - t * quadNormSq m = 0 then (Fintype.card F : ℤ) - 1 else -1) := by
    simp only [div_eq_zero_iff, hsq, or_false]
  refine spherePlaneCount_eq_of_mul_card_sq_eq ?_
  rw [spherePlaneCount_sqNorm_ne_zero_master hF he hsq t b,
    show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
    sum_erase_zero_quadraticChar_pow_two_mul he (k + 1), hite,
    addChar_quadGaussSum_one_pow_two_mul hF he (k + 1), show (2 * k + 1 - 1) / 2 = k by omega]
  set ν : ℤ := if b ^ 2 - t * quadNormSq m = 0 then (Fintype.card F : ℤ) - 1 else -1
  push_cast
  linear_combination
    ((Fintype.card F : ℂ) ^ (k + 1) * (ν : ℂ)) *
      quadraticChar_neg_one_pow_succ_mul_neg k (quadNormSq m)
    - card_pow_mul_sq_eq (F := F) (a := 2 * k - 1) (b := 2 * k + 1) (by omega)
    - ((ν : ℂ) * (quadraticChar F ((-1) ^ k * quadNormSq m) : ℂ)) *
        card_pow_mul_sq_eq (F := F) (a := (2 * k - 2) / 2) (b := k + 1) (by omega)

/-- Exact sphere--hyperplane count for odd dimension $d \ge 3$, non-isotropic normal $m$, and
vanishing discriminant $b^2 - t (m \cdot m) = 0$. -/
theorem spherePlaneCount_odd_of_sqNorm_ne_zero_of_disc_eq_zero (hF : ringChar F ≠ 2) {d : ℕ}
    (hd : 2 ≤ d) (hodd : Odd d) {m : Fin d → F} (hsq : quadNormSq m ≠ 0) {t b : F}
    (hdisc : b ^ 2 - t * quadNormSq m = 0) :
    (spherePlaneCount F m t b : ℤ) =
      (Fintype.card F : ℤ) ^ (d - 2) +
        (Fintype.card F : ℤ) ^ ((d - 3) / 2) * ((Fintype.card F : ℤ) - 1) *
          quadraticChar F ((-1) ^ ((d - 1) / 2) * quadNormSq m) := by
  rw [spherePlaneCount_odd_of_sqNorm_ne_zero hF hd hodd hsq t b]; simp only [hdisc, ↓reduceIte]

/-- Exact sphere--hyperplane count for odd dimension $d \ge 3$, non-isotropic normal $m$, and
nonzero discriminant $b^2 - t (m \cdot m) \ne 0$. -/
theorem spherePlaneCount_odd_of_sqNorm_ne_zero_of_disc_ne_zero (hF : ringChar F ≠ 2) {d : ℕ}
    (hd : 2 ≤ d) (hodd : Odd d) {m : Fin d → F} (hsq : quadNormSq m ≠ 0) {t b : F}
    (hdisc : b ^ 2 - t * quadNormSq m ≠ 0) :
    (spherePlaneCount F m t b : ℤ) =
      (Fintype.card F : ℤ) ^ (d - 2) -
        (Fintype.card F : ℤ) ^ ((d - 3) / 2) *
          quadraticChar F ((-1) ^ ((d - 1) / 2) * quadNormSq m) := by
  rw [spherePlaneCount_odd_of_sqNorm_ne_zero hF hd hodd hsq t b]
  simp only [hdisc, ↓reduceIte]; ring

/-- Exact sphere--hyperplane count for an isotropic nonzero normal $m$ ($m \cdot m = 0$) and
nonzero offset $b \ne 0$: $N(m, t, b) = |F|^{d - 2}$. -/
theorem spherePlaneCount_of_sqNorm_eq_zero_of_ne_zero (hF : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d)
    {m : Fin d → F} (hm : m ≠ 0) (hsq : quadNormSq m = 0) (t : F) {b : F} (hb : b ≠ 0) :
    (spherePlaneCount F m t b : ℤ) = (Fintype.card F : ℤ) ^ (d - 2) := by
  obtain ⟨e, he⟩ := exists_primitive_addChar_complex (F := F)
  refine spherePlaneCount_eq_of_mul_card_sq_eq ?_
  rw [spherePlaneCount_mul_card_sq_eq hF he hm t b, hsq]
  have hinner : ∀ s : F, ∑ r : F, e (-(0 / (4 * s)) * r ^ 2 + (-b) * r) = 0 := fun s ↦ by
    simp only [zero_div, neg_zero, zero_mul, zero_add]
    rw [sum_addChar_mul_eq_ite he]; simp [neg_ne_zero.mpr hb]
  simp only [hinner, mul_zero, Finset.sum_const_zero, add_zero]
  push_cast; exact (card_pow_mul_sq_eq (F := F) (by omega)).symm

/-- Exact sphere--hyperplane count for even dimension $d \ge 2$, isotropic nonzero normal $m$
($m \cdot m = 0$), and $b = 0$. -/
theorem spherePlaneCount_even_of_sqNorm_eq_zero (hF : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d)
    (heven : Even d) {m : Fin d → F} (hm : m ≠ 0) (hsq : quadNormSq m = 0) (t : F) :
    (spherePlaneCount F m t 0 : ℤ) =
      (Fintype.card F : ℤ) ^ (d - 2) +
        (if t = 0 then (Fintype.card F : ℤ) - 1 else -1) *
          (Fintype.card F : ℤ) ^ ((d - 2) / 2) * quadraticChar F ((-1) ^ (d / 2)) := by
  obtain ⟨e, he⟩ := exists_primitive_addChar_complex (F := F)
  obtain ⟨k, rfl⟩ := heven
  have hite : (if (-t : F) = 0 then (Fintype.card F : ℤ) - 1 else -1) =
      (if t = 0 then (Fintype.card F : ℤ) - 1 else -1) := by simp only [neg_eq_zero]
  refine spherePlaneCount_eq_of_mul_card_sq_eq ?_
  rw [spherePlaneCount_sqNorm_eq_zero_zero_master hF he hm hsq t, show k + k = 2 * k by omega,
    sum_erase_zero_quadraticChar_pow_two_mul he k, hite,
    addChar_quadGaussSum_one_pow_two_mul hF he k, show (2 * k) / 2 = k by omega]
  set ν : ℤ := if t = 0 then (Fintype.card F : ℤ) - 1 else -1
  have hpow2 : (Fintype.card F : ℂ) ^ ((2 * k - 2) / 2) * (Fintype.card F : ℂ) ^ 2 =
      (Fintype.card F : ℂ) ^ k * (Fintype.card F : ℂ) := by
    rw [card_pow_mul_sq_eq (F := F) (b := k + 1) (by omega), pow_succ]
  push_cast
  linear_combination -card_pow_mul_sq_eq (F := F) (a := 2 * k - 2) (b := 2 * k) (by omega) -
    ((ν : ℂ) * (quadraticChar F ((-1) ^ k) : ℂ)) * hpow2

/-- Exact sphere--hyperplane count for odd dimension $d \ge 3$, isotropic nonzero normal $m$
($m \cdot m = 0$), and $b = 0$:
$N(m, t, 0) = |F|^{d - 2} + |F|^{(d - 1)/2} \eta((-1)^{(d - 1)/2} t)$. -/
theorem spherePlaneCount_odd_of_sqNorm_eq_zero (hF : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d)
    (hodd : Odd d) {m : Fin d → F} (hm : m ≠ 0) (hsq : quadNormSq m = 0) (t : F) :
    (spherePlaneCount F m t 0 : ℤ) =
      (Fintype.card F : ℤ) ^ (d - 2) +
        (Fintype.card F : ℤ) ^ ((d - 1) / 2) *
          quadraticChar F ((-1) ^ ((d - 1) / 2) * t) := by
  obtain ⟨e, he⟩ := exists_primitive_addChar_complex (F := F)
  obtain ⟨k, rfl⟩ := hodd
  have hpow2 : (Fintype.card F : ℂ) ^ k * (Fintype.card F : ℂ) ^ 2 =
      (Fintype.card F : ℂ) ^ (k + 1) * (Fintype.card F : ℂ) := by rw [← pow_add, ← pow_succ]
  refine spherePlaneCount_eq_of_mul_card_sq_eq ?_
  rw [spherePlaneCount_sqNorm_eq_zero_zero_master hF he hm hsq t,
    sum_erase_zero_quadraticChar_pow_odd hF he k, show (2 * k + 1 - 1) / 2 = k by omega]
  push_cast
  linear_combination
    ((Fintype.card F : ℂ) * (quadraticChar F (-t) : ℂ)) *
      addChar_quadGaussSum_one_pow_odd_mul_self hF he k +
    ((Fintype.card F : ℂ) ^ (k + 1) * (Fintype.card F : ℂ)) *
      quadraticChar_neg_one_pow_succ_mul_neg k t -
    card_pow_mul_sq_eq (F := F) (a := 2 * k - 1) (b := 2 * k + 1) (by omega) -
    (quadraticChar F ((-1) ^ k * t) : ℂ) * hpow2

end SpherePlaneCount

/-! ### 4. Two-Sphere Intersection Counts and Sharp Bounds -/

section SphereInterDef

/-- The intersection $\{x \in S_t : \|x - m\|^2 = j\}$ of the centered sphere $S_t$ with the
translated sphere $m + S_j$. -/
@[expose] def sphereInterFinset (F : Type*) [CommRing F] [Fintype F] [DecidableEq F] {d : ℕ}
    (m : Fin d → F) (t j : F) : Finset (Fin d → F) :=
  (sphere d t).filter fun x ↦ quadNormSq (x - m) = j

theorem sphereInterFinset_def (F : Type*) [CommRing F] [Fintype F] [DecidableEq F] {d : ℕ}
    (m : Fin d → F) (t j : F) :
    sphereInterFinset F m t j = (sphere d t).filter (fun x ↦ quadNormSq (x - m) = j) := rfl

@[grind =] theorem mem_sphereInterFinset_iff {F : Type*} [CommRing F] [Fintype F]
    [DecidableEq F] {d : ℕ} {m : Fin d → F} {t j : F} {x : Fin d → F} :
    x ∈ sphereInterFinset F m t j ↔ quadNormSq x = t ∧ quadNormSq (x - m) = j := by
  simp [sphereInterFinset]

end SphereInterDef

section SphereInterBounds

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Reduction of a two-sphere intersection count to a sphere--hyperplane count over any finite
field of odd characteristic: if $\|m\|^2 = \ell$, then
$|S_t \cap (m + S_j)| = N(m, t, (t + \ell - j) / 2)$. -/
theorem card_sphereInterFinset_eq_spherePlaneCount (hF : ringChar F ≠ 2) {d : ℕ}
    {m : Fin d → F} {t j ℓ : F} (hℓ : quadNormSq m = ℓ) :
    (sphereInterFinset F m t j).card = spherePlaneCount F m t ((t + ℓ - j) / 2) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  rw [spherePlaneCount_def]; congr 1; ext x
  simp only [mem_sphereInterFinset_iff, mem_spherePlaneFinset_iff]
  constructor
  · rintro ⟨hx, hxm⟩
    refine ⟨hx, (eq_div_iff h2).mpr ?_⟩
    rw [quadNormSq_sub, hx, hℓ, dotProduct_comm x m] at hxm; linear_combination -hxm
  · rintro ⟨hx, hmx⟩
    refine ⟨hx, ?_⟩
    rw [quadNormSq_sub, hx, hℓ, dotProduct_comm x m, hmx]; field_simp; ring

private lemma card_sphereInter_same_eq_spherePlaneCount (hF : ringChar F ≠ 2) {d : ℕ}
    (m : Fin d → F) (t : F) :
    (sphereInterFinset F m t t).card = spherePlaneCount F m t (quadNormSq m / 2) := by
  rw [card_sphereInterFinset_eq_spherePlaneCount hF rfl]; simp

private lemma card_sphereInter_same_dim_two_of_ne_zero (hF : ringChar F ≠ 2) {m : Fin 2 → F}
    {t ℓ : F} (hℓ : quadNormSq m = ℓ) (hℓ0 : ℓ ≠ 0) :
    ((sphereInterFinset F m t t).card : ℤ) = 1 + quadraticChar F (t * ℓ - ℓ ^ 2 / 4) := by
  rw [card_sphereInter_same_eq_spherePlaneCount hF m t,
    spherePlaneCount_even_of_sqNorm_ne_zero hF le_rfl ⟨1, rfl⟩ (hℓ.symm ▸ hℓ0), hℓ,
    show (-1 : F) ^ (2 / 2) * ((ℓ / 2) ^ 2 - t * ℓ) = t * ℓ - ℓ ^ 2 / 4 by
      rw [disc_same_eq hF t ℓ]; norm_num]
  simp only [Nat.sub_self, Nat.zero_div, pow_zero, one_mul]

private lemma quadraticChar_neg_one_of_isotropic_dim_two {m : Fin 2 → F} (hm : m ≠ 0)
    (hsq : quadNormSq m = 0) : quadraticChar F (-1) = 1 := by
  have hsum : m 0 ^ 2 + m 1 ^ 2 = 0 := by simpa [quadNormSq, Fin.sum_univ_two] using hsq
  have hm1 : m 1 ≠ 0 := by
    intro h1; rw [h1, zero_pow two_ne_zero, add_zero, sq_eq_zero_iff] at hsum
    exact hm (by ext i; fin_cases i <;> assumption)
  exact (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
    ⟨m 0 / m 1, by field_simp; linear_combination -hsum⟩

private lemma add_mul_char_le_two_mul_card_pow {a b : ℕ} (hab : a ≤ b) (c : F) :
    (Fintype.card F : ℤ) ^ b + (Fintype.card F : ℤ) ^ a * quadraticChar F c ≤
      2 * (Fintype.card F : ℤ) ^ b ∧
    (Fintype.card F : ℤ) ^ b - (Fintype.card F : ℤ) ^ a * quadraticChar F c ≤
      2 * (Fintype.card F : ℤ) ^ b := by
  have hq : (1 : ℤ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  have hpow := pow_le_pow_right₀ hq hab
  have hη := abs_le.mp (abs_quadraticChar_le_one c)
  have hnonneg : (0 : ℤ) ≤ (Fintype.card F : ℤ) ^ a := pow_nonneg (by omega) a
  exact ⟨by nlinarith, by nlinarith⟩

private lemma card_pow_le_two_mul_add_mul_char (hF : ringChar F ≠ 2) {a b : ℕ} (hab : a + 1 ≤ b)
    (c : F) :
    (Fintype.card F : ℤ) ^ b ≤
      2 * ((Fintype.card F : ℤ) ^ b + (Fintype.card F : ℤ) ^ a * quadraticChar F c) ∧
    (Fintype.card F : ℤ) ^ b ≤
      2 * ((Fintype.card F : ℤ) ^ b - (Fintype.card F : ℤ) ^ a * quadraticChar F c) := by
  have hpow := three_mul_card_pow_le hF hab
  have hη := abs_le.mp (abs_quadraticChar_le_one c)
  have hnonneg : (0 : ℤ) ≤ (Fintype.card F : ℤ) ^ a := pow_nonneg (Nat.cast_nonneg _) a
  exact ⟨by nlinarith, by nlinarith⟩

/-- Uniform upper bound $|S_t \cap (m + S_t)| \le 2 |F|^{d - 2}$ for every dimension $d \ge 2$,
nonzero radius $t \in F$, and nonzero shift $m \in F^d$ over a finite field of odd
characteristic. -/
theorem card_sphereInter_same_le (hF : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d)
    {m : Fin d → F} (hm : m ≠ 0) {t : F} (ht : t ≠ 0) :
    (sphereInterFinset F m t t).card ≤ 2 * Fintype.card F ^ (d - 2) := by
  suffices h : ((sphereInterFinset F m t t).card : ℤ) ≤ 2 * (Fintype.card F : ℤ) ^ (d - 2) by
    exact_mod_cast h
  rw [card_sphereInter_same_eq_spherePlaneCount hF m t]
  by_cases hsq : quadNormSq m = 0
  · rw [hsq, zero_div]
    rcases Nat.even_or_odd d with heven | hodd
    · rw [spherePlaneCount_even_of_sqNorm_eq_zero hF hd heven hm hsq t]
      simp only [ht, ↓reduceIte]
      linarith [(add_mul_char_le_two_mul_card_pow (F := F) (Nat.div_le_self (d - 2) 2)
        ((-1 : F) ^ (d / 2))).2]
    · rw [spherePlaneCount_odd_of_sqNorm_eq_zero hF hd hodd hm hsq t]
      exact (add_mul_char_le_two_mul_card_pow (F := F)
        (show (d - 1) / 2 ≤ d - 2 by rcases hodd with ⟨k, rfl⟩; omega) _).1
  · rcases Nat.even_or_odd d with heven | hodd
    · rw [spherePlaneCount_even_of_sqNorm_ne_zero hF hd heven hsq]
      exact (add_mul_char_le_two_mul_card_pow (F := F) (Nat.div_le_self (d - 2) 2) _).1
    · by_cases hdisc : (quadNormSq m / 2) ^ 2 - t * quadNormSq m = 0
      · rw [spherePlaneCount_odd_of_sqNorm_ne_zero_of_disc_eq_zero hF hd hodd hsq hdisc]
        have hq : (1 : ℤ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
        have hpow : (Fintype.card F : ℤ) ^ ((d - 3) / 2) * (Fintype.card F : ℤ) ≤
            (Fintype.card F : ℤ) ^ (d - 2) := by
          rw [← pow_succ]; exact pow_le_pow_right₀ hq (by rcases hodd with ⟨k, rfl⟩; omega)
        have hpos : 0 ≤ (Fintype.card F : ℤ) ^ ((d - 3) / 2) * ((Fintype.card F : ℤ) - 1) :=
          mul_nonneg (pow_nonneg (by omega) _) (by omega)
        nlinarith [(abs_le.mp (abs_quadraticChar_le_one ((-1 : F) ^ ((d - 1) / 2) *
            quadNormSq m))).2,
          pow_nonneg (show (0 : ℤ) ≤ Fintype.card F by omega) ((d - 3) / 2)]
      · rw [spherePlaneCount_odd_of_sqNorm_ne_zero_of_disc_ne_zero hF hd hodd hsq hdisc]
        exact (add_mul_char_le_two_mul_card_pow (F := F) (by omega) _).2

/-- Real-valued form of `card_sphereInter_same_le`:
$|S_t \cap (m + S_t)| \le 2 |F|^{d - 2}$. -/
theorem card_sphereInter_same_le_real (hF : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d)
    {m : Fin d → F} (hm : m ≠ 0) {t : F} (ht : t ≠ 0) :
    ((sphereInterFinset F m t t).card : ℝ) ≤ 2 * (Fintype.card F : ℝ) ^ (d - 2) := by
  exact_mod_cast card_sphereInter_same_le hF hd hm ht

/-- In dimension $2$, two circles $S_t$ and $m + S_t$ intersect in exactly $2$ points whenever
$\ell = \|m\|^2 \ne 0$ and $t \ell - \ell^2 / 4$ is a nonzero square. -/
theorem card_sphereInter_same_eq_two_of_dim_two (hF : ringChar F ≠ 2) {m : Fin 2 → F}
    {t ℓ : F} (hℓ : quadNormSq m = ℓ) (hℓ0 : ℓ ≠ 0)
    (hη : quadraticChar F (t * ℓ - ℓ ^ 2 / 4) = 1) :
    (sphereInterFinset F m t t).card = 2 := by
  have h := card_sphereInter_same_dim_two_of_ne_zero hF hℓ hℓ0 (t := t); rw [hη] at h; omega

/-- In dimension $2$, if $m \in S_t$ with $t \ne 0$ and $3$ is a nonzero square in $F$, then
$|S_t \cap (m + S_t)| = 2$. -/
theorem card_sphereInter_same_eq_two_of_mem_sphere_dim_two (hF : ringChar F ≠ 2)
    {m : Fin 2 → F} {t : F} (ht : t ≠ 0) (hm : m ∈ sphere 2 t)
    (h3 : quadraticChar F 3 = 1) : (sphereInterFinset F m t t).card = 2 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := four_ne_zero hF
  have hη : quadraticChar F (t * t - t ^ 2 / 4) = 1 := by
    rw [show t * t - t ^ 2 / 4 = 3 * (t / 2) ^ 2 by field_simp; ring, map_mul, h3, one_mul,
      quadraticChar_sq_one' (div_ne_zero ht h2)]
  exact card_sphereInter_same_eq_two_of_dim_two hF (mem_sphere_iff.mp hm) ht hη

/-- In dimension $2$, two circles $S_t$ and $m + S_t$ are disjoint whenever $\ell = \|m\|^2 \ne 0$
and $t \ell - \ell^2 / 4$ is a nonsquare. -/
theorem card_sphereInter_same_eq_zero_of_dim_two_nonsquare (hF : ringChar F ≠ 2)
    {m : Fin 2 → F} {t ℓ : F} (hℓ : quadNormSq m = ℓ) (hℓ0 : ℓ ≠ 0)
    (hη : quadraticChar F (t * ℓ - ℓ ^ 2 / 4) = -1) :
    (sphereInterFinset F m t t).card = 0 := by
  have h := card_sphereInter_same_dim_two_of_ne_zero hF hℓ hℓ0 (t := t); rw [hη] at h; omega

/-- In dimension $2$, a circle $S_t$ ($t \ne 0$) and its translate $m + S_t$ by a nonzero
isotropic vector $m$ are disjoint. -/
theorem card_sphereInter_same_eq_zero_of_dim_two_isotropic (hF : ringChar F ≠ 2)
    {m : Fin 2 → F} (hm : m ≠ 0) (hsq : quadNormSq m = 0) {t : F} (ht : t ≠ 0) :
    (sphereInterFinset F m t t).card = 0 := by
  suffices h : ((sphereInterFinset F m t t).card : ℤ) = 0 by exact_mod_cast h
  rw [card_sphereInter_same_eq_spherePlaneCount hF m t, hsq, zero_div,
    spherePlaneCount_even_of_sqNorm_eq_zero hF le_rfl ⟨1, rfl⟩ hm hsq t]
  simp only [ht, ↓reduceIte]
  norm_num [quadraticChar_neg_one_of_isotropic_dim_two hm hsq]

/-- In dimension $3$, a sphere $S_t$ and its translate $m + S_t$ by a nonzero isotropic vector $m$
are disjoint whenever $\eta(-t) = -1$. -/
theorem card_sphereInter_same_eq_zero_of_dim_three_isotropic (hF : ringChar F ≠ 2)
    {m : Fin 3 → F} (hm : m ≠ 0) (hsq : quadNormSq m = 0) {t : F}
    (hη : quadraticChar F (-t) = -1) : (sphereInterFinset F m t t).card = 0 := by
  suffices h : ((sphereInterFinset F m t t).card : ℤ) = 0 by exact_mod_cast h
  rw [card_sphereInter_same_eq_spherePlaneCount hF m t, hsq, zero_div,
    spherePlaneCount_odd_of_sqNorm_eq_zero hF (by omega) (by decide : Odd 3) hm hsq t,
    show (-1 : F) ^ ((3 - 1) / 2) * t = -t by norm_num, hη]
  norm_num

/-- Uniform lower bound $\frac{1}{2} |F|^{d - 2} \le |S_t \cap (m + S_t)|$ for every dimension
$d \ge 2$, nonzero radius $t \in F$, and nonzero shift $m \in F^d$ over a finite field of odd
characteristic outside the four exceptional low-dimensional configurations. -/
theorem card_sphereInter_same_ge_half (hF : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d)
    {m : Fin d → F} (hm : m ≠ 0) {t : F} (ht : t ≠ 0)
    (h2ns : ¬(d = 2 ∧ quadNormSq m ≠ 0 ∧
      quadraticChar F (t * quadNormSq m - quadNormSq m ^ 2 / 4) = -1))
    (h2iso : ¬(d = 2 ∧ quadNormSq m = 0))
    (h3iso : ¬(d = 3 ∧ quadNormSq m = 0 ∧ quadraticChar F (-t) = -1))
    (h3tan : ¬(d = 3 ∧ quadNormSq m = 4 * t ∧ quadraticChar F (-t) = -1)) :
    (1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (d - 2) ≤ (sphereInterFinset F m t t).card := by
  suffices h : (Fintype.card F : ℤ) ^ (d - 2) ≤ 2 * ((sphereInterFinset F m t t).card : ℤ) by
    have hR : (Fintype.card F : ℝ) ^ (d - 2) ≤ 2 * ((sphereInterFinset F m t t).card : ℝ) := by
      exact_mod_cast h
    linarith
  have hq3 : (3 : ℤ) ≤ Fintype.card F := by exact_mod_cast three_le_card_of_ringChar_ne_two hF
  rw [card_sphereInter_same_eq_spherePlaneCount hF m t]
  by_cases hsq : quadNormSq m = 0
  · rw [hsq, zero_div]
    rcases Nat.even_or_odd d with heven | hodd
    · have hd4 : 4 ≤ d := by
        rcases heven with ⟨k, rfl⟩; have : k ≠ 1 := fun hk ↦ h2iso ⟨by omega, hsq⟩; omega
      rw [spherePlaneCount_even_of_sqNorm_eq_zero hF hd heven hm hsq t]
      simp only [ht, ↓reduceIte]
      linarith [(card_pow_le_two_mul_add_mul_char hF (a := (d - 2) / 2) (b := d - 2) (by omega)
        ((-1 : F) ^ (d / 2))).2]
    · rw [spherePlaneCount_odd_of_sqNorm_eq_zero hF hd hodd hm hsq t]
      by_cases hd3 : d = 3
      · subst hd3
        have hη1 : quadraticChar F (-t) = 1 :=
          (quadraticChar_dichotomy (neg_ne_zero.mpr ht)).resolve_right fun hη ↦ h3iso ⟨rfl, hsq, hη⟩
        rw [show (-1 : F) ^ ((3 - 1) / 2) * t = -t by norm_num, hη1]; norm_num; omega
      · have hd5 : 5 ≤ d := by rcases hodd with ⟨k, rfl⟩; omega
        exact (card_pow_le_two_mul_add_mul_char hF (a := (d - 1) / 2) (b := d - 2) (by omega) _).1
  · rcases Nat.even_or_odd d with heven | hodd
    · by_cases hd2 : d = 2
      · subst hd2
        rw [← card_sphereInter_same_eq_spherePlaneCount hF m t,
          card_sphereInter_same_dim_two_of_ne_zero hF rfl hsq]
        have hηge : 0 ≤ quadraticChar F (t * quadNormSq m - quadNormSq m ^ 2 / 4) := by
          by_cases h0 : t * quadNormSq m - quadNormSq m ^ 2 / 4 = 0
          · simp [h0]
          · rw [(quadraticChar_dichotomy h0).resolve_right fun hη ↦ h2ns ⟨rfl, hsq, hη⟩]; norm_num
        simp only [Nat.sub_self, pow_zero]; linarith
      · rw [spherePlaneCount_even_of_sqNorm_ne_zero hF hd heven hsq]
        have hd4 : 4 ≤ d := by rcases heven with ⟨k, rfl⟩; omega
        exact (card_pow_le_two_mul_add_mul_char hF (a := (d - 2) / 2) (b := d - 2) (by omega) _).1
    · by_cases hdisc : (quadNormSq m / 2) ^ 2 - t * quadNormSq m = 0
      · rw [spherePlaneCount_odd_of_sqNorm_ne_zero_of_disc_eq_zero hF hd hodd hsq hdisc]
        have h4t : quadNormSq m = 4 * t := (disc_same_eq_zero_iff hF hsq).mp hdisc
        by_cases hd3 : d = 3
        · subst hd3
          have hη1 : quadraticChar F (-t) = 1 :=
            (quadraticChar_dichotomy (neg_ne_zero.mpr ht)).resolve_right fun hη ↦
              h3tan ⟨rfl, h4t, hη⟩
          rw [h4t, show (-1 : F) ^ ((3 - 1) / 2) * (4 * t) = (-t) * 2 ^ 2 by norm_num; ring,
            map_mul, hη1, one_mul, quadraticChar_sq_one' (Ring.two_ne_zero hF)]; norm_num; omega
        · have hd5 : 5 ≤ d := by rcases hodd with ⟨k, rfl⟩; omega
          have hpos : 0 ≤ (Fintype.card F : ℤ) ^ ((d - 3) / 2) * ((Fintype.card F : ℤ) - 1) :=
            mul_nonneg (pow_nonneg (by omega) _) (by omega)
          have hpow := three_mul_card_pow_le hF (a := (d - 3) / 2 + 1) (b := d - 2)
            (by rcases hodd with ⟨k, rfl⟩; omega)
          rw [pow_succ] at hpow
          nlinarith [(abs_le.mp (abs_quadraticChar_le_one ((-1 : F) ^ ((d - 1) / 2) *
              quadNormSq m))).1,
            pow_nonneg (show (0 : ℤ) ≤ Fintype.card F by omega) ((d - 3) / 2)]
      · rw [spherePlaneCount_odd_of_sqNorm_ne_zero_of_disc_ne_zero hF hd hodd hsq hdisc]
        have hd3 : 3 ≤ d := by rcases hodd with ⟨k, rfl⟩; omega
        exact (card_pow_le_two_mul_add_mul_char hF (a := (d - 3) / 2) (b := d - 2) (by omega) _).2

/-- Uniform lower bound $\frac{1}{2} |F|^{d - 2} \le |S_t \cap (m + S_t)|$ when the shift $m$
itself lies on $S_t$, under the exact low-dimensional side conditions for $d = 2$ and $d = 3$. -/
theorem card_sphereInter_same_of_mem_sphere_ge_half (hF : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d)
    {m : Fin d → F} {t : F} (ht : t ≠ 0) (hm : m ∈ sphere d t)
    (hd2 : d = 2 → quadraticChar F 3 = 1)
    (hd3 : d = 3 → ringChar F ≠ 3 ∨ quadraticChar F (-t) ≠ -1) :
    (1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (d - 2) ≤ (sphereInterFinset F m t t).card := by
  have hsq : quadNormSq m = t := mem_sphere_iff.mp hm
  have hm0 : m ≠ 0 := fun h0 ↦ ht (by rw [← hsq, h0, quadNormSq_zero])
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := four_ne_zero hF
  refine card_sphereInter_same_ge_half hF hd hm0 ht ?_ ?_ ?_ ?_
  · rintro ⟨rfl, _, hη⟩
    rw [hsq, show t * t - t ^ 2 / 4 = 3 * (t / 2) ^ 2 by field_simp; ring, map_mul, hd2 rfl,
      one_mul, quadraticChar_sq_one' (div_ne_zero ht h2)] at hη
    norm_num at hη
  · rintro ⟨_, h0⟩; exact ht (hsq.symm.trans h0)
  · rintro ⟨_, h0, _⟩; exact ht (hsq.symm.trans h0)
  · rintro ⟨rfl, h4t, hη⟩
    have h3zero : (3 : F) = 0 :=
      (mul_eq_zero.mp (show (3 : F) * t = 0 by linear_combination hsq - h4t)).resolve_right ht
    have hchar3 : ringChar F = 3 :=
      (Nat.prime_dvd_prime_iff_eq (CharP.char_is_prime F (ringChar F)) Nat.prime_three).mp
        ((ringChar.spec F 3).mp (by exact_mod_cast h3zero))
    exact (hd3 rfl).elim (fun hne3 ↦ hne3 hchar3) (fun hneη ↦ hneη hη)

end SphereInterBounds

/-! ### 5. Concrete Non-Vacuity and Sharpness Examples -/

section Witnesses

-- Over $\mathbb{F}_3^3$, the isotropic hyperplane $x_1 + x_2 + x_3 = 0$ is disjoint from the
-- unit sphere $S_1$, witnessing the plus sign in `spherePlaneCount_odd_of_sqNorm_eq_zero`.
example : spherePlaneCount (ZMod 3) (![1, 1, 1] : Fin 3 → ZMod 3) 1 0 = 0 := by decide

-- Over $\mathbb{F}_3^3$, the isotropic hyperplane $x_1 + x_2 + x_3 = 0$ meets the sphere $S_2$ in
-- $6$ points, witnessing the plus sign in `spherePlaneCount_odd_of_sqNorm_eq_zero`.
example : spherePlaneCount (ZMod 3) (![1, 1, 1] : Fin 3 → ZMod 3) 2 0 = 6 := by decide

-- Over $\mathbb{F}_5^2$, the unit circle $S_1$ has cardinality $5 - \eta(-1) = 4$.
example : (sphere 2 (1 : ZMod 5)).card = 4 := by
  have h5 : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hm1 : (-1 : ZMod 5) ≠ 0 := by decide
  have hsq : IsSquare (-1 : ZMod 5) := ⟨2, by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := card_sphere_two h5 (t := (1 : ZMod 5)) one_ne_zero
  rw [ZMod.card, (quadraticChar_one_iff_isSquare hm1).mpr hsq] at h
  norm_num at h; exact_mod_cast h

-- Over $\mathbb{F}_7^3$, the sphere $S_1$ and its translate $(2, 0, 0) + S_1$ meet in a single
-- point, witnessing the tangent exception $d = 3$, $\|m\|^2 = 4 t$, $\eta(-t) = -1$ in
-- `card_sphereInter_same_ge_half`.
example : (sphereInterFinset (ZMod 7) (![2, 0, 0] : Fin 3 → ZMod 7) 1 1).card = 1 := by
  have h7 : ringChar (ZMod 7) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hsq : quadNormSq (![2, 0, 0] : Fin 3 → ZMod 7) = 4 := by decide
  have h40 : (4 : ZMod 7) ≠ 0 := by decide
  have hval : (-1 : ZMod 7) ^ ((3 - 1) / 2) * 4 = 3 := by decide
  have hnsq : ¬IsSquare (3 : ZMod 7) := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hdisc0 : (((1 : ZMod 7) + 4 - 1) / 2) ^ 2 - 1 * 4 = 0 := by
    rw [add_sub_cancel_left]; exact (disc_same_eq_zero_iff h7 h40).mpr (by ring)
  suffices h : ((sphereInterFinset (ZMod 7) (![2, 0, 0] : Fin 3 → ZMod 7) 1 1).card : ℤ) = 1 by
    exact_mod_cast h
  rw [card_sphereInterFinset_eq_spherePlaneCount h7 hsq,
    spherePlaneCount_odd_of_sqNorm_ne_zero_of_disc_eq_zero h7 (by omega) (by decide : Odd 3)
      (hsq.symm ▸ h40) (by rw [hsq]; exact hdisc0), hsq, ZMod.card, hval,
    quadraticChar_neg_one_iff_not_isSquare.mpr hnsq]
  norm_num

-- Over $\mathbb{F}_{13}^2$, the unit circle $S_1$ and its translate $(1, 0) + S_1$ meet in
-- exactly $2$ points, witnessing `card_sphereInter_same_eq_two_of_mem_sphere_dim_two`.
example : (sphereInterFinset (ZMod 13) (![1, 0] : Fin 2 → ZMod 13) 1 1).card = 2 := by
  have h13 : ringChar (ZMod 13) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hm : (![1, 0] : Fin 2 → ZMod 13) ∈ sphere 2 (1 : ZMod 13) := by rw [mem_sphere_iff]; decide
  have h30 : (3 : ZMod 13) ≠ 0 := by decide
  have h3sq : IsSquare (3 : ZMod 13) := ⟨4, by decide⟩
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact card_sphereInter_same_eq_two_of_mem_sphere_dim_two h13 one_ne_zero hm
    ((quadraticChar_one_iff_isSquare h30).mpr h3sq)

end Witnesses

end PaperLib.FiniteFieldSphere
