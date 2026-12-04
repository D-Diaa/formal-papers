module

public import PaperLib.Combinatorics.AssociationScheme.NonbinaryTerwilliger
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Block Diagonalization of the Nonbinary Terwilliger Algebra

Explicit block-diagonalization coefficients, positive semidefinite block matrices, and duality
sum-swap identities for the Terwilliger algebra of the nonbinary Hamming scheme $H(n, q)$,
following Gijswijt, Schrijver, and Tanaka (2006).

## Main declarations

* `AssociationScheme.terwilligerBeta`, `AssociationScheme.terwilligerAlphaInt`,
  `AssociationScheme.terwilligerAlpha`, `AssociationScheme.terwilligerAlpha_eq_rpow`.
* `AssociationScheme.terwilligerBlock`, `AssociationScheme.terwilligerBlockRat`,
  `AssociationScheme.terwilligerBlock_eq_diag_mul_rat`,
  `AssociationScheme.posSemidef_terwilligerBlock_iff_rat`.
* `AssociationScheme.posSemidef_terwilligerBlockRat_of_posSemidef`,
  `AssociationScheme.posSemidef_terwilligerBlock_of_posSemidef`.
* `AssociationScheme.sum_trace_terwilligerBlock_eq`,
  `AssociationScheme.sum_trace_terwilligerBlockRat_eq`.
* `AssociationScheme.terwilligerAlphaInt_three_two`,
  `AssociationScheme.exists_posSemidef_terwilligerBlock_witness`.

## References

* D. Gijswijt, A. Schrijver, and H. Tanaka, *New upper bounds for nonbinary codes based on the
  Terwilliger algebra and semidefinite programming*, J. Combin. Theory Ser. A **113** (2006),
  no. 8, 1719–1731.
-/

@[expose] public section

open scoped Matrix

namespace AssociationScheme

/-! ### Section 1: Block-Diagonalization Coefficients and Block Matrices -/

/-- Alternating binomial coefficient $\beta_{i,j,k}^{m,t}$ in the block-diagonalization of the
nonbinary Terwilliger algebra (Gijswijt–Schrijver–Tanaka 2006). -/
def terwilligerBeta (m t i j k : ℕ) : ℤ :=
  if 2 * k ≤ m then
    ∑ u ∈ Finset.range (m + 1),
      if t ≤ u ∧ u ≤ i ∧ u ≤ j ∧ k + u ≤ m then
        (-1 : ℤ) ^ (u - t) * (u.choose t : ℤ) * ((m - 2 * k).choose (m - k - u) : ℤ) *
          ((m - k - u).choose (i - u) : ℤ) * ((m - k - u).choose (j - u) : ℤ)
      else 0
  else 0

lemma terwilligerBeta_def (m t i j k : ℕ) :
    terwilligerBeta m t i j k =
      if 2 * k ≤ m then
        ∑ u ∈ Finset.range (m + 1),
          if t ≤ u ∧ u ≤ i ∧ u ≤ j ∧ k + u ≤ m then
            (-1 : ℤ) ^ (u - t) * (u.choose t : ℤ) * ((m - 2 * k).choose (m - k - u) : ℤ) *
              ((m - k - u).choose (i - u) : ℤ) * ((m - k - u).choose (j - u) : ℤ)
          else 0
      else 0 := rfl

lemma terwilligerBeta_symm (m t i j k : ℕ) :
    terwilligerBeta m t i j k = terwilligerBeta m t j i k := by
  simp only [terwilligerBeta_def]; split_ifs
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hc : (t ≤ u ∧ u ≤ i ∧ u ≤ j ∧ k + u ≤ m) ↔ (t ≤ u ∧ u ≤ j ∧ u ≤ i ∧ k + u ≤ m) := by
      tauto
    simp only [hc]; split_ifs <;> ring
  · rfl

/-- Integer factor of the block-diagonalization coefficient $\alpha(i, j, t, p; a, k)$. -/
def terwilligerAlphaInt (q n i j t p a k : ℕ) : ℤ :=
  if a ≤ t ∧ a ≤ k ∧ a ≤ i ∧ a ≤ j ∧ 2 * k ≤ n + a then
    terwilligerBeta (n - a) (t - a) (i - a) (j - a) (k - a) *
      ∑ g ∈ Finset.range (p + 1),
        if g ≤ a ∧ p ≤ t - a + g then
          (-1 : ℤ) ^ (a - g) * (a.choose g : ℤ) * ((t - a).choose (p - g) : ℤ) *
            ((q : ℤ) - 2) ^ (t - a + g - p)
        else 0
  else 0

lemma terwilligerAlphaInt_def (q n i j t p a k : ℕ) :
    terwilligerAlphaInt q n i j t p a k =
      if a ≤ t ∧ a ≤ k ∧ a ≤ i ∧ a ≤ j ∧ 2 * k ≤ n + a then
        terwilligerBeta (n - a) (t - a) (i - a) (j - a) (k - a) *
          ∑ g ∈ Finset.range (p + 1),
            if g ≤ a ∧ p ≤ t - a + g then
              (-1 : ℤ) ^ (a - g) * (a.choose g : ℤ) * ((t - a).choose (p - g) : ℤ) *
                ((q : ℤ) - 2) ^ (t - a + g - p)
            else 0
      else 0 := rfl

lemma terwilligerAlphaInt_symm (q n i j t p a k : ℕ) :
    terwilligerAlphaInt q n i j t p a k = terwilligerAlphaInt q n j i t p a k := by
  simp only [terwilligerAlphaInt_def]
  have hc : (a ≤ t ∧ a ≤ k ∧ a ≤ i ∧ a ≤ j ∧ 2 * k ≤ n + a) ↔
      (a ≤ t ∧ a ≤ k ∧ a ≤ j ∧ a ≤ i ∧ 2 * k ≤ n + a) := by tauto
  simp only [hc]; split_ifs
  · rw [terwilligerBeta_symm]
  · rfl

/-- Real block-diagonalization coefficient $\alpha(i, j, t, p; a, k) =
\alpha_{\mathbb{Z}}(i, j, t, p; a, k) (q - 1)^{(i + j)/2 - t}$. -/
noncomputable def terwilligerAlpha (q n i j t p a k : ℕ) : ℝ :=
  (terwilligerAlphaInt q n i j t p a k : ℝ) * (Real.sqrt ((q : ℝ) - 1)) ^ (i + j) /
    (((q : ℝ) - 1) ^ t)

lemma terwilligerAlpha_def (q n i j t p a k : ℕ) :
    terwilligerAlpha q n i j t p a k =
      (terwilligerAlphaInt q n i j t p a k : ℝ) * (Real.sqrt ((q : ℝ) - 1)) ^ (i + j) /
        (((q : ℝ) - 1) ^ t) := rfl

lemma terwilligerAlpha_symm (q n i j t p a k : ℕ) :
    terwilligerAlpha q n i j t p a k = terwilligerAlpha q n j i t p a k := by
  rw [terwilligerAlpha_def, terwilligerAlpha_def, terwilligerAlphaInt_symm, add_comm i j]

/-- For $q \ge 2$, $\alpha(i, j, t, p; a, k)$ matches the real-power form. -/
theorem terwilligerAlpha_eq_rpow {q n i j t p a k : ℕ} (hq : 2 ≤ q) :
    terwilligerAlpha q n i j t p a k =
      (terwilligerAlphaInt q n i j t p a k : ℝ) *
        ((q : ℝ) - 1) ^ ((((i : ℝ) + (j : ℝ)) / 2) - (t : ℝ)) := by
  have hpos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  rw [terwilligerAlpha_def, mul_div_assoc, Real.rpow_sub hpos, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast (((q : ℝ) - 1) ^ (1 / (2 : ℝ))), ← Real.rpow_mul hpos.le,
    Real.rpow_natCast,
    show (1 / (2 : ℝ)) * ((i + j : ℕ) : ℝ) = ((i : ℝ) + (j : ℝ)) / 2 by push_cast; ring]

/-- The $(a, k)$-block matrix of the block-diagonalization of a Terwilliger algebra element. -/
noncomputable def terwilligerBlock (q n a k : ℕ) (x : ℕ → ℕ → ℕ → ℕ → ℝ) :
    Matrix (Fin (n + a - 2 * k + 1)) (Fin (n + a - 2 * k + 1)) ℝ :=
  Matrix.of fun r c ↦
    ∑ t ∈ Finset.range (min (k + r.1) (k + c.1) + 1), ∑ p ∈ Finset.range (t + 1),
      if (k + r.1) + (k + c.1) ≤ t + n then
        terwilligerAlpha q n (k + r.1) (k + c.1) t p a k * x (k + r.1) (k + c.1) t p
      else 0

lemma terwilligerBlock_def (q n a k : ℕ) (x : ℕ → ℕ → ℕ → ℕ → ℝ) :
    terwilligerBlock q n a k x = Matrix.of fun r c ↦
      ∑ t ∈ Finset.range (min (k + r.1) (k + c.1) + 1), ∑ p ∈ Finset.range (t + 1),
        if (k + r.1) + (k + c.1) ≤ t + n then
          terwilligerAlpha q n (k + r.1) (k + c.1) t p a k * x (k + r.1) (k + c.1) t p
        else 0 := rfl

@[simp] lemma terwilligerBlock_apply (q n a k : ℕ) (x : ℕ → ℕ → ℕ → ℕ → ℝ)
    (r c : Fin (n + a - 2 * k + 1)) :
    terwilligerBlock q n a k x r c =
      ∑ t ∈ Finset.range (min (k + r.1) (k + c.1) + 1), ∑ p ∈ Finset.range (t + 1),
        if (k + r.1) + (k + c.1) ≤ t + n then
          terwilligerAlpha q n (k + r.1) (k + c.1) t p a k * x (k + r.1) (k + c.1) t p
        else 0 := rfl

/-- The diagonally rescaled (rational-coefficient) $(a, k)$-block matrix. -/
noncomputable def terwilligerBlockRat (q n a k : ℕ) (x : ℕ → ℕ → ℕ → ℕ → ℝ) :
    Matrix (Fin (n + a - 2 * k + 1)) (Fin (n + a - 2 * k + 1)) ℝ :=
  Matrix.of fun r c ↦
    ∑ t ∈ Finset.range (min (k + r.1) (k + c.1) + 1), ∑ p ∈ Finset.range (t + 1),
      if (k + r.1) + (k + c.1) ≤ t + n then
        (terwilligerAlphaInt q n (k + r.1) (k + c.1) t p a k : ℝ) / (((q : ℝ) - 1) ^ t) *
          x (k + r.1) (k + c.1) t p
      else 0

lemma terwilligerBlockRat_def (q n a k : ℕ) (x : ℕ → ℕ → ℕ → ℕ → ℝ) :
    terwilligerBlockRat q n a k x = Matrix.of fun r c ↦
      ∑ t ∈ Finset.range (min (k + r.1) (k + c.1) + 1), ∑ p ∈ Finset.range (t + 1),
        if (k + r.1) + (k + c.1) ≤ t + n then
          (terwilligerAlphaInt q n (k + r.1) (k + c.1) t p a k : ℝ) / (((q : ℝ) - 1) ^ t) *
            x (k + r.1) (k + c.1) t p
        else 0 := rfl

@[simp] lemma terwilligerBlockRat_apply (q n a k : ℕ) (x : ℕ → ℕ → ℕ → ℕ → ℝ)
    (r c : Fin (n + a - 2 * k + 1)) :
    terwilligerBlockRat q n a k x r c =
      ∑ t ∈ Finset.range (min (k + r.1) (k + c.1) + 1), ∑ p ∈ Finset.range (t + 1),
        if (k + r.1) + (k + c.1) ≤ t + n then
          (terwilligerAlphaInt q n (k + r.1) (k + c.1) t p a k : ℝ) / (((q : ℝ) - 1) ^ t) *
            x (k + r.1) (k + c.1) t p
        else 0 := rfl

/-- Diagonal congruence relating `terwilligerBlock` and `terwilligerBlockRat`. -/
theorem terwilligerBlock_eq_diag_mul_rat (q n a k : ℕ) (x : ℕ → ℕ → ℕ → ℕ → ℝ) :
    terwilligerBlock q n a k x =
      Matrix.diagonal (fun r : Fin (n + a - 2 * k + 1) ↦ Real.sqrt ((q : ℝ) - 1) ^ (k + r.1)) *
        terwilligerBlockRat q n a k x *
        Matrix.diagonal
          (fun r : Fin (n + a - 2 * k + 1) ↦ Real.sqrt ((q : ℝ) - 1) ^ (k + r.1)) := by
  ext r c
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, terwilligerBlock_apply,
    terwilligerBlockRat_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs
  · rw [terwilligerAlpha_def, pow_add]; ring
  · ring

/-- For $q \ge 2$, `terwilligerBlock` and `terwilligerBlockRat` have the same positive
semidefiniteness. -/
theorem posSemidef_terwilligerBlock_iff_rat {q n a k : ℕ} (hq : 2 ≤ q)
    (x : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (terwilligerBlock q n a k x).PosSemidef ↔ (terwilligerBlockRat q n a k x).PosSemidef := by
  let d : Fin (n + a - 2 * k + 1) → ℝ := fun r ↦ Real.sqrt ((q : ℝ) - 1) ^ (k + r.1)
  have hpos : ∀ r, 0 < d r := fun r ↦ pow_pos (Real.sqrt_pos.mpr (by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith)) _
  let D := Matrix.diagonal d
  have hD_unit : IsUnit D :=
    ⟨⟨D, Matrix.diagonal (fun r ↦ (d r)⁻¹),
      by rw [Matrix.diagonal_mul_diagonal]; ext r c
         simp [Matrix.diagonal_apply, Matrix.one_apply, mul_inv_cancel₀ (hpos r).ne'],
      by rw [Matrix.diagonal_mul_diagonal]; ext r c
         simp [Matrix.diagonal_apply, Matrix.one_apply, inv_mul_cancel₀ (hpos r).ne']⟩, rfl⟩
  have hstar : star D = D := by
    ext r c; simp only [Matrix.star_apply, star_trivial, D, Matrix.diagonal_apply]
    by_cases h : r = c <;> simp [h, eq_comm]
  rw [terwilligerBlock_eq_diag_mul_rat]
  have hiff :=
    Matrix.IsUnit.posSemidef_star_right_conjugate_iff (x := terwilligerBlockRat q n a k x) hD_unit
  simpa only [D, d, hstar] using hiff

private lemma vandermonde_triple_sum {m2 r1 r2 d : ℕ} (hr1 : r1 ≤ m2) (hr2 : r2 ≤ m2)
    (hd1 : d ≤ r1) (hd2 : d ≤ r2) :
    ∑ v ∈ Finset.range (m2 + 1),
      (if d ≤ v ∧ v ≤ r1 ∧ v ≤ r2 ∧ r1 + r2 ≤ v + m2 then
        m2.choose v * (m2 - v).choose (r1 - v) * (m2 - r1).choose (r2 - v) * v.choose d
      else 0) =
    m2.choose d * (m2 - d).choose (r1 - d) * (m2 - d).choose (r2 - d) := by
  let f : ℕ → ℕ := fun w ↦ m2.choose d * (m2 - d).choose (r1 - d) *
    ((r1 - d).choose w * (m2 - r1).choose ((r2 - d) - w))
  have hterm : ∀ v ∈ Finset.range (m2 + 1),
      (if d ≤ v ∧ v ≤ r1 ∧ v ≤ r2 ∧ r1 + r2 ≤ v + m2 then
        m2.choose v * (m2 - v).choose (r1 - v) * (m2 - r1).choose (r2 - v) * v.choose d
      else 0) = if d ≤ v ∧ v ≤ r2 then f (v - d) else 0 := fun v _ ↦ by
    by_cases h1 : d ≤ v ∧ v ≤ r2
    · rw [ite_eq_left h1]
      by_cases h2 : v ≤ r1 ∧ r1 + r2 ≤ v + m2
      · rw [ite_eq_left ⟨h1.1, h2.1, h1.2, h2.2⟩]
        have hc1 := Nat.choose_mul (n := m2) h1.1
        have hc2 := Nat.choose_mul (n := m2 - d) (k := r1 - d) (s := v - d) (by omega)
        rw [show (m2 - d) - (v - d) = m2 - v by omega,
          show (r1 - d) - (v - d) = r1 - v by omega] at hc2
        dsimp only [f]; rw [show (r2 - d) - (v - d) = r2 - v by omega]
        calc _ = (m2.choose v * v.choose d) * (m2 - v).choose (r1 - v) *
                (m2 - r1).choose (r2 - v) := by ring
          _ = m2.choose d * ((m2 - d).choose (v - d) * (m2 - v).choose (r1 - v)) *
                (m2 - r1).choose (r2 - v) := by rw [hc1]; ring
          _ = m2.choose d * ((m2 - d).choose (r1 - d) * (r1 - d).choose (v - d)) *
                (m2 - r1).choose (r2 - v) := by rw [← hc2]
          _ = _ := by ring
      · rw [ite_eq_right (fun h ↦ h2 ⟨h.2.1, h.2.2.2⟩)]; dsimp only [f]
        rcases not_and_or.mp h2 with hgt | hgt
        · rw [Nat.choose_eq_zero_of_lt (n := r1 - d) (k := v - d) (by omega)]; ring
        · rw [Nat.choose_eq_zero_of_lt (n := m2 - r1) (k := (r2 - d) - (v - d)) (by omega)]; ring
    · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 ⟨h.1, h.2.2.1⟩)]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hre : ∑ v ∈ (Finset.range (m2 + 1)).filter (fun v ↦ d ≤ v ∧ v ≤ r2), f (v - d) =
      ∑ w ∈ Finset.range (r2 - d + 1), f w :=
    Finset.sum_nbij' (fun v ↦ v - d) (fun w ↦ d + w)
      (fun v hv ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hv ⊢; omega)
      (fun w hw ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hw ⊢; omega)
      (fun v hv ↦ by simp only [Finset.mem_filter] at hv; omega) (fun _ _ ↦ by omega)
      (fun _ _ ↦ rfl)
  rw [hre]; dsimp only [f]
  rw [← Finset.mul_sum, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ (r1 - d).choose a * (m2 - r1).choose b), ← Nat.add_choose_eq,
    show (r1 - d) + (m2 - r1) = m2 - d by omega]

private lemma poly_X_sub_one_pow (k : ℕ) :
    ((Polynomial.X : Polynomial ℤ) - 1) ^ k =
      ∑ s ∈ Finset.range (k + 1),
        Polynomial.C ((-1 : ℤ) ^ (k - s) * (k.choose s : ℤ)) *
          (Polynomial.X : Polynomial ℤ) ^ s := by
  rw [sub_eq_add_neg, add_pow]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [map_mul, map_pow, map_neg, map_one, map_natCast]; ring

private lemma terwilligerBeta_eq_sum {m t k r1 r2 : ℕ} (hk : 2 * k ≤ m)
    (hr1 : r1 ≤ m - 2 * k) (hr2 : r2 ≤ m - 2 * k) :
    terwilligerBeta m t (k + r1) (k + r2) k =
      ∑ s ∈ Finset.range (k + 1),
        if s ≤ t ∧ t - s ≤ r1 ∧ t - s ≤ r2 ∧ r1 + r2 ≤ (t - s) + (m - 2 * k) then
          (-1 : ℤ) ^ (k - s) * (k.choose s : ℤ) * ((m - 2 * k).choose (t - s) : ℤ) *
            ((m - 2 * k - (t - s)).choose (r1 - (t - s)) : ℤ) *
            ((m - 2 * k - r1).choose (r2 - (t - s)) : ℤ)
        else 0 := by
  set m2 := m - 2 * k
  let cV (v : ℕ) : ℕ := if v ≤ r1 ∧ v ≤ r2 ∧ r1 + r2 ≤ v + m2 then
    m2.choose v * (m2 - v).choose (r1 - v) * (m2 - r1).choose (r2 - v) else 0
  let cD (d : ℕ) : ℕ := if d ≤ r1 ∧ d ≤ r2 then
    m2.choose d * (m2 - d).choose (r1 - d) * (m2 - d).choose (r2 - d) else 0
  by_cases htm : t ≤ m
  · let X : Polynomial ℤ := Polynomial.X
    let P := ∑ j ∈ Finset.range (m + 1),
      Polynomial.C (terwilligerBeta m j (k + r1) (k + r2) k) * X ^ j
    let Q := (X - 1) ^ k * ∑ v ∈ Finset.range (m2 + 1), Polynomial.C (cV v : ℤ) * X ^ v
    let M := ∑ d ∈ Finset.range (m2 + 1), Polynomial.C (cD d : ℤ) * (X - 1) ^ (k + d)
    have hPM : P = M := by
      dsimp only [P]
      have h1 : ∀ j ∈ Finset.range (m + 1),
          Polynomial.C (terwilligerBeta m j (k + r1) (k + r2) k) * X ^ j =
          ∑ u ∈ Finset.range (m + 1),
            if j ≤ u ∧ u ≤ k + r1 ∧ u ≤ k + r2 ∧ k + u ≤ m then
              Polynomial.C ((-1 : ℤ) ^ (u - j) * (u.choose j : ℤ) *
                ((m2.choose (m - k - u) * (m - k - u).choose (k + r1 - u) *
                  (m - k - u).choose (k + r2 - u) : ℕ) : ℤ)) * X ^ j else 0 := fun j _ ↦ by
        rw [terwilligerBeta_def, ite_eq_left hk, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ ?_; split_ifs
        · congr 2; rw [show m - 2 * k = m2 from rfl]; push_cast; ring
        · simp
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∀ u ∈ Finset.range (m + 1),
          (∑ j ∈ Finset.range (m + 1),
            if j ≤ u ∧ u ≤ k + r1 ∧ u ≤ k + r2 ∧ k + u ≤ m then
              Polynomial.C ((-1 : ℤ) ^ (u - j) * (u.choose j : ℤ) *
                ((m2.choose (m - k - u) * (m - k - u).choose (k + r1 - u) *
                  (m - k - u).choose (k + r2 - u) : ℕ) : ℤ)) * X ^ j else 0) =
          if k ≤ u ∧ u ≤ k + m2 then Polynomial.C (cD (u - k) : ℤ) * (X - 1) ^ u else 0 := by
        intro u hu; rw [Finset.mem_range] at hu
        by_cases hku : k ≤ u ∧ u ≤ k + m2
        · rw [ite_eq_left hku]
          by_cases hur : u - k ≤ r1 ∧ u - k ≤ r2
          · have heq : ∀ j ∈ Finset.range (m + 1),
                (if j ≤ u ∧ u ≤ k + r1 ∧ u ≤ k + r2 ∧ k + u ≤ m then
                  Polynomial.C ((-1 : ℤ) ^ (u - j) * (u.choose j : ℤ) *
                    ((m2.choose (m - k - u) * (m - k - u).choose (k + r1 - u) *
                      (m - k - u).choose (k + r2 - u) : ℕ) : ℤ)) * X ^ j else 0) =
                if j ∈ Finset.range (u + 1) then
                  Polynomial.C (cD (u - k) : ℤ) *
                    (Polynomial.C ((-1 : ℤ) ^ (u - j) * (u.choose j : ℤ)) * X ^ j) else 0 := by
              intro j _; by_cases hju : j ≤ u
              · rw [ite_eq_left ⟨hju, by omega, by omega, by omega⟩,
                  ite_eq_left (Finset.mem_range.mpr (by omega))]
                simp only [cD, ite_eq_left hur, show m - k - u = m2 - (u - k) by omega,
                  Nat.choose_symm (n := m2) (k := u - k) (by omega),
                  show k + r1 - u = r1 - (u - k) by omega, show k + r2 - u = r2 - (u - k) by omega]
                rw [← mul_assoc, ← map_mul]; congr 2; push_cast; ring
              · rw [ite_eq_right (fun h ↦ hju h.1), ite_eq_right (by rw [Finset.mem_range]; omega)]
            rw [Finset.sum_congr rfl heq, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (Finset.range_mono (by omega)), ← Finset.mul_sum,
              ← poly_X_sub_one_pow]
          · simp only [cD, ite_eq_right hur, Nat.cast_zero, map_zero, zero_mul]
            exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
        · rw [ite_eq_right hku]
          exact Finset.sum_eq_zero fun j _ ↦ by
            split_ifs with h
            · rw [Nat.choose_eq_zero_of_lt (n := m2) (k := m - k - u) (by omega)]; simp
            · rfl
      rw [Finset.sum_congr rfl h2, ← Finset.sum_filter]
      exact Finset.sum_nbij' (fun u ↦ u - k) (fun d ↦ k + d)
        (fun u hu ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢; omega)
        (fun d hd ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢; omega)
        (fun u hu ↦ by simp only [Finset.mem_filter] at hu; omega) (fun _ _ ↦ by omega)
        (fun u hu ↦ by simp only [Finset.mem_filter] at hu; rw [show k + (u - k) = u by omega])
    have hQM : Q = M := by
      dsimp only [Q, M]
      have h1 : ∀ v ∈ Finset.range (m2 + 1), Polynomial.C (cV v : ℤ) * X ^ v =
          ∑ d ∈ Finset.range (m2 + 1),
            if d ≤ v then Polynomial.C ((cV v * v.choose d : ℕ) : ℤ) * (X - 1) ^ d else 0 := by
        intro v hv; rw [Finset.mem_range] at hv
        have hXv : X ^ v = ∑ d ∈ Finset.range (v + 1),
            Polynomial.C (v.choose d : ℤ) * (X - 1) ^ d := by
          have h := add_pow (X - 1) (1 : Polynomial ℤ) v; rw [sub_add_cancel] at h; rw [h]
          exact Finset.sum_congr rfl fun d _ ↦ by simp [mul_comm]
        rw [hXv, Finset.mul_sum, ← Finset.sum_filter,
          show (Finset.range (m2 + 1)).filter (fun d ↦ d ≤ v) = Finset.range (v + 1) by
            ext d; simp only [Finset.mem_filter, Finset.mem_range]; omega]
        exact Finset.sum_congr rfl fun d _ ↦ by push_cast; rw [← mul_assoc, ← map_mul]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hpull : (X - 1) ^ k * ∑ v ∈ Finset.range (m2 + 1),
            (if d ≤ v then Polynomial.C ((cV v * v.choose d : ℕ) : ℤ) * (X - 1) ^ d else 0) =
          Polynomial.C ((∑ v ∈ Finset.range (m2 + 1), if d ≤ v then cV v * v.choose d else 0 : ℕ) :
            ℤ) * (X - 1) ^ (k + d) := by
        rw [Nat.cast_sum, map_sum, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> [rw [pow_add]; simp]; ring
      rw [hpull]; congr 2; norm_cast
      by_cases hdd : d ≤ r1 ∧ d ≤ r2
      · simp only [cD, ite_eq_left hdd, ← vandermonde_triple_sum hr1 hr2 hdd.1 hdd.2]
        exact Finset.sum_congr rfl fun v _ ↦ by dsimp only [cV]; split_ifs <;> simp_all
      · simp only [cD, ite_eq_right hdd]
        exact Finset.sum_eq_zero fun v _ ↦ by dsimp only [cV]; split_ifs <;> [omega; simp; rfl]
    have hcoeff : P.coeff t = Q.coeff t := congrArg (fun p ↦ p.coeff t) (hPM.trans hQM.symm)
    have hPcoeff : P.coeff t = terwilligerBeta m t (k + r1) (k + r2) k := by
      simp only [P, X, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (by omega))]
    have hQcoeff : Q.coeff t =
        ∑ s ∈ Finset.range (k + 1),
          if s ≤ t ∧ t - s ≤ m2 then (-1 : ℤ) ^ (k - s) * (k.choose s : ℤ) * (cV (t - s) : ℤ)
          else 0 := by
      dsimp only [Q]; rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hA : ∀ s, ((X - 1) ^ k).coeff s =
          if s ≤ k then (-1 : ℤ) ^ (k - s) * (k.choose s : ℤ) else 0 := fun s ↦ by
        simp only [X, poly_X_sub_one_pow, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
          Finset.sum_ite_eq, Finset.mem_range]; split_ifs <;> first | rfl | omega
      have hB : ∀ v, (∑ w ∈ Finset.range (m2 + 1), Polynomial.C (cV w : ℤ) * X ^ w).coeff v =
          if v ≤ m2 then (cV v : ℤ) else 0 := fun v ↦ by
        simp only [X, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
          Finset.mem_range]; split_ifs <;> first | rfl | omega
      simp_rw [hA, hB]
      have hL : ∑ s ∈ Finset.range t.succ,
            (if s ≤ k then (-1 : ℤ) ^ (k - s) * (k.choose s : ℤ) else 0) *
              (if t - s ≤ m2 then (cV (t - s) : ℤ) else 0) =
          ∑ s ∈ Finset.range (min t k + 1),
            (if s ≤ k then (-1 : ℤ) ^ (k - s) * (k.choose s : ℤ) else 0) *
              (if t - s ≤ m2 then (cV (t - s) : ℤ) else 0) :=
        (Finset.sum_subset (Finset.range_mono (by omega)) fun s hs hnot ↦ by
          rw [Finset.mem_range] at hs hnot; rw [ite_eq_right (by omega), zero_mul]).symm
      have hR : ∑ s ∈ Finset.range (k + 1),
            (if s ≤ t ∧ t - s ≤ m2 then (-1 : ℤ) ^ (k - s) * (k.choose s : ℤ) * (cV (t - s) : ℤ)
            else 0) =
          ∑ s ∈ Finset.range (min t k + 1),
            (if s ≤ t ∧ t - s ≤ m2 then (-1 : ℤ) ^ (k - s) * (k.choose s : ℤ) * (cV (t - s) : ℤ)
            else 0) :=
        (Finset.sum_subset (Finset.range_mono (by omega)) fun s hs hnot ↦ by
          rw [Finset.mem_range] at hs hnot; exact ite_eq_right (by omega)).symm
      rw [hL, hR]
      refine Finset.sum_congr rfl fun s hs ↦ ?_; rw [Finset.mem_range] at hs
      rw [ite_eq_left (by omega)]
      by_cases hm2 : t - s ≤ m2
      · rw [ite_eq_left hm2, ite_eq_left ⟨by omega, hm2⟩]
      · rw [ite_eq_right hm2, ite_eq_right (fun h ↦ hm2 h.2), mul_zero]
    rw [← hPcoeff, hcoeff, hQcoeff]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; dsimp only [cV]
    by_cases h1 : s ≤ t ∧ t - s ≤ r1 ∧ t - s ≤ r2 ∧ r1 + r2 ≤ (t - s) + m2
    · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, by omega⟩, ite_eq_left h1.2]
      push_cast; ring
    · rw [ite_eq_right h1]
      by_cases h2 : s ≤ t ∧ t - s ≤ m2
      · rw [ite_eq_left h2, ite_eq_right (fun h ↦ h1 ⟨h2.1, h⟩)]; simp
      · exact ite_eq_right h2
  · rw [terwilligerBeta_def, ite_eq_left hk,
      Finset.sum_eq_zero fun u hu ↦ ite_eq_right (by rw [Finset.mem_range] at hu; omega),
      Finset.sum_eq_zero fun s hs ↦ ite_eq_right (by rw [Finset.mem_range] at hs; omega)]

/-! ### Section 2: Explicit Test Vectors and Positive Semidefinite Blocks -/

private lemma sum_prod_mul_split {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → γ → ℤ) (g : β → δ → ℤ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a c * g b d) =
    (∑ a : α, ∑ c : γ, f a c) * (∑ b : β, ∑ d : δ, g b d) := by
  calc _ = ∑ a, ∑ b, (∑ c, f a c) * (∑ d, g b d) :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ ↦ (Finset.mul_sum ..).symm
    _ = (∑ a, ∑ c, f a c) * (∑ b, ∑ d, g b d) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum ..).symm

private lemma sum_sum_sum_comm {α β γ : Type*} [Fintype α] [Fintype β] (S : Finset γ)
    (f : α → β → γ → ℤ) :
    (∑ a : α, ∑ b : β, ∑ c ∈ S, f a b c) = ∑ c ∈ S, ∑ a : α, ∑ b : β, f a b c := by
  calc _ = ∑ a, ∑ c ∈ S, ∑ b, f a b c := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c ∈ S, ∑ a, ∑ b, f a b c := Finset.sum_comm

private lemma sum_prod_weight_card_eq {α : Type*} [Fintype α] {m s : ℕ}
    (w : α → ℤ) (P : α → α → Prop) [DecidableRel P]
    (hpos : ∑ ab : α × α, (if P ab.1 ab.2 then w ab.1 * w ab.2 else 0) = 2)
    (hneg : ∑ ab : α × α, (if ¬ P ab.1 ab.2 then w ab.1 * w ab.2 else 0) = -2) :
    ∑ x : Fin m → α, ∑ y : Fin m → α,
      (if (Finset.univ.filter fun i : Fin m ↦ P (x i) (y i)).card = s then
        (∏ i, w (x i)) * (∏ i, w (y i)) else 0) =
    if s ≤ m then (2 : ℤ) ^ m * (-1 : ℤ) ^ (m - s) * (m.choose s : ℤ) else 0 := by
  have hfixed : ∀ I : Finset (Fin m),
      ∑ x : Fin m → α, ∑ y : Fin m → α,
        (if (Finset.univ.filter fun i ↦ P (x i) (y i)) = I then
          (∏ i, w (x i)) * (∏ i, w (y i)) else 0) = (2 : ℤ) ^ m * (-1 : ℤ) ^ (m - I.card) := by
    intro I; rw [← Fintype.sum_prod_type']
    let e : (Fin m → α × α) ≃ (Fin m → α) × (Fin m → α) :=
      { toFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2),
        invFun := fun xy i ↦ (xy.1 i, xy.2 i), left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← Fintype.sum_equiv e
      (fun f ↦ ∏ i : Fin m, if (P (f i).1 (f i).2 ↔ i ∈ I) then w (f i).1 * w (f i).2 else 0)
      _ fun f ↦ ?_]
    · rw [← Fintype.prod_sum (fun i (ab : α × α) ↦
        if (P ab.1 ab.2 ↔ i ∈ I) then w ab.1 * w ab.2 else 0)]
      have hcoord : ∀ i : Fin m,
          (∑ ab : α × α, if (P ab.1 ab.2 ↔ i ∈ I) then w ab.1 * w ab.2 else 0) =
          (2 : ℤ) * (if i ∈ I then 1 else -1) := fun i ↦ by
        by_cases hi : i ∈ I
        · simp [hi, hpos]
        · simp only [hi, iff_false, ↓reduceIte, mul_neg, mul_one]; exact hneg
      simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      rw [show (Finset.univ.filter fun i : Fin m ↦ i ∉ I) = Finset.univ \ I by ext i; simp,
        Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
    · symm
      have hiff : (Finset.univ.filter fun i ↦ P (f i).1 (f i).2) = I ↔
          ∀ i : Fin m, (P (f i).1 (f i).2 ↔ i ∈ I) := by simp [Finset.ext_iff]
      change (if (Finset.univ.filter fun i ↦ P (f i).1 (f i).2) = I then
          (∏ i, w (f i).1) * (∏ i, w (f i).2) else 0) = _
      rw [if_congr hiff rfl rfl]; by_cases hall : ∀ i : Fin m, (P (f i).1 (f i).2 ↔ i ∈ I)
      · rw [ite_eq_left hall, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ (ite_eq_left (hall i)).symm
      · rw [ite_eq_right hall]; obtain ⟨i, hi⟩ := not_forall.mp hall
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm
  by_cases hs : s ≤ m
  · rw [ite_eq_left hs, ← Fintype.sum_prod_type', ← Finset.sum_filter]
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin m)).powersetCard s)
      (g := fun xy : (Fin m → α) × (Fin m → α) ↦ Finset.univ.filter fun i ↦ P (xy.1 i) (xy.2 i))
      fun xy hxy ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hxy).2⟩]
    have hfib : ∀ I ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
        (∑ xy ∈ (Finset.univ.filter fun xy : (Fin m → α) × (Fin m → α) ↦
            (Finset.univ.filter fun i ↦ P (xy.1 i) (xy.2 i)).card = s).filter
              (fun xy ↦ Finset.univ.filter (fun i ↦ P (xy.1 i) (xy.2 i)) = I),
          (∏ i, w (xy.1 i)) * (∏ i, w (xy.2 i))) = (2 : ℤ) ^ m * (-1 : ℤ) ^ (m - s) := fun I hI ↦ by
      have hIc := (Finset.mem_powersetCard.mp hI).2
      rw [Finset.filter_filter,
        show (Finset.univ.filter fun xy : (Fin m → α) × (Fin m → α) ↦
            (Finset.univ.filter fun i ↦ P (xy.1 i) (xy.2 i)).card = s ∧
            Finset.univ.filter (fun i ↦ P (xy.1 i) (xy.2 i)) = I) =
          Finset.univ.filter (fun xy ↦ Finset.univ.filter (fun i ↦ P (xy.1 i) (xy.2 i)) = I) by
            ext xy; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨And.right, fun h ↦ ⟨h ▸ hIc, h⟩⟩,
        Finset.sum_filter, Fintype.sum_prod_type, hfixed I, hIc]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_comm]
  · rw [ite_eq_right hs]
    exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ite_eq_right fun h ↦ hs <| by
      have hle := Finset.card_le_univ (Finset.univ.filter fun i : Fin m ↦ P (x i) (y i))
      rw [Fintype.card_fin] at hle; omega

private def vHeadCoord {q : ℕ} (c : Fin q) : ℤ :=
  if c.val = 1 then 1 else if c.val = 2 then -1 else 0

private def vHead {q a : ℕ} (x : Fin a → Fin q) : ℤ :=
  ∏ m : Fin a, vHeadCoord (x m)

private lemma hammingSupport_eq_univ_of_vHead_ne_zero {q a : ℕ} {x : Fin a → Fin q}
    (hx : vHead x ≠ 0) : hammingSupport x = Finset.univ := by
  ext m; simp only [mem_hammingSupport, Finset.mem_univ, iff_true]
  have hm : vHeadCoord (x m) ≠ 0 := fun h ↦ hx (Finset.prod_eq_zero (Finset.mem_univ m) h)
  dsimp only [vHeadCoord] at hm; split_ifs at hm <;> omega

private lemma sum_vHead_card_commonNonzero_eq {q a g : ℕ} (hq : 3 ≤ q) :
    ∑ x : Fin a → Fin q, ∑ y : Fin a → Fin q,
      (if (commonNonzero x y).card = g then vHead x * vHead y else 0) =
    if g ≤ a then (2 : ℤ) ^ a * (-1 : ℤ) ^ (a - g) * (a.choose g : ℤ) else 0 := by
  let c1 : Fin q := ⟨1, by omega⟩; let c2 : Fin q := ⟨2, by omega⟩
  have h12 : c1 ≠ c2 := fun h ↦ by
    have := congrArg Fin.val h; dsimp only [c1, c2] at this; omega
  let S4 : Finset (Fin q × Fin q) := {(c1, c1), (c1, c2), (c2, c1), (c2, c2)}
  have hzero : ∀ cd : Fin q × Fin q, cd ∉ S4 → vHeadCoord cd.1 * vHeadCoord cd.2 = 0 := by
    intro ⟨c, d⟩ hnot; simp only [S4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      not_or] at hnot
    by_cases hc : c.val = 1 ∨ c.val = 2
    · have hd1 : d.val ≠ 1 := fun hv ↦ by
        rcases hc with h | h <;> [exact hnot.1 ⟨Fin.ext h, Fin.ext hv⟩;
          exact hnot.2.2.1 ⟨Fin.ext h, Fin.ext hv⟩]
      have hd2 : d.val ≠ 2 := fun hv ↦ by
        rcases hc with h | h <;> [exact hnot.2.1 ⟨Fin.ext h, Fin.ext hv⟩;
          exact hnot.2.2.2 ⟨Fin.ext h, Fin.ext hv⟩]
      simp [vHeadCoord, hd1, hd2]
    · push Not at hc; simp [vHeadCoord, hc.1, hc.2]
  refine sum_prod_weight_card_eq vHeadCoord (fun c d ↦ c.val ≠ 0 ∧ c = d) ?_ ?_
  · rw [← Finset.sum_subset (Finset.subset_univ S4) fun cd _ hnot ↦ by
      split_ifs <;> [exact hzero cd hnot; rfl]]
    rw [Finset.sum_insert (by simp [h12]), Finset.sum_insert (by simp [h12, h12.symm]),
      Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
    simp [c1, c2, h12, h12.symm, vHeadCoord]
  · rw [← Finset.sum_subset (Finset.subset_univ S4) fun cd _ hnot ↦ by
      split_ifs <;> [rfl; exact hzero cd hnot]]
    rw [Finset.sum_insert (by simp [h12]), Finset.sum_insert (by simp [h12, h12.symm]),
      Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
    simp [c1, c2, h12, h12.symm, vHeadCoord]

private def eTail (m' k' : ℕ) (hk' : 2 * k' ≤ m') :
    (Fin k' ⊕ Fin k') ⊕ Fin (m' - 2 * k') ≃ Fin m' :=
  (finSumFinEquiv.sumCongr (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr (by omega)))

private def pairSign (b : Bool × Bool) : ℤ :=
  if b.1 = true ∧ b.2 = false then 1 else if b.1 = false ∧ b.2 = true then -1 else 0

private def sTail {m' k' : ℕ} (hk' : 2 * k' ≤ m') (r : ℕ) (S : Finset (Fin m')) : ℤ :=
  (∏ m : Fin k', pairSign (decide (eTail m' k' hk' (.inl (.inl m)) ∈ S),
      decide (eTail m' k' hk' (.inl (.inr m)) ∈ S))) *
    if (Finset.univ.filter fun m : Fin (m' - 2 * k') ↦ eTail m' k' hk' (.inr m) ∈ S).card = r
    then 1 else 0

private def finsetSplitEquiv (m' k' : ℕ) (hk' : 2 * k' ≤ m') :
    Finset (Fin m') ≃ (Fin k' → Bool × Bool) × Finset (Fin (m' - 2 * k')) where
  toFun S :=
    (fun m ↦ (decide (eTail m' k' hk' (.inl (.inl m)) ∈ S),
      decide (eTail m' k' hk' (.inl (.inr m)) ∈ S)),
     Finset.univ.filter fun m ↦ eTail m' k' hk' (.inr m) ∈ S)
  invFun pF :=
    Finset.univ.filter fun idx ↦
      Sum.elim (Sum.elim (fun m ↦ (pF.1 m).1) (fun m ↦ (pF.1 m).2))
        (fun m ↦ decide (m ∈ pF.2)) ((eTail m' k' hk').symm idx) = true
  left_inv S := by
    ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases h : (eTail m' k' hk').symm idx with
    | inl u => cases u with
      | inl m => have := (Equiv.symm_apply_eq _).mp h; simp [this]
      | inr m => have := (Equiv.symm_apply_eq _).mp h; simp [this]
    | inr m => have := (Equiv.symm_apply_eq _).mp h; simp [this]
  right_inv pF := by
    rcases pF with ⟨p, F⟩; refine Prod.ext (funext fun m ↦ ?_) ?_
    · ext <;> simp
    · ext m; simp

private lemma card_of_sTail_ne_zero {m' k' r : ℕ} {hk' : 2 * k' ≤ m'} {S : Finset (Fin m')}
    (hS : sTail hk' r S ≠ 0) : S.card = k' + r := by
  have h1 : ∀ m : Fin k', pairSign (decide (eTail m' k' hk' (.inl (.inl m)) ∈ S),
      decide (eTail m' k' hk' (.inl (.inr m)) ∈ S)) ≠ 0 := fun m hm ↦
    hS (by rw [sTail, Finset.prod_eq_zero (Finset.mem_univ m) hm, zero_mul])
  have h2 : (Finset.univ.filter fun m : Fin (m' - 2 * k') ↦
      eTail m' k' hk' (.inr m) ∈ S).card = r := by
    by_contra hne; exact hS (by simp [sTail, hne])
  have hcard : S.card =
      (Finset.univ.filter fun u : (Fin k' ⊕ Fin k') ⊕ Fin (m' - 2 * k') ↦
        eTail m' k' hk' u ∈ S).card :=
    Finset.card_bij (fun idx _ ↦ (eTail m' k' hk').symm idx)
      (fun idx hidx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hidx⟩)
      (fun _ _ _ _ h ↦ (eTail m' k' hk').symm.injective h)
      (fun u hu ↦ ⟨eTail m' k' hk' u, (Finset.mem_filter.mp hu).2, by simp⟩)
  rw [hcard, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib, ← Finset.card_filter, h2]
  have hpair : ∀ m : Fin k',
      (if eTail m' k' hk' (.inl (.inl m)) ∈ S then (1 : ℕ) else 0) +
      (if eTail m' k' hk' (.inl (.inr m)) ∈ S then (1 : ℕ) else 0) = 1 := fun m ↦ by
    have hm := h1 m; dsimp only [pairSign] at hm
    by_cases ha : eTail m' k' hk' (.inl (.inl m)) ∈ S <;>
      by_cases hb : eTail m' k' hk' (.inl (.inr m)) ∈ S <;> simp_all
  simp [hpair]

private lemma sum_sTail_inter_eq {m' k' r1 r2 t' : ℕ} (hk' : 2 * k' ≤ m')
    (hr1 : r1 ≤ m' - 2 * k') (hr2 : r2 ≤ m' - 2 * k') :
    ∑ S : Finset (Fin m'), ∑ T : Finset (Fin m'),
      (if (S ∩ T).card = t' then sTail hk' r1 S * sTail hk' r2 T else 0) =
    (2 : ℤ) ^ k' * terwilligerBeta m' t' (k' + r1) (k' + r2) k' := by
  let e := finsetSplitEquiv m' k' hk'
  have hsTail_inv : ∀ p F r, sTail hk' r (e.symm (p, F)) =
      (∏ m, pairSign (p m)) * if F.card = r then 1 else 0 := fun p F r ↦ by
    have h1 : ∀ m, decide (eTail m' k' hk' (.inl (.inl m)) ∈ e.symm (p, F)) = (p m).1 := fun m ↦ by
      simp [e, finsetSplitEquiv]
    have h2 : ∀ m, decide (eTail m' k' hk' (.inl (.inr m)) ∈ e.symm (p, F)) = (p m).2 := fun m ↦ by
      simp [e, finsetSplitEquiv]
    have h3 : Finset.univ.filter (fun m ↦ eTail m' k' hk' (.inr m) ∈ e.symm (p, F)) = F := by
      ext m; simp [e, finsetSplitEquiv]
    simp [sTail, h1, h2, h3]
  have hinter_inv : ∀ p F q G, (∀ m, pairSign (p m) ≠ 0) → (∀ m, pairSign (q m) ≠ 0) →
      (e.symm (p, F) ∩ e.symm (q, G)).card =
        (Finset.univ.filter fun m : Fin k' ↦ p m = q m).card + (F ∩ G).card := by
    intro p F q G hp hq
    have hcard : (e.symm (p, F) ∩ e.symm (q, G)).card =
        (Finset.univ.filter fun u : (Fin k' ⊕ Fin k') ⊕ Fin (m' - 2 * k') ↦
          eTail m' k' hk' u ∈ e.symm (p, F) ∩ e.symm (q, G)).card :=
      Finset.card_bij (fun idx _ ↦ (eTail m' k' hk').symm idx)
        (fun idx hidx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hidx⟩)
        (fun _ _ _ _ h ↦ (eTail m' k' hk').symm.injective h)
        (fun u hu ↦ ⟨eTail m' k' hk' u, (Finset.mem_filter.mp hu).2, by simp⟩)
    rw [hcard, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type,
      ← Finset.sum_add_distrib]
    congr 1
    · rw [Finset.card_filter]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hpm := hp m; have hqm := hq m
      simp only [e, finsetSplitEquiv, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
      generalize p m = pm at hpm ⊢; generalize q m = qm at hqm ⊢
      rcases pm with ⟨a, b⟩; rcases qm with ⟨c, d⟩
      cases a <;> cases b <;> cases c <;> cases d <;> revert hpm hqm <;> decide
    · rw [← Finset.card_filter]; congr 1; ext m; simp [e, finsetSplitEquiv]
  rw [← Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl]
  simp_rw [← Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl]
  have hrew : ∀ pF qG : (Fin k' → Bool × Bool) × Finset (Fin (m' - 2 * k')),
      (if (e.symm pF ∩ e.symm qG).card = t' then
        sTail hk' r1 (e.symm pF) * sTail hk' r2 (e.symm qG) else 0) =
      ∑ s ∈ Finset.range (k' + 1),
        if s ≤ t' then
          (if (Finset.univ.filter fun m ↦ pF.1 m = qG.1 m).card = s then
            (∏ m, pairSign (pF.1 m)) * (∏ m, pairSign (qG.1 m)) else 0) *
          (if pF.2.card = r1 ∧ qG.2.card = r2 ∧ (pF.2 ∩ qG.2).card = t' - s then (1 : ℤ) else 0)
        else 0 := by
    rintro ⟨p, F⟩ ⟨q, G⟩; dsimp only; rw [hsTail_inv, hsTail_inv]
    by_cases hnz : (∀ m, pairSign (p m) ≠ 0) ∧ (∀ m, pairSign (q m) ≠ 0)
    · rw [hinter_inv p F q G hnz.1 hnz.2]
      set s0 := (Finset.univ.filter fun m : Fin k' ↦ p m = q m).card
      have hs0 : s0 ≤ k' := by
        have := Finset.card_le_univ (Finset.univ.filter fun m : Fin k' ↦ p m = q m)
        simpa [Fintype.card_fin] using this
      rw [Finset.sum_eq_single s0]
      · by_cases hle : s0 ≤ t'
        · rw [ite_eq_left hle, ite_eq_left rfl]
          by_cases hFG : F.card = r1 ∧ G.card = r2
          · rw [ite_eq_left hFG.1, ite_eq_left hFG.2]
            by_cases hit : s0 + (F ∩ G).card = t'
            · rw [ite_eq_left hit, ite_eq_left ⟨hFG.1, hFG.2, by omega⟩]; ring
            · rw [ite_eq_right hit, ite_eq_right (fun h ↦ hit (by omega))]; ring
          · have hR :
                (if F.card = r1 ∧ G.card = r2 ∧ (F ∩ G).card = t' - s0 then (1 : ℤ) else 0) = 0 :=
              ite_eq_right fun h ↦ hFG ⟨h.1, h.2.1⟩
            rw [hR, mul_zero]
            by_cases hF : F.card = r1
            · rw [ite_eq_left hF, ite_eq_right (fun h ↦ hFG ⟨hF, h⟩)]; simp
            · rw [ite_eq_right hF]; simp
        · rw [ite_eq_right hle, ite_eq_right (by omega)]
      · intro s _ hne; by_cases h1 : s ≤ t'
        · rw [ite_eq_left h1, ite_eq_right hne.symm, zero_mul]
        · exact ite_eq_right h1
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    · have hz : (∏ m, pairSign (p m)) * (∏ m, pairSign (q m)) = 0 := by
        rw [not_and_or] at hnz; rcases hnz with h | h <;> push Not at h <;> rcases h with ⟨m, hm⟩
        · rw [Finset.prod_eq_zero (Finset.mem_univ m) hm, zero_mul]
        · rw [Finset.prod_eq_zero (f := fun m ↦ pairSign (q m)) (Finset.mem_univ m) hm, mul_zero]
      have hprod : ((∏ m, pairSign (p m)) * if F.card = r1 then 1 else 0) *
          ((∏ m, pairSign (q m)) * if G.card = r2 then 1 else 0) = 0 := by
        calc _ = ((∏ m, pairSign (p m)) * (∏ m, pairSign (q m))) *
              ((if F.card = r1 then 1 else 0) * (if G.card = r2 then 1 else 0)) := by ring
          _ = 0 := by rw [hz, zero_mul]
      rw [hprod, ite_self]
      exact (Finset.sum_eq_zero fun s _ ↦ by split_ifs <;> simp [hz]).symm
  simp_rw [hrew]; rw [sum_sum_sum_comm, terwilligerBeta_eq_sum hk' hr1 hr2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_; rw [Finset.mem_range] at hs
  by_cases hst : s ≤ t'
  · simp_rw [ite_eq_left hst, Fintype.sum_prod_type]
    rw [sum_prod_mul_split
        (f := fun (p q : Fin k' → Bool × Bool) ↦
          if (Finset.univ.filter fun m ↦ p m = q m).card = s then
            (∏ m, pairSign (p m)) * (∏ m, pairSign (q m)) else 0)
        (g := fun (F G : Finset (Fin (m' - 2 * k'))) ↦
          if F.card = r1 ∧ G.card = r2 ∧ (F ∩ G).card = t' - s then (1 : ℤ) else 0),
      sum_prod_weight_card_eq pairSign (fun a b ↦ a = b) (by decide) (by decide),
      ite_eq_left (by omega)]
    have hFG : (∑ F : Finset (Fin (m' - 2 * k')), ∑ G : Finset (Fin (m' - 2 * k')),
          if F.card = r1 ∧ G.card = r2 ∧ (F ∩ G).card = t' - s then (1 : ℤ) else 0) =
        (((Finset.univ : Finset (Fin (m' - 2 * k'))).powerset ×ˢ
          (Finset.univ : Finset (Fin (m' - 2 * k'))).powerset).filter
          fun FG ↦ FG.1.card = r1 ∧ FG.2.card = r2 ∧ (FG.1 ∩ FG.2).card = t' - s).card := by
      rw [← Fintype.sum_prod_type', Finset.sum_boole]; congr 2
    rw [hFG, card_subsetPairs_eq]; simp only [Finset.card_univ, Fintype.card_fin]
    by_cases hcond : t' - s ≤ r1 ∧ t' - s ≤ r2 ∧ r1 + r2 ≤ t' - s + (m' - 2 * k')
    · rw [ite_eq_left hcond, ite_eq_left ⟨hst, hcond⟩]; push_cast; ring
    · rw [ite_eq_right hcond, ite_eq_right (fun h ↦ hcond h.2)]; simp
  · simp_rw [ite_eq_right hst, Finset.sum_const_zero]
    rw [ite_eq_right (fun h ↦ hst h.1), mul_zero]

private def eHead (n a : ℕ) (ha : a ≤ n) : Fin a ⊕ Fin (n - a) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (by omega))

private def blockVecInt {q n a k : ℕ} (hak : a ≤ k) (hk : 2 * k ≤ n + a)
    (r : Fin (n + a - 2 * k + 1)) (x : Fin n → Fin q) : ℤ :=
  vHead (fun m : Fin a ↦ x (eHead n a (by omega) (.inl m))) *
    sTail (m' := n - a) (k' := k - a) (by omega) r.1
      (hammingSupport fun m : Fin (n - a) ↦ x (eHead n a (by omega) (.inr m)))

private lemma card_filter_eHead {n a : ℕ} (ha : a ≤ n) (P : Fin n → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun m : Fin a ↦ P (eHead n a ha (.inl m))).card +
      (Finset.univ.filter fun m : Fin (n - a) ↦ P (eHead n a ha (.inr m))).card := by
  have h := Finset.card_bij (s := Finset.univ.filter P)
    (t := Finset.univ.filter fun u : Fin a ⊕ Fin (n - a) ↦ P (eHead n a ha u))
    (fun m _ ↦ (eHead n a ha).symm m)
    (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa using (Finset.mem_filter.mp hm).2⟩)
    (fun _ _ _ _ h ↦ (eHead n a ha).symm.injective h)
    (fun u hu ↦ ⟨eHead n a ha u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hu).2⟩, by simp⟩)
  rw [h, Finset.card_filter, Fintype.sum_sum_type, ← Finset.card_filter, ← Finset.card_filter]

private lemma sum_blockVecInt_terwilligerBasis {q n a k i' j' t p : ℕ}
    (hq : 3 ≤ q) (hak : a ≤ k) (hk : 2 * k ≤ n + a) (r c : Fin (n + a - 2 * k + 1)) :
    ∑ x : Fin n → Fin q, ∑ y : Fin n → Fin q,
      (if (hammingSupport x).card = i' ∧ (hammingSupport y).card = j' ∧
          (commonSupport x y).card = t ∧ (commonNonzero x y).card = p then
        blockVecInt hak hk r x * blockVecInt hak hk c y
      else 0) =
    if i' = k + r.1 ∧ j' = k + c.1 then
      (2 : ℤ) ^ k * terwilligerAlphaInt q n (k + r.1) (k + c.1) t p a k *
        ((q : ℤ) - 1) ^ ((k + r.1 - a) + (k + c.1 - a) - (t - a))
    else 0 := by
  have ha : a ≤ n := by omega
  have hk' : 2 * (k - a) ≤ n - a := by omega
  let splitW : (Fin n → Fin q) ≃ (Fin a → Fin q) × (Fin (n - a) → Fin q) :=
    { toFun := fun x ↦ (fun m ↦ x (eHead n a ha (.inl m)), fun m ↦ x (eHead n a ha (.inr m))),
      invFun := fun xy m ↦ Sum.elim xy.1 xy.2 ((eHead n a ha).symm m),
      left_inv := fun x ↦ funext fun m ↦ by cases h : (eHead n a ha).symm m <;>
        simp [(Equiv.symm_apply_eq _).mp h],
      right_inv := fun ⟨x₁, x₂⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp) }
  have hbv : ∀ (x₁ : Fin a → Fin q) (x₂ : Fin (n - a) → Fin q) idx,
      blockVecInt hak hk idx (splitW.symm (x₁, x₂)) =
      vHead x₁ * sTail hk' idx.1 (hammingSupport x₂) := fun x₁ x₂ idx ↦ by
    simp [blockVecInt, splitW]
  have hsupp : ∀ x₁ x₂, (hammingSupport (splitW.symm (x₁, x₂))).card =
      (hammingSupport x₁).card + (hammingSupport x₂).card := fun x₁ x₂ ↦ by
    simpa [hammingSupport_def, splitW] using
      card_filter_eHead ha fun m ↦ (splitW.symm (x₁, x₂) m).val ≠ 0
  have hcsupp : ∀ x₁ x₂ y₁ y₂,
      (commonSupport (splitW.symm (x₁, x₂)) (splitW.symm (y₁, y₂))).card =
      (commonSupport x₁ y₁).card + (commonSupport x₂ y₂).card := fun x₁ x₂ y₁ y₂ ↦ by
    have h1 : ∀ {m : ℕ} (u v : Fin m → Fin q),
        commonSupport u v = Finset.univ.filter fun idx ↦ (u idx).val ≠ 0 ∧ (v idx).val ≠ 0 := by
      intro m u v; ext idx; simp
    simpa [h1, splitW] using card_filter_eHead ha
      fun m ↦ (splitW.symm (x₁, x₂) m).val ≠ 0 ∧ (splitW.symm (y₁, y₂) m).val ≠ 0
  have hcnz : ∀ x₁ x₂ y₁ y₂,
      (commonNonzero (splitW.symm (x₁, x₂)) (splitW.symm (y₁, y₂))).card =
      (commonNonzero x₁ y₁).card + (commonNonzero x₂ y₂).card := fun x₁ x₂ y₁ y₂ ↦ by
    simpa [commonNonzero_def, splitW] using card_filter_eHead ha
      fun m ↦ (splitW.symm (x₁, x₂) m).val ≠ 0 ∧ splitW.symm (x₁, x₂) m = splitW.symm (y₁, y₂) m
  have hnz_cards : ∀ (x₁ y₁ : Fin a → Fin q) (x₂ y₂ : Fin (n - a) → Fin q),
      vHead x₁ ≠ 0 → vHead y₁ ≠ 0 → sTail hk' r.1 (hammingSupport x₂) ≠ 0 →
      sTail hk' c.1 (hammingSupport y₂) ≠ 0 →
      (hammingSupport x₁).card = a ∧ (hammingSupport y₁).card = a ∧
      (commonSupport x₁ y₁).card = a ∧ (hammingSupport x₂).card = k - a + r.1 ∧
      (hammingSupport y₂).card = k - a + c.1 := fun x₁ y₁ x₂ y₂ h1 h2 h3 h4 ↦ by
    have hs1 := hammingSupport_eq_univ_of_vHead_ne_zero h1
    have hs2 := hammingSupport_eq_univ_of_vHead_ne_zero h2
    exact ⟨by simp [hs1], by simp [hs2], by simp [commonSupport_def, hs1, hs2],
      card_of_sTail_ne_zero h3, card_of_sTail_ne_zero h4⟩
  rw [← Fintype.sum_equiv splitW.symm _ _ fun _ ↦ rfl]
  simp_rw [← Fintype.sum_equiv splitW.symm _ _ fun _ ↦ rfl]
  by_cases hcond : i' = k + r.1 ∧ j' = k + c.1 ∧ a ≤ t
  · rcases hcond with ⟨rfl, rfl, hat⟩; rw [ite_eq_left ⟨rfl, rfl⟩]
    have hterm : ∀ xy₁ xy₂ : (Fin a → Fin q) × (Fin (n - a) → Fin q),
        (if (hammingSupport (splitW.symm xy₁)).card = k + r.1 ∧
            (hammingSupport (splitW.symm xy₂)).card = k + c.1 ∧
            (commonSupport (splitW.symm xy₁) (splitW.symm xy₂)).card = t ∧
            (commonNonzero (splitW.symm xy₁) (splitW.symm xy₂)).card = p then
          blockVecInt hak hk r (splitW.symm xy₁) * blockVecInt hak hk c (splitW.symm xy₂)
        else 0) =
        ∑ g ∈ Finset.range (p + 1),
          (if (commonNonzero xy₁.1 xy₂.1).card = g then vHead xy₁.1 * vHead xy₂.1 else 0) *
          (if (commonSupport xy₁.2 xy₂.2).card = t - a ∧ (commonNonzero xy₁.2 xy₂.2).card = p - g
            then sTail hk' r.1 (hammingSupport xy₁.2) * sTail hk' c.1 (hammingSupport xy₂.2)
            else 0) := by
      rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩; dsimp only; rw [hbv, hbv, hsupp, hsupp, hcsupp, hcnz]
      by_cases hnz : vHead x₁ ≠ 0 ∧ vHead y₁ ≠ 0 ∧
          sTail hk' r.1 (hammingSupport x₂) ≠ 0 ∧ sTail hk' c.1 (hammingSupport y₂) ≠ 0
      · obtain ⟨hc1, hc2, hcc, hsx, hsy⟩ := hnz_cards x₁ y₁ x₂ y₂ hnz.1 hnz.2.1 hnz.2.2.1 hnz.2.2.2
        have hiff : ((hammingSupport x₁).card + (hammingSupport x₂).card = k + r.1 ∧
            (hammingSupport y₁).card + (hammingSupport y₂).card = k + c.1 ∧
            (commonSupport x₁ y₁).card + (commonSupport x₂ y₂).card = t ∧
            (commonNonzero x₁ y₁).card + (commonNonzero x₂ y₂).card = p) ↔
            ((commonSupport x₂ y₂).card = t - a ∧
              (commonNonzero x₁ y₁).card + (commonNonzero x₂ y₂).card = p) := by
          rw [hc1, hc2, hcc, hsx, hsy]; omega
        rw [if_congr hiff rfl rfl]
        by_cases hgp : (commonNonzero x₁ y₁).card ≤ p
        · rw [Finset.sum_eq_single (commonNonzero x₁ y₁).card]
          · rw [ite_eq_left rfl]
            by_cases ht2 : (commonSupport x₂ y₂).card = t - a ∧
                (commonNonzero x₁ y₁).card + (commonNonzero x₂ y₂).card = p
            · rw [ite_eq_left ht2, ite_eq_left ⟨ht2.1, by omega⟩]; ring
            · rw [ite_eq_right ht2, ite_eq_right (fun h ↦ ht2 ⟨h.1, by omega⟩)]; ring
          · intro g _ hne; rw [ite_eq_right hne.symm, zero_mul]
          · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
        · rw [ite_eq_right (by omega)]
          exact (Finset.sum_eq_zero fun g hg ↦ by
            rw [Finset.mem_range] at hg; rw [ite_eq_right (by omega), zero_mul]).symm
      · have hz : (vHead x₁ * sTail hk' r.1 (hammingSupport x₂)) *
            (vHead y₁ * sTail hk' c.1 (hammingSupport y₂)) = 0 := by
          by_cases h1 : vHead x₁ = 0; · simp [h1]
          by_cases h2 : vHead y₁ = 0; · simp [h2]
          by_cases h3 : sTail hk' r.1 (hammingSupport x₂) = 0; · simp [h3]
          by_cases h4 : sTail hk' c.1 (hammingSupport y₂) = 0; · simp [h4]
          exact (hnz ⟨h1, h2, h3, h4⟩).elim
        rw [hz, ite_self]
        exact (Finset.sum_eq_zero fun g _ ↦ by
          split_ifs <;> first | linear_combination hz | simp).symm
    simp_rw [hterm]; rw [sum_sum_sum_comm]
    have htail : ∀ g ∈ Finset.range (p + 1),
        (∑ x₂ : Fin (n - a) → Fin q, ∑ y₂ : Fin (n - a) → Fin q,
          if (commonSupport x₂ y₂).card = t - a ∧ (commonNonzero x₂ y₂).card = p - g then
            sTail hk' r.1 (hammingSupport x₂) * sTail hk' c.1 (hammingSupport y₂) else 0) =
        (if p ≤ t - a + g then
          ((t - a).choose (p - g) : ℤ) * ((q : ℤ) - 2) ^ (t - a + g - p) *
            ((q : ℤ) - 1) ^ ((k + r.1 - a) + (k + c.1 - a) - (t - a)) else 0) *
        ((2 : ℤ) ^ (k - a) *
          terwilligerBeta (n - a) (t - a) (k + r.1 - a) (k + c.1 - a) (k - a)) := by
      intro g hg; rw [Finset.mem_range] at hg
      rw [← Fintype.sum_prod_type', ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := Finset.univ) (g := fun xy : (Fin (n - a) → Fin q) × (Fin (n - a) → Fin q) ↦
          (hammingSupport xy.1, hammingSupport xy.2)) (fun _ _ ↦ Finset.mem_univ _)]
      have hfib : ∀ ST : Finset (Fin (n - a)) × Finset (Fin (n - a)),
          (∑ xy ∈ Finset.univ.filter (fun xy : (Fin (n - a) → Fin q) × (Fin (n - a) → Fin q) ↦
              (hammingSupport xy.1, hammingSupport xy.2) = ST),
            if (commonSupport xy.1 xy.2).card = t - a ∧ (commonNonzero xy.1 xy.2).card = p - g then
              sTail hk' r.1 (hammingSupport xy.1) * sTail hk' c.1 (hammingSupport xy.2) else 0) =
          (if p ≤ t - a + g then
            ((t - a).choose (p - g) : ℤ) * ((q : ℤ) - 2) ^ (t - a + g - p) *
              ((q : ℤ) - 1) ^ ((k + r.1 - a) + (k + c.1 - a) - (t - a)) else 0) *
          (if (ST.1 ∩ ST.2).card = t - a then sTail hk' r.1 ST.1 * sTail hk' c.1 ST.2 else 0) := by
        intro ST
        by_cases hST : (ST.1 ∩ ST.2).card = t - a ∧ sTail hk' r.1 ST.1 ≠ 0 ∧ sTail hk' c.1 ST.2 ≠ 0
        · rw [ite_eq_left hST.1]
          have hstep : (∑ xy ∈ Finset.univ.filter (fun xy : (Fin (n - a) → Fin q) ×
                (Fin (n - a) → Fin q) ↦ (hammingSupport xy.1, hammingSupport xy.2) = ST),
              if (commonSupport xy.1 xy.2).card = t - a ∧ (commonNonzero xy.1 xy.2).card = p - g
              then sTail hk' r.1 (hammingSupport xy.1) * sTail hk' c.1 (hammingSupport xy.2)
              else 0) =
              ((Finset.univ.filter fun xy : (Fin (n - a) → Fin q) × (Fin (n - a) → Fin q) ↦
                hammingSupport xy.1 = ST.1 ∧ hammingSupport xy.2 = ST.2 ∧
                (commonNonzero xy.1 xy.2).card = p - g).card : ℤ) *
              (sTail hk' r.1 ST.1 * sTail hk' c.1 ST.2) := by
            rw [← Finset.sum_filter, Finset.filter_filter]
            have hset : (Finset.univ.filter fun xy : (Fin (n - a) → Fin q) × (Fin (n - a) → Fin q) ↦
                (hammingSupport xy.1, hammingSupport xy.2) = ST ∧
                (commonSupport xy.1 xy.2).card = t - a ∧ (commonNonzero xy.1 xy.2).card = p - g) =
                Finset.univ.filter fun xy ↦ hammingSupport xy.1 = ST.1 ∧
                  hammingSupport xy.2 = ST.2 ∧ (commonNonzero xy.1 xy.2).card = p - g := by
              ext xy; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
              exact ⟨fun ⟨⟨h1, h2⟩, _, h3⟩ ↦ ⟨h1, h2, h3⟩,
                fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, by rw [commonSupport_def, h1, h2, hST.1], h3⟩⟩
            rw [hset, Finset.sum_congr rfl fun xy hxy ↦ by
              rcases (Finset.mem_filter.mp hxy).2 with ⟨h1, h2, _⟩; rw [h1, h2],
              Finset.sum_const, nsmul_eq_mul]
          rw [hstep, card_pairs_with_support_and_commonNonzero (by omega), hST.1,
            card_of_sTail_ne_zero hST.2.1, card_of_sTail_ne_zero hST.2.2,
            if_congr (show p - g ≤ t - a ↔ p ≤ t - a + g by omega) rfl rfl]
          have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
          have hq2 : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by omega
          split_ifs
          · rw [show t - a - (p - g) = t - a + g - p by omega,
              show k - a + r.1 = k + r.1 - a by omega, show k - a + c.1 = k + c.1 - a by omega]
            push_cast; rw [hq1, hq2]
          · simp
        · have hz : (if (ST.1 ∩ ST.2).card = t - a then
              sTail hk' r.1 ST.1 * sTail hk' c.1 ST.2 else 0) = 0 := by
            split_ifs with h1 <;> [exact mul_eq_zero.mpr (by tauto); rfl]
          rw [hz, mul_zero]; refine Finset.sum_eq_zero fun xy hxy ↦ ?_
          have heq := Prod.mk.inj (Finset.mem_filter.mp hxy).2
          rw [commonSupport_def, heq.1, heq.2]
          split_ifs with h1 <;> [exact mul_eq_zero.mpr (by tauto); rfl]
      simp_rw [hfib, ← Finset.mul_sum, Fintype.sum_prod_type]
      rw [sum_sTail_inter_eq hk' (by omega) (by omega),
        show k - a + r.1 = k + r.1 - a by omega, show k - a + c.1 = k + c.1 - a by omega]
    rw [terwilligerAlphaInt_def, ite_eq_left ⟨hat, hak, by omega, by omega, hk⟩,
      Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    simp_rw [Fintype.sum_prod_type]
    rw [sum_prod_mul_split
        (f := fun x₁ y₁ ↦ if (commonNonzero x₁ y₁).card = g then vHead x₁ * vHead y₁ else 0)
        (g := fun x₂ y₂ ↦
          if (commonSupport x₂ y₂).card = t - a ∧ (commonNonzero x₂ y₂).card = p - g then
            sTail hk' r.1 (hammingSupport x₂) * sTail hk' c.1 (hammingSupport y₂) else 0),
      sum_vHead_card_commonNonzero_eq hq, htail g hg]
    by_cases hga : g ≤ a ∧ p ≤ t - a + g
    · rw [ite_eq_left hga.1, ite_eq_left hga.2, ite_eq_left hga]
      have hpow : (2 : ℤ) ^ a * (2 : ℤ) ^ (k - a) = (2 : ℤ) ^ k := by
        rw [← pow_add, show a + (k - a) = k by omega]
      calc _ = ((2 : ℤ) ^ a * (2 : ℤ) ^ (k - a)) *
            terwilligerBeta (n - a) (t - a) (k + r.1 - a) (k + c.1 - a) (k - a) *
            ((-1 : ℤ) ^ (a - g) * (a.choose g : ℤ) * ((t - a).choose (p - g) : ℤ) *
              ((q : ℤ) - 2) ^ (t - a + g - p)) *
            ((q : ℤ) - 1) ^ ((k + r.1 - a) + (k + c.1 - a) - (t - a)) := by ring
        _ = _ := by rw [hpow]; ring
    · by_cases h1 : g ≤ a
      · rw [ite_eq_left h1, ite_eq_right (fun h ↦ hga ⟨h1, h⟩), ite_eq_right hga]; ring
      · rw [ite_eq_right h1, ite_eq_right hga]; ring
  · have hzeroL : ∀ xy₁ xy₂ : (Fin a → Fin q) × (Fin (n - a) → Fin q),
        (if (hammingSupport (splitW.symm xy₁)).card = i' ∧
            (hammingSupport (splitW.symm xy₂)).card = j' ∧
            (commonSupport (splitW.symm xy₁) (splitW.symm xy₂)).card = t ∧
            (commonNonzero (splitW.symm xy₁) (splitW.symm xy₂)).card = p then
          blockVecInt hak hk r (splitW.symm xy₁) * blockVecInt hak hk c (splitW.symm xy₂)
        else 0) = 0 := by
      rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩; rw [hbv, hbv, hsupp, hsupp, hcsupp, hcnz]
      split_ifs with h
      · by_cases h1 : vHead x₁ = 0; · simp [h1]
        by_cases h2 : vHead y₁ = 0; · simp [h2]
        by_cases h3 : sTail hk' r.1 (hammingSupport x₂) = 0; · simp [h3]
        by_cases h4 : sTail hk' c.1 (hammingSupport y₂) = 0; · simp [h4]
        obtain ⟨hc1, hc2, hcc, hsx, hsy⟩ := hnz_cards x₁ y₁ x₂ y₂ h1 h2 h3 h4
        exfalso; exact hcond ⟨by omega, by omega, by omega⟩
      · rfl
    simp_rw [hzeroL, Finset.sum_const_zero]
    split_ifs with hij
    · have hta : ¬ a ≤ t := fun h ↦ hcond ⟨hij.1, hij.2, h⟩
      rw [terwilligerAlphaInt_def, ite_eq_right (fun h ↦ hta h.1)]; simp
    · rfl

/-- If an element $\sum x_{i,j}^{t,p} M_{i,j}^{t,p}$ of the Terwilliger algebra is positive
semidefinite, then each rescaled $(a, k)$-block `terwilligerBlockRat q n a k x` is positive
semidefinite (Gijswijt–Schrijver–Tanaka 2006). -/
theorem posSemidef_terwilligerBlockRat_of_posSemidef {q n a k : ℕ}
    (hq : 3 ≤ q) (hak : a ≤ k) (hk : 2 * k ≤ n + a) {x : ℕ → ℕ → ℕ → ℕ → ℝ}
    (hM : (∑ idx ∈ terwilligerIndexSet n,
      x idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 •
        terwilligerBasis q n idx.1 idx.2.1 idx.2.2.1 idx.2.2.2).PosSemidef) :
    (terwilligerBlockRat q n a k x).PosSemidef := by
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  let W : Matrix (Fin (n + a - 2 * k + 1)) (Fin n → Fin q) ℝ :=
    Matrix.of fun r z ↦ (((q : ℝ) - 1) ^ (k + r.1 - a))⁻¹ * (blockVecInt hak hk r z : ℝ)
  let M := ∑ idx ∈ terwilligerIndexSet n,
    x idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 • terwilligerBasis q n idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
  have hEq : terwilligerBlockRat q n a k x =
      ((2 : ℝ) ^ k * ((q : ℝ) - 1) ^ a)⁻¹ • (W * M * Wᴴ) := by
    ext r c; rw [Matrix.smul_apply, smul_eq_mul, terwilligerBlockRat_apply]
    have hconj : (W * M * Wᴴ) r c =
        ∑ idx ∈ terwilligerIndexSet n, x idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 *
          (W * terwilligerBasis q n idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 * Wᴴ) r c := by
      simp only [M, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hconj, Finset.mul_sum]
    have hsingle : ∀ idx ∈ terwilligerIndexSet n,
        ((2 : ℝ) ^ k * ((q : ℝ) - 1) ^ a)⁻¹ * (x idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 *
          (W * terwilligerBasis q n idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 * Wᴴ) r c) =
        if idx.1 = k + r.1 ∧ idx.2.1 = k + c.1 then
          (terwilligerAlphaInt q n (k + r.1) (k + c.1) idx.2.2.1 idx.2.2.2 a k : ℝ) /
            (((q : ℝ) - 1) ^ idx.2.2.1) * x (k + r.1) (k + c.1) idx.2.2.1 idx.2.2.2
        else 0 := by
      rintro ⟨i', j', t, p⟩ hidx; rw [mem_terwilligerIndexSet, terwilligerIndexPred_iff] at hidx
      have hWMW : (W * terwilligerBasis q n i' j' t p * Wᴴ) r c =
          (((q : ℝ) - 1) ^ (k + r.1 - a))⁻¹ * (((q : ℝ) - 1) ^ (k + c.1 - a))⁻¹ *
          ((∑ u : Fin n → Fin q, ∑ v : Fin n → Fin q,
            if (hammingSupport u).card = i' ∧ (hammingSupport v).card = j' ∧
                (commonSupport u v).card = t ∧ (commonNonzero u v).card = p then
              blockVecInt hak hk r u * blockVecInt hak hk c v else 0 : ℤ) : ℝ) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, W, Matrix.of_apply,
          terwilligerBasis_apply, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          split_ifs <;> push_cast <;> ring
      rw [hWMW, sum_blockVecInt_terwilligerBasis hq hak hk r c]
      by_cases hij : i' = k + r.1 ∧ j' = k + c.1
      · rcases hij with ⟨rfl, rfl⟩; rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩]
        by_cases hat : a ≤ t
        · have hle : t - a ≤ k + r.1 - a := by have := hidx.2.1; dsimp only at this; omega
          have hpow : ((q : ℝ) - 1) ^ ((k + r.1 - a) + (k + c.1 - a) - (t - a)) *
              ((q : ℝ) - 1) ^ t =
              ((q : ℝ) - 1) ^ (k + r.1 - a) * ((q : ℝ) - 1) ^ (k + c.1 - a) *
              ((q : ℝ) - 1) ^ a := by
            rw [← pow_add, show (k + r.1 - a) + (k + c.1 - a) - (t - a) + t =
              (k + r.1 - a) + (k + c.1 - a) + a by omega, pow_add, pow_add]
          have hqne : ((q : ℝ) - 1) ≠ 0 := hq1.ne'
          push_cast; field_simp [hqne]
          calc _ = x (k + r.1) (k + c.1) t p *
                (terwilligerAlphaInt q n (k + r.1) (k + c.1) t p a k : ℝ) *
                (((q : ℝ) - 1) ^ ((k + r.1 - a) + (k + c.1 - a) - (t - a)) *
                  ((q : ℝ) - 1) ^ t) := by ring
            _ = _ := by rw [hpow]; ring
        · rw [terwilligerAlphaInt_def, ite_eq_right (fun h ↦ hat h.1)]; simp
      · rw [ite_eq_right hij, ite_eq_right hij]; simp
    rw [Finset.sum_congr rfl hsingle, ← Finset.sum_filter]
    have hkr : k + r.1 ≤ n := by omega
    have hkc : k + c.1 ≤ n := by omega
    rw [show (terwilligerIndexSet n).filter (fun idx ↦ idx.1 = k + r.1 ∧ idx.2.1 = k + c.1) =
        ((Finset.range (min (k + r.1) (k + c.1) + 1) ×ˢ Finset.range (n + 1)).filter
          fun tp ↦ tp.2 ≤ tp.1 ∧ (k + r.1) + (k + c.1) ≤ tp.1 + n).image
          fun tp ↦ (k + r.1, k + c.1, tp.1, tp.2) by
      ext ⟨i', j', t, p⟩
      simp only [Finset.mem_filter, mem_terwilligerIndexSet, terwilligerIndexPred_iff,
        Finset.mem_image, Finset.mem_product, Finset.mem_range]
      refine ⟨fun ⟨h1, rfl, rfl⟩ ↦ ⟨(t, p), ⟨⟨by omega, by omega⟩, h1.1, h1.2.2.2⟩, rfl⟩, ?_⟩
      rintro ⟨⟨t', p'⟩, ⟨⟨_, _⟩, h1, h2⟩, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, heq1⟩
      rcases Prod.mk.inj heq1 with ⟨rfl, heq2⟩; rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      exact ⟨⟨h1, by omega, by omega, h2⟩, rfl, rfl⟩]
    rw [Finset.sum_image fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by
          simp only [Prod.mk.injEq, true_and] at h; exact Prod.ext h.1 h.2,
      Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun t ht ↦ ?_; rw [Finset.mem_range] at ht
    rw [show Finset.range (t + 1) = (Finset.range (n + 1)).filter (fun p ↦ p ≤ t) by
      ext p; simp only [Finset.mem_range, Finset.mem_filter]; omega, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p ≤ t <;> by_cases hle : (k + r.1) + (k + c.1) ≤ t + n <;> simp [hp, hle]
  rw [hEq]
  exact Matrix.PosSemidef.smul (hM.mul_mul_conjTranspose_same W) (by positivity)

/-- If an element $\sum x_{i,j}^{t,p} M_{i,j}^{t,p}$ of the Terwilliger algebra is positive
semidefinite, then each $(a, k)$-block `terwilligerBlock q n a k x` is positive semidefinite
(Gijswijt–Schrijver–Tanaka 2006). -/
theorem posSemidef_terwilligerBlock_of_posSemidef {q n a k : ℕ}
    (hq : 3 ≤ q) (hak : a ≤ k) (hk : 2 * k ≤ n + a) {x : ℕ → ℕ → ℕ → ℕ → ℝ}
    (hM : (∑ idx ∈ terwilligerIndexSet n,
      x idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 •
        terwilligerBasis q n idx.1 idx.2.1 idx.2.2.1 idx.2.2.2).PosSemidef) :
    (terwilligerBlock q n a k x).PosSemidef :=
  (posSemidef_terwilligerBlock_iff_rat (by omega) x).mpr
    (posSemidef_terwilligerBlockRat_of_posSemidef hq hak hk hM)

/-! ### Section 3: Duality Sum-Swap Identities -/

private lemma sum_trace_block_general (n : ℕ)
    (coeff : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (x : ℕ → ℕ → ℕ → ℕ → ℝ)
    (Y : ∀ a k : ℕ, Matrix (Fin (n + a - 2 * k + 1)) (Fin (n + a - 2 * k + 1)) ℝ) :
    ∑ a ∈ Finset.range (n + 1), ∑ k ∈ Finset.Icc a ((n + a) / 2),
      ((Y a k)ᵀ * Matrix.of fun r c : Fin (n + a - 2 * k + 1) ↦
        ∑ t ∈ Finset.range (min (k + r.1) (k + c.1) + 1), ∑ p ∈ Finset.range (t + 1),
          if (k + r.1) + (k + c.1) ≤ t + n then
            coeff (k + r.1) (k + c.1) t p a k * x (k + r.1) (k + c.1) t p
          else 0).trace =
    ∑ idx ∈ terwilligerIndexSet n,
      (∑ k ∈ Finset.range (min idx.1 idx.2.1 + 1),
        ∑ a ∈ Finset.Icc (max idx.1 idx.2.1 + k - n) k,
          if h : idx.1 - k < n + a - 2 * k + 1 ∧ idx.2.1 - k < n + a - 2 * k + 1 then
            coeff idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 a k *
              Y a k ⟨idx.1 - k, h.1⟩ ⟨idx.2.1 - k, h.2⟩
          else 0) * x idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 := by
  let R := Finset.range (n + 1)
  let R4 := R ×ˢ (R ×ˢ (R ×ˢ R))
  let P6 (a k : ℕ) (idx : ℕ × ℕ × ℕ × ℕ) : Prop :=
    a ≤ k ∧ k ≤ idx.1 ∧ k ≤ idx.2.1 ∧ idx.1 + k ≤ n + a ∧ idx.2.1 + k ≤ n + a ∧
      terwilligerIndexPred n idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
  let T (a k : ℕ) (idx : ℕ × ℕ × ℕ × ℕ) : ℝ :=
    if h : P6 a k idx then
      coeff idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 a k *
        Y a k ⟨idx.1 - k, by rcases h with ⟨_, _, _, _, _, _⟩; omega⟩
          ⟨idx.2.1 - k, by rcases h with ⟨_, _, _, _, _, _⟩; omega⟩ *
        x idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
    else 0
  have hfin : ∀ {a k : ℕ}, a ≤ k → 2 * k ≤ n + a → ∀ (g : Fin (n + a - 2 * k + 1) → ℝ),
      ∑ r : Fin (n + a - 2 * k + 1), g r =
      ∑ i ∈ R, if h : k ≤ i ∧ i + k ≤ n + a then g ⟨i - k, by omega⟩ else 0 := by
    intro a k hak hk g
    rw [← Finset.sum_subset (Finset.filter_subset (fun i ↦ k ≤ i ∧ i + k ≤ n + a) R)
      fun i _ hnot ↦ dite_eq_right (fun h ↦ hnot (Finset.mem_filter.mpr ⟨‹_›, h⟩))]
    exact Finset.sum_nbij' (fun r ↦ k + r.1)
      (fun i ↦ if h : i - k < n + a - 2 * k + 1 then ⟨i - k, h⟩ else ⟨0, by omega⟩)
      (fun r _ ↦ by simp only [R, Finset.mem_filter, Finset.mem_range]; omega)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun r _ ↦ by simp only [Nat.add_sub_cancel_left, dite_eq_left r.isLt])
      (fun i hi ↦ by simp only [R, Finset.mem_filter, Finset.mem_range] at hi
                     rw [dite_eq_left (by omega)]; dsimp only; omega)
      (fun r _ ↦ by rw [dite_eq_left (by omega)]; congr 1; apply Fin.ext; simp)
  have hLHS :
      (∑ a ∈ R, ∑ k ∈ Finset.Icc a ((n + a) / 2),
        ((Y a k)ᵀ * Matrix.of fun r c : Fin (n + a - 2 * k + 1) ↦
          ∑ t ∈ Finset.range (min (k + r.1) (k + c.1) + 1), ∑ p ∈ Finset.range (t + 1),
            if (k + r.1) + (k + c.1) ≤ t + n then
              coeff (k + r.1) (k + c.1) t p a k * x (k + r.1) (k + c.1) t p
            else 0).trace) =
      ∑ ak ∈ R ×ˢ R, ∑ idx ∈ R4, T ak.1 ak.2 idx := by
    rw [Finset.sum_product]; refine Finset.sum_congr rfl fun a ha ↦ ?_; rw [Finset.mem_range] at ha
    rw [show Finset.Icc a ((n + a) / 2) = R.filter (fun k ↦ a ≤ k ∧ 2 * k ≤ n + a) by
      ext k; simp only [R, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_product]; simp_rw [Finset.sum_product]
    by_cases hka : a ≤ k ∧ 2 * k ≤ n + a
    · rw [ite_eq_left hka, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      rw [Finset.sum_comm, hfin hka.1 hka.2]
      refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_range] at hi
      by_cases hi' : k ≤ i ∧ i + k ≤ n + a
      · rw [dite_eq_left hi', hfin hka.1 hka.2]
        refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
        by_cases hj' : k ≤ j ∧ j + k ≤ n + a
        · rw [dite_eq_left hj', Finset.mul_sum,
            show Finset.range (min (k + (i - k)) (k + (j - k)) + 1) =
              R.filter (fun t ↦ t ≤ i ∧ t ≤ j) by
              ext t; simp only [R, Finset.mem_range, Finset.mem_filter]; omega, Finset.sum_filter]
          refine Finset.sum_congr rfl fun t ht ↦ ?_; rw [Finset.mem_range] at ht
          by_cases ht' : t ≤ i ∧ t ≤ j
          · rw [ite_eq_left ht', Finset.mul_sum,
              show Finset.range (t + 1) = R.filter (fun p ↦ p ≤ t) by
                ext p; simp only [R, Finset.mem_range, Finset.mem_filter]; omega, Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ ↦ ?_; dsimp only [T]
            by_cases hp : p ≤ t ∧ i + j ≤ t + n
            · rw [ite_eq_left hp.1, ite_eq_left (by omega),
                dite_eq_left ⟨hka.1, hi'.1, hj'.1, hi'.2, hj'.2, hp.1, ht'.1, ht'.2, hp.2⟩,
                show k + (i - k) = i by omega, show k + (j - k) = j by omega]; ring
            · by_cases hp1 : p ≤ t
              · rw [ite_eq_left hp1, ite_eq_right (by omega), mul_zero,
                  dite_eq_right (fun h ↦ hp ⟨hp1, h.2.2.2.2.2.2.2.2⟩)]
              · rw [ite_eq_right hp1, dite_eq_right (fun h ↦ hp1 h.2.2.2.2.2.1)]
          · rw [ite_eq_right ht']
            exact (Finset.sum_eq_zero fun _ _ ↦
              dite_eq_right (fun h ↦ ht' ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩)).symm
        · rw [dite_eq_right hj']
          exact (Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
            dite_eq_right (fun h ↦ hj' ⟨h.2.2.1, h.2.2.2.2.1⟩)).symm
      · rw [dite_eq_right hi']
        exact (Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ dite_eq_right (fun h ↦ hi' ⟨h.2.1, h.2.2.2.1⟩)).symm
    · rw [ite_eq_right hka]
      exact (Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          dite_eq_right (fun h ↦ hka ⟨h.1, by omega⟩)).symm
  have hRHS :
      (∑ idx ∈ terwilligerIndexSet n,
        (∑ k ∈ Finset.range (min idx.1 idx.2.1 + 1),
          ∑ a ∈ Finset.Icc (max idx.1 idx.2.1 + k - n) k,
            if h : idx.1 - k < n + a - 2 * k + 1 ∧ idx.2.1 - k < n + a - 2 * k + 1 then
              coeff idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 a k *
                Y a k ⟨idx.1 - k, h.1⟩ ⟨idx.2.1 - k, h.2⟩
            else 0) * x idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) =
      ∑ idx ∈ R4, ∑ ak ∈ R ×ˢ R, T ak.1 ak.2 idx := by
    rw [terwilligerIndexSet_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ⟨i, j, t, p⟩ hidx ↦ ?_
    simp only [R4, R, Finset.mem_product, Finset.mem_range] at hidx
    rw [Finset.sum_product, Finset.sum_comm]
    by_cases hpred : terwilligerIndexPred n i j t p
    · rw [ite_eq_left hpred, Finset.sum_mul,
        show Finset.range (min i j + 1) = R.filter (fun k ↦ k ≤ i ∧ k ≤ j) by
          ext k; simp only [R, Finset.mem_range, Finset.mem_filter]; omega, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
      by_cases hk' : k ≤ i ∧ k ≤ j
      · rw [ite_eq_left hk', Finset.sum_mul,
          show Finset.Icc (max i j + k - n) k =
            R.filter (fun a ↦ a ≤ k ∧ i + k ≤ n + a ∧ j + k ≤ n + a) by
            ext a; simp only [R, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega,
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ ↦ ?_; dsimp only [T]
        by_cases ha' : a ≤ k ∧ i + k ≤ n + a ∧ j + k ≤ n + a
        · rw [ite_eq_left ha', dite_eq_left (by omega),
            dite_eq_left ⟨ha'.1, hk'.1, hk'.2, ha'.2.1, ha'.2.2, hpred⟩]
        · rw [ite_eq_right ha', dite_eq_right (fun h ↦ ha' ⟨h.1, h.2.2.2.1, h.2.2.2.2.1⟩)]
      · rw [ite_eq_right hk']
        exact (Finset.sum_eq_zero fun _ _ ↦ dite_eq_right (fun h ↦ hk' ⟨h.2.1, h.2.2.1⟩)).symm
    · rw [ite_eq_right hpred]
      exact (Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        dite_eq_right (fun h ↦ hpred h.2.2.2.2.2)).symm
  rw [hLHS, hRHS, Finset.sum_comm]

/-- Duality sum-swap identity for the real Terwilliger block matrices `terwilligerBlock`. -/
theorem sum_trace_terwilligerBlock_eq (q n : ℕ) (x : ℕ → ℕ → ℕ → ℕ → ℝ)
    (Y : ∀ a k : ℕ, Matrix (Fin (n + a - 2 * k + 1)) (Fin (n + a - 2 * k + 1)) ℝ) :
    ∑ a ∈ Finset.range (n + 1), ∑ k ∈ Finset.Icc a ((n + a) / 2),
      ((Y a k)ᵀ * terwilligerBlock q n a k x).trace =
    ∑ idx ∈ terwilligerIndexSet n,
      (∑ k ∈ Finset.range (min idx.1 idx.2.1 + 1),
        ∑ a ∈ Finset.Icc (max idx.1 idx.2.1 + k - n) k,
          if h : idx.1 - k < n + a - 2 * k + 1 ∧ idx.2.1 - k < n + a - 2 * k + 1 then
            terwilligerAlpha q n idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 a k *
              Y a k ⟨idx.1 - k, h.1⟩ ⟨idx.2.1 - k, h.2⟩
          else 0) * x idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 :=
  sum_trace_block_general n (fun i j t p a k ↦ terwilligerAlpha q n i j t p a k) x Y

/-- Duality sum-swap identity for the rescaled Terwilliger block matrices `terwilligerBlockRat`. -/
theorem sum_trace_terwilligerBlockRat_eq (q n : ℕ) (x : ℕ → ℕ → ℕ → ℕ → ℝ)
    (Y : ∀ a k : ℕ, Matrix (Fin (n + a - 2 * k + 1)) (Fin (n + a - 2 * k + 1)) ℝ) :
    ∑ a ∈ Finset.range (n + 1), ∑ k ∈ Finset.Icc a ((n + a) / 2),
      ((Y a k)ᵀ * terwilligerBlockRat q n a k x).trace =
    ∑ idx ∈ terwilligerIndexSet n,
      (∑ k ∈ Finset.range (min idx.1 idx.2.1 + 1),
        ∑ a ∈ Finset.Icc (max idx.1 idx.2.1 + k - n) k,
          if h : idx.1 - k < n + a - 2 * k + 1 ∧ idx.2.1 - k < n + a - 2 * k + 1 then
            ((terwilligerAlphaInt q n idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 a k : ℝ) /
              (((q : ℝ) - 1) ^ idx.2.2.1)) *
              Y a k ⟨idx.1 - k, h.1⟩ ⟨idx.2.1 - k, h.2⟩
          else 0) * x idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 :=
  sum_trace_block_general n
    (fun i j t p a k ↦ (terwilligerAlphaInt q n i j t p a k : ℝ) / (((q : ℝ) - 1) ^ t)) x Y

/-! ### Section 4: Concrete Non-Degenerate Witnesses ($q = 3, n = 2$) -/

/-- Concrete evaluation of $\alpha_{\mathbb{Z}}(i, j, t, p; a, k)$ for $H(2, 3)$. -/
theorem terwilligerAlphaInt_three_two :
    terwilligerAlphaInt 3 2 1 1 1 1 1 1 = 1 ∧
      terwilligerAlphaInt 3 2 1 1 1 0 1 1 = -1 ∧
      terwilligerAlphaInt 3 2 0 1 0 0 0 0 = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Non-degenerate joint witness for `posSemidef_terwilligerBlock_of_posSemidef` in $H(2, 3)$:
the matrix $I + J$ lies in the Terwilliger algebra, is positive semidefinite, yields positive
semidefinite blocks $(0, 0)$ and $(1, 1)$, and has nonzero off-diagonal block entry $2$. -/
theorem exists_posSemidef_terwilligerBlock_witness :
    ∃ x : ℕ → ℕ → ℕ → ℕ → ℝ,
      (∑ idx ∈ terwilligerIndexSet 2,
        x idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 •
          terwilligerBasis 3 2 idx.1 idx.2.1 idx.2.2.1 idx.2.2.2).PosSemidef ∧
      (terwilligerBlock 3 2 0 0 x).PosSemidef ∧
      (terwilligerBlock 3 2 1 1 x).PosSemidef ∧
      terwilligerBlockRat 3 2 0 0 x ⟨0, by decide⟩ ⟨1, by decide⟩ = 2 := by
  let x : ℕ → ℕ → ℕ → ℕ → ℝ := fun i j t p ↦ if i = j ∧ j = t ∧ t = p then 2 else 1
  have hM : ∑ idx ∈ terwilligerIndexSet 2,
      x idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 •
        terwilligerBasis 3 2 idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 =
      (1 : Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℝ) + Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
    ext u v; rw [Matrix.sum_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
    set idx0 : ℕ × ℕ × ℕ × ℕ :=
      ((hammingSupport u).card, (hammingSupport v).card,
        (commonSupport u v).card, (commonNonzero u v).card)
    have hmem0 : idx0 ∈ terwilligerIndexSet 2 :=
      mem_terwilligerIndexSet.mpr (terwilligerIndexPred_of_words u v)
    rw [Finset.sum_eq_single idx0]
    · simp only [Matrix.smul_apply, smul_eq_mul, idx0, x]
      have htb : terwilligerBasis 3 2 (hammingSupport u).card (hammingSupport v).card
          (commonSupport u v).card (commonNonzero u v).card u v = 1 :=
        ite_eq_left ⟨rfl, rfl, rfl, rfl⟩
      rw [htb, mul_one]
      have heq : (u = v) ↔ ((hammingSupport u).card = (hammingSupport v).card ∧
          (hammingSupport v).card = (commonSupport u v).card ∧
          (commonSupport u v).card = (commonNonzero u v).card) := by
        rw [← hammingDist_eq_zero, hammingDist_eq_support_card]
        have hpred := terwilligerIndexPred_of_words u v
        simp only [terwilligerIndexPred_iff] at hpred; omega
      by_cases huv : u = v
      · rw [ite_eq_left huv, ite_eq_left (heq.mp huv)]; norm_num
      · rw [ite_eq_right huv, ite_eq_right (fun h ↦ huv (heq.mpr h))]; norm_num
    · intro idx _ hne; simp only [Matrix.smul_apply, smul_eq_mul, terwilligerBasis_apply_eq_ite]
      exact mul_eq_zero_of_right _ (ite_eq_right hne.symm)
    · intro hnot; exact (hnot hmem0).elim
  have hpsd : (∑ idx ∈ terwilligerIndexSet 2,
      x idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 •
        terwilligerBasis 3 2 idx.1 idx.2.1 idx.2.2.1 idx.2.2.2).PosSemidef := by
    rw [hM]
    have hJ : (Matrix.of (fun _ _ : Fin 2 → Fin 3 ↦ (1 : ℝ))).PosSemidef := by
      have heq : Matrix.of (fun _ _ : Fin 2 → Fin 3 ↦ (1 : ℝ)) =
          Matrix.vecMulVec (fun _ ↦ 1) (star fun _ ↦ (1 : ℝ)) := by
        ext _ _; simp [Matrix.vecMulVec_apply]
      rw [heq]; exact Matrix.posSemidef_vecMulVec_self_star _
    exact Matrix.PosSemidef.one.add hJ
  refine ⟨x, hpsd,
    posSemidef_terwilligerBlock_of_posSemidef (by omega) (by omega) (by omega) hpsd,
    posSemidef_terwilligerBlock_of_posSemidef (by omega) (by omega) (by omega) hpsd, ?_⟩
  simp only [terwilligerBlockRat_apply, Nat.zero_add, Nat.min_eq_left (Nat.zero_le 1),
    Finset.sum_range_one, terwilligerAlphaInt_three_two.2.2, x]
  norm_num

end AssociationScheme
