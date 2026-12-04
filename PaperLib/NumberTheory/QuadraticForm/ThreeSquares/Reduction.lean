module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.LinearCombination

/-!
# Hermite Unimodular Ternary Reduction

This module establishes Hermite's binary minimum bound, primitive column extension in
$\mathrm{SL}_3(\mathbb{Z})$, first-row unitriangular shear reduction, and Hermite's
$\mathrm{SL}_3(\mathbb{Z})$ Gram factorization $A = R^\top R$ for positive-definite symmetric
unimodular $3 \times 3$ integer matrices.

## Main declarations

- `Int.four_mul_sub_mul_ediv_sq_le`, `Int.exists_three_mul_sq_le_four_mul_sub_sq`:
  nearest-integer Euclidean remainder bound and Hermite's binary minimum inequality
  $3(ax_0^2 + 2bx_0y_0 + cy_0^2)^2 \le 4(ac - b^2)$.
- `Matrix.exists_det_eq_one_col_zero_eq`, `Matrix.exists_det_eq_one_entry_zero_zero`:
  extension of primitive vectors in $\mathbb{Z}^3$ to the first column of a matrix in
  $\mathrm{SL}_3(\mathbb{Z})$.
- `Matrix.firstRowShear`, `Matrix.det_firstRowShear`,
  `Matrix.transpose_firstRowShear_mul_self_zero_zero`,
  `Matrix.transpose_firstRowShear_mul_self_zero_ne`,
  `Matrix.transpose_firstRowShear_mul_self_ne_zero`:
  first-row unitriangular shear matrix clearing off-diagonal first-row and first-column entries.
- `Matrix.exists_dotProduct_mulVec_eq_one_of_isSymm_det_eq_one`,
  `Matrix.exists_transpose_mul_self_of_isSymm_det_eq_one`:
  existence of a unit vector $v^\top A v = 1$ and $\mathrm{SL}_3(\mathbb{Z})$ Gram factorization
  $A = R^\top R$ for positive-definite symmetric unimodular $3 \times 3$ integer matrices.
-/

@[expose] public section

section UnimodularTernaryReduction

namespace Int

/-- For any integers $z, m \in \mathbb{Z}$ with $m > 0$, the Euclidean floor quotient
$q = \lfloor (2z + m) / (2m) \rfloor$ satisfies $4(z - mq)^2 \le m^2$. -/
theorem four_mul_sub_mul_ediv_sq_le (z : ℤ) {m : ℤ} (hm : 0 < m) :
    4 * (z - m * ((2 * z + m) / (2 * m))) ^ 2 ≤ m ^ 2 := by
  have hm2 : 0 < 2 * m := by omega
  have hdiv : (2 * z + m) % (2 * m) + 2 * m * ((2 * z + m) / (2 * m)) = 2 * z + m :=
    Int.emod_add_mul_ediv (2 * z + m) (2 * m)
  have h0 : 0 ≤ (2 * z + m) % (2 * m) := Int.emod_nonneg (2 * z + m) (by omega)
  have hlt : (2 * z + m) % (2 * m) < 2 * m := Int.emod_lt_of_pos (2 * z + m) hm2
  generalize (2 * z + m) % (2 * m) = r at hdiv h0 hlt
  generalize (2 * z + m) / (2 * m) = q at hdiv ⊢
  have hsq : 4 * (z - m * q) ^ 2 = (r - m) ^ 2 := by
    calc 4 * (z - m * q) ^ 2 = (2 * (z - m * q)) ^ 2 := by ring
      _ = (r - m) ^ 2 := by congr 1; linarith
  rw [hsq]; nlinarith

/-- If $0 < \mu \le v$ and $\mu = g^2 v$ for $g \in \mathbb{N}$ and $\mu, v \in \mathbb{Z}$, then
$g = 1$. -/
theorem eq_one_of_mul_sq_le {g : ℕ} {μ val : ℤ} (hμ : 0 < μ) (hle : μ ≤ val)
    (heq : μ = (g : ℤ) ^ 2 * val) : g = 1 := by
  by_contra hg1
  rcases eq_or_ne g 0 with rfl | hg0
  · norm_num at heq; omega
  · have hg2 : (2 : ℤ) ≤ (g : ℤ) := by omega
    have hg4 : (4 : ℤ) ≤ (g : ℤ) ^ 2 := by nlinarith only [hg2]
    have h4val : 4 * val ≤ (g : ℤ) ^ 2 * val := mul_le_mul_of_nonneg_right hg4 (by omega)
    linarith

/-- If $1 = g^2 v$ for $g \in \mathbb{N}$ and $v \in \mathbb{Z}$, then $g = 1$. -/
theorem eq_one_of_sq_mul_eq_one {g : ℕ} {val : ℤ} (heq : 1 = (g : ℤ) ^ 2 * val) : g = 1 := by
  have hg1 : (g : ℤ) ^ 2 ≤ 1 := Int.le_of_dvd zero_lt_one ⟨val, heq⟩
  by_contra hne
  rcases eq_or_ne g 0 with rfl | hg0
  · norm_num at heq
  · have : (2 : ℤ) ≤ (g : ℤ) := by omega
    nlinarith

private lemma mul_gcdA_add_mul_gcdB_of_gcd_eq_one {x y : ℤ} (h : Int.gcd x y = 1) :
    x * x.gcdA y + y * x.gcdB y = 1 := by
  simpa [h] using (Int.gcd_eq_gcd_ab x y).symm

/-- Hermite's binary minimum inequality: if $ax^2 + 2bxy + cy^2 > 0$ for all nonzero
$(x, y) \in \mathbb{Z}^2$, then some nonzero $(x_0, y_0) \in \mathbb{Z}^2$ satisfies
$3(ax_0^2 + 2bx_0y_0 + cy_0^2)^2 \le 4(ac - b^2)$. -/
theorem exists_three_mul_sq_le_four_mul_sub_sq {a b c : ℤ}
    (hpos : ∀ x y : ℤ, x ≠ 0 ∨ y ≠ 0 → 0 < a * x ^ 2 + 2 * b * x * y + c * y ^ 2) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧
      3 * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) ^ 2 ≤ 4 * (a * c - b ^ 2) := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧
      a * x ^ 2 + 2 * b * x * y + c * y ^ 2 = (n : ℤ) := by
    have ha : 0 < a := by simpa using hpos 1 0 (Or.inl one_ne_zero)
    exact ⟨a.toNat, by omega, 1, 0, Or.inl one_ne_zero, by simp; omega⟩
  obtain ⟨hμ_pos, x₀, y₀, hxy₀, hμ_eq⟩ := Nat.find_spec hex
  have hμ_min_raw : ∀ x y : ℤ, x ≠ 0 ∨ y ≠ 0 →
      (Nat.find hex : ℤ) ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
    intro x y hxy
    have hq_pos := hpos x y hxy
    have hle := Nat.find_min' (m := (a * x ^ 2 + 2 * b * x * y + c * y ^ 2).toNat) hex
      ⟨by omega, x, y, hxy, by omega⟩
    omega
  generalize Nat.find hex = μ at hμ_pos hμ_eq hμ_min_raw
  have hgcd : Int.gcd x₀ y₀ = 1 := by
    obtain ⟨x₁, hx₁⟩ := Int.gcd_dvd_left x₀ y₀
    obtain ⟨y₁, hy₁⟩ := Int.gcd_dvd_right x₀ y₀
    generalize Int.gcd x₀ y₀ = g at hx₁ hy₁
    have hxy₁ : x₁ ≠ 0 ∨ y₁ ≠ 0 :=
      hxy₀.imp (fun hx0 h ↦ hx0 (by rw [hx₁, h, mul_zero]))
        (fun hy0 h ↦ hy0 (by rw [hy₁, h, mul_zero]))
    have hscale : (μ : ℤ) = (g : ℤ) ^ 2 * (a * x₁ ^ 2 + 2 * b * x₁ * y₁ + c * y₁ ^ 2) := by
      rw [← hμ_eq, hx₁, hy₁]; ring
    exact eq_one_of_mul_sq_le (by exact_mod_cast hμ_pos) (hμ_min_raw x₁ y₁ hxy₁) hscale
  have hbez := mul_gcdA_add_mul_gcdB_of_gcd_eq_one hgcd
  generalize x₀.gcdA y₀ = u at hbez
  generalize x₀.gcdB y₀ = v at hbez
  let b' := -a * x₀ * v + b * (x₀ * u - y₀ * v) + c * y₀ * u
  let c' := a * v ^ 2 - 2 * b * u * v + c * u ^ 2
  let q := (2 * -b' + (μ : ℤ)) / (2 * (μ : ℤ))
  have hq : 4 * (-b' - (μ : ℤ) * q) ^ 2 ≤ (μ : ℤ) ^ 2 :=
    four_mul_sub_mul_ediv_sq_le (-b') (by exact_mod_cast hμ_pos)
  let x := x₀ * q - v
  let y := y₀ * q + u
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h0
    have h2 : x₀ * y - y₀ * x = x₀ * u + y₀ * v := by dsimp only [x, y]; ring
    rw [h0.1, h0.2, hbez] at h2; norm_num at h2
  have hmin := hμ_min_raw x y hxy
  have hquad : a * x ^ 2 + 2 * b * x * y + c * y ^ 2 = (μ : ℤ) * q ^ 2 + 2 * b' * q + c' := by
    rw [← hμ_eq]; dsimp only [x, y, b', c']; ring
  have hdet : (μ : ℤ) * c' - b' ^ 2 = a * c - b ^ 2 := by
    have hdet0 : (a * x₀ ^ 2 + 2 * b * x₀ * y₀ + c * y₀ ^ 2) * c' - b' ^ 2 =
        (a * c - b ^ 2) * (x₀ * u + y₀ * v) ^ 2 := by dsimp only [b', c']; ring
    rwa [hμ_eq, hbez, one_pow, mul_one] at hdet0
  have hcomp : (μ : ℤ) * ((μ : ℤ) * q ^ 2 + 2 * b' * q + c') =
      (-b' - (μ : ℤ) * q) ^ 2 + ((μ : ℤ) * c' - b' ^ 2) := by ring
  refine ⟨x₀, y₀, hxy₀, ?_⟩
  rw [hμ_eq]
  have hμ_int : (0 : ℤ) < (μ : ℤ) := by exact_mod_cast hμ_pos
  nlinarith [hmin, hquad, hdet, hcomp, hq]

end Int

namespace Matrix

/-- For $A, P \in \mathrm{M}_3(\mathbb{Z})$ and $w \in \mathbb{Z}^3$, the quadratic evaluation
$w^\top (P^\top A P) w$ equals $(Pw)^\top A (Pw)$. -/
theorem dotProduct_congr_transpose_mul_mul (A P : Matrix (Fin 3) (Fin 3) ℤ) (w : Fin 3 → ℤ) :
    dotProduct w ((Pᵀ * A * P).mulVec w) = dotProduct (P.mulVec w) (A.mulVec (P.mulVec w)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.transpose_transpose]

/-- For $A, P \in \mathrm{M}_3(\mathbb{Z})$, if $A$ is symmetric, then $P^\top A P$ is symmetric. -/
theorem isSymm_transpose_mul_mul {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : A.IsSymm)
    (P : Matrix (Fin 3) (Fin 3) ℤ) : (Pᵀ * A * P).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hA.eq, Matrix.mul_assoc]

/-- For $P \in \mathrm{M}_3(\mathbb{Z})$ with $\det P = 1$ and nonzero $w \in \mathbb{Z}^3$,
$Pw \ne 0$. -/
theorem mulVec_ne_zero_of_det_eq_one {P : Matrix (Fin 3) (Fin 3) ℤ} (hdet : P.det = 1)
    {w : Fin 3 → ℤ} (hw : w ≠ 0) : P.mulVec w ≠ 0 := by
  intro h0
  have hadj : P.adjugate.mulVec (P.mulVec w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hdet, one_smul, Matrix.one_mulVec]
  rw [h0, Matrix.mulVec_zero] at hadj
  exact hw hadj.symm

/-- For $A \in \mathrm{M}_3(\mathbb{Z})$ and $v \in \mathbb{Z}^3$ with $g = \gcd(v_0, v_1, v_2)$,
there exists $w \in \mathbb{Z}^3$ such that $v = g w$ and $v^\top A v = g^2 (w^\top A w)$. -/
theorem exists_smul_and_dotProduct_eq_gcd_sq_mul (A : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 3 → ℤ) :
    ∃ w : Fin 3 → ℤ, v = (Int.gcd (Int.gcd (v 0) (v 1)) (v 2) : ℤ) • w ∧
      dotProduct v (A.mulVec v) =
        (Int.gcd (Int.gcd (v 0) (v 1)) (v 2) : ℤ) ^ 2 * dotProduct w (A.mulVec w) := by
  have hd0 : (Int.gcd (Int.gcd (v 0) (v 1)) (v 2) : ℤ) ∣ v 0 :=
    dvd_trans (Int.gcd_dvd_left (Int.gcd (v 0) (v 1) : ℤ) (v 2)) (Int.gcd_dvd_left (v 0) (v 1))
  have hd1 : (Int.gcd (Int.gcd (v 0) (v 1)) (v 2) : ℤ) ∣ v 1 :=
    dvd_trans (Int.gcd_dvd_left (Int.gcd (v 0) (v 1) : ℤ) (v 2)) (Int.gcd_dvd_right (v 0) (v 1))
  have hd2 : (Int.gcd (Int.gcd (v 0) (v 1)) (v 2) : ℤ) ∣ v 2 :=
    Int.gcd_dvd_right (Int.gcd (v 0) (v 1) : ℤ) (v 2)
  generalize Int.gcd (Int.gcd (v 0) (v 1)) (v 2) = g at hd0 hd1 hd2 ⊢
  obtain ⟨w₀, hw₀⟩ := hd0; obtain ⟨w₁, hw₁⟩ := hd1; obtain ⟨w₂, hw₂⟩ := hd2
  let w : Fin 3 → ℤ := ![w₀, w₁, w₂]
  have hv_eq : v = (g : ℤ) • w := by
    ext i; fin_cases i <;> simp [w, hw₀, hw₁, hw₂]
  refine ⟨w, hv_eq, ?_⟩
  rw [hv_eq, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

/-- Every primitive vector $v \in \mathbb{Z}^3$ ($\gcd(\gcd(v_0, v_1), v_2) = 1$) extends to the
first column of a matrix $P \in \mathrm{SL}_3(\mathbb{Z})$. -/
theorem exists_det_eq_one_col_zero_eq {v : Fin 3 → ℤ}
    (hg : Int.gcd (Int.gcd (v 0) (v 1)) (v 2) = 1) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ, P.det = 1 ∧ ∀ i : Fin 3, P i 0 = v i := by
  rcases eq_or_ne (Int.gcd (v 0) (v 1)) 0 with hg0 | hg0
  · have hv01 : v 0 = 0 ∧ v 1 = 0 := Int.gcd_eq_zero_iff.mp hg0
    have hv2 : Int.natAbs (v 2) = 1 := by simpa [hg0] using hg
    let P : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![0, 1, 0], ![0, 0, v 2], ![v 2, 0, 0]]
    refine ⟨P, ?_, fun i ↦ by fin_cases i <;> simp [P, hv01.1, hv01.2]⟩
    rw [Matrix.det_fin_three]
    simp only [P, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsq : v 2 ^ 2 = 1 := by rw [← Int.natAbs_sq, hv2, Nat.cast_one, one_pow]
    linarith [show v 2 * v 2 = v 2 ^ 2 by ring]
  · have hd0 : (Int.gcd (v 0) (v 1) : ℤ) ∣ v 0 := Int.gcd_dvd_left (v 0) (v 1)
    have hd1 : (Int.gcd (v 0) (v 1) : ℤ) ∣ v 1 := Int.gcd_dvd_right (v 0) (v 1)
    have hg_eq : Int.gcd (Int.gcd (v 0) (v 1) : ℤ) (v 2) = 1 := hg
    have hmul_raw : ∀ x' y' : ℤ, Int.gcd ((Int.gcd (v 0) (v 1) : ℤ) * x')
        ((Int.gcd (v 0) (v 1) : ℤ) * y') = Int.gcd (v 0) (v 1) * Int.gcd x' y' := by
      intro x' y'
      simpa [Int.natAbs_natCast] using Int.gcd_mul_left (Int.gcd (v 0) (v 1) : ℤ) x' y'
    generalize hg_def : Int.gcd (v 0) (v 1) = g at hg0 hd0 hd1 hg_eq hmul_raw
    obtain ⟨x', hx'⟩ := hd0; obtain ⟨y', hy'⟩ := hd1
    have hgcd_xy : Int.gcd x' y' = 1 := by
      have hmul := hmul_raw x' y'
      rw [← hx', ← hy', hg_def] at hmul
      exact (Nat.mul_right_inj hg0).mp (by simpa using hmul.symm)
    have hbez1 := Int.mul_gcdA_add_mul_gcdB_of_gcd_eq_one hgcd_xy
    have hbez2 := Int.mul_gcdA_add_mul_gcdB_of_gcd_eq_one hg_eq
    generalize x'.gcdA y' = u at hbez1; generalize x'.gcdB y' = w at hbez1
    generalize (g : ℤ).gcdA (v 2) = s at hbez2; generalize (g : ℤ).gcdB (v 2) = t at hbez2
    let P : Matrix (Fin 3) (Fin 3) ℤ :=
      Matrix.of ![![v 0, -w, -x' * t], ![v 1, u, -y' * t], ![v 2, 0, s]]
    refine ⟨P, ?_, fun i ↦ by fin_cases i <;> simp [P]⟩
    rw [Matrix.det_fin_three]
    simp only [P, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hx', hy']
    calc (g : ℤ) * x' * u * s - (g : ℤ) * x' * (-y' * t) * 0 -
        -w * ((g : ℤ) * y') * s + -w * (-y' * t) * v 2 +
        -x' * t * ((g : ℤ) * y') * 0 - -x' * t * u * v 2
      _ = ((g : ℤ) * s + v 2 * t) * (x' * u + y' * w) := by ring
      _ = 1 := by rw [hbez2, hbez1, mul_one]

/-- For $A \in \mathrm{M}_3(\mathbb{Z})$, $v \in \mathbb{Z}^3$, and $m \in \mathbb{Z}$ with
$v^\top A v = m$ and $\gcd(v_0, v_1, v_2) = 1$, some $P \in \mathrm{SL}_3(\mathbb{Z})$ has first
column $v$ and satisfies $(P^\top A P)_{0, 0} = m$. -/
theorem exists_det_eq_one_entry_zero_zero {A : Matrix (Fin 3) (Fin 3) ℤ} {v : Fin 3 → ℤ} {m : ℤ}
    (hm : dotProduct v (A.mulVec v) = m)
    (hg : Int.gcd (Int.gcd (v 0) (v 1)) (v 2) = 1) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ,
      P.det = 1 ∧ (∀ i : Fin 3, P i 0 = v i) ∧ (Pᵀ * A * P) 0 0 = m := by
  obtain ⟨P, hP_det, hP_col⟩ := exists_det_eq_one_col_zero_eq hg
  refine ⟨P, hP_det, hP_col, ?_⟩
  let e0 : Fin 3 → ℤ := ![1, 0, 0]
  have hPe0 : P.mulVec e0 = v := by
    ext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, e0, hP_col i]
  have hquad0 : dotProduct e0 ((Pᵀ * A * P).mulVec e0) = (Pᵀ * A * P) 0 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, e0]
  rw [← hquad0, dotProduct_congr_transpose_mul_mul, hPe0, hm]

/-- The upper unitriangular $3 \times 3$ shear matrix associated to $A \in \mathrm{M}_3(\mathbb{Z})$
with first row $(1, -A_{0, 1}, -A_{0, 2})$, clearing the first-row and first-column off-diagonal
entries under symmetric congruence when $A_{0, 0} = 1$. -/
def firstRowShear (A : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![1, -A 0 1, -A 0 2], ![0, 1, 0], ![0, 0, 1]]

/-- Defining formula for `Matrix.firstRowShear`. -/
theorem firstRowShear_def (A : Matrix (Fin 3) (Fin 3) ℤ) :
    A.firstRowShear = Matrix.of ![![1, -A 0 1, -A 0 2], ![0, 1, 0], ![0, 0, 1]] := rfl

/-- Every diagonal entry of `Matrix.firstRowShear A` equals $1$. -/
@[simp, grind =] theorem firstRowShear_diag (A : Matrix (Fin 3) (Fin 3) ℤ) (i : Fin 3) :
    A.firstRowShear i i = 1 := by fin_cases i <;> rfl

/-- The $(0, 1)$ entry of `Matrix.firstRowShear A` is $-A_{0, 1}$. -/
@[simp, grind =] theorem firstRowShear_zero_one (A : Matrix (Fin 3) (Fin 3) ℤ) :
    A.firstRowShear 0 1 = -A 0 1 := rfl

/-- The $(0, 2)$ entry of `Matrix.firstRowShear A` is $-A_{0, 2}$. -/
@[simp, grind =] theorem firstRowShear_zero_two (A : Matrix (Fin 3) (Fin 3) ℤ) :
    A.firstRowShear 0 2 = -A 0 2 := rfl

/-- The $(1, 0)$ entry of `Matrix.firstRowShear A` is $0$. -/
@[simp, grind =] theorem firstRowShear_one_zero (A : Matrix (Fin 3) (Fin 3) ℤ) :
    A.firstRowShear 1 0 = 0 := rfl

/-- The $(1, 2)$ entry of `Matrix.firstRowShear A` is $0$. -/
@[simp, grind =] theorem firstRowShear_one_two (A : Matrix (Fin 3) (Fin 3) ℤ) :
    A.firstRowShear 1 2 = 0 := rfl

/-- The $(2, 0)$ entry of `Matrix.firstRowShear A` is $0$. -/
@[simp, grind =] theorem firstRowShear_two_zero (A : Matrix (Fin 3) (Fin 3) ℤ) :
    A.firstRowShear 2 0 = 0 := rfl

/-- The $(2, 1)$ entry of `Matrix.firstRowShear A` is $0$. -/
@[simp, grind =] theorem firstRowShear_two_one (A : Matrix (Fin 3) (Fin 3) ℤ) :
    A.firstRowShear 2 1 = 0 := rfl

/-- For $A \in \mathrm{M}_3(\mathbb{Z})$, `Matrix.firstRowShear` of $A$ has determinant $1$. -/
@[simp, grind =] theorem det_firstRowShear (A : Matrix (Fin 3) (Fin 3) ℤ) :
    A.firstRowShear.det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [Fin.isValue, firstRowShear_diag, firstRowShear_one_zero,
    firstRowShear_two_zero, firstRowShear_two_one]
  ring

/-- For $A \in \mathrm{M}_3(\mathbb{Z})$ with $A_{0, 0} = 1$, if $S$ is `Matrix.firstRowShear` of
$A$, then $(S^\top A S)_{0, 0} = 1$. -/
theorem transpose_firstRowShear_mul_self_zero_zero {A : Matrix (Fin 3) (Fin 3) ℤ}
    (h00 : A 0 0 = 1) :
    (A.firstRowShearᵀ * A * A.firstRowShear) 0 0 = 1 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Fin.isValue,
    firstRowShear_diag, firstRowShear_one_zero, firstRowShear_two_zero, h00]; ring

/-- For $A \in \mathrm{M}_3(\mathbb{Z})$ with $A_{0, 0} = 1$ and nonzero $j \in \mathrm{Fin}\,3$,
if $S$ is `Matrix.firstRowShear` of $A$, then $(S^\top A S)_{0, j} = 0$. -/
theorem transpose_firstRowShear_mul_self_zero_ne {A : Matrix (Fin 3) (Fin 3) ℤ}
    (h00 : A 0 0 = 1) {j : Fin 3} (hj : j ≠ 0) :
    (A.firstRowShearᵀ * A * A.firstRowShear) 0 j = 0 := by
  fin_cases j
  · exact (hj rfl).elim
  · simp only [Fin.mk_one, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Fin.isValue, firstRowShear_diag, firstRowShear_zero_one, firstRowShear_one_zero,
      firstRowShear_two_zero, firstRowShear_two_one, h00]; ring
  · simp only [Fin.reduceFinMk, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Fin.isValue, firstRowShear_diag, firstRowShear_zero_two, firstRowShear_one_zero,
      firstRowShear_one_two, firstRowShear_two_zero, h00]; ring

/-- For symmetric $A \in \mathrm{M}_3(\mathbb{Z})$ with $A_{0, 0} = 1$ and nonzero
$i \in \mathrm{Fin}\,3$, if $S$ is `Matrix.firstRowShear` of $A$, then $(S^\top A S)_{i, 0} = 0$. -/
theorem transpose_firstRowShear_mul_self_ne_zero {A : Matrix (Fin 3) (Fin 3) ℤ}
    (hA : A.IsSymm) (h00 : A 0 0 = 1) {i : Fin 3} (hi : i ≠ 0) :
    (A.firstRowShearᵀ * A * A.firstRowShear) i 0 = 0 := by
  rw [(isSymm_transpose_mul_mul hA A.firstRowShear).apply 0 i]
  exact transpose_firstRowShear_mul_self_zero_ne h00 hi

/-- Every symmetric $A \in \mathrm{M}_3(\mathbb{Z})$ with $\det A = 1$ satisfying $w^\top A w > 0$
for all nonzero $w \in \mathbb{Z}^3$ admits $v \in \mathbb{Z}^3$ with $v^\top A v = 1$. -/
theorem exists_dotProduct_mulVec_eq_one_of_isSymm_det_eq_one {A : Matrix (Fin 3) (Fin 3) ℤ}
    (hA : A.IsSymm) (hpos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < dotProduct v (A.mulVec v))
    (hdet : A.det = 1) :
    ∃ v : Fin 3 → ℤ, dotProduct v (A.mulVec v) = 1 := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ dotProduct v (A.mulVec v) = (n : ℤ) := by
    let e0 : Fin 3 → ℤ := ![1, 0, 0]
    have he0 : e0 ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
    have hq0 : 0 < dotProduct e0 (A.mulVec e0) := hpos e0 he0
    exact ⟨(dotProduct e0 (A.mulVec e0)).toNat, by omega, e0, he0, by omega⟩
  obtain ⟨hμ_pos, v₀, hv₀, hμ_eq⟩ := Nat.find_spec hex
  have hμ_min_raw : ∀ v : Fin 3 → ℤ, v ≠ 0 → (Nat.find hex : ℤ) ≤ dotProduct v (A.mulVec v) := by
    intro v hv
    have hq_pos := hpos v hv
    have hle := Nat.find_min' (m := (dotProduct v (A.mulVec v)).toNat) hex
      ⟨by omega, v, hv, by omega⟩
    omega
  generalize Nat.find hex = μ at hμ_pos hμ_eq hμ_min_raw
  have hgcd : Int.gcd (Int.gcd (v₀ 0) (v₀ 1)) (v₀ 2) = 1 := by
    obtain ⟨w, hv_eq, hscale⟩ := exists_smul_and_dotProduct_eq_gcd_sq_mul A v₀
    have hw_ne : w ≠ 0 := fun h ↦ hv₀ (by rw [hv_eq, h, smul_zero])
    rw [hμ_eq] at hscale
    exact Int.eq_one_of_mul_sq_le (by exact_mod_cast hμ_pos) (hμ_min_raw w hw_ne) hscale
  obtain ⟨P, hP_det, _, hB_00⟩ := exists_det_eq_one_entry_zero_zero hμ_eq hgcd
  set B := Pᵀ * A * P
  have hB_symm : B.IsSymm := isSymm_transpose_mul_mul hA P
  have hB_det : B.det = 1 := by simp [B, Matrix.det_mul, Matrix.det_transpose, hP_det, hdet]
  have hB10 : B 1 0 = B 0 1 := hB_symm.apply 0 1
  have hB20 : B 2 0 = B 0 2 := hB_symm.apply 0 2
  have hB21 : B 2 1 = B 1 2 := hB_symm.apply 1 2
  let α₂ := (μ : ℤ) * B 1 1 - B 0 1 ^ 2
  let β₂ := (μ : ℤ) * B 1 2 - B 0 1 * B 0 2
  let γ₂ := (μ : ℤ) * B 2 2 - B 0 2 ^ 2
  have hschur : ∀ w : Fin 3 → ℤ, (μ : ℤ) * dotProduct w (B.mulVec w) =
      ((μ : ℤ) * w 0 + B 0 1 * w 1 + B 0 2 * w 2) ^ 2 +
        (α₂ * w 1 ^ 2 + 2 * β₂ * w 1 * w 2 + γ₂ * w 2 ^ 2) := by
    intro w
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hB_00, hB10, hB20, hB21,
      α₂, β₂, γ₂]
    ring
  have hschur_det : α₂ * γ₂ - β₂ ^ 2 = (μ : ℤ) := by
    have hdet_exp := Matrix.det_fin_three B
    rw [hB_det, hB_00, hB10, hB20, hB21] at hdet_exp
    dsimp only [α₂, β₂, γ₂]
    linear_combination -(μ : ℤ) * hdet_exp
  have hschur_pos : ∀ y z : ℤ, y ≠ 0 ∨ z ≠ 0 → 0 < α₂ * y ^ 2 + 2 * β₂ * y * z + γ₂ * z ^ 2 := by
    intro y z hyz
    let w : Fin 3 → ℤ := ![-(B 0 1 * y + B 0 2 * z), (μ : ℤ) * y, (μ : ℤ) * z]
    have hw_ne : w ≠ 0 := by
      rcases hyz with hy | hz
      · exact fun h ↦ mul_ne_zero (by exact_mod_cast hμ_pos.ne') hy (congr_fun h 1)
      · exact fun h ↦ mul_ne_zero (by exact_mod_cast hμ_pos.ne') hz (congr_fun h 2)
    have hBw_pos : 0 < dotProduct w (B.mulVec w) := by
      rw [dotProduct_congr_transpose_mul_mul]
      exact hpos (P.mulVec w) (mulVec_ne_zero_of_det_eq_one hP_det hw_ne)
    have hsw : (μ : ℤ) * dotProduct w (B.mulVec w) =
        (μ : ℤ) ^ 2 * (α₂ * y ^ 2 + 2 * β₂ * y * z + γ₂ * z ^ 2) := by
      have h := hschur w
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have hμ_int : (0 : ℤ) < (μ : ℤ) := by exact_mod_cast hμ_pos
    nlinarith
  obtain ⟨y, z, hyz, h2d⟩ := Int.exists_three_mul_sq_le_four_mul_sub_sq hschur_pos
  let q := (2 * -(B 0 1 * y + B 0 2 * z) + (μ : ℤ)) / (2 * (μ : ℤ))
  have hq : 4 * (-(B 0 1 * y + B 0 2 * z) - (μ : ℤ) * q) ^ 2 ≤ (μ : ℤ) ^ 2 :=
    Int.four_mul_sub_mul_ediv_sq_le (-(B 0 1 * y + B 0 2 * z)) (by exact_mod_cast hμ_pos)
  let w : Fin 3 → ℤ := ![q, y, z]
  have hw_ne : w ≠ 0 := by
    rcases hyz with hy | hz
    · exact fun h ↦ hy (congr_fun h 1)
    · exact fun h ↦ hz (congr_fun h 2)
  have hBw_ge : (μ : ℤ) ≤ dotProduct w (B.mulVec w) := by
    rw [dotProduct_congr_transpose_mul_mul]
    exact hμ_min_raw (P.mulVec w) (mulVec_ne_zero_of_det_eq_one hP_det hw_ne)
  have hsw := hschur w
  simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsw
  have hq' : 4 * ((μ : ℤ) * q + B 0 1 * y + B 0 2 * z) ^ 2 ≤ (μ : ℤ) ^ 2 := by
    linarith [hq, show (-(B 0 1 * y + B 0 2 * z) - (μ : ℤ) * q) ^ 2 =
      ((μ : ℤ) * q + B 0 1 * y + B 0 2 * z) ^ 2 by ring]
  have hμ1 : μ = 1 := by
    have hμ_int : (1 : ℤ) ≤ (μ : ℤ) := by exact_mod_cast hμ_pos
    generalize α₂ * y ^ 2 + 2 * β₂ * y * z + γ₂ * z ^ 2 = s₂ at h2d hsw
    generalize (μ : ℤ) * q + B 0 1 * y + B 0 2 * z = r₀ at hsw hq'
    generalize dotProduct w (B.mulVec w) = bw at hBw_ge hsw
    rw [hschur_det] at h2d
    have h3μ2 : 3 * (μ : ℤ) ^ 2 ≤ 4 * s₂ := by nlinarith only [hμ_int, hBw_ge, hsw, hq']
    have h27 : 27 * (μ : ℤ) ^ 4 ≤ 64 * (μ : ℤ) := by nlinarith only [h3μ2, h2d]
    by_contra hne
    have h2 : (2 : ℤ) ≤ (μ : ℤ) := by omega
    have hsq4 : (4 : ℤ) ≤ (μ : ℤ) ^ 2 := by nlinarith only [h2]
    have hcube8 : (8 : ℤ) ≤ (μ : ℤ) ^ 3 := by
      have h3 : (μ : ℤ) ^ 3 = (μ : ℤ) * (μ : ℤ) ^ 2 := by ring
      nlinarith only [h2, hsq4, h3]
    have h4 : 27 * (μ : ℤ) ^ 4 = (μ : ℤ) * (27 * (μ : ℤ) ^ 3) := by ring
    nlinarith only [h2, h27, h4, hcube8]
  exact ⟨v₀, by simpa [hμ1] using hμ_eq⟩

/-- Every symmetric $A \in \mathrm{M}_3(\mathbb{Z})$ with $\det A = 1$ and $v^\top A v > 0$ for all
nonzero $v \in \mathbb{Z}^3$ admits $R \in \mathrm{SL}_3(\mathbb{Z})$ with $R^\top R = A$. -/
theorem exists_transpose_mul_self_of_isSymm_det_eq_one {A : Matrix (Fin 3) (Fin 3) ℤ}
    (hA : A.IsSymm) (hpos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < dotProduct v (A.mulVec v))
    (hdet : A.det = 1) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℤ, R.det = 1 ∧ Rᵀ * R = A := by
  obtain ⟨v₀, hv₀_eq⟩ := exists_dotProduct_mulVec_eq_one_of_isSymm_det_eq_one hA hpos hdet
  have hgcd₀ : Int.gcd (Int.gcd (v₀ 0) (v₀ 1)) (v₀ 2) = 1 := by
    obtain ⟨w, _, hscale⟩ := exists_smul_and_dotProduct_eq_gcd_sq_mul A v₀
    rw [hv₀_eq] at hscale
    exact Int.eq_one_of_sq_mul_eq_one hscale
  obtain ⟨P₁, hP₁_det, _, hA₁_00⟩ := exists_det_eq_one_entry_zero_zero hv₀_eq hgcd₀
  set A₁ := P₁ᵀ * A * P₁
  have hA₁_symm : A₁.IsSymm := isSymm_transpose_mul_mul hA P₁
  let S₁ := A₁.firstRowShear
  have hS₁_det : S₁.det = 1 := A₁.det_firstRowShear
  have hA₂_00 : (S₁ᵀ * A₁ * S₁) 0 0 = 1 := transpose_firstRowShear_mul_self_zero_zero hA₁_00
  have hA₂_01 : (S₁ᵀ * A₁ * S₁) 0 1 = 0 :=
    transpose_firstRowShear_mul_self_zero_ne hA₁_00 (by decide)
  have hA₂_02 : (S₁ᵀ * A₁ * S₁) 0 2 = 0 :=
    transpose_firstRowShear_mul_self_zero_ne hA₁_00 (by decide)
  have hA₂_10 : (S₁ᵀ * A₁ * S₁) 1 0 = 0 :=
    transpose_firstRowShear_mul_self_ne_zero hA₁_symm hA₁_00 (by decide)
  have hA₂_20 : (S₁ᵀ * A₁ * S₁) 2 0 = 0 :=
    transpose_firstRowShear_mul_self_ne_zero hA₁_symm hA₁_00 (by decide)
  set A₂ := S₁ᵀ * A₁ * S₁
  have hA₂_symm : A₂.IsSymm := isSymm_transpose_mul_mul hA₁_symm S₁
  have hA₂_det : A₂.det = 1 := by
    simp [A₂, A₁, Matrix.det_mul, Matrix.det_transpose, hS₁_det, hP₁_det, hdet]
  have hA₂_21 : A₂ 2 1 = A₂ 1 2 := hA₂_symm.apply 1 2
  have hdet2 : A₂ 1 1 * A₂ 2 2 - A₂ 1 2 ^ 2 = 1 := by
    have h3 : A₂.det = A₂ 1 1 * A₂ 2 2 - A₂ 1 2 ^ 2 := by
      rw [Matrix.det_fin_three, hA₂_00, hA₂_01, hA₂_02, hA₂_10, hA₂_20, hA₂_21]; ring
    linarith [h3, hA₂_det]
  have hpos2 : ∀ x y : ℤ, x ≠ 0 ∨ y ≠ 0 →
      0 < A₂ 1 1 * x ^ 2 + 2 * A₂ 1 2 * x * y + A₂ 2 2 * y ^ 2 := by
    intro x y hxy
    let w : Fin 3 → ℤ := ![0, x, y]
    have hw_ne : w ≠ 0 := by
      rcases hxy with hx | hy
      · exact fun h ↦ hx (congr_fun h 1)
      · exact fun h ↦ hy (congr_fun h 2)
    have hAw : 0 < dotProduct w (A₂.mulVec w) := by
      rw [dotProduct_congr_transpose_mul_mul, dotProduct_congr_transpose_mul_mul]
      exact hpos _
        (mulVec_ne_zero_of_det_eq_one hP₁_det (mulVec_ne_zero_of_det_eq_one hS₁_det hw_ne))
    have hexp : dotProduct w (A₂.mulVec w) =
        A₂ 1 1 * x ^ 2 + 2 * A₂ 1 2 * x * y + A₂ 2 2 * y ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, w, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, hA₂_00, hA₂_01, hA₂_02, hA₂_10, hA₂_20, hA₂_21]
      ring
    linarith
  obtain ⟨x, y, hxy, hsq2⟩ := Int.exists_three_mul_sq_le_four_mul_sub_sq hpos2
  have hpos_xy := hpos2 x y hxy
  have hval1 : A₂ 1 1 * x ^ 2 + 2 * A₂ 1 2 * x * y + A₂ 2 2 * y ^ 2 = 1 := by
    rw [hdet2] at hsq2; nlinarith
  have hgcd2 : Int.gcd x y = 1 := by
    obtain ⟨x', hx'⟩ := Int.gcd_dvd_left x y
    obtain ⟨y', hy'⟩ := Int.gcd_dvd_right x y
    generalize Int.gcd x y = g at hx' hy'
    have hscale : (1 : ℤ) =
        (g : ℤ) ^ 2 * (A₂ 1 1 * x' ^ 2 + 2 * A₂ 1 2 * x' * y' + A₂ 2 2 * y' ^ 2) := by
      rw [← hval1, hx', hy']; ring
    exact Int.eq_one_of_sq_mul_eq_one hscale
  have hbez := Int.mul_gcdA_add_mul_gcdB_of_gcd_eq_one hgcd2
  generalize x.gcdA y = u at hbez; generalize x.gcdB y = v at hbez
  let P₂ : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 0, 0], ![0, x, -v], ![0, y, u]]
  have hP₂_det : P₂.det = 1 := by
    rw [Matrix.det_fin_three]; simp only [P₂, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; linarith [hbez]
  set A₃ := P₂ᵀ * A₂ * P₂
  have hA₃_symm : A₃.IsSymm := isSymm_transpose_mul_mul hA₂_symm P₂
  have hA₃_entries : A₃ 0 0 = 1 ∧ A₃ 0 1 = 0 ∧ A₃ 0 2 = 0 ∧ A₃ 1 1 = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [A₃, P₂, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hA₂_00, hA₂_01, hA₂_02, hA₂_10, hA₂_20]; ring
    · simp only [A₃, P₂, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hA₂_00, hA₂_01, hA₂_02, hA₂_10, hA₂_20]; ring
    · simp only [A₃, P₂, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hA₂_00, hA₂_01, hA₂_02, hA₂_10, hA₂_20]; ring
    · simp only [A₃, P₂, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hA₂_01, hA₂_02, hA₂_10, hA₂_20, hA₂_21]; linarith [hval1]
  let S₂ : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 0, 0], ![0, 1, -A₃ 1 2], ![0, 0, 1]]
  have hS₂_det : S₂.det = 1 := by rw [Matrix.det_fin_three]; simp [S₂]
  set Q := P₁ * S₁ * P₂ * S₂
  have hQ_det : Q.det = 1 := by simp [Q, Matrix.det_mul, hP₁_det, hS₁_det, hP₂_det, hS₂_det]
  have hA₃_10 : A₃ 1 0 = 0 := (hA₃_symm.apply 0 1).trans hA₃_entries.2.1
  have hA₃_20 : A₃ 2 0 = 0 := (hA₃_symm.apply 0 2).trans hA₃_entries.2.2.1
  have hA₃_21 : A₃ 2 1 = A₃ 1 2 := hA₃_symm.apply 1 2
  set A₄ := S₂ᵀ * A₃ * S₂
  have hA₄_eq : Qᵀ * A * Q = A₄ := by
    simp only [Q, A₄, A₃, A₂, A₁, Matrix.transpose_mul, Matrix.mul_assoc]
  have hA₄_det : A₄.det = 1 := by
    rw [← hA₄_eq]; simp [Matrix.det_mul, Matrix.det_transpose, hQ_det, hdet]
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21⟩ :
      A₄ 0 0 = 1 ∧ A₄ 0 1 = 0 ∧ A₄ 0 2 = 0 ∧ A₄ 1 0 = 0 ∧ A₄ 1 1 = 1 ∧
      A₄ 1 2 = 0 ∧ A₄ 2 0 = 0 ∧ A₄ 2 1 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [A₄, S₂, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hA₃_entries.1, hA₃_entries.2.1, hA₃_entries.2.2.1, hA₃_entries.2.2.2,
        hA₃_10, hA₃_20, hA₃_21] <;> ring
  have h22 : A₄ 2 2 = 1 := by
    have hdet4 : A₄.det = A₄ 2 2 := by
      rw [Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21]; ring
    linarith [hdet4, hA₄_det]
  have hA₄_one : A₄ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  set R := Q.adjugate
  have hQR : Q * R = 1 := by simp [R, Matrix.mul_adjugate, hQ_det]
  have hR_det : R.det = 1 := by simpa [Matrix.det_mul, hQ_det] using congr_arg Matrix.det hQR
  refine ⟨R, hR_det, ?_⟩
  have hQAQ : Qᵀ * A * Q = 1 := hA₄_eq.trans hA₄_one
  calc Rᵀ * R = Rᵀ * (Qᵀ * A * Q) * R := by rw [hQAQ, Matrix.mul_one]
    _ = (Q * R)ᵀ * A * (Q * R) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = A := by rw [hQR, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

end Matrix

end UnimodularTernaryReduction
