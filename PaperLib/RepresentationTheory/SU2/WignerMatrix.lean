module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Star.Int

/-!
# Wigner Small-$d$ and Big-$D$ Rotation Matrices

This module defines the Wigner small-$d$ matrix elements $d^J_{M, M'}(\beta)$ and
big-$D$ matrix elements $D^J_{M, M'}(\alpha, \beta, \gamma)$ for $\mathrm{SU}(2)$
using half-integer spins encoded by `twoJ : ℕ` ($J = \mathrm{twoJ}/2$) and
`twoM twoM' : ℤ` ($M = \mathrm{twoM}/2$, $M' = \mathrm{twoM}'/2$), following the
Varshalovich/Wigner phase convention.

## Main Definitions

- `RepresentationTheory.SU2.IsWignerIndex`: validity predicate for spin-projection
  triples `(twoJ, twoM, twoM')`.
- `RepresentationTheory.SU2.wignerSign`: phase factor $(-1)^{M - M'}$ when $M' < M$
  and $1$ otherwise.
- `RepresentationTheory.SU2.wignerSmallD`: real Wigner $d$-matrix element defined
  via Jacobi polynomials $P_s^{(\mu, \nu)}(\cos \beta)$.
- `RepresentationTheory.SU2.wignerD` and `RepresentationTheory.SU2.wignerDConj`:
  complex Wigner $D$-matrix element and its complex conjugate.

## Main Results

- `wignerSmallD_eq_sum`: equivalence with the Wigner binomial sum formula.
- `wignerSmallD_pi_div_two_eq_sum`: simplified binomial sum at $\beta = \pi / 2$.
- `wignerSmallD_zero`, `wignerSmallD_swap`, `wignerSmallD_neg`,
  `wignerSmallD_neg_angle`, `wignerSmallD_pi_div_two_neg_left`: fundamental
  evaluation and symmetry identities.
- `wignerSmallD_mul_add`, `wignerSmallD_orthogonal_rows`: matrix multiplication
  (addition) theorem and row orthogonality.

All results are proved under standard Lean axioms.
-/

open scoped BigOperators
open Polynomial Finset

namespace RepresentationTheory.SU2

public section

/-- Validity predicate for half-integer $\mathrm{SU}(2)$ Wigner matrix indices:
$|2M| \le 2J$, $|2M'| \le 2J$, and both $2J - 2M$ and $2J - 2M'$ are even. -/
@[expose] def IsWignerIndex (twoJ : ℕ) (twoM twoM' : ℤ) : Prop :=
  |twoM| ≤ (twoJ : ℤ) ∧ |twoM'| ≤ (twoJ : ℤ) ∧
    Even ((twoJ : ℤ) - twoM) ∧ Even ((twoJ : ℤ) - twoM')

/-- Unfolding equivalence for `IsWignerIndex`. -/
@[simp]
theorem isWignerIndex_iff (twoJ : ℕ) (twoM twoM' : ℤ) :
    IsWignerIndex twoJ twoM twoM' ↔
      |twoM| ≤ (twoJ : ℤ) ∧ |twoM'| ≤ (twoJ : ℤ) ∧
        Even ((twoJ : ℤ) - twoM) ∧ Even ((twoJ : ℤ) - twoM') :=
  Iff.rfl

/-- Decidability of `IsWignerIndex`. -/
instance instDecidableIsWignerIndex (twoJ : ℕ) (twoM twoM' : ℤ) :
    Decidable (IsWignerIndex twoJ twoM twoM') :=
  decidable_of_iff
    (|twoM| ≤ (twoJ : ℤ) ∧ |twoM'| ≤ (twoJ : ℤ) ∧
      Even ((twoJ : ℤ) - twoM) ∧ Even ((twoJ : ℤ) - twoM'))
    (isWignerIndex_iff twoJ twoM twoM').symm

/-- Phase sign factor in the Jacobi-polynomial representation of the Wigner small-$d$
matrix: $(-1)^{(2M - 2M')/2}$ if $2M' < 2M$, and $1$ otherwise. -/
@[expose] def wignerSign (twoM twoM' : ℤ) : ℝ :=
  if twoM' < twoM then (-1 : ℝ) ^ ((twoM - twoM').toNat / 2) else 1

/-- Unfolding formula for `wignerSign`. -/
@[simp]
theorem wignerSign_def (twoM twoM' : ℤ) :
    wignerSign twoM twoM' =
      if twoM' < twoM then (-1 : ℝ) ^ ((twoM - twoM').toNat / 2) else 1 :=
  (rfl)

/-- Value of `wignerSign` when `twoM ≤ twoM'`. -/
theorem wignerSign_of_le {twoM twoM' : ℤ} (h : twoM ≤ twoM') :
    wignerSign twoM twoM' = 1 := by
  rw [wignerSign_def]
  simp only [not_lt.mpr h, ↓reduceIte]

/-- Value of `wignerSign` when `twoM' < twoM`. -/
theorem wignerSign_of_lt {twoM twoM' : ℤ} (h : twoM' < twoM) :
    wignerSign twoM twoM' = (-1 : ℝ) ^ ((twoM - twoM').toNat / 2) := by
  rw [wignerSign_def]
  simp only [h, ↓reduceIte]

/-- Wigner small-$d$ matrix element $d^J_{M, M'}(\beta)$ in the Varshalovich/Wigner
convention, defined via the Jacobi polynomial $P_s^{(\mu, \nu)}(\cos \beta)$ for valid
indices and $0$ otherwise. -/
@[expose] noncomputable def wignerSmallD (twoJ : ℕ) (twoM twoM' : ℤ) (β : ℝ) : ℝ :=
  if IsWignerIndex twoJ twoM twoM' then
    let a₁ := ((twoJ : ℤ) + twoM).toNat / 2
    let a₂ := ((twoJ : ℤ) - twoM).toNat / 2
    let b₁ := ((twoJ : ℤ) + twoM').toNat / 2
    let b₂ := ((twoJ : ℤ) - twoM').toNat / 2
    let μ := Int.natAbs (twoM - twoM') / 2
    let ν := Int.natAbs (twoM + twoM') / 2
    let s := min a₁ (min a₂ (min b₁ b₂))
    wignerSign twoM twoM' *
      Real.sqrt (((s.factorial * (s + μ + ν).factorial : ℕ) : ℝ) /
        (((s + μ).factorial * (s + ν).factorial : ℕ) : ℝ)) *
      (Real.sin (β / 2)) ^ μ * (Real.cos (β / 2)) ^ ν *
      (Polynomial.jacobiPoly ℝ (μ : ℝ) (ν : ℝ) s).eval (Real.cos β)
  else 0

/-- Unfolding formula for `wignerSmallD`. -/
theorem wignerSmallD_def (twoJ : ℕ) (twoM twoM' : ℤ) (β : ℝ) :
    wignerSmallD twoJ twoM twoM' β =
      if IsWignerIndex twoJ twoM twoM' then
        let a₁ := ((twoJ : ℤ) + twoM).toNat / 2
        let a₂ := ((twoJ : ℤ) - twoM).toNat / 2
        let b₁ := ((twoJ : ℤ) + twoM').toNat / 2
        let b₂ := ((twoJ : ℤ) - twoM').toNat / 2
        let μ := Int.natAbs (twoM - twoM') / 2
        let ν := Int.natAbs (twoM + twoM') / 2
        let s := min a₁ (min a₂ (min b₁ b₂))
        wignerSign twoM twoM' *
          Real.sqrt (((s.factorial * (s + μ + ν).factorial : ℕ) : ℝ) /
            (((s + μ).factorial * (s + ν).factorial : ℕ) : ℝ)) *
          (Real.sin (β / 2)) ^ μ * (Real.cos (β / 2)) ^ ν *
          (Polynomial.jacobiPoly ℝ (μ : ℝ) (ν : ℝ) s).eval (Real.cos β)
      else 0 :=
  (rfl)

/-- `wignerSmallD` vanishes outside valid Wigner indices. -/
theorem wignerSmallD_of_not {twoJ : ℕ} {twoM twoM' : ℤ}
    (h : ¬ IsWignerIndex twoJ twoM twoM') (β : ℝ) :
    wignerSmallD twoJ twoM twoM' β = 0 := by
  rw [wignerSmallD_def]
  simp only [h, ↓reduceIte]

/-- Evaluation of `wignerSmallD` at spin $J = 0$ (`twoJ = 0`). -/
@[simp]
theorem wignerSmallD_zero_spin (twoM twoM' : ℤ) (β : ℝ) :
    wignerSmallD 0 twoM twoM' β = if twoM = 0 ∧ twoM' = 0 then 1 else 0 := by
  by_cases h : twoM = 0 ∧ twoM' = 0
  · rcases h with ⟨rfl, rfl⟩
    have hidx : IsWignerIndex 0 0 0 := by
      rw [isWignerIndex_iff]
      exact ⟨by norm_num, by norm_num, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
    rw [wignerSmallD_def]
    simp only [hidx, and_self, ↓reduceIte]
    simp [Polynomial.jacobiPoly_zero]
  · have hnot : ¬ IsWignerIndex 0 twoM twoM' := by
      rw [isWignerIndex_iff]
      intro ⟨h1, h2, _, _⟩
      exact h ⟨abs_nonpos_iff.mp (by simpa using h1), abs_nonpos_iff.mp (by simpa using h2)⟩
    rw [wignerSmallD_of_not hnot]
    simp only [h, ↓reduceIte]

/-- Wigner big-$D$ matrix element $D^J_{M, M'}(\alpha, \beta, \gamma)$. -/
@[expose] noncomputable def wignerD (twoJ : ℕ) (twoM twoM' : ℤ) (α β γ : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((twoM : ℂ) / 2) * (α : ℂ)) *
    (wignerSmallD twoJ twoM twoM' β : ℂ) *
    Complex.exp (-Complex.I * ((twoM' : ℂ) / 2) * (γ : ℂ))

/-- Complex conjugate Wigner big-$D$ matrix element
$\overline{D^J_{M, M'}(\alpha, \beta, \gamma)}$. -/
@[expose] noncomputable def wignerDConj (twoJ : ℕ) (twoM twoM' : ℤ) (α β γ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((twoM : ℂ) / 2) * (α : ℂ)) *
    (wignerSmallD twoJ twoM twoM' β : ℂ) *
    Complex.exp (Complex.I * ((twoM' : ℂ) / 2) * (γ : ℂ))

/-- Unfolding formula for `wignerD`. -/
theorem wignerD_def (twoJ : ℕ) (twoM twoM' : ℤ) (α β γ : ℝ) :
    wignerD twoJ twoM twoM' α β γ =
      Complex.exp (-Complex.I * ((twoM : ℂ) / 2) * (α : ℂ)) *
        (wignerSmallD twoJ twoM twoM' β : ℂ) *
        Complex.exp (-Complex.I * ((twoM' : ℂ) / 2) * (γ : ℂ)) :=
  (rfl)

/-- Unfolding formula for `wignerDConj`. -/
theorem wignerDConj_def (twoJ : ℕ) (twoM twoM' : ℤ) (α β γ : ℝ) :
    wignerDConj twoJ twoM twoM' α β γ =
      Complex.exp (Complex.I * ((twoM : ℂ) / 2) * (α : ℂ)) *
        (wignerSmallD twoJ twoM twoM' β : ℂ) *
        Complex.exp (Complex.I * ((twoM' : ℂ) / 2) * (γ : ℂ)) :=
  (rfl)

/-- `wignerDConj` equals the complex conjugate of `wignerD`. -/
@[simp]
theorem wignerDConj_eq_star_wignerD (twoJ : ℕ) (twoM twoM' : ℤ) (α β γ : ℝ) :
    wignerDConj twoJ twoM twoM' α β γ = star (wignerD twoJ twoM twoM' α β γ) := by
  rw [wignerDConj_def, wignerD_def]
  simp only [star_mul, Complex.star_def, ← Complex.exp_conj, map_mul, map_neg,
    Complex.conj_I, map_div₀, map_intCast, map_ofNat, Complex.conj_ofReal, neg_neg]
  ring

/-! ### Private Arithmetic and Trigonometric Helpers -/

private theorem min_swap4 (a b c d : ℕ) :
    min a (min b (min c d)) = min c (min d (min a b)) := by omega

private theorem min_swap_first2 (a b c d : ℕ) :
    min a (min b (min c d)) = min b (min a (min c d)) := by omega

private theorem isWignerIndex_swap_iff (twoJ : ℕ) (twoM twoM' : ℤ) :
    IsWignerIndex twoJ twoM' twoM ↔ IsWignerIndex twoJ twoM twoM' := by
  simp only [isWignerIndex_iff]; tauto

private theorem isWignerIndex_neg_left_iff (twoJ : ℕ) (twoM twoM' : ℤ) :
    IsWignerIndex twoJ (-twoM) twoM' ↔ IsWignerIndex twoJ twoM twoM' := by
  simp only [isWignerIndex_iff, abs_neg]
  have hpar : Even ((twoJ : ℤ) - -twoM) ↔ Even ((twoJ : ℤ) - twoM) := by
    constructor <;> rintro ⟨k, hk⟩
    · exact ⟨k - twoM, by omega⟩
    · exact ⟨k + twoM, by omega⟩
  rw [hpar]

private theorem isWignerIndex_neg_iff (twoJ : ℕ) (twoM twoM' : ℤ) :
    IsWignerIndex twoJ (-twoM) (-twoM') ↔ IsWignerIndex twoJ twoM twoM' := by
  rw [isWignerIndex_neg_left_iff, isWignerIndex_swap_iff, isWignerIndex_neg_left_iff,
    isWignerIndex_swap_iff]

private theorem neg_one_pow_mul_self (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

private theorem neg_one_pow_eq_of_add {a b c : ℕ} (h : a + c = b) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b * (-1 : ℝ) ^ c := by
  rw [← h, pow_add, mul_assoc, neg_one_pow_mul_self, mul_one]

private theorem neg_one_zpow_neg (n : ℤ) : (-1 : ℝ) ^ (-n) = (-1 : ℝ) ^ n := by
  rw [zpow_neg, inv_eq_iff_eq_inv]
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h : (-1 : ℝ) ^ (k + k) = 1 := by
      rw [show k + k = 2 * k by omega, zpow_mul]; norm_num
    rw [h, inv_one]
  · have h : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [zpow_add₀ (by norm_num), zpow_mul, zpow_one]; norm_num
    rw [h, inv_neg, inv_one]

private theorem neg_one_zpow_natAbs (n : ℤ) : (-1 : ℝ) ^ n.natAbs = (-1 : ℝ) ^ n := by
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn; simp
  · have h1 : (-n).natAbs = n.natAbs := Int.natAbs_neg n
    have h2 : (0 : ℤ) ≤ -n := by omega
    rw [← neg_one_zpow_neg]
    lift (-n) to ℕ using h2 with m hm
    rw [← h1, Int.natAbs_natCast, zpow_natCast]

private theorem half_cos_sub_one (β : ℝ) :
    (2 : ℝ)⁻¹ * (Real.cos β - 1) = -(Real.sin (β / 2)) ^ 2 := by
  have h := Real.cos_two_mul' (β / 2)
  rw [show 2 * (β / 2) = β by ring] at h
  linarith [Real.sin_sq_add_cos_sq (β / 2)]

private theorem half_cos_add_one (β : ℝ) :
    (2 : ℝ)⁻¹ * (Real.cos β + 1) = (Real.cos (β / 2)) ^ 2 := by
  have h := Real.cos_two_mul (β / 2)
  rw [show 2 * (β / 2) = β by ring] at h
  linarith

private theorem choose_mul_factorial_eq (n k : ℕ) (hk : k ≤ n) :
    (n.choose k : ℝ) = (n.factorial : ℝ) / ((k.factorial * (n - k).factorial : ℕ) : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial hk
  have hden : ((k.factorial * (n - k).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hden]
  have h' : n.choose k * (k.factorial * (n - k).factorial) = n.factorial := by
    rw [← mul_assoc]; exact h
  exact_mod_cast h'

private theorem ring_choose_nat_add_eq (a b k m : ℕ) (hk : k ≤ b + a) (hm : b + a - k = m) :
    Ring.choose ((a : ℝ) + (b : ℝ)) k =
      (((b + a).factorial : ℕ) : ℝ) / ((k.factorial * m.factorial : ℕ) : ℝ) := by
  have hadd : (a : ℝ) + (b : ℝ) = ((b + a : ℕ) : ℝ) := by push_cast; ring
  rw [hadd, Ring.choose_natCast, choose_mul_factorial_eq (b + a) k hk, hm]

/-- Linear relations among `a₁, a₂, b₁, b₂, μ, ν, d` for a valid Wigner index. -/
private theorem wigner_index_linear {twoJ : ℕ} {twoM twoM' : ℤ}
    (h : IsWignerIndex twoJ twoM twoM') :
    2 * ((((twoJ : ℤ) + twoM).toNat / 2 : ℕ) : ℤ) = (twoJ : ℤ) + twoM ∧
      2 * ((((twoJ : ℤ) - twoM).toNat / 2 : ℕ) : ℤ) = (twoJ : ℤ) - twoM ∧
      2 * ((((twoJ : ℤ) + twoM').toNat / 2 : ℕ) : ℤ) = (twoJ : ℤ) + twoM' ∧
      2 * ((((twoJ : ℤ) - twoM').toNat / 2 : ℕ) : ℤ) = (twoJ : ℤ) - twoM' ∧
      2 * (((twoM - twoM').natAbs / 2 : ℕ) : ℤ) = |twoM - twoM'| ∧
      2 * (((twoM + twoM').natAbs / 2 : ℕ) : ℤ) = |twoM + twoM'| ∧
      2 * ((twoM - twoM') / 2) = twoM - twoM' := by
  rcases h with ⟨hM, hM', ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
  rw [abs_le] at hM hM'
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, by omega⟩
  · have : Even (twoM - twoM') := ⟨k₂ - k₁, by omega⟩
    rcases this with ⟨r, hr⟩
    rw [hr, show r + r = 2 * r by omega]
    have habs : (2 * r).natAbs = 2 * r.natAbs := by
      rw [Int.natAbs_mul]; rfl
    rw [habs, Nat.mul_div_cancel_left _ (by omega), abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤
      2),
      Int.natCast_natAbs]
  · have : Even (twoM + twoM') := ⟨(twoJ : ℤ) - k₁ - k₂, by omega⟩
    rcases this with ⟨r, hr⟩
    rw [hr, show r + r = 2 * r by omega]
    have habs : (2 * r).natAbs = 2 * r.natAbs := by
      rw [Int.natAbs_mul]; rfl
    rw [habs, Nat.mul_div_cancel_left _ (by omega), abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤
      2),
      Int.natCast_natAbs]

private theorem finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff ℝ n) f s

private theorem wigner_quad_range {twoJ a₁ a₂ b₁ b₂ μ ν : ℕ} {twoM twoM' d : ℤ}
    (ha₁ : 2 * (a₁ : ℤ) = (twoJ : ℤ) + twoM) (ha₂ : 2 * (a₂ : ℤ) = (twoJ : ℤ) - twoM)
    (hb₁ : 2 * (b₁ : ℤ) = (twoJ : ℤ) + twoM') (hb₂ : 2 * (b₂ : ℤ) = (twoJ : ℤ) - twoM')
    (hμ : 2 * (μ : ℤ) = |twoM - twoM'|) (hν : 2 * (ν : ℤ) = |twoM + twoM'|)
    (hd : 2 * d = twoM - twoM') :
    let s := min a₁ (min a₂ (min b₁ b₂))
    let j₀ := if twoM' ≤ twoM then 0 else μ
    a₁ + a₂ = twoJ ∧ b₁ + b₂ = twoJ ∧ (a₁ : ℤ) - b₁ = d ∧ (b₂ : ℤ) - a₂ = d ∧
      j₀ + s = min b₁ a₂ ∧ 2 * s + ν + 2 * j₀ = b₁ + a₂ := by
  intro s j₀
  have hμ' : (μ : ℤ) = if twoM' ≤ twoM then d else -d := by
    split_ifs with h
    · rw [abs_of_nonneg (by omega)] at hμ; omega
    · rw [abs_of_neg (by omega)] at hμ; omega
  have hν' : 2 * (ν : ℤ) = if 0 ≤ twoM + twoM' then twoM + twoM' else -(twoM + twoM') := by
    split_ifs with h
    · rw [abs_of_nonneg h] at hν; exact hν
    · rw [abs_of_neg (by omega)] at hν; exact hν
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩ <;>
    (dsimp only [s, j₀]; split_ifs at hμ' hν' ⊢ <;> omega)

private theorem wigner_quad_fac {twoJ a₁ a₂ b₁ b₂ μ ν : ℕ} {twoM twoM' d : ℤ}
    (ha₁ : 2 * (a₁ : ℤ) = (twoJ : ℤ) + twoM) (ha₂ : 2 * (a₂ : ℤ) = (twoJ : ℤ) - twoM)
    (hb₁ : 2 * (b₁ : ℤ) = (twoJ : ℤ) + twoM') (hb₂ : 2 * (b₂ : ℤ) = (twoJ : ℤ) - twoM')
    (hμ : 2 * (μ : ℤ) = |twoM - twoM'|) (hν : 2 * (ν : ℤ) = |twoM + twoM'|)
    (hd : 2 * d = twoM - twoM') :
    let s := min a₁ (min a₂ (min b₁ b₂))
    s.factorial * (s + μ + ν).factorial * ((s + μ).factorial * (s + ν).factorial) =
      a₁.factorial * a₂.factorial * b₁.factorial * b₂.factorial := by
  intro s
  by_cases h1 : twoM' ≤ twoM <;> by_cases h2 : 0 ≤ twoM + twoM'
  · rw [abs_of_nonneg (by omega)] at hμ; rw [abs_of_nonneg h2] at hν
    have e1 : s = a₂ := by dsimp only [s]; omega
    rw [show s + μ + ν = a₁ by omega, show s + μ = b₂ by omega,
      show s + ν = b₁ by omega, e1]; ring
  · rw [abs_of_nonneg (by omega)] at hμ; rw [abs_of_neg (by omega)] at hν
    have e1 : s = b₁ := by dsimp only [s]; omega
    rw [show s + μ + ν = b₂ by omega, show s + μ = a₁ by omega,
      show s + ν = a₂ by omega, e1]; ring
  · rw [abs_of_neg (by omega)] at hμ; rw [abs_of_nonneg h2] at hν
    have e1 : s = b₂ := by dsimp only [s]; omega
    rw [show s + μ + ν = b₁ by omega, show s + μ = a₂ by omega,
      show s + ν = a₁ by omega, e1]; ring
  · rw [abs_of_neg (by omega)] at hμ; rw [abs_of_neg (by omega)] at hν
    have e1 : s = a₁ := by dsimp only [s]; omega
    rw [show s + μ + ν = a₂ by omega, show s + μ = b₁ by omega,
      show s + ν = b₂ by omega, e1]; ring

private theorem wigner_quad_term {twoJ a₁ a₂ b₁ b₂ μ ν : ℕ} {twoM twoM' d : ℤ}
    (ha₁ : 2 * (a₁ : ℤ) = (twoJ : ℤ) + twoM) (ha₂ : 2 * (a₂ : ℤ) = (twoJ : ℤ) - twoM)
    (hb₁ : 2 * (b₁ : ℤ) = (twoJ : ℤ) + twoM') (hb₂ : 2 * (b₂ : ℤ) = (twoJ : ℤ) - twoM')
    (hμ : 2 * (μ : ℤ) = |twoM - twoM'|) (hν : 2 * (ν : ℤ) = |twoM + twoM'|)
    (hd : 2 * d = twoM - twoM')
    (j : ℕ) (hj : j ≤ min a₁ (min a₂ (min b₁ b₂))) :
    let s := min a₁ (min a₂ (min b₁ b₂))
    let k := (if twoM' ≤ twoM then 0 else μ) + j
    0 ≤ (k : ℤ) + d ∧
      2 * j + μ = ((k : ℤ) + d).toNat + k ∧
      2 * (s - j) + ν = b₁ + a₂ - 2 * k ∧
      j.factorial * (s - j).factorial * (μ + j).factorial * (ν + s - j).factorial =
        k.factorial * (b₁ - k).factorial * (a₂ - k).factorial *
          ((k : ℤ) + d).toNat.factorial := by
  intro s k
  by_cases h1 : twoM' ≤ twoM <;> by_cases h2 : 0 ≤ twoM + twoM'
  · rw [abs_of_nonneg (by omega)] at hμ; rw [abs_of_nonneg h2] at hν
    have hs : s = a₂ := by dsimp only [s]; omega
    have hk : k = j := by dsimp only [k]; simp [h1]
    have hjd : (j : ℤ) + d = ↑(μ + j) := by omega
    rw [hs, hk, hjd, Int.toNat_natCast]
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [show ν + a₂ - j = b₁ - j by omega]; ring
  · rw [abs_of_nonneg (by omega)] at hμ; rw [abs_of_neg (by omega)] at hν
    have hs : s = b₁ := by dsimp only [s]; omega
    have hk : k = j := by dsimp only [k]; simp [h1]
    have hjd : (j : ℤ) + d = ↑(μ + j) := by omega
    rw [hs, hk, hjd, Int.toNat_natCast]
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [show ν + b₁ - j = a₂ - j by omega]; ring
  · rw [abs_of_neg (by omega)] at hμ; rw [abs_of_nonneg h2] at hν
    have hs : s = b₂ := by dsimp only [s]; omega
    have hk : k = μ + j := by dsimp only [k]; simp [h1]
    have hjd : ((μ + j : ℕ) : ℤ) + d = ↑j := by omega
    rw [hs, hk, hjd, Int.toNat_natCast]
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [show a₂ - (μ + j) = b₂ - j by omega, show b₁ - (μ + j) = ν + b₂ - j by omega]; ring
  · rw [abs_of_neg (by omega)] at hμ; rw [abs_of_neg (by omega)] at hν
    have hs : s = a₁ := by dsimp only [s]; omega
    have hk : k = μ + j := by dsimp only [k]; simp [h1]
    have hjd : ((μ + j : ℕ) : ℤ) + d = ↑j := by omega
    rw [hs, hk, hjd, Int.toNat_natCast]
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [show b₁ - (μ + j) = a₁ - j by omega, show a₂ - (μ + j) = ν + a₁ - j by omega]; ring

private theorem wignerSign_mul_neg_one_pow {twoM twoM' : ℤ} (heven : Even (twoM - twoM')) (j : ℕ) :
    let μ := Int.natAbs (twoM - twoM') / 2
    let d := (twoM - twoM') / 2
    let j₀ := if twoM' ≤ twoM then 0 else μ
    wignerSign twoM twoM' * (-1 : ℝ) ^ j = (-1 : ℝ) ^ (((j₀ + j : ℕ) : ℤ) + d) := by
  intro μ d j₀
  rcases heven with ⟨r, hr⟩
  by_cases hlt : twoM' < twoM
  · rw [wignerSign_of_lt hlt]
    have hle : twoM' ≤ twoM := le_of_lt hlt
    have hj₀ : j₀ = 0 := by dsimp only [j₀]; simp only [hle, ↓reduceIte]
    have hkd : ((j₀ + j : ℕ) : ℤ) + d = ↑((twoM - twoM').toNat / 2 + j) := by
      rw [hj₀]; dsimp only [d]; omega
    rw [hkd, zpow_natCast, pow_add]
  · have hle : twoM ≤ twoM' := not_lt.mp hlt
    rw [wignerSign_of_le hle, one_mul]
    by_cases heq : twoM = twoM'
    · subst heq
      have hj₀ : j₀ = 0 := by dsimp only [j₀]; simp
      have hkd : ((j₀ + j : ℕ) : ℤ) + d = ↑j := by rw [hj₀]; dsimp only [d]; simp
      rw [hkd, zpow_natCast]
    · have hnot : ¬ twoM' ≤ twoM := by omega
      have hj₀ : j₀ = μ := by dsimp only [j₀]; simp only [hnot, ↓reduceIte]
      have hμ : 2 * (μ : ℤ) = -(twoM - twoM') := by
        dsimp only [μ]
        have habs : (twoM - twoM').natAbs = 2 * (-r).toNat := by omega
        omega
      have hkd : ((j₀ + j : ℕ) : ℤ) + d = ↑j := by rw [hj₀]; dsimp only [d]; omega
      rw [hkd, zpow_natCast]

/-! ### Main Theorems -/

/-- Wigner binomial sum representation of the small-$d$ matrix element $d^J_{M, M'}(\beta)$. -/
theorem wignerSmallD_eq_sum {twoJ : ℕ} {twoM twoM' : ℤ}
    (h : IsWignerIndex twoJ twoM twoM') (β : ℝ) :
    let a₁ := ((twoJ : ℤ) + twoM).toNat / 2
    let a₂ := ((twoJ : ℤ) - twoM).toNat / 2
    let b₁ := ((twoJ : ℤ) + twoM').toNat / 2
    let b₂ := ((twoJ : ℤ) - twoM').toNat / 2
    let d := (twoM - twoM') / 2
    wignerSmallD twoJ twoM twoM' β =
      Real.sqrt ((a₁.factorial * a₂.factorial * b₁.factorial * b₂.factorial : ℕ) : ℝ) *
        ∑ k ∈ Finset.range (min b₁ a₂ + 1),
          if 0 ≤ (k : ℤ) + d then
            ((-1 : ℝ) ^ ((k : ℤ) + d) /
              ((k.factorial * (b₁ - k).factorial * (a₂ - k).factorial *
                ((k : ℤ) + d).toNat.factorial : ℕ) : ℝ)) *
              (Real.cos (β / 2)) ^ (b₁ + a₂ - 2 * k) *
              (Real.sin (β / 2)) ^ (((k : ℤ) + d).toNat + k)
          else 0 := by
  intro a₁ a₂ b₁ b₂ d
  set μ := Int.natAbs (twoM - twoM') / 2
  set ν := Int.natAbs (twoM + twoM') / 2
  set s := min a₁ (min a₂ (min b₁ b₂))
  set j₀ := if twoM' ≤ twoM then 0 else μ
  rcases wigner_index_linear h with ⟨ha₁, ha₂, hb₁, hb₂, hμ, hν, h2d⟩
  have hj₀s : j₀ + s = min b₁ a₂ := (wigner_quad_range ha₁ ha₂ hb₁ hb₂ hμ hν h2d).2.2.2.2.1
  have hfac := wigner_quad_fac ha₁ ha₂ hb₁ hb₂ hμ hν h2d
  have hterm := wigner_quad_term ha₁ ha₂ hb₁ hb₂ hμ hν h2d
  have heven : Even (twoM - twoM') := ⟨d, by omega⟩
  rw [wignerSmallD_def]
  simp only [h, ↓reduceIte]
  change wignerSign twoM twoM' *
      Real.sqrt (((s.factorial * (s + μ + ν).factorial : ℕ) : ℝ) /
        (((s + μ).factorial * (s + ν).factorial : ℕ) : ℝ)) *
      (Real.sin (β / 2)) ^ μ * (Real.cos (β / 2)) ^ ν *
      (Polynomial.jacobiPoly ℝ (μ : ℝ) (ν : ℝ) s).eval (Real.cos β) = _
  rw [Polynomial.jacobiPoly_def]
  change _ * (Polynomial.evalRingHom (Real.cos β)) _ = _
  rw [map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, half_cos_sub_one, half_cos_add_one]
  rw [← Finset.sum_range_reflect _ (s + 1)]
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
  conv_rhs => rw [show min b₁ a₂ + 1 = j₀ + (s + 1) by omega, Finset.sum_range_add]
  have hzero : ∑ k ∈ Finset.range j₀,
      (if 0 ≤ (k : ℤ) + d then
        ((-1 : ℝ) ^ ((k : ℤ) + d) /
          ((k.factorial * (b₁ - k).factorial * (a₂ - k).factorial *
            ((k : ℤ) + d).toNat.factorial : ℕ) : ℝ)) *
          (Real.cos (β / 2)) ^ (b₁ + a₂ - 2 * k) *
          (Real.sin (β / 2)) ^ (((k : ℤ) + d).toNat + k)
      else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    have hneg : ¬ (0 ≤ (k : ℤ) + d) := by
      by_cases h1 : twoM' ≤ twoM
      · have : j₀ = 0 := by dsimp only [j₀]; simp only [h1, ↓reduceIte]
        omega
      · have hj₀_eq : j₀ = μ := by dsimp only [j₀]; simp only [h1, ↓reduceIte]
        rw [abs_of_neg (by omega)] at hμ
        omega
    simp only [hneg, ↓reduceIte]
  rw [hzero, zero_add]
  have hsqrt :
      Real.sqrt (((s.factorial * (s + μ + ν).factorial : ℕ) : ℝ) /
        (((s + μ).factorial * (s + ν).factorial : ℕ) : ℝ)) *
        (((s + μ).factorial * (s + ν).factorial : ℕ) : ℝ) =
      Real.sqrt ((a₁.factorial * a₂.factorial * b₁.factorial * b₂.factorial : ℕ) : ℝ) := by
    have hden_pos : (0 : ℝ) < (((s + μ).factorial * (s + ν).factorial : ℕ) : ℝ) := by positivity
    have hne : (((s + μ).factorial * (s + ν).factorial : ℕ) : ℝ) ≠ 0 := ne_of_gt hden_pos
    calc
      Real.sqrt (((s.factorial * (s + μ + ν).factorial : ℕ) : ℝ) /
          (((s + μ).factorial * (s + ν).factorial : ℕ) : ℝ)) *
          (((s + μ).factorial * (s + ν).factorial : ℕ) : ℝ)
        = Real.sqrt (((s.factorial * (s + μ + ν).factorial : ℕ) : ℝ) /
            (((s + μ).factorial * (s + ν).factorial : ℕ) : ℝ)) *
            Real.sqrt ((((s + μ).factorial * (s + ν).factorial : ℕ) : ℝ) ^ 2) := by
          rw [Real.sqrt_sq (le_of_lt hden_pos)]
      _ = Real.sqrt ((((s.factorial * (s + μ + ν).factorial : ℕ) : ℝ) /
            (((s + μ).factorial * (s + ν).factorial : ℕ) : ℝ)) *
            (((s + μ).factorial * (s + ν).factorial : ℕ) : ℝ) ^ 2) := by
          rw [← Real.sqrt_mul (by positivity)]
      _ = Real.sqrt ((a₁.factorial * a₂.factorial * b₁.factorial * b₂.factorial : ℕ) : ℝ) := by
          congr 1
          have hmul : (((s.factorial * (s + μ + ν).factorial : ℕ) : ℝ) /
              (((s + μ).factorial * (s + ν).factorial : ℕ) : ℝ)) *
              (((s + μ).factorial * (s + ν).factorial : ℕ) : ℝ) ^ 2 =
            (((s.factorial * (s + μ + ν).factorial *
              ((s + μ).factorial * (s + ν).factorial) : ℕ) : ℝ)) := by
            field_simp [hne]; push_cast; ring
          rw [hmul]
          exact_mod_cast hfac
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hjle : j ≤ s := Nat.lt_succ_iff.mp hj
  rcases hterm j hjle with ⟨hkd_nonneg, hsin_exp, hcos_exp, hden_eq⟩
  have hkd' : 0 ≤ ((j₀ + j : ℕ) : ℤ) + d := hkd_nonneg
  have hsign_eq := wignerSign_mul_neg_one_pow heven j
  simp only [hkd', ↓reduceIte, Nat.sub_sub_self hjle]
  have hle1 : s - j ≤ s + μ := Nat.le_trans (Nat.sub_le s j) (Nat.le_add_right s μ)
  have hsub1 : s + μ - (s - j) = μ + j := by omega
  have hc1 := ring_choose_nat_add_eq μ s (s - j) (μ + j) hle1 hsub1
  have hle2 : j ≤ s + ν := Nat.le_trans hjle (Nat.le_add_right s ν)
  have hsub2 : s + ν - j = ν + s - j := by omega
  have hc2 := ring_choose_nat_add_eq ν s j (ν + s - j) hle2 hsub2
  rw [hc1, hc2, neg_pow, ← pow_mul, ← pow_mul]
  have hpow_sin : (Real.sin (β / 2)) ^ μ * (Real.sin (β / 2)) ^ (2 * j) =
      (Real.sin (β / 2)) ^ (((((j₀ + j : ℕ) : ℤ) + d).toNat) + (j₀ + j)) := by
    rw [← pow_add, add_comm μ (2 * j), hsin_exp]
  have hpow_cos : (Real.cos (β / 2)) ^ ν * (Real.cos (β / 2)) ^ (2 * (s - j)) =
      (Real.cos (β / 2)) ^ (b₁ + a₂ - 2 * (j₀ + j)) := by
    rw [← pow_add, add_comm ν (2 * (s - j)), hcos_exp]
  have hden_real :
      (((j.factorial * (s - j).factorial * (μ + j).factorial * (ν + s - j).factorial : ℕ) : ℝ)) =
      (((j₀ + j).factorial * (b₁ - (j₀ + j)).factorial * (a₂ - (j₀ + j)).factorial *
        ((((j₀ + j : ℕ) : ℤ) + d).toNat).factorial : ℕ) : ℝ) := by
    exact_mod_cast hden_eq
  calc
    wignerSign twoM twoM' *
        Real.sqrt (((s.factorial * (s + μ + ν).factorial : ℕ) : ℝ) /
          (((s + μ).factorial * (s + ν).factorial : ℕ) : ℝ)) *
        Real.sin (β / 2) ^ μ * Real.cos (β / 2) ^ ν *
        ((((s + μ).factorial : ℕ) : ℝ) /
            (((s - j).factorial * (μ + j).factorial : ℕ) : ℝ) *
          ((((s + ν).factorial : ℕ) : ℝ) /
            ((j.factorial * (ν + s - j).factorial : ℕ) : ℝ)) *
          ((-1 : ℝ) ^ j * Real.sin (β / 2) ^ (2 * j)) *
          Real.cos (β / 2) ^ (2 * (s - j)))
      = (Real.sqrt (((s.factorial * (s + μ + ν).factorial : ℕ) : ℝ) /
            (((s + μ).factorial * (s + ν).factorial : ℕ) : ℝ)) *
          (((s + μ).factorial * (s + ν).factorial : ℕ) : ℝ)) *
        ((wignerSign twoM twoM' * (-1 : ℝ) ^ j) /
          (((j.factorial * (s - j).factorial * (μ + j).factorial *
            (ν + s - j).factorial : ℕ) : ℝ)) *
          (Real.cos (β / 2) ^ ν * Real.cos (β / 2) ^ (2 * (s - j))) *
          (Real.sin (β / 2) ^ μ * Real.sin (β / 2) ^ (2 * j))) := by
        simp only [Nat.cast_mul]; ring
    _ = Real.sqrt ((a₁.factorial * a₂.factorial * b₁.factorial * b₂.factorial : ℕ) : ℝ) *
        (((-1 : ℝ) ^ ((((j₀ + j : ℕ) : ℤ) + d)) /
          (((j₀ + j).factorial * (b₁ - (j₀ + j)).factorial * (a₂ - (j₀ + j)).factorial *
            ((((j₀ + j : ℕ) : ℤ) + d).toNat).factorial : ℕ) : ℝ)) *
          Real.cos (β / 2) ^ (b₁ + a₂ - 2 * (j₀ + j)) *
          Real.sin (β / 2) ^ ((((j₀ + j : ℕ) : ℤ) + d).toNat + (j₀ + j))) := by
        rw [hsqrt, hsign_eq, hden_real, hpow_cos, hpow_sin]

private theorem sqrt_two_pow (n : ℕ) : (Real.sqrt 2) ^ n = Real.sqrt ((2 : ℝ) ^ n) := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]

/-- Simplified binomial sum for the Wigner small-$d$ matrix at $\beta = \pi / 2$. -/
theorem wignerSmallD_pi_div_two_eq_sum {twoJ : ℕ} {twoM twoM' : ℤ}
    (h : IsWignerIndex twoJ twoM twoM') :
    let a₁ := ((twoJ : ℤ) + twoM).toNat / 2
    let a₂ := ((twoJ : ℤ) - twoM).toNat / 2
    let b₁ := ((twoJ : ℤ) + twoM').toNat / 2
    let b₂ := ((twoJ : ℤ) - twoM').toNat / 2
    let d := (twoM - twoM') / 2
    wignerSmallD twoJ twoM twoM' (Real.pi / 2) =
      (-1 : ℝ) ^ d *
        Real.sqrt ((a₁.factorial * a₂.factorial * b₁.factorial * b₂.factorial : ℕ) : ℝ) /
        Real.sqrt ((2 : ℝ) ^ twoJ) *
        ∑ k ∈ Finset.range (min b₁ a₂ + 1),
          if 0 ≤ (k : ℤ) + d then
            (-1 : ℝ) ^ k /
              ((k.factorial * (b₁ - k).factorial * (a₂ - k).factorial *
                ((k : ℤ) + d).toNat.factorial : ℕ) : ℝ)
          else 0 := by
  intro a₁ a₂ b₁ b₂ d
  rw [wignerSmallD_eq_sum h (Real.pi / 2)]
  rcases wigner_index_linear h with ⟨ha₁, ha₂, hb₁, hb₂, hμ, hν, h2d⟩
  rcases wigner_quad_range ha₁ ha₂ hb₁ hb₂ hμ hν h2d with ⟨ha, hb, _, hba, _, _⟩
  rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq2 : (Real.sqrt 2 / 2) ^ twoJ = (Real.sqrt ((2 : ℝ) ^ twoJ))⁻¹ := by
    have h1 : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hne]
      exact Real.sq_sqrt (by norm_num)
    rw [h1, inv_pow, sqrt_two_pow]
  conv_rhs =>
    rw [div_eq_mul_inv,
      show (-1 : ℝ) ^ d *
          Real.sqrt ((a₁.factorial * a₂.factorial * b₁.factorial * b₂.factorial : ℕ) : ℝ) *
          (Real.sqrt ((2 : ℝ) ^ twoJ))⁻¹ =
        Real.sqrt ((a₁.factorial * a₂.factorial * b₁.factorial * b₂.factorial : ℕ) : ℝ) *
          ((-1 : ℝ) ^ d * (Real.sqrt 2 / 2) ^ twoJ) by rw [← hsq2]; ring,
      mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  split_ifs with hkd
  · have hexp : b₁ + a₂ - 2 * k + (((k : ℤ) + d).toNat + k) = twoJ := by omega
    have hpow : (Real.sqrt 2 / 2) ^ (b₁ + a₂ - 2 * k) *
        (Real.sqrt 2 / 2) ^ (((k : ℤ) + d).toNat + k) = (Real.sqrt 2 / 2) ^ twoJ := by
      rw [← pow_add, hexp]
    have hsign : (-1 : ℝ) ^ ((k : ℤ) + d) = (-1 : ℝ) ^ d * (-1 : ℝ) ^ k := by
      rw [zpow_add₀ (by norm_num), zpow_natCast, mul_comm]
    rw [mul_assoc _ ((Real.sqrt 2 / 2) ^ (b₁ + a₂ - 2 * k)), hpow, hsign]
    ring
  · ring

/-- Evaluation at $\beta = 0$: $d^J_{M, M'}(0) = \delta_{M, M'}$ on valid indices. -/
theorem wignerSmallD_zero (twoJ : ℕ) (twoM twoM' : ℤ) :
    wignerSmallD twoJ twoM twoM' 0 =
      if IsWignerIndex twoJ twoM twoM' ∧ twoM = twoM' then 1 else 0 := by
  by_cases h : IsWignerIndex twoJ twoM twoM'
  · rw [wignerSmallD_def]
    simp only [h, ↓reduceIte, zero_div, Real.sin_zero, Real.cos_zero]
    by_cases heq : twoM = twoM'
    · subst heq
      simp only [true_and, ↓reduceIte]
      have hμ : (twoM - twoM).natAbs / 2 = 0 := by simp
      rw [hμ, wignerSign_of_le le_rfl, pow_zero, one_pow, add_zero]
      set s := min (((twoJ : ℤ) + twoM).toNat / 2)
        (min (((twoJ : ℤ) - twoM).toNat / 2)
          (min (((twoJ : ℤ) + twoM).toNat / 2) (((twoJ : ℤ) - twoM).toNat / 2)))
      have hfac_ne :
          ((s.factorial * (s + (twoM + twoM).natAbs / 2).factorial : ℕ) : ℝ) ≠ 0 := by positivity
      rw [div_self hfac_ne, Real.sqrt_one, Polynomial.eval_one_jacobiPoly]
      simp [Ring.choose_natCast]
    · simp only [heq, and_false, ↓reduceIte]
      have hμ_pos : 0 < (twoM - twoM').natAbs / 2 := by
        rcases h with ⟨_, _, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
        omega
      rw [zero_pow (Nat.ne_of_gt hμ_pos)]
      ring
  · rw [wignerSmallD_of_not h]
    simp only [h, false_and, ↓reduceIte]

/-- Index-swap symmetry $d^J_{M', M}(\beta) = (-1)^{M - M'} d^J_{M, M'}(\beta)$. -/
theorem wignerSmallD_swap (twoJ : ℕ) (twoM twoM' : ℤ) (β : ℝ) :
    wignerSmallD twoJ twoM' twoM β =
      (-1 : ℝ) ^ ((twoM - twoM') / 2) * wignerSmallD twoJ twoM twoM' β := by
  by_cases h : IsWignerIndex twoJ twoM twoM'
  · have h' : IsWignerIndex twoJ twoM' twoM := (isWignerIndex_swap_iff twoJ twoM twoM').mpr h
    rw [wignerSmallD_def, wignerSmallD_def]
    simp only [h', h, ↓reduceIte]
    have hμ : (twoM' - twoM).natAbs / 2 = (twoM - twoM').natAbs / 2 := by
      rw [← Int.natAbs_neg, neg_sub]
    have hν : (twoM' + twoM).natAbs / 2 = (twoM + twoM').natAbs / 2 := by rw [add_comm]
    have hs := min_swap4 (((twoJ : ℤ) + twoM').toNat / 2) (((twoJ : ℤ) - twoM').toNat / 2)
      (((twoJ : ℤ) + twoM).toNat / 2) (((twoJ : ℤ) - twoM).toNat / 2)
    have hsign : wignerSign twoM' twoM =
        (-1 : ℝ) ^ ((twoM - twoM') / 2) * wignerSign twoM twoM' := by
      have heven : Even (twoM - twoM') := by
        rcases h with ⟨_, _, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
        exact ⟨k₂ - k₁, by omega⟩
      rcases lt_trichotomy twoM' twoM with hlt | rfl | hgt
      · rw [wignerSign_of_le (le_of_lt hlt), wignerSign_of_lt hlt]
        have hd : (twoM - twoM') / 2 = ↑((twoM - twoM').toNat / 2) := by
          rcases heven with ⟨k, hk⟩; omega
        rw [hd, zpow_natCast, neg_one_pow_mul_self]
      · simp [wignerSign_def]
      · rw [wignerSign_of_lt hgt, wignerSign_of_le (le_of_lt hgt), mul_one]
        have hd : (twoM - twoM') / 2 = -(↑((twoM' - twoM).toNat / 2) : ℤ) := by
          rcases heven with ⟨k, hk⟩; omega
        rw [hd, neg_one_zpow_neg, zpow_natCast]
    rw [hμ, hν, hs, hsign]
    ring
  · have h' : ¬ IsWignerIndex twoJ twoM' twoM := by rwa [isWignerIndex_swap_iff]
    rw [wignerSmallD_of_not h', wignerSmallD_of_not h, mul_zero]

/-- Simultaneous sign-flip symmetry
$d^J_{-M, -M'}(\beta) = (-1)^{M - M'} d^J_{M, M'}(\beta)$. -/
theorem wignerSmallD_neg (twoJ : ℕ) (twoM twoM' : ℤ) (β : ℝ) :
    wignerSmallD twoJ (-twoM) (-twoM') β =
      (-1 : ℝ) ^ ((twoM - twoM') / 2) * wignerSmallD twoJ twoM twoM' β := by
  rw [← wignerSmallD_swap]
  by_cases h : IsWignerIndex twoJ twoM' twoM
  · have h' : IsWignerIndex twoJ (-twoM) (-twoM') := by
      rw [isWignerIndex_neg_iff, ← isWignerIndex_swap_iff]; exact h
    rw [wignerSmallD_def, wignerSmallD_def]
    simp only [h', h, ↓reduceIte]
    have hμ : (-twoM - -twoM').natAbs / 2 = (twoM' - twoM).natAbs / 2 := by
      rw [show -twoM - -twoM' = twoM' - twoM by ring]
    have hν : (-twoM + -twoM').natAbs / 2 = (twoM' + twoM).natAbs / 2 := by
      rw [show -twoM + -twoM' = -(twoM' + twoM) by ring, Int.natAbs_neg]
    have he1 : (twoJ : ℤ) + -twoM = (twoJ : ℤ) - twoM := by ring
    have he2 : (twoJ : ℤ) - -twoM = (twoJ : ℤ) + twoM := by ring
    have he3 : (twoJ : ℤ) + -twoM' = (twoJ : ℤ) - twoM' := by ring
    have he4 : (twoJ : ℤ) - -twoM' = (twoJ : ℤ) + twoM' := by ring
    have hs :
        min (((twoJ : ℤ) + -twoM).toNat / 2)
          (min (((twoJ : ℤ) - -twoM).toNat / 2)
            (min (((twoJ : ℤ) + -twoM').toNat / 2) (((twoJ : ℤ) - -twoM').toNat / 2))) =
        min (((twoJ : ℤ) + twoM').toNat / 2)
          (min (((twoJ : ℤ) - twoM').toNat / 2)
            (min (((twoJ : ℤ) + twoM).toNat / 2) (((twoJ : ℤ) - twoM).toNat / 2))) := by
      rw [he1, he2, he3, he4, min_swap_first2, min_swap4, min_swap_first2]
    have hsign : wignerSign (-twoM) (-twoM') = wignerSign twoM' twoM := by
      rw [wignerSign_def, wignerSign_def]
      by_cases hlt : twoM < twoM'
      · simp only [hlt, show -twoM' < -twoM by omega, ↓reduceIte,
          show -twoM - -twoM' = twoM' - twoM by ring]
      · simp only [hlt, show ¬ (-twoM' < -twoM) by omega, ↓reduceIte]
    rw [hμ, hν, hs, hsign]
  · have h' : ¬ IsWignerIndex twoJ (-twoM) (-twoM') := by
      rw [isWignerIndex_neg_iff, ← isWignerIndex_swap_iff]; exact h
    rw [wignerSmallD_of_not h', wignerSmallD_of_not h]

/-- Angle-negation symmetry $d^J_{M, M'}(-\beta) = (-1)^{M - M'} d^J_{M, M'}(\beta)$. -/
theorem wignerSmallD_neg_angle (twoJ : ℕ) (twoM twoM' : ℤ) (β : ℝ) :
    wignerSmallD twoJ twoM twoM' (-β) =
      (-1 : ℝ) ^ ((twoM - twoM') / 2) * wignerSmallD twoJ twoM twoM' β := by
  by_cases h : IsWignerIndex twoJ twoM twoM'
  · rw [wignerSmallD_def, wignerSmallD_def]
    simp only [h, ↓reduceIte, neg_div, Real.sin_neg, Real.cos_neg]
    rw [neg_pow]
    have hμ : (twoM - twoM').natAbs / 2 = ((twoM - twoM') / 2).natAbs := by
      rcases h with ⟨_, _, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
      omega
    rw [hμ, neg_one_zpow_natAbs]
    ring
  · rw [wignerSmallD_of_not h, wignerSmallD_of_not h, mul_zero]

private theorem wigner_pi_div_two_sign_arith {twoJ a₁ a₂ b₁ b₂ μ ν : ℕ} {twoM twoM' : ℤ}
    (ha₁ : 2 * (a₁ : ℤ) = (twoJ : ℤ) + twoM) (ha₂ : 2 * (a₂ : ℤ) = (twoJ : ℤ) - twoM)
    (hb₁ : 2 * (b₁ : ℤ) = (twoJ : ℤ) + twoM') (hb₂ : 2 * (b₂ : ℤ) = (twoJ : ℤ) - twoM')
    (hμ : 2 * (μ : ℤ) = |twoM - twoM'|) (hν : 2 * (ν : ℤ) = |twoM + twoM'|) :
    let s := min a₁ (min a₂ (min b₁ b₂))
    wignerSign twoM twoM' * (-1 : ℝ) ^ s =
      (-1 : ℝ) ^ (((twoJ : ℤ) - twoM') / 2) * wignerSign (-twoM) twoM' := by
  intro s
  have hb₂_z : ((twoJ : ℤ) - twoM') / 2 = (b₂ : ℤ) := by omega
  rw [hb₂_z, zpow_natCast]
  by_cases h1 : twoM' < twoM <;> by_cases h2 : twoM' < -twoM
  · rw [abs_of_pos (by omega)] at hμ; rw [abs_of_neg (by omega)] at hν
    rw [wignerSign_of_lt h1, wignerSign_of_lt h2, ← pow_add,
      show (twoM - twoM').toNat / 2 = μ by omega,
      show (-twoM - twoM').toNat / 2 = ν by omega]
    apply neg_one_pow_eq_of_add
    dsimp only [s]; omega
  · rw [abs_of_pos (by omega)] at hμ
    rw [wignerSign_of_lt h1, wignerSign_of_le (not_lt.mp h2), mul_one, ← pow_add,
      show (twoM - twoM').toNat / 2 = μ by omega]
    congr 1; dsimp only [s]; omega
  · rw [abs_of_neg (by omega)] at hν
    rw [wignerSign_of_le (not_lt.mp h1), one_mul, wignerSign_of_lt h2,
      show (-twoM - twoM').toNat / 2 = ν by omega]
    apply neg_one_pow_eq_of_add
    dsimp only [s]; omega
  · rw [wignerSign_of_le (not_lt.mp h1), wignerSign_of_le (not_lt.mp h2), one_mul, mul_one]
    congr 1; dsimp only [s]; omega

/-- Reflection symmetry at $\beta = \pi / 2$:
$d^J_{M, M'}(\pi / 2) = (-1)^{J - M'} d^J_{-M, M'}(\pi / 2)$. -/
theorem wignerSmallD_pi_div_two_neg_left (twoJ : ℕ) (twoM twoM' : ℤ) :
    wignerSmallD twoJ twoM twoM' (Real.pi / 2) =
      (-1 : ℝ) ^ (((twoJ : ℤ) - twoM') / 2) *
        wignerSmallD twoJ (-twoM) twoM' (Real.pi / 2) := by
  by_cases h : IsWignerIndex twoJ twoM twoM'
  · have h' : IsWignerIndex twoJ (-twoM) twoM' :=
      (isWignerIndex_neg_left_iff twoJ twoM twoM').mpr h
    rw [wignerSmallD_def, wignerSmallD_def]
    simp only [h, h', ↓reduceIte]
    set a₁ := ((twoJ : ℤ) + twoM).toNat / 2
    set a₂ := ((twoJ : ℤ) - twoM).toNat / 2
    set b₁ := ((twoJ : ℤ) + twoM').toNat / 2
    set b₂ := ((twoJ : ℤ) - twoM').toNat / 2
    set μ := (twoM - twoM').natAbs / 2
    set ν := (twoM + twoM').natAbs / 2
    set s := min a₁ (min a₂ (min b₁ b₂))
    have hμ' : (-twoM - twoM').natAbs / 2 = ν := by
      rw [show -twoM - twoM' = -(twoM + twoM') by ring, Int.natAbs_neg]
    have hν' : (-twoM + twoM').natAbs / 2 = μ := by
      rw [show -twoM + twoM' = -(twoM - twoM') by ring, Int.natAbs_neg]
    have hs' :
        min (((twoJ : ℤ) + -twoM).toNat / 2)
          (min (((twoJ : ℤ) - -twoM).toNat / 2) (min b₁ b₂)) = s := by
      rw [show (twoJ : ℤ) + -twoM = (twoJ : ℤ) - twoM by ring,
        show (twoJ : ℤ) - -twoM = (twoJ : ℤ) + twoM by ring]
      exact min_swap_first2 a₂ a₁ b₁ b₂
    rw [hμ', hν', hs']
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four,
      Real.cos_pi_div_four, Real.cos_pi_div_two]
    have hjac : (Polynomial.jacobiPoly ℝ (μ : ℝ) (ν : ℝ) s).eval 0 =
        (-1 : ℝ) ^ s * (Polynomial.jacobiPoly ℝ (ν : ℝ) (μ : ℝ) s).eval 0 := by
      simpa using Polynomial.jacobiPoly_eval_neg (K := ℝ) (μ : ℝ) (ν : ℝ) s 0
    rw [hjac]
    rcases wigner_index_linear h with ⟨ha₁, ha₂, hb₁, hb₂, hμ_l, hν_l, _⟩
    have hsign := wigner_pi_div_two_sign_arith ha₁ ha₂ hb₁ hb₂ hμ_l hν_l
    rw [show s + μ + ν = s + ν + μ by omega,
      Nat.mul_comm (s + μ).factorial (s + ν).factorial]
    calc
      wignerSign twoM twoM' *
          Real.sqrt (((s.factorial * (s + ν + μ).factorial : ℕ) : ℝ) /
            (((s + ν).factorial * (s + μ).factorial : ℕ) : ℝ)) *
          (Real.sqrt 2 / 2) ^ μ * (Real.sqrt 2 / 2) ^ ν *
          ((-1 : ℝ) ^ s * (Polynomial.jacobiPoly ℝ (ν : ℝ) (μ : ℝ) s).eval 0)
        = (wignerSign twoM twoM' * (-1 : ℝ) ^ s) *
          Real.sqrt (((s.factorial * (s + ν + μ).factorial : ℕ) : ℝ) /
            (((s + ν).factorial * (s + μ).factorial : ℕ) : ℝ)) *
          (Real.sqrt 2 / 2) ^ ν * (Real.sqrt 2 / 2) ^ μ *
          (Polynomial.jacobiPoly ℝ (ν : ℝ) (μ : ℝ) s).eval 0 := by ring
      _ = (-1 : ℝ) ^ (((twoJ : ℤ) - twoM') / 2) *
          (wignerSign (-twoM) twoM' *
            Real.sqrt (((s.factorial * (s + ν + μ).factorial : ℕ) : ℝ) /
              (((s + ν).factorial * (s + μ).factorial : ℕ) : ℝ)) *
            (Real.sqrt 2 / 2) ^ ν * (Real.sqrt 2 / 2) ^ μ *
            (Polynomial.jacobiPoly ℝ (ν : ℝ) (μ : ℝ) s).eval 0) := by rw [hsign]; ring
  · have h' : ¬ IsWignerIndex twoJ (-twoM) twoM' := by rwa [isWignerIndex_neg_left_iff]
    rw [wignerSmallD_of_not h, wignerSmallD_of_not h', mul_zero]

/-! ### Generating Polynomial and Addition / Orthogonality Theorems -/

private theorem isWignerIndex_of_nat_range {twoJ a₁ b₁ : ℕ}
    (ha : a₁ ≤ twoJ) (hb : b₁ ≤ twoJ) :
    IsWignerIndex twoJ (2 * (a₁ : ℤ) - twoJ) (2 * (b₁ : ℤ) - twoJ) := by
  rw [isWignerIndex_iff]
  refine ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩,
    ⟨twoJ - a₁, by omega⟩, ⟨twoJ - b₁, by omega⟩⟩

/-- Homogeneous generating polynomial identity for the Wigner small-$d$ matrix elements. -/
private theorem wignerSmallD_generating_poly (twoJ b₁ : ℕ) (hb : b₁ ≤ twoJ)
    (β : ℝ) (u v : ℝ[X]) :
    (C (Real.cos (β / 2)) * u + C (Real.sin (β / 2)) * v) ^ b₁ *
        (C (-Real.sin (β / 2)) * u + C (Real.cos (β / 2)) * v) ^ (twoJ - b₁) =
      ∑ a₁ ∈ Finset.range (twoJ + 1),
        C (Real.sqrt (((b₁.factorial * (twoJ - b₁).factorial : ℕ) : ℝ) /
            ((a₁.factorial * (twoJ - a₁).factorial : ℕ) : ℝ)) *
          wignerSmallD twoJ (2 * (a₁ : ℤ) - twoJ) (2 * (b₁ : ℤ) - twoJ) β) *
          u ^ a₁ * v ^ (twoJ - a₁) := by
  set c := Real.cos (β / 2)
  set s := Real.sin (β / 2)
  set b₂ := twoJ - b₁
  rw [add_pow, add_pow, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hterm_lhs :
      ∀ p ∈ Finset.range (b₁ + 1), ∀ q ∈ Finset.range (b₂ + 1),
        (C c * u) ^ p * (C s * v) ^ (b₁ - p) * ↑(b₁.choose p) *
          ((C (-s) * u) ^ q * (C c * v) ^ (b₂ - q) * ↑(b₂.choose q)) =
        C (((b₁.choose p : ℝ) * (b₂.choose q : ℝ)) * (-1 : ℝ) ^ q *
          c ^ (p + (b₂ - q)) * s ^ ((b₁ - p) + q)) *
          u ^ (p + q) * v ^ (twoJ - (p + q)) := by
    intro p hp q hq
    rw [Finset.mem_range] at hp hq
    have hv_exp : (b₁ - p) + (b₂ - q) = twoJ - (p + q) := by omega
    rw [mul_pow, mul_pow, mul_pow, mul_pow,
      show C (-s) = C (-1 : ℝ) * C s by rw [← map_mul, neg_one_mul], mul_pow]
    simp only [map_mul, map_pow, map_natCast]
    calc
      C c ^ p * u ^ p * (C s ^ (b₁ - p) * v ^ (b₁ - p)) * (b₁.choose p : ℝ[X]) *
          (C (-1 : ℝ) ^ q * C s ^ q * u ^ q *
            (C c ^ (b₂ - q) * v ^ (b₂ - q)) * (b₂.choose q : ℝ[X]))
        = (b₁.choose p : ℝ[X]) * (b₂.choose q : ℝ[X]) * C (-1 : ℝ) ^ q *
            (C c ^ p * C c ^ (b₂ - q)) * (C s ^ (b₁ - p) * C s ^ q) *
            (u ^ p * u ^ q) * (v ^ (b₁ - p) * v ^ (b₂ - q)) := by ring
      _ = _ := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, hv_exp]
  trans (∑ p ∈ Finset.range (b₁ + 1), ∑ q ∈ Finset.range (b₂ + 1),
    C (((b₁.choose p : ℝ) * (b₂.choose q : ℝ)) * (-1 : ℝ) ^ q *
      c ^ (p + (b₂ - q)) * s ^ ((b₁ - p) + q)) *
      u ^ (p + q) * v ^ (twoJ - (p + q)))
  · exact Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => hterm_lhs p hp q hq
  have hrhs_term : ∀ a₁ ∈ Finset.range (twoJ + 1),
      C (Real.sqrt (((b₁.factorial * b₂.factorial : ℕ) : ℝ) /
            ((a₁.factorial * (twoJ - a₁).factorial : ℕ) : ℝ)) *
          wignerSmallD twoJ (2 * (a₁ : ℤ) - twoJ) (2 * (b₁ : ℤ) - twoJ) β) *
        u ^ a₁ * v ^ (twoJ - a₁) =
      ∑ p ∈ Finset.range (b₁ + 1),
        if p ≤ a₁ ∧ a₁ - p ≤ b₂ then
          C (((b₁.choose p : ℝ) * (b₂.choose (a₁ - p) : ℝ)) * (-1 : ℝ) ^ (a₁ - p) *
            c ^ (p + (b₂ - (a₁ - p))) * s ^ ((b₁ - p) + (a₁ - p))) *
            u ^ a₁ * v ^ (twoJ - a₁)
        else 0 := by
    intro a₁ ha₁
    rw [Finset.mem_range] at ha₁
    have ha₁_le : a₁ ≤ twoJ := Nat.lt_succ_iff.mp ha₁
    rw [wignerSmallD_eq_sum (isWignerIndex_of_nat_range ha₁_le hb) β]
    have ha₁_eq : ((twoJ : ℤ) + (2 * (a₁ : ℤ) - twoJ)).toNat / 2 = a₁ := by omega
    have ha₂_eq : ((twoJ : ℤ) - (2 * (a₁ : ℤ) - twoJ)).toNat / 2 = twoJ - a₁ := by omega
    have hb₁_eq : ((twoJ : ℤ) + (2 * (b₁ : ℤ) - twoJ)).toNat / 2 = b₁ := by omega
    have hb₂_eq : ((twoJ : ℤ) - (2 * (b₁ : ℤ) - twoJ)).toNat / 2 = b₂ := by omega
    have hd_eq : (2 * (a₁ : ℤ) - twoJ - (2 * (b₁ : ℤ) - twoJ)) / 2 = (a₁ : ℤ) - b₁ := by omega
    simp only [ha₁_eq, ha₂_eq, hb₁_eq, hb₂_eq, hd_eq]
    have hsq :
        Real.sqrt (((b₁.factorial * b₂.factorial : ℕ) : ℝ) /
          ((a₁.factorial * (twoJ - a₁).factorial : ℕ) : ℝ)) *
        Real.sqrt ((a₁.factorial * (twoJ - a₁).factorial *
          b₁.factorial * b₂.factorial : ℕ) : ℝ) =
        ((b₁.factorial * b₂.factorial : ℕ) : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      have hne : ((a₁.factorial * (twoJ - a₁).factorial : ℕ) : ℝ) ≠ 0 := by positivity
      have hmul_eq :
          ((b₁.factorial * b₂.factorial : ℕ) : ℝ) /
            ((a₁.factorial * (twoJ - a₁).factorial : ℕ) : ℝ) *
            ((a₁.factorial * (twoJ - a₁).factorial * b₁.factorial * b₂.factorial : ℕ) : ℝ) =
          (((b₁.factorial * b₂.factorial : ℕ) : ℝ)) ^ 2 := by
        field_simp [hne]; push_cast; ring
      rw [hmul_eq, Real.sqrt_sq (by positivity)]
    rw [← mul_assoc, hsq, Finset.mul_sum, map_sum, Finset.sum_mul, Finset.sum_mul]
    rw [← Finset.sum_range_reflect _ (b₁ + 1)]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    conv_rhs =>
      rw [show b₁ + 1 = (min b₁ (twoJ - a₁) + 1) + (b₁ - min b₁ (twoJ - a₁)) by omega,
        Finset.sum_range_add]
    have htail : ∑ k ∈ Finset.range (b₁ - min b₁ (twoJ - a₁)),
        (if b₁ - (min b₁ (twoJ - a₁) + 1 + k) ≤ a₁ ∧
            a₁ - (b₁ - (min b₁ (twoJ - a₁) + 1 + k)) ≤ b₂ then
          C (((b₁.choose (b₁ - (min b₁ (twoJ - a₁) + 1 + k)) : ℝ) *
              (b₂.choose (a₁ - (b₁ - (min b₁ (twoJ - a₁) + 1 + k))) : ℝ)) *
            (-1 : ℝ) ^ (a₁ - (b₁ - (min b₁ (twoJ - a₁) + 1 + k))) *
            c ^ (b₁ - (min b₁ (twoJ - a₁) + 1 + k) +
              (b₂ - (a₁ - (b₁ - (min b₁ (twoJ - a₁) + 1 + k))))) *
            s ^ (b₁ - (b₁ - (min b₁ (twoJ - a₁) + 1 + k)) +
              (a₁ - (b₁ - (min b₁ (twoJ - a₁) + 1 + k))))) *
          u ^ a₁ * v ^ (twoJ - a₁)
        else 0) = 0 := by
      apply Finset.sum_eq_zero; intro k hk; rw [Finset.mem_range] at hk
      simp only [show ¬ (b₁ - (min b₁ (twoJ - a₁) + 1 + k) ≤ a₁ ∧
        a₁ - (b₁ - (min b₁ (twoJ - a₁) + 1 + k)) ≤ b₂) by omega, ↓reduceIte]
    rw [htail, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have hk_le : k ≤ min b₁ (twoJ - a₁) := Nat.lt_succ_iff.mp hk
    have hcond : (0 ≤ (k : ℤ) + ((a₁ : ℤ) - b₁)) ↔
        (b₁ - k ≤ a₁ ∧ a₁ - (b₁ - k) ≤ b₂) := by omega
    by_cases h1 : 0 ≤ (k : ℤ) + ((a₁ : ℤ) - b₁)
    · have h2 : b₁ - k ≤ a₁ ∧ a₁ - (b₁ - k) ≤ b₂ := hcond.mp h1
      simp only [h1, h2.1, h2.2, and_self, ↓reduceIte]
      have hq : ((k : ℤ) + ((a₁ : ℤ) - b₁)).toNat = a₁ - (b₁ - k) := by omega
      have hq_z : (k : ℤ) + ((a₁ : ℤ) - b₁) = ↑(a₁ - (b₁ - k)) := by omega
      have hch1 := choose_mul_factorial_eq b₁ (b₁ - k) (by omega)
      have hch2 := choose_mul_factorial_eq b₂ (a₁ - (b₁ - k)) h2.2
      rw [hch1, hch2, show b₁ - (b₁ - k) = k by omega,
        show b₂ - (a₁ - (b₁ - k)) = twoJ - a₁ - k by omega,
        hq, hq_z, zpow_natCast,
        show a₁ - (b₁ - k) + k = k + (a₁ - (b₁ - k)) by omega,
        show b₁ + (twoJ - a₁) - 2 * k = b₁ - k + (twoJ - a₁ - k) by omega]
      congr 3
      dsimp only [c, s]
      have hden1 : (((b₁ - k).factorial * k.factorial : ℕ) : ℝ) ≠ 0 := by positivity
      have hden2 : (((a₁ - (b₁ - k)).factorial * (twoJ - a₁ - k).factorial : ℕ) : ℝ) ≠ 0 := by
        positivity
      have hden3 : ((k.factorial * (b₁ - k).factorial * (twoJ - a₁ - k).factorial *
          (a₁ - (b₁ - k)).factorial : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hden1, hden2, hden3]
    · have h2 : ¬ (b₁ - k ≤ a₁ ∧ a₁ - (b₁ - k) ≤ b₂) := mt hcond.mpr h1
      simp only [h1, h2, ↓reduceIte, mul_zero, map_zero, zero_mul]
  conv_rhs => rw [Finset.sum_congr rfl hrhs_term, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mem_range] at hp
  conv_rhs =>
    rw [show twoJ + 1 = p + (b₂ + 1) + (b₁ - p) by omega,
      Finset.sum_range_add, Finset.sum_range_add]
  have hz1 : ∑ a₁ ∈ Finset.range p,
      (if p ≤ a₁ ∧ a₁ - p ≤ b₂ then
        C (((b₁.choose p : ℝ) * (b₂.choose (a₁ - p) : ℝ)) * (-1 : ℝ) ^ (a₁ - p) *
          c ^ (p + (b₂ - (a₁ - p))) * s ^ ((b₁ - p) + (a₁ - p))) *
          u ^ a₁ * v ^ (twoJ - a₁)
      else 0) = 0 := by
    apply Finset.sum_eq_zero; intro a₁ ha₁; rw [Finset.mem_range] at ha₁
    simp only [show ¬ (p ≤ a₁ ∧ a₁ - p ≤ b₂) by omega, ↓reduceIte]
  have hz2 : ∑ r ∈ Finset.range (b₁ - p),
      (if p ≤ p + (b₂ + 1) + r ∧ p + (b₂ + 1) + r - p ≤ b₂ then
        C (((b₁.choose p : ℝ) * (b₂.choose (p + (b₂ + 1) + r - p) : ℝ)) *
          (-1 : ℝ) ^ (p + (b₂ + 1) + r - p) *
          c ^ (p + (b₂ - (p + (b₂ + 1) + r - p))) *
          s ^ ((b₁ - p) + (p + (b₂ + 1) + r - p))) *
          u ^ (p + (b₂ + 1) + r) * v ^ (twoJ - (p + (b₂ + 1) + r))
      else 0) = 0 := by
    apply Finset.sum_eq_zero; intro r _
    simp only [show ¬ (p ≤ p + (b₂ + 1) + r ∧ p + (b₂ + 1) + r - p ≤ b₂) by omega, ↓reduceIte]
  rw [hz1, zero_add, hz2, add_zero]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.mem_range] at hq
  simp only [Nat.add_sub_cancel_left, Nat.le_add_right, Nat.lt_succ_iff.mp hq, and_self, ↓reduceIte]

/-- Matrix multiplication (addition) theorem for Wigner small-$d$ matrices:
$\sum_{m} d^J_{M, m}(\beta_1) d^J_{m, M'}(\beta_2) = d^J_{M, M'}(\beta_1 + \beta_2)$. -/
theorem wignerSmallD_mul_add (twoJ : ℕ) (twoM twoM' : ℤ) (β₁ β₂ : ℝ) :
    ∑ k ∈ Finset.range (twoJ + 1),
      wignerSmallD twoJ twoM (2 * (k : ℤ) - twoJ) β₁ *
        wignerSmallD twoJ (2 * (k : ℤ) - twoJ) twoM' β₂ =
      wignerSmallD twoJ twoM twoM' (β₁ + β₂) := by
  by_cases h : IsWignerIndex twoJ twoM twoM'
  · set a₁ := ((twoJ : ℤ) + twoM).toNat / 2
    set b₁ := ((twoJ : ℤ) + twoM').toNat / 2
    rcases wigner_index_linear h with ⟨ha₁, ha₂, hb₁, hb₂, _, _, _⟩
    have ha_le : a₁ ≤ twoJ := by omega
    have hb_le : b₁ ≤ twoJ := by omega
    have hM_eq : twoM = 2 * (a₁ : ℤ) - twoJ := by omega
    have hM'_eq : twoM' = 2 * (b₁ : ℤ) - twoJ := by omega
    rw [hM_eq, hM'_eq]
    set u : ℝ[X] := C (Real.cos (β₁ / 2)) * X + C (Real.sin (β₁ / 2)) * 1
    set v : ℝ[X] := C (-Real.sin (β₁ / 2)) * X + C (Real.cos (β₁ / 2)) * 1
    have hcomp1 : C (Real.cos (β₂ / 2)) * u + C (Real.sin (β₂ / 2)) * v =
        C (Real.cos ((β₁ + β₂) / 2)) * X + C (Real.sin ((β₁ + β₂) / 2)) * 1 := by
      rw [show (β₁ + β₂) / 2 = β₁ / 2 + β₂ / 2 by ring, Real.cos_add, Real.sin_add]
      dsimp only [u, v]
      simp only [map_sub, map_add, map_mul, map_neg]; ring
    have hcomp2 : C (-Real.sin (β₂ / 2)) * u + C (Real.cos (β₂ / 2)) * v =
        C (-Real.sin ((β₁ + β₂) / 2)) * X + C (Real.cos ((β₁ + β₂) / 2)) * 1 := by
      rw [show (β₁ + β₂) / 2 = β₁ / 2 + β₂ / 2 by ring, Real.cos_add, Real.sin_add]
      dsimp only [u, v]
      simp only [map_sub, map_add, map_mul, map_neg]; ring
    have hpoly_lhs := wignerSmallD_generating_poly twoJ b₁ hb_le (β₁ + β₂) X 1
    have hpoly_mid := wignerSmallD_generating_poly twoJ b₁ hb_le β₂ u v
    rw [hcomp1, hcomp2] at hpoly_mid
    have hcoeff := congrArg (fun P : ℝ[X] => P.coeff a₁) (hpoly_mid.symm.trans hpoly_lhs)
    have hrhs_coeff :
        (∑ j ∈ Finset.range (twoJ + 1),
          C (Real.sqrt (((b₁.factorial * (twoJ - b₁).factorial : ℕ) : ℝ) /
              ((j.factorial * (twoJ - j).factorial : ℕ) : ℝ)) *
            wignerSmallD twoJ (2 * (j : ℤ) - twoJ) (2 * (b₁ : ℤ) - twoJ) (β₁ + β₂)) *
          X ^ j * 1 ^ (twoJ - j)).coeff a₁ =
        Real.sqrt (((b₁.factorial * (twoJ - b₁).factorial : ℕ) : ℝ) /
            ((a₁.factorial * (twoJ - a₁).factorial : ℕ) : ℝ)) *
          wignerSmallD twoJ (2 * (a₁ : ℤ) - twoJ) (2 * (b₁ : ℤ) - twoJ) (β₁ + β₂) := by
      rw [finset_sum_coeff, Finset.sum_eq_single a₁]
      · simp only [one_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
      · intro j _ hj
        simp only [one_pow, mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          hj.symm, ↓reduceIte, mul_zero]
      · intro ha'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le ha_le)) ha'
    have hlhs_coeff :
        (∑ k ∈ Finset.range (twoJ + 1),
          C (Real.sqrt (((b₁.factorial * (twoJ - b₁).factorial : ℕ) : ℝ) /
              ((k.factorial * (twoJ - k).factorial : ℕ) : ℝ)) *
            wignerSmallD twoJ (2 * (k : ℤ) - twoJ) (2 * (b₁ : ℤ) - twoJ) β₂) *
          u ^ k * v ^ (twoJ - k)).coeff a₁ =
        Real.sqrt (((b₁.factorial * (twoJ - b₁).factorial : ℕ) : ℝ) /
            ((a₁.factorial * (twoJ - a₁).factorial : ℕ) : ℝ)) *
          ∑ k ∈ Finset.range (twoJ + 1),
            wignerSmallD twoJ (2 * (a₁ : ℤ) - twoJ) (2 * (k : ℤ) - twoJ) β₁ *
              wignerSmallD twoJ (2 * (k : ℤ) - twoJ) (2 * (b₁ : ℤ) - twoJ) β₂ := by
      rw [finset_sum_coeff, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      have hk_le : k ≤ twoJ := Nat.lt_succ_iff.mp hk
      rw [mul_assoc, Polynomial.coeff_C_mul, wignerSmallD_generating_poly twoJ k hk_le β₁ X 1,
        finset_sum_coeff, Finset.sum_eq_single a₁]
      · simp only [one_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
        have hsqrt_mul :
            Real.sqrt (((b₁.factorial * (twoJ - b₁).factorial : ℕ) : ℝ) /
              ((k.factorial * (twoJ - k).factorial : ℕ) : ℝ)) *
            Real.sqrt (((k.factorial * (twoJ - k).factorial : ℕ) : ℝ) /
              ((a₁.factorial * (twoJ - a₁).factorial : ℕ) : ℝ)) =
            Real.sqrt (((b₁.factorial * (twoJ - b₁).factorial : ℕ) : ℝ) /
              ((a₁.factorial * (twoJ - a₁).factorial : ℕ) : ℝ)) := by
          rw [← Real.sqrt_mul (by positivity)]
          congr 1
          have hne : ((k.factorial * (twoJ - k).factorial : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hne]
        calc
          Real.sqrt (((b₁.factorial * (twoJ - b₁).factorial : ℕ) : ℝ) /
                ((k.factorial * (twoJ - k).factorial : ℕ) : ℝ)) *
              wignerSmallD twoJ (2 * (k : ℤ) - twoJ) (2 * (b₁ : ℤ) - twoJ) β₂ *
              (Real.sqrt (((k.factorial * (twoJ - k).factorial : ℕ) : ℝ) /
                  ((a₁.factorial * (twoJ - a₁).factorial : ℕ) : ℝ)) *
                wignerSmallD twoJ (2 * (a₁ : ℤ) - twoJ) (2 * (k : ℤ) - twoJ) β₁)
            = (Real.sqrt (((b₁.factorial * (twoJ - b₁).factorial : ℕ) : ℝ) /
                  ((k.factorial * (twoJ - k).factorial : ℕ) : ℝ)) *
                Real.sqrt (((k.factorial * (twoJ - k).factorial : ℕ) : ℝ) /
                  ((a₁.factorial * (twoJ - a₁).factorial : ℕ) : ℝ))) *
              (wignerSmallD twoJ (2 * (a₁ : ℤ) - twoJ) (2 * (k : ℤ) - twoJ) β₁ *
                wignerSmallD twoJ (2 * (k : ℤ) - twoJ) (2 * (b₁ : ℤ) - twoJ) β₂) := by ring
          _ = _ := by rw [hsqrt_mul]
      · intro j _ hj
        simp only [one_pow, mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          hj.symm, ↓reduceIte, mul_zero]
      · intro ha'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le ha_le)) ha'
    rw [hlhs_coeff, hrhs_coeff] at hcoeff
    have hpos : (0 : ℝ) < Real.sqrt (((b₁.factorial * (twoJ - b₁).factorial : ℕ) : ℝ) /
        ((a₁.factorial * (twoJ - a₁).factorial : ℕ) : ℝ)) := by positivity
    exact mul_left_cancel₀ (ne_of_gt hpos) hcoeff
  · rw [wignerSmallD_of_not h]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hM : |twoM| ≤ (twoJ : ℤ) ∧ Even ((twoJ : ℤ) - twoM)
    · have hM' : ¬ (|twoM'| ≤ (twoJ : ℤ) ∧ Even ((twoJ : ℤ) - twoM')) := by
        intro h'; exact h ⟨hM.1, h'.1, hM.2, h'.2⟩
      have h2 : ¬ IsWignerIndex twoJ (2 * (k : ℤ) - twoJ) twoM' := by
        rw [isWignerIndex_iff]; intro h'; exact hM' ⟨h'.2.1, h'.2.2.2⟩
      rw [wignerSmallD_of_not h2, mul_zero]
    · have h1 : ¬ IsWignerIndex twoJ twoM (2 * (k : ℤ) - twoJ) := by
        rw [isWignerIndex_iff]; intro h'; exact hM ⟨h'.1, h'.2.2.1⟩
      rw [wignerSmallD_of_not h1, zero_mul]

/-- Row orthogonality of the Wigner small-$d$ matrix. -/
theorem wignerSmallD_orthogonal_rows (twoJ : ℕ) (twoM twoM' : ℤ) (β : ℝ) :
    ∑ k ∈ Finset.range (twoJ + 1),
      (-1 : ℝ) ^ ((2 * (k : ℤ) - (twoJ : ℤ) - twoM') / 2) *
        wignerSmallD twoJ twoM (2 * (k : ℤ) - twoJ) β *
        wignerSmallD twoJ (2 * (k : ℤ) - twoJ) twoM' β =
      if IsWignerIndex twoJ twoM twoM' ∧ twoM = twoM' then 1 else 0 := by
  have h := wignerSmallD_mul_add twoJ twoM twoM' β (-β)
  rw [add_neg_cancel, wignerSmallD_zero] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro k _
  rw [wignerSmallD_neg_angle]
  ring

/-! ### Explicit Positive and Negative Witnesses -/

/-- Spin-$0$ explicit witness: $d^0_{0, 0}(\beta) = 1$. -/
theorem wignerSmallD_spin_zero_witness (β : ℝ) :
    wignerSmallD 0 0 0 β = 1 := by
  simp [wignerSmallD_zero_spin]

/-- Spin-$1/2$ explicit witnesses for all four entries of $d^{1/2}(\beta)$. -/
theorem wignerSmallD_spin_half_witness (β : ℝ) :
    wignerSmallD 1 1 1 β = Real.cos (β / 2) ∧
      wignerSmallD 1 1 (-1) β = -Real.sin (β / 2) ∧
      wignerSmallD 1 (-1) 1 β = Real.sin (β / 2) ∧
      wignerSmallD 1 (-1) (-1) β = Real.cos (β / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [wignerSmallD_def]; simp [Polynomial.jacobiPoly_zero]
  · rw [wignerSmallD_def]; simp [Polynomial.jacobiPoly_zero]
  · rw [wignerSmallD_def]; simp [Polynomial.jacobiPoly_zero]
  · rw [wignerSmallD_def]; simp [Polynomial.jacobiPoly_zero]

/-- Spin-$1$ explicit witnesses for $d^1_{1, 1}(\beta)$, $d^1_{0, 0}(\beta)$, and
$d^1_{1, -1}(\beta)$. -/
theorem wignerSmallD_spin_one_witness (β : ℝ) :
    wignerSmallD 2 2 2 β = (Real.cos (β / 2)) ^ 2 ∧
      wignerSmallD 2 0 0 β = Real.cos β ∧
      wignerSmallD 2 2 (-2) β = (Real.sin (β / 2)) ^ 2 := by
  have h2m : IsWignerIndex 2 2 (-2) := by
    rw [isWignerIndex_iff]
    exact ⟨by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [wignerSmallD_def]; simp [Polynomial.jacobiPoly_zero]
  · rw [wignerSmallD_def]; simp [Polynomial.jacobiPoly_one]
  · rw [wignerSmallD_def]
    simp only [h2m, ↓reduceIte, wignerSign_def]
    norm_num [Polynomial.jacobiPoly_zero]

/-- Spin-$1$ witnesses at $\beta = \pi / 2$. -/
theorem wignerSmallD_spin_one_pi_div_two_witness :
    wignerSmallD 2 2 0 (Real.pi / 2) = -(Real.sqrt 2 / 2) ∧
      wignerSmallD 2 0 0 (Real.pi / 2) = 0 := by
  have h20 : IsWignerIndex 2 2 0 := by rw [isWignerIndex_iff]; norm_num
  refine ⟨?_, ?_⟩
  · rw [wignerSmallD_def]
    simp only [h20, ↓reduceIte, wignerSign_def]
    have hpi4 : Real.pi / 2 / 2 = Real.pi / 4 := by ring
    norm_num [hpi4, Real.sin_pi_div_four, Real.cos_pi_div_four, Polynomial.jacobiPoly_zero]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 2 : ℝ) * hsq
  · rw [(wignerSmallD_spin_one_witness (Real.pi / 2)).2.1, Real.cos_pi_div_two]

/-- Negative witness: out-of-range spin projection yields $0$. -/
theorem wignerSmallD_out_of_range_witness (β : ℝ) :
    wignerSmallD 1 3 1 β = 0 := by
  apply wignerSmallD_of_not
  rw [isWignerIndex_iff]
  norm_num

/-- Negative witness: parity mismatch between $2J$ and $2M$ yields $0$. -/
theorem wignerSmallD_parity_mismatch_witness (β : ℝ) :
    wignerSmallD 1 0 1 β = 0 := by
  apply wignerSmallD_of_not
  rw [isWignerIndex_iff]
  intro ⟨_, _, ⟨k, hk⟩, _⟩
  omega

/-- Negative witness: $d^{1/2}_{1/2, -1/2}(\pi / 2) \ne d^{1/2}_{-1/2, 1/2}(\pi / 2)$,
demonstrating genuine sign asymmetry under index transposition. -/
theorem wignerSmallD_asymmetry_witness :
    wignerSmallD 1 1 (-1) (Real.pi / 2) ≠ wignerSmallD 1 (-1) 1 (Real.pi / 2) := by
  have h := wignerSmallD_spin_half_witness (Real.pi / 2)
  rw [h.2.1, h.2.2.1, show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
  have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  linarith

end

end RepresentationTheory.SU2
