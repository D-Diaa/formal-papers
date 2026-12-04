module

public import Mathlib.LinearAlgebra.Basis.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum

/-!
# Truncated Product Grothendieck Rings and Line-Bundle Chern Classes

This module constructs the split Grothendieck ring of a product of projective spaces
$\prod_{i=1}^n \mathbb{P}^{d_i - 1}$ together with exact $K_0$-Chern classes of multiples of
line bundles:

1. **Truncated product Grothendieck ring** (`TruncatedProdGrothendieckRing`): for
   `d : Fin n → ℕ` with `[∀ i, NeZero (d i)]`, we construct
   $\mathbb{Z}[y_1, \dots, y_n] / (y_1^{d_1}, \dots, y_n^{d_n}) \simeq
   \mathbb{Z}[x_1, \dots, x_n] / ((x_1 - 1)^{d_1}, \dots, (x_n - 1)^{d_n})$
   on `MultiIndexBox d := ∀ i : Fin n, Fin (d i)` with truncated Cauchy convolution,
   `yMonomial`, `yVar`, `xVar`, `xMonomial`, `rankHom`, and the free $\mathbb{Z}$-bases
   `yBasis` and `xBasis` (`xBasisEquiv`).
2. **Exact $K_0$-Chern classes** (`lineBundleChernClass`): $c_k(m \cdot L) := \binom{m}{k}(L-1)^k$
   over any commutative ring, with boundary normalizations and the specializations $c_2(2L)$,
   $c_2(4L)$, $c_3(4L)$, and $c_4(4L)$.

## Main declarations

* `MultiIndexBox`, `totalDeg`, `totalDim`, `zeroMultiIndex`, `TruncatedProdGrothendieckRing`,
  `yMonomial`, `yVar`, `xVar`, `xMonomial`, `rankHom`, `yBasis`, `xBasisEquiv`, `xBasis`
* `lineBundleChernClass`, `lineBundleChernClass_two_two`, `lineBundleChernClass_four_two`,
  `lineBundleChernClass_four_three`, `lineBundleChernClass_four_four`
-/

public section

namespace AlgebraicGeometry.ProjectiveBundle

/-! ### 1. Truncated product Grothendieck ring -/

section TruncatedProdRing

/-- Multi-index box $\prod_{i=1}^n \{0, \dots, d_i - 1\}$ indexing the monomial basis of
$K_0(\prod_{i=1}^n \mathbb{P}^{d_i - 1})$. -/
abbrev MultiIndexBox {n : ℕ} (d : Fin n → ℕ) : Type :=
  ∀ i : Fin n, Fin (d i)

/-- Total degree $\sum_i \alpha_i$ of a multi-index in `MultiIndexBox d`. -/
def totalDeg {n : ℕ} {d : Fin n → ℕ} (α : MultiIndexBox d) : ℕ :=
  ∑ i : Fin n, (α i : ℕ)

/-- Definitional unfolding of `totalDeg`. -/
theorem totalDeg_def {n : ℕ} {d : Fin n → ℕ} (α : MultiIndexBox d) :
    totalDeg α = ∑ i : Fin n, (α i : ℕ) := by rfl

/-- Total dimension $\sum_i (d_i - 1)$ of $\prod_{i=1}^n \mathbb{P}^{d_i - 1}$. -/
def totalDim {n : ℕ} (d : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, (d i - 1)

/-- Definitional unfolding of `totalDim`. -/
theorem totalDim_def {n : ℕ} (d : Fin n → ℕ) :
    totalDim d = ∑ i : Fin n, (d i - 1) := by rfl

/-- Every multi-index in `MultiIndexBox d` has total degree at most `totalDim d`. -/
theorem totalDeg_le_totalDim {n : ℕ} {d : Fin n → ℕ} (α : MultiIndexBox d) :
    totalDeg α ≤ totalDim d :=
  Finset.sum_le_sum fun i _ ↦ Nat.le_sub_one_of_lt (α i).isLt

/-- The zero multi-index $0 \in \mathrm{MultiIndexBox}(d)$. -/
def zeroMultiIndex {n : ℕ} (d : Fin n → ℕ) [∀ i, NeZero (d i)] : MultiIndexBox d :=
  fun i ↦ ⟨0, Nat.pos_of_ne_zero (NeZero.ne (d i))⟩

/-- Every coordinate of `zeroMultiIndex d` equals `0`. -/
@[simp, grind =]
theorem zeroMultiIndex_apply {n : ℕ} (d : Fin n → ℕ) [∀ i, NeZero (d i)] (i : Fin n) :
    ((zeroMultiIndex d i : Fin (d i)) : ℕ) = 0 := by rfl

/-- The total degree of `zeroMultiIndex d` is `0`. -/
@[simp, grind =]
theorem totalDeg_zeroMultiIndex {n : ℕ} (d : Fin n → ℕ) [∀ i, NeZero (d i)] :
    totalDeg (zeroMultiIndex d) = 0 := by simp [totalDeg_def]

/-- A multi-index has total degree `0` iff it equals `zeroMultiIndex d`. -/
theorem totalDeg_eq_zero_iff {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)] (α : MultiIndexBox d) :
    totalDeg α = 0 ↔ α = zeroMultiIndex d :=
  ⟨fun h ↦ funext fun i ↦ Fin.ext (Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ i)),
    fun h ↦ h ▸ totalDeg_zeroMultiIndex d⟩

/-- Split Grothendieck ring $\mathbb{Z}[y_1, \dots, y_n]/(y_1^{d_1}, \dots, y_n^{d_n})$ of a
product of projective spaces $\prod_{i=1}^n \mathbb{P}^{d_i - 1}$. -/
@[ext]
structure TruncatedProdGrothendieckRing {n : ℕ} (d : Fin n → ℕ) where
  /-- Coefficient of the monomial $y^\alpha$. -/
  coeff : MultiIndexBox d → ℤ

namespace TruncatedProdGrothendieckRing

variable {n : ℕ} {d : Fin n → ℕ}

/-- Monomial basis element $y^\alpha$ (indicator at `α`). -/
def yMonomial (α : MultiIndexBox d) : TruncatedProdGrothendieckRing d :=
  ⟨fun β ↦ if β = α then 1 else 0⟩

/-- Definitional unfolding of `yMonomial`. -/
theorem yMonomial_coeff (α β : MultiIndexBox d) :
    (yMonomial α).coeff β = if β = α then 1 else 0 := by rfl

/-- The diagonal coefficient of `yMonomial α` is `1`. -/
@[simp, grind =]
theorem yMonomial_coeff_self (α : MultiIndexBox d) : (yMonomial α).coeff α = 1 := by
  simp [yMonomial_coeff]

/-- Off-diagonal coefficients of `yMonomial α` vanish. -/
@[simp, grind =]
theorem yMonomial_coeff_of_ne {α β : MultiIndexBox d} (h : β ≠ α) :
    (yMonomial α).coeff β = 0 := by simp [yMonomial_coeff, h]

/-- Coordinatewise zero element of `TruncatedProdGrothendieckRing d`. -/
instance : Zero (TruncatedProdGrothendieckRing d) := ⟨⟨fun _ ↦ 0⟩⟩

/-- Coordinatewise addition on `TruncatedProdGrothendieckRing d`. -/
instance : Add (TruncatedProdGrothendieckRing d) := ⟨fun f g ↦ ⟨fun α ↦ f.coeff α + g.coeff α⟩⟩

/-- Coordinatewise negation on `TruncatedProdGrothendieckRing d`. -/
instance : Neg (TruncatedProdGrothendieckRing d) := ⟨fun f ↦ ⟨fun α ↦ -f.coeff α⟩⟩

/-- Coordinatewise subtraction on `TruncatedProdGrothendieckRing d`. -/
instance : Sub (TruncatedProdGrothendieckRing d) := ⟨fun f g ↦ ⟨fun α ↦ f.coeff α - g.coeff α⟩⟩

/-- Coordinatewise `ℕ`-scalar multiplication on `TruncatedProdGrothendieckRing d`. -/
instance : SMul ℕ (TruncatedProdGrothendieckRing d) :=
  ⟨fun k f ↦ ⟨fun α ↦ (k : ℤ) * f.coeff α⟩⟩

/-- Coordinatewise `ℤ`-scalar multiplication on `TruncatedProdGrothendieckRing d`. -/
instance : SMul ℤ (TruncatedProdGrothendieckRing d) := ⟨fun k f ↦ ⟨fun α ↦ k * f.coeff α⟩⟩

/-- Truncated Cauchy convolution product on `TruncatedProdGrothendieckRing d`. -/
instance : Mul (TruncatedProdGrothendieckRing d) :=
  ⟨fun f g ↦ ⟨fun α ↦ ∑ β : MultiIndexBox d,
    if ∀ i, (β i : ℕ) ≤ (α i : ℕ) then
      f.coeff β * g.coeff (fun i ↦ ⟨(α i : ℕ) - (β i : ℕ),
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (α i).isLt⟩)
    else 0⟩⟩

/-- Every coefficient of `0` vanishes. -/
@[simp, grind =] theorem zero_coeff (α : MultiIndexBox d) :
    (0 : TruncatedProdGrothendieckRing d).coeff α = 0 := by rfl

/-- Coefficients of a sum are sums of coefficients. -/
@[simp, grind =] theorem add_coeff (f g : TruncatedProdGrothendieckRing d) (α : MultiIndexBox d) :
    (f + g).coeff α = f.coeff α + g.coeff α := by rfl

/-- Coefficients of a negation are negated coefficients. -/
@[simp, grind =] theorem neg_coeff (f : TruncatedProdGrothendieckRing d) (α : MultiIndexBox d) :
    (-f).coeff α = -f.coeff α := by rfl

/-- Coefficients of a difference are differences of coefficients. -/
@[simp, grind =] theorem sub_coeff (f g : TruncatedProdGrothendieckRing d) (α : MultiIndexBox d) :
    (f - g).coeff α = f.coeff α - g.coeff α := by rfl

/-- Coefficients of an `ℕ`-scalar multiple scale coordinatewise. -/
@[simp, grind =] theorem nsmul_coeff (k : ℕ) (f : TruncatedProdGrothendieckRing d)
    (α : MultiIndexBox d) : (k • f).coeff α = (k : ℤ) * f.coeff α := by rfl

/-- Coefficients of a `ℤ`-scalar multiple scale coordinatewise. -/
@[simp, grind =] theorem zsmul_coeff (k : ℤ) (f : TruncatedProdGrothendieckRing d)
    (α : MultiIndexBox d) : (k • f).coeff α = k * f.coeff α := by rfl

/-- Coefficient formula for truncated Cauchy convolution multiplication. -/
theorem mul_coeff (f g : TruncatedProdGrothendieckRing d) (α : MultiIndexBox d) :
    (f * g).coeff α = ∑ β : MultiIndexBox d,
      if ∀ i, (β i : ℕ) ≤ (α i : ℕ) then
        f.coeff β * g.coeff (fun i ↦ ⟨(α i : ℕ) - (β i : ℕ),
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) (α i).isLt⟩)
      else 0 := by rfl

/-- Coordinatewise abelian group structure on `TruncatedProdGrothendieckRing d`. -/
instance : AddCommGroup (TruncatedProdGrothendieckRing d) where
  add_assoc _ _ _ := by ext α; exact add_assoc _ _ _
  zero_add _ := by ext α; exact zero_add _
  add_zero _ := by ext α; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero _ := by ext α; simp
  nsmul_succ _ _ := by ext α; simp [add_mul]
  zsmul := (· • ·)
  zsmul_zero' _ := by ext α; simp
  zsmul_succ' _ _ := by ext α; simp [add_mul]
  zsmul_neg' _ _ := by ext α; simp [Int.negSucc_eq]; ring
  neg_add_cancel _ := by ext α; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext α; exact sub_eq_add_neg _ _
  add_comm _ _ := by ext α; exact add_comm _ _

/-- Coefficients commute with finite sums. -/
@[simp, grind =]
theorem sum_coeff {ι : Type*} (s : Finset ι) (f : ι → TruncatedProdGrothendieckRing d)
    (α : MultiIndexBox d) : (∑ i ∈ s, f i).coeff α = ∑ i ∈ s, (f i).coeff α := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

/-- Coordinate expansion $f = \sum_\alpha f_\alpha \cdot y^\alpha$. -/
theorem eq_sum_coeff_smul_yMonomial (f : TruncatedProdGrothendieckRing d) :
    f = ∑ α : MultiIndexBox d, f.coeff α • yMonomial α := by
  ext β; simp [yMonomial_coeff]

private theorem left_distrib_aux (f g h : TruncatedProdGrothendieckRing d) :
    f * (g + h) = f * g + f * h := by
  ext α; simp only [mul_coeff, add_coeff, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun β _ ↦ by split_ifs <;> ring

private theorem right_distrib_aux (f g h : TruncatedProdGrothendieckRing d) :
    (f + g) * h = f * h + g * h := by
  ext α; simp only [mul_coeff, add_coeff, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun β _ ↦ by split_ifs <;> ring

private theorem zsmul_mul_aux (c : ℤ) (f g : TruncatedProdGrothendieckRing d) :
    (c • f) * g = c • (f * g) := by
  ext α; simp only [mul_coeff, zsmul_coeff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ ↦ by split_ifs <;> ring

private theorem mul_zsmul_aux (c : ℤ) (f g : TruncatedProdGrothendieckRing d) :
    f * (c • g) = c • (f * g) := by
  ext α; simp only [mul_coeff, zsmul_coeff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ ↦ by split_ifs <;> ring

private theorem sum_mul_aux {ι : Type*} (s : Finset ι) (f : ι → TruncatedProdGrothendieckRing d)
    (g : TruncatedProdGrothendieckRing d) : (∑ i ∈ s, f i) * g = ∑ i ∈ s, f i * g := by
  induction s using Finset.cons_induction with
  | empty => ext α; simp [mul_coeff]
  | cons a s ha ih => simp [right_distrib_aux, ih]

private theorem mul_sum_aux {ι : Type*} (s : Finset ι) (f : TruncatedProdGrothendieckRing d)
    (g : ι → TruncatedProdGrothendieckRing d) : f * (∑ i ∈ s, g i) = ∑ i ∈ s, f * g i := by
  induction s using Finset.cons_induction with
  | empty => ext α; simp [mul_coeff]
  | cons a s ha ih => simp [left_distrib_aux, ih]

/-- Product of two $y$-monomials when the coordinatewise sum stays inside the box. -/
theorem yMonomial_mul_of_lt {α β : MultiIndexBox d} (h : ∀ i, (α i : ℕ) + (β i : ℕ) < d i) :
    yMonomial α * yMonomial β = yMonomial (fun i ↦ ⟨(α i : ℕ) + (β i : ℕ), h i⟩) := by
  ext γ
  rw [mul_coeff, Finset.sum_eq_single α]
  · simp only [yMonomial_coeff_self, one_mul, yMonomial_coeff]
    by_cases hle : ∀ i, (α i : ℕ) ≤ (γ i : ℕ)
    · simp only [hle]
      by_cases hγ : γ = fun i ↦ ⟨(α i : ℕ) + (β i : ℕ), h i⟩
      · subst hγ; simp
      · have hne : (fun i ↦ (⟨(γ i : ℕ) - (α i : ℕ),
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) (γ i).isLt⟩ : Fin (d i))) ≠ β := fun hfun ↦ by
          apply hγ; funext i; apply Fin.ext
          have hi := congrArg (fun f : MultiIndexBox d ↦ (f i : ℕ)) hfun
          have := hle i; dsimp at hi ⊢; omega
        simp [hne, hγ]
    · simp only [hle, ↓reduceIte]
      have hne : γ ≠ fun i ↦ ⟨(α i : ℕ) + (β i : ℕ), h i⟩ := fun hγ ↦
        hle (hγ ▸ fun i ↦ Nat.le_add_right _ _)
      simp [hne]
  · intro δ _ hδα; simp [yMonomial_coeff_of_ne hδα]
  · intro hα; exact absurd (Finset.mem_univ α) hα

/-- Product of two $y$-monomials vanishes whenever some coordinate sum reaches $d_i$. -/
theorem yMonomial_mul_eq_zero_of_exists {α β : MultiIndexBox d}
    (h : ∃ i, d i ≤ (α i : ℕ) + (β i : ℕ)) : yMonomial α * yMonomial β = 0 := by
  ext γ
  rw [mul_coeff, zero_coeff, Finset.sum_eq_single α]
  · simp only [yMonomial_coeff_self, one_mul]
    split_ifs with hle
    · rw [yMonomial_coeff_of_ne]
      intro hEq; obtain ⟨i, hi⟩ := h
      have hsub := congrArg (fun f : MultiIndexBox d ↦ (f i : ℕ)) hEq
      have hγ := (γ i).isLt; have hlei := hle i; dsimp at hsub; omega
    · rfl
  · intro δ _ hδα; simp [yMonomial_coeff_of_ne hδα]
  · intro hα; exact absurd (Finset.mem_univ α) hα

private theorem yMonomial_mul_comm (α β : MultiIndexBox d) :
    yMonomial α * yMonomial β = yMonomial β * yMonomial α := by
  by_cases h : ∀ i, (α i : ℕ) + (β i : ℕ) < d i
  · rw [yMonomial_mul_of_lt h, yMonomial_mul_of_lt fun i ↦ by rw [add_comm]; exact h i]
    congr 1; funext i; exact Fin.ext (add_comm _ _)
  · push Not at h
    rw [yMonomial_mul_eq_zero_of_exists h,
      yMonomial_mul_eq_zero_of_exists (let ⟨i, hi⟩ := h; ⟨i, by rw [add_comm]; exact hi⟩)]

private theorem yMonomial_mul_assoc (α β γ : MultiIndexBox d) :
    yMonomial α * yMonomial β * yMonomial γ = yMonomial α * (yMonomial β * yMonomial γ) := by
  have hzL : ∀ f : TruncatedProdGrothendieckRing d, 0 * f = 0 := fun f ↦ by ext a; simp [mul_coeff]
  have hzR : ∀ f : TruncatedProdGrothendieckRing d, f * 0 = 0 := fun f ↦ by ext a; simp [mul_coeff]
  by_cases hab : ∀ i, (α i : ℕ) + (β i : ℕ) < d i
  · rw [yMonomial_mul_of_lt hab]
    by_cases hbc : ∀ i, (β i : ℕ) + (γ i : ℕ) < d i
    · rw [yMonomial_mul_of_lt hbc]
      by_cases habc : ∀ i, (α i : ℕ) + (β i : ℕ) + (γ i : ℕ) < d i
      · rw [yMonomial_mul_of_lt habc, yMonomial_mul_of_lt fun i ↦ by rw [← add_assoc]; exact habc i]
        congr 1; funext i; exact Fin.ext (add_assoc _ _ _)
      · push Not at habc
        rw [yMonomial_mul_eq_zero_of_exists habc,
          yMonomial_mul_eq_zero_of_exists (let ⟨i, hi⟩ := habc; ⟨i, by rw [← add_assoc]; exact hi⟩)]
    · push Not at hbc
      rw [yMonomial_mul_eq_zero_of_exists hbc, hzR,
        yMonomial_mul_eq_zero_of_exists (let ⟨i, hi⟩ := hbc; ⟨i, by dsimp; omega⟩)]
  · push Not at hab
    rw [yMonomial_mul_eq_zero_of_exists hab, hzL]
    by_cases hbc : ∀ i, (β i : ℕ) + (γ i : ℕ) < d i
    · rw [yMonomial_mul_of_lt hbc,
        yMonomial_mul_eq_zero_of_exists (let ⟨i, hi⟩ := hab; ⟨i, by dsimp; omega⟩)]
    · push Not at hbc
      rw [yMonomial_mul_eq_zero_of_exists hbc, hzR]

private theorem mul_comm_aux (f g : TruncatedProdGrothendieckRing d) : f * g = g * f := by
  conv_lhs => rw [eq_sum_coeff_smul_yMonomial f, eq_sum_coeff_smul_yMonomial g]
  conv_rhs => rw [eq_sum_coeff_smul_yMonomial g, eq_sum_coeff_smul_yMonomial f]
  simp only [sum_mul_aux, mul_sum_aux, zsmul_mul_aux, mul_zsmul_aux, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by
    rw [smul_comm, yMonomial_mul_comm]

private theorem mul_assoc_aux (f g h : TruncatedProdGrothendieckRing d) :
    f * g * h = f * (g * h) := by
  conv_lhs =>
    rw [eq_sum_coeff_smul_yMonomial f, eq_sum_coeff_smul_yMonomial g, eq_sum_coeff_smul_yMonomial h]
  conv_rhs =>
    rw [eq_sum_coeff_smul_yMonomial f, eq_sum_coeff_smul_yMonomial g, eq_sum_coeff_smul_yMonomial h]
  simp only [sum_mul_aux, mul_sum_aux, zsmul_mul_aux, mul_zsmul_aux, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by rw [yMonomial_mul_assoc]

/-- If `α ≤ γ` coordinatewise and `totalDeg γ ≤ totalDeg α`, then `γ = α`. -/
private theorem eq_of_le_of_totalDeg_le {α γ : MultiIndexBox d}
    (hle : ∀ i, (α i : ℕ) ≤ (γ i : ℕ)) (hdeg : totalDeg γ ≤ totalDeg α) : γ = α := by
  funext i; apply Fin.ext
  have hsub : ∑ j : Fin n, ((γ j : ℕ) - (α j : ℕ)) = 0 := by
    have h1 := Finset.sum_add_distrib (s := Finset.univ)
      (f := fun j : Fin n ↦ (γ j : ℕ) - (α j : ℕ)) (g := fun j ↦ (α j : ℕ))
    have h2 : ∑ j : Fin n, ((γ j : ℕ) - (α j : ℕ) + (α j : ℕ)) = ∑ j : Fin n, (γ j : ℕ) :=
      Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hle j)
    rw [totalDeg_def, totalDeg_def] at hdeg; omega
  have h0 := Finset.sum_eq_zero_iff.mp hsub i (Finset.mem_univ i)
  have hlei := hle i; omega

variable [∀ i, NeZero (d i)]

/-- Multiplicative identity $1 = y^0$ of `TruncatedProdGrothendieckRing d`. -/
instance : One (TruncatedProdGrothendieckRing d) := ⟨yMonomial (zeroMultiIndex d)⟩

/-- Definitional unfolding of `1` as `yMonomial (zeroMultiIndex d)`. -/
theorem one_def : (1 : TruncatedProdGrothendieckRing d) = yMonomial (zeroMultiIndex d) := by rfl

/-- Coefficient formula for the multiplicative identity `1`. -/
@[simp, grind =]
theorem one_coeff (α : MultiIndexBox d) :
    (1 : TruncatedProdGrothendieckRing d).coeff α = if α = zeroMultiIndex d then 1 else 0 := by rfl

private theorem one_mul_aux (f : TruncatedProdGrothendieckRing d) : 1 * f = f := by
  conv_lhs => rw [one_def, eq_sum_coeff_smul_yMonomial f]
  conv_rhs => rw [eq_sum_coeff_smul_yMonomial f]
  simp only [mul_sum_aux, mul_zsmul_aux]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [yMonomial_mul_of_lt fun i ↦ by simp]
  congr 2; funext i; exact Fin.ext (zero_add _)

/-- Commutative ring structure on `TruncatedProdGrothendieckRing d`. -/
instance : CommRing (TruncatedProdGrothendieckRing d) where
  left_distrib f g h := by exact left_distrib_aux f g h
  right_distrib f g h := by exact right_distrib_aux f g h
  zero_mul f := by ext α; simp [mul_coeff]
  mul_zero f := by ext α; simp [mul_coeff]
  mul_assoc f g h := by exact mul_assoc_aux f g h
  one_mul f := by exact one_mul_aux f
  mul_one f := by rw [mul_comm_aux]; exact one_mul_aux f
  mul_comm f g := by exact mul_comm_aux f g

/-- The $i$-th nilpotent generator $y_i = x_i - 1$ (equal to $0$ when $d_i = 1$). -/
def yVar (d : Fin n → ℕ) [∀ i, NeZero (d i)] (i : Fin n) : TruncatedProdGrothendieckRing d :=
  if h : 1 < d i then
    yMonomial (fun j ↦ if hij : j = i then ⟨1, hij ▸ h⟩ else zeroMultiIndex d j)
  else 0

/-- Definitional unfolding of `yVar`. -/
theorem yVar_def (d : Fin n → ℕ) [∀ i, NeZero (d i)] (i : Fin n) :
    yVar d i = if h : 1 < d i then
      yMonomial (fun j ↦ if hij : j = i then ⟨1, hij ▸ h⟩ else zeroMultiIndex d j)
    else 0 := by rfl

/-- When `1 < d i`, `yVar d i` equals the degree-$1$ unit-vector `yMonomial`. -/
theorem yVar_eq_yMonomial_of_one_lt (d : Fin n → ℕ) [∀ i, NeZero (d i)] {i : Fin n} (h : 1 < d i) :
    yVar d i = yMonomial (fun j ↦ if hij : j = i then ⟨1, hij ▸ h⟩ else zeroMultiIndex d j) := by
  simp [yVar_def, h]

/-- When `d i = 1`, the nilpotent generator `yVar d i` vanishes. -/
theorem yVar_eq_zero_of_eq_one (d : Fin n → ℕ) [∀ i, NeZero (d i)] {i : Fin n} (h : d i = 1) :
    yVar d i = 0 := by
  simp [yVar_def, h]

/-- The $i$-th tautological line-bundle generator $x_i = 1 + y_i$. -/
def xVar (d : Fin n → ℕ) [∀ i, NeZero (d i)] (i : Fin n) : TruncatedProdGrothendieckRing d :=
  1 + yVar d i

/-- Definitional unfolding of `xVar`. -/
theorem xVar_def (d : Fin n → ℕ) [∀ i, NeZero (d i)] (i : Fin n) :
    xVar d i = 1 + yVar d i := by rfl

/-- Identity $x_i - 1 = y_i$ relating tautological and nilpotent generators. -/
@[simp, grind =]
theorem xVar_sub_one (d : Fin n → ℕ) [∀ i, NeZero (d i)] (i : Fin n) :
    xVar d i - 1 = yVar d i := by simp [xVar_def]

/-- Monomial $x^\alpha = \prod_i x_i^{\alpha_i}$ in the tautological generators. -/
def xMonomial (d : Fin n → ℕ) [∀ i, NeZero (d i)] (α : MultiIndexBox d) :
    TruncatedProdGrothendieckRing d :=
  ∏ i : Fin n, (xVar d i) ^ (α i : ℕ)

/-- Definitional unfolding of `xMonomial`. -/
theorem xMonomial_def (d : Fin n → ℕ) [∀ i, NeZero (d i)] (α : MultiIndexBox d) :
    xMonomial d α = ∏ i : Fin n, (xVar d i) ^ (α i : ℕ) := by rfl

/-- Power of a nilpotent generator $y_i^k = y^{k e_i}$ for $k < d_i$. -/
theorem yVar_pow_of_lt (d : Fin n → ℕ) [∀ i, NeZero (d i)] (i : Fin n) {k : ℕ} (hk : k < d i) :
    (yVar d i) ^ k = yMonomial (fun j ↦ if hij : j = i then ⟨k, hij ▸ hk⟩
      else zeroMultiIndex d j) := by
  induction k with
  | zero => rw [pow_zero, one_def]; congr 1; funext j; split_ifs <;> exact Fin.ext rfl
  | succ k ih =>
    have h1 : 1 < d i := by omega
    rw [pow_succ, ih (by omega), yVar_eq_yMonomial_of_one_lt d h1, yMonomial_mul_of_lt]
    · congr 1; funext j; split_ifs <;> apply Fin.ext <;> simp
    · intro j; by_cases hij : j = i
      · subst hij; simp [hk]
      · simp [hij, Nat.pos_of_ne_zero (NeZero.ne (d j))]

/-- Nilpotency relation $y_i^{d_i} = 0$ in `TruncatedProdGrothendieckRing d`. -/
@[simp, grind =]
theorem yVar_pow_eq_zero (d : Fin n → ℕ) [∀ i, NeZero (d i)] (i : Fin n) :
    (yVar d i) ^ (d i) = 0 := by
  have hpos : 0 < d i := Nat.pos_of_ne_zero (NeZero.ne (d i))
  by_cases h1 : 1 < d i
  · rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt hpos), pow_succ,
      yVar_pow_of_lt d i (Nat.sub_lt hpos Nat.one_pos), yVar_eq_yMonomial_of_one_lt d h1]
    exact yMonomial_mul_eq_zero_of_exists ⟨i, by simp; omega⟩
  · have hd1 : d i = 1 := by omega
    rw [yVar_eq_zero_of_eq_one d hd1, hd1, pow_one]

/-- Defining relation $(x_i - 1)^{d_i} = 0$ in `TruncatedProdGrothendieckRing d`. -/
@[grind =]
theorem xVar_sub_one_pow_eq_zero (d : Fin n → ℕ) [∀ i, NeZero (d i)] (i : Fin n) :
    (xVar d i - 1) ^ (d i) = 0 := by rw [xVar_sub_one, yVar_pow_eq_zero]

/-- Factorization $y^\alpha = \prod_i y_i^{\alpha_i}$. -/
theorem yMonomial_eq_prod_yVar (d : Fin n → ℕ) [∀ i, NeZero (d i)] (α : MultiIndexBox d) :
    yMonomial α = ∏ i : Fin n, (yVar d i) ^ (α i : ℕ) := by
  suffices ∀ s : Finset (Fin n),
      yMonomial (fun j ↦ if j ∈ s then α j else zeroMultiIndex d j) =
        ∏ i ∈ s, (yVar d i) ^ (α i : ℕ) by simpa using this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simp [one_def]
  | cons a s ha ih =>
    rw [Finset.prod_cons, ← ih, yVar_pow_of_lt d a (α a).isLt, yMonomial_mul_of_lt]
    · congr 1; funext j; by_cases hja : j = a
      · subst hja; apply Fin.ext; simp [ha]
      · simp [hja]
    · intro j; by_cases hja : j = a
      · subst hja; simp [ha]
      · by_cases hjs : j ∈ s <;> simp [hja, hjs, Nat.pos_of_ne_zero (NeZero.ne (d j))]

/-- Augmentation (rank) ring homomorphism $\varepsilon : f \mapsto f_0$. -/
def rankHom (d : Fin n → ℕ) [∀ i, NeZero (d i)] : TruncatedProdGrothendieckRing d →+* ℤ where
  toFun f := f.coeff (zeroMultiIndex d)
  map_one' := by simp [one_coeff]
  map_mul' f g := by
    rw [mul_coeff, Finset.sum_eq_single (zeroMultiIndex d)]
    · split_ifs with hle
      · have hsub : (fun i ↦ (⟨(zeroMultiIndex d i : ℕ) - (zeroMultiIndex d i : ℕ),
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) (zeroMultiIndex d i).isLt⟩ : Fin (d i))) =
            zeroMultiIndex d := by funext i; exact Fin.ext (Nat.sub_self _)
        rw [hsub]
      · exfalso; exact hle fun _ ↦ le_rfl
    · intro β _ hβ
      split_ifs with hle
      · exfalso; apply hβ; funext i; apply Fin.ext; have := hle i; simp at this ⊢; omega
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `rankHom`. -/
theorem rankHom_apply (d : Fin n → ℕ) [∀ i, NeZero (d i)] (f : TruncatedProdGrothendieckRing d) :
    rankHom d f = f.coeff (zeroMultiIndex d) := by rfl

/-- The rank augmentation vanishes on every nilpotent generator $y_i$. -/
@[simp, grind =]
theorem rankHom_yVar (d : Fin n → ℕ) [∀ i, NeZero (d i)] (i : Fin n) :
    rankHom d (yVar d i) = 0 := by
  rw [rankHom_apply, yVar_def]; split_ifs with h
  · rw [yMonomial_coeff_of_ne]
    intro hEq; have := congrArg (fun f : MultiIndexBox d ↦ (f i : ℕ)) hEq; simp at this
  · rfl

/-- The rank augmentation sends every tautological generator $x_i$ to $1$. -/
@[simp, grind =]
theorem rankHom_xVar (d : Fin n → ℕ) [∀ i, NeZero (d i)] (i : Fin n) :
    rankHom d (xVar d i) = 1 := by simp [xVar_def]

/-- The rank augmentation sends every tautological monomial $x^\alpha$ to $1$. -/
@[simp, grind =]
theorem rankHom_xMonomial (d : Fin n → ℕ) [∀ i, NeZero (d i)] (α : MultiIndexBox d) :
    rankHom d (xMonomial d α) = 1 := by simp [xMonomial_def]

/-- Linear equivalence sending an element to its $y$-monomial coordinate vector. -/
def yCoordEquiv (d : Fin n → ℕ) : TruncatedProdGrothendieckRing d ≃ₗ[ℤ] (MultiIndexBox d → ℤ) where
  toFun f := f.coeff
  invFun c := ⟨c⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forward evaluation of `yCoordEquiv` returns the coefficient function. -/
@[simp, grind =]
theorem yCoordEquiv_apply (d : Fin n → ℕ) (f : TruncatedProdGrothendieckRing d) :
    yCoordEquiv d f = f.coeff := by rfl

/-- Inverse evaluation of `yCoordEquiv` constructs an element from its coordinates. -/
@[simp, grind =]
theorem yCoordEquiv_symm_apply (d : Fin n → ℕ) (c : MultiIndexBox d → ℤ) :
    (yCoordEquiv d).symm c = ⟨c⟩ := by rfl

/-- Free $\mathbb{Z}$-basis of `TruncatedProdGrothendieckRing d` given by `yMonomial`. -/
noncomputable def yBasis (d : Fin n → ℕ) :
    Module.Basis (MultiIndexBox d) ℤ (TruncatedProdGrothendieckRing d) :=
  Module.Basis.ofEquivFun (yCoordEquiv d)

/-- The basis element `yBasis d α` equals `yMonomial α`. -/
@[simp, grind =]
theorem yBasis_apply (d : Fin n → ℕ) (α : MultiIndexBox d) : yBasis d α = yMonomial α := by
  rw [yBasis, Module.Basis.coe_ofEquivFun]; ext β
  change (Pi.single α (1 : ℤ) : MultiIndexBox d → ℤ) β = if β = α then 1 else 0
  by_cases h : β = α
  · subst h; simp
  · simp [h]

/-- The coordinate of `f` in `yBasis d` at `α` is `f.coeff α`. -/
@[simp, grind =]
theorem yBasis_repr_apply (d : Fin n → ℕ) (f : TruncatedProdGrothendieckRing d)
    (α : MultiIndexBox d) : (yBasis d).repr f α = f.coeff α :=
  Module.Basis.ofEquivFun_repr_apply (yCoordEquiv d) f α

/-- Explicit binomial expansion of $x^\alpha = \prod_i (1 + y_i)^{\alpha_i}$ in the $y$-basis. -/
theorem coeff_xMonomial (d : Fin n → ℕ) [∀ i, NeZero (d i)] (α β : MultiIndexBox d) :
    (xMonomial d α).coeff β = ∏ i : Fin n, ((α i : ℕ).choose (β i : ℕ) : ℤ) := by
  have hexp : xMonomial d α =
      ∑ γ : MultiIndexBox d, (∏ i : Fin n, ((α i : ℕ).choose (γ i : ℕ) : ℤ)) • yMonomial γ := by
    rw [xMonomial_def]
    have hfactor : ∀ i : Fin n, (xVar d i) ^ (α i : ℕ) =
        ∑ k : Fin (d i), (((α i : ℕ).choose (k : ℕ) : ℤ) • (yVar d i) ^ (k : ℕ)) := by
      intro i; rw [xVar_def, add_comm, add_pow]
      rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt (α i).isLt))]
      · rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [zsmul_eq_mul, mul_comm]
      · intro k _ hk
        have hgt : (α i : ℕ) < k := by rw [Finset.mem_range] at hk; omega
        simp [Nat.choose_eq_zero_of_lt hgt]
    simp_rw [hfactor]; rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [yMonomial_eq_prod_yVar]
    simp only [zsmul_eq_mul, Finset.prod_mul_distrib, Int.cast_prod]
  rw [hexp, sum_coeff]
  simp only [zsmul_coeff, yMonomial_coeff]
  simp

/-- Coefficient of $y^\beta$ in $x^\alpha$ vanishes unless $\beta_i \le \alpha_i$ for every $i$. -/
theorem coeff_xMonomial_eq_zero_of_not_le (d : Fin n → ℕ) [∀ i, NeZero (d i)]
    {α β : MultiIndexBox d} (h : ¬ ∀ i, (β i : ℕ) ≤ (α i : ℕ)) :
    (xMonomial d α).coeff β = 0 := by
  push Not at h; obtain ⟨i, hi⟩ := h; rw [coeff_xMonomial]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.choose_eq_zero_of_lt hi])

/-- The leading $y^\alpha$-coefficient of $x^\alpha$ is `1`. -/
@[simp, grind =]
theorem coeff_xMonomial_self (d : Fin n → ℕ) [∀ i, NeZero (d i)] (α : MultiIndexBox d) :
    (xMonomial d α).coeff α = 1 := by simp [coeff_xMonomial]

/-- Unitriangular $x$-monomial linear combination map $c \mapsto \sum_\alpha c_\alpha x^\alpha$. -/
private def xLinComb (d : Fin n → ℕ) [∀ i, NeZero (d i)] :
    (MultiIndexBox d → ℤ) →ₗ[ℤ] TruncatedProdGrothendieckRing d where
  toFun c := ∑ α : MultiIndexBox d, c α • xMonomial d α
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, mul_assoc]

private theorem xLinComb_bijective (d : Fin n → ℕ) [∀ i, NeZero (d i)] :
    Function.Bijective (xLinComb d) := by
  constructor
  · intro c₁ c₂ h
    have hzero : xLinComb d (c₁ - c₂) = 0 := by rw [map_sub, h, sub_self]
    by_contra hne
    have hs : (Finset.univ.filter fun γ : MultiIndexBox d ↦ (c₁ - c₂) γ ≠ 0).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hne; funext γ
      have hmem : γ ∉ Finset.univ.filter fun γ : MultiIndexBox d ↦ (c₁ - c₂) γ ≠ 0 := by
        rw [hempty]; exact Finset.notMem_empty _
      simpa [sub_eq_zero] using hmem
    obtain ⟨α, hαmem, hαmax⟩ := Finset.exists_max_image _ totalDeg hs
    have hcoeff := congrArg (fun f : TruncatedProdGrothendieckRing d ↦ f.coeff α) hzero
    simp only [xLinComb, LinearMap.coe_mk, AddHom.coe_mk, sum_coeff, zsmul_coeff,
      zero_coeff] at hcoeff
    rw [Finset.sum_eq_single α] at hcoeff
    · simp only [coeff_xMonomial_self, mul_one] at hcoeff
      exact (Finset.mem_filter.mp hαmem).2 hcoeff
    · intro γ _ hγα; by_cases hγ0 : (c₁ - c₂) γ = 0
      · simp [hγ0]
      · have hle_deg := hαmax γ (Finset.mem_filter.mpr ⟨Finset.mem_univ γ, hγ0⟩)
        rw [coeff_xMonomial_eq_zero_of_not_le d fun hle ↦ hγα (eq_of_le_of_totalDeg_le hle hle_deg),
          mul_zero]
    · intro hαu; exact absurd (Finset.mem_univ α) hαu
  · intro f
    suffices ∀ m : ℕ, (∀ α, m < totalDeg α → f.coeff α = 0) → ∃ c, xLinComb d c = f from
      this (totalDim d) fun α hlt ↦ absurd (totalDeg_le_totalDim α) (not_le_of_gt hlt)
    intro m; induction m generalizing f with
    | zero =>
      intro hf
      refine ⟨fun α ↦ if α = zeroMultiIndex d then f.coeff (zeroMultiIndex d) else 0, ?_⟩
      ext β; simp only [xLinComb, LinearMap.coe_mk, AddHom.coe_mk, sum_coeff, zsmul_coeff]
      rw [Finset.sum_eq_single (zeroMultiIndex d)]
      · by_cases hβ : β = zeroMultiIndex d
        · subst hβ; simp
        · have hnotle : ¬ ∀ i, (β i : ℕ) ≤ (zeroMultiIndex d i : ℕ) := fun hle ↦
            hβ (funext fun i ↦ Fin.ext (by have := hle i; simp at this ⊢; omega))
          simp only [↓reduceIte, coeff_xMonomial_eq_zero_of_not_le d hnotle, mul_zero]
          exact (hf β (Nat.pos_of_ne_zero ((totalDeg_eq_zero_iff β).not.mpr hβ))).symm
      · intro γ _ hγ; simp [hγ]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    | succ m ih =>
      intro hf
      let cTop : MultiIndexBox d → ℤ := fun α ↦ if totalDeg α = m + 1 then f.coeff α else 0
      obtain ⟨cLow, hcLow⟩ := ih (f - xLinComb d cTop) fun α hα ↦ by
        simp only [sub_coeff, xLinComb, LinearMap.coe_mk, AddHom.coe_mk, sum_coeff, zsmul_coeff]
        by_cases heq : totalDeg α = m + 1
        · rw [Finset.sum_eq_single α]
          · simp [cTop, heq]
          · intro γ _ hγα; by_cases hγdeg : totalDeg γ = m + 1
            · rw [coeff_xMonomial_eq_zero_of_not_le d fun hle ↦
                hγα (eq_of_le_of_totalDeg_le hle (by omega)), mul_zero]
            · simp [cTop, hγdeg]
          · intro hαu; exact absurd (Finset.mem_univ α) hαu
        · rw [hf α (by omega), zero_sub, neg_eq_zero]
          refine Finset.sum_eq_zero fun γ _ ↦ ?_; by_cases hγdeg : totalDeg γ = m + 1
          · rw [coeff_xMonomial_eq_zero_of_not_le d fun hle ↦ by
              have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hle i
              rw [← totalDeg_def, ← totalDeg_def] at this; omega, mul_zero]
          · simp [cTop, hγdeg]
      exact ⟨cLow + cTop, by rw [map_add, hcLow]; exact sub_add_cancel f _⟩

/-- Linear equivalence sending an element of `TruncatedProdGrothendieckRing d` to its
$x$-monomial coordinates. -/
noncomputable def xBasisEquiv (d : Fin n → ℕ) [∀ i, NeZero (d i)] :
    TruncatedProdGrothendieckRing d ≃ₗ[ℤ] (MultiIndexBox d → ℤ) :=
  (LinearEquiv.ofBijective (xLinComb d) (xLinComb_bijective d)).symm

/-- Free $\mathbb{Z}$-basis of `TruncatedProdGrothendieckRing d` given by `xMonomial`. -/
noncomputable def xBasis (d : Fin n → ℕ) [∀ i, NeZero (d i)] :
    Module.Basis (MultiIndexBox d) ℤ (TruncatedProdGrothendieckRing d) :=
  Module.Basis.ofEquivFun (xBasisEquiv d)

/-- Inverse evaluation of `xBasisEquiv` expands a coordinate vector in the $x$-basis. -/
@[simp, grind =]
theorem xBasisEquiv_symm_apply (d : Fin n → ℕ) [∀ i, NeZero (d i)] (c : MultiIndexBox d → ℤ) :
    (xBasisEquiv d).symm c = ∑ α : MultiIndexBox d, c α • xMonomial d α := by rfl

/-- `xBasisEquiv d` maps `xMonomial d α` to the standard unit vector at `α`. -/
@[simp, grind =]
theorem xBasisEquiv_apply_xMonomial (d : Fin n → ℕ) [∀ i, NeZero (d i)] (α : MultiIndexBox d) :
    xBasisEquiv d (xMonomial d α) = Pi.single α (1 : ℤ) := by
  apply (xBasisEquiv d).symm.injective
  rw [LinearEquiv.symm_apply_apply, xBasisEquiv_symm_apply, Finset.sum_eq_single α]
  · simp
  · intro β _ hβα; simp [Pi.single_eq_of_ne hβα]
  · intro hα; exact absurd (Finset.mem_univ α) hα

/-- Expansion of any element in the $x$-monomial basis via `xBasisEquiv`. -/
theorem eq_sum_xBasisEquiv_smul_xMonomial (d : Fin n → ℕ) [∀ i, NeZero (d i)]
    (f : TruncatedProdGrothendieckRing d) :
    f = ∑ α : MultiIndexBox d, xBasisEquiv d f α • xMonomial d α := by
  have h := ((xBasisEquiv d).symm_apply_apply f).symm
  rwa [xBasisEquiv_symm_apply] at h

/-- The basis element `xBasis d α` equals `xMonomial d α`. -/
@[simp, grind =]
theorem xBasis_apply (d : Fin n → ℕ) [∀ i, NeZero (d i)] (α : MultiIndexBox d) :
    xBasis d α = xMonomial d α := by
  rw [xBasis, Module.Basis.coe_ofEquivFun]
  exact (xBasisEquiv d).injective
    (by rw [LinearEquiv.apply_symm_apply, xBasisEquiv_apply_xMonomial])

/-- The coordinate of `f` in `xBasis d` at `α` is `xBasisEquiv d f α`. -/
@[simp, grind =]
theorem xBasis_repr_apply (d : Fin n → ℕ) [∀ i, NeZero (d i)]
    (f : TruncatedProdGrothendieckRing d) (α : MultiIndexBox d) :
    (xBasis d).repr f α = xBasisEquiv d f α :=
  Module.Basis.ofEquivFun_repr_apply (xBasisEquiv d) f α

end TruncatedProdGrothendieckRing

end TruncatedProdRing

/-! ### 2. Exact $K_0$-Chern classes of multiples of line bundles -/

section LineBundleChernClass

/-- The $k$-th $K_0$-Chern class $c_k(m \cdot L) = \binom{m}{k} (L - 1)^k$ of an $m$-fold
multiple of a line bundle $L$ in a commutative ring $R$. -/
def lineBundleChernClass {R : Type*} [CommRing R] (m k : ℕ) (L : R) : R :=
  (m.choose k : R) * (L - 1) ^ k

/-- Definitional unfolding of `lineBundleChernClass`. -/
theorem lineBundleChernClass_def {R : Type*} [CommRing R] (m k : ℕ) (L : R) :
    lineBundleChernClass m k L = (m.choose k : R) * (L - 1) ^ k := by rfl

variable {R : Type*} [CommRing R]

/-- Zeroth Chern class normalization $c_0(m \cdot L) = 1$. -/
@[simp, grind =]
theorem lineBundleChernClass_zero (m : ℕ) (L : R) : lineBundleChernClass m 0 L = 1 := by
  simp [lineBundleChernClass_def]

/-- First Chern class formula $c_1(m \cdot L) = m (L - 1)$. -/
@[simp, grind =]
theorem lineBundleChernClass_one (m : ℕ) (L : R) :
    lineBundleChernClass m 1 L = (m : R) * (L - 1) := by simp [lineBundleChernClass_def]

/-- Vanishing of $c_k(m \cdot L)$ whenever $m < k$. -/
@[simp, grind =]
theorem lineBundleChernClass_of_lt {m k : ℕ} (h : m < k) (L : R) :
    lineBundleChernClass m k L = 0 := by simp [lineBundleChernClass_def, Nat.choose_eq_zero_of_lt h]

/-- Positive Chern classes of multiples of the trivial bundle $L = 1$ vanish. -/
@[simp, grind =]
theorem lineBundleChernClass_one_right (m : ℕ) {k : ℕ} (hk : 0 < k) :
    lineBundleChernClass m k (1 : R) = 0 := by
  rw [lineBundleChernClass_def, sub_self, zero_pow (Nat.ne_of_gt hk), mul_zero]

/-- Specialization $c_2(2 L) = (L - 1)^2$. -/
theorem lineBundleChernClass_two_two (L : R) : lineBundleChernClass 2 2 L = (L - 1) ^ 2 := by
  simp [lineBundleChernClass_def]

/-- Specialization $c_2(4 L) = 6 (L - 1)^2$. -/
theorem lineBundleChernClass_four_two (L : R) : lineBundleChernClass 4 2 L = 6 * (L - 1) ^ 2 := by
  rw [lineBundleChernClass_def]; norm_num [Nat.choose]

/-- Specialization $c_3(4 L) = 4 (L - 1)^3$. -/
theorem lineBundleChernClass_four_three (L : R) :
    lineBundleChernClass 4 3 L = 4 * (L - 1) ^ 3 := by
  rw [lineBundleChernClass_def]; norm_num [Nat.choose]

/-- Specialization $c_4(4 L) = (L - 1)^4$. -/
theorem lineBundleChernClass_four_four (L : R) : lineBundleChernClass 4 4 L = (L - 1) ^ 4 := by
  simp [lineBundleChernClass_def]

end LineBundleChernClass

end AlgebraicGeometry.ProjectiveBundle
