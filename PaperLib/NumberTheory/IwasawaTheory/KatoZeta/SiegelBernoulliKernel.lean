module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Periodic Second Bernoulli Distributions, Raabe Relations, and Smooth Siegel Kernels

This module develops the periodic second Bernoulli function $\widetilde{B}_2(x) = \{x\}^2 - \{x\} +
1/6$ on $\mathbb{Q}$ and $\mathbb{Z}/N\mathbb{Z}$, Raabe's multiplication law and prime-level Euler
norm compatibility, Kato's $c$-smoothed distribution ${_c\theta}$ with $(c, d)$-commutation symmetry
and twelve-denominator integrality when $\gcd(c, 6) = 1$, two-variable symplectic Siegel regulator
kernels on $(\mathbb{Z}/N\mathbb{Z})^2$ with $\mathrm{SL}_2(\mathbb{Z}/N\mathbb{Z})$ invariance and
Galois scaling along $Y_1(N)$ cusp sections, `DirichletCharacter` eigenspace projections to
$B_{2,\chi}$ with Euler factor $(1 - p\,\chi(p))$, and sharpness witnesses.

## Main declarations

- `ratFract`, `periodicBernoulli2`, `levelBernoulli2`, `neg_one_twelfth_le_periodicBernoulli2`,
  `periodicBernoulli2_le_one_sixth`, `periodicBernoulli2_raabe`, `sum_levelBernoulli2`.
- `fiberLift`, `sum_levelBernoulli2_fiber`, `sum_levelBernoulli2_units_fiber_of_dvd`,
  `sum_levelBernoulli2_units_fiber_of_coprime`.
- `smoothedBernoulli2`, `levelSmoothedBernoulli2`, `smoothedBernoulli2_comm`,
  `smoothedBernoulli2_raabe`, `twelve_dvd_sq_sub_one_of_isCoprime_six`,
  `exists_two_mul_intCast_eq_mul_smoothedBernoulli2`,
  `exists_intCast_eq_two_mul_smoothedBernoulli2`.
- `symplecticPairing`, `siegelRegulatorKernel`, `smoothedSiegelKernel`,
  `smoothedSiegelDivisorPairing`, `galoisScale`, `siegelCharProjection`,
  `smoothedSiegelCharProjection`, `generalizedBernoulli2`,
  `generalizedBernoulli2_changeLevel_prime`.
-/

@[expose] public section

namespace NumberTheory.IwasawaTheory.KatoZeta

/-! ### 1. Fractional Parts and the Periodic Second Bernoulli Function -/

/-- Rational fractional part $\{x\} = x - \lfloor x \rfloor \in [0, 1)$ for $x \in \mathbb{Q}$. -/
def ratFract (x : ℚ) : ℚ := x - ⌊x⌋

theorem ratFract_def (x : ℚ) : ratFract x = x - ⌊x⌋ := rfl

theorem ratFract_eq_fract (x : ℚ) : ratFract x = Int.fract x := rfl

@[simp] theorem ratFract_zero : ratFract 0 = 0 := Int.fract_zero

@[simp] theorem ratFract_one : ratFract 1 = 0 := Int.fract_one

@[simp] theorem ratFract_intCast (z : ℤ) : ratFract (z : ℚ) = 0 := Int.fract_intCast z

@[simp] theorem ratFract_natCast (n : ℕ) : ratFract (n : ℚ) = 0 := Int.fract_natCast n

@[simp] theorem ratFract_idem (x : ℚ) : ratFract (ratFract x) = ratFract x := Int.fract_fract x

@[simp] theorem ratFract_add_intCast (x : ℚ) (z : ℤ) : ratFract (x + (z : ℚ)) = ratFract x :=
  Int.fract_add_intCast x z

@[simp] theorem ratFract_add_natCast (x : ℚ) (n : ℕ) : ratFract (x + (n : ℚ)) = ratFract x :=
  Int.fract_add_natCast x n

@[simp] theorem ratFract_sub_intCast (x : ℚ) (z : ℤ) : ratFract (x - (z : ℚ)) = ratFract x :=
  Int.fract_sub_intCast x z

/-- Nonnegativity, upper bound, and $[0, 1)$-membership of `ratFract`. -/
theorem ratFract_nonneg (x : ℚ) : 0 ≤ ratFract x := Int.fract_nonneg x

theorem ratFract_lt_one (x : ℚ) : ratFract x < 1 := Int.fract_lt_one x

theorem ratFract_mem_Ico (x : ℚ) : ratFract x ∈ Set.Ico 0 1 :=
  ⟨ratFract_nonneg x, ratFract_lt_one x⟩

/-- Decomposition $\lfloor x \rfloor + \{x\} = x$. -/
theorem floor_add_ratFract (x : ℚ) : (⌊x⌋ : ℚ) + ratFract x = x := by
  rw [ratFract_def]
  ring

/-- Characterizations $\{x\} = x \iff 0 \le x < 1$ and $\{x\} = 0 \iff x \in \mathbb{Z}$. -/
theorem ratFract_eq_self_iff {x : ℚ} : ratFract x = x ↔ 0 ≤ x ∧ x < 1 := Int.fract_eq_self

theorem ratFract_eq_zero_iff {x : ℚ} : ratFract x = 0 ↔ ∃ z : ℤ, (z : ℚ) = x := by
  rw [ratFract_eq_fract, Int.fract_eq_zero_iff]
  rfl

/-- Piecewise reflection formula for `ratFract (-x)` on `ℚ`. -/
theorem ratFract_neg (x : ℚ) :
    ratFract (-x) = if ratFract x = 0 then 0 else 1 - ratFract x := by
  rw [ratFract_eq_fract, ratFract_eq_fract]
  split_ifs with h
  · exact Int.fract_neg_eq_zero.mpr h
  · exact Int.fract_neg h

private lemma intCast_div_natCast_decomp (k : ℤ) {N : ℕ} (hN : 0 < N) :
    (k : ℚ) / (N : ℚ) = ((k % (N : ℤ) : ℤ) : ℚ) / (N : ℚ) + ((k / (N : ℤ) : ℤ) : ℚ) := by
  have hNQ : (N : ℚ) ≠ 0 := mod_cast hN.ne'
  have hdivQ : (k : ℚ) = (N : ℚ) * ((k / (N : ℤ) : ℤ) : ℚ) + ((k % (N : ℤ) : ℤ) : ℚ) := by
    exact_mod_cast (Int.mul_ediv_add_emod k (N : ℤ)).symm
  field_simp [hNQ]
  linarith

/-- Fractional part $\{k / N\} = (k \bmod N) / N$ for $k \in \mathbb{Z}$ and $N \ge 1$. -/
theorem ratFract_intCast_div_natCast (k : ℤ) {N : ℕ} (hN : 0 < N) :
    ratFract ((k : ℚ) / (N : ℚ)) = ((k % (N : ℤ) : ℤ) : ℚ) / (N : ℚ) := by
  have hNZ : (0 : ℤ) < (N : ℤ) := mod_cast hN
  rw [intCast_div_natCast_decomp k hN, ratFract_add_intCast]
  refine ratFract_eq_self_iff.mpr ⟨?_, ?_⟩
  · have h0 : (0 : ℚ) ≤ ((k % (N : ℤ) : ℤ) : ℚ) := mod_cast Int.emod_nonneg k hNZ.ne'
    positivity
  · rw [div_lt_one (by exact_mod_cast hN)]
    exact_mod_cast Int.emod_lt_of_pos k hNZ

/-- Periodic second Bernoulli function $\widetilde{B}_2(x) = \{x\}^2 - \{x\} + 1/6$ on `ℚ`. -/
def periodicBernoulli2 (x : ℚ) : ℚ := (ratFract x) ^ 2 - ratFract x + 1 / 6

theorem periodicBernoulli2_def (x : ℚ) :
    periodicBernoulli2 x = (ratFract x) ^ 2 - ratFract x + 1 / 6 := rfl

/-- Completed-square representation $\widetilde{B}_2(x) = (\{x\} - 1/2)^2 - 1/12$. -/
theorem periodicBernoulli2_eq_sq_sub (x : ℚ) :
    periodicBernoulli2 x = (ratFract x - 1 / 2) ^ 2 - 1 / 12 := by
  rw [periodicBernoulli2_def]
  ring

@[simp] theorem periodicBernoulli2_zero : periodicBernoulli2 0 = 1 / 6 := by
  norm_num [periodicBernoulli2_def]

@[simp] theorem periodicBernoulli2_one : periodicBernoulli2 1 = 1 / 6 := by
  norm_num [periodicBernoulli2_def]

@[simp] theorem periodicBernoulli2_intCast (z : ℤ) : periodicBernoulli2 (z : ℚ) = 1 / 6 := by
  norm_num [periodicBernoulli2_def]

@[simp] theorem periodicBernoulli2_natCast (n : ℕ) : periodicBernoulli2 (n : ℚ) = 1 / 6 := by
  norm_num [periodicBernoulli2_def]

@[simp] theorem periodicBernoulli2_add_intCast (x : ℚ) (z : ℤ) :
    periodicBernoulli2 (x + (z : ℚ)) = periodicBernoulli2 x := by
  rw [periodicBernoulli2_def, periodicBernoulli2_def, ratFract_add_intCast]

@[simp] theorem periodicBernoulli2_add_natCast (x : ℚ) (n : ℕ) :
    periodicBernoulli2 (x + (n : ℚ)) = periodicBernoulli2 x := by
  rw [periodicBernoulli2_def, periodicBernoulli2_def, ratFract_add_natCast]

@[simp] theorem periodicBernoulli2_sub_intCast (x : ℚ) (z : ℤ) :
    periodicBernoulli2 (x - (z : ℚ)) = periodicBernoulli2 x := by
  rw [periodicBernoulli2_def, periodicBernoulli2_def, ratFract_sub_intCast]

/-- Evenness $\widetilde{B}_2(-x) = \widetilde{B}_2(x)$ of `periodicBernoulli2`. -/
@[simp]
theorem periodicBernoulli2_neg (x : ℚ) : periodicBernoulli2 (-x) = periodicBernoulli2 x := by
  rw [periodicBernoulli2_def, periodicBernoulli2_def, ratFract_neg]
  split_ifs with h
  · rw [h]
  · ring

/-- Unit-interval reflection symmetry $\widetilde{B}_2(1 - x) = \widetilde{B}_2(x)$. -/
theorem periodicBernoulli2_one_sub (x : ℚ) : periodicBernoulli2 (1 - x) = periodicBernoulli2 x := by
  have h : (1 : ℚ) - x = -x + ((1 : ℤ) : ℚ) := by
    push_cast
    ring
  rw [h, periodicBernoulli2_add_intCast, periodicBernoulli2_neg]

/-- Sharp rational lower bound $-1/12 \le \widetilde{B}_2(x)$ for all $x \in \mathbb{Q}$. -/
theorem neg_one_twelfth_le_periodicBernoulli2 (x : ℚ) : -1 / 12 ≤ periodicBernoulli2 x := by
  rw [periodicBernoulli2_eq_sq_sub]
  linarith [sq_nonneg (ratFract x - 1 / 2)]

/-- Sharp rational upper bound $\widetilde{B}_2(x) \le 1/6$ for all $x \in \mathbb{Q}$. -/
theorem periodicBernoulli2_le_one_sixth (x : ℚ) : periodicBernoulli2 x ≤ 1 / 6 := by
  rw [periodicBernoulli2_def]
  linarith [mul_nonpos_of_nonneg_of_nonpos (ratFract_nonneg x)
    (show ratFract x - 1 ≤ 0 by linarith [ratFract_lt_one x])]

/-- Equality at the lower bound $-1/12$ holds if and only if $\{x\} = 1/2$. -/
theorem periodicBernoulli2_eq_neg_one_twelfth_iff (x : ℚ) :
    periodicBernoulli2 x = -1 / 12 ↔ ratFract x = 1 / 2 := by
  rw [periodicBernoulli2_eq_sq_sub]
  refine ⟨fun h ↦ ?_, fun h ↦ by norm_num [h]⟩
  linarith [sq_eq_zero_iff.mp (show (ratFract x - 1 / 2) ^ 2 = 0 by linarith)]

/-- Equality at the upper bound $1/6$ holds if and only if $\{x\} = 0$. -/
theorem periodicBernoulli2_eq_one_sixth_iff (x : ℚ) :
    periodicBernoulli2 x = 1 / 6 ↔ ratFract x = 0 := by
  rw [periodicBernoulli2_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by norm_num [h]⟩
  rcases mul_eq_zero.mp (show ratFract x * (ratFract x - 1) = 0 by linarith) with h0 | h1
  · exact h0
  · linarith [ratFract_lt_one x]

/-- Special value $\widetilde{B}_2(1/2) = -1/12$ at the two-torsion point. -/
theorem periodicBernoulli2_one_half : periodicBernoulli2 (1 / 2) = -1 / 12 := by
  rw [periodicBernoulli2_def, ratFract_eq_self_iff.mpr ⟨by norm_num, by norm_num⟩]
  norm_num

/-- Special value $\widetilde{B}_2(1/3) = -1/18$ at primitive three-torsion. -/
theorem periodicBernoulli2_one_third : periodicBernoulli2 (1 / 3) = -1 / 18 := by
  rw [periodicBernoulli2_def, ratFract_eq_self_iff.mpr ⟨by norm_num, by norm_num⟩]
  norm_num

/-- Special value $\widetilde{B}_2(1/4) = -1/48$ at primitive four-torsion. -/
theorem periodicBernoulli2_one_fourth : periodicBernoulli2 (1 / 4) = -1 / 48 := by
  rw [periodicBernoulli2_def, ratFract_eq_self_iff.mpr ⟨by norm_num, by norm_num⟩]
  norm_num

/-- Special value $\widetilde{B}_2(1/6) = 1/36$ at primitive six-torsion. -/
theorem periodicBernoulli2_one_sixth : periodicBernoulli2 (1 / 6) = 1 / 36 := by
  rw [periodicBernoulli2_def, ratFract_eq_self_iff.mpr ⟨by norm_num, by norm_num⟩]
  norm_num

/-- Half-normalized Siegel regulator value $\frac{1}{2}\widetilde{B}_2(1/6) = 1/72$. -/
theorem half_mul_periodicBernoulli2_one_sixth :
    (1 / 2 : ℚ) * periodicBernoulli2 (1 / 6) = 1 / 72 := by
  norm_num [periodicBernoulli2_one_sixth]

/-- Level-$N$ periodic second Bernoulli distribution on `ZMod N`. -/
def levelBernoulli2 (N : ℕ) (a : ZMod N) : ℚ := periodicBernoulli2 ((a.val : ℚ) / (N : ℚ))

theorem levelBernoulli2_def (N : ℕ) (a : ZMod N) :
    levelBernoulli2 N a = periodicBernoulli2 ((a.val : ℚ) / (N : ℚ)) := rfl

@[simp] theorem levelBernoulli2_zero (N : ℕ) : levelBernoulli2 N 0 = 1 / 6 := by
  rw [levelBernoulli2_def, ZMod.val_zero, Nat.cast_zero, zero_div, periodicBernoulli2_zero]

private lemma zmod_intCast_div_decomp (N : ℕ) [NeZero N] (k : ℤ) :
    (k : ℚ) / (N : ℚ) = (((k : ZMod N).val : ℕ) : ℚ) / (N : ℚ) + ((k / (N : ℤ) : ℤ) : ℚ) := by
  rw [intCast_div_natCast_decomp k (NeZero.pos N)]
  have hval : (((k : ZMod N).val : ℕ) : ℚ) = ((k % (N : ℤ) : ℤ) : ℚ) := by
    exact_mod_cast ZMod.val_intCast k
  rw [hval]

/-- Independence of integer representative for `levelBernoulli2 N` when $N \ge 1$. -/
theorem levelBernoulli2_intCast (N : ℕ) [NeZero N] (k : ℤ) :
    levelBernoulli2 N (k : ZMod N) = periodicBernoulli2 ((k : ℚ) / (N : ℚ)) := by
  rw [levelBernoulli2_def, zmod_intCast_div_decomp N k, periodicBernoulli2_add_intCast]

/-- Natural-number cast evaluation of `levelBernoulli2 N`. -/
theorem levelBernoulli2_natCast (N : ℕ) [NeZero N] (n : ℕ) :
    levelBernoulli2 N (n : ZMod N) = periodicBernoulli2 ((n : ℚ) / (N : ℚ)) := by
  simpa using levelBernoulli2_intCast N (n : ℤ)

/-- Negation symmetry $\widetilde{B}_{2,N}(-a) = \widetilde{B}_{2,N}(a)$ on `ZMod N`. -/
@[simp] theorem levelBernoulli2_neg (N : ℕ) [NeZero N] (a : ZMod N) :
    levelBernoulli2 N (-a) = levelBernoulli2 N a := by
  have ha : ((a.val : ℤ) : ZMod N) = a := by exact_mod_cast ZMod.natCast_zmod_val a
  conv_lhs => rw [← ha]
  have hneg : -((a.val : ℤ) : ZMod N) = ((-(a.val : ℤ) : ℤ) : ZMod N) := by
    push_cast
    rfl
  rw [hneg, levelBernoulli2_intCast, Int.cast_neg, neg_div, periodicBernoulli2_neg,
    ← levelBernoulli2_intCast, ha]

/-! ### 2. Raabe Multiplication and Prime-Level Euler Norm Compatibility -/

section RaabeHelpers

private lemma sum_range_cast_rat (m : ℕ) :
    (∑ j ∈ Finset.range m, (j : ℚ)) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_sq_cast_rat (m : ℕ) :
    (∑ j ∈ Finset.range m, (j : ℚ) ^ 2) = (m : ℚ) * ((m : ℚ) - 1) * (2 * (m : ℚ) - 1) / 6 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_raabe_range_add_one {m : ℕ} (hm : 0 < m) (x : ℚ) :
    (∑ j ∈ Finset.range m, periodicBernoulli2 ((x + 1 + (j : ℚ)) / (m : ℚ))) =
      ∑ j ∈ Finset.range m, periodicBernoulli2 ((x + (j : ℚ)) / (m : ℚ)) := by
  have hmQ : (m : ℚ) ≠ 0 := mod_cast hm.ne'
  let f : ℕ → ℚ := fun k ↦ periodicBernoulli2 ((x + (k : ℚ)) / (m : ℚ))
  have hshift : (∑ j ∈ Finset.range m, periodicBernoulli2 ((x + 1 + (j : ℚ)) / (m : ℚ))) =
      ∑ j ∈ Finset.range m, f (j + 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [f]
    congr 1
    push_cast
    ring
  have hper : f m = f 0 := by
    dsimp [f]
    have hdiv : (x + (m : ℚ)) / (m : ℚ) = x / (m : ℚ) + ((1 : ℤ) : ℚ) := by
      push_cast
      field_simp [hmQ]
    rw [add_zero, hdiv, periodicBernoulli2_add_intCast]
  linarith [hshift, Finset.sum_range_succ f m, Finset.sum_range_succ' f m, hper]

private lemma sum_raabe_range_add_intCast {m : ℕ} (hm : 0 < m) (x : ℚ) (z : ℤ) :
    (∑ j ∈ Finset.range m, periodicBernoulli2 ((x + (z : ℚ) + (j : ℚ)) / (m : ℚ))) =
      ∑ j ∈ Finset.range m, periodicBernoulli2 ((x + (j : ℚ)) / (m : ℚ)) := by
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    have hrew :
        (∑ j ∈ Finset.range m, periodicBernoulli2 ((x + ((k : ℚ) + 1) + (j : ℚ)) / (m : ℚ))) =
          ∑ j ∈ Finset.range m, periodicBernoulli2 (((x + (k : ℚ)) + 1 + (j : ℚ)) / (m : ℚ)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      ring
    rw [hrew, sum_raabe_range_add_one hm (x + (k : ℚ)), ih]
  | pred k ih =>
    push_cast at ih ⊢
    have hstep := sum_raabe_range_add_one hm (x + (-(k : ℚ) - 1))
    have hrew :
        (∑ j ∈ Finset.range m,
            periodicBernoulli2 (((x + (-(k : ℚ) - 1)) + 1 + (j : ℚ)) / (m : ℚ))) =
          ∑ j ∈ Finset.range m, periodicBernoulli2 ((x + -(k : ℚ) + (j : ℚ)) / (m : ℚ)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      ring
    rw [hrew] at hstep
    rw [← hstep, ih]

private lemma sum_zmod_eq_sum_fin {M : Type*} [AddCommMonoid M] (N : ℕ) [NeZero N]
    (f : ZMod N → M) : (∑ a : ZMod N, f a) = ∑ j : Fin N, f (j.1 : ZMod N) := by
  symm
  refine Finset.sum_bij (fun (j : Fin N) _ ↦ (j.1 : ZMod N)) (fun _ _ ↦ Finset.mem_univ _) ?_
    (fun a _ ↦ ⟨⟨a.val, ZMod.val_lt a⟩, Finset.mem_univ _, ZMod.natCast_zmod_val a⟩)
    (fun _ _ ↦ rfl)
  intro j₁ _ j₂ _ hEq
  apply Fin.ext
  have hv := congrArg ZMod.val hEq
  rwa [ZMod.val_natCast_of_lt j₁.isLt, ZMod.val_natCast_of_lt j₂.isLt] at hv

end RaabeHelpers

/-- Raabe's multiplication law $m \sum_{j \in \mathrm{Fin}\,m} \widetilde{B}_2((x + j)/m) =
\widetilde{B}_2(x)$ for $m \ge 1$ and $x \in \mathbb{Q}$. -/
theorem periodicBernoulli2_raabe {m : ℕ} (hm : 0 < m) (x : ℚ) :
    (m : ℚ) * (∑ j : Fin m, periodicBernoulli2 ((x + (j.1 : ℚ)) / (m : ℚ))) =
      periodicBernoulli2 x := by
  have hmQ : (0 : ℚ) < (m : ℚ) := mod_cast hm
  have hm0 : (m : ℚ) ≠ 0 := hmQ.ne'
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ periodicBernoulli2 ((x + (k : ℚ)) / (m : ℚ))) m]
  let r : ℚ := ratFract x
  have hx : x = r + (⌊x⌋ : ℚ) := by linarith [floor_add_ratFract x]
  have hsum_r : (∑ j ∈ Finset.range m, periodicBernoulli2 ((x + (j : ℚ)) / (m : ℚ))) =
      ∑ j ∈ Finset.range m, periodicBernoulli2 ((r + (j : ℚ)) / (m : ℚ)) := by
    conv_lhs => rw [hx]
    exact sum_raabe_range_add_intCast hm r ⌊x⌋
  rw [hsum_r]
  have hterm : ∀ j ∈ Finset.range m, periodicBernoulli2 ((r + (j : ℚ)) / (m : ℚ)) =
      (r ^ 2 / (m : ℚ) ^ 2 - r / (m : ℚ) + 1 / 6) +
        ((2 * r / (m : ℚ) ^ 2 - 1 / (m : ℚ)) * (j : ℚ) + (1 / (m : ℚ) ^ 2) * (j : ℚ) ^ 2) := by
    intro j hj
    have hjle : (j : ℚ) + 1 ≤ (m : ℚ) := mod_cast (Finset.mem_range.mp hj)
    have hr0 : 0 ≤ r := ratFract_nonneg x
    have hr1 : r < 1 := ratFract_lt_one x
    have hfr : ratFract ((r + (j : ℚ)) / (m : ℚ)) = (r + (j : ℚ)) / (m : ℚ) := by
      refine ratFract_eq_self_iff.mpr ⟨by positivity, ?_⟩
      rw [div_lt_one hmQ]
      linarith
    rw [periodicBernoulli2_def, hfr]
    field_simp [hm0]
    ring
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum, sum_range_cast_rat, sum_range_sq_cast_rat]
  change _ = r ^ 2 - r + 1 / 6
  field_simp [hm0]
  ring

/-- Shifted Raabe multiplication formula
$\sum_{j \in \mathrm{Fin}\,m} \widetilde{B}_2(x + j/m) = \frac{1}{m}\,\widetilde{B}_2(m x)$. -/
theorem periodicBernoulli2_raabe_add_div {m : ℕ} (hm : 0 < m) (x : ℚ) :
    (∑ j : Fin m, periodicBernoulli2 (x + (j.1 : ℚ) / (m : ℚ))) =
      (1 / (m : ℚ)) * periodicBernoulli2 ((m : ℚ) * x) := by
  have hm0 : (m : ℚ) ≠ 0 := mod_cast hm.ne'
  have hraabe := periodicBernoulli2_raabe hm ((m : ℚ) * x)
  have hcongr : (∑ j : Fin m, periodicBernoulli2 (x + (j.1 : ℚ) / (m : ℚ))) =
      ∑ j : Fin m, periodicBernoulli2 (((m : ℚ) * x + (j.1 : ℚ)) / (m : ℚ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    field_simp [hm0]
  rw [hcongr, ← hraabe]
  field_simp [hm0]

/-- Level-$N$ sum $\sum_{a \in \mathbb{Z}/N\mathbb{Z}} \widetilde{B}_{2,N}(a) = \frac{1}{6N}$. -/
theorem sum_levelBernoulli2 (N : ℕ) [NeZero N] :
    (∑ a : ZMod N, levelBernoulli2 N a) = 1 / (6 * (N : ℚ)) := by
  have hN : 0 < N := NeZero.pos N
  have hNQ : (N : ℚ) ≠ 0 := mod_cast hN.ne'
  rw [sum_zmod_eq_sum_fin N]
  have hcongr : (∑ j : Fin N, levelBernoulli2 N (j.1 : ZMod N)) =
      ∑ j : Fin N, periodicBernoulli2 (((0 : ℚ) + (j.1 : ℚ)) / (N : ℚ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [levelBernoulli2_def, ZMod.val_natCast_of_lt j.isLt, zero_add]
  have hraabe := periodicBernoulli2_raabe hN 0
  rw [periodicBernoulli2_zero] at hraabe
  rw [hcongr]
  apply mul_left_cancel₀ hNQ
  rw [hraabe]
  field_simp [hNQ]

/-- Zero-mean orthogonality of the centered level-$N$ second Bernoulli distribution. -/
theorem sum_levelBernoulli2_centered_eq_zero (N : ℕ) [NeZero N] :
    (∑ a : ZMod N, (levelBernoulli2 N a - 1 / (6 * (N : ℚ) ^ 2))) = 0 := by
  have hNQ : (N : ℚ) ≠ 0 := mod_cast NeZero.ne N
  rw [Finset.sum_sub_distrib, sum_levelBernoulli2, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul]
  field_simp [hNQ]
  ring

/-- Canonical lift `j ↦ a.val + j * N` parameterizing the fiber over `a : ZMod N`. -/
def fiberLift (N m : ℕ) (a : ZMod N) (j : Fin m) : ZMod (m * N) :=
  ((a.val + j.1 * N : ℕ) : ZMod (m * N))

theorem fiberLift_def (N m : ℕ) (a : ZMod N) (j : Fin m) :
    fiberLift N m a j = ((a.val + j.1 * N : ℕ) : ZMod (m * N)) := rfl

/-- Reduction modulo $N$ and canonical representative of `fiberLift N m a j`. -/
theorem castHom_fiberLift (N m : ℕ) [NeZero N] (a : ZMod N) (j : Fin m) :
    ZMod.castHom (dvd_mul_left N m) (ZMod N) (fiberLift N m a j) = a := by
  rw [fiberLift_def, map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero,
    add_zero, ZMod.natCast_zmod_val]

theorem val_fiberLift (N m : ℕ) [NeZero N] (a : ZMod N) (j : Fin m) :
    (fiberLift N m a j).val = a.val + j.1 * N :=
  ZMod.val_natCast_of_lt (by linarith [ZMod.val_lt a, Nat.mul_le_mul_right N j.isLt])

section FiberBijectionHelpers

private lemma natCast_val_eq_of_castHom {N m : ℕ} [NeZero N] [NeZero m] {b : ZMod (m * N)}
    {a : ZMod N} (hb : ZMod.castHom (dvd_mul_left N m) (ZMod N) b = a) :
    ((b.val : ℕ) : ZMod N) = a := by
  have h1 : ZMod.castHom (dvd_mul_left N m) (ZMod N) ((b.val : ℕ) : ZMod (m * N)) = a := by
    rwa [ZMod.natCast_zmod_val]
  rwa [map_natCast] at h1

private lemma sum_zmod_fiber_eq_sum_fiberLift {M : Type*} [AddCommMonoid M] (N m : ℕ)
    [NeZero N] [NeZero m] (a : ZMod N) (F : ZMod (m * N) → M) :
    (∑ b ∈ Finset.univ.filter
        (fun b : ZMod (m * N) ↦ ZMod.castHom (dvd_mul_left N m) (ZMod N) b = a), F b) =
      ∑ j : Fin m, F (fiberLift N m a j) := by
  have hN : 0 < N := NeZero.pos N
  have hmN : NeZero (m * N) := NeZero.mul
  symm
  refine Finset.sum_bij (fun (j : Fin m) _ ↦ fiberLift N m a j)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, castHom_fiberLift N m a j⟩) ?_ ?_
    (fun _ _ ↦ rfl)
  · intro j₁ _ j₂ _ hEq
    apply Fin.ext
    have hv := congrArg ZMod.val hEq
    rw [val_fiberLift, val_fiberLift] at hv
    exact Nat.eq_of_mul_eq_mul_right hN (by omega)
  · intro b hb
    have hmod : b.val % N = a.val := by
      have hv := congrArg ZMod.val (natCast_val_eq_of_castHom (Finset.mem_filter.mp hb).2)
      rwa [ZMod.val_natCast] at hv
    refine ⟨⟨b.val / N, Nat.div_lt_of_lt_mul (by linarith [ZMod.val_lt b])⟩,
      Finset.mem_univ _, ?_⟩
    rw [fiberLift_def, ← hmod, mul_comm (b.val / N) N, Nat.mod_add_div, ZMod.natCast_zmod_val]

private lemma isUnit_of_mem_fiber_of_dvd {N p : ℕ} [NeZero N] [Fact p.Prime] (hdvd : p ∣ N)
    (a : (ZMod N)ˣ) {b : ZMod (p * N)}
    (hb : ZMod.castHom (dvd_mul_left N p) (ZMod N) b = (a : ZMod N)) : IsUnit b := by
  have hp : p.Prime := Fact.out
  have hcopN : Nat.Coprime b.val N :=
    (ZMod.isUnit_iff_coprime b.val N).mp (natCast_val_eq_of_castHom hb ▸ a.isUnit)
  have hcopP : Nat.Coprime b.val p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact fun hpb ↦ hp.ne_one
      (Nat.eq_one_of_dvd_coprimes (Nat.Coprime.coprime_dvd_left hdvd hcopN.symm) (dvd_refl p) hpb)
  rw [← ZMod.natCast_zmod_val b, ZMod.isUnit_iff_coprime]
  exact Nat.coprime_mul_iff_right.mpr ⟨hcopP, hcopN⟩

private lemma sum_units_fiber_eq_of_dvd {M : Type*} [AddCommMonoid M] (N p : ℕ) [NeZero N]
    [Fact p.Prime] (hdvd : p ∣ N) (a : (ZMod N)ˣ) (F : ZMod (p * N) → M) :
    (∑ u ∈ Finset.univ.filter
        (fun u : (ZMod (p * N))ˣ ↦ ZMod.unitsMap (dvd_mul_left N p) u = a),
        F (u : ZMod (p * N))) =
      ∑ b ∈ Finset.univ.filter
        (fun b : ZMod (p * N) ↦ ZMod.castHom (dvd_mul_left N p) (ZMod N) b = (a : ZMod N)),
        F b := by
  refine Finset.sum_bij (fun u _ ↦ (u : ZMod (p * N)))
    (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa [ZMod.unitsMap_def] using congrArg Units.val (Finset.mem_filter.mp hu).2⟩)
    (fun _ _ _ _ h ↦ Units.ext h) ?_ (fun _ _ ↦ rfl)
  intro b hb
  have hu : IsUnit b := isUnit_of_mem_fiber_of_dvd hdvd a (Finset.mem_filter.mp hb).2
  refine ⟨hu.unit, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Units.ext ?_⟩, IsUnit.unit_spec hu⟩
  simpa [ZMod.unitsMap_def, IsUnit.unit_spec hu] using (Finset.mem_filter.mp hb).2

private lemma sum_units_fiber_eq_sub_of_coprime {M : Type*} [AddCommGroup M] (N p : ℕ) [NeZero N]
    [Fact p.Prime] (hcop : Nat.Coprime p N) (a : (ZMod N)ˣ) (F : ZMod (p * N) → M) :
    (∑ u ∈ Finset.univ.filter
        (fun u : (ZMod (p * N))ˣ ↦ ZMod.unitsMap (dvd_mul_left N p) u = a),
        F (u : ZMod (p * N))) =
      (∑ b ∈ Finset.univ.filter
        (fun b : ZMod (p * N) ↦ ZMod.castHom (dvd_mul_left N p) (ZMod N) b = (a : ZMod N)),
        F b) -
      F (((p * (((ZMod.unitOfCoprime p hcop)⁻¹ * a : (ZMod N)ˣ) : ZMod N).val : ℕ) :
        ZMod (p * N))) := by
  classical
  have hp : p.Prime := Fact.out
  let up : (ZMod N)ˣ := ZMod.unitOfCoprime p hcop
  let a' : (ZMod N)ˣ := up⁻¹ * a
  let b₀ : ZMod (p * N) := ((p * (a' : ZMod N).val : ℕ) : ZMod (p * N))
  have hb₀_val : b₀.val = p * (a' : ZMod N).val :=
    ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hp.pos)
  have hb₀_cast : ZMod.castHom (dvd_mul_left N p) (ZMod N) b₀ = (a : ZMod N) := by
    change ZMod.castHom (dvd_mul_left N p) (ZMod N)
      ((p * (a' : ZMod N).val : ℕ) : ZMod (p * N)) = (a : ZMod N)
    rw [map_natCast, Nat.cast_mul, ZMod.natCast_zmod_val,
      show (p : ZMod N) = (up : ZMod N) by simp [up]]
    exact Units.mul_inv_cancel_left up a
  have hb₀_not_unit : ¬ IsUnit b₀ := fun hu ↦ by
    have hbu : IsUnit ((b₀.val : ℕ) : ZMod (p * N)) := by rwa [ZMod.natCast_zmod_val]
    have hcop_p : Nat.Coprime b₀.val p :=
      (Nat.coprime_mul_iff_right.mp ((ZMod.isUnit_iff_coprime b₀.val (p * N)).mp hbu)).1
    rw [hb₀_val, Nat.coprime_comm, hp.coprime_iff_not_dvd] at hcop_p
    exact hcop_p (dvd_mul_right p _)
  let S := Finset.univ.filter
    (fun b : ZMod (p * N) ↦ ZMod.castHom (dvd_mul_left N p) (ZMod N) b = (a : ZMod N))
  have hb₀_mem : b₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₀_cast⟩
  rw [← Finset.sum_erase_eq_sub hb₀_mem]
  refine Finset.sum_bij (fun u _ ↦ (u : ZMod (p * N)))
    (fun u hu ↦ Finset.mem_erase.mpr ⟨fun hEq ↦ hb₀_not_unit (hEq ▸ u.isUnit),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [ZMod.unitsMap_def] using congrArg Units.val (Finset.mem_filter.mp hu).2⟩⟩)
    (fun _ _ _ _ h ↦ Units.ext h) ?_ (fun _ _ ↦ rfl)
  intro b hb
  rcases Finset.mem_erase.mp hb with ⟨hne, hbS⟩
  have hb_cast := (Finset.mem_filter.mp hbS).2
  have hu : IsUnit b := by
    by_contra hnu
    apply hne
    have hcast := natCast_val_eq_of_castHom hb_cast
    have hcopN : Nat.Coprime b.val N := (ZMod.isUnit_iff_coprime b.val N).mp (hcast ▸ a.isUnit)
    have hnot_copP : ¬ Nat.Coprime b.val p := fun hp_c ↦ hnu (by
      rw [← ZMod.natCast_zmod_val b, ZMod.isUnit_iff_coprime]
      exact Nat.coprime_mul_iff_right.mpr ⟨hp_c, hcopN⟩)
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, not_not] at hnot_copP
    rcases hnot_copP with ⟨k, hk⟩
    have hk_lt : k < N := (Nat.mul_lt_mul_left hp.pos).mp (hk ▸ ZMod.val_lt b)
    have hpk : (up : ZMod N) * (k : ZMod N) = (a : ZMod N) := by
      rw [show (up : ZMod N) = (p : ZMod N) by simp [up], ← Nat.cast_mul, ← hk, hcast]
    have hk_cast : (k : ZMod N) = (a' : ZMod N) := by
      calc
        (k : ZMod N) = ((up⁻¹ : (ZMod N)ˣ) : ZMod N) * ((up : ZMod N) * (k : ZMod N)) := by
          rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
        _ = ((up⁻¹ : (ZMod N)ˣ) : ZMod N) * (a : ZMod N) := by rw [hpk]
        _ = (a' : ZMod N) := rfl
    have hk_eq : k = (a' : ZMod N).val := by
      have hv := congrArg ZMod.val hk_cast
      rwa [ZMod.val_natCast_of_lt hk_lt] at hv
    rw [← ZMod.natCast_zmod_val b, hk, hk_eq]
  refine ⟨hu.unit, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Units.ext ?_⟩, IsUnit.unit_spec hu⟩
  simpa [ZMod.unitsMap_def, IsUnit.unit_spec hu] using hb_cast

end FiberBijectionHelpers

/-- Raabe fiber identity along `fiberLift N m a`. -/
theorem sum_levelBernoulli2_fiberLift (N m : ℕ) [NeZero N] (hm : 0 < m) (a : ZMod N) :
    (m : ℚ) * (∑ j : Fin m, levelBernoulli2 (m * N) (fiberLift N m a j)) = levelBernoulli2 N a := by
  have hNQ : (N : ℚ) ≠ 0 := mod_cast NeZero.ne N
  have hmQ : (m : ℚ) ≠ 0 := mod_cast hm.ne'
  have hcongr : (∑ j : Fin m, levelBernoulli2 (m * N) (fiberLift N m a j)) =
      ∑ j : Fin m, periodicBernoulli2 (((a.val : ℚ) / (N : ℚ) + (j.1 : ℚ)) / (m : ℚ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [levelBernoulli2_def, val_fiberLift]
    congr 1
    push_cast
    field_simp [hNQ, hmQ]
  rw [hcongr, periodicBernoulli2_raabe hm, levelBernoulli2_def]

/-- Level-divisibility trace compatibility across $\mathbb{Z}/mN\mathbb{Z} \to
\mathbb{Z}/N\mathbb{Z}$. -/
theorem sum_levelBernoulli2_fiber (N m : ℕ) [NeZero N] [NeZero m] (a : ZMod N) :
    (m : ℚ) * (∑ b ∈ Finset.univ.filter
        (fun b : ZMod (m * N) ↦ ZMod.castHom (dvd_mul_left N m) (ZMod N) b = a),
        levelBernoulli2 (m * N) b) = levelBernoulli2 N a := by
  rw [sum_zmod_fiber_eq_sum_fiberLift N m a (levelBernoulli2 (m * N))]
  exact sum_levelBernoulli2_fiberLift N m (NeZero.pos m) a

/-- Prime-level Euler norm relation in the ramified case $p \mid N$. -/
theorem sum_levelBernoulli2_units_fiber_of_dvd (N p : ℕ) [NeZero N] [Fact p.Prime]
    (hdvd : p ∣ N) (a : (ZMod N)ˣ) :
    (p : ℚ) * (∑ u ∈ Finset.univ.filter
        (fun u : (ZMod (p * N))ˣ ↦ ZMod.unitsMap (dvd_mul_left N p) u = a),
        levelBernoulli2 (p * N) (u : ZMod (p * N))) = levelBernoulli2 N (a : ZMod N) := by
  rw [sum_units_fiber_eq_of_dvd N p hdvd a (levelBernoulli2 (p * N))]
  exact sum_levelBernoulli2_fiber N p (a : ZMod N)

/-- Prime-level Euler norm relation in the unramified case $p \nmid N$. -/
theorem sum_levelBernoulli2_units_fiber_of_coprime (N p : ℕ) [NeZero N] [Fact p.Prime]
    (hcop : Nat.Coprime p N) (a : (ZMod N)ˣ) :
    (p : ℚ) * (∑ u ∈ Finset.univ.filter
        (fun u : (ZMod (p * N))ˣ ↦ ZMod.unitsMap (dvd_mul_left N p) u = a),
        levelBernoulli2 (p * N) (u : ZMod (p * N))) =
      levelBernoulli2 N (a : ZMod N) -
        (p : ℚ) * levelBernoulli2 N (((ZMod.unitOfCoprime p hcop)⁻¹ * a : (ZMod N)ˣ) : ZMod N) := by
  have hp : p.Prime := Fact.out
  have hpQ : (p : ℚ) ≠ 0 := mod_cast hp.ne_zero
  rw [sum_units_fiber_eq_sub_of_coprime N p hcop a (levelBernoulli2 (p * N)), mul_sub,
    sum_levelBernoulli2_fiber N p (a : ZMod N)]
  congr 2
  rw [levelBernoulli2_natCast (p * N), levelBernoulli2_def N]
  congr 1
  push_cast
  field_simp [hpQ]

/-! ### 3. Kato's $c$-Smoothed Distribution, Cocycle Symmetry, and Integrality -/

/-- Kato's $c$-smoothed second Bernoulli distribution
${_c\theta}(x) = c^2\,\widetilde{B}_2(x) - \widetilde{B}_2(c x)$. -/
def smoothedBernoulli2 (c : ℤ) (x : ℚ) : ℚ :=
  (c : ℚ) ^ 2 * periodicBernoulli2 x - periodicBernoulli2 ((c : ℚ) * x)

theorem smoothedBernoulli2_def (c : ℤ) (x : ℚ) :
    smoothedBernoulli2 c x =
      (c : ℚ) ^ 2 * periodicBernoulli2 x - periodicBernoulli2 ((c : ℚ) * x) := rfl

/-- Level-$N$ evaluation ${_c\theta}_N(a) = {_c\theta}(\widetilde{a}/N)$ on `ZMod N`. -/
def levelSmoothedBernoulli2 (c : ℤ) (N : ℕ) (a : ZMod N) : ℚ :=
  smoothedBernoulli2 c ((a.val : ℚ) / (N : ℚ))

theorem levelSmoothedBernoulli2_def (c : ℤ) (N : ℕ) (a : ZMod N) :
    levelSmoothedBernoulli2 c N a = smoothedBernoulli2 c ((a.val : ℚ) / (N : ℚ)) := rfl

@[simp] theorem smoothedBernoulli2_one (x : ℚ) : smoothedBernoulli2 1 x = 0 := by
  simp [smoothedBernoulli2_def]

theorem smoothedBernoulli2_neg_one (x : ℚ) : smoothedBernoulli2 (-1) x = 0 := by
  rw [smoothedBernoulli2_def]
  push_cast
  rw [show (-1 : ℚ) * x = -x by ring, periodicBernoulli2_neg]
  ring

@[simp] theorem smoothedBernoulli2_neg_left (c : ℤ) (x : ℚ) :
    smoothedBernoulli2 (-c) x = smoothedBernoulli2 c x := by
  rw [smoothedBernoulli2_def, smoothedBernoulli2_def]
  push_cast
  rw [show -(c : ℚ) * x = -((c : ℚ) * x) by ring, periodicBernoulli2_neg]
  ring

@[simp] theorem smoothedBernoulli2_neg_right (c : ℤ) (x : ℚ) :
    smoothedBernoulli2 c (-x) = smoothedBernoulli2 c x := by
  rw [smoothedBernoulli2_def, smoothedBernoulli2_def, mul_neg, periodicBernoulli2_neg,
    periodicBernoulli2_neg]

@[simp] theorem smoothedBernoulli2_add_intCast (c : ℤ) (x : ℚ) (z : ℤ) :
    smoothedBernoulli2 c (x + (z : ℚ)) = smoothedBernoulli2 c x := by
  rw [smoothedBernoulli2_def, smoothedBernoulli2_def, periodicBernoulli2_add_intCast]
  have hmul : (c : ℚ) * (x + (z : ℚ)) = (c : ℚ) * x + ((c * z : ℤ) : ℚ) := by
    push_cast
    ring
  rw [hmul, periodicBernoulli2_add_intCast]

@[simp] theorem smoothedBernoulli2_zero_right (c : ℤ) :
    smoothedBernoulli2 c 0 = ((c : ℚ) ^ 2 - 1) / 6 := by
  rw [smoothedBernoulli2_def, mul_zero, periodicBernoulli2_zero]
  ring

/-- Multiplicative 1-cocycle identity ${_{cd}\theta}(x) = c^2\,{_d\theta}(x) + {_c\theta}(d x)$. -/
theorem smoothedBernoulli2_mul_left (c d : ℤ) (x : ℚ) :
    smoothedBernoulli2 (c * d) x =
      (c : ℚ) ^ 2 * smoothedBernoulli2 d x + smoothedBernoulli2 c ((d : ℚ) * x) := by
  rw [smoothedBernoulli2_def, smoothedBernoulli2_def, smoothedBernoulli2_def]
  push_cast
  rw [show (c : ℚ) * (d : ℚ) * x = (c : ℚ) * ((d : ℚ) * x) by ring]
  ring

/-- Kato's $(c, d)$-commutation symmetry on `ℚ`. -/
theorem smoothedBernoulli2_comm (c d : ℤ) (x : ℚ) :
    (d : ℚ) ^ 2 * smoothedBernoulli2 c x - smoothedBernoulli2 c ((d : ℚ) * x) =
      (c : ℚ) ^ 2 * smoothedBernoulli2 d x - smoothedBernoulli2 d ((c : ℚ) * x) := by
  rw [smoothedBernoulli2_def, smoothedBernoulli2_def, smoothedBernoulli2_def,
    smoothedBernoulli2_def, show (c : ℚ) * ((d : ℚ) * x) = (d : ℚ) * ((c : ℚ) * x) by ring]
  ring

/-- Independence of integer representative for `levelSmoothedBernoulli2`. -/
theorem levelSmoothedBernoulli2_intCast (c : ℤ) (N : ℕ) [NeZero N] (k : ℤ) :
    levelSmoothedBernoulli2 c N (k : ZMod N) = smoothedBernoulli2 c ((k : ℚ) / (N : ℚ)) := by
  rw [levelSmoothedBernoulli2_def, zmod_intCast_div_decomp N k, smoothedBernoulli2_add_intCast]

/-- Expansion of `levelSmoothedBernoulli2` in terms of `levelBernoulli2` on `ZMod N`. -/
theorem levelSmoothedBernoulli2_eq_sub (c : ℤ) (N : ℕ) [NeZero N] (a : ZMod N) :
    levelSmoothedBernoulli2 c N a =
      (c : ℚ) ^ 2 * levelBernoulli2 N a - levelBernoulli2 N ((c : ZMod N) * a) := by
  rw [levelSmoothedBernoulli2_def, smoothedBernoulli2_def, levelBernoulli2_def,
    show (c : ZMod N) * a = ((c * (a.val : ℤ) : ℤ) : ZMod N) by simp, levelBernoulli2_intCast]
  congr 2
  push_cast
  ring

/-- Level-$N$ $(c, d)$-commutation symmetry on `ZMod N`. -/
theorem levelSmoothedBernoulli2_comm (c d : ℤ) (N : ℕ) [NeZero N] (a : ZMod N) :
    (d : ℚ) ^ 2 * levelSmoothedBernoulli2 c N a -
        levelSmoothedBernoulli2 c N ((d : ZMod N) * a) =
      (c : ℚ) ^ 2 * levelSmoothedBernoulli2 d N a -
        levelSmoothedBernoulli2 d N ((c : ZMod N) * a) := by
  rw [levelSmoothedBernoulli2_def c N a, levelSmoothedBernoulli2_def d N a,
    show (d : ZMod N) * a = ((d * (a.val : ℤ) : ℤ) : ZMod N) by simp,
    show (c : ZMod N) * a = ((c * (a.val : ℤ) : ℤ) : ZMod N) by simp,
    levelSmoothedBernoulli2_intCast, levelSmoothedBernoulli2_intCast]
  have hdQ : ((d * (a.val : ℤ) : ℤ) : ℚ) / (N : ℚ) = (d : ℚ) * ((a.val : ℚ) / (N : ℚ)) := by
    push_cast
    ring
  have hcQ : ((c * (a.val : ℤ) : ℤ) : ℚ) / (N : ℚ) = (c : ℚ) * ((a.val : ℚ) / (N : ℚ)) := by
    push_cast
    ring
  rw [hdQ, hcQ]
  exact smoothedBernoulli2_comm c d ((a.val : ℚ) / (N : ℚ))

/-- Preservation of Raabe's multiplication law under $c$-smoothing when $\gcd(c, m) = 1$. -/
theorem smoothedBernoulli2_raabe {c : ℤ} {m : ℕ} (hm : 0 < m) (hc : IsCoprime c (m : ℤ))
    (x : ℚ) :
    (m : ℚ) * (∑ j : Fin m, smoothedBernoulli2 c ((x + (j.1 : ℚ)) / (m : ℚ))) =
      smoothedBernoulli2 c x := by
  have hm_ne : NeZero m := ⟨hm.ne'⟩
  have hmQ : (m : ℚ) ≠ 0 := mod_cast hm.ne'
  simp only [smoothedBernoulli2_def]
  rw [Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum, ← mul_assoc, mul_comm (m : ℚ), mul_assoc,
    periodicBernoulli2_raabe hm x]
  congr 1
  let uc : (ZMod m)ˣ := ZMod.unitOfIsCoprime c hc
  have hstep1 : (∑ j : Fin m, periodicBernoulli2 ((c : ℚ) * ((x + (j.1 : ℚ)) / (m : ℚ)))) =
      ∑ a : ZMod m, periodicBernoulli2 ((c : ℚ) * ((x + (a.val : ℚ)) / (m : ℚ))) := by
    rw [sum_zmod_eq_sum_fin m]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ZMod.val_natCast_of_lt j.isLt]
  have hstep2 : (∑ a : ZMod m, periodicBernoulli2 ((c : ℚ) * ((x + (a.val : ℚ)) / (m : ℚ)))) =
      ∑ b : ZMod m, periodicBernoulli2 (((c : ℚ) * x + (b.val : ℚ)) / (m : ℚ)) := by
    refine Finset.sum_bij (fun a _ ↦ (uc : ZMod m) * a) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro a₁ _ a₂ _ hEq
      calc
        a₁ = ((uc⁻¹ : (ZMod m)ˣ) : ZMod m) * ((uc : ZMod m) * a₁) := by
          rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
        _ = a₂ := by rw [hEq, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    · intro b _
      refine ⟨((uc⁻¹ : (ZMod m)ˣ) : ZMod m) * b, Finset.mem_univ _, ?_⟩
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    · intro a _
      have huc : (uc : ZMod m) * a = ((c * (a.val : ℤ) : ℤ) : ZMod m) := by simp [uc]
      have hdecomp := zmod_intCast_div_decomp m (c * (a.val : ℤ))
      rw [← huc] at hdecomp
      have hmulQ : ((c * (a.val : ℤ) : ℤ) : ℚ) / (m : ℚ) = (c : ℚ) * (a.val : ℚ) / (m : ℚ) := by
        push_cast
        ring
      rw [hmulQ] at hdecomp
      have hquot : (c : ℚ) * ((x + (a.val : ℚ)) / (m : ℚ)) =
          (((c : ℚ) * x + ((((uc : ZMod m) * a).val : ℕ) : ℚ)) / (m : ℚ)) +
            (((c * (a.val : ℤ)) / (m : ℤ) : ℤ) : ℚ) := by
        field_simp [hmQ] at hdecomp ⊢
        linarith
      rw [hquot, periodicBernoulli2_add_intCast]
  rw [hstep1, hstep2, sum_zmod_eq_sum_fin m]
  have hfin :
      (∑ j : Fin m, periodicBernoulli2 (((c : ℚ) * x + ((j.1 : ZMod m).val : ℚ)) / (m : ℚ))) =
        ∑ j : Fin m, periodicBernoulli2 (((c : ℚ) * x + (j.1 : ℚ)) / (m : ℚ)) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [ZMod.val_natCast_of_lt j.isLt]
  rw [hfin, periodicBernoulli2_raabe hm ((c : ℚ) * x)]

/-- Level-$mN$ fiber trace compatibility for `levelSmoothedBernoulli2` when $\gcd(c, m) = 1$. -/
theorem sum_levelSmoothedBernoulli2_fiber {c : ℤ} (N m : ℕ) [NeZero N] [NeZero m]
    (hc : IsCoprime c (m : ℤ)) (a : ZMod N) :
    (m : ℚ) * (∑ b ∈ Finset.univ.filter
        (fun b : ZMod (m * N) ↦ ZMod.castHom (dvd_mul_left N m) (ZMod N) b = a),
        levelSmoothedBernoulli2 c (m * N) b) = levelSmoothedBernoulli2 c N a := by
  have hNQ : (N : ℚ) ≠ 0 := mod_cast NeZero.ne N
  have hmQ : (m : ℚ) ≠ 0 := mod_cast NeZero.ne m
  rw [sum_zmod_fiber_eq_sum_fiberLift N m a (levelSmoothedBernoulli2 c (m * N))]
  have hcongr : (∑ j : Fin m, levelSmoothedBernoulli2 c (m * N) (fiberLift N m a j)) =
      ∑ j : Fin m, smoothedBernoulli2 c (((a.val : ℚ) / (N : ℚ) + (j.1 : ℚ)) / (m : ℚ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [levelSmoothedBernoulli2_def, val_fiberLift]
    congr 1
    push_cast
    field_simp [hNQ, hmQ]
  rw [hcongr, smoothedBernoulli2_raabe (NeZero.pos m) hc, levelSmoothedBernoulli2_def]

/-- Prime-level Euler norm compatibility for `levelSmoothedBernoulli2` when $p \mid N$ and
$\gcd(c, p) = 1$. -/
theorem sum_levelSmoothedBernoulli2_units_fiber_of_dvd {c : ℤ} (N p : ℕ) [NeZero N]
    [Fact p.Prime] (hdvd : p ∣ N) (hc : IsCoprime c (p : ℤ)) (a : (ZMod N)ˣ) :
    (p : ℚ) * (∑ u ∈ Finset.univ.filter
        (fun u : (ZMod (p * N))ˣ ↦ ZMod.unitsMap (dvd_mul_left N p) u = a),
        levelSmoothedBernoulli2 c (p * N) (u : ZMod (p * N))) =
      levelSmoothedBernoulli2 c N (a : ZMod N) := by
  rw [sum_units_fiber_eq_of_dvd N p hdvd a (levelSmoothedBernoulli2 c (p * N))]
  exact sum_levelSmoothedBernoulli2_fiber N p hc (a : ZMod N)

/-- Prime-level Euler norm compatibility for `levelSmoothedBernoulli2` when $p \nmid N$ and
$\gcd(c, p) = 1$. -/
theorem sum_levelSmoothedBernoulli2_units_fiber_of_coprime {c : ℤ} (N p : ℕ) [NeZero N]
    [Fact p.Prime] (hcop : Nat.Coprime p N) (hc : IsCoprime c (p : ℤ)) (a : (ZMod N)ˣ) :
    (p : ℚ) * (∑ u ∈ Finset.univ.filter
        (fun u : (ZMod (p * N))ˣ ↦ ZMod.unitsMap (dvd_mul_left N p) u = a),
        levelSmoothedBernoulli2 c (p * N) (u : ZMod (p * N))) =
      levelSmoothedBernoulli2 c N (a : ZMod N) -
        (p : ℚ) * levelSmoothedBernoulli2 c N
          (((ZMod.unitOfCoprime p hcop)⁻¹ * a : (ZMod N)ˣ) : ZMod N) := by
  have hp : p.Prime := Fact.out
  have hpQ : (p : ℚ) ≠ 0 := mod_cast hp.ne_zero
  rw [sum_units_fiber_eq_sub_of_coprime N p hcop a (levelSmoothedBernoulli2 c (p * N)),
    mul_sub, sum_levelSmoothedBernoulli2_fiber N p hc (a : ZMod N)]
  congr 2
  let a' : ZMod N := (((ZMod.unitOfCoprime p hcop)⁻¹ * a : (ZMod N)ˣ) : ZMod N)
  have hnat : levelSmoothedBernoulli2 c (p * N) ((p * a'.val : ℕ) : ZMod (p * N)) =
      smoothedBernoulli2 c (((p * a'.val : ℕ) : ℚ) / ((p * N : ℕ) : ℚ)) := by
    simpa using levelSmoothedBernoulli2_intCast c (p * N) (p * a'.val : ℤ)
  rw [hnat, levelSmoothedBernoulli2_def c N a']
  congr 1
  push_cast
  field_simp [hpQ]

/-- If $\gcd(c, 6) = 1$, then $24 \mid (c^2 - 1)$. -/
theorem twentyFour_dvd_sq_sub_one_of_isCoprime_six {c : ℤ} (hc : IsCoprime c 6) :
    (24 : ℤ) ∣ c ^ 2 - 1 := by
  rcases hc with ⟨u, v, huv⟩
  have h2 : ¬ (2 : ℤ) ∣ c := fun ⟨k, hk⟩ ↦ by
    have h1 : 2 * (u * k + 3 * v) = 1 := by
      rw [hk] at huv
      linarith
    omega
  have h3 : ¬ (3 : ℤ) ∣ c := fun ⟨k, hk⟩ ↦ by
    have h1 : 3 * (u * k + 2 * v) = 1 := by
      rw [hk] at huv
      linarith
    omega
  rcases (show c % 12 = 1 ∨ c % 12 = 5 ∨ c % 12 = 7 ∨ c % 12 = 11 by omega) with h1 | h5 | h7 | h11
  · refine ⟨6 * (c / 12) ^ 2 + (c / 12), ?_⟩
    conv_lhs => rw [show c = 12 * (c / 12) + 1 by omega]
    ring
  · refine ⟨6 * (c / 12) ^ 2 + 5 * (c / 12) + 1, ?_⟩
    conv_lhs => rw [show c = 12 * (c / 12) + 5 by omega]
    ring
  · refine ⟨6 * (c / 12) ^ 2 + 7 * (c / 12) + 2, ?_⟩
    conv_lhs => rw [show c = 12 * (c / 12) + 7 by omega]
    ring
  · refine ⟨6 * (c / 12) ^ 2 + 11 * (c / 12) + 5, ?_⟩
    conv_lhs => rw [show c = 12 * (c / 12) + 11 by omega]
    ring

/-- If $\gcd(c, 6) = 1$, then $12 \mid (c^2 - 1)$. -/
theorem twelve_dvd_sq_sub_one_of_isCoprime_six {c : ℤ} (hc : IsCoprime c 6) :
    (12 : ℤ) ∣ c ^ 2 - 1 := by
  rcases twentyFour_dvd_sq_sub_one_of_isCoprime_six hc with ⟨k, hk⟩
  exact ⟨2 * k, by linarith⟩

/-- At $x = 0$, when $\gcd(c, 6) = 1$, ${_c\theta}(0) = (c^2 - 1)/6$ is an even integer. -/
theorem exists_two_mul_intCast_eq_smoothedBernoulli2_zero {c : ℤ} (hc : IsCoprime c 6) :
    ∃ k : ℤ, ((2 * k : ℤ) : ℚ) = smoothedBernoulli2 c 0 := by
  rcases twelve_dvd_sq_sub_one_of_isCoprime_six hc with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hkQ : (c : ℚ) ^ 2 - 1 = 12 * (k : ℚ) := by exact_mod_cast hk
  rw [smoothedBernoulli2_zero_right, hkQ]
  push_cast
  ring

/-- Explicit closed integer formula for $N \cdot {_c\theta}(a / N)$ whenever $\gcd(c, 6) = 1$
and $N \ge 1$. -/
theorem mul_smoothedBernoulli2_div_eq_intCast {c : ℤ} (hc : IsCoprime c 6) {N : ℕ} (hN : 0 < N)
    (a : ℤ) :
    (N : ℚ) * smoothedBernoulli2 c ((a : ℚ) / (N : ℚ)) =
      (((2 * c * (a % (N : ℤ)) * ((c * (a % (N : ℤ))) / (N : ℤ)) -
          c * (c - 1) * (a % (N : ℤ)) -
          (N : ℤ) * ((c * (a % (N : ℤ))) / (N : ℤ)) *
            (((c * (a % (N : ℤ))) / (N : ℤ)) + 1) +
          (N : ℤ) * ((c ^ 2 - 1) / 6) : ℤ)) : ℚ) := by
  have hNQ : (N : ℚ) ≠ 0 := mod_cast hN.ne'
  have hNZ : (0 : ℤ) < (N : ℤ) := mod_cast hN
  let r : ℤ := a % (N : ℤ)
  let q : ℤ := (c * r) / (N : ℤ)
  let s : ℤ := (c * r) % (N : ℤ)
  rw [intCast_div_natCast_decomp a hN, smoothedBernoulli2_add_intCast, smoothedBernoulli2_def]
  change (N : ℚ) * ((c : ℚ) ^ 2 * periodicBernoulli2 ((r : ℚ) / (N : ℚ)) -
    periodicBernoulli2 ((c : ℚ) * ((r : ℚ) / (N : ℚ)))) = _
  have hfr_r : ratFract ((r : ℚ) / (N : ℚ)) = (r : ℚ) / (N : ℚ) := by
    refine ratFract_eq_self_iff.mpr ⟨?_, ?_⟩
    · have hr0 : (0 : ℚ) ≤ (r : ℚ) := mod_cast Int.emod_nonneg a hNZ.ne'
      positivity
    · rw [div_lt_one (by exact_mod_cast hN)]
      exact_mod_cast Int.emod_lt_of_pos a hNZ
  have hfr_cr : ratFract ((c : ℚ) * ((r : ℚ) / (N : ℚ))) = (s : ℚ) / (N : ℚ) := by
    have hcr : (c : ℚ) * ((r : ℚ) / (N : ℚ)) = ((c * r : ℤ) : ℚ) / (N : ℚ) := by
      push_cast
      ring
    rw [hcr]
    exact ratFract_intCast_div_natCast (c * r) hN
  have hs_rel : (s : ℚ) = (c : ℚ) * (r : ℚ) - (N : ℚ) * (q : ℚ) := by
    have hdiv_crQ : (c : ℚ) * (r : ℚ) = (N : ℚ) * (q : ℚ) + (s : ℚ) := by
      exact_mod_cast (Int.mul_ediv_add_emod (c * r) (N : ℤ)).symm
    linarith
  rcases twelve_dvd_sq_sub_one_of_isCoprime_six hc with ⟨k, hk⟩
  have hkQ : (((c ^ 2 - 1) / 6 : ℤ) : ℚ) = ((c : ℚ) ^ 2 - 1) / 6 := by
    have hk_div : (c ^ 2 - 1) / 6 = 2 * k := by omega
    have hk_rat : (c : ℚ) ^ 2 - 1 = 12 * (k : ℚ) := by exact_mod_cast hk
    rw [hk_div, hk_rat]
    push_cast
    ring
  rw [periodicBernoulli2_def ((r : ℚ) / (N : ℚ)),
    periodicBernoulli2_def ((c : ℚ) * ((r : ℚ) / (N : ℚ))), hfr_r, hfr_cr, hs_rel]
  push_cast
  rw [hkQ]
  change (N : ℚ) * ((c : ℚ) ^ 2 * (((r : ℚ) / (N : ℚ)) ^ 2 - (r : ℚ) / (N : ℚ) + 1 / 6) -
      ((((c : ℚ) * (r : ℚ) - (N : ℚ) * (q : ℚ)) / (N : ℚ)) ^ 2 -
        ((c : ℚ) * (r : ℚ) - (N : ℚ) * (q : ℚ)) / (N : ℚ) + 1 / 6)) =
    2 * (c : ℚ) * (r : ℚ) * (q : ℚ) - (c : ℚ) * ((c : ℚ) - 1) * (r : ℚ) -
      (N : ℚ) * (q : ℚ) * ((q : ℚ) + 1) + (N : ℚ) * (((c : ℚ) ^ 2 - 1) / 6)
  field_simp [hNQ]
  ring

private lemma two_dvd_mul_self_sub_one (x : ℤ) : (2 : ℤ) ∣ x * (x - 1) := by
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with hs0 | hs1
  · refine ⟨(x / 2) * (2 * (x / 2) - 1), ?_⟩
    conv_lhs => rw [show x = 2 * (x / 2) by omega]
    ring
  · refine ⟨(x / 2) * (2 * (x / 2) + 1), ?_⟩
    conv_lhs => rw [show x = 2 * (x / 2) + 1 by omega]
    ring

/-- For $\gcd(c, 6) = 1$, $N \ge 1$, and $a \in \mathbb{Z}$, $N \cdot {_c\theta}(a / N)$ is an even
integer. -/
theorem exists_two_mul_intCast_eq_mul_smoothedBernoulli2 {c : ℤ} (hc : IsCoprime c 6) {N : ℕ}
    (hN : 0 < N) (a : ℤ) :
    ∃ m : ℤ, ((2 * m : ℤ) : ℚ) = (N : ℚ) * smoothedBernoulli2 c ((a : ℚ) / (N : ℚ)) := by
  let r : ℤ := a % (N : ℤ)
  let q : ℤ := (c * r) / (N : ℤ)
  rcases two_dvd_mul_self_sub_one c with ⟨kc, hkc⟩
  rcases two_dvd_mul_self_sub_one (q + 1) with ⟨kq, hkq⟩
  rcases twelve_dvd_sq_sub_one_of_isCoprime_six hc with ⟨k6, hk6⟩
  have hk6_div : (c ^ 2 - 1) / 6 = 2 * k6 := by omega
  refine ⟨c * r * q - kc * r - (N : ℤ) * kq + (N : ℤ) * k6, ?_⟩
  rw [mul_smoothedBernoulli2_div_eq_intCast hc hN a]
  congr 1
  change 2 * (c * r * q - kc * r - (N : ℤ) * kq + (N : ℤ) * k6) =
    2 * c * r * q - c * (c - 1) * r - (N : ℤ) * q * (q + 1) + (N : ℤ) * ((c ^ 2 - 1) / 6)
  rw [hkc, show (N : ℤ) * q * (q + 1) = (N : ℤ) * ((q + 1) * (q + 1 - 1)) by ring, hkq, hk6_div]
  ring

/-- Integrality of $\frac{N}{2}\,{_c\theta}(a / N)$ when $\gcd(c, 6) = 1$. -/
theorem exists_intCast_eq_half_mul_smoothedBernoulli2 {c : ℤ} (hc : IsCoprime c 6) {N : ℕ}
    (hN : 0 < N) (a : ℤ) :
    ∃ m : ℤ, (m : ℚ) = ((N : ℚ) / 2) * smoothedBernoulli2 c ((a : ℚ) / (N : ℚ)) := by
  rcases exists_two_mul_intCast_eq_mul_smoothedBernoulli2 hc hN a with ⟨m, hm⟩
  have hmQ : 2 * (m : ℚ) = (N : ℚ) * smoothedBernoulli2 c ((a : ℚ) / (N : ℚ)) := by simpa using hm
  exact ⟨m, by linarith⟩

/-- Exact integrality of $2 N \cdot {_c\theta}(a / N)$ when $\gcd(c, 6) = 1$ and $N \ge 1$. -/
theorem exists_intCast_eq_two_mul_smoothedBernoulli2 {c : ℤ} (hc : IsCoprime c 6) {N : ℕ}
    (hN : 0 < N) (a : ℤ) :
    ∃ k : ℤ, (k : ℚ) = 2 * (N : ℚ) * smoothedBernoulli2 c ((a : ℚ) / (N : ℚ)) := by
  rcases exists_two_mul_intCast_eq_mul_smoothedBernoulli2 hc hN a with ⟨m, hm⟩
  have hmQ : 2 * (m : ℚ) = (N : ℚ) * smoothedBernoulli2 c ((a : ℚ) / (N : ℚ)) := by simpa using hm
  refine ⟨4 * m, ?_⟩
  push_cast
  linarith

/-- Even-integer integrality of $N \cdot {_c\theta}_N(a)$ on `ZMod N` when $\gcd(c, 6) = 1$. -/
theorem exists_two_mul_intCast_eq_mul_levelSmoothedBernoulli2 {c : ℤ} (hc : IsCoprime c 6)
    (N : ℕ) [NeZero N] (a : ZMod N) :
    ∃ m : ℤ, ((2 * m : ℤ) : ℚ) = (N : ℚ) * levelSmoothedBernoulli2 c N a := by
  rw [levelSmoothedBernoulli2_def]
  simpa using exists_two_mul_intCast_eq_mul_smoothedBernoulli2 hc (NeZero.pos N) (a.val : ℤ)

/-- Exact integrality of $2 N \cdot {_c\theta}_N(a)$ on `ZMod N` when $\gcd(c, 6) = 1$. -/
theorem exists_intCast_eq_two_mul_levelSmoothedBernoulli2 {c : ℤ} (hc : IsCoprime c 6)
    (N : ℕ) [NeZero N] (a : ZMod N) :
    ∃ k : ℤ, (k : ℚ) = 2 * (N : ℚ) * levelSmoothedBernoulli2 c N a := by
  rw [levelSmoothedBernoulli2_def]
  simpa using exists_intCast_eq_two_mul_smoothedBernoulli2 hc (NeZero.pos N) (a.val : ℤ)

/-! ### 4. Two-Variable Siegel Cusp-Regulator Kernels and Character Projections -/

/-- Symplectic determinant pairing $\langle v, w \rangle_N = v_0 w_1 - v_1 w_0$. -/
def symplecticPairing (N : ℕ) (v w : Fin 2 → ZMod N) : ZMod N := v 0 * w 1 - v 1 * w 0

theorem symplecticPairing_def (N : ℕ) (v w : Fin 2 → ZMod N) :
    symplecticPairing N v w = v 0 * w 1 - v 1 * w 0 := rfl

@[simp] theorem symplecticPairing_zero_left (N : ℕ) (w : Fin 2 → ZMod N) :
    symplecticPairing N 0 w = 0 := by simp [symplecticPairing_def]

@[simp] theorem symplecticPairing_zero_right (N : ℕ) (v : Fin 2 → ZMod N) :
    symplecticPairing N v 0 = 0 := by simp [symplecticPairing_def]

@[simp] theorem symplecticPairing_self (N : ℕ) (v : Fin 2 → ZMod N) :
    symplecticPairing N v v = 0 := by
  rw [symplecticPairing_def]
  ring

/-- Skew-symmetry $\langle w, v \rangle_N = -\langle v, w \rangle_N$ of `symplecticPairing`. -/
theorem symplecticPairing_swap (N : ℕ) (v w : Fin 2 → ZMod N) :
    symplecticPairing N w v = -symplecticPairing N v w := by
  rw [symplecticPairing_def, symplecticPairing_def]
  ring

/-- Determinant scaling of `symplecticPairing` under simultaneous left `Matrix.mulVec`. -/
theorem symplecticPairing_mulVec (N : ℕ) (M : Matrix (Fin 2) (Fin 2) (ZMod N))
    (v w : Fin 2 → ZMod N) :
    symplecticPairing N (M.mulVec v) (M.mulVec w) = M.det * symplecticPairing N v w := by
  rw [symplecticPairing_def, symplecticPairing_def, Matrix.det_fin_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Determinant scaling of `symplecticPairing` under simultaneous right `Matrix.vecMul`. -/
theorem symplecticPairing_vecMul (N : ℕ) (M : Matrix (Fin 2) (Fin 2) (ZMod N))
    (v w : Fin 2 → ZMod N) :
    symplecticPairing N (M.vecMul v) (M.vecMul w) = M.det * symplecticPairing N v w := by
  rw [symplecticPairing_def, symplecticPairing_def, Matrix.det_fin_two]
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

/-- $\mathrm{SL}_2(\mathbb{Z}/N\mathbb{Z})$ invariance of `symplecticPairing`. -/
theorem symplecticPairing_specialLinear_mulVec (N : ℕ)
    (γ : Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) (v w : Fin 2 → ZMod N) :
    symplecticPairing N (γ.1.mulVec v) (γ.1.mulVec w) = symplecticPairing N v w := by
  rw [symplecticPairing_mulVec, γ.2, one_mul]

theorem symplecticPairing_specialLinear_vecMul (N : ℕ)
    (γ : Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) (v w : Fin 2 → ZMod N) :
    symplecticPairing N (γ.1.vecMul v) (γ.1.vecMul w) = symplecticPairing N v w := by
  rw [symplecticPairing_vecMul, γ.2, one_mul]

/-- Two-variable Siegel cusp-regulator kernel $K_N(v, w)$. -/
def siegelRegulatorKernel (N : ℕ) (v w : Fin 2 → ZMod N) : ℚ :=
  (1 / 2 : ℚ) * levelBernoulli2 N (symplecticPairing N v w)

theorem siegelRegulatorKernel_def (N : ℕ) (v w : Fin 2 → ZMod N) :
    siegelRegulatorKernel N v w = (1 / 2 : ℚ) * levelBernoulli2 N (symplecticPairing N v w) := rfl

/-- $c$-smoothed two-variable Siegel cusp-valuation kernel ${_c K}_N(v, w)$. -/
def smoothedSiegelKernel (c : ℤ) (N : ℕ) (v w : Fin 2 → ZMod N) : ℚ :=
  (1 / 2 : ℚ) * levelSmoothedBernoulli2 c N (symplecticPairing N v w)

theorem smoothedSiegelKernel_def (c : ℤ) (N : ℕ) (v w : Fin 2 → ZMod N) :
    smoothedSiegelKernel c N v w =
      (1 / 2 : ℚ) * levelSmoothedBernoulli2 c N (symplecticPairing N v w) := rfl

/-- Formal cusp-divisor valuation pairing of $_c g_v$ against $D$. -/
def smoothedSiegelDivisorPairing (c : ℤ) (N : ℕ) [NeZero N] (v : Fin 2 → ZMod N)
    (D : (Fin 2 → ZMod N) → ℤ) : ℚ :=
  ∑ w : Fin 2 → ZMod N, (D w : ℚ) * smoothedSiegelKernel c N v w

theorem smoothedSiegelDivisorPairing_def (c : ℤ) (N : ℕ) [NeZero N] (v : Fin 2 → ZMod N)
    (D : (Fin 2 → ZMod N) → ℤ) :
    smoothedSiegelDivisorPairing c N v D =
      ∑ w : Fin 2 → ZMod N, (D w : ℚ) * smoothedSiegelKernel c N v w := rfl

/-- Symmetry and $\mathrm{SL}_2(\mathbb{Z}/N\mathbb{Z})$ invariance of Siegel kernels. -/
theorem siegelRegulatorKernel_symm (N : ℕ) [NeZero N] (v w : Fin 2 → ZMod N) :
    siegelRegulatorKernel N v w = siegelRegulatorKernel N w v := by
  rw [siegelRegulatorKernel_def, siegelRegulatorKernel_def, symplecticPairing_swap,
    levelBernoulli2_neg]

theorem siegelRegulatorKernel_specialLinear_mulVec (N : ℕ)
    (γ : Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) (v w : Fin 2 → ZMod N) :
    siegelRegulatorKernel N (γ.1.mulVec v) (γ.1.mulVec w) = siegelRegulatorKernel N v w := by
  rw [siegelRegulatorKernel_def, siegelRegulatorKernel_def, symplecticPairing_specialLinear_mulVec]

theorem siegelRegulatorKernel_specialLinear_vecMul (N : ℕ)
    (γ : Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) (v w : Fin 2 → ZMod N) :
    siegelRegulatorKernel N (γ.1.vecMul v) (γ.1.vecMul w) = siegelRegulatorKernel N v w := by
  rw [siegelRegulatorKernel_def, siegelRegulatorKernel_def, symplecticPairing_specialLinear_vecMul]

theorem smoothedSiegelKernel_specialLinear_mulVec (c : ℤ) (N : ℕ)
    (γ : Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) (v w : Fin 2 → ZMod N) :
    smoothedSiegelKernel c N (γ.1.mulVec v) (γ.1.mulVec w) = smoothedSiegelKernel c N v w := by
  rw [smoothedSiegelKernel_def, smoothedSiegelKernel_def, symplecticPairing_specialLinear_mulVec]

theorem smoothedSiegelKernel_specialLinear_vecMul (c : ℤ) (N : ℕ)
    (γ : Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) (v w : Fin 2 → ZMod N) :
    smoothedSiegelKernel c N (γ.1.vecMul v) (γ.1.vecMul w) = smoothedSiegelKernel c N v w := by
  rw [smoothedSiegelKernel_def, smoothedSiegelKernel_def, symplecticPairing_specialLinear_vecMul]

/-- Cyclotomic Galois $(\mathbb{Z}/N\mathbb{Z})^\times$ scaling action on `ZMod N × ZMod N`. -/
def galoisScale (N : ℕ) (u : (ZMod N)ˣ) (p : ZMod N × ZMod N) : ZMod N × ZMod N :=
  (p.1, (u : ZMod N) * p.2)

theorem galoisScale_def (N : ℕ) (u : (ZMod N)ˣ) (p : ZMod N × ZMod N) :
    galoisScale N u p = (p.1, (u : ZMod N) * p.2) := rfl

/-- Vector-indexed cyclotomic Galois scaling action on `Fin 2 → ZMod N`. -/
def galoisScaleVec (N : ℕ) (u : (ZMod N)ˣ) (v : Fin 2 → ZMod N) : Fin 2 → ZMod N :=
  ![v 0, (u : ZMod N) * v 1]

theorem galoisScaleVec_def (N : ℕ) (u : (ZMod N)ˣ) (v : Fin 2 → ZMod N) :
    galoisScaleVec N u v = ![v 0, (u : ZMod N) * v 1] := rfl

/-- $Y_1(N)$ cusp section $\beta \mapsto (0, \beta)$ inside `Fin 2 → ZMod N`. -/
def y1CuspSection (N : ℕ) (β : ZMod N) : Fin 2 → ZMod N := ![0, β]

theorem y1CuspSection_def (N : ℕ) (β : ZMod N) : y1CuspSection N β = ![0, β] := rfl

@[simp] theorem galoisScale_one (N : ℕ) (p : ZMod N × ZMod N) : galoisScale N 1 p = p := by
  rcases p with ⟨α, β⟩
  simp [galoisScale_def]

/-- Associativity of `galoisScale` as a multiplicative group action of `(ZMod N)ˣ`. -/
theorem galoisScale_mul (N : ℕ) (u₁ u₂ : (ZMod N)ˣ) (p : ZMod N × ZMod N) :
    galoisScale N (u₁ * u₂) p = galoisScale N u₁ (galoisScale N u₂ p) := by
  rcases p with ⟨α, β⟩
  simp [galoisScale_def, mul_assoc]

@[simp] theorem galoisScaleVec_one (N : ℕ) (v : Fin 2 → ZMod N) : galoisScaleVec N 1 v = v := by
  ext i
  fin_cases i
  · simp [galoisScaleVec_def]
  · simp [galoisScaleVec_def]

/-- Associativity of `galoisScaleVec` as a multiplicative group action of `(ZMod N)ˣ`. -/
theorem galoisScaleVec_mul (N : ℕ) (u₁ u₂ : (ZMod N)ˣ) (v : Fin 2 → ZMod N) :
    galoisScaleVec N (u₁ * u₂) v = galoisScaleVec N u₁ (galoisScaleVec N u₂ v) := by
  ext i
  fin_cases i
  · simp [galoisScaleVec_def]
  · simp [galoisScaleVec_def, mul_assoc]

/-- Representation of `galoisScaleVec` as right row multiplication by $\mathrm{diag}(1, u)$. -/
theorem galoisScaleVec_eq_vecMul_diagonal (N : ℕ) (u : (ZMod N)ˣ) (v : Fin 2 → ZMod N) :
    galoisScaleVec N u v = (Matrix.diagonal ![1, (u : ZMod N)]).vecMul v := by
  ext i
  fin_cases i
  · simp [galoisScaleVec_def, Matrix.vecMul_diagonal]
  · simp [galoisScaleVec_def, Matrix.vecMul_diagonal, mul_comm]

@[simp] theorem galoisScaleVec_y1CuspSection (N : ℕ) (u : (ZMod N)ˣ) (β : ZMod N) :
    galoisScaleVec N u (y1CuspSection N β) = y1CuspSection N ((u : ZMod N) * β) := by
  ext i
  fin_cases i
  · simp [galoisScaleVec_def, y1CuspSection_def]
  · simp [galoisScaleVec_def, y1CuspSection_def]

/-- Evaluating `siegelRegulatorKernel` along `y1CuspSection N β` at $(1, 0)$. -/
theorem siegelRegulatorKernel_y1CuspSection (N : ℕ) [NeZero N] (β : ZMod N) :
    siegelRegulatorKernel N (y1CuspSection N β) ![1, 0] = (1 / 2 : ℚ) * levelBernoulli2 N β := by
  rw [siegelRegulatorKernel_def, y1CuspSection_def, symplecticPairing_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
    mul_one, zero_sub, levelBernoulli2_neg]

/-- Galois scaling along `y1CuspSection` shifts cusp-zero evaluation by $\beta \mapsto u\beta$. -/
theorem siegelRegulatorKernel_galoisScaleVec_y1CuspSection (N : ℕ) [NeZero N] (u : (ZMod N)ˣ)
    (β : ZMod N) :
    siegelRegulatorKernel N (galoisScaleVec N u (y1CuspSection N β)) ![1, 0] =
      (1 / 2 : ℚ) * levelBernoulli2 N ((u : ZMod N) * β) := by
  rw [galoisScaleVec_y1CuspSection, siegelRegulatorKernel_y1CuspSection]

/-- When $\gcd(c, 6) = 1$, $N \cdot {_c\mathcal{P}}_N(v, D) \in \mathbb{Z}$ for every $D$. -/
theorem exists_intCast_eq_mul_smoothedSiegelDivisorPairing {c : ℤ} (hc : IsCoprime c 6) (N : ℕ)
    [NeZero N] (v : Fin 2 → ZMod N) (D : (Fin 2 → ZMod N) → ℤ) :
    ∃ k : ℤ, (k : ℚ) = (N : ℚ) * smoothedSiegelDivisorPairing c N v D := by
  rw [smoothedSiegelDivisorPairing_def, Finset.mul_sum]
  have hterm : ∀ w : Fin 2 → ZMod N,
      ∃ m : ℤ, (m : ℚ) = (N : ℚ) * ((D w : ℚ) * smoothedSiegelKernel c N v w) := fun w ↦ by
    rcases exists_two_mul_intCast_eq_mul_levelSmoothedBernoulli2 hc N
        (symplecticPairing N v w) with ⟨m, hm⟩
    have hmQ : (N : ℚ) * levelSmoothedBernoulli2 c N (symplecticPairing N v w) = 2 * (m : ℚ) := by
      simpa using hm.symm
    refine ⟨D w * m, ?_⟩
    rw [smoothedSiegelKernel_def]
    push_cast
    linarith [congrArg ((1 / 2 : ℚ) * (D w : ℚ) * ·) hmQ]
  choose f hf using hterm
  refine ⟨∑ w : Fin 2 → ZMod N, f w, ?_⟩
  push_cast
  exact Finset.sum_congr rfl fun w _ ↦ hf w

section CharacterProjections

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Fourier/Galois character projection $\mathcal{P}_\chi$ onto a `DirichletCharacter` over $R$. -/
def siegelCharProjection {N : ℕ} [NeZero N] (χ : DirichletCharacter R N) : R :=
  ∑ u : (ZMod N)ˣ, χ (u : ZMod N) * algebraMap ℚ R (levelBernoulli2 N (u : ZMod N))

theorem siegelCharProjection_def {N : ℕ} [NeZero N] (χ : DirichletCharacter R N) :
    siegelCharProjection χ =
      ∑ u : (ZMod N)ˣ, χ (u : ZMod N) * algebraMap ℚ R (levelBernoulli2 N (u : ZMod N)) := rfl

/-- $c$-smoothed character projection ${_c\mathcal{P}}_\chi$ over $R$. -/
def smoothedSiegelCharProjection (c : ℤ) {N : ℕ} [NeZero N] (χ : DirichletCharacter R N) : R :=
  ∑ u : (ZMod N)ˣ, χ (u : ZMod N) * algebraMap ℚ R (levelSmoothedBernoulli2 c N (u : ZMod N))

theorem smoothedSiegelCharProjection_def (c : ℤ) {N : ℕ} [NeZero N] (χ : DirichletCharacter R N) :
    smoothedSiegelCharProjection c χ =
      ∑ u : (ZMod N)ˣ,
        χ (u : ZMod N) * algebraMap ℚ R (levelSmoothedBernoulli2 c N (u : ZMod N)) := rfl

/-- Generalized second Bernoulli number $B_{2,\chi}$ over $R$. -/
def generalizedBernoulli2 {N : ℕ} (χ : DirichletCharacter R N) : R :=
  (N : R) * ∑ a ∈ Finset.range N,
    χ (a : ZMod N) * algebraMap ℚ R (((a : ℚ) / (N : ℚ)) ^ 2 - (a : ℚ) / (N : ℚ) + 1 / 6)

theorem generalizedBernoulli2_def {N : ℕ} (χ : DirichletCharacter R N) :
    generalizedBernoulli2 χ =
      (N : R) * ∑ a ∈ Finset.range N,
        χ (a : ZMod N) * algebraMap ℚ R (((a : ℚ) / (N : ℚ)) ^ 2 - (a : ℚ) / (N : ℚ) + 1 / 6) := rfl

/-- Summing $\chi(a)\,\widetilde{B}_{2,N}(a)$ over `ZMod N` agrees with `siegelCharProjection χ`. -/
theorem sum_zmod_levelBernoulli2_eq_siegelCharProjection {N : ℕ} [NeZero N]
    (χ : DirichletCharacter R N) :
    (∑ a : ZMod N, χ a * algebraMap ℚ R (levelBernoulli2 N a)) = siegelCharProjection χ := by
  classical
  rw [siegelCharProjection_def]
  symm
  refine Finset.sum_bij_ne_zero (fun (u : (ZMod N)ˣ) _ _ ↦ (u : ZMod N))
    (fun _ _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ _ _ hEq ↦ Units.ext hEq) ?_ (fun _ _ _ ↦ rfl)
  intro a _ hne
  have hu : IsUnit a := by
    by_contra hnu
    exact hne (by rw [MulChar.map_nonunit χ hnu, zero_mul])
  exact ⟨hu.unit, Finset.mem_univ _, by simpa [IsUnit.unit_spec hu] using hne, IsUnit.unit_spec hu⟩

/-- Fundamental bridge $N \cdot \mathcal{P}_\chi = B_{2,\chi}$. -/
theorem mul_siegelCharProjection_eq_generalizedBernoulli2 {N : ℕ} [NeZero N]
    (χ : DirichletCharacter R N) :
    (N : R) * siegelCharProjection χ = generalizedBernoulli2 χ := by
  have hN : 0 < N := NeZero.pos N
  rw [← sum_zmod_levelBernoulli2_eq_siegelCharProjection, generalizedBernoulli2_def]
  congr 1
  rw [sum_zmod_eq_sum_fin N, Fin.sum_univ_eq_sum_range
    (fun a : ℕ ↦ χ (a : ZMod N) * algebraMap ℚ R (levelBernoulli2 N (a : ZMod N))) N]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have halt : a < N := Finset.mem_range.mp ha
  have hfr : ratFract ((a : ℚ) / (N : ℚ)) = (a : ℚ) / (N : ℚ) := by
    refine ratFract_eq_self_iff.mpr ⟨by positivity, ?_⟩
    rw [div_lt_one (by exact_mod_cast hN)]
    exact_mod_cast halt
  rw [levelBernoulli2_def, ZMod.val_natCast_of_lt halt, periodicBernoulli2_def, hfr]

/-- Inverse bridge $\mathcal{P}_\chi = N^{-1} B_{2,\chi}$ over any commutative $\mathbb{Q}$-algebra
$R$. -/
theorem siegelCharProjection_eq_div_generalizedBernoulli2 {N : ℕ} [NeZero N]
    (χ : DirichletCharacter R N) :
    siegelCharProjection χ = algebraMap ℚ R (1 / (N : ℚ)) * generalizedBernoulli2 χ := by
  have hNQ : (N : ℚ) ≠ 0 := mod_cast NeZero.ne N
  rw [← mul_siegelCharProjection_eq_generalizedBernoulli2,
    (map_natCast (algebraMap ℚ R) N).symm, ← mul_assoc, ← map_mul, one_div_mul_cancel hNQ,
    map_one, one_mul]

/-- Galois scaling equivariance of `siegelCharProjection`. -/
theorem siegelCharProjection_galois_scale {N : ℕ} [NeZero N] (χ : DirichletCharacter R N)
    (u₀ : (ZMod N)ˣ) :
    (∑ u : (ZMod N)ˣ,
        χ (u : ZMod N) * algebraMap ℚ R (levelBernoulli2 N (((u₀ * u : (ZMod N)ˣ) : ZMod N)))) =
      χ ((u₀⁻¹ : (ZMod N)ˣ) : ZMod N) * siegelCharProjection χ := by
  rw [siegelCharProjection_def, Finset.mul_sum]
  refine Finset.sum_bij (fun (u : (ZMod N)ˣ) _ ↦ u₀ * u) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ hEq ↦ mul_left_cancel hEq)
    (fun v _ ↦ ⟨u₀⁻¹ * v, Finset.mem_univ _, mul_inv_cancel_left u₀ v⟩) fun u _ ↦ ?_
  have hmul :
      χ (u : ZMod N) = χ ((u₀⁻¹ : (ZMod N)ˣ) : ZMod N) * χ (((u₀ * u : (ZMod N)ˣ) : ZMod N)) := by
    rw [← map_mul, Units.val_mul, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_mul]
  rw [hmul, mul_assoc]

/-- Parity vanishing $\mathcal{P}_\chi = 0$ and $B_{2,\chi} = 0$ for odd Dirichlet characters. -/
theorem siegelCharProjection_eq_zero_of_odd {N : ℕ} [NeZero N] {χ : DirichletCharacter R N}
    (hodd : χ.Odd) : siegelCharProjection χ = 0 := by
  have hneg_sum : siegelCharProjection χ = -siegelCharProjection χ := by
    conv_lhs => rw [siegelCharProjection_def]
    rw [siegelCharProjection_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun (u : (ZMod N)ˣ) _ ↦ -u) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ hEq ↦ neg_inj.mp hEq) (fun v _ ↦ ⟨-v, Finset.mem_univ _, neg_neg v⟩) fun u _ ↦ ?_
    rw [Units.val_neg, hodd.eval_neg, levelBernoulli2_neg, neg_mul, neg_neg]
  have htwo : (2 : R) * siegelCharProjection χ = 0 := by
    rw [two_mul]
    nth_rw 1 [hneg_sum]
    exact neg_add_cancel _
  calc
    siegelCharProjection χ
        = algebraMap ℚ R (1 / 2 : ℚ) * ((2 : R) * siegelCharProjection χ) := by
          rw [← map_ofNat (algebraMap ℚ R) 2, ← mul_assoc, ← map_mul]
          norm_num
    _ = 0 := by rw [htwo, mul_zero]

theorem generalizedBernoulli2_eq_zero_of_odd {N : ℕ} [NeZero N] {χ : DirichletCharacter R N}
    (hodd : χ.Odd) : generalizedBernoulli2 χ = 0 := by
  rw [← mul_siegelCharProjection_eq_generalizedBernoulli2,
    siegelCharProjection_eq_zero_of_odd hodd, mul_zero]

/-- Kato's $c$-smoothing eigenvalue formula when $\gcd(c, N) = 1$. -/
theorem smoothedSiegelCharProjection_eq_mul {c : ℤ} {N : ℕ} [NeZero N] (hc : IsCoprime c (N : ℤ))
    (χ : DirichletCharacter R N) :
    smoothedSiegelCharProjection c χ =
      ((c : R) ^ 2 - χ (((ZMod.unitOfIsCoprime c hc)⁻¹ : (ZMod N)ˣ) : ZMod N)) *
        siegelCharProjection χ := by
  let uc : (ZMod N)ˣ := ZMod.unitOfIsCoprime c hc
  rw [smoothedSiegelCharProjection_def]
  have hterm : ∀ u : (ZMod N)ˣ,
      χ (u : ZMod N) * algebraMap ℚ R (levelSmoothedBernoulli2 c N (u : ZMod N)) =
        (c : R) ^ 2 * (χ (u : ZMod N) * algebraMap ℚ R (levelBernoulli2 N (u : ZMod N))) -
          χ (u : ZMod N) *
            algebraMap ℚ R (levelBernoulli2 N (((uc * u : (ZMod N)ˣ) : ZMod N))) := fun u ↦ by
    have huc : ((uc * u : (ZMod N)ˣ) : ZMod N) = (c : ZMod N) * (u : ZMod N) := by simp [uc]
    rw [levelSmoothedBernoulli2_eq_sub, map_sub, map_mul, map_pow, map_intCast, mul_sub, ← huc]
    ring
  simp only [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← siegelCharProjection_def,
    siegelCharProjection_galois_scale χ uc]
  ring

/-- Prime-level Euler factor $B_{2,\chi_{pN}} = (1 - p\,\chi(p))\,B_{2,\chi}$. -/
theorem generalizedBernoulli2_changeLevel_prime {N : ℕ} [NeZero N] (p : ℕ) (hp : Nat.Prime p)
    (χ : DirichletCharacter R N) :
    generalizedBernoulli2 (DirichletCharacter.changeLevel (dvd_mul_left N p) χ) =
      (1 - (p : R) * χ (p : ZMod N)) * generalizedBernoulli2 χ := by
  classical
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hpN : NeZero (p * N) := NeZero.mul
  let χ' : DirichletCharacter R (p * N) := DirichletCharacter.changeLevel (dvd_mul_left N p) χ
  let fib : (ZMod N)ˣ → ℚ := fun a ↦
    ∑ u ∈ Finset.univ.filter (fun u : (ZMod (p * N))ˣ ↦ ZMod.unitsMap (dvd_mul_left N p) u = a),
      levelBernoulli2 (p * N) (u : ZMod (p * N))
  rw [← mul_siegelCharProjection_eq_generalizedBernoulli2 χ',
    ← mul_siegelCharProjection_eq_generalizedBernoulli2 χ]
  have hpart :
      siegelCharProjection χ' = ∑ a : (ZMod N)ˣ, χ (a : ZMod N) * algebraMap ℚ R (fib a) := by
    rw [siegelCharProjection_def, ← Finset.sum_fiberwise_of_maps_to
      (g := fun u : (ZMod (p * N))ˣ ↦ ZMod.unitsMap (dvd_mul_left N p) u)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp [fib]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [show χ' (u : ZMod (p * N)) = (χ'.toUnitHom u : R) by simp,
      show χ (a : ZMod N) = (χ.toUnitHom a : R) by simp,
      DirichletCharacter.changeLevel_toUnitHom, MonoidHom.comp_apply, (Finset.mem_filter.mp hu).2]
  have hmul_pN : ((p * N : ℕ) : R) = (N : R) * (p : R) := by
    push_cast
    ring
  have hpR : (p : R) = algebraMap ℚ R (p : ℚ) := (map_natCast (algebraMap ℚ R) p).symm
  rw [hmul_pN, mul_assoc, hpart, Finset.mul_sum]
  by_cases hdvd : p ∣ N
  · have hnot_unit : ¬ IsUnit (p : ZMod N) := fun hpu ↦ hp.ne_one
      (Nat.eq_one_of_dvd_coprimes ((ZMod.isUnit_iff_coprime p N).mp hpu) (dvd_refl p) hdvd)
    rw [MulChar.map_nonunit χ hnot_unit, mul_zero, sub_zero, one_mul, siegelCharProjection_def]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show (p : R) * (χ (a : ZMod N) * algebraMap ℚ R (fib a)) =
        χ (a : ZMod N) * algebraMap ℚ R ((p : ℚ) * fib a) by
      rw [map_mul, ← hpR]
      ring, sum_levelBernoulli2_units_fiber_of_dvd N p hdvd a]
  · have hcop : Nat.Coprime p N := hp.coprime_iff_not_dvd.mpr hdvd
    let up : (ZMod N)ˣ := ZMod.unitOfCoprime p hcop
    have hterm : ∀ a : (ZMod N)ˣ,
        (p : R) * (χ (a : ZMod N) * algebraMap ℚ R (fib a)) =
          χ (a : ZMod N) * algebraMap ℚ R (levelBernoulli2 N (a : ZMod N)) -
            (p : R) * (χ (a : ZMod N) *
              algebraMap ℚ R (levelBernoulli2 N (((up⁻¹ * a : (ZMod N)ˣ) : ZMod N)))) := fun a ↦ by
      rw [show (p : R) * (χ (a : ZMod N) * algebraMap ℚ R (fib a)) =
          χ (a : ZMod N) * algebraMap ℚ R ((p : ℚ) * fib a) by
        rw [map_mul, ← hpR]
        ring, sum_levelBernoulli2_units_fiber_of_coprime N p hcop a, map_sub, map_mul, ← hpR]
      ring
    simp only [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← siegelCharProjection_def,
      siegelCharProjection_galois_scale χ up⁻¹,
      show χ (((up⁻¹⁻¹ : (ZMod N)ˣ) : ZMod N)) = χ (p : ZMod N) by simp [up]]
    ring

end CharacterProjections

/-! ### 5. Sharpness of Smoothing, Coprimality, and Determinant Hypotheses -/

/-- Unsmoothed non-integrality: $\widetilde{B}_2(0) = 1/6$ is not an integer. -/
theorem not_exists_intCast_eq_periodicBernoulli2_zero :
    ¬ ∃ k : ℤ, (k : ℚ) = periodicBernoulli2 0 := fun ⟨k, hk⟩ ↦ by
  have hk6 : (6 * k : ℤ) = 1 := by
    exact_mod_cast (show (6 : ℚ) * (k : ℚ) = 1 by linarith [hk, periodicBernoulli2_zero])
  omega

/-- Evaluation ${_2\theta}(0) = 1/2$ showing the $2$-torsion denominator when $2 \mid c$. -/
theorem smoothedBernoulli2_two_zero : smoothedBernoulli2 2 0 = 1 / 2 := by
  norm_num [smoothedBernoulli2_zero_right]

/-- Sharpness of $2 \nmid c$: ${_2\theta}(0) = 1/2 \notin \mathbb{Z}$. -/
theorem not_exists_intCast_eq_smoothedBernoulli2_two_zero :
    ¬ ∃ k : ℤ, (k : ℚ) = smoothedBernoulli2 2 0 := fun ⟨k, hk⟩ ↦ by
  have hk2 : (2 * k : ℤ) = 1 := by
    exact_mod_cast (show (2 : ℚ) * (k : ℚ) = 1 by linarith [hk, smoothedBernoulli2_two_zero])
  omega

/-- Evaluation ${_3\theta}(0) = 4/3$ showing the $3$-torsion denominator when $3 \mid c$. -/
theorem smoothedBernoulli2_three_zero : smoothedBernoulli2 3 0 = 4 / 3 := by
  norm_num [smoothedBernoulli2_zero_right]

/-- Sharpness of $3 \nmid c$: ${_3\theta}(0) = 4/3 \notin \mathbb{Z}$. -/
theorem not_exists_intCast_eq_smoothedBernoulli2_three_zero :
    ¬ ∃ k : ℤ, (k : ℚ) = smoothedBernoulli2 3 0 := fun ⟨k, hk⟩ ↦ by
  have hk3 : (3 * k : ℤ) = 4 := by
    exact_mod_cast (show (3 : ℚ) * (k : ℚ) = 4 by linarith [hk, smoothedBernoulli2_three_zero])
  omega

/-- Even after multiplying by $2$, $2 \cdot {_3\theta}(0) = 8/3 \notin \mathbb{Z}$. -/
theorem not_exists_intCast_eq_two_mul_smoothedBernoulli2_three_zero :
    ¬ ∃ k : ℤ, (k : ℚ) = 2 * smoothedBernoulli2 3 0 := fun ⟨k, hk⟩ ↦ by
  have hk3 : (3 * k : ℤ) = 8 := by
    exact_mod_cast (show (3 : ℚ) * (k : ℚ) = 8 by linarith [hk, smoothedBernoulli2_three_zero])
  omega

/-- At $c = 2$, $m = 2$, $x = 0$ ($\gcd(c, m) = 2 > 1$), the Raabe sum vanishes identically. -/
theorem two_mul_sum_smoothedBernoulli2_two_fin_two_zero :
    (2 : ℚ) * (∑ j : Fin 2, smoothedBernoulli2 2 (((0 : ℚ) + (j.1 : ℚ)) / 2)) = 0 := by
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero, zero_div, zero_add]
  rw [smoothedBernoulli2_two_zero, smoothedBernoulli2_def 2 (1 / 2), periodicBernoulli2_one_half,
    show ((2 : ℤ) : ℚ) * (1 / 2 : ℚ) = 1 by norm_num, periodicBernoulli2_one]
  norm_num

/-- Sharpness of $\gcd(c, m) = 1$ in `smoothedBernoulli2_raabe` at $c = 2, m = 2, x = 0$. -/
theorem two_mul_sum_smoothedBernoulli2_two_fin_two_ne :
    (2 : ℚ) * (∑ j : Fin 2, smoothedBernoulli2 2 (((0 : ℚ) + (j.1 : ℚ)) / 2)) ≠
      smoothedBernoulli2 2 0 := by
  rw [two_mul_sum_smoothedBernoulli2_two_fin_two_zero, smoothedBernoulli2_two_zero]
  norm_num

/-- Sharpness of $\det M = 1$ for `siegelRegulatorKernel` at $N = 5$, $M = \mathrm{diag}(2, 1)$. -/
theorem siegelRegulatorKernel_mulVec_diagonal_five_ne :
    siegelRegulatorKernel 5
        ((Matrix.diagonal ![(2 : ZMod 5), 1]).mulVec ![1, 0])
        ((Matrix.diagonal ![(2 : ZMod 5), 1]).mulVec ![0, 1]) ≠
      siegelRegulatorKernel 5 ![1, 0] ![0, 1] := by
  rw [siegelRegulatorKernel_def, siegelRegulatorKernel_def, symplecticPairing_mulVec,
    Matrix.det_diagonal, Fin.prod_univ_two, symplecticPairing_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero,
    sub_zero]
  rw [levelBernoulli2_def, levelBernoulli2_def, show (2 : ZMod 5).val = 2 from rfl,
    show (1 : ZMod 5).val = 1 from rfl]
  push_cast
  rw [periodicBernoulli2_def (2 / 5), periodicBernoulli2_def (1 / 5),
    ratFract_eq_self_iff.mpr ⟨by norm_num, by norm_num⟩,
    ratFract_eq_self_iff.mpr ⟨by norm_num, by norm_num⟩]
  norm_num

/-- Evaluation $B_{2,\mathbf{1}} = 1/6$ for the trivial even character modulo $1$. -/
theorem generalizedBernoulli2_one_level_one :
    generalizedBernoulli2 (1 : DirichletCharacter ℚ 1) = 1 / 6 := by
  rw [generalizedBernoulli2_def, Finset.sum_range_one,
    show ((0 : ℕ) : ZMod 1) = 1 from Subsingleton.elim _ _, map_one]
  norm_num

/-- Non-vanishing witness $B_{2,\mathbf{1}} = 1/6 \neq 0$ for even Dirichlet characters. -/
theorem generalizedBernoulli2_one_level_one_ne_zero :
    generalizedBernoulli2 (1 : DirichletCharacter ℚ 1) ≠ 0 := by
  norm_num [generalizedBernoulli2_one_level_one]

end NumberTheory.IwasawaTheory.KatoZeta

