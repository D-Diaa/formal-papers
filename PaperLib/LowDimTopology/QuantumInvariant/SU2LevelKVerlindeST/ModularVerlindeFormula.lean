module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.Monoid

/-!
# Modular `S`/`T` Matrices, Verlinde Formula, and Jeffrey Lens-Space WRT Formula for `SU(2)_k`

Develops the `SU(2)_k` modular data (`r = k + 2 ≥ 3`):
`su2SMatrix`, `su2TMatrix`, unitarity and projective `SL₂(ℤ)` relations
(`su2LevelK_modularSMatrix_unitarySL2Z`), truncated Clebsch–Gordan fusion (`su2Fusion`,
`verlindeFormula_su2k_clebschGordanExact`), the Verlinde genus-`g` closed form
(`su2HandleMatrix`, `verlindeGenusG_su2k_dimensionClosedForm`), and Jeffrey's quadratic Gauss-sum
formula for lens spaces separating `L(7, 1)` and `L(7, 2)` at `r = 7`
(`jeffreySL2Matrix`, `wrtChainMatrix`, `wrtInvariant_lensSpace_gaussSumExact`,
`wrtInvariant_lens71_ne_lens72`).
-/

public section

namespace LowDimTopology.FennVerlindeLens

open Complex Finset Filter Topology
open scoped Real Matrix

/-! ### Core Definitions -/

/-- The `SU(2)_k` modular $S$-matrix at $r = k + 2$, indexed by `Fin (r - 1)`:
$S_{a, b} = \sqrt{2 / r}\,\sin(\pi (a + 1)(b + 1) / r)$. -/
noncomputable def su2SMatrix (r : ℕ) : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ :=
  Matrix.of fun a b ↦
    ((Real.sqrt (2 / (r : ℝ)) *
      Real.sin (π * ((a.val + 1 : ℕ) * (b.val + 1 : ℕ) : ℝ) / (r : ℝ)) : ℝ) : ℂ)

/-- Entry formula for `su2SMatrix`. -/
@[simp] theorem su2SMatrix_apply (r : ℕ) (a b : Fin (r - 1)) :
    su2SMatrix r a b =
      ((Real.sqrt (2 / (r : ℝ)) *
        Real.sin (π * ((a.val + 1 : ℕ) * (b.val + 1 : ℕ) : ℝ) / (r : ℝ)) : ℝ) : ℂ) := by rfl

/-- The `SU(2)_k` modular $T$-matrix at $r = k + 2$, diagonal with entries
$T_{a, a} = \exp(\pi i ((a + 1)^2 - 1) / (2 r))$. -/
noncomputable def su2TMatrix (r : ℕ) : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ :=
  Matrix.of fun a b ↦
    if a = b then exp (π * I * ((((a.val + 1 : ℕ) : ℤ) ^ 2 - 1 : ℤ) : ℂ) / (2 * (r : ℂ)))
    else 0

/-- Entry formula for `su2TMatrix`. -/
@[simp] theorem su2TMatrix_apply (r : ℕ) (a b : Fin (r - 1)) :
    su2TMatrix r a b =
      if a = b then exp (π * I * ((((a.val + 1 : ℕ) : ℤ) ^ 2 - 1 : ℤ) : ℂ) / (2 * (r : ℂ)))
      else 0 := by rfl

/-- Truncated Clebsch–Gordan fusion multiplicity $N_{a, b}^c \in \{0, 1\}$ for `SU(2)_k`
($r = k + 2$), using 1-based labels $A = a + 1, B = b + 1, C = c + 1$. -/
def su2Fusion (r : ℕ) (a b c : Fin (r - 1)) : ℕ :=
  if 2 ∣ ((a.val + 1) + (b.val + 1) + (c.val + 1) - 1) ∧
     (a.val + 1) + (b.val + 1) ≥ (c.val + 1) + 1 ∧ (b.val + 1) + (c.val + 1) ≥ (a.val + 1) + 1 ∧
     (c.val + 1) + (a.val + 1) ≥ (b.val + 1) + 1 ∧
     (a.val + 1) + (b.val + 1) + (c.val + 1) ≤ 2 * r - 1
  then 1 else 0

/-- Defining formula for `su2Fusion`. -/
theorem su2Fusion_def (r : ℕ) (a b c : Fin (r - 1)) :
    su2Fusion r a b c =
      if 2 ∣ ((a.val + 1) + (b.val + 1) + (c.val + 1) - 1) ∧
         (a.val + 1) + (b.val + 1) ≥ (c.val + 1) + 1 ∧
         (b.val + 1) + (c.val + 1) ≥ (a.val + 1) + 1 ∧
         (c.val + 1) + (a.val + 1) ≥ (b.val + 1) + 1 ∧
         (a.val + 1) + (b.val + 1) + (c.val + 1) ≤ 2 * r - 1
      then 1 else 0 := by rfl

/-- Fusion matrix $(N_a)_{b, c} = N_{a, b}^c$ for `SU(2)_k`. -/
def su2FusionMatrix (r : ℕ) (a : Fin (r - 1)) : Matrix (Fin (r - 1)) (Fin (r - 1)) ℕ :=
  Matrix.of fun b c ↦ su2Fusion r a b c

/-- Entry formula for `su2FusionMatrix`. -/
@[simp] theorem su2FusionMatrix_apply (r : ℕ) (a b c : Fin (r - 1)) :
    su2FusionMatrix r a b c = su2Fusion r a b c := by rfl

/-- Handle-gluing operator $H = \sum_c N_c^2$ on the `SU(2)_k` Verlinde fusion algebra. -/
def su2HandleMatrix (r : ℕ) : Matrix (Fin (r - 1)) (Fin (r - 1)) ℕ :=
  ∑ c : Fin (r - 1), su2FusionMatrix r c * su2FusionMatrix r c

/-- Defining formula for `su2HandleMatrix`. -/
theorem su2HandleMatrix_def (r : ℕ) :
    su2HandleMatrix r = ∑ c : Fin (r - 1), su2FusionMatrix r c * su2FusionMatrix r c := by rfl

/-- Jeffrey's quadratic Gauss-sum $\mathrm{SL}_2(\mathbb{Z})$ matrix for `SU(2)_k` ($c > 0$). -/
noncomputable def jeffreySL2Matrix (r : ℕ) (a c d : ℤ) : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ :=
  Matrix.of fun j k ↦ (1 / (Real.sqrt (2 * (r : ℝ) * (c : ℝ)) : ℂ)) * ∑ n ∈ range c.toNat,
    (exp (π * I * ((a * (2 * (r : ℤ) * (n : ℤ) + ((j.val + 1 : ℕ) : ℤ)) ^ 2 - 2 *
        (2 * (r : ℤ) * (n : ℤ) + ((j.val + 1 : ℕ) : ℤ)) * ((k.val + 1 : ℕ) : ℤ) +
        d * ((k.val + 1 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (2 * (r : ℂ) * (c : ℂ))) -
     exp (π * I * ((a * (2 * (r : ℤ) * (n : ℤ) + ((j.val + 1 : ℕ) : ℤ)) ^ 2 + 2 *
        (2 * (r : ℤ) * (n : ℤ) + ((j.val + 1 : ℕ) : ℤ)) * ((k.val + 1 : ℕ) : ℤ) +
        d * ((k.val + 1 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (2 * (r : ℂ) * (c : ℂ))))

/-- Entry formula for `jeffreySL2Matrix`. -/
theorem jeffreySL2Matrix_apply (r : ℕ) (a c d : ℤ) (j k : Fin (r - 1)) :
    jeffreySL2Matrix r a c d j k =
      (1 / (Real.sqrt (2 * (r : ℝ) * (c : ℝ)) : ℂ)) * ∑ n ∈ range c.toNat,
        (exp (π * I * ((a * (2 * (r : ℤ) * (n : ℤ) + ((j.val + 1 : ℕ) : ℤ)) ^ 2 - 2 *
            (2 * (r : ℤ) * (n : ℤ) + ((j.val + 1 : ℕ) : ℤ)) * ((k.val + 1 : ℕ) : ℤ) +
            d * ((k.val + 1 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (2 * (r : ℂ) * (c : ℂ))) -
         exp (π * I * ((a * (2 * (r : ℤ) * (n : ℤ) + ((j.val + 1 : ℕ) : ℤ)) ^ 2 + 2 *
            (2 * (r : ℤ) * (n : ℤ) + ((j.val + 1 : ℕ) : ℤ)) * ((k.val + 1 : ℕ) : ℤ) +
            d * ((k.val + 1 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (2 * (r : ℂ) * (c : ℂ)))) := by rfl

/-- Jeffrey's $(0, 0)$ lens-space quadratic Gauss sum for $L(p, q)$ at level $r - 2$. -/
noncomputable def jeffreyLensGaussSum (r p : ℕ) (q qInv : ℤ) : ℂ :=
  if h : 3 ≤ r then jeffreySL2Matrix r q (p : ℤ) qInv ⟨0, by omega⟩ ⟨0, by omega⟩ else 0

/-- Simplification of `jeffreyLensGaussSum` for $r \ge 3$. -/
@[simp] theorem jeffreyLensGaussSum_of_three_le {r : ℕ} (hr : 3 ≤ r) (p : ℕ) (q qInv : ℤ) :
    jeffreyLensGaussSum r p q qInv =
      jeffreySL2Matrix r q (p : ℤ) qInv ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  simp [jeffreyLensGaussSum, hr]

/-- Standard $\mathrm{SL}_2(\mathbb{Z})$ generator $S$ with rows $[0, -1]$ and $[1, 0]$. -/
def sl2S : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i.val, j.val with | 0, 1 => -1 | 1, 0 => 1 | _, _ => 0

/-- Entry formula for `sl2S`. -/
@[simp] theorem sl2S_apply (i j : Fin 2) :
    sl2S i j = match i.val, j.val with | 0, 1 => -1 | 1, 0 => 1 | _, _ => 0 := by
  rw [sl2S]; rfl

/-- Standard $\mathrm{SL}_2(\mathbb{Z})$ generator $T$ with rows $[1, 1]$ and $[0, 1]$. -/
def sl2T : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i.val, j.val with | 0, 0 => 1 | 0, 1 => 1 | 1, 1 => 1 | _, _ => 0

/-- Entry formula for `sl2T`. -/
@[simp] theorem sl2T_apply (i j : Fin 2) :
    sl2T i j = match i.val, j.val with | 0, 0 => 1 | 0, 1 => 1 | 1, 1 => 1 | _, _ => 0 := by
  rw [sl2T]; rfl

/-- $\mathrm{SL}_2(\mathbb{Z})$ surgery-chain matrix $S T^{a_1} S \cdots S T^{a_m} S$. -/
def sl2ChainMatrix : List ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | [] => sl2S
  | a :: as => sl2S * (sl2T ^ a) * sl2ChainMatrix as

/-- Base case of `sl2ChainMatrix`. -/
@[simp] theorem sl2ChainMatrix_nil : sl2ChainMatrix [] = sl2S := by rfl

/-- Recursive step of `sl2ChainMatrix`. -/
@[simp] theorem sl2ChainMatrix_cons (a : ℕ) (as : List ℕ) :
    sl2ChainMatrix (a :: as) = sl2S * (sl2T ^ a) * sl2ChainMatrix as := by rfl

/-- `SU(2)_k` Witten–Reshetikhin–Turaev surgery-chain matrix $S T^{a_1} S \cdots S T^{a_m} S$. -/
noncomputable def wrtChainMatrix (r : ℕ) : List ℕ → Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ
  | [] => su2SMatrix r
  | a :: as => su2SMatrix r * (su2TMatrix r ^ a) * wrtChainMatrix r as

/-- Base case of `wrtChainMatrix`. -/
@[simp] theorem wrtChainMatrix_nil (r : ℕ) : wrtChainMatrix r [] = su2SMatrix r := by rfl

/-- Recursive step of `wrtChainMatrix`. -/
@[simp] theorem wrtChainMatrix_cons (r a : ℕ) (as : List ℕ) :
    wrtChainMatrix r (a :: as) = su2SMatrix r * (su2TMatrix r ^ a) * wrtChainMatrix r as := by rfl

/-! ### Private Exponential, Folding, and Analytic Landsberg–Schaar Helpers -/
private noncomputable def jExp (r : ℕ) (a c d m K s : ℤ) : ℂ :=
  exp (π * I * ((a * m ^ 2 + 2 * s * m * K + d * K ^ 2 : ℤ) : ℂ) / (2 * (r : ℂ) * (c : ℂ)))

private lemma jeffreySL2Matrix_eq_jExp (r : ℕ) (a c d : ℤ) (j k : Fin (r - 1)) :
    jeffreySL2Matrix r a c d j k = (1 / (Real.sqrt (2 * (r : ℝ) * (c : ℝ)) : ℂ)) *
      ∑ n ∈ range c.toNat,
        (jExp r a c d (2 * (r : ℤ) * n + ((j.val + 1 : ℕ) : ℤ)) ((k.val + 1 : ℕ) : ℤ) (-1) -
          jExp r a c d (2 * (r : ℤ) * n + ((j.val + 1 : ℕ) : ℤ)) ((k.val + 1 : ℕ) : ℤ) 1) := by
  rw [jeffreySL2Matrix_apply]
  refine congrArg _ (sum_congr rfl fun n _ ↦ ?_); simp only [jExp]; congr 1

private lemma exp_add_two_pi_I_mul_int (z : ℂ) (k : ℤ) : exp (z + 2 * π * I * (k : ℂ)) = exp z := by
  rw [exp_add, show 2 * π * I * (k : ℂ) = (k : ℂ) * (2 * π * I) by ring,
    exp_int_mul_two_pi_mul_I, mul_one]

private lemma exp_two_pi_I_mul_int (k : ℤ) : exp (2 * π * I * (k : ℂ)) = 1 := by
  simpa using exp_add_two_pi_I_mul_int 0 k

private lemma tendsto_sum_range {α : Type*} {l : Filter α} (N : ℕ) (f : ℕ → α → ℂ)
    (g : ℕ → ℂ) (hf : ∀ i ∈ range N, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ range N, f i x) l (𝓝 (∑ i ∈ range N, g i)) := by
  induction N with | zero => simp [tendsto_const_nhds] | succ N ih =>
    simp_rw [sum_range_succ]
    exact (ih fun i hi ↦ hf i (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi)))).add
      (hf N (mem_range.mpr (Nat.lt_succ_self N)))

private lemma geom_sum_exp_div_eq_zero {N : ℕ} (hN : 0 < N) {k : ℤ} (hndvd : ¬ (N : ℤ) ∣ k) :
    ∑ m ∈ range N, exp (2 * π * I * (k : ℂ) * (m : ℂ) / (N : ℂ)) = 0 := by
  set ω : ℂ := exp (2 * π * I * (k : ℂ) / (N : ℂ))
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp_rw [show ∀ m : ℕ, exp (2 * π * I * (k : ℂ) * (m : ℂ) / (N : ℂ)) = ω ^ m from fun m ↦ by
    rw [← exp_nat_mul]; congr 1; ring]
  have hω_ne : ω ≠ 1 := fun h1 ↦ by
    obtain ⟨n, hn⟩ := exp_eq_one_iff.mp h1
    have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hkn : (k : ℂ) = (n : ℂ) * (N : ℂ) :=
      (div_eq_iff hN0).mp (mul_left_cancel₀ h2pi (by linear_combination hn))
    exact hndvd ⟨n, by linarith [(by exact_mod_cast hkn : k = n * (N : ℤ))]⟩
  rw [geom_sum_eq hω_ne, ← exp_nat_mul, show (N : ℂ) * (2 * π * I * (k : ℂ) / (N : ℂ)) =
    2 * π * I * (k : ℂ) by field_simp, exp_two_pi_I_mul_int, sub_self, zero_div]

private lemma sin_pi_mul_div_eq (r : ℕ) (x : ℤ) : ((Real.sin (π * (x : ℝ) / (r : ℝ)) : ℝ) : ℂ) =
    (exp (π * I * (x : ℂ) / (r : ℂ)) - exp (-(π * I * (x : ℂ) / (r : ℂ)))) / (2 * I) := by
  rw [Complex.ofReal_sin, Complex.sin]; push_cast
  rw [show -(π * (x : ℂ) / r) * I = -(π * I * x / r) by ring,
    show (π * (x : ℂ) / r) * I = π * I * x / r by ring]
  field_simp [I_ne_zero]; ring_nf; rw [I_sq]; ring

private lemma sum_range_mul_eq (M N : ℕ) (f : ℕ → ℂ) :
    ∑ m ∈ range (M * N), f m = ∑ i ∈ range M, ∑ j ∈ range N, f (N * i + j) := by
  induction M with | zero => simp | succ M ih =>
    rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]
    exact congrArg _ (sum_congr rfl fun j _ ↦ by congr 1; ring)

private lemma sum_range_two_mul_mul_even_vanish {r c : ℕ} (hr : 1 ≤ r) (f : ℕ → ℂ)
    (hzero : ∀ q, f (r * q) = 0) (hsym : ∀ m, m < 2 * r * c → f (2 * r * c - m) = f m) :
    ∑ m ∈ range (2 * r * c), f m =
      2 * ∑ j : Fin (r - 1), ∑ n ∈ range c, f (2 * r * n + (j.val + 1)) := by
  rw [mul_comm (2 * r) c, sum_range_mul_eq]
  let hrev : Equiv.Perm (Fin (r - 1)) := ⟨fun j ↦ ⟨r - 2 - j.val, by omega⟩,
    fun j ↦ ⟨r - 2 - j.val, by omega⟩, fun j ↦ Fin.ext (by dsimp; omega),
    fun j ↦ Fin.ext (by dsimp; omega)⟩
  have hinner : ∀ n ∈ range c, ∑ t ∈ range (2 * r), f (2 * r * n + t) =
      (∑ j : Fin (r - 1), f (2 * r * n + (j.val + 1))) +
      (∑ j : Fin (r - 1), f (2 * r * (c - 1 - n) + (j.val + 1))) := fun n hn ↦ by
    rw [mem_range] at hn; conv_lhs => arg 1; rw [show 2 * r = r + r by ring]
    rw [sum_range_add]; have hr1 : r = (r - 1) + 1 := by omega
    have h1 : ∑ t ∈ range r, f (2 * r * n + t) =
        ∑ j : Fin (r - 1), f (2 * r * n + (j.val + 1)) := by
      conv_lhs => arg 1; rw [hr1]
      rw [sum_range_succ', add_zero, show 2 * r * n = r * (2 * n) by ring, hzero, add_zero,
        Fin.sum_univ_eq_sum_range (fun k ↦ f (r * (2 * n) + (k + 1)))]
    have h2 : ∑ t ∈ range r, f (2 * r * n + (r + t)) =
        ∑ j : Fin (r - 1), f (2 * r * (c - 1 - n) + (j.val + 1)) := by
      conv_lhs => arg 1; rw [hr1]
      rw [sum_range_succ', add_zero, show 2 * r * n + r = r * (2 * n + 1) by ring, hzero, add_zero,
        ← Fin.sum_univ_eq_sum_range (fun k ↦ f (2 * r * n + (r + (k + 1))))]
      refine Fintype.sum_equiv hrev _ _ fun j ↦ ?_
      change f (2 * r * n + (r + (j.val + 1))) = f (2 * r * (c - 1 - n) + (r - 2 - j.val + 1))
      have hmul : 2 * r * n + 2 * r * (c - 1 - n) + 2 * r = 2 * r * c := by
        rw [← mul_add, show n + (c - 1 - n) = c - 1 by omega, ← Nat.mul_succ]; congr 1; omega
      rw [show 2 * r * n + (r + (j.val + 1)) =
        2 * r * c - (2 * r * (c - 1 - n) + (r - 2 - j.val + 1)) by omega, hsym _ (by omega)]
    rw [h1, h2]
  rw [sum_congr rfl hinner, sum_add_distrib, show ∑ n ∈ range c, ∑ j : Fin (r - 1),
      f (2 * r * (c - 1 - n) + (j.val + 1)) = ∑ n ∈ range c, ∑ j : Fin (r - 1),
      f (2 * r * n + (j.val + 1)) from sum_bij (fun n _ ↦ c - 1 - n) (fun n hn ↦ mem_range.mpr
      (by rw [mem_range] at hn; omega)) (fun a ha b hb h ↦ by rw [mem_range] at ha hb; omega)
      (fun b hb ↦ ⟨c - 1 - b, mem_range.mpr (by rw [mem_range] at hb; omega),
        by rw [mem_range] at hb; omega⟩) (fun _ _ ↦ rfl), ← two_mul, sum_comm]

private lemma norm_jacobiTheta₂_sub_one_le_of_im_zero {z τ : ℂ} (hz : z.im = 0) (hτ : 0 < τ.im) :
    ‖jacobiTheta₂ z τ - 1‖ ≤ 2 / (1 - Real.exp (-π * τ.im)) * Real.exp (-π * τ.im) := by
  have hsub : HasSum (fun n : ℤ ↦ if n = 0 then (0 : ℂ) else jacobiTheta₂_term n z τ)
      (jacobiTheta₂ z τ - 1) := by
    convert (hasSum_jacobiTheta₂_term z hτ).sub (by simpa using hasSum_ite_eq (0 : ℤ) (1 : ℂ))
      using 1; ext n; by_cases hn : n = 0 <;> simp [hn, jacobiTheta₂_term]
  set q : ℝ := Real.exp (-π * τ.im)
  have hnorm_le : ∀ n : ℤ, ‖(if n = 0 then (0 : ℂ) else jacobiTheta₂_term n z τ)‖ ≤
      (if n = 0 then (0 : ℝ) else q ^ n.natAbs) := fun n ↦ by
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, norm_jacobiTheta₂_term, hz, mul_zero, sub_zero, q]
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
      have h1 : (n.natAbs : ℝ) ≤ (n : ℝ) ^ 2 := by
        simpa [sq_abs, sq] using (by exact_mod_cast Nat.le_mul_self n.natAbs :
          (n.natAbs : ℝ) ≤ (n.natAbs : ℝ) * (n.natAbs : ℝ))
      nlinarith [mul_pos Real.pi_pos hτ]
  have hsum_nat : HasSum (fun k : ℕ ↦ q ^ (k + 1)) (q / (1 - q)) := by
    have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    convert (hasSum_geometric_of_lt_one (Real.exp_pos _).le hq1).mul_left q using 1 <;>
      first | (ext k; rw [pow_succ']) | rw [div_eq_mul_inv]
  have hsum_pm (s : ℤ) (hs : s = 1 ∨ s = -1) :
      HasSum (fun n : ℤ ↦ if 0 < s * n then q ^ n.natAbs else 0) (q / (1 - q)) := by
    have hinj : Function.Injective (fun k : ℕ ↦ s * ((k + 1 : ℕ) : ℤ)) := fun a b h ↦ by
      rcases hs with rfl | rfl <;> simpa using h
    rw [← hinj.hasSum_iff fun n hn ↦ by
      simp only [Set.mem_range, not_exists] at hn; split_ifs with hp
      · rcases hs with rfl | rfl
        exacts [False.elim (hn (n.toNat - 1) (by omega)),
          False.elim (hn ((-n).toNat - 1) (by omega))]
      · rfl]
    convert hsum_nat using 1; ext k; rcases hs with rfl | rfl <;>
      simp only [Function.comp_apply, one_mul, neg_one_mul, neg_neg, Int.natAbs_neg,
        Int.natAbs_natCast] <;> split_ifs <;> first | rfl | omega
  have hsum_int : HasSum (fun n : ℤ ↦ if n = 0 then (0 : ℝ) else q ^ n.natAbs)
      (2 / (1 - q) * q) := by
    convert (hsum_pm 1 (.inl rfl)).add (hsum_pm (-1) (.inr rfl)) using 1
    · ext n; simp only [one_mul, neg_one_mul]; split_ifs <;> first | omega | ring
    · ring
  exact hsub.norm_le_of_bounded hsum_int hnorm_le

private lemma tendsto_jacobiTheta₂_of_im_zero {x a K : ℝ} (hK : 0 < K) :
    Tendsto (fun ε : ℝ ↦ jacobiTheta₂ (x : ℂ) ((a : ℂ) + I / ((ε : ℂ) * (K : ℂ))))
      (𝓝[>] 0) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : Tendsto (fun ε : ℝ ↦
      2 / (1 - Real.exp (-π * (1 / (ε * K)))) * Real.exp (-π * (1 / (ε * K)))) (𝓝[>] 0) (𝓝 0) := by
    have hinv : Tendsto (fun ε : ℝ ↦ (ε * K)⁻¹) (𝓝[>] 0) atTop := Tendsto.inv_tendsto_nhdsGT_zero <|
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
        simpa using ((tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 0) (𝓝 0)).mul_const K).mono_left
          nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun ε hε ↦ mul_pos hε hK)
    have hexp : Tendsto (fun ε : ℝ ↦ Real.exp (-π * (1 / (ε * K)))) (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (by
        simpa [one_div] using Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos) hinv)
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp) (by norm_num)).mul hexp
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ ↦ norm_nonneg _) ?_ hbound
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hτim : ((a : ℂ) + I / ((ε : ℂ) * (K : ℂ))).im = 1 / (ε * K) := by
    rw [add_im, ofReal_im, zero_add, show (ε : ℂ) * (K : ℂ) = ((ε * K : ℝ) : ℂ) by push_cast; rfl,
      div_ofReal_im, I_im]
  have hle := norm_jacobiTheta₂_sub_one_le_of_im_zero (z := (x : ℂ)) (by simp)
    (by rw [hτim]; positivity)
  rwa [hτim] at hle

private lemma tsum_int_eq_sum_range_tsum {M : ℕ} (hM : 0 < M) {f : ℤ → ℂ} (hf : Summable f) :
    ∑' n : ℤ, f n = ∑ m ∈ range M, ∑' k : ℤ, f ((M : ℤ) * k + (m : ℤ)) := by
  have hM0 : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hM.ne'
  have hMpos : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
  let e : Fin M × ℤ ≃ ℤ :=
    { toFun := fun p ↦ (M : ℤ) * p.2 + (p.1.val : ℤ)
      invFun := fun n ↦ (⟨(n % (M : ℤ)).toNat, by
        have := Int.emod_nonneg n hM0; have := Int.emod_lt_of_pos n hMpos; omega⟩, n / (M : ℤ))
      left_inv := fun ⟨m, k⟩ ↦ by
        ext <;> dsimp only
        · rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; omega
        · rw [Int.mul_add_ediv_left _ _ hM0, Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
      right_inv := fun n ↦ by
        dsimp only; rw [Int.toNat_of_nonneg (Int.emod_nonneg n hM0)]
        exact Int.mul_ediv_add_emod n M }
  have hfe : Summable (f ∘ e) := e.summable_iff.mpr hf
  rw [← e.tsum_eq f]; change ∑' c : Fin M × ℤ, (f ∘ e) c = _
  rw [hfe.tsum_prod' (fun m ↦ hfe.comp_injective (Prod.mk_right_injective m)), tsum_fintype]
  exact Fin.sum_univ_eq_sum_range (fun m ↦ ∑' k : ℤ, f ((M : ℤ) * k + (m : ℤ))) M

private lemma cpow_ofReal_pos_mul {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : w ≠ 0) (s : ℂ) :
    ((ε : ℂ) * w) ^ s = ((ε : ℂ) ^ s) * (w ^ s) := by
  have hεC : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hεC hw), cpow_def_of_ne_zero hεC,
    cpow_def_of_ne_zero hw, ← exp_add, ← add_mul]
  congr 2; rw [Complex.log, Complex.log, Complex.log, norm_mul, norm_real,
    Real.norm_of_nonneg hε.le, Real.log_mul hε.ne' (norm_ne_zero_iff.mpr hw),
    arg_real_mul w hε, arg_ofReal_of_nonneg hε.le]; push_cast; ring

private lemma cpow_half_neg_I_mul_pos {x : ℝ} (hx : 0 < x) :
    ((-I * (x : ℂ)) ^ (1 / 2 : ℂ)) = (Real.sqrt x : ℂ) * exp (-(π * I / 4)) := by
  rw [cpow_def_of_ne_zero (by simp [I_ne_zero, hx.ne']), Complex.log,
    show ‖-I * (x : ℂ)‖ = x by simp [abs_of_pos hx],
    show (-I * (x : ℂ)).arg = -(π / 2) by
      rw [show -I * (x : ℂ) = (x : ℂ) * (-I) by ring, arg_real_mul _ hx, arg_neg_I],
    show (((Real.log x : ℂ) + ((-(π / 2) : ℝ) : ℂ) * I) * (1 / 2 : ℂ)) =
      (Real.log x / 2 : ℝ) + (-(π * I / 4)) by push_cast; ring, exp_add, ← ofReal_exp]
  congr 1; rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]; ring_nf

private lemma ls_limit1 {a C0 : ℕ} (hC0_pos : 0 < C0) (B : ℤ) :
    let C : ℕ := 2 * C0
    Tendsto (fun ε : ℝ ↦ (Real.sqrt ε : ℂ) * jacobiTheta₂ ((B : ℂ) / C) ((a : ℂ) / C + ε * I))
      (𝓝[>] 0) (𝓝 ((1 / (C : ℂ)) * ∑ m ∈ range C,
        exp (π * I * (((a : ℤ) * (m : ℤ) ^ 2 + 2 * B * (m : ℤ) : ℤ) : ℂ) / C))) := by
  set C : ℕ := 2 * C0; have hC_pos : 0 < C := by positivity
  have hCR : (0 : ℝ) < C := Nat.cast_pos.mpr hC_pos
  have hCC : (C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hC_pos.ne'
  have hF_eq : ∀ ε : ℝ, 0 < ε → (Real.sqrt ε : ℂ) * jacobiTheta₂ ((B : ℂ) / C) ((a : ℂ) / C +
      ε * I) = (1 / (C : ℂ)) * ∑ m ∈ range C, exp (π * I * (((a : ℤ) * (m : ℤ) ^ 2 +
      2 * B * (m : ℤ) : ℤ) : ℂ) / C) * jacobiTheta₂ (((m : ℝ) / C : ℝ) : ℂ)
      (((0 : ℝ) : ℂ) + I / ((ε : ℂ) * (((C : ℝ) ^ 2 : ℝ) : ℂ))) := by
    intro ε hε; have hεC : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε.ne'
    have hτim : ((a : ℂ) / C + ε * I).im = ε := by simp [← ofReal_natCast, ← ofReal_div]
    have hsumm := (summable_jacobiTheta₂_term_iff ((B : ℂ) / C) ((a : ℂ) / C + ε * I)).mpr
      (by rw [hτim]; exact hε)
    change (Real.sqrt ε : ℂ) * ∑' n : ℤ, jacobiTheta₂_term n _ _ = _
    rw [tsum_int_eq_sum_range_tsum hC_pos hsumm, mul_sum, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    set eM : ℂ := exp (π * I * (((a : ℤ) * (m : ℤ) ^ 2 + 2 * B * (m : ℤ) : ℤ) : ℂ) / C)
    have hterm (k : ℤ) : jacobiTheta₂_term ((C : ℤ) * k + (m : ℤ)) ((B : ℂ) / C)
        ((a : ℂ) / C + ε * I) = eM * exp (-π * ε * (m : ℂ) ^ 2) *
        jacobiTheta₂_term k (I * ε * C * m) (I * ε * (C : ℂ) ^ 2) := by
      simp only [eM, jacobiTheta₂_term, ← exp_add]
      have hC0C : (C : ℂ) = 2 * (C0 : ℂ) := by push_cast [C]; rfl
      rw [show 2 * π * I * (((C : ℤ) * k + (m : ℤ) : ℤ) : ℂ) * ((B : ℂ) / C) +
          π * I * (((C : ℤ) * k + (m : ℤ) : ℤ) : ℂ) ^ 2 * ((a : ℂ) / C + ε * I) = (π * I *
          (((a : ℤ) * (m : ℤ) ^ 2 + 2 * B * (m : ℤ) : ℤ) : ℂ) / C + -π * ε * (m : ℂ) ^ 2 +
          (2 * π * I * (k : ℂ) * (I * ε * C * m) + π * I * (k : ℂ) ^ 2 * (I * ε * (C : ℂ) ^ 2))) +
          2 * π * I * (((a : ℤ) * C0 * k ^ 2 + a * k * m + B * k : ℤ) : ℂ) by
        push_cast; field_simp; rw [hC0C]; ring_nf; rw [I_sq]; ring, exp_add_two_pi_I_mul_int]
    simp_rw [hterm, tsum_mul_left]
    change (Real.sqrt ε : ℂ) * (eM * exp (-π * ε * (m : ℂ) ^ 2) *
      jacobiTheta₂ (I * ε * C * m) (I * ε * (C : ℂ) ^ 2)) = _
    rw [jacobiTheta₂_functional_equation]
    have hsq : (-I * (I * (ε : ℂ) * (C : ℂ) ^ 2)) ^ (1 / 2 : ℂ) = (Real.sqrt ε : ℂ) * C := by
      rw [show -I * (I * (ε : ℂ) * (C : ℂ) ^ 2) = ((ε * (C : ℝ) ^ 2 : ℝ) : ℂ) by
          push_cast; linear_combination -((ε : ℂ) * (C : ℂ) ^ 2) * I_sq,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow (by positivity),
        ← Real.sqrt_eq_rpow, Real.sqrt_mul hε.le, Real.sqrt_sq hCR.le]; push_cast; rfl
    have hcancel : exp (-π * ε * (m : ℂ) ^ 2) *
        exp (-π * I * (I * ε * C * m) ^ 2 / (I * ε * (C : ℂ) ^ 2)) = 1 := by
      rw [← exp_add, show -π * ε * (m : ℂ) ^ 2 + -π * I * (I * ε * C * m) ^ 2 /
        (I * ε * (C : ℂ) ^ 2) = 0 by field_simp [I_ne_zero]; ring_nf; rw [I_sq]; ring, exp_zero]
    rw [hsq, show I * (ε : ℂ) * C * m / (I * ε * (C : ℂ) ^ 2) = (((m : ℝ) / C : ℝ) : ℂ) by
        push_cast; field_simp [I_ne_zero], show -1 / (I * (ε : ℂ) * (C : ℂ) ^ 2) =
        ((0 : ℝ) : ℂ) + I / ((ε : ℂ) * (((C : ℝ) ^ 2 : ℝ) : ℂ)) by
        push_cast; field_simp [I_ne_zero]; linear_combination -I_sq]
    have hsqne : (Real.sqrt ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hε).ne'
    set th : ℂ := jacobiTheta₂ (((m : ℝ) / C : ℝ) : ℂ)
      (((0 : ℝ) : ℂ) + I / ((ε : ℂ) * (((C : ℝ) ^ 2 : ℝ) : ℂ)))
    rw [show (Real.sqrt ε : ℂ) * (eM * exp (-π * ε * (m : ℂ) ^ 2) * (1 / ((Real.sqrt ε : ℂ) * C) *
        exp (-π * I * (I * ε * C * m) ^ 2 / (I * ε * (C : ℂ) ^ 2)) * th)) = (1 / (C : ℂ)) * (eM *
        (exp (-π * ε * (m : ℂ) ^ 2) * exp (-π * I * (I * ε * C * m) ^ 2 /
        (I * ε * (C : ℂ) ^ 2))) * th) by field_simp, hcancel, mul_one]
  refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ (hF_eq ε hε).symm)
    (Tendsto.const_mul (1 / (C : ℂ)) ?_)
  simpa only [mul_one] using tendsto_sum_range C _ _ fun m _ ↦ Tendsto.const_mul _
    (tendsto_jacobiTheta₂_of_im_zero (x := (m : ℝ) / C) (a := 0) (K := (C : ℝ) ^ 2) (by positivity))

private lemma ls_limit2 {a C0 : ℕ} (ha : 0 < a) (hC0_pos : 0 < C0) (B : ℤ) :
    let C : ℕ := 2 * C0
    Tendsto (fun ε : ℝ ↦ (Real.sqrt ε : ℂ) * jacobiTheta₂ ((B : ℂ) / C) ((a : ℂ) / C + ε * I))
      (𝓝[>] 0) (𝓝 ((1 / (C : ℂ)) * (Real.sqrt ((C : ℝ) / a) : ℂ) * exp (π * I / 4) *
        exp (-(π * I * (B : ℂ) ^ 2 / ((a : ℂ) * C))) * ∑ m ∈ range a,
          exp (π * I * ((-(C : ℤ) * (m : ℤ) ^ 2 + 2 * B * (m : ℤ) : ℤ) : ℂ) / a))) := by
  set C : ℕ := 2 * C0; have hC_pos : 0 < C := by positivity
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha; have hCR : (0 : ℝ) < C := Nat.cast_pos.mpr hC_pos
  have haC : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hCC : (C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hC_pos.ne'
  let τ : ℝ → ℂ := fun ε ↦ (a : ℂ) / C + ε * I; let z : ℂ := (B : ℂ) / C
  let term : ℕ → ℝ → ℂ := fun m ε ↦
    exp (π * I * ((-(C : ℤ) * (m : ℤ) ^ 2 + 2 * B * (m : ℤ) : ℤ) : ℂ) / a) *
    exp (π * I * (m : ℂ) ^ 2 * (I * ε * C / (a * τ ε)) -
      2 * π * I * (m : ℂ) * (I * ε * B / (a * τ ε))) *
    (1 / (((a : ℂ) * C / τ ε) ^ (1 / 2 : ℂ))) *
    exp (π * ε * ((m : ℂ) * C - B) ^ 2 / (a * C * τ ε)) *
    jacobiTheta₂ ((((m : ℝ) * C - B) / (a * C) : ℝ) : ℂ)
      (((-(1 / ((a : ℝ) * C)) : ℝ) : ℂ) + I / ((ε : ℂ) * (((C : ℝ) ^ 2 : ℝ) : ℂ)))
  have hτ_im (ε : ℝ) : (τ ε).im = ε := by simp [τ, ← ofReal_natCast, ← ofReal_div]
  have hτ_ne (ε : ℝ) (hε : 0 < ε) : τ ε ≠ 0 := fun h0 ↦ by
    have := congr_arg Complex.im h0; rw [hτ_im, zero_im] at this; linarith
  have hF_eq : ∀ ε : ℝ, 0 < ε → (Real.sqrt ε : ℂ) * jacobiTheta₂ z (τ ε) =
      (1 / (-I * τ ε) ^ (1 / 2 : ℂ)) * exp (-π * I * z ^ 2 / τ ε) * ∑ m ∈ range a, term m ε := by
    intro ε hε; have hεC : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε.ne'
    have hτne : τ ε ≠ 0 := hτ_ne ε hε
    have hτ_inv_im : 0 < (-1 / τ ε).im := by
      rw [show -1 / τ ε = -(τ ε)⁻¹ by ring, neg_im, inv_im, hτ_im, neg_div, neg_neg]
      exact div_pos hε (normSq_pos.mpr hτne)
    have hsumm := (summable_jacobiTheta₂_term_iff (z / τ ε) (-1 / τ ε)).mpr hτ_inv_im
    rw [jacobiTheta₂_functional_equation z (τ ε), show (Real.sqrt ε : ℂ) *
        (1 / (-I * τ ε) ^ (1 / 2 : ℂ) * exp (-π * I * z ^ 2 / τ ε) * jacobiTheta₂ (z / τ ε)
        (-1 / τ ε)) = (1 / (-I * τ ε) ^ (1 / 2 : ℂ)) * exp (-π * I * z ^ 2 / τ ε) *
        ((Real.sqrt ε : ℂ) * ∑' n : ℤ, jacobiTheta₂_term n (z / τ ε) (-1 / τ ε)) by
      change _ = _ * (_ * jacobiTheta₂ (z / τ ε) (-1 / τ ε)); ring]
    congr 1; rw [tsum_int_eq_sum_range_tsum ha hsumm, mul_sum]; refine sum_congr rfl fun m _ ↦ ?_
    set δ : ℂ := I * ε * C / (a * τ ε); set η : ℂ := I * ε * B / (a * τ ε)
    set τ₁ : ℂ := I * ε * a * C / τ ε; set z₁ : ℂ := I * ε * ((m : ℂ) * C - B) / τ ε
    have hτdef : (C : ℂ) * τ ε = (a : ℂ) + (C : ℂ) * ε * I := by simp only [τ]; field_simp
    have hδ_eq : -1 / τ ε = -((C : ℂ) / a) + δ := by
      simp only [δ]; field_simp; linear_combination hτdef
    have hη_eq : z / τ ε = (B : ℂ) / a - η := by
      simp only [z, η]; field_simp; linear_combination -(B : ℂ) * hτdef
    have hterm (k : ℤ) : jacobiTheta₂_term ((a : ℤ) * k + (m : ℤ)) (z / τ ε) (-1 / τ ε) =
        exp (π * I * ((-(C : ℤ) * (m : ℤ) ^ 2 + 2 * B * (m : ℤ) : ℤ) : ℂ) / a) *
        exp (π * I * (m : ℂ) ^ 2 * δ - 2 * π * I * (m : ℂ) * η) * jacobiTheta₂_term k z₁ τ₁ := by
      simp only [jacobiTheta₂_term, hδ_eq, hη_eq, ← exp_add]
      have hC0C : (C : ℂ) = 2 * (C0 : ℂ) := by push_cast [C]; rfl
      rw [show 2 * π * I * (((a : ℤ) * k + (m : ℤ) : ℤ) : ℂ) * ((B : ℂ) / a - η) +
            π * I * (((a : ℤ) * k + (m : ℤ) : ℤ) : ℂ) ^ 2 * (-((C : ℂ) / a) + δ) =
          (π * I * ((-(C : ℤ) * (m : ℤ) ^ 2 + 2 * B * (m : ℤ) : ℤ) : ℂ) / a +
            (π * I * (m : ℂ) ^ 2 * δ - 2 * π * I * (m : ℂ) * η) +
            (2 * π * I * (k : ℂ) * z₁ + π * I * (k : ℂ) ^ 2 * τ₁)) + 2 * π * I *
            ((-(C0 : ℤ) * a * k ^ 2 - C * k * m + B * k : ℤ) : ℂ) by
          simp only [δ, η, τ₁, z₁]; push_cast; field_simp; rw [hC0C]; ring,
        exp_add_two_pi_I_mul_int]
    simp_rw [hterm, tsum_mul_left]
    change (Real.sqrt ε : ℂ) * (_ * _ * jacobiTheta₂ z₁ τ₁) = term m ε
    rw [jacobiTheta₂_functional_equation z₁ τ₁]
    have hsq₁ : (-I * τ₁) ^ (1 / 2 : ℂ) =
        (Real.sqrt ε : ℂ) * ((a : ℂ) * C / τ ε) ^ (1 / 2 : ℂ) := by
      rw [show -I * τ₁ = (ε : ℂ) * ((a : ℂ) * C / τ ε) by
          simp only [τ₁]; field_simp; ring_nf; rw [I_sq]; ring,
        cpow_ofReal_pos_mul hε (div_ne_zero (mul_ne_zero haC hCC) hτne), show (1 / 2 : ℂ) =
        ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow hε.le, ← Real.sqrt_eq_rpow]
    rw [hsq₁, show z₁ / τ₁ = ((((m : ℝ) * C - B) / (a * C) : ℝ) : ℂ) by
        simp only [z₁, τ₁]; push_cast; field_simp [I_ne_zero], show -1 / τ₁ =
        (((-(1 / ((a : ℝ) * C)) : ℝ) : ℂ) + I / ((ε : ℂ) * (((C : ℝ) ^ 2 : ℝ) : ℂ))) by
        simp only [τ₁, τ]; push_cast; field_simp [I_ne_zero]; ring_nf; rw [I_sq]; ring,
      show -π * I * z₁ ^ 2 / τ₁ = π * ε * ((m : ℂ) * C - B) ^ 2 / (a * C * τ ε) by
        simp only [z₁, τ₁]; field_simp [I_ne_zero]; ring_nf; rw [I_sq]; ring]
    have hsqne : (Real.sqrt ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hε).ne'
    simp only [term, δ, η]; field_simp
  refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ (hF_eq ε hε).symm) ?_
  have hτ_lim : Tendsto τ (𝓝[>] 0) (𝓝 ((a : ℂ) / C)) := by
    have hc : Continuous τ :=
      Continuous.add continuous_const (continuous_ofReal.mul continuous_const)
    simpa [τ] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hτ0_ne : ((a : ℂ) / C) ≠ 0 := div_ne_zero haC hCC
  have hfac1 : Tendsto (fun ε : ℝ ↦ 1 / (-I * τ ε) ^ (1 / 2 : ℂ)) (𝓝[>] 0)
      (𝓝 ((Real.sqrt ((C : ℝ) / a) : ℂ) * exp (π * I / 4))) := by
    have harg := (by simpa [ofReal_div] using hτ_lim.const_mul (-I) :
      Tendsto (fun ε : ℝ ↦ -I * τ ε) (𝓝[>] 0) (𝓝 (-I * (((a : ℝ) / C : ℝ) : ℂ))))
    have hcpow := (continuousAt_cpow_const (b := (1 / 2 : ℂ))
      (Or.inr (by simp [mul_im, haR.ne', hCR.ne']))).tendsto.comp harg
    rw [cpow_half_neg_I_mul_pos (div_pos haR hCR)] at hcpow
    have hne : (Real.sqrt ((a : ℝ) / C) : ℂ) * exp (-(π * I / 4)) ≠ 0 :=
      mul_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos haR hCR)).ne') (exp_ne_zero _)
    have hdiv : Tendsto (fun ε : ℝ ↦ 1 / (-I * τ ε) ^ (1 / 2 : ℂ)) (𝓝[>] 0)
        (𝓝 (1 / ((Real.sqrt ((a : ℝ) / C) : ℂ) * exp (-(π * I / 4))))) := by
      simpa only [Function.comp_def, one_div] using
        ((tendsto_const_nhds (x := (1 : ℂ))).div hcpow hne).congr (fun _ ↦ by simp [one_div])
    rwa [show (1 : ℂ) / ((Real.sqrt ((a : ℝ) / C) : ℂ) * exp (-(π * I / 4))) =
        (Real.sqrt ((C : ℝ) / a) : ℂ) * exp (π * I / 4) by
      rw [one_div, mul_inv, ← exp_neg, neg_neg, ← ofReal_inv, ← Real.sqrt_inv, inv_div]] at hdiv
  have hfac2 : Tendsto (fun ε : ℝ ↦ exp (-π * I * z ^ 2 / τ ε)) (𝓝[>] 0)
      (𝓝 (exp (-(π * I * (B : ℂ) ^ 2 / ((a : ℂ) * C))))) := by
    have h1 : Tendsto (fun ε : ℝ ↦ -π * I * z ^ 2 / τ ε) (𝓝[>] 0)
        (𝓝 (-π * I * z ^ 2 / ((a : ℂ) / C))) := tendsto_const_nhds.div hτ_lim hτ0_ne
    have hv : -π * I * z ^ 2 / ((a : ℂ) / C) = -(π * I * (B : ℂ) ^ 2 / ((a : ℂ) * C)) := by
      simp only [z]; field_simp
    simpa only [Function.comp_def, hv] using continuous_exp.continuousAt.tendsto.comp h1
  have hε_lim : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hlin (c : ℂ) : Tendsto (fun ε : ℝ ↦ I * (ε : ℂ) * c / (a * τ ε)) (𝓝[>] 0) (𝓝 0) := by
    convert (((tendsto_const_nhds (x := I)).mul hε_lim).mul (tendsto_const_nhds (x := c))).div
      ((tendsto_const_nhds (x := (a : ℂ))).mul hτ_lim) (mul_ne_zero haC hτ0_ne) using 2; simp
  have hsum_lim : Tendsto (fun ε : ℝ ↦ ∑ m ∈ range a, term m ε) (𝓝[>] 0)
      (𝓝 ((1 / (C : ℂ)) * ∑ m ∈ range a,
        exp (π * I * ((-(C : ℤ) * (m : ℤ) ^ 2 + 2 * B * (m : ℤ) : ℤ) : ℂ) / a))) := by
    rw [mul_sum]; refine tendsto_sum_range a term _ fun m _ ↦ ?_
    have he1 : Tendsto (fun ε : ℝ ↦ exp (π * I * (m : ℂ) ^ 2 * (I * ε * C / (a * τ ε)) -
        2 * π * I * (m : ℂ) * (I * ε * B / (a * τ ε)))) (𝓝[>] 0) (𝓝 1) := by
      simpa [Function.comp_def] using continuous_exp.continuousAt.tendsto.comp
        (((tendsto_const_nhds (x := π * I * (m : ℂ) ^ 2)).mul (hlin C)).sub
          ((tendsto_const_nhds (x := 2 * π * I * (m : ℂ))).mul (hlin B)))
    have hsq : Tendsto (fun ε : ℝ ↦ 1 / (((a : ℂ) * C / τ ε) ^ (1 / 2 : ℂ)))
        (𝓝[>] 0) (𝓝 (1 / (C : ℂ))) := by
      have hq : Tendsto (fun ε : ℝ ↦ (a : ℂ) * C / τ ε) (𝓝[>] 0) (𝓝 (((C : ℝ) ^ 2 : ℝ) : ℂ)) := by
        convert tendsto_const_nhds.div hτ_lim hτ0_ne using 2; push_cast; field_simp
      have hcp := (continuousAt_cpow_const (b := (1 / 2 : ℂ))
        (Or.inl (by rw [Complex.ofReal_re]; positivity))).tendsto.comp hq
      rw [show ((((C : ℝ) ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) = (C : ℂ) by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow (by positivity),
          ← Real.sqrt_eq_rpow, Real.sqrt_sq hCR.le]; push_cast; rfl] at hcp
      exact tendsto_const_nhds.div hcp hCC
    have he2 : Tendsto (fun ε : ℝ ↦ exp (π * ε * ((m : ℂ) * C - B) ^ 2 / (a * C * τ ε)))
        (𝓝[>] 0) (𝓝 1) := by
      have harg := (((tendsto_const_nhds (x := (π : ℂ))).mul hε_lim).mul
        (tendsto_const_nhds (x := ((m : ℂ) * C - B) ^ 2))).div
        ((tendsto_const_nhds (x := (a : ℂ) * C)).mul hτ_lim)
        (mul_ne_zero (mul_ne_zero haC hCC) hτ0_ne)
      change Tendsto (fun ε : ℝ ↦ π * ε * ((m : ℂ) * C - B) ^ 2 / (a * C * τ ε)) _ _ at harg
      simpa [Function.comp_def] using continuous_exp.continuousAt.tendsto.comp harg
    have hth := tendsto_jacobiTheta₂_of_im_zero (x := ((m : ℝ) * C - B) / (a * C))
      (a := -(1 / ((a : ℝ) * C))) (K := (C : ℝ) ^ 2) (by positivity)
    convert (((tendsto_const_nhds.mul he1).mul hsq).mul he2).mul hth using 2; ring
  convert (hfac1.mul hfac2).mul hsum_lim using 2; ring

private lemma sum_quad_exp_landsberg_schaar {a r c : ℕ} (ha : 0 < a) (hr : 0 < r) (hc : 0 < c)
    (B : ℤ) :
    ∑ m ∈ range (2 * r * c), exp (π * I * (((a : ℤ) * (m : ℤ) ^ 2 + 2 * B * (m : ℤ) : ℤ) : ℂ) /
      (2 * (r : ℂ) * c)) = (Real.sqrt ((2 * (r : ℝ) * c) / a) : ℂ) * exp (π * I / 4) *
      exp (-(π * I * (B : ℂ) ^ 2 / (2 * (a : ℂ) * r * c))) * ∑ n ∈ range a,
      exp (π * I * ((-(2 * (r : ℤ) * c) * (n : ℤ) ^ 2 - 2 * B * (n : ℤ) : ℤ) : ℂ) / a) := by
  set C0 : ℕ := r * c; set C : ℕ := 2 * C0; have hC0 : 0 < C0 := by positivity
  have hCeq : C = 2 * r * c := by simp only [C, C0]; ring
  have hCC : (C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have haC : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have heq := tendsto_nhds_unique (ls_limit1 (a := a) hC0 B) (ls_limit2 ha hC0 B)
  change (1 / (C : ℂ)) * _ = (1 / (C : ℂ)) * _ * _ * _ * _ at heq
  have heq' : ∑ m ∈ range C, exp (π * I * (((a : ℤ) * (m : ℤ) ^ 2 + 2 * B * (m : ℤ) : ℤ) : ℂ) / C) =
      (Real.sqrt ((C : ℝ) / a) : ℂ) * exp (π * I / 4) *
        exp (-(π * I * (B : ℂ) ^ 2 / ((a : ℂ) * C))) *
        ∑ m ∈ range a, exp (π * I * ((-(C : ℤ) * (m : ℤ) ^ 2 + 2 * B * (m : ℤ) : ℤ) : ℂ) / a) := by
    have hc1 : (C : ℂ) * (1 / (C : ℂ)) = 1 := by field_simp
    simpa only [← mul_assoc, hc1, one_mul] using congr_arg ((C : ℂ) * ·) heq
  have hflip : ∑ m ∈ range a, exp (π * I * ((-(C : ℤ) * (m : ℤ) ^ 2 + 2 * B * (m : ℤ) : ℤ) : ℂ) /
      a) = ∑ n ∈ range a, exp (π * I * ((-(C : ℤ) * (n : ℤ) ^ 2 - 2 * B * (n : ℤ) : ℤ) : ℂ) /
      a) := by
    refine sum_bij (fun m _ ↦ if m = 0 then 0 else a - m)
      (fun m hm ↦ mem_range.mpr (by rw [mem_range] at hm; split_ifs <;> omega))
      (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [mem_range] at hm₁ hm₂; split_ifs at h <;> omega) (fun n hn ↦
        ⟨if n = 0 then 0 else a - n, mem_range.mpr (by rw [mem_range] at hn; split_ifs <;> omega),
          by rw [mem_range] at hn; split_ifs <;> omega⟩) fun m hm ↦ ?_
    rw [mem_range] at hm; split_ifs with hm0
    · subst hm0; simp
    · have hcast : ((a - m : ℕ) : ℂ) = (a : ℂ) - m := by rw [Nat.cast_sub (by omega)]
      have hC0C : (C : ℂ) = 2 * (C0 : ℂ) := by push_cast [C]; rfl
      rw [show π * I * ((-(C : ℤ) * (m : ℤ) ^ 2 + 2 * B * (m : ℤ) : ℤ) : ℂ) / a = π * I *
          ((-(C : ℤ) * ((a - m : ℕ) : ℤ) ^ 2 - 2 * B * ((a - m : ℕ) : ℤ) : ℤ) : ℂ) / a +
          2 * π * I * (((C0 : ℤ) * a - C * m + B : ℤ) : ℂ) by
        push_cast; rw [hcast]; field_simp; rw [hC0C]; ring, exp_add_two_pi_I_mul_int]
  rw [hflip] at heq'; rw [← hCeq]; convert heq' using 1
  · exact sum_congr rfl fun m _ ↦ by congr 1; rw [hCeq]; push_cast; ring
  · refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (by congr 1; rw [hCeq]; push_cast; rfl) rfl)
      (by congr 1; rw [hCeq]; push_cast; ring))
      (sum_congr rfl fun n _ ↦ by congr 1; rw [hCeq]; push_cast; ring)

/-! ### Part 1: Modular `S`/`T` Unitarity, Jeffrey Action, and Projective `SL_2(ℤ)` Relations -/
/-- Symmetry of the `SU(2)_k` modular $S$-matrix: $S^{\mathsf{T}} = S$. -/
theorem su2SMatrix_transpose (r : ℕ) : (su2SMatrix r)ᵀ = su2SMatrix r := by
  ext a b; simp only [Matrix.transpose_apply, su2SMatrix_apply]; congr 3; ring

/-- Hermiticity of the `SU(2)_k` modular $S$-matrix: $S^* = S$. -/
theorem su2SMatrix_conjTranspose (r : ℕ) : (su2SMatrix r)ᴴ = su2SMatrix r := by
  ext a b; simp only [Matrix.conjTranspose_apply, su2SMatrix_apply, star_def, conj_ofReal]
  congr 3; ring

/-- Involutivity of the `SU(2)_k` modular $S$-matrix: $S^2 = I$. -/
theorem su2SMatrix_mul_self {r : ℕ} (hr : 3 ≤ r) : su2SMatrix r * su2SMatrix r = 1 := by
  ext a c; have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Matrix.mul_apply, Matrix.one_apply]; simp only [su2SMatrix_apply]
  set A : ℕ := a.val + 1; set C : ℕ := c.val + 1
  let f : ℕ → ℂ := fun m ↦ ((Real.sin (π * ((A : ℤ) * (m : ℤ) : ℤ) / r) : ℝ) : ℂ) *
    ((Real.sin (π * ((C : ℤ) * (m : ℤ) : ℤ) / r) : ℝ) : ℂ)
  have hfac : ∑ b : Fin (r - 1),
      ((Real.sqrt (2 / (r : ℝ)) * Real.sin (π * ((A : ℝ) * (b.val + 1 : ℕ)) / r) : ℝ) : ℂ) *
      ((Real.sqrt (2 / (r : ℝ)) * Real.sin (π * ((b.val + 1 : ℕ) * (C : ℝ)) / r) : ℝ) : ℂ) =
      (2 / (r : ℂ)) * ∑ b : Fin (r - 1), f (b.val + 1) := by
    rw [mul_sum]; refine sum_congr rfl fun b _ ↦ ?_
    have hsq : ((Real.sqrt (2 / (r : ℝ)) : ℝ) : ℂ) * ((Real.sqrt (2 / (r : ℝ)) : ℝ) : ℂ) =
        2 / (r : ℂ) := by rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
    have hsc : Real.sin (π * (((b.val + 1 : ℕ) : ℝ) * C) / r) =
        Real.sin (π * ((C : ℝ) * (b.val + 1 : ℕ)) / r) := by congr 2; ring
    simp only [f, ofReal_mul, Int.cast_mul, Int.cast_natCast, hsc]
    linear_combination ((Real.sin (π * ((A : ℝ) * (b.val + 1 : ℕ)) / r) : ℝ) : ℂ) *
      ((Real.sin (π * ((C : ℝ) * (b.val + 1 : ℕ)) / r) : ℝ) : ℂ) * hsq
  have hfold : ∑ b : Fin (r - 1), f (b.val + 1) = (1 / 2 : ℂ) * ∑ m ∈ range (2 * r), f m := by
    have h0 := sum_range_two_mul_mul_even_vanish (r := r) (c := 1) (by omega) f (fun q ↦ by
      simp only [f, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      rw [show π * ((A : ℝ) * ((r : ℝ) * q)) / r = (((A * q : ℕ) : ℝ) * π) by
        push_cast; field_simp, Real.sin_nat_mul_pi]; simp) fun m hm ↦ by
      rw [mul_one] at hm ⊢; simp only [f, Int.cast_mul, Int.cast_natCast]
      have hs (K : ℕ) : Real.sin (π * ((K : ℝ) * ((2 * r - m : ℕ) : ℝ)) / r) =
          -Real.sin (π * ((K : ℝ) * m) / r) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat,
          show π * ((K : ℝ) * (2 * (r : ℝ) - m)) / r = -(π * ((K : ℝ) * m) / r) +
            (K : ℝ) * (2 * π) by field_simp; ring, Real.sin_add_nat_mul_two_pi, Real.sin_neg]
      rw [hs A, hs C]; push_cast; ring
    simp only [mul_one, range_one, sum_singleton, mul_zero, zero_add] at h0; rw [h0]; ring
  let g : ℤ → ℂ := fun K ↦
    ∑ m ∈ range (2 * r), exp (2 * π * I * (K : ℂ) * (m : ℂ) / ((2 * r : ℕ) : ℂ))
  have hexpand : ∑ m ∈ range (2 * r), f m =
      (-(1 / 4 : ℂ)) * (g (A + C) - g (A - C) - g (-A + C) + g (-A - C)) := by
    simp only [g, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]; refine sum_congr rfl fun m _ ↦ ?_
    simp only [f]; rw [sin_pi_mul_div_eq r ((A : ℤ) * m), sin_pi_mul_div_eq r ((C : ℤ) * m)]
    set u : ℂ := π * I * (((A : ℤ) * m : ℤ) : ℂ) / r
    set v : ℂ := π * I * (((C : ℤ) * m : ℤ) : ℂ) / r
    have he (s₁ s₂ : ℤ) : exp (2 * π * I * ((s₁ * A + s₂ * C : ℤ) : ℂ) * m /
        ((2 * r : ℕ) : ℂ)) = exp (s₁ * u) * exp (s₂ * v) := by
      rw [← exp_add]; congr 1; simp only [u, v]; push_cast; field_simp
    have h1 := he 1 1; have h2 := he 1 (-1); have h3 := he (-1) 1; have h4 := he (-1) (-1)
    simp only [Int.cast_one, one_mul, Int.cast_neg, neg_one_mul] at h1 h2 h3 h4
    rw [sub_eq_add_neg (A : ℤ) C, sub_eq_add_neg (-(A : ℤ)) C, h1, h2, h3, h4]
    change (exp u - exp (-u)) / (2 * I) * ((exp v - exp (-v)) / (2 * I)) = _
    field_simp [I_ne_zero]; ring_nf; rw [I_sq]; ring
  rw [hfac, hfold, hexpand]
  have hg0 (K : ℤ) (hK1 : -(2 * (r : ℤ)) < K) (hK2 : K < 2 * r) (hK0 : K ≠ 0) : g K = 0 :=
    geom_sum_exp_div_eq_zero (by omega) fun ⟨q, hq⟩ ↦ by
      have : (2 * r : ℤ) * q = K := by push_cast at hq; linarith
      rcases lt_trichotomy q 0 with _ | rfl | _ <;> first | omega | nlinarith
  rw [hg0 ((A : ℤ) + C) (by omega) (by omega) (by omega),
    hg0 (-(A : ℤ) - C) (by omega) (by omega) (by omega)]
  by_cases hac : a = c
  · subst hac; have h0 : g ((A : ℤ) - A) = (2 * r : ℂ) := by simp [g]
    have h0' : g (-(A : ℤ) + A) = (2 * r : ℂ) := by simp [g]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), h0, h0']; field_simp; ring
  · have hAC : A ≠ C := fun h ↦ hac (Fin.ext (by omega))
    rw [hg0 ((A : ℤ) - C) (by omega) (by omega) (by omega),
      hg0 (-(A : ℤ) + C) (by omega) (by omega) (by omega),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hac)]; ring

private lemma star_su2TMatrix_diag (r : ℕ) (x : Fin (r - 1)) :
    star (exp (π * I * ((((x.val + 1 : ℕ) : ℤ) ^ 2 - 1 : ℤ) : ℂ) / (2 * (r : ℂ)))) =
      exp (-(π * I * ((((x.val + 1 : ℕ) : ℤ) ^ 2 - 1 : ℤ) : ℂ) / (2 * (r : ℂ)))) := by
  rw [star_def, ← exp_conj]; congr 1
  simp only [map_div₀, map_mul, map_ofNat, conj_ofReal, conj_I, map_intCast, map_natCast]; ring

/-- Right unitarity of the `SU(2)_k` modular $T$-matrix: $T T^* = I$. -/
theorem su2TMatrix_mul_conjTranspose (r : ℕ) : su2TMatrix r * (su2TMatrix r)ᴴ = 1 := by
  ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [su2TMatrix_apply, Matrix.conjTranspose_apply, ite_mul, zero_mul, sum_ite_eq,
    mem_univ, ↓reduceIte]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte, star_su2TMatrix_diag, ← exp_add, add_neg_cancel, exp_zero]
  · simp [hab, Ne.symm hab]

/-- Left unitarity of the `SU(2)_k` modular $T$-matrix: $T^* T = I$. -/
theorem su2TMatrix_conjTranspose_mul (r : ℕ) : (su2TMatrix r)ᴴ * su2TMatrix r = 1 := by
  ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [su2TMatrix_apply, Matrix.conjTranspose_apply, mul_ite, mul_zero, sum_ite_eq',
    mem_univ, ↓reduceIte]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte, star_su2TMatrix_diag, ← exp_add, neg_add_cancel, exp_zero]
  · simp [hab, Ne.symm hab]

private lemma su2SMatrix_eq_I_smul_jeffrey {r : ℕ} (hr : 3 ≤ r) :
    su2SMatrix r = exp (π * I / 2) • jeffreySL2Matrix r 0 1 0 := by
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext j k; rw [su2SMatrix_apply, Matrix.smul_apply, smul_eq_mul, jeffreySL2Matrix_eq_jExp]
  simp only [Int.toNat_one, range_one, sum_singleton, CharP.cast_eq_zero, mul_zero, zero_add,
    Int.cast_one, mul_one, jExp, zero_mul, add_zero]
  rw [show π * I / 2 = π / 2 * I by ring, exp_pi_div_two_mul_I, ofReal_mul,
    show (((j.val + 1 : ℕ) : ℝ) * ((k.val + 1 : ℕ) : ℝ)) =
      ((((j.val + 1 : ℕ) : ℤ) * ((k.val + 1 : ℕ) : ℤ) : ℤ) : ℝ) by push_cast; rfl,
    sin_pi_mul_div_eq r (((j.val + 1 : ℕ) : ℤ) * ((k.val + 1 : ℕ) : ℤ))]
  have hsqrt : (Real.sqrt (2 / (r : ℝ)) : ℂ) = 2 / (Real.sqrt (2 * (r : ℝ)) : ℂ) := by
    have hR : Real.sqrt (2 / (r : ℝ)) = 2 / Real.sqrt (2 * (r : ℝ)) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
      have hs2 : Real.sqrt 2 ≠ 0 := by positivity
      have hsr : Real.sqrt (r : ℝ) ≠ 0 := by positivity
      field_simp; linarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    exact_mod_cast hR
  set P : ℤ := ((j.val + 1 : ℕ) : ℤ) * ((k.val + 1 : ℕ) : ℤ)
  have hP1 : π * I * ((2 * (-1) * ((j.val + 1 : ℕ) : ℤ) * ((k.val + 1 : ℕ) : ℤ) : ℤ) : ℂ) /
      (2 * r) = -(π * I * (P : ℂ) / r) := by simp only [P]; push_cast; field_simp
  have hP2 : π * I * ((2 * ((j.val + 1 : ℕ) : ℤ) * ((k.val + 1 : ℕ) : ℤ) : ℤ) : ℂ) /
      (2 * r) = π * I * (P : ℂ) / r := by simp only [P]; push_cast; field_simp
  rw [hP1, hP2, hsqrt]
  have hsne : (Real.sqrt (2 * (r : ℝ)) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [I_ne_zero]; ring_nf; rw [I_sq]; ring

private lemma su2TMatrix_mul_jeffrey {r : ℕ} (hr : 3 ≤ r) (a c d : ℤ) (hc : 0 < c) :
    su2TMatrix r * jeffreySL2Matrix r a c d =
      exp (-(π * I / (2 * (r : ℂ)))) • jeffreySL2Matrix r (a + c) c d := by
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcC : (c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc.ne'
  ext j k; rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [su2TMatrix_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte,
    jeffreySL2Matrix_eq_jExp]
  conv_lhs => rw [mul_left_comm, mul_sum]
  conv_rhs => rw [mul_left_comm, mul_sum]
  refine congrArg ((1 / (Real.sqrt (2 * (r : ℝ) * (c : ℝ)) : ℂ)) * ·) (sum_congr rfl fun n _ ↦ ?_)
  set J : ℤ := ((j.val + 1 : ℕ) : ℤ); set K : ℤ := ((k.val + 1 : ℕ) : ℤ)
  have hshift (s : ℤ) :
      exp (π * I * ((J ^ 2 - 1 : ℤ) : ℂ) / (2 * r)) * jExp r a c d (2 * (r : ℤ) * n + J) K s =
      exp (-(π * I / (2 * r))) * jExp r (a + c) c d (2 * (r : ℤ) * n + J) K s := by
    simp only [jExp, ← exp_add]
    rw [show -(π * I / (2 * (r : ℂ))) + π * I * (((a + c) * (2 * (r : ℤ) * n + J) ^ 2 +
          2 * s * (2 * (r : ℤ) * n + J) * K + d * K ^ 2 : ℤ) : ℂ) / (2 * r * c) =
        (π * I * ((J ^ 2 - 1 : ℤ) : ℂ) / (2 * r) + π * I * ((a * (2 * (r : ℤ) * n + J) ^ 2 +
          2 * s * (2 * (r : ℤ) * n + J) * K + d * K ^ 2 : ℤ) : ℂ) / (2 * r * c)) +
        2 * π * I * (((r : ℤ) * (n : ℤ) ^ 2 + n * J : ℤ) : ℂ) by push_cast; field_simp; ring,
      exp_add_two_pi_I_mul_int]
  rw [mul_sub, mul_sub, hshift (-1), hshift 1]

private lemma su2TMatrix_pow_mul_jeffrey {r : ℕ} (hr : 3 ≤ r) (m : ℕ) (a c d : ℤ) (hc : 0 < c) :
    su2TMatrix r ^ m * jeffreySL2Matrix r a c d =
      exp (-(π * I * (m : ℂ) / (2 * (r : ℂ)))) • jeffreySL2Matrix r (a + (m : ℤ) * c) c d := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Matrix.mul_assoc, ih a, Matrix.mul_smul, su2TMatrix_mul_jeffrey hr _ c d hc,
      smul_smul, ← exp_add]; congr 1 <;> (congr 1; push_cast; ring)

private lemma su2SMatrix_mul_jeffrey {r : ℕ} (hr : 3 ≤ r) {a b c d : ℤ} (ha : 0 < a) (hc : 0 < c)
    (hdet : a * d - b * c = 1) : su2SMatrix r * jeffreySL2Matrix r a c d =
      exp (3 * π * I / 4) • jeffreySL2Matrix r (-c) a b := by
  set aN : ℕ := a.toNat; set cN : ℕ := c.toNat; have hrpos : 0 < r := by omega
  have haN_eq : (aN : ℤ) = a := Int.toNat_of_nonneg ha.le
  have hcN_eq : (cN : ℤ) = c := Int.toNat_of_nonneg hc.le
  have haN_pos : 0 < aN := (by omega); have hcN_pos : 0 < cN := by omega
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hrpos
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hrpos.ne'
  have haC : (a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha.ne'
  have hcC : (c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc.ne'
  have haNC : (aN : ℂ) = a := by exact_mod_cast haN_eq
  have hcNC : (cN : ℂ) = c := by exact_mod_cast hcN_eq
  ext l k; set L : ℤ := ((l.val + 1 : ℕ) : ℤ); set K : ℤ := ((k.val + 1 : ℕ) : ℤ)
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [su2SMatrix_apply, jeffreySL2Matrix_eq_jExp]
  have hpre : ((Real.sqrt (2 / (r : ℝ)) : ℝ) : ℂ) * (1 / (Real.sqrt (2 * (r : ℝ) * c) : ℂ)) =
      1 / ((r : ℂ) * (Real.sqrt (c : ℝ) : ℂ)) := by
    have hR : Real.sqrt (2 / (r : ℝ)) * (1 / Real.sqrt (2 * (r : ℝ) * c)) =
        1 / ((r : ℝ) * Real.sqrt (c : ℝ)) := by
      have hcR : (0 : ℝ) < c := Int.cast_pos.mpr hc
      rw [Real.sqrt_div (by positivity)]; repeat rw [Real.sqrt_mul (by positivity)]
      have ⟨hs2, hsr, hsc⟩ : Real.sqrt 2 ≠ 0 ∧ Real.sqrt (r : ℝ) ≠ 0 ∧ Real.sqrt (c : ℝ) ≠ 0 :=
        ⟨by positivity, by positivity, by positivity⟩
      field_simp; linarith [Real.sq_sqrt hrR.le]
    exact_mod_cast hR
  let F : ℕ → ℂ := fun m ↦
    ((Real.sin (π * ((L : ℝ) * m) / r) : ℝ) : ℂ) * (jExp r a c d m K (-1) - jExp r a c d m K 1)
  have hlhs_fold : ∑ j : Fin (r - 1), ((Real.sqrt (2 / (r : ℝ)) * Real.sin (π * ((l.val + 1 : ℕ) *
        (j.val + 1 : ℕ) : ℝ) / r) : ℝ) : ℂ) * ((1 / (Real.sqrt (2 * (r : ℝ) * c) : ℂ)) *
        ∑ n ∈ range cN, (jExp r a c d (2 * (r : ℤ) * n + ((j.val + 1 : ℕ) : ℤ)) K (-1) -
          jExp r a c d (2 * (r : ℤ) * n + ((j.val + 1 : ℕ) : ℤ)) K 1)) = (1 / ((r : ℂ) *
        (Real.sqrt (c : ℝ) : ℂ))) * ∑ j : Fin (r - 1), ∑ n ∈ range cN, F (2 * r * n + (j.val + 1))
      := by
    rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
    rw [ofReal_mul, ← mul_assoc, mul_right_comm _ ((Real.sin _ : ℝ) : ℂ), hpre, mul_assoc, mul_sum]
    refine congrArg _ (sum_congr rfl fun n _ ↦ ?_)
    simp only [F, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [show Real.sin (π * ((L : ℝ) * (2 * (r : ℝ) * n + ((j.val : ℝ) + 1))) / r) = Real.sin
      (π * (((l.val : ℝ) + 1) * ((j.val : ℝ) + 1)) / r) by rw [show π * ((L : ℝ) * (2 * (r : ℝ) *
      n + ((j.val : ℝ) + 1))) / r = π * (((l.val : ℝ) + 1) * ((j.val : ℝ) + 1)) / r + (((l.val +
      1) * n : ℕ) : ℝ) * (2 * π) by simp only [L]; push_cast; field_simp [hrR.ne']; ring,
      Real.sin_add_nat_mul_two_pi]]
  change ∑ j : Fin (r - 1), _ = _; rw [show c.toNat = cN from rfl, hlhs_fold]
  have hF0 (q : ℕ) : F (r * q) = 0 := by
    simp only [F, Nat.cast_mul]; rw [show π * ((L : ℝ) * ((r : ℝ) * q)) / r =
      (((l.val + 1) * q : ℕ) : ℝ) * π by simp only [L]; push_cast; field_simp [hrR.ne'],
      Real.sin_nat_mul_pi]; simp
  have hFsym (m : ℕ) (hm : m < 2 * r * cN) : F (2 * r * cN - m) = F m := by
    simp only [F]
    have hsn : Real.sin (π * ((L : ℝ) * ((2 * r * cN - m : ℕ) : ℝ)) / r) =
        -Real.sin (π * ((L : ℝ) * m) / r) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, show π * ((L : ℝ) *
        (2 * (r : ℝ) * cN - m)) / r = -(π * ((L : ℝ) * m) / r) + (((l.val + 1) * cN : ℕ) : ℝ) *
        (2 * π) by simp only [L]; push_cast; field_simp [hrR.ne']; ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_neg]
    have hef (s : ℤ) : jExp r a c d ((2 * r * cN - m : ℕ) : ℤ) K s = jExp r a c d m K (-s) := by
      simp only [jExp]
      have hcast : ((2 * r * cN - m : ℕ) : ℂ) = 2 * (r : ℂ) * c - m := by
        rw [Nat.cast_sub (by omega)]; push_cast; rw [hcNC]
      rw [show π * I * ((a * ((2 * r * cN - m : ℕ) : ℤ) ^ 2 + 2 * s * ((2 * r * cN - m : ℕ) : ℤ) *
        K + d * K ^ 2 : ℤ) : ℂ) / (2 * r * c) = π * I * ((a * (m : ℤ) ^ 2 + 2 * (-s) * m * K +
        d * K ^ 2 : ℤ) : ℂ) / (2 * r * c) + 2 * π * I * ((a * (r : ℤ) * c - a * m + s * K : ℤ) :
        ℂ) by push_cast; rw [hcast]; field_simp; ring, exp_add_two_pi_I_mul_int]
    rw [hsn, hef (-1), hef 1, neg_neg]; push_cast; ring
  have hhalf : ∑ j : Fin (r - 1), ∑ n ∈ range cN, F (2 * r * n + (j.val + 1)) =
      (1 / 2 : ℂ) * ∑ m ∈ range (2 * r * cN), F m := by
    rw [sum_range_two_mul_mul_even_vanish (by omega : 1 ≤ r) F hF0 hFsym]; ring
  rw [hhalf]
  let G : ℤ → ℤ → ℂ := fun ε₁ ε₂ ↦ ∑ m ∈ range (2 * r * cN),
    exp (π * I * ((a * (m : ℤ) ^ 2 + 2 * (ε₁ * c * L + ε₂ * K) * m : ℤ) : ℂ) / (2 * r * c))
  have hLS (ε₁ ε₂ : ℤ) (hε₂ : ε₂ ^ 2 = 1) : exp (π * I * ((d * K ^ 2 : ℤ) : ℂ) / (2 * r * c)) *
      G ε₁ ε₂ = (Real.sqrt ((2 * (r : ℝ) * c) / a) : ℂ) * exp (π * I / 4) *
      ∑ n ∈ range aN, jExp r (-c) a b (2 * (r : ℤ) * n + ε₁ * L) K (-ε₂) := by
    have hls := sum_quad_exp_landsberg_schaar haN_pos hrpos hcN_pos (ε₁ * c * L + ε₂ * K)
    rw [show G ε₁ ε₂ = ∑ m ∈ range (2 * r * cN), exp (π * I * (((aN : ℤ) * (m : ℤ) ^ 2 + 2 *
        (ε₁ * c * L + ε₂ * K) * m : ℤ) : ℂ) / (2 * r * cN)) by simp only [G, haN_eq, hcNC], hls,
      show ((2 * (r : ℝ) * cN) / aN) = (2 * (r : ℝ) * c) / a by
        rw [show (cN : ℝ) = c by exact_mod_cast hcN_eq, show (aN : ℝ) = a by exact_mod_cast haN_eq]]
    set eD := exp (π * I * ((d * K ^ 2 : ℤ) : ℂ) / (2 * r * c))
    set eB := exp (-(π * I * ((ε₁ * c * L + ε₂ * K : ℤ) : ℂ) ^ 2 / (2 * aN * r * cN)))
    rw [show eD * ((Real.sqrt ((2 * (r : ℝ) * c) / a) : ℂ) * exp (π * I / 4) * eB *
          ∑ n ∈ range aN, _) = (Real.sqrt ((2 * (r : ℝ) * c) / a) : ℂ) * exp (π * I / 4) *
        ∑ n ∈ range aN, eD * eB * _ by rw [← mul_sum]; ring]
    refine congrArg _ (sum_congr rfl fun n _ ↦ ?_); simp only [eD, eB, jExp, ← exp_add]; congr 1
    have had : (a : ℂ) * d = 1 + b * c := by exact_mod_cast (by linarith : a * d = 1 + b * c)
    have hε₂C : (ε₂ : ℂ) ^ 2 = 1 := by exact_mod_cast hε₂
    push_cast; rw [haNC, hcNC]; field_simp; linear_combination (K : ℂ) ^ 2 * (had - hε₂C)
  have hF_exp : ∑ m ∈ range (2 * r * cN), F m = (1 / (2 * I)) * exp (π * I * ((d * K ^ 2 : ℤ) : ℂ) /
      (2 * r * c)) * (G 1 (-1) - G 1 1 - G (-1) (-1) + G (-1) 1) := by
    simp only [G, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]; refine sum_congr rfl fun m _ ↦ ?_
    simp only [F]; rw [show ((Real.sin (π * ((L : ℝ) * m) / r) : ℝ) : ℂ) =
        (exp (π * I * ((L : ℂ) * m) / r) - exp (-(π * I * ((L : ℂ) * m) / r))) / (2 * I) by
      simpa [Int.cast_mul, Int.cast_natCast] using sin_pi_mul_div_eq r (L * m)]
    have hj (ε₁ ε₂ : ℤ) : exp (π * I * ((d * K ^ 2 : ℤ) : ℂ) / (2 * r * c)) *
        exp (π * I * ((a * (m : ℤ) ^ 2 + 2 * (ε₁ * c * L + ε₂ * K) * m : ℤ) : ℂ) / (2 * r * c)) =
        exp (ε₁ * (π * I * ((L : ℂ) * m) / r)) * jExp r a c d m K ε₂ := by
      simp only [jExp, ← exp_add]; congr 1; push_cast; field_simp; ring
    have h1 := hj 1 (-1); have h2 := hj 1 1; have h3 := hj (-1) (-1); have h4 := hj (-1) 1
    simp only [Int.cast_one, one_mul, Int.cast_neg, neg_one_mul] at h1 h2 h3 h4 ⊢
    linear_combination -(1 / (2 * I)) * (h1 - h2 - h3 + h4)
  rw [hF_exp, mul_assoc (1 / (2 * I)), mul_add, mul_sub, mul_sub, hLS 1 (-1) (by norm_num),
    hLS 1 1 (by norm_num), hLS (-1) (-1) (by norm_num), hLS (-1) 1 (by norm_num)]
  have hE_flip (s : ℤ) : ∑ n ∈ range aN, jExp r (-c) a b (2 * (r : ℤ) * n + (-1) * L) K s =
      ∑ n ∈ range aN, jExp r (-c) a b (2 * (r : ℤ) * n + 1 * L) K (-s) := by
    refine sum_bij (s := range aN) (t := range aN) (fun n _ ↦ if n = 0 then 0 else aN - n)
      (fun n hn ↦ mem_range.mpr (by rw [mem_range] at hn; split_ifs <;> omega))
      (fun n₁ hn₁ n₂ hn₂ h ↦ by rw [mem_range] at hn₁ hn₂; split_ifs at h <;> omega)
      (fun n hn ↦ ⟨if n = 0 then 0 else aN - n,
        mem_range.mpr (by rw [mem_range] at hn; split_ifs <;> omega),
        by rw [mem_range] at hn; split_ifs <;> omega⟩) fun n hn ↦ ?_
    rw [mem_range] at hn; simp only [jExp]; split_ifs with hn0
    · subst hn0; congr 1; push_cast; ring
    · have hcast : ((aN - n : ℕ) : ℂ) = (a : ℂ) - n := by rw [Nat.cast_sub (by omega), haNC]
      rw [show π * I * ((-c * (2 * (r : ℤ) * n + (-1) * L) ^ 2 + 2 * s * (2 * (r : ℤ) * n +
          (-1) * L) * K + b * K ^ 2 : ℤ) : ℂ) / (2 * r * a) = π * I * ((-c * (2 * (r : ℤ) *
          ((aN - n : ℕ) : ℤ) + 1 * L) ^ 2 + 2 * (-s) * (2 * (r : ℤ) * ((aN - n : ℕ) : ℤ) + 1 * L) *
          K + b * K ^ 2 : ℤ) : ℂ) / (2 * r * a) + 2 * π * I * ((c * (r : ℤ) * a - 2 * c * r * n +
          c * L + s * K : ℤ) : ℂ) by push_cast; rw [hcast]; field_simp; ring,
        exp_add_two_pi_I_mul_int]
  rw [neg_neg, hE_flip 1, hE_flip (-1), neg_neg]
  have hsqrt : ((Real.sqrt ((2 * (r : ℝ) * c) / a) : ℝ) : ℂ) / (2 * (r : ℂ) * Real.sqrt (c : ℝ)) =
      1 / (Real.sqrt (2 * (r : ℝ) * a) : ℂ) := by
    have hR : Real.sqrt ((2 * (r : ℝ) * c) / a) / (2 * (r : ℝ) * Real.sqrt (c : ℝ)) =
        1 / Real.sqrt (2 * (r : ℝ) * a) := by
      have haR : (0 : ℝ) < a := Int.cast_pos.mpr ha; have hcR : (0 : ℝ) < c := Int.cast_pos.mpr hc
      rw [Real.sqrt_div (by positivity)]; repeat rw [Real.sqrt_mul (by positivity)]
      have ⟨hs2, hsr, hsa, hsc⟩ : Real.sqrt 2 ≠ 0 ∧ Real.sqrt (r : ℝ) ≠ 0 ∧ Real.sqrt (a : ℝ) ≠ 0 ∧
          Real.sqrt (c : ℝ) ≠ 0 := ⟨by positivity, by positivity, by positivity, by positivity⟩
      field_simp; nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
        Real.mul_self_sqrt hrR.le]
    exact_mod_cast hR
  have hphase : -(1 / I) * exp (π * I / 4) = exp (3 * π * I / 4) := by
    rw [show -(1 / I) = exp (π / 2 * I) by
      rw [exp_pi_div_two_mul_I]; field_simp [I_ne_zero]; rw [I_sq], ← exp_add]; congr 1; ring
  have hsc_ne : (Real.sqrt (c : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Int.cast_pos.mpr hc)).ne'
  calc _ = (-(1 / I) * exp (π * I / 4)) * (((Real.sqrt ((2 * (r : ℝ) * c) / a) : ℝ) : ℂ) /
          (2 * (r : ℂ) * Real.sqrt (c : ℝ))) * ((∑ n ∈ range aN, jExp r (-c) a b
          (2 * (r : ℤ) * n + 1 * L) K (-1)) - (∑ n ∈ range aN, jExp r (-c) a b
          (2 * (r : ℤ) * n + 1 * L) K 1)) := by field_simp [I_ne_zero]; ring
    _ = _ := by rw [hphase, hsqrt, ← sum_sub_distrib, mul_assoc]; simp only [one_mul, L, K, aN]

/-- Projective $\mathrm{SL}_2(\mathbb{Z})$ relation $(S T)^3 = e^{3\pi i (r - 2)/(4r)} I$
for `SU(2)_k`. -/
theorem su2SMatrix_mul_su2TMatrix_cube {r : ℕ} (hr : 3 ≤ r) :
    (su2SMatrix r * su2TMatrix r) ^ 3 = exp (3 * π * I * ((r : ℂ) - 2) / (4 * (r : ℂ))) • 1 := by
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS2 := su2SMatrix_mul_self hr; have hTT := su2TMatrix_conjTranspose_mul r
  set U := (su2TMatrix r)ᴴ * su2SMatrix r * (su2TMatrix r)ᴴ
  have hJ_neg : jeffreySL2Matrix r (-1) 1 (-1) = (-I * exp (-(π * I / r))) • U := by
    ext j k; rw [jeffreySL2Matrix_eq_jExp, Matrix.smul_apply, smul_eq_mul]
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, su2TMatrix_apply, apply_ite star,
      star_zero, ite_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, sum_ite_eq', mem_univ,
      ↓reduceIte, star_su2TMatrix_diag, Int.toNat_one, range_one, sum_singleton,
      CharP.cast_eq_zero, mul_zero, zero_add, Int.cast_one, mul_one]
    have hS0 := congr_fun (congr_fun (su2SMatrix_eq_I_smul_jeffrey hr) j) k
    rw [Matrix.smul_apply, smul_eq_mul, jeffreySL2Matrix_eq_jExp, show π * I / 2 = π / 2 * I by
      ring, exp_pi_div_two_mul_I] at hS0
    simp only [Int.toNat_one, range_one, sum_singleton, CharP.cast_eq_zero, mul_zero, zero_add,
      Int.cast_one, mul_one] at hS0
    rw [hS0]; set J : ℤ := ((j.val + 1 : ℕ) : ℤ); set K : ℤ := ((k.val + 1 : ℕ) : ℤ)
    have hfac (s : ℤ) : jExp r (-1) 1 (-1) J K s = exp (-(π * I / r)) * exp (-(π * I *
        ((J ^ 2 - 1 : ℤ) : ℂ) / (2 * r))) * exp (-(π * I * ((K ^ 2 - 1 : ℤ) : ℂ) / (2 * r))) *
        jExp r 0 1 0 J K s := by simp only [jExp, ← exp_add]; congr 1; push_cast; field_simp; ring
    rw [hfac (-1), hfac 1]; ring_nf; rw [I_sq]; ring
  have hSTS : su2SMatrix r * su2TMatrix r * su2SMatrix r =
      exp (3 * π * I * ((r : ℂ) - 2) / (4 * r)) • U := by
    calc su2SMatrix r * su2TMatrix r * su2SMatrix r
          = exp (π * I / 2) • (su2SMatrix r * (su2TMatrix r * jeffreySL2Matrix r 0 1 0)) := by
            conv_lhs => arg 2; rw [su2SMatrix_eq_I_smul_jeffrey hr]
            rw [Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_smul]
      _ = (exp (π * I / 2) * exp (-(π * I / (2 * r))) * exp (3 * π * I / 4) *
            (-I * exp (-(π * I / r)))) • U := by
            rw [su2TMatrix_mul_jeffrey hr 0 1 0 one_pos, zero_add, Matrix.mul_smul, smul_smul,
              su2SMatrix_mul_jeffrey hr (a := 1) (b := -1) (c := 1) (d := 0) one_pos one_pos
                (by norm_num), smul_smul, hJ_neg, smul_smul]
      _ = _ := by
            congr 1; rw [show π * I / 2 = π / 2 * I by ring, exp_pi_div_two_mul_I]
            have hI : I * (-I) = 1 := by linear_combination -I_sq
            rw [show I * exp (-(π * I / (2 * r))) * exp (3 * π * I / 4) * (-I * exp (-(π * I / r)))
              = (I * (-I)) * (exp (-(π * I / (2 * r))) * exp (3 * π * I / 4) *
              exp (-(π * I / r))) by ring, hI, one_mul, ← exp_add, ← exp_add]
            congr 1; field_simp; ring
  set c : ℂ := exp (3 * π * I * ((r : ℂ) - 2) / (4 * r))
  calc (su2SMatrix r * su2TMatrix r) ^ 3
        = (su2SMatrix r * su2TMatrix r * su2SMatrix r) *
          (su2TMatrix r * su2SMatrix r * su2TMatrix r) := by
          simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
    _ = c • ((su2TMatrix r)ᴴ * (su2SMatrix r * (((su2TMatrix r)ᴴ * su2TMatrix r) * su2SMatrix r)) *
          su2TMatrix r) := by rw [hSTS, Matrix.smul_mul]; simp only [U, Matrix.mul_assoc]
    _ = c • 1 := by rw [hTT, one_mul, hS2, mul_one, hTT]

/-- **Modular `S`/`T` unitarity and projective $\mathrm{SL}_2(\mathbb{Z})$ package for `SU(2)_k`**:
for every $r \ge 3$ ($k = r - 2 \ge 1$), the modular matrices $S, T$ satisfy symmetry, Hermiticity,
involutivity $S^2 = I$, unitarity $S S^* = S^* S = T T^* = T^* T = I$, and the projective
$\mathrm{SL}_2(\mathbb{Z})$ relation
$(S T)^3 = \exp(3\pi i (r - 2)/(4r))\,S^2 = \exp(3\pi i (r - 2)/(4r))\,I$. -/
theorem su2LevelK_modularSMatrix_unitarySL2Z {r : ℕ} (hr : 3 ≤ r) :
    (su2SMatrix r)ᵀ = su2SMatrix r ∧ (su2SMatrix r)ᴴ = su2SMatrix r ∧
    su2SMatrix r * su2SMatrix r = 1 ∧ su2SMatrix r * (su2SMatrix r)ᴴ = 1 ∧
    (su2SMatrix r)ᴴ * su2SMatrix r = 1 ∧ su2TMatrix r * (su2TMatrix r)ᴴ = 1 ∧
    (su2TMatrix r)ᴴ * su2TMatrix r = 1 ∧
    (su2SMatrix r * su2TMatrix r) ^ 3 =
      exp (3 * π * I * ((r : ℂ) - 2) / (4 * (r : ℂ))) • (su2SMatrix r * su2SMatrix r) ∧
    (su2SMatrix r * su2TMatrix r) ^ 3 =
      exp (3 * π * I * ((r : ℂ) - 2) / (4 * (r : ℂ))) • 1 := by
  have hS_H := su2SMatrix_conjTranspose r; have hS2 := su2SMatrix_mul_self hr
  exact ⟨su2SMatrix_transpose r, hS_H, hS2, by rwa [hS_H], by rwa [hS_H],
    su2TMatrix_mul_conjTranspose r, su2TMatrix_conjTranspose_mul r,
    by rw [hS2]; exact su2SMatrix_mul_su2TMatrix_cube hr, su2SMatrix_mul_su2TMatrix_cube hr⟩

/-! ### Part 2: Exact Verlinde Formula and Truncated Clebsch–Gordan Fusion -/
/-- Positivity of the first row of the modular $S$-matrix: for $r \ge 3$ and $m$,
$\sin(\pi (m + 1) / r) > 0$ and $S_{0, m} \ne 0$. -/
theorem su2SMatrix_zero_pos {r : ℕ} (hr : 3 ≤ r) (m : Fin (r - 1)) :
    0 < Real.sin (π * ((m.val + 1 : ℕ) : ℝ) / (r : ℝ)) ∧
    su2SMatrix r ⟨0, by omega⟩ m ≠ 0 := by
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hm_lt : ((m.val + 1 : ℕ) : ℝ) < r := by exact_mod_cast (by omega : m.val + 1 < r)
  have hsin : 0 < Real.sin (π * ((m.val + 1 : ℕ) : ℝ) / r) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by rw [div_lt_iff₀ hrpos]; nlinarith [Real.pi_pos])
  refine ⟨hsin, ?_⟩; rw [su2SMatrix_apply]
  exact ofReal_ne_zero.mpr (mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
    (by simpa using hsin.ne'))

/-- Symmetry of `su2Fusion` in the first two arguments: $N_{a, b}^c = N_{b, a}^c$. -/
theorem su2Fusion_comm {r : ℕ} (a b c : Fin (r - 1)) : su2Fusion r a b c = su2Fusion r b a c := by
  simp only [su2Fusion_def]; congr 1; exact propext <| by
    constructor <;> rintro ⟨h1, _⟩ <;>
      exact ⟨by convert h1 using 1; omega, by omega, by omega, by omega, by omega⟩

/-- Symmetry of `su2Fusion` in the last two arguments: $N_{a, b}^c = N_{a, c}^b$. -/
theorem su2Fusion_symm_right {r : ℕ} (a b c : Fin (r - 1)) :
    su2Fusion r a b c = su2Fusion r a c b := by
  simp only [su2Fusion_def]; congr 1; exact propext <| by
    constructor <;> rintro ⟨h1, _⟩ <;>
      exact ⟨by convert h1 using 1; omega, by omega, by omega, by omega, by omega⟩

/-- Unit law for `su2Fusion`: $N_{0, b}^c = \delta_{b, c}$. -/
theorem su2Fusion_zero_left {r : ℕ} (hr : 3 ≤ r) (b c : Fin (r - 1)) :
    su2Fusion r ⟨0, by omega⟩ b c = if b = c then 1 else 0 := by
  simp only [su2Fusion_def]; by_cases hbc : b = c
  · subst hbc; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨⟨b.val + 1, by omega⟩, by omega, by omega,
      by omega, by omega⟩)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hbc)]
    exact ite_eq_right_iff.mpr fun ⟨_, _⟩ ↦ False.elim (hbc (Fin.ext (by omega)))

/-- Exact character-product expansion (trigonometric telescoping identity) for `SU(2)_k`:
$S_{a, m} S_{b, m} / S_{0, m} = \sum_d N_{a, b}^d S_{d, m}$. -/
theorem su2SMatrix_mul_div_zero {r : ℕ} (hr : 3 ≤ r) (a b m : Fin (r - 1)) :
    su2SMatrix r a m * su2SMatrix r b m / su2SMatrix r ⟨0, by omega⟩ m =
      ∑ d : Fin (r - 1), (su2Fusion r a b d : ℂ) * su2SMatrix r d m := by
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hsinθ : 0 < Real.sin (π * ((m.val + 1 : ℕ) : ℝ) / r) := (su2SMatrix_zero_pos hr m).1
  set A : ℕ := a.val + 1; set B : ℕ := b.val + 1; set M : ℕ := m.val + 1
  set θ : ℝ := π * (M : ℝ) / r
  set cMin : ℕ := if B ≤ A then A - B + 1 else B - A + 1
  set cMax : ℕ := min (A + B - 1) (2 * r - 1 - A - B)
  have hcMin_le : cMin ≤ cMax := by simp only [cMin, cMax]; split_ifs <;> omega
  have hpar : 2 ∣ (cMax - cMin) := by
    simp only [cMin, cMax]; by_cases hAB : A + B ≤ r
    · rw [Nat.min_eq_left (by omega)]; split_ifs; exacts [⟨B - 1, by omega⟩, ⟨A - 1, by omega⟩]
    · rw [Nat.min_eq_right (by omega)]; split_ifs
      exacts [⟨r - A - 1, by omega⟩, ⟨r - B - 1, by omega⟩]
  set L : ℕ := (cMax - cMin) / 2 + 1
  have hL_eq : cMin + 2 * L = cMax + 2 := by obtain ⟨k, hk⟩ := hpar; simp only [L]; omega
  have hreal_sum : ∑ d : Fin (r - 1), (su2Fusion r a b d : ℝ) *
      Real.sin (((d.val + 1 : ℕ) : ℝ) * θ) =
      ∑ t ∈ range L, Real.sin (((cMin + 2 * t : ℕ) : ℝ) * θ) := by
    have hfilt : ∑ d : Fin (r - 1), (su2Fusion r a b d : ℝ) * Real.sin (((d.val + 1 : ℕ) : ℝ) * θ) =
        ∑ d ∈ univ.filter (fun d : Fin (r - 1) ↦ su2Fusion r a b d = 1),
          Real.sin (((d.val + 1 : ℕ) : ℝ) * θ) := by
      rw [sum_filter]; refine sum_congr rfl fun d _ ↦ ?_
      rcases (show su2Fusion r a b d = 1 ∨ su2Fusion r a b d = 0 by
        simp only [su2Fusion_def]; split_ifs <;> simp) with h | h <;> simp [h]
    rw [hfilt]; refine sum_bij (fun d _ ↦ (d.val + 1 - cMin) / 2) ?_ ?_ ?_ ?_
    · intro d hd; simp only [mem_filter, mem_univ, true_and, su2Fusion_def] at hd
      rw [mem_range]; split_ifs at hd with h; rcases h with ⟨_, _⟩
      simp only [cMin, cMax] at *; split_ifs at * <;> omega
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [mem_filter, mem_univ, true_and, su2Fusion_def] at hd₁ hd₂
      split_ifs at hd₁ with h₁; split_ifs at hd₂ with h₂
      rcases h₁ with ⟨⟨k₁, _⟩, _⟩; rcases h₂ with ⟨⟨k₂, _⟩, _⟩
      simp only [cMin] at *; split_ifs at * <;> exact Fin.ext (by omega)
    · intro t ht; rw [mem_range] at ht
      refine ⟨⟨cMin + 2 * t - 1, by simp only [cMin, cMax] at *; split_ifs at * <;> omega⟩, ?_,
        by simp only [cMin] at *; split_ifs at * <;> omega⟩
      simp only [mem_filter, mem_univ, true_and, su2Fusion_def]
      refine ite_eq_left_iff.mpr fun h ↦ False.elim (h ?_)
      rw [show cMin + 2 * t - 1 + 1 = cMin + 2 * t by simp only [cMin]; split_ifs <;> omega]
      simp only [cMin, cMax] at *; split_ifs at *
      · exact ⟨⟨A + t, by omega⟩, by omega, by omega, by omega, by omega⟩
      · exact ⟨⟨B + t, by omega⟩, by omega, by omega, by omega, by omega⟩
    · intro d hd; simp only [mem_filter, mem_univ, true_and, su2Fusion_def] at hd
      split_ifs at hd with h; rcases h with ⟨⟨k, _⟩, _⟩; congr 2
      exact_mod_cast (by simp only [cMin] at *; split_ifs at * <;> omega :
        d.val + 1 = cMin + 2 * ((d.val + 1 - cMin) / 2))
  have htele : 2 * Real.sin θ * ∑ t ∈ range L, Real.sin (((cMin + 2 * t : ℕ) : ℝ) * θ) =
      2 * Real.sin ((A : ℝ) * θ) * Real.sin ((B : ℝ) * θ) := by
    have hc1 : 1 ≤ cMin := by simp only [cMin]; split_ifs <;> omega
    rw [mul_sum]
    have hstep (t : ℕ) : 2 * Real.sin θ * Real.sin (((cMin + 2 * t : ℕ) : ℝ) * θ) =
        Real.cos (((cMin - 1 + 2 * t : ℕ) : ℝ) * θ) -
        Real.cos (((cMin - 1 + 2 * (t + 1) : ℕ) : ℝ) * θ) := by
      rw [show ((cMin - 1 + 2 * t : ℕ) : ℝ) * θ = ((cMin + 2 * t : ℕ) : ℝ) * θ - θ by
          rw [show cMin - 1 + 2 * t = cMin + 2 * t - 1 by omega, Nat.cast_sub (by omega)]
          push_cast; ring, show ((cMin - 1 + 2 * (t + 1) : ℕ) : ℝ) * θ =
          ((cMin + 2 * t : ℕ) : ℝ) * θ + θ by
          rw [show cMin - 1 + 2 * (t + 1) = cMin + 2 * t + 1 by omega]; push_cast; ring,
        Real.cos_sub, Real.cos_add]; ring
    simp_rw [hstep, sum_range_sub' (fun t ↦ Real.cos (((cMin - 1 + 2 * t : ℕ) : ℝ) * θ)) L]
    have h0 : Real.cos (((cMin - 1 + 2 * 0 : ℕ) : ℝ) * θ) = Real.cos (((A : ℝ) - B) * θ) := by
      simp only [mul_zero, add_zero, cMin]; split_ifs with hBA
      · rw [Nat.add_sub_cancel, Nat.cast_sub hBA]
      · rw [Nat.add_sub_cancel, Nat.cast_sub (by omega),
          show ((B : ℝ) - A) * θ = -(((A : ℝ) - B) * θ) by ring, Real.cos_neg]
    have hL : Real.cos (((cMin - 1 + 2 * L : ℕ) : ℝ) * θ) = Real.cos (((A : ℝ) + B) * θ) := by
      rw [show cMin - 1 + 2 * L = cMax + 1 by omega]; by_cases hAB : A + B ≤ r
      · rw [show cMax + 1 = A + B by simp only [cMax]; rw [Nat.min_eq_left (by omega)]; omega]
        push_cast; rfl
      · rw [show cMax + 1 = 2 * r - (A + B) by
          simp only [cMax]; rw [Nat.min_eq_right (by omega)]; omega, Nat.cast_sub (by omega),
          show (((2 * r : ℕ) : ℝ) - ((A + B : ℕ) : ℝ)) * θ = -(((A : ℝ) + B) * θ) +
            (M : ℝ) * (2 * π) by simp only [θ]; push_cast; field_simp [hrpos.ne']; ring,
          Real.cos_add_nat_mul_two_pi, Real.cos_neg]
    rw [h0, hL, show ((A : ℝ) - B) * θ = (A : ℝ) * θ - (B : ℝ) * θ by ring,
      show ((A : ℝ) + B) * θ = (A : ℝ) * θ + (B : ℝ) * θ by ring, Real.cos_sub, Real.cos_add]; ring
  have hreal_final : Real.sqrt (2 / (r : ℝ)) * Real.sin ((A : ℝ) * θ) *
      (Real.sqrt (2 / (r : ℝ)) * Real.sin ((B : ℝ) * θ)) / (Real.sqrt (2 / (r : ℝ)) * Real.sin θ) =
      ∑ d : Fin (r - 1), (su2Fusion r a b d : ℝ) *
        (Real.sqrt (2 / (r : ℝ)) * Real.sin (((d.val + 1 : ℕ) : ℝ) * θ)) := by
    have hsne : Real.sqrt (2 / (r : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hdiv : Real.sin ((A : ℝ) * θ) * Real.sin ((B : ℝ) * θ) / Real.sin θ =
        ∑ d : Fin (r - 1), (su2Fusion r a b d : ℝ) * Real.sin (((d.val + 1 : ℕ) : ℝ) * θ) := by
      rw [hreal_sum, div_eq_iff hsinθ.ne']; linarith
    rw [show Real.sqrt (2 / (r : ℝ)) * Real.sin ((A : ℝ) * θ) * (Real.sqrt (2 / (r : ℝ)) *
        Real.sin ((B : ℝ) * θ)) / (Real.sqrt (2 / (r : ℝ)) * Real.sin θ) = Real.sqrt (2 / (r : ℝ)) *
        (Real.sin ((A : ℝ) * θ) * Real.sin ((B : ℝ) * θ) / Real.sin θ) by field_simp, hdiv, mul_sum]
    exact sum_congr rfl fun d _ ↦ by ring
  have hS_eq (x : Fin (r - 1)) : su2SMatrix r x m =
      ((Real.sqrt (2 / (r : ℝ)) * Real.sin (((x.val + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) := by
    rw [su2SMatrix_apply]; congr 3; simp only [M, θ]; ring
  have hS0_eq : su2SMatrix r ⟨0, by omega⟩ m =
      ((Real.sqrt (2 / (r : ℝ)) * Real.sin θ : ℝ) : ℂ) := by rw [hS_eq]; simp
  rw [hS_eq a, hS_eq b, hS0_eq]; simp_rw [hS_eq]
  simpa only [ofReal_div, ofReal_mul, ofReal_sum, ofReal_natCast] using
    congr_arg (fun x : ℝ ↦ (x : ℂ)) hreal_final

/-- **Exact Verlinde formula for `SU(2)_k`**: for every $r \ge 3$ and $a, b, c$,
$\sum_m S_{a, m} S_{b, m} S_{c, m} / S_{0, m} = N_{a, b}^c$. -/
theorem verlindeFormula_su2k_clebschGordanExact {r : ℕ} (hr : 3 ≤ r) (a b c : Fin (r - 1)) :
    ∑ m : Fin (r - 1), su2SMatrix r a m * su2SMatrix r b m * su2SMatrix r c m /
      su2SMatrix r ⟨0, by omega⟩ m = (su2Fusion r a b c : ℂ) := by
  have hrew (m : Fin (r - 1)) : su2SMatrix r a m * su2SMatrix r b m * su2SMatrix r c m /
      su2SMatrix r ⟨0, by omega⟩ m =
      (∑ d : Fin (r - 1), (su2Fusion r a b d : ℂ) * su2SMatrix r d m) * su2SMatrix r m c := by
    rw [← su2SMatrix_mul_div_zero hr a b m, show su2SMatrix r m c = su2SMatrix r c m by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun (su2SMatrix_transpose r) c) m]; ring
  simp_rw [hrew, sum_mul]; rw [sum_comm]; have hS2 := su2SMatrix_mul_self hr
  have hinner (d : Fin (r - 1)) :
      ∑ m : Fin (r - 1), (su2Fusion r a b d : ℂ) * su2SMatrix r d m * su2SMatrix r m c =
      (su2Fusion r a b d : ℂ) * (if d = c then 1 else 0) := by
    simp_rw [mul_assoc, ← mul_sum]; congr 1
    have h := congr_fun (congr_fun hS2 d) c; rwa [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [hinner, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]

/-- Associativity of the `SU(2)_k` truncated Clebsch–Gordan fusion ring:
$\sum_e N_{a, b}^e N_{e, c}^d = \sum_e N_{a, e}^d N_{b, c}^e$. -/
theorem su2Fusion_assoc {r : ℕ} (hr : 3 ≤ r) (a b c d : Fin (r - 1)) :
    ∑ e : Fin (r - 1), su2Fusion r a b e * su2Fusion r e c d =
      ∑ e : Fin (r - 1), su2Fusion r a e d * su2Fusion r b c e := by
  apply Nat.cast_injective (R := ℂ); push_cast; have hS2 := su2SMatrix_mul_self hr
  have hquad (x y z w : Fin (r - 1)) : ∑ e : Fin (r - 1), (su2Fusion r x y e : ℂ) *
      (su2Fusion r e z w : ℂ) = ∑ m : Fin (r - 1), su2SMatrix r x m * su2SMatrix r y m *
      su2SMatrix r z m * su2SMatrix r w m / (su2SMatrix r ⟨0, by omega⟩ m) ^ 2 := by
    simp_rw [← verlindeFormula_su2k_clebschGordanExact hr x y,
      ← verlindeFormula_su2k_clebschGordanExact hr _ z w]
    calc _ = ∑ m : Fin (r - 1), ∑ n : Fin (r - 1), (su2SMatrix r x m * su2SMatrix r y m /
            su2SMatrix r ⟨0, by omega⟩ m) * (su2SMatrix r z n * su2SMatrix r w n /
            su2SMatrix r ⟨0, by omega⟩ n) * (∑ e : Fin (r - 1), su2SMatrix r m e *
            su2SMatrix r e n) := by
          simp_rw [sum_mul, mul_sum]; rw [sum_comm]; refine sum_congr rfl fun m _ ↦ ?_
          rw [sum_comm]; refine sum_congr rfl fun n _ ↦ sum_congr rfl fun e _ ↦ ?_
          rw [show su2SMatrix r e m = su2SMatrix r m e by
            simpa [Matrix.transpose_apply] using congr_fun (congr_fun (su2SMatrix_transpose r) m) e]
          ring
      _ = ∑ m : Fin (r - 1), ∑ n : Fin (r - 1), if m = n then (su2SMatrix r x m * su2SMatrix r y m /
            su2SMatrix r ⟨0, by omega⟩ m) * (su2SMatrix r z n * su2SMatrix r w n /
            su2SMatrix r ⟨0, by omega⟩ n) else 0 := by
          refine sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ ?_
          have hmn := congr_fun (congr_fun hS2 m) n
          rw [Matrix.mul_apply, Matrix.one_apply] at hmn; rw [hmn]; split_ifs <;> ring
      _ = _ := sum_congr rfl fun m _ ↦ by simp only [sum_ite_eq, mem_univ, ↓reduceIte]; ring
  rw [hquad a b c d, show ∑ e : Fin (r - 1), (su2Fusion r a e d : ℂ) * (su2Fusion r b c e : ℂ) =
      ∑ e : Fin (r - 1), (su2Fusion r b c e : ℂ) * (su2Fusion r e a d : ℂ) from
    sum_congr rfl fun e _ ↦ by rw [su2Fusion_comm e a d, mul_comm], hquad b c a d]
  exact sum_congr rfl fun m _ ↦ by ring

/-! ### Part 3: Verlinde Genus-$g$ TQFT Dimension Closed Form -/

private lemma su2FusionMatrix_map_eq_diag {r : ℕ} (hr : 3 ≤ r) (a : Fin (r - 1)) :
    (su2FusionMatrix r a).map (Nat.cast : ℕ → ℂ) = su2SMatrix r * Matrix.diagonal
      (fun m : Fin (r - 1) ↦ su2SMatrix r a m / su2SMatrix r ⟨0, by omega⟩ m) * su2SMatrix r := by
  ext b c; rw [Matrix.map_apply, su2FusionMatrix_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]; rw [← verlindeFormula_su2k_clebschGordanExact hr a b c]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [show su2SMatrix r m c = su2SMatrix r c m by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun (su2SMatrix_transpose r) c) m]; ring

private lemma su2HandleMatrix_map_eq_diag {r : ℕ} (hr : 3 ≤ r) :
    (su2HandleMatrix r).map (Nat.cast : ℕ → ℂ) = su2SMatrix r * Matrix.diagonal
      (fun m : Fin (r - 1) ↦ (su2SMatrix r ⟨0, by omega⟩ m) ^ (-2 : ℤ)) * su2SMatrix r := by
  have hS2 := su2SMatrix_mul_self hr; let φ := (Nat.castRingHom ℂ).mapMatrix (m := Fin (r - 1))
  have hstep : (su2HandleMatrix r).map (Nat.cast : ℕ → ℂ) = ∑ c : Fin (r - 1),
      (su2FusionMatrix r c).map (Nat.cast : ℕ → ℂ) *
        (su2FusionMatrix r c).map (Nat.cast : ℕ → ℂ) :=
    (map_sum φ _ _).trans (sum_congr rfl fun c _ ↦ map_mul φ _ _)
  rw [hstep]; simp_rw [su2FusionMatrix_map_eq_diag hr]
  have hsq (c : Fin (r - 1)) : (su2SMatrix r * Matrix.diagonal (fun m ↦ su2SMatrix r c m /
        su2SMatrix r ⟨0, by omega⟩ m) * su2SMatrix r) * (su2SMatrix r * Matrix.diagonal (fun m ↦
        su2SMatrix r c m / su2SMatrix r ⟨0, by omega⟩ m) * su2SMatrix r) = su2SMatrix r *
      Matrix.diagonal (fun m ↦ (su2SMatrix r c m / su2SMatrix r ⟨0, by omega⟩ m) ^ 2) *
        su2SMatrix r := by
    set D := Matrix.diagonal (fun m ↦ su2SMatrix r c m / su2SMatrix r ⟨0, by omega⟩ m)
    rw [show (su2SMatrix r * D * su2SMatrix r) * (su2SMatrix r * D * su2SMatrix r) =
      su2SMatrix r * (D * ((su2SMatrix r * su2SMatrix r) * D)) * su2SMatrix r by
        simp only [Matrix.mul_assoc], hS2, one_mul, Matrix.diagonal_mul_diagonal]; simp_rw [← sq]
  simp_rw [hsq, ← Matrix.sum_mul, ← Matrix.mul_sum]; congr 2; ext m n
  simp only [Matrix.sum_apply, Matrix.diagonal_apply]; by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte]
    have hsum_sq : ∑ c : Fin (r - 1), su2SMatrix r c m ^ 2 = 1 := by
      have hm := congr_fun (congr_fun hS2 m) m; rw [Matrix.mul_apply, Matrix.one_apply_eq] at hm
      convert hm using 1; refine sum_congr rfl fun c _ ↦ ?_
      rw [show su2SMatrix r m c = su2SMatrix r c m by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun (su2SMatrix_transpose r) c) m, sq]
    simp_rw [div_pow, ← sum_div, hsum_sq, show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl,
      _root_.zpow_neg, zpow_natCast, one_div]
  · simp [hmn]

/-- **Verlinde genus-$g$ TQFT dimension closed form for `SU(2)_k`**: for every $r \ge 3$ and
genus $g \in \mathbb{N}$,
$(H^g)_{0, 0} = (r / 2)^{g - 1} \sum_{a = 0}^{r - 2} \sin(\pi (a + 1) / r)^{2 - 2 g}$. -/
theorem verlindeGenusG_su2k_dimensionClosedForm {r : ℕ} (hr : 3 ≤ r) (g : ℕ) :
    (((su2HandleMatrix r ^ g) ⟨0, by omega⟩ ⟨0, by omega⟩ : ℕ) : ℝ) =
      ((r : ℝ) / 2) ^ ((g : ℤ) - 1) *
      ∑ a : Fin (r - 1), Real.sin (π * ((a.val + 1 : ℕ) : ℝ) / (r : ℝ)) ^ (2 - 2 * (g : ℤ)) := by
  have hS2 := su2SMatrix_mul_self hr
  have hpow (n : ℕ) : (su2HandleMatrix r ^ n).map (Nat.cast : ℕ → ℂ) = su2SMatrix r *
      Matrix.diagonal (fun m : Fin (r - 1) ↦ ((su2SMatrix r ⟨0, by omega⟩ m) ^ (-2 : ℤ)) ^ n) *
      su2SMatrix r := by
    induction n with
    | zero =>
      simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one, hS2]; ext i j
      simp [Matrix.one_apply]
    | succ n ih =>
      let φ := (Nat.castRingHom ℂ).mapMatrix (m := Fin (r - 1))
      set D0 := fun m : Fin (r - 1) ↦ (su2SMatrix r ⟨0, by omega⟩ m) ^ (-2 : ℤ)
      rw [show (su2HandleMatrix r ^ (n + 1)).map (Nat.cast : ℕ → ℂ) =
          (su2HandleMatrix r ^ n).map (Nat.cast : ℕ → ℂ) *
          (su2HandleMatrix r).map (Nat.cast : ℕ → ℂ) from map_mul φ _ _, ih,
        su2HandleMatrix_map_eq_diag hr, show (su2SMatrix r * Matrix.diagonal (fun m ↦ D0 m ^ n) *
          su2SMatrix r) * (su2SMatrix r * Matrix.diagonal D0 * su2SMatrix r) = su2SMatrix r *
          (Matrix.diagonal (fun m ↦ D0 m ^ n) * ((su2SMatrix r * su2SMatrix r) *
          Matrix.diagonal D0)) * su2SMatrix r by simp only [Matrix.mul_assoc],
        hS2, one_mul, Matrix.diagonal_mul_diagonal]
      simp_rw [← pow_succ]; dsimp only [D0]
  apply ofReal_injective; have h00 := congr_fun (congr_fun (hpow g) ⟨0, by omega⟩) ⟨0, by omega⟩
  rw [Matrix.map_apply, Matrix.mul_apply] at h00; simp_rw [Matrix.mul_diagonal] at h00
  rw [ofReal_natCast, h00, ofReal_mul, ofReal_sum, mul_sum]; refine sum_congr rfl fun a _ ↦ ?_
  have hsym := congr_fun (congr_fun (su2SMatrix_transpose r) ⟨0, by omega⟩) a
  rw [Matrix.transpose_apply] at hsym; have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  set x : ℝ := Real.sqrt (2 / (r : ℝ)); set y : ℝ := Real.sin (π * ((a.val + 1 : ℕ) : ℝ) / r)
  have hreal_entry : x * y * ((x * y) ^ (-2 : ℤ)) ^ g * (x * y) =
      ((r : ℝ) / 2) ^ ((g : ℤ) - 1) * y ^ (2 - 2 * (g : ℤ)) := by
    have hxy0 : x * y ≠ 0 := mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
      (su2SMatrix_zero_pos hr a).1.ne'
    rw [show x * y * ((x * y) ^ (-2 : ℤ)) ^ g * (x * y) = (x * y) ^ (2 - 2 * (g : ℤ)) by
        rw [← zpow_natCast ((x * y) ^ (-2 : ℤ)) g, ← zpow_mul,
          show x * y * (x * y) ^ ((-2 : ℤ) * g) * (x * y) =
            (x * y) ^ (2 : ℤ) * (x * y) ^ ((-2 : ℤ) * g) by rw [zpow_two]; ring,
          ← zpow_add₀ hxy0, show (2 : ℤ) + (-2 : ℤ) * g = 2 - 2 * g by ring], mul_zpow]
    congr 1; rw [show (2 - 2 * (g : ℤ) : ℤ) = 2 * (1 - (g : ℤ)) by ring, zpow_mul,
      show x ^ (2 : ℤ) = 2 / (r : ℝ) by rw [zpow_two]; exact Real.mul_self_sqrt (by positivity),
      show (1 - (g : ℤ) : ℤ) = -((g : ℤ) - 1) by ring, _root_.zpow_neg, ← inv_zpow, inv_div]
  have hC := congr_arg (fun t : ℝ ↦ (t : ℂ)) hreal_entry
  simp only [ofReal_mul, ofReal_pow, ofReal_zpow] at hC
  rw [hsym, su2SMatrix_apply]; simpa [x, y, ofReal_mul, one_mul] using hC

/-- Concrete Verlinde witness at genus $g = 0$: $\dim V_k(S^2) = 1$. -/
theorem verlindeGenusG_zero {r : ℕ} (hr : 3 ≤ r) :
    (su2HandleMatrix r ^ 0) ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by simp

/-- Concrete Verlinde witness at genus $g = 1$: $\dim V_k(T^2) = r - 1 = k + 1$. -/
theorem verlindeGenusG_one {r : ℕ} (hr : 3 ≤ r) :
    (su2HandleMatrix r ^ 1) ⟨0, by omega⟩ ⟨0, by omega⟩ = r - 1 := by
  apply Nat.cast_injective (R := ℝ); rw [verlindeGenusG_su2k_dimensionClosedForm hr 1]; simp

/-- Concrete Verlinde witness at level $k = 1$ ($r = 3$, $\mathrm{SU}(2)_1$):
$\dim V_1(\Sigma_g) = 2^g$ for every genus $g \in \mathbb{N}$. -/
theorem verlindeGenusG_su2_level1 (g : ℕ) :
    (su2HandleMatrix 3 ^ g) ⟨0, by omega⟩ ⟨0, by omega⟩ = 2 ^ g := by
  apply Nat.cast_injective (R := ℝ)
  rw [verlindeGenusG_su2k_dimensionClosedForm (le_refl 3) g, show (3 - 1 : ℕ) = 2 from rfl,
    Fin.sum_univ_two]
  have hs0 : Real.sin (π * 1 / 3) = Real.sqrt 3 / 2 := by rw [mul_one]; exact Real.sin_pi_div_three
  have hs1 : Real.sin (π * 2 / 3) = Real.sqrt 3 / 2 := by
    rw [show π * 2 / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one]
  rw [hs0, hs1, ← two_mul, show (Real.sqrt 3 / 2) ^ (2 - 2 * (g : ℤ)) = (3 / 4 : ℝ) ^ (1 - (g : ℤ))
      by rw [show (2 - 2 * (g : ℤ) : ℤ) = 2 * (1 - (g : ℤ)) by ring, zpow_mul]
         congr 1; rw [zpow_two]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring,
    show (1 - (g : ℤ) : ℤ) = -((g : ℤ) - 1) by ring, _root_.zpow_neg, ← inv_zpow, inv_div,
    show (3 / 2 : ℝ) ^ ((g : ℤ) - 1) * (2 * (4 / 3 : ℝ) ^ ((g : ℤ) - 1)) = 2 * ((3 / 2 : ℝ) *
      (4 / 3 : ℝ)) ^ ((g : ℤ) - 1) by rw [mul_zpow]; ring, show (3 / 2 : ℝ) * (4 / 3 : ℝ) = 2 by
      norm_num, show (2 : ℝ) * (2 : ℝ) ^ ((g : ℤ) - 1) = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^
      ((g : ℤ) - 1) by simp, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_sub_cancel,
    zpow_natCast]; push_cast; rfl

/-! ### Part 4: Jeffrey's Lens-Space WRT Gauss-Sum Formula and `L(7, 1) ≠ L(7, 2)` -/

private lemma sl2T_pow_eq (m : ℕ) : (sl2T ^ m) 0 0 = 1 ∧ (sl2T ^ m) 0 1 = (m : ℤ) ∧
    (sl2T ^ m) 1 0 = 0 ∧ (sl2T ^ m) 1 1 = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases ih with ⟨h00, h01, h10, h11⟩; rw [pow_succ']
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10, h11]

private lemma jeffreySL2Matrix_neg_eq_neg_conj (r : ℕ) (a c d : ℤ) (j k : Fin (r - 1)) :
    jeffreySL2Matrix r (-a) c (-d) j k = -starRingEnd ℂ (jeffreySL2Matrix r a c d j k) := by
  simp only [jeffreySL2Matrix_eq_jExp, map_mul, map_div₀, map_one, conj_ofReal, map_sum, map_sub]
  rw [← mul_neg, ← sum_neg_distrib]; congr 1; refine sum_congr rfl fun n _ ↦ ?_
  have hconj (m K s : ℤ) : starRingEnd ℂ (jExp r a c d m K s) = jExp r (-a) c (-d) m K (-s) := by
    simp only [jExp, ← exp_conj, map_div₀, map_mul, map_ofNat, conj_ofReal, conj_I, map_intCast,
      map_natCast]; congr 1; push_cast; ring
  rw [hconj _ _ (-1), hconj _ _ 1, neg_neg]; ring

private lemma wrtChainMatrix_eq_phase_jeffrey {r : ℕ} (hr : 3 ≤ r) (as : List ℕ)
    (h1 : ∀ a ∈ as, 1 ≤ a) (h2 : ∀ a ∈ as.dropLast, 2 ≤ a) :
    let M := sl2ChainMatrix as
    0 < M 1 0 ∧ -(M 1 0) ≤ M 0 0 ∧ M 0 0 ≤ 0 ∧ (as = [] → M 0 0 = 0) ∧
    M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 ∧ ∃ φ : ℝ,
      wrtChainMatrix r as = exp ((φ : ℂ) * I) • jeffreySL2Matrix r (M 0 0) (M 1 0) (M 1 1) := by
  induction as with
  | nil =>
    refine ⟨by decide, by decide, by decide, fun _ ↦ by decide, by decide, π / 2, ?_⟩
    simp only [wrtChainMatrix_nil, sl2ChainMatrix_nil, sl2S, Matrix.of_apply]
    simpa [div_mul_eq_mul_div] using su2SMatrix_eq_I_smul_jeffrey hr
  | cons a rest ih =>
    have ha1 : 1 ≤ a := h1 a List.mem_cons_self
    obtain ⟨hc_pos, ha_lo, ha_hi, hnil0, hdet, φ, hW⟩ :=
      ih (fun x hx ↦ h1 x (List.mem_cons_of_mem a hx)) fun x hx ↦ by
        cases rest with | nil => simp at hx | cons b bs =>
          exact h2 x (by simp only [List.dropLast_cons_cons, List.mem_cons]; right; exact hx)
    set M := sl2ChainMatrix rest; set M' := sl2ChainMatrix (a :: rest)
    have hge : M 1 0 ≤ (a : ℤ) * M 1 0 + M 0 0 := by
      cases rest with
      | nil => have h0 := hnil0 rfl; have ha1Z : (1 : ℤ) ≤ a := (by exact_mod_cast ha1); nlinarith
      | cons b bs =>
        have ha2Z : (2 : ℤ) ≤ a := by exact_mod_cast h2 a (by simp [List.dropLast_cons_of_ne_nil])
        nlinarith
    have hTm := sl2T_pow_eq a
    have hM'00 : M' 0 0 = -(M 1 0) := by simp [M', Matrix.mul_apply, Fin.sum_univ_two, hTm, M]
    have hM'01 : M' 0 1 = -(M 1 1) := by simp [M', Matrix.mul_apply, Fin.sum_univ_two, hTm, M]
    have hM'10 : M' 1 0 = (a : ℤ) * M 1 0 + M 0 0 := by
      simp [M', Matrix.mul_apply, Fin.sum_univ_two, hTm, M]; ring
    have hM'11 : M' 1 1 = (a : ℤ) * M 1 1 + M 0 1 := by
      simp [M', Matrix.mul_apply, Fin.sum_univ_two, hTm, M]; ring
    refine ⟨by rw [hM'10]; omega, by rw [hM'00, hM'10]; omega, by rw [hM'00]; omega,
      (fun h ↦ by cases h), by rw [hM'00, hM'01, hM'10, hM'11]; linear_combination hdet,
      φ - π * (a : ℝ) / (2 * r) + 3 * π / 4, ?_⟩
    rw [wrtChainMatrix_cons, hW, Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_smul,
      su2TMatrix_pow_mul_jeffrey hr a (M 0 0) (M 1 0) (M 1 1) hc_pos, Matrix.mul_smul, smul_smul,
      su2SMatrix_mul_jeffrey hr (a := M 0 0 + (a : ℤ) * M 1 0) (b := M 0 1 + (a : ℤ) * M 1 1)
        (c := M 1 0) (d := M 1 1) (by omega) hc_pos (by linear_combination hdet),
      smul_smul, hM'00, hM'10, hM'11]
    congr 1; · simp only [← exp_add]; congr 1; push_cast; ring
    · congr 1 <;> ring

/-- **Jeffrey's quadratic Gauss-sum formula for `SU(2)_k` lens-space WRT invariants**:
for every $r \ge 3$ and Hirzebruch–Jung surgery chain $as = [a_1, \dots, a_m]$ ($a_i \ge 1$ and
$a_i \ge 2$ for $i < m$), with $\mathrm{SL}_2(\mathbb{Z})$ matrix
$M = S T^{a_1} \cdots S T^{a_m} S$, $p = M_{1, 0} > 0$, $q = -M_{0, 0}$, $q^{-1} = -M_{1, 1}$,
we have $p \mid q q^{-1} - 1$, $(S T^{a_1} \cdots S)_{0, 0} = e^{i \varphi} J_r(p; -q, -q^{-1})$
for some $\varphi \in \mathbb{R}$, and $\|(S T^{a_1} \cdots S)_{0, 0}\| = \|J_r(p; q, q^{-1})\|$. -/
theorem wrtInvariant_lensSpace_gaussSumExact {r : ℕ} (hr : 3 ≤ r) (as : List ℕ)
    (h1 : ∀ a ∈ as, 1 ≤ a) (h2 : ∀ a ∈ as.dropLast, 2 ≤ a) :
    let M := sl2ChainMatrix as
    let p : ℤ := M 1 0; let q : ℤ := -M 0 0; let qInv : ℤ := -M 1 1
    0 < p ∧ p ∣ q * qInv - 1 ∧
    (∃ φ : ℝ, (wrtChainMatrix r as) ⟨0, by omega⟩ ⟨0, by omega⟩ =
      exp ((φ : ℂ) * I) * jeffreyLensGaussSum r p.toNat (-q) (-qInv)) ∧
    ‖(wrtChainMatrix r as) ⟨0, by omega⟩ ⟨0, by omega⟩‖ =
      ‖jeffreyLensGaussSum r p.toNat q qInv‖ := by
  obtain ⟨hp, _, _, _, hdet, φ, hW⟩ := wrtChainMatrix_eq_phase_jeffrey hr as h1 h2
  set M := sl2ChainMatrix as
  have hp_eq : ((M 1 0).toNat : ℤ) = M 1 0 := Int.toNat_of_nonneg hp.le
  have h00 : (wrtChainMatrix r as) ⟨0, by omega⟩ ⟨0, by omega⟩ =
      exp ((φ : ℂ) * I) * jeffreyLensGaussSum r (M 1 0).toNat (-(-M 0 0)) (-(-M 1 1)) := by
    have h := congr_fun (congr_fun hW ⟨0, by omega⟩) ⟨0, by omega⟩
    rw [Matrix.smul_apply, smul_eq_mul] at h
    rw [jeffreyLensGaussSum_of_three_le hr, neg_neg, neg_neg, hp_eq]; exact h
  refine ⟨hp, ⟨M 0 1, by linear_combination hdet⟩, ⟨φ, h00⟩, ?_⟩
  rw [h00, norm_mul, norm_exp_ofReal_mul_I, one_mul, jeffreyLensGaussSum_of_three_le hr,
    jeffreyLensGaussSum_of_three_le hr, jeffreySL2Matrix_neg_eq_neg_conj r (-M 0 0)
      ((M 1 0).toNat : ℤ) (-M 1 1) ⟨0, by omega⟩ ⟨0, by omega⟩, norm_neg, norm_conj]

private lemma sum_range7_jExp_zero (q d s k c0 : ℤ) (hk : ¬ (7 : ℤ) ∣ k)
    (hlin : q + s = k) (hconst : q + 2 * s + d = 2 * c0) :
    ∑ n ∈ range 7, jExp 7 q 7 d (2 * (7 : ℤ) * n + 1) 1 s = 0 := by
  have ht (n : ℕ) : jExp 7 q 7 d (2 * (7 : ℤ) * n + 1) 1 s =
      exp (2 * π * I * (c0 : ℂ) / 98) * exp (2 * π * I * (k : ℂ) * (n : ℂ) / (7 : ℕ)) := by
    have h1C : (q : ℂ) + s = k := by exact_mod_cast hlin
    have h2C : (q : ℂ) + 2 * s + d = 2 * c0 := by exact_mod_cast hconst
    simp only [jExp, ← exp_add]
    rw [show π * I * ((q * (2 * (7 : ℤ) * n + 1) ^ 2 + 2 * s * (2 * (7 : ℤ) * n + 1) * 1 +
          d * 1 ^ 2 : ℤ) : ℂ) / (2 * (7 : ℕ) * (7 : ℤ)) = (2 * π * I * (c0 : ℂ) / 98 +
        2 * π * I * (k : ℂ) * n / (7 : ℕ)) + 2 * π * I * ((q * (n : ℤ) ^ 2 : ℤ) : ℂ) by
          push_cast; linear_combination (π * I / 98) * h2C + (2 * π * I * (n : ℂ) / 7) * h1C,
      exp_add_two_pi_I_mul_int]
  simp_rw [ht, ← mul_sum]; rw [geom_sum_exp_div_eq_zero (N := 7) (by omega) hk, mul_zero]

/-- **WRT separation of homotopy-equivalent lens spaces $L(7, 1)$ and $L(7, 2)$ at `SU(2)_5`**
($r = 7$): the surgery chains $[7]$ (for $L(7, 1)$) and $[4, 2]$ (for $L(7, 2)$) yield
$\|\tau_7(L(7, 1))\| = 1 / \sqrt{2}$ and $\|\tau_7(L(7, 2))\| = 0$, hence
$\|\tau_7(L(7, 1))\| \ne \|\tau_7(L(7, 2))\|$. -/
theorem wrtInvariant_lens71_ne_lens72 :
    ‖(wrtChainMatrix 7 [7]) ⟨0, by omega⟩ ⟨0, by omega⟩‖ = 1 / Real.sqrt 2 ∧
    ‖(wrtChainMatrix 7 [4, 2]) ⟨0, by omega⟩ ⟨0, by omega⟩‖ = 0 ∧
    ‖(wrtChainMatrix 7 [7]) ⟨0, by omega⟩ ⟨0, by omega⟩‖ ≠
      ‖(wrtChainMatrix 7 [4, 2]) ⟨0, by omega⟩ ⟨0, by omega⟩‖ := by
  have h71 := wrtInvariant_lensSpace_gaussSumExact (r := 7) (by omega) [7] (by simp) (by simp)
  have h72 := wrtInvariant_lensSpace_gaussSumExact (r := 7) (by omega) [4, 2] (by simp) (by simp)
  have h7nat : (7 : ℤ).toNat = 7 := rfl; have h7cast : ((7 : ℕ) : ℤ) = 7 := rfl
  have hnorm71 : ‖(wrtChainMatrix 7 [7]) ⟨0, by omega⟩ ⟨0, by omega⟩‖ = 1 / Real.sqrt 2 := by
    rw [h71.2.2.2, show (sl2ChainMatrix [7]) 1 0 = 7 by decide, show (sl2ChainMatrix [7]) 0 0 = -1
      by decide, show (sl2ChainMatrix [7]) 1 1 = -1 by decide, h7nat, neg_neg,
      jeffreyLensGaussSum_of_three_le (by omega : 3 ≤ 7), jeffreySL2Matrix_eq_jExp, h7cast, h7nat,
      sum_sub_distrib]
    have hsum1 : ∑ n ∈ range 7, jExp 7 1 7 1 (2 * (7 : ℤ) * n + 1) 1 (-1) = 7 := by
      have ht (n : ℕ) : jExp 7 1 7 1 (2 * (7 : ℤ) * n + 1) 1 (-1) = 1 := by
        simp only [jExp]; rw [show π * I * ((1 * (2 * (7 : ℤ) * n + 1) ^ 2 + 2 * (-1) *
            (2 * (7 : ℤ) * n + 1) * 1 + 1 * 1 ^ 2 : ℤ) : ℂ) / (2 * (7 : ℕ) * (7 : ℤ)) =
          2 * π * I * (((n : ℤ) ^ 2 : ℤ) : ℂ) by push_cast; ring, exp_two_pi_I_mul_int]
      simp_rw [ht]; simp
    have hsum2 := sum_range7_jExp_zero 1 1 1 2 2 (by decide) (by omega) (by omega)
    simp only [Nat.zero_add, Nat.cast_one]; rw [hsum1, hsum2, sub_zero, norm_mul, norm_div,
      norm_one, norm_real, norm_ofNat, Real.norm_of_nonneg (Real.sqrt_nonneg _), show Real.sqrt
      (2 * ((7 : ℕ) : ℝ) * ((7 : ℤ) : ℝ)) = 7 * Real.sqrt 2 by rw [show (2 * ((7 : ℕ) : ℝ) *
      ((7 : ℤ) : ℝ)) = 7 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]]; field_simp
  have hnorm72 : ‖(wrtChainMatrix 7 [4, 2]) ⟨0, by omega⟩ ⟨0, by omega⟩‖ = 0 := by
    rw [h72.2.2.2, show (sl2ChainMatrix [4, 2]) 1 0 = 7 by decide,
      show (sl2ChainMatrix [4, 2]) 0 0 = -2 by decide,
      show (sl2ChainMatrix [4, 2]) 1 1 = -4 by decide, h7nat, neg_neg, neg_neg,
      jeffreyLensGaussSum_of_three_le (by omega : 3 ≤ 7), jeffreySL2Matrix_eq_jExp, h7cast, h7nat,
      sum_sub_distrib]
    simp only [Nat.zero_add, Nat.cast_one]
    rw [sum_range7_jExp_zero 2 4 (-1) 1 2 (by decide) (by omega) (by omega),
      sum_range7_jExp_zero 2 4 1 3 4 (by decide) (by omega) (by omega)]; simp
  refine ⟨hnorm71, hnorm72, ?_⟩; rw [hnorm71, hnorm72]
  exact (div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))).ne'
end LowDimTopology.FennVerlindeLens
