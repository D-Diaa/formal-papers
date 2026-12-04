module

public import PaperLib.Analysis.HarmonicAnalysis.DyadicWalsh.Group
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Multidimensional Walsh–Paley Characters, Walsh–Hadamard Matrices, and Dirichlet Kernels

This module constructs the Pontryagin character system of the dyadic Cantor group
$G = \mathbb{Z}_2^{\mathbb{N}}$ and its $d$-dimensional product $G^d$ in Paley's binary enumeration,
relates its restrictions to fixed-rank dyadic cubes to discrete Walsh–Hadamard matrices, proves
$L^2(G^d, \mu)$ orthonormality and Hilbert-basis completeness, and derives the algebraic identities
for Walsh–Dirichlet kernels:

1. **Walsh–Paley and Rademacher Characters**: real and complex 1D and $d$-dimensional Walsh–Paley
   characters (`walshPaleyReal1D`, `walshPaley1D`, `walshPaleyReal`, `walshPaleyMulti`) and
   Rademacher characters (`rademacherDyadic1D`, `rademacherDyadic`), range truncation for
   $n < 2^M$, Boolean group homomorphism $W_n(g + h) = W_n(g) W_n(h)$, index XOR homomorphism
   $W_{n \oplus m}(g) = W_n(g) W_m(g)$, disjoint-bit additivity $W_{2^r p + q} = W_{2^r p} W_q$,
   and continuity, measurability, and integrability.
2. **Discrete Walsh–Hadamard Matrices, Scaling, and $L^2$ Orthonormality**: rank-$k$ discrete
   Walsh–Hadamard matrix entries (`walshMatrixReal1D`, `walshMatrix1D`, `walshMatrixReal`,
   `walshMatrix`), constancy of $W_n$ on rank-$k$ dyadic cubes for $n_l < 2^k$, matrix symmetry and
   discrete orthogonality, dyadic scaling $W_{2^r p}(\Delta(2r, 2^r m + m')) = W_{p, m'}^{(r)}$,
   integrals of Walsh–Paley characters over dyadic intervals and cubes (including exact vanishing
   when $n \ge 2^k$ or $\exists l,\, n_l \ge 2^k$), global $L^2(G^d, \mu)$ orthonormality
   (`orthonormal_walshPaleyMultiLp`), and Hilbert-basis completeness
   (`walshPaleyMultiHilbertBasis`).
3. **Walsh–Dirichlet Kernels**: 1D and $d$-dimensional Dirichlet kernels (`walshDirichlet1D`,
   `walshDirichlet`), tensor product factorization, dyadic power formula
   $D_{2^k} = 2^k \mathbf{1}_{\Delta_0^{(k)}}$, step recurrence $D_{2^k + m} = D_{2^k} + R_k D_m$,
   strictly decreasing binary expansion formula, vanishing outside $\Delta_0^{(w)}$ when
   $2^w \mid N$, and tail-block difference $D_{N + 2^q} - D_N = 2^q W_N \mathbf{1}_{\Delta_0^{(q)}}$
   for $2^q \mid N$.

## Main declarations

- `PaperLib.MeasureTheory.walshPaleyReal1D`, `PaperLib.MeasureTheory.walshPaley1D`,
  `PaperLib.MeasureTheory.walshPaleyReal`, `PaperLib.MeasureTheory.walshPaleyMulti`: 1D and
  $d$-dimensional Walsh–Paley characters.
- `PaperLib.MeasureTheory.rademacherDyadic1D`, `PaperLib.MeasureTheory.rademacherDyadic`: 1D and
  $d$-dimensional Rademacher characters.
- `PaperLib.MeasureTheory.walshMatrixReal1D`, `PaperLib.MeasureTheory.walshMatrix1D`,
  `PaperLib.MeasureTheory.walshMatrixReal`, `PaperLib.MeasureTheory.walshMatrix`: discrete
  Walsh–Hadamard matrix entries.
- `PaperLib.MeasureTheory.walshPaleyMultiLp`,
  `PaperLib.MeasureTheory.orthonormal_walshPaleyMultiLp`,
  `PaperLib.MeasureTheory.walshPaleyMultiHilbertBasis`: $L^2(G^d, \mu)$ embedding, orthonormality,
  and Hilbert basis of Walsh–Paley characters.
- `PaperLib.MeasureTheory.walshDirichlet1D`, `PaperLib.MeasureTheory.walshDirichlet`: 1D and
  $d$-dimensional Walsh–Dirichlet kernels.
## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ComplexInnerProductSpace ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Section 1: Walsh–Paley and Rademacher Characters -/

section Characters

/-- The $n$-th real-valued one-dimensional Walsh–Paley character $W_n : G \to \mathbb{R}$, given by
$\prod_{k \le \lfloor \log_2 n \rfloor} (-1)^{n_k g_k}$. -/
def walshPaleyReal1D (n : ℕ) (g : DyadicGroup) : ℝ :=
  ∏ k ∈ Finset.range (Nat.log 2 n + 1), (-1 : ℝ) ^ ((dyadicDigit n k).val * (g k).val)

/-- Definitional formula for `PaperLib.MeasureTheory.walshPaleyReal1D`. -/
lemma walshPaleyReal1D_def (n : ℕ) (g : DyadicGroup) :
    walshPaleyReal1D n g =
      ∏ k ∈ Finset.range (Nat.log 2 n + 1), (-1 : ℝ) ^ ((dyadicDigit n k).val * (g k).val) := by rfl

/-- The $n$-th complex-valued one-dimensional Walsh–Paley character $W_n : G \to \mathbb{C}$. -/
def walshPaley1D (n : ℕ) (g : DyadicGroup) : ℂ :=
  (walshPaleyReal1D n g : ℂ)

/-- Definitional formula for `PaperLib.MeasureTheory.walshPaley1D`. -/
lemma walshPaley1D_def (n : ℕ) (g : DyadicGroup) :
    walshPaley1D n g = (walshPaleyReal1D n g : ℂ) := by rfl

/-- The $k$-th one-dimensional Rademacher character $R_k := W_{2^k} : G \to \mathbb{C}$. -/
def rademacherDyadic1D (k : ℕ) (g : DyadicGroup) : ℂ :=
  walshPaley1D (2 ^ k) g

/-- Definitional formula for `PaperLib.MeasureTheory.rademacherDyadic1D`. -/
lemma rademacherDyadic1D_def (k : ℕ) (g : DyadicGroup) :
    rademacherDyadic1D k g = walshPaley1D (2 ^ k) g := by rfl

/-- The $d$-dimensional real-valued Walsh–Paley character
$W_n(g) = \prod_{l < d} W_{n_l}(g_l)$ on `Fin d → DyadicGroup`. -/
def walshPaleyReal (d : ℕ) (n : Fin d → ℕ) (g : Fin d → DyadicGroup) : ℝ :=
  ∏ l : Fin d, walshPaleyReal1D (n l) (g l)

/-- Definitional formula for `PaperLib.MeasureTheory.walshPaleyReal`. -/
lemma walshPaleyReal_def (d : ℕ) (n : Fin d → ℕ) (g : Fin d → DyadicGroup) :
    walshPaleyReal d n g = ∏ l : Fin d, walshPaleyReal1D (n l) (g l) := by rfl

/-- The $d$-dimensional complex-valued Walsh–Paley character
$W_n(g) = \prod_{l < d} W_{n_l}(g_l)$ on `Fin d → DyadicGroup`. -/
def walshPaleyMulti (d : ℕ) (n : Fin d → ℕ) (g : Fin d → DyadicGroup) : ℂ :=
  ∏ l : Fin d, walshPaley1D (n l) (g l)

/-- Definitional formula for `PaperLib.MeasureTheory.walshPaleyMulti`. -/
lemma walshPaleyMulti_def (d : ℕ) (n : Fin d → ℕ) (g : Fin d → DyadicGroup) :
    walshPaleyMulti d n g = ∏ l : Fin d, walshPaley1D (n l) (g l) := by rfl

/-- `walshPaleyMulti d n g` is the coercion to $\mathbb{C}$ of `walshPaleyReal d n g`. -/
lemma walshPaleyMulti_eq_ofReal (d : ℕ) (n : Fin d → ℕ) (g : Fin d → DyadicGroup) :
    walshPaleyMulti d n g = (walshPaleyReal d n g : ℂ) := by
  simp [walshPaleyMulti_def, walshPaley1D_def, walshPaleyReal_def]

/-- The $d$-dimensional Rademacher character $R_k(g) = \prod_{l < d} R_{k_l}(g_l)$ on
`Fin d → DyadicGroup`. -/
def rademacherDyadic (d : ℕ) (k : Fin d → ℕ) (g : Fin d → DyadicGroup) : ℂ :=
  ∏ l : Fin d, rademacherDyadic1D (k l) (g l)

/-- Definitional formula for `PaperLib.MeasureTheory.rademacherDyadic`. -/
lemma rademacherDyadic_def (d : ℕ) (k : Fin d → ℕ) (g : Fin d → DyadicGroup) :
    rademacherDyadic d k g = ∏ l : Fin d, rademacherDyadic1D (k l) (g l) := by rfl

/-- `rademacherDyadic d k` equals the Walsh–Paley character at `(2 ^ k_0, ..., 2 ^ k_{d-1})`. -/
lemma rademacherDyadic_eq_walshPaleyMulti (d : ℕ) (k : Fin d → ℕ) (g : Fin d → DyadicGroup) :
    rademacherDyadic d k g = walshPaleyMulti d (fun l ↦ 2 ^ (k l)) g := by
  simp [rademacherDyadic_def, rademacherDyadic1D_def, walshPaleyMulti_def]

/-- Truncation of `walshPaleyReal1D`: for $n < 2^M$, `walshPaleyReal1D n g` equals the product over
`Finset.range M`. -/
lemma walshPaleyReal1D_eq_prod_range {n M : ℕ} (hn : n < 2 ^ M) (g : DyadicGroup) :
    walshPaleyReal1D n g =
      ∏ k ∈ Finset.range M, (-1 : ℝ) ^ ((dyadicDigit n k).val * (g k).val) := by
  rw [walshPaleyReal1D_def]
  rcases eq_or_ne n 0 with rfl | hne
  · simp
  · have hlog : Nat.log 2 n < M := (Nat.log_lt_iff_lt_pow one_lt_two hne).mpr hn
    have hle : Nat.log 2 n + 1 ≤ M := hlog
    refine Finset.prod_subset (Finset.range_mono hle) fun k _ hnot ↦ ?_
    have hk_ge : Nat.log 2 n + 1 ≤ k := not_lt.mp (mt Finset.mem_range.mpr hnot)
    have hn_lt : n < 2 ^ k :=
      (Nat.lt_pow_succ_log_self one_lt_two n).trans_le (Nat.pow_le_pow_right two_pos hk_ge)
    simp [dyadicDigit_of_lt_two_pow hn_lt]

/-- Truncation of `walshPaley1D`: for $n < 2^M$, `walshPaley1D n g` equals the product over
`Finset.range M`. -/
theorem walshPaley1D_eq_prod_range {n M : ℕ} (hn : n < 2 ^ M) (g : DyadicGroup) :
    walshPaley1D n g =
      ∏ k ∈ Finset.range M, (-1 : ℂ) ^ ((dyadicDigit n k).val * (g k).val) := by
  rw [walshPaley1D_def, walshPaleyReal1D_eq_prod_range hn]; push_cast; rfl

/-- Coordinate evaluation of the 1D Rademacher character: $R_k(g) = (-1)^{g_k}$. -/
@[simp, grind =]
theorem rademacherDyadic1D_apply (k : ℕ) (g : DyadicGroup) :
    rademacherDyadic1D k g = (-1 : ℂ) ^ (g k).val := by
  have hlt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self k)
  rw [rademacherDyadic1D_def, walshPaley1D_eq_prod_range hlt, Finset.prod_range_succ]
  have hprev : ∏ j ∈ Finset.range k, (-1 : ℂ) ^ ((dyadicDigit (2 ^ k) j).val * (g j).val) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hd : dyadicDigit (2 ^ k) j = 0 := by
      have h0 : (0 : ℕ) < 2 ^ k := by positivity
      simpa using dyadicDigit_two_pow_mul_add (r := k) (a := 1) (b := 0) h0 j |>.trans
        (by simp [hj_lt])
    simp [hd]
  have htop : dyadicDigit (2 ^ k) k = 1 := by
    have h0 : (0 : ℕ) < 2 ^ k := by positivity
    simpa using dyadicDigit_two_pow_mul_add (r := k) (a := 1) (b := 0) h0 k
  rw [hprev, one_mul, htop, ZMod.val_one, one_mul]

/-- Explicit sign formula for the $d$-dimensional Rademacher character:
$R_k(g) = (-1)^{\sum_{l < d} (g_l(k_l))}$. -/
theorem rademacherDyadic_apply (d : ℕ) (k : Fin d → ℕ) (g : Fin d → DyadicGroup) :
    rademacherDyadic d k g = (-1 : ℂ) ^ (∑ l : Fin d, (g l (k l)).val) := by
  simp [rademacherDyadic_def, Finset.prod_pow_eq_pow_sum]

/-- At frequency $0$, `walshPaleyReal1D 0 g = 1`. -/
@[simp, grind =]
lemma walshPaleyReal1D_zero (g : DyadicGroup) : walshPaleyReal1D 0 g = 1 := by
  simp [walshPaleyReal1D_def]

/-- At the identity $0 \in G$, `walshPaleyReal1D n 0 = 1`. -/
@[simp, grind =]
lemma walshPaleyReal1D_zero_right (n : ℕ) : walshPaleyReal1D n 0 = 1 := by
  simp [walshPaleyReal1D_def]

/-- At frequency $0$, `walshPaley1D 0 g = 1`. -/
@[simp, grind =]
theorem walshPaley1D_zero (g : DyadicGroup) : walshPaley1D 0 g = 1 := by
  simp [walshPaley1D_def]

/-- At the identity $0 \in G$, `walshPaley1D n 0 = 1`. -/
@[simp, grind =]
theorem walshPaley1D_zero_right (n : ℕ) : walshPaley1D n 0 = 1 := by
  simp [walshPaley1D_def]

/-- At frequency $0$, `walshPaleyMulti d 0 g = 1`. -/
@[simp, grind =]
theorem walshPaleyMulti_zero (d : ℕ) (g : Fin d → DyadicGroup) : walshPaleyMulti d 0 g = 1 := by
  simp [walshPaleyMulti_def]

/-- At the identity $0 \in G^d$, `walshPaleyMulti d n 0 = 1`. -/
@[simp, grind =]
theorem walshPaleyMulti_zero_right (d : ℕ) (n : Fin d → ℕ) : walshPaleyMulti d n 0 = 1 := by
  simp [walshPaleyMulti_def]

private lemma neg_one_pow_mem_pair {R : Type*} [Ring R] (m : ℕ) :
    (-1 : R) ^ m = 1 ∨ (-1 : R) ^ m = -1 := by
  rcases Nat.even_or_odd m with hm | hm
  · exact Or.inl hm.neg_one_pow
  · exact Or.inr hm.neg_one_pow

/-- Every value of `walshPaleyReal1D` is either $1$ or $-1$. -/
theorem walshPaleyReal1D_mem_pair (n : ℕ) (g : DyadicGroup) :
    walshPaleyReal1D n g = 1 ∨ walshPaleyReal1D n g = -1 := by
  rw [walshPaleyReal1D_def, Finset.prod_pow_eq_pow_sum]
  exact neg_one_pow_mem_pair _

/-- Every value of `walshPaleyReal` is either $1$ or $-1$. -/
theorem walshPaleyReal_mem_pair (d : ℕ) (n : Fin d → ℕ) (g : Fin d → DyadicGroup) :
    walshPaleyReal d n g = 1 ∨ walshPaleyReal d n g = -1 := by
  classical
  rw [walshPaleyReal_def]
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | @insert l s hl ih =>
    rw [Finset.prod_insert hl]
    rcases walshPaleyReal1D_mem_pair (n l) (g l) with h1 | h1 <;>
      rcases ih with h2 | h2 <;> simp [h1, h2]

/-- Every 1D Walsh–Paley character has complex norm $1$. -/
@[simp, grind =]
theorem norm_walshPaley1D (n : ℕ) (g : DyadicGroup) : ‖walshPaley1D n g‖ = 1 := by
  rw [walshPaley1D_def, Complex.norm_real]
  rcases walshPaleyReal1D_mem_pair n g with h | h <;> simp [h]

/-- Every $d$-dimensional Walsh–Paley character has complex norm $1$. -/
@[simp, grind =]
theorem norm_walshPaleyMulti (d : ℕ) (n : Fin d → ℕ) (g : Fin d → DyadicGroup) :
    ‖walshPaleyMulti d n g‖ = 1 := by
  rw [walshPaleyMulti_eq_ofReal, Complex.norm_real]
  rcases walshPaleyReal_mem_pair d n g with h | h <;> simp [h]

/-- Complex conjugation fixes `walshPaley1D n g`. -/
@[simp, grind =]
theorem star_walshPaley1D (n : ℕ) (g : DyadicGroup) :
    star (walshPaley1D n g) = walshPaley1D n g := by
  simp [walshPaley1D_def]

/-- Complex conjugation fixes `walshPaleyMulti d n g`. -/
@[simp, grind =]
theorem star_walshPaleyMulti (d : ℕ) (n : Fin d → ℕ) (g : Fin d → DyadicGroup) :
    star (walshPaleyMulti d n g) = walshPaleyMulti d n g := by
  simp [walshPaleyMulti_eq_ofReal]

/-- Every 1D Walsh–Paley character is involutive: $W_n(g) W_n(g) = 1$. -/
@[simp, grind =]
theorem walshPaley1D_mul_self (n : ℕ) (g : DyadicGroup) :
    walshPaley1D n g * walshPaley1D n g = 1 := by
  rw [walshPaley1D_def, ← Complex.ofReal_mul]
  rcases walshPaleyReal1D_mem_pair n g with h | h <;> simp [h]

/-- Every $d$-dimensional Walsh–Paley character satisfies $W_n(g) W_n(g) = 1$. -/
@[simp, grind =]
theorem walshPaleyMulti_mul_self (d : ℕ) (n : Fin d → ℕ) (g : Fin d → DyadicGroup) :
    walshPaleyMulti d n g * walshPaleyMulti d n g = 1 := by
  rw [walshPaleyMulti_eq_ofReal, ← Complex.ofReal_mul]
  rcases walshPaleyReal_mem_pair d n g with h | h <;> simp [h]

private lemma zmod_two_sign_add (a b c : ZMod 2) :
    (-1 : ℂ) ^ (a.val * (b + c).val) = (-1 : ℂ) ^ (a.val * b.val) * (-1 : ℂ) ^ (a.val * c.val) := by
  have ha : a.val < 2 := ZMod.val_lt a
  have hb : b.val < 2 := ZMod.val_lt b
  have hc : c.val < 2 := ZMod.val_lt c
  rcases (by omega : a.val = 0 ∨ a.val = 1) with ha0 | ha1
  · simp [ha0]
  · have hbc : (b + c).val = (b.val + c.val) % 2 := ZMod.val_add b c
    rw [ha1, one_mul, one_mul, one_mul, hbc]
    rcases (by omega : b.val = 0 ∨ b.val = 1) with hb' | hb' <;>
      rcases (by omega : c.val = 0 ∨ c.val = 1) with hc' | hc' <;>
      simp [hb', hc']

/-- **1D Walsh–Paley Group Character Law**: $W_n(g + h) = W_n(g) W_n(h)$. -/
theorem walshPaley1D_add (n : ℕ) (g h : DyadicGroup) :
    walshPaley1D n (g + h) = walshPaley1D n g * walshPaley1D n h := by
  have hn : n < 2 ^ n := Nat.lt_two_pow_self
  rw [walshPaley1D_eq_prod_range hn, walshPaley1D_eq_prod_range hn,
    walshPaley1D_eq_prod_range hn, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ zmod_two_sign_add (dyadicDigit n k) (g k) (h k)

/-- **$d$-Dimensional Walsh–Paley Group Character Law**: $W_n(g + h) = W_n(g) W_n(h)$. -/
theorem walshPaleyMulti_add (d : ℕ) (n : Fin d → ℕ) (g h : Fin d → DyadicGroup) :
    walshPaleyMulti d n (g + h) = walshPaleyMulti d n g * walshPaleyMulti d n h := by
  simp_rw [walshPaleyMulti_def, Pi.add_apply, walshPaley1D_add, Finset.prod_mul_distrib]

private lemma dyadicDigit_xor (n m k : ℕ) :
    dyadicDigit (n ^^^ m) k = dyadicDigit n k + dyadicDigit m k := by
  rw [dyadicDigit_eq_ite_testBit, dyadicDigit_eq_ite_testBit, dyadicDigit_eq_ite_testBit,
    Nat.testBit_xor]
  cases n.testBit k <;> cases m.testBit k <;> decide

private lemma dyadicDigit_log_two {n : ℕ} (hne : n ≠ 0) :
    dyadicDigit n (Nat.log 2 n) = 1 := by
  have hlo : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hne
  have hhi : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have hpos : 0 < 2 ^ Nat.log 2 n := by positivity
  have hge1 : 1 ≤ n / 2 ^ Nat.log 2 n := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hlo)
  have hlt2 : n / 2 ^ Nat.log 2 n < 2 :=
    (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [pow_succ'] using hhi)
  have hdiv : n / 2 ^ Nat.log 2 n = 1 := by omega
  rw [dyadicDigit_def, hdiv]
  rfl

private lemma xor_lt_two_pow {n m M : ℕ} (hn : n < 2 ^ M) (hm : m < 2 ^ M) :
    n ^^^ m < 2 ^ M := by
  rcases eq_or_ne (n ^^^ m) 0 with h0 | hne
  · rw [h0]; positivity
  · rw [← Nat.log_lt_iff_lt_pow one_lt_two hne]
    by_contra hge
    have hge' : M ≤ Nat.log 2 (n ^^^ m) := not_lt.mp hge
    have hd : dyadicDigit (n ^^^ m) (Nat.log 2 (n ^^^ m)) = 1 := dyadicDigit_log_two hne
    have hpow : 2 ^ M ≤ 2 ^ Nat.log 2 (n ^^^ m) := Nat.pow_le_pow_right two_pos hge'
    rw [dyadicDigit_xor, dyadicDigit_of_lt_two_pow (hn.trans_le hpow),
      dyadicDigit_of_lt_two_pow (hm.trans_le hpow), add_zero] at hd
    exact zero_ne_one hd

private lemma nat_xor_eq_zero_iff {n m : ℕ} : n ^^^ m = 0 ↔ n = m := by
  refine ⟨fun h ↦ Nat.eq_of_testBit_eq fun j ↦ ?_, fun h ↦ by subst h; exact Nat.xor_self n⟩
  have htb : (n ^^^ m).testBit j = false := by simp [h]
  rw [Nat.testBit_xor] at htb
  rcases Bool.dichotomy (n.testBit j) with h1 | h1 <;>
    rcases Bool.dichotomy (m.testBit j) with h2 | h2 <;>
    simp [h1, h2] at htb ⊢

/-- **1D Walsh–Paley Index XOR Law**: $W_{n \oplus m}(g) = W_n(g) W_m(g)$. -/
theorem walshPaley1D_xor (n m : ℕ) (g : DyadicGroup) :
    walshPaley1D (n ^^^ m) g = walshPaley1D n g * walshPaley1D m g := by
  let M := max n m
  have hn : n < 2 ^ M :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (le_max_left n m))
  have hm : m < 2 ^ M :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (le_max_right n m))
  have hxor : n ^^^ m < 2 ^ M := xor_lt_two_pow hn hm
  rw [walshPaley1D_eq_prod_range hxor, walshPaley1D_eq_prod_range hn,
    walshPaley1D_eq_prod_range hm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [dyadicDigit_xor, mul_comm, zmod_two_sign_add (g k) (dyadicDigit n k) (dyadicDigit m k),
    mul_comm (g k).val, mul_comm (g k).val]

/-- **$d$-Dimensional Walsh–Paley Index XOR Law**: $W_{n \oplus m}(g) = W_n(g) W_m(g)$. -/
theorem walshPaleyMulti_xor (d : ℕ) (n m : Fin d → ℕ) (g : Fin d → DyadicGroup) :
    walshPaleyMulti d (fun l ↦ n l ^^^ m l) g = walshPaleyMulti d n g * walshPaleyMulti d m g := by
  simp_rw [walshPaleyMulti_def, walshPaley1D_xor, Finset.prod_mul_distrib]

private lemma two_pow_mul_add_eq_xor {r p q : ℕ} (hq : q < 2 ^ r) :
    2 ^ r * p + q = (2 ^ r * p) ^^^ q := by
  apply Nat.eq_of_testBit_eq fun j ↦ ?_
  have h0 : (0 : ℕ) < 2 ^ r := by positivity
  rw [Nat.testBit_xor, testBit_eq_decide_dyadicDigit, testBit_eq_decide_dyadicDigit,
    testBit_eq_decide_dyadicDigit, dyadicDigit_two_pow_mul_add hq]
  have hd_p : dyadicDigit (2 ^ r * p) j = if j < r then 0 else dyadicDigit p (j - r) := by
    simpa [dyadicDigit_zero_left] using dyadicDigit_two_pow_mul_add (r := r) (a := p) (b := 0) h0 j
  rw [hd_p]
  by_cases hj : j < r
  · simp [hj]
  · have hq_ge : q < 2 ^ j := hq.trans_le (Nat.pow_le_pow_right two_pos (not_lt.mp hj))
    simp [hj, dyadicDigit_of_lt_two_pow hq_ge]

/-- Disjoint-bit additivity for `walshPaley1D`: if $q < 2^r$, then
$W_{2^r p + q}(g) = W_{2^r p}(g) W_q(g)$. -/
theorem walshPaley1D_two_pow_mul_add {r p q : ℕ} (hq : q < 2 ^ r) (g : DyadicGroup) :
    walshPaley1D (2 ^ r * p + q) g = walshPaley1D (2 ^ r * p) g * walshPaley1D q g := by
  rw [two_pow_mul_add_eq_xor hq, walshPaley1D_xor]

/-- Coordinatewise disjoint-bit additivity for `walshPaleyMulti`: if $q_l < 2^{r_l}$ for all $l$,
then $W_{2^r p + q}(g) = W_{2^r p}(g) W_q(g)$. -/
theorem walshPaleyMulti_two_pow_mul_add {d : ℕ} {r p q : Fin d → ℕ}
    (hq : ∀ l, q l < 2 ^ (r l)) (g : Fin d → DyadicGroup) :
    walshPaleyMulti d (fun l ↦ 2 ^ (r l) * p l + q l) g =
      walshPaleyMulti d (fun l ↦ 2 ^ (r l) * p l) g * walshPaleyMulti d q g := by
  simp_rw [walshPaleyMulti_def, fun l ↦ walshPaley1D_two_pow_mul_add (hq l) (g l),
    Finset.prod_mul_distrib]

end Characters

/-! ### Section 2: Walsh–Hadamard Matrices, Scaling, and $L^2$ Orthonormality -/

section MatricesAndOrthogonality

/-- Real-valued rank-$k$ 1D discrete Walsh–Hadamard entry
$W_{n, m}^{(k)} = (-1)^{\sum_{j < k} n_j m_{k - 1 - j}}$. -/
def walshMatrixReal1D (k n m : ℕ) : ℝ :=
  (-1 : ℝ) ^ (∑ j ∈ Finset.range k, (dyadicDigit n j).val * (dyadicDigit m (k - 1 - j)).val)

/-- Definitional formula for `PaperLib.MeasureTheory.walshMatrixReal1D`. -/
lemma walshMatrixReal1D_def (k n m : ℕ) :
    walshMatrixReal1D k n m =
      (-1 : ℝ) ^ (∑ j ∈ Finset.range k,
        (dyadicDigit n j).val * (dyadicDigit m (k - 1 - j)).val) := by rfl

/-- Complex-valued rank-$k$ 1D discrete Walsh–Hadamard entry
$W_{n, m}^{(k)} = (-1)^{\sum_{j < k} n_j m_{k - 1 - j}}$. -/
def walshMatrix1D (k n m : ℕ) : ℂ :=
  (-1 : ℂ) ^ (∑ j ∈ Finset.range k, (dyadicDigit n j).val * (dyadicDigit m (k - 1 - j)).val)

/-- Definitional formula for `PaperLib.MeasureTheory.walshMatrix1D`. -/
lemma walshMatrix1D_def (k n m : ℕ) :
    walshMatrix1D k n m =
      (-1 : ℂ) ^ (∑ j ∈ Finset.range k,
        (dyadicDigit n j).val * (dyadicDigit m (k - 1 - j)).val) := by rfl

/-- `walshMatrix1D k n m` is the coercion to $\mathbb{C}$ of `walshMatrixReal1D k n m`. -/
lemma walshMatrix1D_eq_ofReal (k n m : ℕ) :
    walshMatrix1D k n m = (walshMatrixReal1D k n m : ℂ) := by
  simp [walshMatrix1D_def, walshMatrixReal1D_def]

/-- Real-valued rank-$k$ $d$-dimensional discrete Walsh–Hadamard entry
$W_{n, m}^{(k)} = \prod_{l < d} W_{n_l, m_l}^{(k)}$. -/
def walshMatrixReal (d k : ℕ) (n m : Fin d → ℕ) : ℝ :=
  ∏ l : Fin d, walshMatrixReal1D k (n l) (m l)

/-- Definitional formula for `PaperLib.MeasureTheory.walshMatrixReal`. -/
lemma walshMatrixReal_def (d k : ℕ) (n m : Fin d → ℕ) :
    walshMatrixReal d k n m = ∏ l : Fin d, walshMatrixReal1D k (n l) (m l) := by rfl

/-- Complex-valued rank-$k$ $d$-dimensional discrete Walsh–Hadamard entry
$W_{n, m}^{(k)} = \prod_{l < d} W_{n_l, m_l}^{(k)}$. -/
def walshMatrix (d k : ℕ) (n m : Fin d → ℕ) : ℂ :=
  ∏ l : Fin d, walshMatrix1D k (n l) (m l)

/-- Definitional formula for `PaperLib.MeasureTheory.walshMatrix`. -/
lemma walshMatrix_def (d k : ℕ) (n m : Fin d → ℕ) :
    walshMatrix d k n m = ∏ l : Fin d, walshMatrix1D k (n l) (m l) := by rfl

/-- `walshMatrix d k n m` is the coercion to $\mathbb{C}$ of `walshMatrixReal d k n m`. -/
lemma walshMatrix_eq_ofReal (d k : ℕ) (n m : Fin d → ℕ) :
    walshMatrix d k n m = (walshMatrixReal d k n m : ℂ) := by
  simp [walshMatrix_def, walshMatrixReal_def, walshMatrix1D_eq_ofReal]

/-- Every entry of `walshMatrixReal1D` is either $1$ or $-1$. -/
theorem walshMatrixReal1D_mem_pair (k n m : ℕ) :
    walshMatrixReal1D k n m = 1 ∨ walshMatrixReal1D k n m = -1 :=
  neg_one_pow_mem_pair _

/-- Every entry of `walshMatrixReal` is either $1$ or $-1$. -/
theorem walshMatrixReal_mem_pair (d k : ℕ) (n m : Fin d → ℕ) :
    walshMatrixReal d k n m = 1 ∨ walshMatrixReal d k n m = -1 := by
  rw [walshMatrixReal_def]
  simp_rw [walshMatrixReal1D_def, Finset.prod_pow_eq_pow_sum]
  exact neg_one_pow_mem_pair _

/-- Every entry of `walshMatrix1D` squares to $1$. -/
@[simp, grind =]
theorem walshMatrix1D_mul_self (k n m : ℕ) :
    walshMatrix1D k n m * walshMatrix1D k n m = 1 := by
  rw [walshMatrix1D_eq_ofReal, ← Complex.ofReal_mul]
  rcases walshMatrixReal1D_mem_pair k n m with h | h <;> simp [h]

/-- Every entry of `walshMatrix` squares to $1$. -/
@[simp, grind =]
theorem walshMatrix_mul_self (d k : ℕ) (n m : Fin d → ℕ) :
    walshMatrix d k n m * walshMatrix d k n m = 1 := by
  rw [walshMatrix_eq_ofReal, ← Complex.ofReal_mul]
  rcases walshMatrixReal_mem_pair d k n m with h | h <;> simp [h]

/-- **1D Cube Constancy**: for $n < 2^k$ and $g \in I(k, m)$, $W_n(g) = W_{n, m}^{(k)}$. -/
theorem walshPaley1D_eq_walshMatrix1D_of_mem {k n m : ℕ} (hn : n < 2 ^ k) {g : DyadicGroup}
    (hg : g ∈ dyadicGroupInterval k m) :
    walshPaley1D n g = walshMatrix1D k n m := by
  rw [walshPaley1D_eq_prod_range hn, Finset.prod_pow_eq_pow_sum, walshMatrix1D_def]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [mem_dyadicGroupInterval.mp hg j (Finset.mem_range.mp hj)]

/-- **$d$-Dimensional Cube Constancy**: if $n_l < 2^k$ for all $l$ and $g \in \Delta(k, m)$, then
$W_n(g) = W_{n, m}^{(k)}$. -/
theorem walshPaleyMulti_eq_walshMatrix_of_mem {d k : ℕ} {n m : Fin d → ℕ}
    (hn : ∀ l, n l < 2 ^ k) {g : Fin d → DyadicGroup} (hg : g ∈ dyadicGroupCube d k m) :
    walshPaleyMulti d n g = walshMatrix d k n m := by
  rw [walshPaleyMulti_def, walshMatrix_def]
  exact Finset.prod_congr rfl fun l _ ↦
    walshPaley1D_eq_walshMatrix1D_of_mem (hn l) (mem_dyadicGroupCube.mp hg l)

private lemma continuous_prod_finset {X α R : Type*} [TopologicalSpace X] [CommMonoid R]
    [TopologicalSpace R] [ContinuousMul R] (s : Finset α) (f : α → X → R)
    (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous fun x ↦ ∏ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_sum_finset {X α R : Type*} [TopologicalSpace X] [AddCommMonoid R]
    [TopologicalSpace R] [ContinuousAdd R] (s : Finset α) (f : α → X → R)
    (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous fun x ↦ ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Continuity of `walshPaleyReal1D n : DyadicGroup → ℝ`. -/
@[fun_prop]
theorem continuous_walshPaleyReal1D (n : ℕ) : Continuous (walshPaleyReal1D n) := by
  unfold walshPaleyReal1D
  refine continuous_prod_finset _ _ fun k _ ↦ ?_
  exact (continuous_of_discreteTopology
    (f := fun a : ZMod 2 ↦ (-1 : ℝ) ^ ((dyadicDigit n k).val * a.val))).comp (continuous_apply k)

/-- Continuity of `walshPaley1D n : DyadicGroup → ℂ`. -/
@[fun_prop]
theorem continuous_walshPaley1D (n : ℕ) : Continuous (walshPaley1D n) :=
  Complex.continuous_ofReal.comp (continuous_walshPaleyReal1D n)

/-- Continuity of `walshPaleyMulti d n : (Fin d → DyadicGroup) → ℂ`. -/
@[fun_prop]
theorem continuous_walshPaleyMulti (d : ℕ) (n : Fin d → ℕ) : Continuous (walshPaleyMulti d n) := by
  unfold walshPaleyMulti
  exact continuous_prod_finset _ _ fun l _ ↦
    (continuous_walshPaley1D (n l)).comp (continuous_apply l)

/-- Borel measurability of `walshPaley1D n`. -/
@[fun_prop]
lemma measurable_walshPaley1D (n : ℕ) : Measurable (walshPaley1D n) :=
  (continuous_walshPaley1D n).measurable

/-- Borel measurability of `walshPaleyMulti d n`. -/
@[fun_prop]
lemma measurable_walshPaleyMulti (d : ℕ) (n : Fin d → ℕ) : Measurable (walshPaleyMulti d n) :=
  (continuous_walshPaleyMulti d n).measurable

/-- Integrability of `walshPaley1D n` with respect to `dyadicGroupHaar1D`. -/
theorem integrable_walshPaley1D (n : ℕ) : Integrable (walshPaley1D n) dyadicGroupHaar1D :=
  (continuous_walshPaley1D n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Integrability of `walshPaleyMulti d n` with respect to `dyadicGroupHaar d`. -/
theorem integrable_walshPaleyMulti (d : ℕ) (n : Fin d → ℕ) :
    Integrable (walshPaleyMulti d n) (dyadicGroupHaar d) :=
  (continuous_walshPaleyMulti d n).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Symmetry of the 1D discrete Walsh–Hadamard matrix: $W_{n, m}^{(k)} = W_{m, n}^{(k)}$. -/
theorem walshMatrix1D_comm (k n m : ℕ) : walshMatrix1D k n m = walshMatrix1D k m n := by
  rw [walshMatrix1D_def, walshMatrix1D_def]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hlt : j < k := Finset.mem_range.mp hj
  rw [show k - 1 - (k - 1 - j) = j by omega, mul_comm]

/-- Symmetry of the $d$-dimensional discrete Walsh–Hadamard matrix:
$W_{n, m}^{(k)} = W_{m, n}^{(k)}$. -/
theorem walshMatrix_comm (d k : ℕ) (n m : Fin d → ℕ) :
    walshMatrix d k n m = walshMatrix d k m n := by
  simp_rw [walshMatrix_def, walshMatrix1D_comm]

/-- **1D Dyadic Scaling of Walsh–Hadamard Entries**: for $m' < 2^r$ and arbitrary
$m, p \in \mathbb{N}$, $W_{2^r p, 2^r m + m'}^{(2r)} = W_{p, m'}^{(r)}$. -/
theorem walshMatrix1D_two_mul_scaling {r m' : ℕ} (m p : ℕ) (hm' : m' < 2 ^ r) :
    walshMatrix1D (2 * r) (2 ^ r * p) (2 ^ r * m + m') = walshMatrix1D r p m' := by
  have h0 : (0 : ℕ) < 2 ^ r := by positivity
  rw [walshMatrix1D_def, walshMatrix1D_def, two_mul, Finset.sum_range_add]
  have hfirst : ∑ j ∈ Finset.range r,
      (dyadicDigit (2 ^ r * p) j).val *
        (dyadicDigit (2 ^ r * m + m') (r + r - 1 - j)).val = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < r := Finset.mem_range.mp hj
    have hd : dyadicDigit (2 ^ r * p) j = 0 := by
      simpa [hj_lt] using dyadicDigit_two_pow_mul_add (r := r) (a := p) (b := 0) h0 j
    simp [hd]
  rw [hfirst, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < r := Finset.mem_range.mp hi
  have hd_p : dyadicDigit (2 ^ r * p) (r + i) = dyadicDigit p i := by
    have := dyadicDigit_two_pow_mul_add (r := r) (a := p) (b := 0) h0 (r + i)
    simpa [show ¬ r + i < r by omega] using this
  have hidx : r + r - 1 - (r + i) = r - 1 - i := by omega
  have hlt' : r - 1 - i < r := by omega
  have hd_m : dyadicDigit (2 ^ r * m + m') (r - 1 - i) = dyadicDigit m' (r - 1 - i) := by
    simpa [hlt'] using dyadicDigit_two_pow_mul_add hm' (r - 1 - i)
  rw [hd_p, hidx, hd_m]

/-- **$d$-Dimensional Dyadic Scaling of Walsh–Hadamard Entries**: for $m'_l < 2^r$ and arbitrary
$m, p : \mathrm{Fin}\,d \to \mathbb{N}$, $W_{2^r p, 2^r m + m'}^{(2r)} = W_{p, m'}^{(r)}$. -/
theorem walshMatrix_two_mul_scaling {d r : ℕ} {m' : Fin d → ℕ} (m p : Fin d → ℕ)
    (hm' : ∀ l, m' l < 2 ^ r) :
    walshMatrix d (2 * r) (fun l ↦ 2 ^ r * p l) (fun l ↦ 2 ^ r * m l + m' l) =
      walshMatrix d r p m' := by
  rw [walshMatrix_def, walshMatrix_def]
  exact Finset.prod_congr rfl fun l _ ↦ walshMatrix1D_two_mul_scaling (m l) (p l) (hm' l)

/-- **$d$-Dimensional Dyadic Scaling on Subcubes**: for $m'_l, p_l < 2^r$, arbitrary
$m : \mathrm{Fin}\,d \to \mathbb{N}$, and $g \in \Delta(2r, 2^r m + m')$,
$W_{2^r p}(g) = W_{p, m'}^{(r)}$. -/
theorem walshPaleyMulti_two_mul_scaling_of_mem {d r : ℕ} {m' p : Fin d → ℕ} (m : Fin d → ℕ)
    (hm' : ∀ l, m' l < 2 ^ r) (hp : ∀ l, p l < 2 ^ r)
    {g : Fin d → DyadicGroup} (hg : g ∈ dyadicGroupCube d (2 * r) (fun l ↦ 2 ^ r * m l + m' l)) :
    walshPaleyMulti d (fun l ↦ 2 ^ r * p l) g = walshMatrix d r p m' := by
  have hp2 : ∀ l, 2 ^ r * p l < 2 ^ (2 * r) := fun l ↦ by
    rw [two_mul, pow_add]; exact Nat.mul_lt_mul_of_pos_left (hp l) (by positivity)
  rw [walshPaleyMulti_eq_walshMatrix_of_mem hp2 hg, walshMatrix_two_mul_scaling m p hm']

/-- Integral of `walshPaley1D n` over `dyadicGroupInterval k m` when $n < 2^k$. -/
theorem setIntegral_walshPaley1D_dyadicGroupInterval_of_lt {k n m : ℕ} (hn : n < 2 ^ k) :
    ∫ g in dyadicGroupInterval k m, walshPaley1D n g ∂dyadicGroupHaar1D =
      ((2 : ℂ) ^ k)⁻¹ * walshMatrix1D k n m := by
  have hcongr : EqOn (walshPaley1D n) (fun _ ↦ walshMatrix1D k n m) (dyadicGroupInterval k m) :=
    fun g hg ↦ walshPaley1D_eq_walshMatrix1D_of_mem hn hg
  rw [setIntegral_congr_fun (measurableSet_dyadicGroupInterval k m) hcongr, setIntegral_const,
    Measure.real, dyadicGroupHaar1D_dyadicGroupInterval, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, Complex.real_smul]
  push_cast
  rfl

/-- Integral of `walshPaley1D n` over `dyadicGroupInterval k m` vanishes when $2^k \le n$. -/
theorem setIntegral_walshPaley1D_dyadicGroupInterval_of_le {k n m : ℕ} (hn : 2 ^ k ≤ n) :
    ∫ g in dyadicGroupInterval k m, walshPaley1D n g ∂dyadicGroupHaar1D = 0 := by
  have hne : n ≠ 0 := by
    have : 0 < 2 ^ k := by positivity
    omega
  let j₀ := Nat.log 2 n
  have hj₀_ge : k ≤ j₀ := Nat.le_log_of_pow_le one_lt_two hn
  have hd : dyadicDigit n j₀ = 1 := dyadicDigit_log_two hne
  let e := dyadicBasis j₀
  have hWe : walshPaley1D n e = -1 := by
    have hn_lt : n < 2 ^ (j₀ + 1) := Nat.lt_pow_succ_log_self one_lt_two n
    rw [walshPaley1D_eq_prod_range hn_lt, Finset.prod_eq_single j₀]
    · have he1 : e j₀ = 1 := dyadicBasis_self j₀
      rw [hd, he1, ZMod.val_one, one_mul, pow_one]
    · intro j _ hne_j
      have he0 : e j = 0 := dyadicBasis_of_ne hne_j
      rw [he0, ZMod.val_zero, mul_zero, pow_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self j₀)) hnot
  have hpre : (e + ·) ⁻¹' dyadicGroupInterval k m = dyadicGroupInterval k m := by
    ext g
    simp only [mem_preimage, mem_dyadicGroupInterval, Pi.add_apply]
    refine forall₂_congr fun t ht ↦ ?_
    have hne_t : t ≠ j₀ := by omega
    have he0 : e t = 0 := dyadicBasis_of_ne hne_t
    rw [he0, zero_add]
  let I := ∫ g in dyadicGroupInterval k m, walshPaley1D n g ∂dyadicGroupHaar1D
  have hshift : I = -I := by
    have hmap : dyadicGroupHaar1D.map (e + ·) = dyadicGroupHaar1D := map_add_left_eq_self _ e
    have haesm : AEStronglyMeasurable (walshPaley1D n) (dyadicGroupHaar1D.map (e + ·)) :=
      (continuous_walshPaley1D n).aestronglyMeasurable
    calc
      I = ∫ g in dyadicGroupInterval k m, walshPaley1D n g ∂(dyadicGroupHaar1D.map (e + ·)) := by
        rw [hmap]
      _ = ∫ g in (e + ·) ⁻¹' dyadicGroupInterval k m,
            walshPaley1D n (e + g) ∂dyadicGroupHaar1D := by
        rw [setIntegral_map (measurableSet_dyadicGroupInterval k m) haesm
          (measurable_const_add e).aemeasurable]
      _ = ∫ g in dyadicGroupInterval k m, (-1 : ℂ) * walshPaley1D n g ∂dyadicGroupHaar1D := by
        rw [hpre]
        refine setIntegral_congr_fun (measurableSet_dyadicGroupInterval k m) fun g _ ↦ ?_
        rw [walshPaley1D_add, hWe]
      _ = -I := by rw [integral_const_mul, neg_one_mul]
  have h2 : (2 : ℂ) * I = 0 := by linear_combination hshift
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Exact piecewise evaluation of $\int_{I(k, m)} W_n\,d\mu_1$ for arbitrary
$k, n, m \in \mathbb{N}$. -/
theorem setIntegral_walshPaley1D_dyadicGroupInterval (k n m : ℕ) :
    ∫ g in dyadicGroupInterval k m, walshPaley1D n g ∂dyadicGroupHaar1D =
      if n < 2 ^ k then ((2 : ℂ) ^ k)⁻¹ * walshMatrix1D k n m else 0 := by
  split_ifs with hn
  · exact setIntegral_walshPaley1D_dyadicGroupInterval_of_lt hn
  · exact setIntegral_walshPaley1D_dyadicGroupInterval_of_le (not_lt.mp hn)

private lemma setIntegral_prod_dyadicGroupCube {d k : ℕ} (m : Fin d → ℕ)
    (f : Fin d → DyadicGroup → ℂ) :
    ∫ g in dyadicGroupCube d k m, (∏ l : Fin d, f l (g l)) ∂dyadicGroupHaar d =
      ∏ l : Fin d, ∫ x in dyadicGroupInterval k (m l), f l x ∂dyadicGroupHaar1D := by
  rw [dyadicGroupHaar_def, dyadicGroupCube_eq_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod f

/-- Integral of `walshPaleyMulti d n` over `dyadicGroupCube d k m` when $n_l < 2^k$ for all $l$. -/
theorem setIntegral_walshPaleyMulti_dyadicGroupCube_of_lt {d k : ℕ} {n m : Fin d → ℕ}
    (hn : ∀ l, n l < 2 ^ k) :
    ∫ g in dyadicGroupCube d k m, walshPaleyMulti d n g ∂dyadicGroupHaar d =
      ((2 : ℂ) ^ (k * d))⁻¹ * walshMatrix d k n m := by
  simp_rw [walshPaleyMulti_def]
  rw [setIntegral_prod_dyadicGroupCube, walshMatrix_def]
  simp_rw [fun l ↦ setIntegral_walshPaley1D_dyadicGroupInterval_of_lt (hn l),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← inv_pow,
    ← pow_mul]

/-- Integral of `walshPaleyMulti d n` over `dyadicGroupCube d k m` vanishes when $2^k \le n_l$
for some coordinate $l$. -/
theorem setIntegral_walshPaleyMulti_dyadicGroupCube_of_exists_le {d k : ℕ} {n : Fin d → ℕ}
    (m : Fin d → ℕ) (hn : ∃ l, 2 ^ k ≤ n l) :
    ∫ g in dyadicGroupCube d k m, walshPaleyMulti d n g ∂dyadicGroupHaar d = 0 := by
  obtain ⟨l₀, hl₀⟩ := hn
  simp_rw [walshPaleyMulti_def]
  rw [setIntegral_prod_dyadicGroupCube]
  exact Finset.prod_eq_zero (Finset.mem_univ l₀)
    (setIntegral_walshPaley1D_dyadicGroupInterval_of_le hl₀)

/-- Exact piecewise evaluation of $\int_{\Delta(k, m)} W_n\,d\mu_d$ for arbitrary $d, k, n, m$. -/
theorem setIntegral_walshPaleyMulti_dyadicGroupCube (d k : ℕ) (n m : Fin d → ℕ) :
    ∫ g in dyadicGroupCube d k m, walshPaleyMulti d n g ∂dyadicGroupHaar d =
      if ∀ l, n l < 2 ^ k then ((2 : ℂ) ^ (k * d))⁻¹ * walshMatrix d k n m else 0 := by
  split_ifs with hn
  · exact setIntegral_walshPaleyMulti_dyadicGroupCube_of_lt hn
  · push Not at hn
    exact setIntegral_walshPaleyMulti_dyadicGroupCube_of_exists_le m hn

/-- Global integral of `walshPaley1D n` over `DyadicGroup`: $1$ if $n = 0$ and $0$ otherwise. -/
theorem integral_walshPaley1D (n : ℕ) :
    ∫ g, walshPaley1D n g ∂dyadicGroupHaar1D = if n = 0 then 1 else 0 := by
  have h := setIntegral_walshPaley1D_dyadicGroupInterval 0 n 0
  rw [dyadicGroupInterval_zero, Measure.restrict_univ] at h
  rw [h]
  rcases eq_or_ne n 0 with rfl | hne
  · simp [walshMatrix1D_def]
  · simp [hne, show ¬ n < 1 by omega]

/-- Global integral of `walshPaleyMulti d n` over `Fin d → DyadicGroup`: $1$ if $n = 0$ and $0$
otherwise. -/
theorem integral_walshPaleyMulti (d : ℕ) (n : Fin d → ℕ) :
    ∫ g, walshPaleyMulti d n g ∂dyadicGroupHaar d = if n = 0 then 1 else 0 := by
  have h := setIntegral_walshPaleyMulti_dyadicGroupCube d 0 n 0
  rw [dyadicGroupCube_zero, Measure.restrict_univ] at h
  rw [h]
  by_cases hn0 : n = 0
  · subst hn0; simp [walshMatrix_def, walshMatrix1D_def]
  · have hnot : ¬ ∀ l, n l < 2 ^ 0 := by
      intro hall
      apply hn0
      ext l
      have hl : n l < 1 := hall l
      simp only [Pi.zero_apply]
      omega
    rw [ite_eq_right_iff.mpr fun h' ↦ (hnot h').elim,
      ite_eq_right_iff.mpr fun h' ↦ (hn0 h').elim]

/-- **$L^2(G^d, \mu)$ Orthogonality of Walsh–Paley Characters**:
$\int_{G^d} W_n(g) W_m(g)\,d\mu(g) = \delta_{n, m}$. -/
theorem integral_walshPaleyMulti_mul (d : ℕ) (n m : Fin d → ℕ) :
    ∫ g, walshPaleyMulti d n g * walshPaleyMulti d m g ∂dyadicGroupHaar d =
      if n = m then 1 else 0 := by
  have heq : (fun g ↦ walshPaleyMulti d n g * walshPaleyMulti d m g) =
      walshPaleyMulti d (fun l ↦ n l ^^^ m l) := funext fun g ↦ (walshPaleyMulti_xor d n m g).symm
  rw [heq, integral_walshPaleyMulti]
  have hiff : (fun l ↦ n l ^^^ m l) = 0 ↔ n = m := by
    simp [funext_iff, nat_xor_eq_zero_iff]
  simp [hiff]

/-- **$L^2(G^d, \mu)$ Hermitian Orthogonality of Walsh–Paley Characters**:
$\int_{G^d} W_n(g) \overline{W_m(g)}\,d\mu(g) = \delta_{n, m}$. -/
theorem integral_walshPaleyMulti_mul_star (d : ℕ) (n m : Fin d → ℕ) :
    ∫ g, walshPaleyMulti d n g * star (walshPaleyMulti d m g) ∂dyadicGroupHaar d =
      if n = m then 1 else 0 := by
  simp_rw [star_walshPaleyMulti]
  exact integral_walshPaleyMulti_mul d n m

/-- **1D Discrete Walsh–Hadamard Orthogonality**: for $m, p < 2^k$,
$\sum_{m' < 2^k} W_{m, m'}^{(k)} W_{p, m'}^{(k)} = 2^k \delta_{m, p}$. -/
theorem sum_walshMatrix1D_mul {k m p : ℕ} (hm : m < 2 ^ k) (hp : p < 2 ^ k) :
    ∑ m' ∈ Finset.range (2 ^ k), walshMatrix1D k m m' * walshMatrix1D k p m' =
      if m = p then (2 : ℂ) ^ k else 0 := by
  have huniv : (Set.univ : Set DyadicGroup) =
      ⋃ m' : Fin (2 ^ k), dyadicGroupInterval k m'.1 := by
    ext g
    simp only [mem_univ, mem_iUnion, true_iff]
    exact ⟨⟨dyadicPrefixIndex k g, dyadicPrefixIndex_lt k g⟩,
      self_mem_dyadicGroupInterval_dyadicPrefixIndex k g⟩
  have hdisj : Pairwise fun a b : Fin (2 ^ k) ↦
      Disjoint (dyadicGroupInterval k a.1) (dyadicGroupInterval k b.1) := by
    intro a b hne
    rw [Set.disjoint_left]
    intro g hga hgb
    have ha := (mem_dyadicGroupInterval_iff_dyadicPrefixIndex_eq a.2 g).mp hga
    have hb := (mem_dyadicGroupInterval_iff_dyadicPrefixIndex_eq b.2 g).mp hgb
    exact hne (Fin.ext (ha.symm.trans hb))
  have hint_prod : Integrable (fun g ↦ walshPaley1D m g * walshPaley1D p g) dyadicGroupHaar1D := by
    have heq : (fun g ↦ walshPaley1D m g * walshPaley1D p g) = walshPaley1D (m ^^^ p) :=
      funext fun g ↦ (walshPaley1D_xor m p g).symm
    rw [heq]; exact integrable_walshPaley1D _
  have hint_ortho : ∫ g, walshPaley1D m g * walshPaley1D p g ∂dyadicGroupHaar1D =
      if m = p then 1 else 0 := by
    have heq : (fun g ↦ walshPaley1D m g * walshPaley1D p g) = walshPaley1D (m ^^^ p) :=
      funext fun g ↦ (walshPaley1D_xor m p g).symm
    rw [heq, integral_walshPaley1D]
    simp [nat_xor_eq_zero_iff]
  have hdecomp : ∫ g, walshPaley1D m g * walshPaley1D p g ∂dyadicGroupHaar1D =
      ((2 : ℂ) ^ k)⁻¹ *
        ∑ m' ∈ Finset.range (2 ^ k), walshMatrix1D k m m' * walshMatrix1D k p m' := by
    rw [← setIntegral_univ (μ := dyadicGroupHaar1D), huniv,
      integral_iUnion_fintype (fun a : Fin (2 ^ k) ↦ measurableSet_dyadicGroupInterval k a.1)
        hdisj (fun _ ↦ hint_prod.integrableOn)]
    have hterm : ∀ a : Fin (2 ^ k),
        ∫ g in dyadicGroupInterval k a.1, walshPaley1D m g * walshPaley1D p g ∂dyadicGroupHaar1D =
          ((2 : ℂ) ^ k)⁻¹ * (walshMatrix1D k m a.1 * walshMatrix1D k p a.1) := fun a ↦ by
      have hc : EqOn (fun g ↦ walshPaley1D m g * walshPaley1D p g)
          (fun _ ↦ walshMatrix1D k m a.1 * walshMatrix1D k p a.1) (dyadicGroupInterval k a.1) :=
        fun g hg ↦ by
          dsimp only
          rw [walshPaley1D_eq_walshMatrix1D_of_mem hm hg,
            walshPaley1D_eq_walshMatrix1D_of_mem hp hg]
      rw [setIntegral_congr_fun (measurableSet_dyadicGroupInterval k a.1) hc, setIntegral_const,
        Measure.real, dyadicGroupHaar1D_dyadicGroupInterval, ENNReal.toReal_inv,
        ENNReal.toReal_pow, ENNReal.toReal_ofNat, Complex.real_smul]
      push_cast; rfl
    simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range
      (fun m' ↦ walshMatrix1D k m m' * walshMatrix1D k p m') (2 ^ k)]
  rw [hint_ortho] at hdecomp
  have h2k : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  calc
    ∑ m' ∈ Finset.range (2 ^ k), walshMatrix1D k m m' * walshMatrix1D k p m'
      = (2 : ℂ) ^ k * (((2 : ℂ) ^ k)⁻¹ *
          ∑ m' ∈ Finset.range (2 ^ k), walshMatrix1D k m m' * walshMatrix1D k p m') := by
        rw [← mul_assoc, mul_inv_cancel₀ h2k, one_mul]
    _ = (2 : ℂ) ^ k * (if m = p then 1 else 0) := by rw [← hdecomp]
    _ = if m = p then (2 : ℂ) ^ k else 0 := by split_ifs <;> simp

/-- **$d$-Dimensional Discrete Walsh–Hadamard Orthogonality**: for $m_l < 2^k$ and $p_l < 2^k$,
$\sum_{m' < 2^k \mathbf{1}} W_{m, m'}^{(k)} W_{p, m'}^{(k)} = 2^{kd} \delta_{m, p}$. -/
theorem sum_walshMatrix_mul {d k : ℕ} {m p : Fin d → ℕ}
    (hm : ∀ l, m l < 2 ^ k) (hp : ∀ l, p l < 2 ^ k) :
    ∑ m' ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ k)),
        walshMatrix d k m m' * walshMatrix d k p m' =
      if m = p then (2 : ℂ) ^ (k * d) else 0 := by
  have hprod : ∀ m' : Fin d → ℕ,
      walshMatrix d k m m' * walshMatrix d k p m' =
        ∏ l : Fin d, (walshMatrix1D k (m l) (m' l) * walshMatrix1D k (p l) (m' l)) := fun m' ↦ by
    rw [walshMatrix_def, walshMatrix_def, Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Finset.prod_univ_sum (fun _ : Fin d ↦ Finset.range (2 ^ k))
    (fun l j ↦ walshMatrix1D k (m l) j * walshMatrix1D k (p l) j)]
  simp_rw [fun l ↦ sum_walshMatrix1D_mul (hm l) (hp l)]
  by_cases hmp : m = p
  · subst hmp
    simp [Finset.prod_const, pow_mul]
  · simp only [hmp, ↓reduceIte]
    obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hmp
    exact Finset.prod_eq_zero (Finset.mem_univ l₀) (by simp [hl₀])

/-- Every Walsh–Paley character belongs to $L^p(G^d, \mu)$ for every $p \in [0, \infty]$. -/
theorem memLp_walshPaleyMulti (d : ℕ) (n : Fin d → ℕ) (p : ℝ≥0∞) :
    MemLp (walshPaleyMulti d n) p (dyadicGroupHaar d) :=
  (continuous_walshPaleyMulti d n).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The $n$-th Walsh–Paley character as an element of $L^2(G^d, \mu)$. -/
noncomputable def walshPaleyMultiLp (d : ℕ) (n : Fin d → ℕ) : Lp ℂ 2 (dyadicGroupHaar d) :=
  (memLp_walshPaleyMulti d n 2).toLp (walshPaleyMulti d n)

/-- Definitional formula for `PaperLib.MeasureTheory.walshPaleyMultiLp`. -/
lemma walshPaleyMultiLp_def (d : ℕ) (n : Fin d → ℕ) :
    walshPaleyMultiLp d n = (memLp_walshPaleyMulti d n 2).toLp (walshPaleyMulti d n) := by rfl

/-- Almost-everywhere evaluation of `walshPaleyMultiLp d n` recovers `walshPaleyMulti d n`. -/
lemma coeFn_walshPaleyMultiLp (d : ℕ) (n : Fin d → ℕ) :
    (walshPaleyMultiLp d n : (Fin d → DyadicGroup) → ℂ) =ᵐ[dyadicGroupHaar d] walshPaleyMulti d n :=
  (memLp_walshPaleyMulti d n 2).coeFn_toLp

/-- **$L^2(G^d, \mu)$ Orthonormality of Walsh–Paley Characters**: the family `walshPaleyMultiLp d`
is orthonormal over $\mathbb{C}$ in `Lp ℂ 2 (dyadicGroupHaar d)`. -/
theorem orthonormal_walshPaleyMultiLp (d : ℕ) : Orthonormal ℂ (walshPaleyMultiLp d) := by
  rw [orthonormal_iff_ite]
  intro n m
  rw [L2.inner_def]
  have hae : (fun g ↦ inner ℂ ((walshPaleyMultiLp d n) g) ((walshPaleyMultiLp d m) g))
      =ᵐ[dyadicGroupHaar d] fun g ↦ walshPaleyMulti d m g * star (walshPaleyMulti d n g) := by
    filter_upwards [coeFn_walshPaleyMultiLp d n, coeFn_walshPaleyMultiLp d m] with g hgn hgm
    rw [hgn, hgm, RCLike.inner_apply, RCLike.conj_eq_iff_re.mpr]
    · rw [star_walshPaleyMulti]
    · simp [walshPaleyMulti_eq_ofReal]
  rw [integral_congr_ae hae, integral_walshPaleyMulti_mul_star]
  by_cases hnm : n = m
  · subst hnm; simp
  · have hmn : m ≠ n := Ne.symm hnm
    simp [hnm, hmn]

private def walshContinuousMap (d : ℕ) (n : Fin d → ℕ) : C(Fin d → DyadicGroup, ℂ) :=
  ⟨walshPaleyMulti d n, continuous_walshPaleyMulti d n⟩

private lemma toLp_walshContinuousMap (d : ℕ) (n : Fin d → ℕ) :
    ContinuousMap.toLp (E := ℂ) 2 (dyadicGroupHaar d) ℂ (walshContinuousMap d n) =
      walshPaleyMultiLp d n := by
  apply Lp.ext
  exact (ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := dyadicGroupHaar d) (𝕜 := ℂ)
    (walshContinuousMap d n)).trans (coeFn_walshPaleyMultiLp d n).symm

/-- Topological density of the $\mathbb{C}$-linear span of `walshPaleyMultiLp d` in
`Lp ℂ 2 (dyadicGroupHaar d)`. -/
theorem dense_span_walshPaleyMultiLp (d : ℕ) :
    ⊤ ≤ (Submodule.span ℂ (Set.range (walshPaleyMultiLp d))).topologicalClosure := by
  let S : Set C(Fin d → DyadicGroup, ℂ) := Set.range (walshContinuousMap d)
  have h1_mem : (1 : C(Fin d → DyadicGroup, ℂ)) ∈ Submodule.span ℂ S := by
    refine Submodule.subset_span ⟨0, ?_⟩
    ext g; exact walshPaleyMulti_zero d g
  let A : StarSubalgebra ℂ C(Fin d → DyadicGroup, ℂ) :=
    { toSubalgebra :=
      { toSubsemiring :=
        { toSubmonoid :=
          { carrier := Submodule.span ℂ S
            one_mem' := h1_mem
            mul_mem' := by
              intro f₁ f₂ hf₁ hf₂
              refine Submodule.span_induction ?_ ?_ ?_ ?_ hf₁
              · rintro _ ⟨n, rfl⟩
                refine Submodule.span_induction ?_ ?_ ?_ ?_ hf₂
                · rintro _ ⟨m, rfl⟩
                  refine Submodule.subset_span ⟨fun l ↦ n l ^^^ m l, ?_⟩
                  ext g; exact walshPaleyMulti_xor d n m g
                · simp
                · intro x y _ _ hx hy; rw [mul_add]; exact add_mem hx hy
                · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
              · simp
              · intro x y _ _ hx hy; rw [add_mul]; exact add_mem hx hy
              · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx }
          zero_mem' := Submodule.zero_mem _
          add_mem' := Submodule.add_mem _ }
        algebraMap_mem' := fun c ↦ by
          simpa [Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem _ c h1_mem }
      star_mem' := by
        intro f hf
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
        · rintro _ ⟨n, rfl⟩
          have hst : star (walshContinuousMap d n) = walshContinuousMap d n := by
            ext g; exact star_walshPaleyMulti d n g
          rw [hst]; exact Submodule.subset_span ⟨n, rfl⟩
        · simp
        · intro x y _ _ hx hy; rw [star_add]; exact add_mem hx hy
        · intro c x _ hx; rw [star_smul]; exact Submodule.smul_mem _ (star c) hx }
  have hsep : A.SeparatesPoints := by
    intro g₁ g₂ hne
    obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hne
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hl₀
    let n₀ : Fin d → ℕ := Pi.single l₀ (2 ^ k₀)
    have hmem : walshContinuousMap d n₀ ∈ A := Submodule.subset_span ⟨n₀, rfl⟩
    refine ⟨walshContinuousMap d n₀, ⟨walshContinuousMap d n₀, hmem, rfl⟩, ?_⟩
    have eval_eq : ∀ g : Fin d → DyadicGroup,
        walshContinuousMap d n₀ g = (-1 : ℂ) ^ (g l₀ k₀).val := fun g ↦ by
      change walshPaleyMulti d n₀ g = _
      rw [walshPaleyMulti_def, Finset.prod_eq_single l₀]
      · simp [n₀, ← rademacherDyadic1D_def]
      · intro l _ hne_l; simp [n₀, Pi.single_eq_of_ne hne_l]
      · intro hnot; exact absurd (Finset.mem_univ l₀) hnot
    rw [eval_eq g₁, eval_eq g₂]
    intro heq
    apply hk₀
    rcases (by have := ZMod.val_lt (g₁ l₀ k₀); omega : (g₁ l₀ k₀).val = 0 ∨ (g₁ l₀ k₀).val = 1)
      with h1 | h1 <;>
    rcases (by have := ZMod.val_lt (g₂ l₀ k₀); omega : (g₂ l₀ k₀).val = 0 ∨ (g₂ l₀ k₀).val = 1)
      with h2 | h2
    · exact ZMod.val_injective 2 (h1.trans h2.symm)
    · rw [h1, h2] at heq; norm_num at heq
    · rw [h1, h2] at heq; norm_num at heq
    · exact ZMod.val_injective 2 (h1.trans h2.symm)
  have hSW := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hd_A : Dense (Submodule.span ℂ S : Set C(Fin d → DyadicGroup, ℂ)) := by
    intro f
    have : f ∈ A.topologicalClosure := by rw [hSW]; trivial
    exact this
  let L := ContinuousMap.toLp (E := ℂ) 2 (dyadicGroupHaar d) ℂ
  have hd_L : DenseRange L := ContinuousMap.toLp_denseRange _ _ _ (by norm_num)
  intro x _
  change x ∈ (Submodule.topologicalClosure (Submodule.span ℂ (Set.range (walshPaleyMultiLp d))) :
    Set (Lp ℂ 2 (dyadicGroupHaar d)))
  rw [Submodule.topologicalClosure_coe]
  have himg : L '' (Submodule.span ℂ S : Set C(Fin d → DyadicGroup, ℂ)) ⊆
      (Submodule.span ℂ (Set.range (walshPaleyMultiLp d)) : Set (Lp ℂ 2 (dyadicGroupHaar d))) := by
    rintro _ ⟨f, hf, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨n, rfl⟩
      rw [toLp_walshContinuousMap]
      exact Submodule.subset_span ⟨n, rfl⟩
    · simp
    · intro u v _ _ hu hv; rw [map_add]; exact add_mem hu hv
    · intro c u _ hu; rw [map_smul]; exact Submodule.smul_mem _ c hu
  exact closure_mono himg ((hd_L.dense_image L.continuous hd_A) x)

/-- **Walsh–Paley Hilbert Basis of $L^2(G^d, \mu)$**: the Walsh–Paley character system forms a
complete orthonormal Hilbert basis of `Lp ℂ 2 (dyadicGroupHaar d)`. -/
noncomputable def walshPaleyMultiHilbertBasis (d : ℕ) :
    HilbertBasis (Fin d → ℕ) ℂ (Lp ℂ 2 (dyadicGroupHaar d)) :=
  HilbertBasis.mk (orthonormal_walshPaleyMultiLp d) (dense_span_walshPaleyMultiLp d)

/-- Evaluation of `walshPaleyMultiHilbertBasis d` at multi-index `n` equals
`walshPaleyMultiLp d n`. -/
@[simp, grind =]
theorem walshPaleyMultiHilbertBasis_apply (d : ℕ) (n : Fin d → ℕ) :
    walshPaleyMultiHilbertBasis d n = walshPaleyMultiLp d n := by
  rw [walshPaleyMultiHilbertBasis, HilbertBasis.coe_mk]

end MatricesAndOrthogonality

/-! ### Section 3: Walsh–Dirichlet Kernels -/

section DirichletKernels

/-- The $N$-th one-dimensional Walsh–Dirichlet kernel $D_N(g) = \sum_{n < N} W_n(g)$. -/
def walshDirichlet1D (N : ℕ) (g : DyadicGroup) : ℂ :=
  ∑ n ∈ Finset.range N, walshPaley1D n g

/-- Definitional formula for `PaperLib.MeasureTheory.walshDirichlet1D`. -/
lemma walshDirichlet1D_def (N : ℕ) (g : DyadicGroup) :
    walshDirichlet1D N g = ∑ n ∈ Finset.range N, walshPaley1D n g := by rfl

/-- At $N = 0$, `walshDirichlet1D 0 g = 0`. -/
@[simp, grind =]
lemma walshDirichlet1D_zero (g : DyadicGroup) : walshDirichlet1D 0 g = 0 := by
  simp [walshDirichlet1D_def]

/-- The $N$-th $d$-dimensional Walsh–Dirichlet kernel
$D_N(g) = \sum_{n_0 < N_0, \dots, n_{d-1} < N_{d-1}} W_n(g)$. -/
def walshDirichlet (d : ℕ) (N : Fin d → ℕ) (g : Fin d → DyadicGroup) : ℂ :=
  ∑ n ∈ Fintype.piFinset (fun l : Fin d ↦ Finset.range (N l)), walshPaleyMulti d n g

/-- Definitional formula for `PaperLib.MeasureTheory.walshDirichlet`. -/
lemma walshDirichlet_def (d : ℕ) (N : Fin d → ℕ) (g : Fin d → DyadicGroup) :
    walshDirichlet d N g =
      ∑ n ∈ Fintype.piFinset (fun l : Fin d ↦ Finset.range (N l)), walshPaleyMulti d n g := by rfl

/-- **Tensor Factorization of Walsh–Dirichlet Kernels**:
$D_N(g) = \prod_{l < d} D_{N_l}(g_l)$. -/
theorem walshDirichlet_eq_prod (d : ℕ) (N : Fin d → ℕ) (g : Fin d → DyadicGroup) :
    walshDirichlet d N g = ∏ l : Fin d, walshDirichlet1D (N l) (g l) := by
  simp_rw [walshDirichlet_def, walshPaleyMulti_def, walshDirichlet1D_def]
  exact (Finset.prod_univ_sum (fun l ↦ Finset.range (N l)) fun l n ↦ walshPaley1D n (g l)).symm

/-- For $N \le 2^k$, `walshDirichlet1D N` is constant on every rank-$k$ dyadic interval. -/
theorem walshDirichlet1D_eq_of_mem {k N m : ℕ} (hN : N ≤ 2 ^ k) {g₁ g₂ : DyadicGroup}
    (hg₁ : g₁ ∈ dyadicGroupInterval k m) (hg₂ : g₂ ∈ dyadicGroupInterval k m) :
    walshDirichlet1D N g₁ = walshDirichlet1D N g₂ := by
  rw [walshDirichlet1D_def, walshDirichlet1D_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hlt : n < 2 ^ k := (Finset.mem_range.mp hn).trans_le hN
  rw [walshPaley1D_eq_walshMatrix1D_of_mem hlt hg₁, walshPaley1D_eq_walshMatrix1D_of_mem hlt hg₂]

/-- For $N_l \le 2^k$, `walshDirichlet d N` is constant on every rank-$k$ dyadic cube. -/
theorem walshDirichlet_eq_of_mem {d k : ℕ} {N m : Fin d → ℕ} (hN : ∀ l, N l ≤ 2 ^ k)
    {g₁ g₂ : Fin d → DyadicGroup} (hg₁ : g₁ ∈ dyadicGroupCube d k m)
    (hg₂ : g₂ ∈ dyadicGroupCube d k m) :
    walshDirichlet d N g₁ = walshDirichlet d N g₂ := by
  rw [walshDirichlet_eq_prod, walshDirichlet_eq_prod]
  exact Finset.prod_congr rfl fun l _ ↦
    walshDirichlet1D_eq_of_mem (hN l) (mem_dyadicGroupCube.mp hg₁ l) (mem_dyadicGroupCube.mp hg₂ l)

/-- Continuity of `walshDirichlet1D N : DyadicGroup → ℂ`. -/
@[fun_prop]
theorem continuous_walshDirichlet1D (N : ℕ) : Continuous (walshDirichlet1D N) := by
  unfold walshDirichlet1D
  exact continuous_sum_finset _ _ fun n _ ↦ continuous_walshPaley1D n

/-- Continuity of `walshDirichlet d N : (Fin d → DyadicGroup) → ℂ`. -/
@[fun_prop]
theorem continuous_walshDirichlet (d : ℕ) (N : Fin d → ℕ) : Continuous (walshDirichlet d N) := by
  unfold walshDirichlet
  exact continuous_sum_finset _ _ fun n _ ↦ continuous_walshPaleyMulti d n

/-- **Dirichlet Kernel Step Recurrence**: for $m \le 2^k$,
$D_{2^k + m}(g) = D_{2^k}(g) + R_k(g) D_m(g)$. -/
theorem walshDirichlet1D_two_pow_add {k m : ℕ} (hm : m ≤ 2 ^ k) (g : DyadicGroup) :
    walshDirichlet1D (2 ^ k + m) g =
      walshDirichlet1D (2 ^ k) g + rademacherDyadic1D k g * walshDirichlet1D m g := by
  rw [walshDirichlet1D_def, Finset.sum_range_add, ← walshDirichlet1D_def,
    walshDirichlet1D_def m g, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hlt : r < 2 ^ k := (Finset.mem_range.mp hr).trans_le hm
  have hpow : 2 ^ k + r = 2 ^ k * 1 + r := by ring
  rw [hpow, walshPaley1D_two_pow_mul_add hlt, mul_one, rademacherDyadic1D_def]

/-- Product formula for dyadic-power 1D Dirichlet kernels:
$D_{2^k}(g) = \prod_{j < k} (1 + R_j(g))$. -/
theorem walshDirichlet1D_two_pow_eq_prod (k : ℕ) (g : DyadicGroup) :
    walshDirichlet1D (2 ^ k) g = ∏ j ∈ Finset.range k, (1 + rademacherDyadic1D j g) := by
  induction k with
  | zero => simp [walshDirichlet1D_def]
  | succ k ih =>
    rw [pow_succ', two_mul, walshDirichlet1D_two_pow_add le_rfl, ih, Finset.prod_range_succ]
    ring

/-- Decidability of membership in `dyadicGroupInterval k m` (depends only on $t < k$). -/
instance instDecidableMemDyadicGroupInterval (k m : ℕ) (g : DyadicGroup) :
    Decidable (g ∈ dyadicGroupInterval k m) :=
  decidable_of_iff (∀ t ∈ Finset.range k, g t = dyadicDigit m (k - 1 - t)) <| by
    simp [mem_dyadicGroupInterval]

/-- Decidability of membership in `dyadicGroupCube d k m`. -/
instance instDecidableMemDyadicGroupCube (d k : ℕ) (m : Fin d → ℕ) (g : Fin d → DyadicGroup) :
    Decidable (g ∈ dyadicGroupCube d k m) :=
  decidable_of_iff (∀ l : Fin d, g l ∈ dyadicGroupInterval k (m l)) mem_dyadicGroupCube.symm

/-- **1D Dyadic Power Formula for Dirichlet Kernels**:
$D_{2^k}(g) = 2^k$ if $g \in I(k, 0)$, and $0$ otherwise. -/
theorem walshDirichlet1D_two_pow (k : ℕ) (g : DyadicGroup) :
    walshDirichlet1D (2 ^ k) g = if g ∈ dyadicGroupInterval k 0 then (2 : ℂ) ^ k else 0 := by
  rw [walshDirichlet1D_two_pow_eq_prod]
  by_cases hg : g ∈ dyadicGroupInterval k 0
  · simp only [hg, ↓reduceIte]
    have hterm : ∀ j ∈ Finset.range k, 1 + rademacherDyadic1D j g = (2 : ℂ) := fun j hj ↦ by
      have hgj : g j = 0 := by
        simpa [dyadicDigit_zero_left] using mem_dyadicGroupInterval.mp hg j (Finset.mem_range.mp hj)
      rw [rademacherDyadic1D_apply, hgj, ZMod.val_zero, pow_zero]
      norm_num
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  · simp only [hg, ↓reduceIte]
    rw [mem_dyadicGroupInterval] at hg
    push Not at hg
    obtain ⟨t, ht, hgt⟩ := hg
    rw [dyadicDigit_zero_left] at hgt
    have ht1 : (g t).val = 1 := by
      have hlt : (g t).val < 2 := ZMod.val_lt (g t)
      have hne0 : (g t).val ≠ 0 := mt (ZMod.val_eq_zero (g t)).mp hgt
      omega
    refine Finset.prod_eq_zero (Finset.mem_range.mpr ht) ?_
    rw [rademacherDyadic1D_apply, ht1, pow_one, add_neg_cancel]

/-- **$d$-Dimensional Dyadic Power Formula for Dirichlet Kernels**:
$D_{(2^k, \dots, 2^k)}(g) = 2^{kd}$ if $g \in \Delta(k, 0)$, and $0$ otherwise. -/
theorem walshDirichlet_two_pow (d k : ℕ) (g : Fin d → DyadicGroup) :
    walshDirichlet d (fun _ ↦ 2 ^ k) g =
      if g ∈ dyadicGroupCube d k 0 then (2 : ℂ) ^ (k * d) else 0 := by
  rw [walshDirichlet_eq_prod]
  simp_rw [walshDirichlet1D_two_pow]
  by_cases hg : g ∈ dyadicGroupCube d k 0
  · simp only [hg, ↓reduceIte]
    have hall : ∀ l : Fin d, (if g l ∈ dyadicGroupInterval k 0 then (2 : ℂ) ^ k else 0) =
        (2 : ℂ) ^ k := fun l ↦
      ite_eq_left_iff.mpr fun hnot ↦ (hnot (mem_dyadicGroupCube.mp hg l)).elim
    simp_rw [hall, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  · simp only [hg, ↓reduceIte]
    rw [mem_dyadicGroupCube] at hg
    push Not at hg
    obtain ⟨l₀, hl₀⟩ := hg
    have h0 : (if g l₀ ∈ dyadicGroupInterval k 0 then (2 : ℂ) ^ k else 0) = 0 :=
      ite_eq_right_iff.mpr fun hmem ↦ (hl₀ hmem).elim
    exact Finset.prod_eq_zero (Finset.mem_univ l₀) h0

private lemma sum_two_pow_strictAnti_lt :
    ∀ {s : ℕ} {k : Fin (s + 1) → ℕ}, StrictAnti k → ∑ j : Fin s, 2 ^ (k j.succ) < 2 ^ (k 0)
  | 0, _, _ => by simp
  | s + 1, k, hk => by
    rw [Fin.sum_univ_succ]
    let tail : Fin (s + 1) → ℕ := fun j ↦ k j.succ
    have htail : StrictAnti tail := fun i j hij ↦ hk (Fin.succ_lt_succ_iff.mpr hij)
    have h1 : ∑ j : Fin s, 2 ^ tail j.succ < 2 ^ tail 0 := sum_two_pow_strictAnti_lt htail
    have h01 : tail 0 + 1 ≤ k 0 := hk (Fin.succ_pos 0)
    have hpow : 2 * 2 ^ tail 0 ≤ 2 ^ k 0 := by
      simpa [pow_succ'] using Nat.pow_le_pow_right two_pos h01
    change 2 ^ tail 0 + ∑ j : Fin s, 2 ^ tail j.succ < 2 ^ k 0
    omega

/-- **Binary Expansion Formula for 1D Walsh–Dirichlet Kernels**: if
$k : \mathrm{Fin}\,s \to \mathbb{N}$ is strictly decreasing (`StrictAnti k`) and
$N = \sum_{j : \mathrm{Fin}\,s} 2^{k_j}$, then
$D_N(g) = \sum_{j : \mathrm{Fin}\,s} \bigl(\prod_{i < j} R_{k_i}(g)\bigr) D_{2^{k_j}}(g)$. -/
theorem walshDirichlet1D_sum_two_pow {s : ℕ} {k : Fin s → ℕ} (hk : StrictAnti k)
    {N : ℕ} (hN : N = ∑ j : Fin s, 2 ^ (k j)) (g : DyadicGroup) :
    walshDirichlet1D N g =
      ∑ j : Fin s,
        (∏ i ∈ Finset.univ.filter (· < j), rademacherDyadic1D (k i) g) *
          walshDirichlet1D (2 ^ (k j)) g := by
  subst hN
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Fin.sum_univ_succ]
    have hlt : ∑ j : Fin s, 2 ^ k j.succ < 2 ^ k 0 := sum_two_pow_strictAnti_lt hk
    let tail : Fin s → ℕ := fun j ↦ k j.succ
    have htail : StrictAnti tail := fun i j hij ↦ hk (Fin.succ_lt_succ_iff.mpr hij)
    rw [walshDirichlet1D_two_pow_add hlt.le, ih htail, Fin.sum_univ_succ]
    have h0 : Finset.univ.filter (· < (0 : Fin (s + 1))) = ∅ := by ext i; simp
    rw [h0, Finset.prod_empty, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc]
    congr 1
    have hfilt : Finset.univ.filter (· < j.succ) =
        insert (0 : Fin (s + 1)) ((Finset.univ.filter (· < j)).map
          ⟨Fin.succ, Fin.succ_injective s⟩) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      refine Fin.cases ?_ (fun y ↦ ?_) x
      · simp [Fin.succ_pos]
      · simp [Fin.succ_lt_succ_iff, Fin.succ_ne_zero]
    rw [hfilt, Finset.prod_insert (by simp [Fin.succ_ne_zero]), Finset.prod_map]
    rfl

/-- **Tail-Block Difference Formula for 1D Dirichlet Kernels**: if $2^q \mid N$, then
$D_{N + 2^q}(g) - D_N(g) = 2^q W_N(g)$ on $I(q, 0)$ and $0$ outside $I(q, 0)$. -/
theorem walshDirichlet1D_add_two_pow_sub {q N : ℕ} (hdvd : 2 ^ q ∣ N) (g : DyadicGroup) :
    walshDirichlet1D (N + 2 ^ q) g - walshDirichlet1D N g =
      if g ∈ dyadicGroupInterval q 0 then (2 : ℂ) ^ q * walshPaley1D N g else 0 := by
  obtain ⟨M, rfl⟩ := hdvd
  rw [walshDirichlet1D_def, Finset.sum_range_add, ← walshDirichlet1D_def, add_sub_cancel_left]
  have hfac : ∀ r ∈ Finset.range (2 ^ q),
      walshPaley1D (2 ^ q * M + r) g = walshPaley1D (2 ^ q * M) g * walshPaley1D r g :=
    fun r hr ↦ walshPaley1D_two_pow_mul_add (Finset.mem_range.mp hr) g
  rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, ← walshDirichlet1D_def, walshDirichlet1D_two_pow]
  split_ifs with hg
  · ring
  · ring

/-- **1D Divisibility Support Vanishing**: if $2^w \mid N$ and $g \notin I(w, 0)$, then
$D_N(g) = 0$. -/
theorem walshDirichlet1D_eq_zero_of_dvd_of_notMem {w N : ℕ} (hdvd : 2 ^ w ∣ N)
    {g : DyadicGroup} (hg : g ∉ dyadicGroupInterval w 0) :
    walshDirichlet1D N g = 0 := by
  obtain ⟨M, rfl⟩ := hdvd
  induction M with
  | zero => simp
  | succ M ih =>
    have hdiff := walshDirichlet1D_add_two_pow_sub (q := w) (N := 2 ^ w * M) ⟨M, rfl⟩ g
    simp only [hg, ↓reduceIte] at hdiff
    rw [ih, sub_zero] at hdiff
    simpa [mul_add, mul_one] using hdiff

/-- **$d$-Dimensional Divisibility Support Vanishing**: if $2^w \mid N_l$ for every coordinate $l$
and $g \notin \Delta(w, 0)$, then $D_N(g) = 0$. -/
theorem walshDirichlet_eq_zero_of_dvd_of_notMem {d w : ℕ} {N : Fin d → ℕ}
    (hdvd : ∀ l, 2 ^ w ∣ N l) {g : Fin d → DyadicGroup} (hg : g ∉ dyadicGroupCube d w 0) :
    walshDirichlet d N g = 0 := by
  rw [mem_dyadicGroupCube] at hg
  push Not at hg
  obtain ⟨l₀, hl₀⟩ := hg
  rw [walshDirichlet_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ l₀)
    (walshDirichlet1D_eq_zero_of_dvd_of_notMem (hdvd l₀) hl₀)

end DirichletKernels

end PaperLib.MeasureTheory
