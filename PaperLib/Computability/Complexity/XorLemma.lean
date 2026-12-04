/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fintype.Pi
public import PaperLib.Computability.Circuit.Defs.Basic
public import PaperLib.Computability.Circuit.Defs.Combinators
public import PaperLib.Computability.Circuit.Grafting
public import PaperLib.Computability.Complexity.HardcoreLemma

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Yao's XOR Lemma

This module formalizes Yao's XOR Lemma (Yao 1982; Arora and Barak 2009, Chapter 19;
Goldreich, Nisan, and Wigderson 2011) for straight-line De Morgan Boolean circuits
(`BooleanCircuit.Circuit`) over arbitrary finite input alphabets `α`, deduced from Impagliazzo's
Hard-Core Distribution Lemma (`PaperLib.Computability.Complexity.HardcoreLemma`):

1. **$k$-fold XOR composition**: `xorBoolFold` and `xorPow`, together with algebraic and
   coordinate-isolation laws (`xorBoolFold_update`, `xorPow_eq_xor_erase`,
   `xorPow_succ_eq_xor_succAbove`).
2. **Convex mixture decomposition of the uniform distribution**: `hardcoreDensity`,
   `complementDensity`, `prodCubeWeight`, the single-coordinate identity
   `uniform_eq_convex_hardcore_complement`, and the $k$-fold binomial mixture formula
   `uniform_expect_eq_mixture_prodCubeWeight`.
3. **Hybrid coordinate-fixing reduction**: `fixCoordInputs` built on
   `BooleanCircuit.Circuit.fixInputs` with $0$ gate overhead, yielding the two-sided conditional
   correlation bound `abs_prodCubeWeight_agreement_sub_half_le` on every nonempty hard-core
   subset `H ⊆ Fin k`.
4. **Yao's XOR Lemma**: `yao_xor_lemma_of_hardcore_measure` (and its two-sided correlation form
   `yao_xor_lemma_of_hardcore_measure_abs`), `yao_xor_lemma` (combining with
   `impagliazzo_hardcore_measure`), and the explicit $\Omega(\varepsilon^2 \delta^2 S)$ corollary
   `yao_xor_lemma_omega`, together with concrete witnesses on `Fin 2 → Bool` and `Fin 3 → Bool`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.Complexity.xorBoolFold`, `PaperLib.Complexity.xorPow`: iterated Boolean XOR fold and
  $k$-fold XOR composition `f^{⊕ k}` on `Fin k × α → Bool`.
- `PaperLib.Complexity.hardcoreDensity`, `PaperLib.Complexity.complementDensity`,
  `PaperLib.Complexity.prodCubeWeight`: normalized hard-core and complement densities and product
  weights on `Fin k × α → Bool`.
- `PaperLib.Complexity.fixCoordInputs`: input restriction map isolating coordinate `i₀ : Fin k`.

## Main results

- `PaperLib.Complexity.uniform_eq_convex_hardcore_complement`,
  `PaperLib.Complexity.uniform_expect_eq_mixture_prodCubeWeight`: convex decomposition of the
  uniform distribution into a binomial mixture over hard-core coordinate subsets
  `H : Finset (Fin k)`.
- `PaperLib.Complexity.abs_prodCubeWeight_agreement_sub_half_le`: two-sided conditional correlation
  bound on nonempty hard-core subsets `H`.
- `PaperLib.Complexity.yao_xor_lemma_of_hardcore_measure`, `PaperLib.Complexity.yao_xor_lemma`,
  `PaperLib.Complexity.yao_xor_lemma_omega` (and `*_abs` variants): Yao's XOR Lemma from a
  hard-core measure, from Impagliazzo's hard-core lemma, and in explicit
  $\Omega(\varepsilon^2 \delta^2 S)$ form.

## References

- A. C. Yao, "Theory and applications of trapdoor functions", *Proceedings of the 23rd Annual
  Symposium on Foundations of Computer Science (FOCS 1982)*, IEEE, 1982, pp. 80–91.
- R. Impagliazzo, "Hard-core distributions for somewhat hard problems", *Proceedings of the 36th
  Annual Symposium on Foundations of Computer Science (FOCS 1995)*, IEEE, 1995, pp. 538–545.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University
  Press, 2009, Chapter 19, ISBN 978-0-521-42426-4, doi:10.1017/CBO9780511804090, Zbl 1193.68112.
- O. Goldreich, N. Nisan, and A. Wigderson, "On Yao's XOR-Lemma", *Studies in Complexity and
  Cryptography*, Lecture Notes in Computer Science, vol. 6650, Springer, 2011, pp. 273–301.

## Tags

Yao XOR lemma, hardness amplification, hard-core lemma, Boolean circuits, average-case hardness
-/

public section

open scoped BigOperators

namespace PaperLib.Complexity

/-! ### 1. The $k$-Fold XOR Composition -/

section XorPow

/-- Iterated Boolean exclusive-or of `b : Fin k → Bool`. -/
@[expose]
def xorBoolFold : ∀ (k : ℕ), (Fin k → Bool) → Bool
  | 0, _ => false
  | k + 1, b => xor (b 0) (xorBoolFold k (fun i ↦ b i.succ))

/-- Base case of `xorBoolFold`: the empty XOR fold is `false`. -/
@[simp, grind =]
lemma xorBoolFold_zero (b : Fin 0 → Bool) : xorBoolFold 0 b = false := rfl

/-- Recursive step of `xorBoolFold`. -/
@[simp, grind =]
lemma xorBoolFold_succ (k : ℕ) (b : Fin (k + 1) → Bool) :
    xorBoolFold (k + 1) b = xor (b 0) (xorBoolFold k (fun i ↦ b i.succ)) := rfl

/-- Updating coordinate `i` of `b` toggles `xorBoolFold k b` by `xor (b i) c`. -/
@[simp, grind =]
theorem xorBoolFold_update :
    ∀ {k : ℕ} (b : Fin k → Bool) (i : Fin k) (c : Bool),
      xorBoolFold k (Function.update b i c) = xor (xor (b i) c) (xorBoolFold k b)
  | 0, _, i, _ => Fin.elim0 i
  | k + 1, b, i, c => by
    refine Fin.cases ?_ ?_ i
    · simp [xorBoolFold_succ]
      cases b 0 <;> cases c <;> cases xorBoolFold k (fun j ↦ b j.succ) <;> rfl
    · intro i'
      have hhead : Function.update b i'.succ c 0 = b 0 :=
        Function.update_of_ne (Fin.succ_ne_zero i').symm _ _
      have htail :
          (fun j : Fin k ↦ Function.update b i'.succ c j.succ) =
            Function.update (fun j : Fin k ↦ b j.succ) i' c := by
        ext j
        simp [Function.update, Fin.succ_inj]
      rw [xorBoolFold_succ, hhead, htail, xorBoolFold_update (fun j : Fin k ↦ b j.succ) i' c,
        xorBoolFold_succ]
      cases b 0 <;> cases b i'.succ <;> cases c <;>
        cases xorBoolFold k (fun j ↦ b j.succ) <;> rfl

/-- Isolating coordinate `i₀ : Fin k` in `xorBoolFold k b` via `Function.update b i₀ false`. -/
theorem xorBoolFold_eq_xor_update_false {k : ℕ} (i₀ : Fin k) (b : Fin k → Bool) :
    xorBoolFold k b = xor (b i₀) (xorBoolFold k (Function.update b i₀ false)) := by
  rw [xorBoolFold_update b i₀ false]
  cases b i₀ <;> cases xorBoolFold k b <;> rfl

/-- Isolating coordinate `i₀ : Fin (k + 1)` in `xorBoolFold (k + 1) b` via `Fin.succAbove`. -/
theorem xorBoolFold_eq_xor_succAbove :
    ∀ {k : ℕ} (i₀ : Fin (k + 1)) (b : Fin (k + 1) → Bool),
      xorBoolFold (k + 1) b = xor (b i₀) (xorBoolFold k (fun j ↦ b (i₀.succAbove j)))
  | 0, i₀, b => by
    fin_cases i₀
    simp
  | k + 1, i₀, b => by
    refine Fin.cases ?_ ?_ i₀
    · simp
    · intro i'
      have h0 : i'.succ.succAbove 0 = 0 := Fin.succ_succAbove_zero i'
      have htail :
          (fun j : Fin k ↦ b (i'.succ.succAbove j.succ)) =
            fun j : Fin k ↦ b (i'.succAbove j).succ := by
        ext j
        rw [Fin.succ_succAbove_succ]
      rw [xorBoolFold_succ, xorBoolFold_eq_xor_succAbove i' (fun m : Fin (k + 1) ↦ b m.succ),
        xorBoolFold_succ, h0, htail]
      cases b 0 <;> cases b i'.succ <;>
        cases xorBoolFold k (fun j ↦ b (i'.succAbove j).succ) <;> rfl

/-- The $k$-fold XOR composition `f^{⊕ k}` on `Fin k × α → Bool`. -/
@[expose]
def xorPow {α : Type*} (f : (α → Bool) → Bool) (k : ℕ) : (Fin k × α → Bool) → Bool :=
  fun x ↦ xorBoolFold k (fun i ↦ f (fun a ↦ x (i, a)))

/-- Definitional unfolding of `xorPow`. -/
lemma xorPow_def {α : Type*} (f : (α → Bool) → Bool) (k : ℕ) (x : Fin k × α → Bool) :
    xorPow f k x = xorBoolFold k (fun i ↦ f (fun a ↦ x (i, a))) := rfl

/-- Base case of `xorPow`: the $0$-fold XOR composition is identically `false`. -/
@[simp, grind =]
lemma xorPow_zero {α : Type*} (f : (α → Bool) → Bool) (x : Fin 0 × α → Bool) :
    xorPow f 0 x = false := rfl

/-- Recursive step of `xorPow`. -/
@[simp, grind =]
lemma xorPow_succ {α : Type*} (f : (α → Bool) → Bool) (k : ℕ) (x : Fin (k + 1) × α → Bool) :
    xorPow f (k + 1) x =
      xor (f (fun a ↦ x (0, a))) (xorPow f k (fun p ↦ x (p.1.succ, p.2))) := rfl

/-- Isolating coordinate `i₀ : Fin k` in `xorPow f k x` by setting block `i₀` to `false` in the
remaining fold. -/
theorem xorPow_eq_xor_update_false {α : Type*} (f : (α → Bool) → Bool) {k : ℕ} (i₀ : Fin k)
    (x : Fin k × α → Bool) :
    xorPow f k x =
      xor (f (fun a ↦ x (i₀, a)))
        (xorBoolFold k (Function.update (fun i ↦ f (fun a ↦ x (i, a))) i₀ false)) :=
  xorBoolFold_eq_xor_update_false i₀ _

/-- Isolating coordinate `i₀ : Fin (k + 1)` in `xorPow f (k + 1) x` via `Fin.succAbove`. -/
theorem xorPow_succ_eq_xor_succAbove {α : Type*} (f : (α → Bool) → Bool) {k : ℕ}
    (i₀ : Fin (k + 1)) (x : Fin (k + 1) × α → Bool) :
    xorPow f (k + 1) x =
      xor (f (fun a ↦ x (i₀, a))) (xorPow f k (fun p ↦ x (i₀.succAbove p.1, p.2))) :=
  xorBoolFold_eq_xor_succAbove i₀ _

/-- Erasing coordinate `i₀ : Fin k` from `xorPow f k x` via `Fin.succAbove`. -/
theorem xorPow_eq_xor_erase {α : Type*} (f : (α → Bool) → Bool) {k : ℕ} (i₀ : Fin k)
    (x : Fin k × α → Bool) :
    xorPow f k x =
      xor (f (fun a ↦ x (i₀, a)))
        (xorBoolFold (k - 1)
          (fun j : Fin (k - 1) ↦
            f (fun a ↦
              x (((i₀.cast (Nat.sub_add_cancel i₀.pos).symm).succAbove j).cast
                (Nat.sub_add_cancel i₀.pos), a)))) := by
  cases k with
  | zero => exact Fin.elim0 i₀
  | succ n => simpa [xorPow] using xorPow_succ_eq_xor_succAbove f i₀ x

end XorPow

/-! ### 2. Convex Mixture Decomposition of the Uniform Distribution -/

section ConvexMixture

/-- Normalized density `P_μ(x) = μ(x) / (δ * |(α → Bool)|)` induced by a `δ`-dense measure `μ`. -/
@[expose]
noncomputable def hardcoreDensity (α : Type*) [Fintype α] [DecidableEq α] (δ : ℝ)
    (μ : (α → Bool) → ℝ) (x : α → Bool) : ℝ :=
  μ x / (δ * (Fintype.card (α → Bool) : ℝ))

/-- Complement density `P_ν(x)` satisfying `1 / |(α → Bool)| = δ * P_μ(x) + (1 - δ) * P_ν(x)`
(defaulting to `P_μ(x)` when `δ ≥ 1`). -/
@[expose]
noncomputable def complementDensity (α : Type*) [Fintype α] [DecidableEq α] (δ : ℝ)
    (μ : (α → Bool) → ℝ) (x : α → Bool) : ℝ :=
  if δ < 1 then (1 - μ x) / ((1 - δ) * (Fintype.card (α → Bool) : ℝ))
  else hardcoreDensity α δ μ x

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Pointwise nonnegativity of `hardcoreDensity`. -/
theorem hardcoreDensity_nonneg {δ : ℝ} {μ : (α → Bool) → ℝ} (hδ0 : 0 < δ)
    (hμ : IsDenseMeasure δ μ) (x : α → Bool) : 0 ≤ hardcoreDensity α δ μ x :=
  div_nonneg (hμ.nonneg x) (mul_nonneg hδ0.le (Nat.cast_nonneg _))

/-- `hardcoreDensity` sums to `1` whenever `∑ x, μ x = δ * |(α → Bool)|` and `0 < δ`. -/
theorem sum_hardcoreDensity {δ : ℝ} {μ : (α → Bool) → ℝ} (hδ0 : 0 < δ)
    (hμ_mass : ∑ x, μ x = δ * (Fintype.card (α → Bool) : ℝ)) :
    ∑ x : α → Bool, hardcoreDensity α δ μ x = 1 := by
  have hcard : (0 : ℝ) < (Fintype.card (α → Bool) : ℝ) := by positivity
  have hden : δ * (Fintype.card (α → Bool) : ℝ) ≠ 0 := (mul_pos hδ0 hcard).ne'
  simp only [hardcoreDensity, ← Finset.sum_div, hμ_mass]
  exact div_self hden

/-- `hardcoreDensity` coincides with the pointwise real mass of `normalizedPMF`. -/
theorem hardcoreDensity_eq_toReal_normalizedPMF {δ : ℝ} {μ : (α → Bool) → ℝ} (hδ0 : 0 < δ)
    (hμ : IsDenseMeasure δ μ) (hμ_mass : ∑ x, μ x = δ * (Fintype.card (α → Bool) : ℝ))
    (x : α → Bool) :
    hardcoreDensity α δ μ x =
      (normalizedPMF μ hμ.nonneg (hμ.sum_pos hδ0) x).toReal := by
  rw [toReal_normalizedPMF_apply, hardcoreDensity, hμ_mass]

private lemma eq_one_of_isDenseMeasure_one {μ : (α → Bool) → ℝ}
    (hμ : IsDenseMeasure 1 μ) (hμ_mass : ∑ x, μ x = 1 * (Fintype.card (α → Bool) : ℝ))
    (x : α → Bool) : μ x = 1 := by
  have hnonneg : ∀ y ∈ (Finset.univ : Finset (α → Bool)), 0 ≤ 1 - μ y := fun y _ ↦
    sub_nonneg.mpr (hμ.le_one y)
  have hsum : ∑ y : α → Bool, (1 - μ y) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hμ_mass, one_mul, sub_self]
  have hx := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum x (Finset.mem_univ x)
  linarith

/-- Pointwise nonnegativity of `complementDensity`. -/
theorem complementDensity_nonneg {δ : ℝ} {μ : (α → Bool) → ℝ} (hδ0 : 0 < δ)
    (hμ : IsDenseMeasure δ μ) (x : α → Bool) : 0 ≤ complementDensity α δ μ x := by
  by_cases hlt : δ < 1
  · simp only [complementDensity, hlt, ↓reduceIte]
    exact div_nonneg (sub_nonneg.mpr (hμ.le_one x))
      (mul_nonneg (sub_nonneg.mpr hlt.le) (Nat.cast_nonneg _))
  · simp only [complementDensity, hlt, ↓reduceIte]
    exact hardcoreDensity_nonneg hδ0 hμ x

/-- `complementDensity` sums to `1` whenever `0 < δ` and `∑ x, μ x = δ * |(α → Bool)|`. -/
theorem sum_complementDensity {δ : ℝ} {μ : (α → Bool) → ℝ} (hδ0 : 0 < δ)
    (hμ_mass : ∑ x, μ x = δ * (Fintype.card (α → Bool) : ℝ)) :
    ∑ x : α → Bool, complementDensity α δ μ x = 1 := by
  by_cases hlt : δ < 1
  · have hcard : (0 : ℝ) < (Fintype.card (α → Bool) : ℝ) := by positivity
    have hden : (1 - δ) * (Fintype.card (α → Bool) : ℝ) ≠ 0 :=
      (mul_pos (sub_pos.mpr hlt) hcard).ne'
    simp only [complementDensity, hlt, ↓reduceIte, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hμ_mass]
    have hnum :
        (Fintype.card (α → Bool) : ℝ) - δ * (Fintype.card (α → Bool) : ℝ) =
          (1 - δ) * (Fintype.card (α → Bool) : ℝ) := by ring
    rw [hnum, div_self hden]
  · simp only [complementDensity, hlt, ↓reduceIte]
    exact sum_hardcoreDensity hδ0 hμ_mass

/-- Single-coordinate convex mixture identity:
`1 / |(α → Bool)| = δ * P_μ(x) + (1 - δ) * P_ν(x)` for all `0 < δ ≤ 1` (including `δ = 1`). -/
theorem uniform_eq_convex_hardcore_complement {δ : ℝ} {μ : (α → Bool) → ℝ} (hδ0 : 0 < δ)
    (hμ : IsDenseMeasure δ μ) (hμ_mass : ∑ x, μ x = δ * (Fintype.card (α → Bool) : ℝ))
    (x : α → Bool) :
    1 / (Fintype.card (α → Bool) : ℝ) =
      δ * hardcoreDensity α δ μ x + (1 - δ) * complementDensity α δ μ x := by
  have hcard : (Fintype.card (α → Bool) : ℝ) ≠ 0 := by positivity
  by_cases hlt : δ < 1
  · have hδne : δ ≠ 0 := hδ0.ne'
    have h1δne : 1 - δ ≠ 0 := (sub_pos.mpr hlt).ne'
    simp only [complementDensity, hlt, ↓reduceIte, hardcoreDensity]
    field_simp
    ring
  · have hδ1 : δ = 1 := le_antisymm hμ.le_one_param (not_lt.mp hlt)
    subst hδ1
    have hμx : μ x = 1 := eq_one_of_isDenseMeasure_one hμ hμ_mass x
    simp [complementDensity, hardcoreDensity, hμx]

/-- Product cube weight on `Fin k × α → Bool` induced by coordinate densities
`P : Fin k → (α → Bool) → ℝ`. -/
@[expose]
def prodCubeWeight {α : Type*} (k : ℕ) (P : Fin k → (α → Bool) → ℝ)
    (x : Fin k × α → Bool) : ℝ :=
  ∏ i : Fin k, P i (fun a ↦ x (i, a))

omit [Fintype α] [DecidableEq α] in
/-- Nonnegativity of `prodCubeWeight` from coordinatewise nonnegativity. -/
theorem prodCubeWeight_nonneg {k : ℕ} {P : Fin k → (α → Bool) → ℝ}
    (hP : ∀ i u, 0 ≤ P i u) (x : Fin k × α → Bool) : 0 ≤ prodCubeWeight k P x :=
  Finset.prod_nonneg fun i _ ↦ hP i _

/-- Currying equivalence relating sums over `Fin k × α → Bool` to sums over
`Fin k → (α → Bool)`. -/
private lemma sum_prodCubeWeight_mul_eq_curry {k : ℕ} (P : Fin k → (α → Bool) → ℝ)
    (g : (Fin k × α → Bool) → ℝ) :
    ∑ x : Fin k × α → Bool, prodCubeWeight k P x * g x =
      ∑ y : Fin k → (α → Bool), (∏ i : Fin k, P i (y i)) * g (Function.uncurry y) := by
  refine Fintype.sum_equiv (Equiv.curry (Fin k) α Bool) _ _ fun x ↦ ?_
  rfl

/-- Total mass factorization for `prodCubeWeight`. -/
theorem sum_prodCubeWeight_eq_prod_sum {k : ℕ} (P : Fin k → (α → Bool) → ℝ) :
    ∑ x : Fin k × α → Bool, prodCubeWeight k P x = ∏ i : Fin k, ∑ u : α → Bool, P i u := by
  have h1 :
      ∑ x : Fin k × α → Bool, prodCubeWeight k P x =
        ∑ y : Fin k → (α → Bool), ∏ i : Fin k, P i (y i) := by
    simpa using sum_prodCubeWeight_mul_eq_curry P (fun _ ↦ 1)
  rw [h1, Fintype.prod_sum (fun i u ↦ P i u)]

/-- Normalization of `prodCubeWeight` when each coordinate weight sums to `1`. -/
theorem sum_prodCubeWeight_eq_one {k : ℕ} {P : Fin k → (α → Bool) → ℝ}
    (hP : ∀ i, ∑ u : α → Bool, P i u = 1) :
    ∑ x : Fin k × α → Bool, prodCubeWeight k P x = 1 := by
  rw [sum_prodCubeWeight_eq_prod_sum]
  simp [hP]

/-- Sum of binomial subset weights `δ^|H| * (1 - δ)^(k - |H|)` over `H : Finset (Fin k)` is `1`. -/
theorem sum_finset_binom_weights (δ : ℝ) (k : ℕ) :
    ∑ H : Finset (Fin k), δ ^ H.card * (1 - δ) ^ (k - H.card) = 1 := by
  calc
    ∑ H : Finset (Fin k), δ ^ H.card * (1 - δ) ^ (k - H.card)
        = ∑ H : Finset (Fin k), (∏ _i ∈ H, δ) * ∏ _i ∈ Finset.univ \ H, (1 - δ) := by
      refine Finset.sum_congr rfl fun H _ ↦ ?_
      have hdiff : (Finset.univ \ H).card = k - H.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      simp [Finset.prod_const, hdiff]
    _ = ∏ _i : Fin k, (δ + (1 - δ)) := by rw [Finset.prod_add, Finset.powerset_univ]
    _ = 1 := by simp

/-- **Binomial Mixture Decomposition of Uniform Expectation**:
under `0 < δ`, `IsDenseMeasure δ μ`, and `∑ u, μ u = δ * |(α → Bool)|`, the uniform expectation
of any `g : (Fin k × α → Bool) → ℝ` decomposes as the binomial mixture over subsets
`H : Finset (Fin k)` of the `prodCubeWeight` expectations using `P_μ` on `H` and `P_ν` outside
`H`. -/
theorem uniform_expect_eq_mixture_prodCubeWeight {δ : ℝ} {μ : (α → Bool) → ℝ} (hδ0 : 0 < δ)
    (hμ : IsDenseMeasure δ μ) (hμ_mass : ∑ u, μ u = δ * (Fintype.card (α → Bool) : ℝ))
    (k : ℕ) (g : (Fin k × α → Bool) → ℝ) :
    (∑ x : Fin k × α → Bool, g x) / (Fintype.card (Fin k × α → Bool) : ℝ) =
      ∑ H : Finset (Fin k),
        δ ^ H.card * (1 - δ) ^ (k - H.card) *
          ∑ x : Fin k × α → Bool,
            prodCubeWeight k
              (fun i ↦ if i ∈ H then hardcoreDensity α δ μ else complementDensity α δ μ) x *
              g x := by
  have hcard_eq :
      Fintype.card (Fin k × α → Bool) = (Fintype.card (α → Bool)) ^ k := by
    rw [Fintype.card_congr (Equiv.curry (Fin k) α Bool), Fintype.card_fun, Fintype.card_fin]
  have hinv :
      (1 : ℝ) / (Fintype.card (Fin k × α → Bool) : ℝ) =
        ∏ _i : Fin k, (1 / (Fintype.card (α → Bool) : ℝ)) := by
    rw [hcard_eq, Nat.cast_pow, one_div, one_div, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, inv_pow]
  rw [div_eq_mul_inv, ← one_div, mul_comm, Finset.mul_sum]
  have hterm :
      ∀ x : Fin k × α → Bool,
        (1 / (Fintype.card (Fin k × α → Bool) : ℝ)) * g x =
          ∑ H : Finset (Fin k),
            δ ^ H.card * (1 - δ) ^ (k - H.card) *
              (prodCubeWeight k
                (fun i ↦ if i ∈ H then hardcoreDensity α δ μ else complementDensity α δ μ) x *
                g x) := by
    intro x
    rw [hinv]
    have hprod :
        (∏ i : Fin k, (1 / (Fintype.card (α → Bool) : ℝ))) =
          ∏ i : Fin k,
            (δ * hardcoreDensity α δ μ (fun a ↦ x (i, a)) +
              (1 - δ) * complementDensity α δ μ (fun a ↦ x (i, a))) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact uniform_eq_convex_hardcore_complement hδ0 hμ hμ_mass _
    rw [hprod, Finset.prod_add, Finset.powerset_univ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    have hdiff : (Finset.univ \ H).card = k - H.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hleft :
        (∏ i ∈ H, δ * hardcoreDensity α δ μ (fun a ↦ x (i, a))) =
          δ ^ H.card * ∏ i ∈ H, hardcoreDensity α δ μ (fun a ↦ x (i, a)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hright :
        (∏ i ∈ Finset.univ \ H, (1 - δ) * complementDensity α δ μ (fun a ↦ x (i, a))) =
          (1 - δ) ^ (k - H.card) *
            ∏ i ∈ Finset.univ \ H, complementDensity α δ μ (fun a ↦ x (i, a)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, hdiff]
    have hite :
        prodCubeWeight k
            (fun i ↦ if i ∈ H then hardcoreDensity α δ μ else complementDensity α δ μ) x =
          (∏ i ∈ H, hardcoreDensity α δ μ (fun a ↦ x (i, a))) *
            (∏ i ∈ Finset.univ \ H, complementDensity α δ μ (fun a ↦ x (i, a))) := by
      unfold prodCubeWeight
      rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := fun i ↦ i ∈ H)]
      congr 1
      · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
      · have hcompl :
            Finset.univ.filter (fun i : Fin k ↦ i ∉ H) = Finset.univ \ H := by
          ext i; simp
        rw [hcompl]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hi' : i ∉ H := (Finset.mem_sdiff.mp hi).2
        simp [hi']
    rw [hleft, hright, hite]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  rw [← Finset.mul_sum]

end ConvexMixture

/-! ### 3. Hybrid Coordinate-Fixing Reduction via `Circuit.fixInputs` -/

section HybridReduction

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Input substitution map on `Fin k × α` leaving coordinate `i₀ : Fin k` free and hardwiring all
other coordinates `(j, a)` (`j ≠ i₀`) to Boolean constants `x (j, a)`. -/
@[expose]
def fixCoordInputs {α : Type*} {k : ℕ} (i₀ : Fin k) (x : Fin k × α → Bool) :
    Fin k × α → Bool ⊕ α :=
  fun p ↦ if p.1 = i₀ then .inr p.2 else .inl (x p)

/-- Zero-cost gate count for `Circuit.fixInputs (fixCoordInputs i₀ x)`. -/
@[simp, grind =]
theorem size_fixCoordInputs {α : Type*} {k : ℕ} (C : BooleanCircuit.Circuit (Fin k × α))
    (i₀ : Fin k) (x : Fin k × α → Bool) :
    (C.fixInputs (fixCoordInputs i₀ x)).size = C.size :=
  C.size_fixInputs _

/-- Exact evaluation law for `Circuit.fixInputs (fixCoordInputs i₀ x)`. -/
@[grind =]
theorem eval_fixCoordInputs {α : Type*} {k : ℕ} (C : BooleanCircuit.Circuit (Fin k × α))
    (i₀ : Fin k) (x : Fin k × α → Bool) (u : α → Bool) :
    (C.fixInputs (fixCoordInputs i₀ x)).eval u =
      C.eval (fun p ↦ if p.1 = i₀ then u p.2 else x p) := by
  rw [BooleanCircuit.Circuit.eval_fixInputs]
  congr 1
  ext ⟨j, a⟩
  by_cases hj : j = i₀ <;> simp [fixCoordInputs, hj]

private def insertNthBlock {α : Type*} {n : ℕ} (i₀ : Fin (n + 1)) (u : α → Bool)
    (z : Fin n → (α → Bool)) : Fin (n + 1) → (α → Bool) :=
  Fin.insertNth (α := fun _ ↦ (α → Bool)) i₀ u z

private lemma insertNthBlock_same {α : Type*} {n : ℕ} (i₀ : Fin (n + 1)) (u : α → Bool)
    (z : Fin n → (α → Bool)) : insertNthBlock i₀ u z i₀ = u :=
  Fin.insertNth_apply_same (α := fun _ ↦ (α → Bool)) i₀ u z

private lemma insertNthBlock_succAbove {α : Type*} {n : ℕ} (i₀ : Fin (n + 1)) (u : α → Bool)
    (z : Fin n → (α → Bool)) (j : Fin n) : insertNthBlock i₀ u z (i₀.succAbove j) = z j :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ (α → Bool)) i₀ u z j

private def insertNthBlockEquiv {α : Type*} {n : ℕ} (i₀ : Fin (n + 1)) :
    ((α → Bool) × (Fin n → (α → Bool))) ≃ (Fin (n + 1) → (α → Bool)) where
  toFun p := insertNthBlock i₀ p.1 p.2
  invFun y := (y i₀, fun j ↦ y (i₀.succAbove j))
  left_inv p := by
    rcases p with ⟨u, z⟩
    ext a
    · exact congrFun (insertNthBlock_same i₀ u z) a
    · exact congrFun (insertNthBlock_succAbove i₀ u z a) _
  right_inv y := by
    ext i a
    by_cases hi : i = i₀
    · rw [hi]
      exact congrFun (insertNthBlock_same i₀ _ _) a
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      exact congrFun (insertNthBlock_succAbove i₀ _ _ j) a

omit [Fintype α] [DecidableEq α] in
private lemma prod_insertNth {n : ℕ} (P : Fin (n + 1) → (α → Bool) → ℝ)
    (i₀ : Fin (n + 1)) (u : α → Bool) (z : Fin n → (α → Bool)) :
    (∏ i : Fin (n + 1), P i (insertNthBlock i₀ u z i)) =
      P i₀ u * ∏ j : Fin n, P (i₀.succAbove j) (z j) := by
  rw [Fin.prod_univ_succAbove _ i₀]
  simp [insertNthBlock_same, insertNthBlock_succAbove]

omit [Fintype α] [DecidableEq α] in
private lemma xorPow_uncurry_insertNth (f : (α → Bool) → Bool) {n : ℕ} (i₀ : Fin (n + 1))
    (u : α → Bool) (z : Fin n → (α → Bool)) :
    xorPow f (n + 1) (Function.uncurry (insertNthBlock i₀ u z)) =
      xor (f u) (xorBoolFold n (fun j ↦ f (z j))) := by
  rw [xorPow_succ_eq_xor_succAbove f i₀]
  simp [Function.uncurry, insertNthBlock_same, insertNthBlock_succAbove, xorPow]

omit [Fintype α] [DecidableEq α] in
private lemma uncurry_insertNth_eq_if {n : ℕ} (i₀ : Fin (n + 1)) (u : α → Bool)
    (z : Fin n → (α → Bool)) :
    Function.uncurry (insertNthBlock i₀ u z) =
      fun p : Fin (n + 1) × α ↦
        if p.1 = i₀ then u p.2
        else Function.uncurry (insertNthBlock i₀ (fun _ ↦ false) z) p := by
  ext ⟨j, a⟩
  by_cases hj : j = i₀
  · subst hj
    simp [Function.uncurry, insertNthBlock_same]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [Function.uncurry, hj, insertNthBlock_succAbove]

private lemma compl_eval_bool {β : Type*} (C : BooleanCircuit.Circuit β) (v : β → Bool) :
    C.compl.eval v = !(C.eval v) := by
  rw [BooleanCircuit.Circuit.eval_compl]
  rfl

private lemma hard_measure_inner_bounds {δ ε : ℝ} {S' : ℕ} {μ : (α → Bool) → ℝ}
    {f : (α → Bool) → Bool} (hδ0 : 0 < δ) (hμ_mass : ∑ u, μ u = δ * (Fintype.card (α → Bool) : ℝ))
    (hf_hard : IsHardOnMeasure f μ (1 / 2 + ε) (S' + 1))
    (C' : BooleanCircuit.Circuit α) (hC' : C'.size ≤ S') (b : Bool) :
    1 / 2 - ε ≤
        ∑ u : α → Bool,
          hardcoreDensity α δ μ u * (if C'.eval u = xor (f u) b then 1 else 0) ∧
      ∑ u : α → Bool,
          hardcoreDensity α δ μ u * (if C'.eval u = xor (f u) b then 1 else 0) ≤
        1 / 2 + ε := by
  have hcard : (0 : ℝ) < (Fintype.card (α → Bool) : ℝ) := by positivity
  have hden_pos : 0 < δ * (Fintype.card (α → Bool) : ℝ) := mul_pos hδ0 hcard
  let C_pred : BooleanCircuit.Circuit α := if b then C'.compl else C'
  let C_anti : BooleanCircuit.Circuit α := if b then C' else C'.compl
  have hpred_size : C_pred.size ≤ S' + 1 := by
    dsimp [C_pred]
    cases b <;> simp <;> omega
  have hanti_size : C_anti.size ≤ S' + 1 := by
    dsimp [C_anti]
    cases b <;> simp <;> omega
  have hpred_eval : ∀ u, (C_pred.eval u = f u) ↔ (C'.eval u = xor (f u) b) := by
    intro u
    dsimp [C_pred]
    cases b
    · simp
    · simp only [↓reduceIte, compl_eval_bool]
      cases C'.eval u <;> cases f u <;> decide
  have hanti_eval : ∀ u, (C_anti.eval u = f u) ↔ (C'.eval u ≠ xor (f u) b) := by
    intro u
    dsimp [C_anti]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, compl_eval_bool]
      cases C'.eval u <;> cases f u <;> decide
    · simp only [↓reduceIte]
      cases C'.eval u <;> cases f u <;> decide
  have hhard_pred :
      ∑ u : α → Bool, μ u * (if C_pred.eval u = f u then 1 else 0) ≤
        (1 / 2 + ε) * (δ * (Fintype.card (α → Bool) : ℝ)) := by
    rw [← hμ_mass]
    exact hf_hard C_pred hpred_size
  have hhard_anti :
      ∑ u : α → Bool, μ u * (if C_anti.eval u = f u then 1 else 0) ≤
        (1 / 2 + ε) * (δ * (Fintype.card (α → Bool) : ℝ)) := by
    rw [← hμ_mass]
    exact hf_hard C_anti hanti_size
  have hupper :
      ∑ u : α → Bool,
          hardcoreDensity α δ μ u * (if C'.eval u = xor (f u) b then 1 else 0) ≤
        1 / 2 + ε := by
    have hrewrite :
        ∑ u : α → Bool, hardcoreDensity α δ μ u * (if C'.eval u = xor (f u) b then 1 else 0) =
          (∑ u : α → Bool, μ u * (if C_pred.eval u = f u then 1 else 0)) /
            (δ * (Fintype.card (α → Bool) : ℝ)) := by
      simp only [hardcoreDensity, div_mul_eq_mul_div, ← Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [hpred_eval u]
    rw [hrewrite, div_le_iff₀ hden_pos]
    exact hhard_pred
  have hanti_upper :
      ∑ u : α → Bool,
          hardcoreDensity α δ μ u * (if C'.eval u ≠ xor (f u) b then 1 else 0) ≤
        1 / 2 + ε := by
    have hrewrite :
        ∑ u : α → Bool, hardcoreDensity α δ μ u * (if C'.eval u ≠ xor (f u) b then 1 else 0) =
          (∑ u : α → Bool, μ u * (if C_anti.eval u = f u then 1 else 0)) /
            (δ * (Fintype.card (α → Bool) : ℝ)) := by
      simp only [hardcoreDensity, div_mul_eq_mul_div, ← Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [hanti_eval u]
    rw [hrewrite, div_le_iff₀ hden_pos]
    exact hhard_anti
  have hsum_compl :
      (∑ u : α → Bool, hardcoreDensity α δ μ u * (if C'.eval u = xor (f u) b then 1 else 0)) +
          (∑ u : α → Bool, hardcoreDensity α δ μ u * (if C'.eval u ≠ xor (f u) b then 1 else 0)) =
        1 := by
    rw [← Finset.sum_add_distrib]
    have hpt :
        ∀ u : α → Bool,
          hardcoreDensity α δ μ u * (if C'.eval u = xor (f u) b then 1 else 0) +
              hardcoreDensity α δ μ u * (if C'.eval u ≠ xor (f u) b then 1 else 0) =
            hardcoreDensity α δ μ u := by
      intro u
      by_cases heq : C'.eval u = xor (f u) b <;> simp [heq]
    simp_rw [hpt]
    exact sum_hardcoreDensity hδ0 hμ_mass
  exact ⟨by linarith, hupper⟩

/-- **Hybrid Coordinate-Fixing Correlation Bound**:
given a `δ`-dense exact-mass measure `μ` (`0 < δ`) on which `f` is `(1/2 + ε, S' + 1)`-hard,
for every nonempty subset `H ⊆ Fin k` and every circuit `C : Circuit (Fin k × α)` with
`C.size ≤ S'`, the conditional agreement of `C` with `xorPow f k` under `P_H` lies within
`[1/2 - ε, 1/2 + ε]`. -/
theorem abs_prodCubeWeight_agreement_sub_half_le {k S' : ℕ} {δ ε : ℝ} {μ : (α → Bool) → ℝ}
    {f : (α → Bool) → Bool} (hδ0 : 0 < δ) (hμ : IsDenseMeasure δ μ)
    (hμ_mass : ∑ u, μ u = δ * (Fintype.card (α → Bool) : ℝ))
    (hf_hard : IsHardOnMeasure f μ (1 / 2 + ε) (S' + 1)) {H : Finset (Fin k)} (hH : H.Nonempty)
    (C : BooleanCircuit.Circuit (Fin k × α)) (hC : C.size ≤ S') :
    |∑ x : Fin k × α → Bool,
        prodCubeWeight k
            (fun i ↦ if i ∈ H then hardcoreDensity α δ μ else complementDensity α δ μ) x *
          (if C.eval x = xorPow f k x then 1 else 0) -
        1 / 2| ≤
      ε := by
  rcases hH with ⟨i₀, hi₀⟩
  rcases Nat.exists_eq_succ_of_ne_zero (Fin.pos i₀).ne' with ⟨n, rfl⟩
  let P : Fin (n + 1) → (α → Bool) → ℝ :=
    fun i ↦ if i ∈ H then hardcoreDensity α δ μ else complementDensity α δ μ
  have hP_nonneg : ∀ i u, 0 ≤ P i u := by
    intro i u
    dsimp [P]
    split_ifs
    · exact hardcoreDensity_nonneg hδ0 hμ u
    · exact complementDensity_nonneg hδ0 hμ u
  have hP_sum : ∀ i, ∑ u : α → Bool, P i u = 1 := by
    intro i
    dsimp [P]
    split_ifs
    · exact sum_hardcoreDensity hδ0 hμ_mass
    · exact sum_complementDensity hδ0 hμ_mass
  have hPi₀ : P i₀ = hardcoreDensity α δ μ := by simp [P, hi₀]
  have hsum_split :
      ∑ x : Fin (n + 1) × α → Bool,
          prodCubeWeight (n + 1) P x * (if C.eval x = xorPow f (n + 1) x then 1 else 0) =
        ∑ z : Fin n → (α → Bool),
          (∏ j : Fin n, P (i₀.succAbove j) (z j)) *
            ∑ u : α → Bool,
              hardcoreDensity α δ μ u *
                (if (C.fixInputs (fixCoordInputs i₀
                    (Function.uncurry (insertNthBlock i₀ (fun _ ↦ false) z)))).eval u =
                  xor (f u) (xorBoolFold n (fun j ↦ f (z j))) then 1 else 0) := by
    rw [sum_prodCubeWeight_mul_eq_curry]
    rw [← Fintype.sum_equiv (insertNthBlockEquiv i₀)
        (fun p : (α → Bool) × (Fin n → (α → Bool)) ↦
          (∏ i : Fin (n + 1), P i (insertNthBlock i₀ p.1 p.2 i)) *
            (if C.eval (Function.uncurry (insertNthBlock i₀ p.1 p.2)) =
                xorPow f (n + 1) (Function.uncurry (insertNthBlock i₀ p.1 p.2)) then 1 else 0))
        _ (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [prod_insertNth, hPi₀, xorPow_uncurry_insertNth, eval_fixCoordInputs,
      ← uncurry_insertNth_eq_if]
    ring
  let W : (Fin n → (α → Bool)) → ℝ := fun z ↦ ∏ j : Fin n, P (i₀.succAbove j) (z j)
  let A : (Fin n → (α → Bool)) → ℝ := fun z ↦
    ∑ u : α → Bool,
      hardcoreDensity α δ μ u *
        (if (C.fixInputs (fixCoordInputs i₀
            (Function.uncurry (insertNthBlock i₀ (fun _ ↦ false) z)))).eval u =
          xor (f u) (xorBoolFold n (fun j ↦ f (z j))) then 1 else 0)
  have hW_nonneg : ∀ z, 0 ≤ W z := fun z ↦
    Finset.prod_nonneg fun j _ ↦ hP_nonneg (i₀.succAbove j) (z j)
  have hW_sum : ∑ z : Fin n → (α → Bool), W z = 1 := by
    change ∑ z : Fin n → (α → Bool), (∏ j : Fin n, P (i₀.succAbove j) (z j)) = 1
    rw [← Fintype.prod_sum (fun j u ↦ P (i₀.succAbove j) u)]
    simp [hP_sum]
  have hA_bounds : ∀ z, 1 / 2 - ε ≤ A z ∧ A z ≤ 1 / 2 + ε := by
    intro z
    exact hard_measure_inner_bounds hδ0 hμ_mass hf_hard
      (C.fixInputs (fixCoordInputs i₀ (Function.uncurry (insertNthBlock i₀ (fun _ ↦ false) z))))
      (by simp [hC]) (xorBoolFold n (fun j ↦ f (z j)))
  have hlower : 1 / 2 - ε ≤ ∑ z, W z * A z := by
    calc
      1 / 2 - ε = ∑ z, W z * (1 / 2 - ε) := by rw [← Finset.sum_mul, hW_sum, one_mul]
      _ ≤ ∑ z, W z * A z :=
        Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hA_bounds z).1 (hW_nonneg z)
  have hupper : ∑ z, W z * A z ≤ 1 / 2 + ε := by
    calc
      ∑ z, W z * A z ≤ ∑ z, W z * (1 / 2 + ε) :=
        Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hA_bounds z).2 (hW_nonneg z)
      _ = 1 / 2 + ε := by rw [← Finset.sum_mul, hW_sum, one_mul]
  rw [show (∑ x : Fin (n + 1) × α → Bool,
      prodCubeWeight (n + 1) P x * (if C.eval x = xorPow f (n + 1) x then 1 else 0)) =
      ∑ z, W z * A z from hsum_split]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- One-sided conditional agreement upper bound on nonempty hard-core subsets `H ⊆ Fin k`. -/
theorem prodCubeWeight_agreement_le {k S' : ℕ} {δ ε : ℝ} {μ : (α → Bool) → ℝ}
    {f : (α → Bool) → Bool} (hδ0 : 0 < δ) (hμ : IsDenseMeasure δ μ)
    (hμ_mass : ∑ u, μ u = δ * (Fintype.card (α → Bool) : ℝ))
    (hf_hard : IsHardOnMeasure f μ (1 / 2 + ε) (S' + 1)) {H : Finset (Fin k)} (hH : H.Nonempty)
    (C : BooleanCircuit.Circuit (Fin k × α)) (hC : C.size ≤ S') :
    ∑ x : Fin k × α → Bool,
        prodCubeWeight k
            (fun i ↦ if i ∈ H then hardcoreDensity α δ μ else complementDensity α δ μ) x *
          (if C.eval x = xorPow f k x then 1 else 0) ≤
      1 / 2 + ε :=
  (abs_le.mp (abs_prodCubeWeight_agreement_sub_half_le hδ0 hμ hμ_mass hf_hard hH C hC)).2
    |> fun h ↦ by linarith

end HybridReduction

/-! ### 4. Yao's XOR Lemma -/

section YaoXorLemma

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma eps_nonneg_of_isHardOnMeasure {δ ε : ℝ} {S' : ℕ} {μ : (α → Bool) → ℝ}
    {f : (α → Bool) → Bool} (hδ0 : 0 < δ) (hμ : IsDenseMeasure δ μ)
    (hf_hard : IsHardOnMeasure f μ (1 / 2 + ε) (S' + 1)) : 0 ≤ ε := by
  have hpos : 0 < ∑ x, μ x := hμ.sum_pos hδ0
  have htrue := hf_hard (BooleanCircuit.Circuit.const true) (by simp)
  have hfalse := hf_hard (BooleanCircuit.Circuit.const false) (by simp)
  have hadd := add_le_add htrue hfalse
  have hsum_id :
      (∑ x : α → Bool,
          μ x * (if (BooleanCircuit.Circuit.const true).eval x = f x then 1 else 0)) +
        (∑ x : α → Bool,
          μ x * (if (BooleanCircuit.Circuit.const false).eval x = f x then 1 else 0)) =
        ∑ x : α → Bool, μ x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    cases hx : f x <;> simp
  rw [hsum_id] at hadd
  nlinarith

/-- **Yao's XOR Lemma from a Hard-Core Measure (Two-Sided Correlation Form)**:
if `μ` is a `δ`-dense exact-mass measure (`0 < δ`) on which `f` is `(1/2 + ε, S' + 1)`-hard, then
every circuit `C : Circuit (Fin k × α)` of size `≤ S'` has uniform agreement with `xorPow f k`
within `(1 - δ)^k / 2 + ε` of `1/2`. -/
theorem yao_xor_lemma_of_hardcore_measure_abs {k S' : ℕ} {δ ε : ℝ} {μ : (α → Bool) → ℝ}
    {f : (α → Bool) → Bool} (hδ0 : 0 < δ) (hμ : IsDenseMeasure δ μ)
    (hμ_mass : ∑ u, μ u = δ * (Fintype.card (α → Bool) : ℝ))
    (hf_hard : IsHardOnMeasure f μ (1 / 2 + ε) (S' + 1))
    (C : BooleanCircuit.Circuit (Fin k × α)) (hC : C.size ≤ S') :
    |measureAgreement C (xorPow f k) (fun _ ↦ 1) - 1 / 2| ≤ (1 - δ) ^ k / 2 + ε := by
  have hε0 : 0 ≤ ε := eps_nonneg_of_isHardOnMeasure hδ0 hμ hf_hard
  have h1δ_nonneg : 0 ≤ 1 - δ := sub_nonneg.mpr hμ.le_one_param
  have hpow_nonneg : 0 ≤ (1 - δ) ^ k := pow_nonneg h1δ_nonneg k
  let P_of : Finset (Fin k) → Fin k → (α → Bool) → ℝ :=
    fun H i ↦ if i ∈ H then hardcoreDensity α δ μ else complementDensity α δ μ
  let w : Finset (Fin k) → ℝ := fun H ↦ δ ^ H.card * (1 - δ) ^ (k - H.card)
  let a : Finset (Fin k) → ℝ := fun H ↦
    ∑ x : Fin k × α → Bool,
      prodCubeWeight k (P_of H) x * (if C.eval x = xorPow f k x then 1 else 0)
  have hw_nonneg : ∀ H, 0 ≤ w H := fun H ↦
    mul_nonneg (pow_nonneg hδ0.le _) (pow_nonneg h1δ_nonneg _)
  have hw_sum : ∑ H : Finset (Fin k), w H = 1 := sum_finset_binom_weights δ k
  have hw_empty : w ∅ = (1 - δ) ^ k := by simp [w]
  have hw_erase_sum : ∑ H ∈ Finset.univ.erase (∅ : Finset (Fin k)), w H = 1 - (1 - δ) ^ k := by
    have hsplit := Finset.add_sum_erase Finset.univ w (Finset.mem_univ (∅ : Finset (Fin k)))
    rw [hw_empty, hw_sum] at hsplit
    linarith
  have ha_bounds_empty : 0 ≤ a ∅ ∧ a ∅ ≤ 1 := by
    have hP_nonneg : ∀ i u, 0 ≤ P_of ∅ i u := fun i u ↦ by
      simp [P_of, complementDensity_nonneg hδ0 hμ u]
    have hP_sum : ∀ i, ∑ u : α → Bool, P_of ∅ i u = 1 := fun i ↦ by
      simp [P_of, sum_complementDensity hδ0 hμ_mass]
    have hsum1 : ∑ x : Fin k × α → Bool, prodCubeWeight k (P_of ∅) x = 1 :=
      sum_prodCubeWeight_eq_one hP_sum
    refine ⟨Finset.sum_nonneg fun x _ ↦
      mul_nonneg (prodCubeWeight_nonneg hP_nonneg x) (by split_ifs <;> norm_num), ?_⟩
    calc
      a ∅ ≤ ∑ x : Fin k × α → Bool, prodCubeWeight k (P_of ∅) x * 1 := by
        refine Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left ?_ (prodCubeWeight_nonneg hP_nonneg x)
        split_ifs <;> norm_num
      _ = 1 := by simpa using hsum1
  have ha_bounds_ne : ∀ H ∈ Finset.univ.erase (∅ : Finset (Fin k)),
      1 / 2 - ε ≤ a H ∧ a H ≤ 1 / 2 + ε := by
    intro H hH
    have hHne : H.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hH)
    have h := abs_le.mp (abs_prodCubeWeight_agreement_sub_half_le hδ0 hμ hμ_mass hf_hard hHne C hC)
    exact ⟨by linarith, by linarith⟩
  have hagree_eq :
      measureAgreement C (xorPow f k) (fun _ ↦ 1) = ∑ H : Finset (Fin k), w H * a H := by
    rw [measureAgreement_def]
    simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact uniform_expect_eq_mixture_prodCubeWeight hδ0 hμ hμ_mass k
      (fun x ↦ if C.eval x = xorPow f k x then 1 else 0)
  have hsplit : ∑ H : Finset (Fin k), w H * a H =
      w ∅ * a ∅ + ∑ H ∈ Finset.univ.erase (∅ : Finset (Fin k)), w H * a H :=
    (Finset.add_sum_erase Finset.univ (fun H ↦ w H * a H)
      (Finset.mem_univ (∅ : Finset (Fin k)))).symm
  have hupper : ∑ H : Finset (Fin k), w H * a H ≤ 1 / 2 + (1 - δ) ^ k / 2 + ε := by
    rw [hsplit]
    have h1 : w ∅ * a ∅ ≤ (1 - δ) ^ k * 1 := by
      rw [hw_empty]
      exact mul_le_mul_of_nonneg_left ha_bounds_empty.2 hpow_nonneg
    have h2 : ∑ H ∈ Finset.univ.erase (∅ : Finset (Fin k)), w H * a H ≤
        (1 - (1 - δ) ^ k) * (1 / 2 + ε) := by
      calc
        ∑ H ∈ Finset.univ.erase (∅ : Finset (Fin k)), w H * a H
            ≤ ∑ H ∈ Finset.univ.erase (∅ : Finset (Fin k)), w H * (1 / 2 + ε) :=
          Finset.sum_le_sum fun H hH ↦
            mul_le_mul_of_nonneg_left (ha_bounds_ne H hH).2 (hw_nonneg H)
        _ = (1 - (1 - δ) ^ k) * (1 / 2 + ε) := by rw [← Finset.sum_mul, hw_erase_sum]
    have h3 : (1 - δ) ^ k * 1 + (1 - (1 - δ) ^ k) * (1 / 2 + ε) ≤ 1 / 2 + (1 - δ) ^ k / 2 + ε := by
      have hnonneg : 0 ≤ (1 - δ) ^ k * ε := mul_nonneg hpow_nonneg hε0
      linarith
    linarith
  have hlower : 1 / 2 - ((1 - δ) ^ k / 2 + ε) ≤ ∑ H : Finset (Fin k), w H * a H := by
    rw [hsplit]
    have h1 : (1 - δ) ^ k * 0 ≤ w ∅ * a ∅ := by
      rw [hw_empty, mul_zero]
      exact mul_nonneg hpow_nonneg ha_bounds_empty.1
    have h2 : (1 - (1 - δ) ^ k) * (1 / 2 - ε) ≤
        ∑ H ∈ Finset.univ.erase (∅ : Finset (Fin k)), w H * a H := by
      calc
        (1 - (1 - δ) ^ k) * (1 / 2 - ε)
            = ∑ H ∈ Finset.univ.erase (∅ : Finset (Fin k)), w H * (1 / 2 - ε) := by
          rw [← Finset.sum_mul, hw_erase_sum]
        _ ≤ ∑ H ∈ Finset.univ.erase (∅ : Finset (Fin k)), w H * a H :=
          Finset.sum_le_sum fun H hH ↦
            mul_le_mul_of_nonneg_left (ha_bounds_ne H hH).1 (hw_nonneg H)
    have h3 :
        1 / 2 - ((1 - δ) ^ k / 2 + ε) ≤
          (1 - δ) ^ k * 0 + (1 - (1 - δ) ^ k) * (1 / 2 - ε) := by
      have hnonneg : 0 ≤ (1 - δ) ^ k * ε := mul_nonneg hpow_nonneg hε0
      linarith
    linarith
  rw [hagree_eq]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Yao's XOR Lemma from a Hard-Core Measure**:
if `μ` is a `δ`-dense exact-mass measure (`0 < δ`) on which `f` is `(1/2 + ε, S' + 1)`-hard, then
`xorPow f k` is `(1/2 + (1 - δ)^k / 2 + ε, S')`-average-case hard. -/
theorem yao_xor_lemma_of_hardcore_measure {k S' : ℕ} {δ ε : ℝ} {μ : (α → Bool) → ℝ}
    {f : (α → Bool) → Bool} (hδ0 : 0 < δ) (hμ : IsDenseMeasure δ μ)
    (hμ_mass : ∑ u, μ u = δ * (Fintype.card (α → Bool) : ℝ))
    (hf_hard : IsHardOnMeasure f μ (1 / 2 + ε) (S' + 1)) :
    IsAverageCaseHard (xorPow f k) (1 / 2 + (1 - δ) ^ k / 2 + ε) S' := by
  have hpos : (0 : ℝ) < ∑ _ : Fin k × α → Bool, 1 := by simp
  rw [isAverageCaseHard_iff, isHardOnMeasure_iff_measureAgreement hpos]
  intro C hC
  have h := (abs_le.mp (yao_xor_lemma_of_hardcore_measure_abs hδ0 hμ hμ_mass hf_hard C hC)).2
  linarith

/-- **Yao's XOR Lemma (Two-Sided Correlation Form)**:
for `0 < δ ≤ 1` and `0 < ε < 1/2`, with `t = 2 * Nat.ceil ((4 / ε^2) * Real.log (2 / (ε * δ))) + 1`,
if `f` is `(1 - δ, S)`-average-case hard and `t * (S' + 1) + t * (t + 1) ≤ S`, then every circuit
`C : Circuit (Fin k × α)` of size at most `S'` has uniform agreement with `xorPow f k` within
`(1 - δ)^k / 2 + ε` of `1/2`. -/
theorem yao_xor_lemma_abs {k S S' : ℕ} {δ ε : ℝ} {f : (α → Bool) → Bool}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hf : IsAverageCaseHard f (1 - δ) S)
    (hsize :
      (2 * Nat.ceil ((4 / ε ^ 2) * Real.log (2 / (ε * δ))) + 1) * (S' + 1) +
        (2 * Nat.ceil ((4 / ε ^ 2) * Real.log (2 / (ε * δ))) + 1) *
          (2 * Nat.ceil ((4 / ε ^ 2) * Real.log (2 / (ε * δ))) + 2) ≤ S)
    (C : BooleanCircuit.Circuit (Fin k × α)) (hC : C.size ≤ S') :
    |measureAgreement C (xorPow f k) (fun _ ↦ 1) - 1 / 2| ≤ (1 - δ) ^ k / 2 + ε := by
  obtain ⟨μ, hμ, hμ_mass, hf_hard⟩ :=
    impagliazzo_hardcore_measure hδ0 hδ1 hε0 hε1 hf hsize
  exact yao_xor_lemma_of_hardcore_measure_abs hδ0 hμ hμ_mass hf_hard C hC

/-- **Yao's XOR Lemma (1982)**:
for `0 < δ ≤ 1` and `0 < ε < 1/2`, with `t = 2 * Nat.ceil ((4 / ε^2) * Real.log (2 / (ε * δ))) + 1`,
if `f` is `(1 - δ, S)`-average-case hard and `t * (S' + 1) + t * (t + 1) ≤ S`, then
`xorPow f k` is `(1/2 + (1 - δ)^k / 2 + ε, S')`-average-case hard. -/
theorem yao_xor_lemma {k S S' : ℕ} {δ ε : ℝ} {f : (α → Bool) → Bool}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hf : IsAverageCaseHard f (1 - δ) S)
    (hsize :
      (2 * Nat.ceil ((4 / ε ^ 2) * Real.log (2 / (ε * δ))) + 1) * (S' + 1) +
        (2 * Nat.ceil ((4 / ε ^ 2) * Real.log (2 / (ε * δ))) + 1) *
          (2 * Nat.ceil ((4 / ε ^ 2) * Real.log (2 / (ε * δ))) + 2) ≤ S) :
    IsAverageCaseHard (xorPow f k) (1 / 2 + (1 - δ) ^ k / 2 + ε) S' := by
  obtain ⟨μ, hμ, hμ_mass, hf_hard⟩ :=
    impagliazzo_hardcore_measure hδ0 hδ1 hε0 hε1 hf hsize
  exact yao_xor_lemma_of_hardcore_measure hδ0 hμ hμ_mass hf_hard

private lemma floor_256_add_one_le_floor_128 {δ ε : ℝ} {S : ℕ} (hδ0 : 0 < δ) (hδε : δ ≤ ε)
    (hε1 : ε < 1 / 2) (hS : 1024 / (ε ^ 4 * δ ^ 2) ≤ (S : ℝ)) :
    Nat.floor ((1 / 256 : ℝ) * ε ^ 2 * δ ^ 2 * S) + 1 ≤
      Nat.floor ((1 / 128 : ℝ) * ε ^ 2 * δ ^ 2 * S) := by
  have hε0 : 0 < ε := lt_of_lt_of_le hδ0 hδε
  have hε2_pos : 0 < ε ^ 2 := pow_pos hε0 2
  have hε4δ2_pos : 0 < ε ^ 4 * δ ^ 2 := mul_pos (pow_pos hε0 4) (pow_pos hδ0 2)
  have hA_ge : (16 : ℝ) < (1 / 256 : ℝ) * ε ^ 2 * δ ^ 2 * S := by
    have hmul :
        (1 / 256 : ℝ) * ε ^ 2 * δ ^ 2 * (1024 / (ε ^ 4 * δ ^ 2)) ≤
          (1 / 256 : ℝ) * ε ^ 2 * δ ^ 2 * S :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    have hred : (1 / 256 : ℝ) * ε ^ 2 * δ ^ 2 * (1024 / (ε ^ 4 * δ ^ 2)) = 4 / ε ^ 2 := by
      field_simp
      ring
    have h4 : (16 : ℝ) < 4 / ε ^ 2 := by
      rw [lt_div_iff₀ hε2_pos]
      have hε2_lt : ε ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith
      linarith
    linarith
  have hA_nonneg : 0 ≤ (1 / 256 : ℝ) * ε ^ 2 * δ ^ 2 * S := by positivity
  have hfloor_le :
      (Nat.floor ((1 / 256 : ℝ) * ε ^ 2 * δ ^ 2 * S) : ℝ) ≤
        (1 / 256 : ℝ) * ε ^ 2 * δ ^ 2 * S :=
    Nat.floor_le hA_nonneg
  have hle_real :
      ((Nat.floor ((1 / 256 : ℝ) * ε ^ 2 * δ ^ 2 * S) + 1 : ℕ) : ℝ) ≤
        (1 / 128 : ℝ) * ε ^ 2 * δ ^ 2 * S := by
    push_cast
    linarith
  exact Nat.le_floor hle_real

/-- **Yao's XOR Lemma (Explicit `Ω(ε^2 δ^2 S)` Two-Sided Correlation Form)**:
with universal constants `c = 1 / 256 > 0` and `C₀ = 1024`, whenever `0 < δ ≤ ε < 1 / 2`,
`IsAverageCaseHard f (1 - δ) S`, and `1024 / (ε ^ 4 * δ ^ 2) ≤ S`, every circuit
`C : Circuit (Fin k × α)` of size `≤ Nat.floor ((1 / 256) * ε ^ 2 * δ ^ 2 * S)` has uniform
agreement with `xorPow f k` within `(1 - δ)^k / 2 + ε` of `1 / 2`. -/
theorem yao_xor_lemma_omega_abs {k S : ℕ} {δ ε : ℝ} {f : (α → Bool) → Bool}
    (hδ0 : 0 < δ) (hδε : δ ≤ ε) (hε1 : ε < 1 / 2) (hf : IsAverageCaseHard f (1 - δ) S)
    (hS : 1024 / (ε ^ 4 * δ ^ 2) ≤ (S : ℝ)) (C : BooleanCircuit.Circuit (Fin k × α))
    (hC : C.size ≤ Nat.floor ((1 / 256 : ℝ) * ε ^ 2 * δ ^ 2 * S)) :
    |measureAgreement C (xorPow f k) (fun _ ↦ 1) - 1 / 2| ≤ (1 - δ) ^ k / 2 + ε := by
  obtain ⟨μ, hμ, hμ_mass, hf_hard⟩ := impagliazzo_hardcore_measure_omega hδ0 hδε hε1 hf hS
  have hf_hard' :=
    hf_hard.mono_size (floor_256_add_one_le_floor_128 hδ0 hδε hε1 hS)
  exact yao_xor_lemma_of_hardcore_measure_abs hδ0 hμ hμ_mass hf_hard' C hC

/-- **Yao's XOR Lemma (Explicit `Ω(ε^2 δ^2 S)` Form)**:
with universal constants `c = 1 / 256 > 0` and `C₀ = 1024`, whenever `0 < δ ≤ ε < 1 / 2`,
`IsAverageCaseHard f (1 - δ) S`, and `1024 / (ε ^ 4 * δ ^ 2) ≤ S`, `xorPow f k` is
`(1/2 + (1 - δ)^k / 2 + ε, Nat.floor ((1 / 256) * ε ^ 2 * δ ^ 2 * S))`-average-case hard. -/
theorem yao_xor_lemma_omega {k S : ℕ} {δ ε : ℝ} {f : (α → Bool) → Bool}
    (hδ0 : 0 < δ) (hδε : δ ≤ ε) (hε1 : ε < 1 / 2) (hf : IsAverageCaseHard f (1 - δ) S)
    (hS : 1024 / (ε ^ 4 * δ ^ 2) ≤ (S : ℝ)) :
    IsAverageCaseHard (xorPow f k) (1 / 2 + (1 - δ) ^ k / 2 + ε)
      (Nat.floor ((1 / 256 : ℝ) * ε ^ 2 * δ ^ 2 * S)) := by
  obtain ⟨μ, hμ, hμ_mass, hf_hard⟩ := impagliazzo_hardcore_measure_omega hδ0 hδε hε1 hf hS
  have hf_hard' :=
    hf_hard.mono_size (floor_256_add_one_le_floor_128 hδ0 hδε hε1 hS)
  exact yao_xor_lemma_of_hardcore_measure hδ0 hμ hμ_mass hf_hard'

end YaoXorLemma

/-! ### 5. Concrete Witnesses on `Fin 2 → Bool` and `Fin 3 → Bool` -/

section Witnesses

private theorem size_zero_eval_const_or_var {β : Type*} (C : BooleanCircuit.Circuit β)
    (hC : C.size = 0) :
    (∀ x : β → Bool, C.eval x = true) ∨
    (∀ x : β → Bool, C.eval x = false) ∨
    (∃ i : β, ∀ x : β → Bool, C.eval x = x i) := by
  cases h : C.output with
  | const b =>
    cases b
    · right; left; intro x; simp [BooleanCircuit.Circuit.eval_def, h]
    · left; intro x; simp [BooleanCircuit.Circuit.eval_def, h]
  | input i =>
    right; right; refine ⟨i, fun x ↦ ?_⟩
    simp [BooleanCircuit.Circuit.eval_def, h]
  | gate j =>
    exact Fin.elim0 (j.cast hC)

private lemma card_filter_xorPow2_const (b : Bool) :
    (Finset.univ.filter fun x : Fin 2 × Fin 2 → Bool ↦
        b = xorPow (fun u : Fin 2 → Bool ↦ bne (u 0) (u 1)) 2 x).card =
      8 := by
  have hbij :
      (Finset.univ.filter fun x : Fin 2 × Fin 2 → Bool ↦
          b = xorPow (fun u : Fin 2 → Bool ↦ bne (u 0) (u 1)) 2 x).card =
        (Finset.univ.filter fun q : Bool × Bool × Bool × Bool ↦
          b = xor (bne q.1 q.2.1) (bne q.2.2.1 q.2.2.2)).card := by
    let e : (Fin 2 × Fin 2 → Bool) ≃ Bool × Bool × Bool × Bool :=
      { toFun := fun x ↦ (x (0, 0), x (0, 1), x (1, 0), x (1, 1))
        invFun := fun q p ↦
          if p.1 = 0 then (if p.2 = 0 then q.1 else q.2.1)
          else (if p.2 = 0 then q.2.2.1 else q.2.2.2)
        left_inv := fun x ↦ by
          ext ⟨i, j⟩
          fin_cases i <;> fin_cases j <;> rfl
        right_inv := fun ⟨a, b, c, d⟩ ↦ rfl }
    refine Finset.card_bij (fun x _ ↦ e x) (fun x hx ↦ ?_) (fun x y _ _ h ↦ e.injective h)
      (fun q hq ↦ ⟨e.symm q, ?_, e.apply_symm_apply q⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      simpa [e, xorPow, xorBoolFold_succ, xorBoolFold_zero] using hx
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      simpa [e, xorPow, xorBoolFold_succ, xorBoolFold_zero] using hq
  rw [hbij]
  cases b <;> decide

private lemma card_filter_xorPow2_var (p : Fin 2 × Fin 2) :
    (Finset.univ.filter fun x : Fin 2 × Fin 2 → Bool ↦
        x p = xorPow (fun u : Fin 2 → Bool ↦ bne (u 0) (u 1)) 2 x).card =
      8 := by
  have hbij :
      (Finset.univ.filter fun x : Fin 2 × Fin 2 → Bool ↦
          x p = xorPow (fun u : Fin 2 → Bool ↦ bne (u 0) (u 1)) 2 x).card =
        (Finset.univ.filter fun q : Bool × Bool × Bool × Bool ↦
          (if p.1 = 0 then (if p.2 = 0 then q.1 else q.2.1)
           else (if p.2 = 0 then q.2.2.1 else q.2.2.2)) =
            xor (bne q.1 q.2.1) (bne q.2.2.1 q.2.2.2)).card := by
    let e : (Fin 2 × Fin 2 → Bool) ≃ Bool × Bool × Bool × Bool :=
      { toFun := fun x ↦ (x (0, 0), x (0, 1), x (1, 0), x (1, 1))
        invFun := fun q r ↦
          if r.1 = 0 then (if r.2 = 0 then q.1 else q.2.1)
          else (if r.2 = 0 then q.2.2.1 else q.2.2.2)
        left_inv := fun x ↦ by
          ext ⟨i, j⟩
          fin_cases i <;> fin_cases j <;> rfl
        right_inv := fun ⟨a, b, c, d⟩ ↦ rfl }
    refine Finset.card_bij (fun x _ ↦ e x) (fun x hx ↦ ?_) (fun x y _ _ h ↦ e.injective h)
      (fun q hq ↦ ⟨e.symm q, ?_, e.apply_symm_apply q⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        simpa [e, xorPow, xorBoolFold_succ, xorBoolFold_zero] using hx
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        simpa [e, xorPow, xorBoolFold_succ, xorBoolFold_zero] using hq
  rw [hbij]
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> decide

private lemma isAverageCaseHard_xorPow2_zero :
    IsAverageCaseHard
      (xorPow (fun u : Fin 2 → Bool ↦ bne (u 0) (u 1)) 2) (1 / 2) 0 := by
  rw [isAverageCaseHard_iff_card]
  intro C hC
  have hC0 : C.size = 0 := Nat.le_zero.mp hC
  have hcard : (Fintype.card (Fin 2 × Fin 2 → Bool) : ℝ) = 16 := by simp
  rw [hcard]
  rcases size_zero_eval_const_or_var C hC0 with htrue | hfalse | ⟨p, hp⟩
  · have hfilt :
        (Finset.univ.filter fun x : Fin 2 × Fin 2 → Bool ↦
            C.eval x = xorPow (fun u : Fin 2 → Bool ↦ bne (u 0) (u 1)) 2 x).card =
          8 := by
      simpa [htrue] using card_filter_xorPow2_const true
    rw [hfilt]; norm_num
  · have hfilt :
        (Finset.univ.filter fun x : Fin 2 × Fin 2 → Bool ↦
            C.eval x = xorPow (fun u : Fin 2 → Bool ↦ bne (u 0) (u 1)) 2 x).card =
          8 := by
      simpa [hfalse] using card_filter_xorPow2_const false
    rw [hfilt]; norm_num
  · have hfilt :
        (Finset.univ.filter fun x : Fin 2 × Fin 2 → Bool ↦
            C.eval x = xorPow (fun u : Fin 2 → Bool ↦ bne (u 0) (u 1)) 2 x).card =
          8 := by
      simpa [hp] using card_filter_xorPow2_var p
    rw [hfilt]; norm_num

private def parity3 (u : Fin 3 → Bool) : Bool := xor (u 0) (xor (u 1) (u 2))

private lemma circuit_size_one_misses_coord (C : BooleanCircuit.Circuit (Fin 3))
    (hC : C.size ≤ 1) :
    ∃ i₀ : Fin 3, ∀ u v : Fin 3 → Bool, (∀ j ≠ i₀, u j = v j) → C.eval u = C.eval v := by
  have hwire0 : ∀ (w : BooleanCircuit.Wire (Fin 3) 0),
      ∃ s : Finset (Fin 3), s.card ≤ 1 ∧
        ∀ (u v : Fin 3 → Bool) (pu pv : Fin 0 → Bool), (∀ j ∈ s, u j = v j) →
          w.evalVal u pu = w.evalVal v pv := by
    intro w
    cases w with
    | const b => exact ⟨∅, by simp, fun u v _ _ _ ↦ by cases b <;> rfl⟩
    | input j => exact ⟨{j}, by simp, fun u v _ _ h ↦ h j (Finset.mem_singleton_self j)⟩
    | gate k => exact Fin.elim0 k
  have hgate0 : ∀ (g : BooleanCircuit.Gate (Fin 3) 0),
      ∃ s : Finset (Fin 3), s.card ≤ 2 ∧
        ∀ (u v : Fin 3 → Bool) (pu pv : Fin 0 → Bool), (∀ j ∈ s, u j = v j) →
          g.evalVal u pu = g.evalVal v pv := by
    intro g
    cases g with
    | compl w =>
      obtain ⟨s, hs, heq⟩ := hwire0 w
      exact ⟨s, by omega, fun u v pu pv huv ↦ by simp [heq u v pu pv huv]⟩
    | inf w₁ w₂ =>
      obtain ⟨s₁, hs₁, heq₁⟩ := hwire0 w₁
      obtain ⟨s₂, hs₂, heq₂⟩ := hwire0 w₂
      refine ⟨s₁ ∪ s₂, le_trans (Finset.card_union_le s₁ s₂) (by omega), fun u v pu pv huv ↦ ?_⟩
      simp [heq₁ u v pu pv fun j hj ↦ huv j (Finset.mem_union_left s₂ hj),
        heq₂ u v pu pv fun j hj ↦ huv j (Finset.mem_union_right s₁ hj)]
    | sup w₁ w₂ =>
      obtain ⟨s₁, hs₁, heq₁⟩ := hwire0 w₁
      obtain ⟨s₂, hs₂, heq₂⟩ := hwire0 w₂
      refine ⟨s₁ ∪ s₂, le_trans (Finset.card_union_le s₁ s₂) (by omega), fun u v pu pv huv ↦ ?_⟩
      simp [heq₁ u v pu pv fun j hj ↦ huv j (Finset.mem_union_left s₂ hj),
        heq₂ u v pu pv fun j hj ↦ huv j (Finset.mem_union_right s₁ hj)]
  by_cases h0 : C.size = 0
  · rcases size_zero_eval_const_or_var C h0 with htrue | hfalse | ⟨i, hi⟩
    · refine ⟨0, fun u v _ ↦ by rw [htrue u, htrue v]⟩
    · refine ⟨0, fun u v _ ↦ by rw [hfalse u, hfalse v]⟩
    · refine ⟨if i = 0 then 1 else 0, fun u v huv ↦ ?_⟩
      rw [hi u, hi v]
      apply huv
      split_ifs with h <;> intro heq <;> simp_all
  · have h1 : C.size = 1 := by omega
    have hgate_vars : ∃ s : Finset (Fin 3), s.card ≤ 2 ∧
        ∀ u v : Fin 3 → Bool, (∀ j ∈ s, u j = v j) →
          C.gateVal u ⟨0, by omega⟩ = C.gateVal v ⟨0, by omega⟩ := by
      obtain ⟨s, hs, heq⟩ := hgate0 (C.gates ⟨0, by omega⟩)
      refine ⟨s, hs, fun u v huv ↦ ?_⟩
      rw [C.gateVal_eq u, C.gateVal_eq v]
      exact heq u v _ _ huv
    have hout : ∃ s : Finset (Fin 3), s.card ≤ 2 ∧
        ∀ u v : Fin 3 → Bool, (∀ j ∈ s, u j = v j) → C.eval u = C.eval v := by
      cases ho : C.output with
      | const b =>
        refine ⟨∅, by simp, fun u v _ ↦ ?_⟩
        simp [BooleanCircuit.Circuit.eval_def, ho]
      | input j =>
        refine ⟨{j}, by simp, fun u v huv ↦ ?_⟩
        simp [BooleanCircuit.Circuit.eval_def, ho, huv j (Finset.mem_singleton_self j)]
      | gate k =>
        obtain ⟨s, hs_card, hs_eq⟩ := hgate_vars
        refine ⟨s, hs_card, fun u v huv ↦ ?_⟩
        have hk0 : k = ⟨0, by omega⟩ := by ext; omega
        simp [BooleanCircuit.Circuit.eval_def, ho, hk0, hs_eq u v huv]
    obtain ⟨s, hs_card, hs_eq⟩ := hout
    have hsne : (Finset.univ \ s).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin]
      omega
    obtain ⟨i₀, hi₀⟩ := hsne
    have hi₀_notin : i₀ ∉ s := (Finset.mem_sdiff.mp hi₀).2
    refine ⟨i₀, fun u v huv ↦ hs_eq u v fun j hj ↦ huv j (fun heq ↦ hi₀_notin (heq ▸ hj))⟩

private lemma isHardOnMeasure_parity3_one :
    IsHardOnMeasure parity3 (fun _ ↦ 1) (1 / 2 + 0) 1 := by
  intro C hC
  obtain ⟨i₀, hi₀⟩ := circuit_size_one_misses_coord C hC
  let flip : (Fin 3 → Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun u j ↦ if j = i₀ then !(u i₀) else u j
      invFun := fun u j ↦ if j = i₀ then !(u i₀) else u j
      left_inv := fun u ↦ by
        ext j
        by_cases hj : j = i₀ <;> simp [hj]
      right_inv := fun u ↦ by
        ext j
        by_cases hj : j = i₀ <;> simp [hj] }
  have heval_flip : ∀ u, C.eval (flip u) = C.eval u := fun u ↦
    hi₀ (flip u) u fun j hj ↦ by simp [flip, hj]
  have hpar_flip : ∀ u, parity3 (flip u) = !(parity3 u) := by
    intro u
    fin_cases i₀ <;>
      cases h0 : u 0 <;> cases h1 : u 1 <;> cases h2 : u 2 <;>
      simp [parity3, flip, h0, h1, h2]
  have hsum_flip :
      ∑ u : Fin 3 → Bool, (1 : ℝ) * (if C.eval u = parity3 u then 1 else 0) =
        ∑ u : Fin 3 → Bool, (1 : ℝ) * (if C.eval u ≠ parity3 u then 1 else 0) := by
    refine Fintype.sum_equiv flip _ _ fun u ↦ ?_
    rw [heval_flip u, hpar_flip u]
    cases C.eval u <;> cases parity3 u <;> simp
  have hsum_total :
      (∑ u : Fin 3 → Bool, (1 : ℝ) * (if C.eval u = parity3 u then 1 else 0)) +
          (∑ u : Fin 3 → Bool, (1 : ℝ) * (if C.eval u ≠ parity3 u then 1 else 0)) =
        ∑ _ : Fin 3 → Bool, (1 : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h : C.eval u = parity3 u <;> simp [h]
  linarith

/-- Concrete witnesses on `Fin 2 → Bool` and `Fin 3 → Bool`:
1. Exact evaluation of `xorPow` on two-variable parity for `k = 0, 1, 2`.
2. `xorPow (fun u : Fin 2 → Bool ↦ bne (u 0) (u 1)) 2` is `(1/2, 0)`-average-case hard.
3. Non-vacuous joint-hypothesis witness for `yao_xor_lemma_of_hardcore_measure` using
   `3`-variable parity at `δ = 1`, `ε = 0`, `S' = 0`. -/
example :
    (∀ x : Fin 0 × Fin 2 → Bool,
      xorPow (fun u : Fin 2 → Bool ↦ bne (u 0) (u 1)) 0 x = false) ∧
    (∀ x : Fin 1 × Fin 2 → Bool,
      xorPow (fun u : Fin 2 → Bool ↦ bne (u 0) (u 1)) 1 x = bne (x (0, 0)) (x (0, 1))) ∧
    (∀ x : Fin 2 × Fin 2 → Bool,
      xorPow (fun u : Fin 2 → Bool ↦ bne (u 0) (u 1)) 2 x =
        xor (bne (x (0, 0)) (x (0, 1))) (bne (x (1, 0)) (x (1, 1)))) ∧
    IsAverageCaseHard (xorPow (fun u : Fin 2 → Bool ↦ bne (u 0) (u 1)) 2) (1 / 2) 0 ∧
    (∀ k : ℕ, IsAverageCaseHard (xorPow parity3 k) (1 / 2 + (1 - (1 : ℝ)) ^ k / 2 + 0) 0) := by
  refine ⟨fun x ↦ xorPow_zero _ x, fun x ↦ by simp [xorPow, xorBoolFold_succ],
    fun x ↦ by simp [xorPow, xorBoolFold_succ], isAverageCaseHard_xorPow2_zero, fun k ↦ ?_⟩
  exact yao_xor_lemma_of_hardcore_measure (by norm_num) (isDenseMeasure_one le_rfl)
    (by simp) isHardOnMeasure_parity3_one

end Witnesses

end PaperLib.Complexity
