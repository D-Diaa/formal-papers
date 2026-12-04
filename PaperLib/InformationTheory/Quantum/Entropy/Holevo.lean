/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.LinearAlgebra.TraceNorm.RegularBlock

import Mathlib.LinearAlgebra.Lagrange
import PaperLib.Analysis.Matrix.BlockPerturbation
import PaperLib.LinearAlgebra.Charpoly.Algebraic
import PaperLib.LinearAlgebra.End.Projective

/-!
# Holevo Information, Orthogonal-Block Entropy, and Equicorrelated Gram Spectra

For finite quantum systems represented by density matrices `Matrix m m 𝕜` over `[RCLike 𝕜]`
(`ℝ` or `ℂ`), all results in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). The module develops:

* `Real.negMulLogTwo`: the base-2 binary entropy summand `-x log₂ x` (with `0 log₂ 0 = 0`), its
  multiplicative law, continuity, and strict concavity on `[0, ∞)`;
* `Matrix.holevoInfoTwo`: the base-2 Holevo χ-quantity of a finite ensemble `(p, ρ)` in bits, its
  nonnegativity (concavity of von Neumann entropy), Shannon upper bound (Holevo mixture bound),
  and invariance under isometric conjugation;
* Orthogonal-block additivity of von Neumann entropy (`S` and `S₂`) across pairwise orthogonal
  Hermitian matrices (`A * B = 0`) and block-diagonal matrices `Matrix.fromBlocks T₁ 0 0 T₂`;
* Gram-matrix duality equating the von Neumann entropy of a weighted pure-state ensemble
  `∑ᵢ wᵢ |uᵢ⟩⟨uᵢ|` to that of its weighted Gram matrix `(√(wᵢ wⱼ) ⟨uᵢ, uⱼ⟩)ᵢⱼ`;
* Exact characteristic polynomial and closed-form von Neumann entropy of equicorrelated matrices
  `a • 1 + b • allOnes ι ι 𝕜`.

## Main definitions

- `Real.negMulLogTwo`: base-2 binary entropy summand `x ↦ -x log x / log 2`.
- `Matrix.holevoInfoTwo`: base-2 Holevo χ-information `S₂(∑ᵢ pᵢ ρᵢ) - ∑ᵢ pᵢ S₂(ρᵢ)`.

## Main results

- `Real.negMulLogTwo_def`, `Real.negMulLogTwo_zero`, `Real.negMulLogTwo_one`,
  `Real.negMulLogTwo_nonneg`, `Real.negMulLogTwo_mul`, `Real.continuous_negMulLogTwo`,
  `Real.strictConcaveOn_negMulLogTwo`.
- `Matrix.holevoInfoTwo_def`, `Matrix.holevoInfoTwo_nonneg`, `Matrix.holevoInfoTwo_le`,
  `Matrix.holevoInfoTwo_conj_of_conjTranspose_mul_self`.
- `Matrix.IsHermitian.vonNeumannEntropy_add_of_mul_eq_zero`,
  `Matrix.IsHermitian.vonNeumannEntropyTwo_add_of_mul_eq_zero`,
  `Matrix.vonNeumannEntropy_sum_of_pairwise_mul_eq_zero`,
  `Matrix.vonNeumannEntropyTwo_sum_of_pairwise_mul_eq_zero`,
  `Matrix.vonNeumannEntropyTwo_fromBlocks_zero`.
- `Matrix.vonNeumannEntropy_sum_smul_pureVecDensity_eq_gram`,
  `Matrix.vonNeumannEntropyTwo_sum_smul_pureVecDensity_eq_gram`,
  `Matrix.vonNeumannEntropy_sum_smul_pureStateDensity_eq_gram`,
  `Matrix.vonNeumannEntropyTwo_sum_smul_pureStateDensity_eq_gram`.
- `Matrix.charpoly_smul_one_add_smul_allOnes`,
  `Matrix.vonNeumannEntropy_smul_one_add_smul_allOnes`,
  `Matrix.vonNeumannEntropyTwo_smul_one_add_smul_allOnes`.

## References

* A. S. Holevo, *Some estimates for the amount of information transmittable by a quantum
  communication channel*, Problems of Information Transmission **9** (1973), 177–183,
  Zbl 0317.94003.
* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press (2018),
  ISBN 9781107180567, doi:10.1017/9781316848142.
* M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
  University Press (2000), ISBN 9780521635035.
* F. Leditzky, E. Kaur, N. Datta, and M. M. Wilde, *Approaches for approximate additivity of the
  Holevo information of quantum channels*, Phys. Rev. A **97** (2018), 012332,
  doi:10.1103/physreva.97.012332.

## Tags

Holevo information, von Neumann entropy, binary entropy, Gram matrix, equicorrelated matrix,
quantum information
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix

/-! ### Section 1: Base-2 Binary Entropy Summand -/

namespace Real

/-- The base-2 binary entropy summand `x ↦ -x log x / log 2` (vanishing at `x = 0` and `x = 1`).
-/
def negMulLogTwo (x : ℝ) : ℝ :=
  Real.negMulLog x / Real.log 2

/-- Definitional expansion of `Real.negMulLogTwo`. -/
theorem negMulLogTwo_def (x : ℝ) :
    Real.negMulLogTwo x = Real.negMulLog x / Real.log 2 := by
  rw [negMulLogTwo]

/-- `Real.negMulLogTwo` vanishes at `0`. -/
@[simp]
theorem negMulLogTwo_zero : Real.negMulLogTwo 0 = 0 := by
  simp [negMulLogTwo_def]

/-- `Real.negMulLogTwo` vanishes at `1`. -/
@[simp]
theorem negMulLogTwo_one : Real.negMulLogTwo 1 = 0 := by
  simp [negMulLogTwo_def]

/-- `Real.negMulLogTwo` is nonnegative on `[0, 1]`. -/
theorem negMulLogTwo_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ Real.negMulLogTwo x :=
  div_nonneg (Real.negMulLog_nonneg h0 h1) (Real.log_pos one_lt_two).le

/-- Multiplicative derivation identity for `Real.negMulLogTwo`. -/
theorem negMulLogTwo_mul (x y : ℝ) :
    Real.negMulLogTwo (x * y) = y * Real.negMulLogTwo x + x * Real.negMulLogTwo y := by
  simp only [negMulLogTwo_def, Real.negMulLog_mul]
  ring

/-- `Real.negMulLogTwo` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_negMulLogTwo : Continuous Real.negMulLogTwo :=
  Real.continuous_negMulLog.div_const (Real.log 2)

/-- `Real.negMulLogTwo` is strictly concave on `[0, ∞)`. -/
theorem strictConcaveOn_negMulLogTwo : StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) Real.negMulLogTwo := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlt := Real.strictConcaveOn_negMulLog.2 hx hy hxy ha hb hab
  simpa only [negMulLogTwo_def, smul_eq_mul, add_div, mul_div_assoc'] using
    div_lt_div_of_pos_right hlt hlog

end Real

/-! ### Section 2: Holevo Information -/

namespace Matrix

section Holevo

variable {ι 𝕜 m : Type*} [RCLike 𝕜] [Fintype ι] [Fintype m] [DecidableEq m]

/-- The *Holevo information* `χ({pᵢ, ρᵢ}) = S(∑ᵢ pᵢ ρᵢ) - ∑ᵢ pᵢ S(ρᵢ)` (in nats) of a finite
ensemble of matrices `ρ : ι → Matrix m m 𝕜` weighted by `p : ι → ℝ`. -/
private def holevoInfo (p : ι → ℝ) (ρ : ι → Matrix m m 𝕜) : ℝ :=
  (∑ i, p i • ρ i).vonNeumannEntropy - ∑ i, p i * (ρ i).vonNeumannEntropy

/-- Definitional expansion of `Matrix.holevoInfo`. -/
private theorem holevoInfo_def (p : ι → ℝ) (ρ : ι → Matrix m m 𝕜) :
    holevoInfo p ρ =
      (∑ i, p i • ρ i).vonNeumannEntropy - ∑ i, p i * (ρ i).vonNeumannEntropy := by
  rw [holevoInfo]

/-- The *base-2 Holevo information* `χ₂({pᵢ, ρᵢ}) = S₂(∑ᵢ pᵢ ρᵢ) - ∑ᵢ pᵢ S₂(ρᵢ)` (in bits)
of a finite ensemble `ρ : ι → Matrix m m 𝕜` weighted by `p : ι → ℝ`. -/
def holevoInfoTwo (p : ι → ℝ) (ρ : ι → Matrix m m 𝕜) : ℝ :=
  (∑ i, p i • ρ i).vonNeumannEntropyTwo - ∑ i, p i * (ρ i).vonNeumannEntropyTwo

/-- Definitional expansion of `Matrix.holevoInfoTwo`. -/
theorem holevoInfoTwo_def (p : ι → ℝ) (ρ : ι → Matrix m m 𝕜) :
    holevoInfoTwo p ρ =
      (∑ i, p i • ρ i).vonNeumannEntropyTwo - ∑ i, p i * (ρ i).vonNeumannEntropyTwo := by
  rw [holevoInfoTwo]

/-- Base-2 Holevo information equals natural-logarithm Holevo information divided by `log 2`. -/
private theorem holevoInfoTwo_eq_div_log_two (p : ι → ℝ) (ρ : ι → Matrix m m 𝕜) :
    holevoInfoTwo p ρ = holevoInfo p ρ / Real.log 2 := by
  simp only [holevoInfoTwo_def, holevoInfo_def, vonNeumannEntropyTwo_def, mul_div_assoc',
    ← Finset.sum_div, sub_div]

/-- **Nonnegativity of Holevo information** (concavity of von Neumann entropy): for any finite
probability distribution `p` and positive semidefinite operators `ρ`, `0 ≤ χ({pᵢ, ρᵢ})`. -/
private theorem holevoInfo_nonneg {p : ι → ℝ} {ρ : ι → Matrix m m 𝕜}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hρ : ∀ i, (ρ i).PosSemidef) :
    0 ≤ holevoInfo p ρ := by
  rw [holevoInfo_def, sub_nonneg]
  exact sum_mul_vonNeumannEntropy_le Finset.univ (fun i _ ↦ hp i) hp1 (fun i _ ↦ hρ i)

/-- **Nonnegativity of base-2 Holevo information**: `0 ≤ χ₂({pᵢ, ρᵢ})`. -/
theorem holevoInfoTwo_nonneg {p : ι → ℝ} {ρ : ι → Matrix m m 𝕜}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hρ : ∀ i, (ρ i).PosSemidef) :
    0 ≤ holevoInfoTwo p ρ := by
  rw [holevoInfoTwo_eq_div_log_two]
  exact div_nonneg (holevoInfo_nonneg hp hp1 hρ) (Real.log_pos one_lt_two).le

/-- **Holevo Shannon upper bound**: for any ensemble of density matrices `ρᵢ` with nonnegative
weights `pᵢ`, `χ({pᵢ, ρᵢ}) ≤ ∑ᵢ -pᵢ log pᵢ`. -/
private theorem holevoInfo_le {p : ι → ℝ} {ρ : ι → Matrix m m 𝕜}
    (hp : ∀ i, 0 ≤ p i) (hρ : ∀ i, (ρ i).IsDensityMatrix) :
    holevoInfo p ρ ≤ ∑ i, Real.negMulLog (p i) := by
  have hmix := vonNeumannEntropy_sum_smul_le Finset.univ (fun i _ ↦ hp i)
    (fun i _ ↦ (hρ i).posSemidef)
  have htr : ∀ i, RCLike.re (ρ i).trace = 1 := fun i ↦ (hρ i).re_trace
  simp only [htr, mul_one, Finset.sum_add_distrib] at hmix
  rw [holevoInfo_def]
  linarith

/-- **Base-2 Holevo Shannon upper bound**: `χ₂({pᵢ, ρᵢ}) ≤ ∑ᵢ -pᵢ log₂ pᵢ`. -/
theorem holevoInfoTwo_le {p : ι → ℝ} {ρ : ι → Matrix m m 𝕜}
    (hp : ∀ i, 0 ≤ p i) (hρ : ∀ i, (ρ i).IsDensityMatrix) :
    holevoInfoTwo p ρ ≤ ∑ i, Real.negMulLogTwo (p i) := by
  rw [holevoInfoTwo_eq_div_log_two]
  simp only [Real.negMulLogTwo_def, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (holevoInfo_le hp hρ) (Real.log_pos one_lt_two).le

/-- Holevo information is invariant under isometric conjugation `ρᵢ ↦ W * ρᵢ * Wᴴ`
(`Wᴴ * W = 1`). -/
private theorem holevoInfo_conj_of_conjTranspose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n m 𝕜} (hW : Wᴴ * W = 1) (p : ι → ℝ) (ρ : ι → Matrix m m 𝕜) :
    holevoInfo p (fun i ↦ W * ρ i * Wᴴ) = holevoInfo p ρ := by
  have hsum : ∑ i, p i • (W * ρ i * Wᴴ) = W * (∑ i, p i • ρ i) * Wᴴ := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [holevoInfo_def, holevoInfo_def, hsum, vonNeumannEntropy_conj_of_conjTranspose_mul_self hW]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vonNeumannEntropy_conj_of_conjTranspose_mul_self hW]

/-- Base-2 Holevo information is invariant under isometric conjugation `ρᵢ ↦ W * ρᵢ * Wᴴ`
(`Wᴴ * W = 1`). -/
theorem holevoInfoTwo_conj_of_conjTranspose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n m 𝕜} (hW : Wᴴ * W = 1) (p : ι → ℝ) (ρ : ι → Matrix m m 𝕜) :
    holevoInfoTwo p (fun i ↦ W * ρ i * Wᴴ) = holevoInfoTwo p ρ := by
  rw [holevoInfoTwo_eq_div_log_two, holevoInfoTwo_eq_div_log_two,
    holevoInfo_conj_of_conjTranspose_mul_self hW]

end Holevo

/-! ### Section 3: Orthogonal-Block Additivity of von Neumann Entropy -/

section OrthogonalAdditivity

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

private lemma add_pow_of_mul_eq_zero {R : Type*} [Semiring R] {A B : R}
    (hAB : A * B = 0) (hBA : B * A = 0) :
    ∀ k : ℕ, 1 ≤ k → (A + B) ^ k = A ^ k + B ^ k
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := add_pow_of_mul_eq_zero hAB hBA (k + 1) (by omega)
    rw [pow_succ, ih, add_mul, mul_add, mul_add]
    have h1 : A ^ (k + 1) * B = 0 := by
      rw [pow_succ, mul_assoc, hAB, mul_zero]
    have h2 : B ^ (k + 1) * A = 0 := by
      rw [pow_succ, mul_assoc, hBA, mul_zero]
    rw [h1, h2, add_zero, zero_add, ← pow_succ, ← pow_succ]

private lemma cfc_add_of_mul_eq_zero {A B : Matrix m m 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hAB : A * B = 0) {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    cfc f (A + B) = cfc f A + cfc f B := by
  classical
  have hBA : B * A = 0 := by
    calc B * A = Bᴴ * Aᴴ := by rw [hB.eq, hA.eq]
      _ = (A * B)ᴴ := (conjTranspose_mul A B).symm
      _ = 0 := by rw [hAB, conjTranspose_zero]
  have hABh : (A + B).IsHermitian := hA.add hB
  set s : Finset ℝ :=
    insert 0 (A.finite_real_spectrum.toFinset ∪ B.finite_real_spectrum.toFinset ∪
      (A + B).finite_real_spectrum.toFinset)
  set q : Polynomial ℝ := Lagrange.interpolate s id f
  have hq : ∀ t ∈ s, q.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
  have hq0 : q.eval 0 = 0 := (hq 0 (Finset.mem_insert_self 0 _)).trans hf0
  have hcoeff0 : q.coeff 0 = 0 := by simpa [Polynomial.coeff_zero_eq_eval_zero] using hq0
  have hcfc (M : Matrix m m 𝕜) (hM : M.IsHermitian)
      (hsub : M.finite_real_spectrum.toFinset ⊆ s) :
      cfc f M = Polynomial.aeval M (q.map (algebraMap ℝ 𝕜)) := by
    rw [Polynomial.aeval_map_algebraMap, ← cfc_polynomial q M hM.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (hsub (by simpa using ht))).symm
  have hsA : A.finite_real_spectrum.toFinset ⊆ s := fun x hx ↦ by simp [s, hx]
  have hsB : B.finite_real_spectrum.toFinset ⊆ s := fun x hx ↦ by simp [s, hx]
  have hsAB : (A + B).finite_real_spectrum.toFinset ⊆ s := fun x hx ↦ by simp [s, hx]
  rw [hcfc (A + B) hABh hsAB, hcfc A hA hsA, hcfc B hB hsB]
  have haeval (M : Matrix m m 𝕜) :
      Polynomial.aeval M (q.map (algebraMap ℝ 𝕜)) =
        ∑ k ∈ q.support, (algebraMap ℝ 𝕜 (q.coeff k)) • M ^ k := by
    conv_lhs => rw [q.as_sum_support_C_mul_X_pow, Polynomial.map_sum]
    simp [map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Algebra.smul_def]
  rw [haeval (A + B), haeval A, haeval B, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : 1 ≤ k :=
    Nat.one_le_iff_ne_zero.mpr fun h0 ↦ Polynomial.mem_support_iff.mp hk (h0 ▸ hcoeff0)
  rw [add_pow_of_mul_eq_zero hAB hBA k hk0, smul_add]

/-- **Orthogonal additivity of von Neumann entropy**: if `A` and `B` are Hermitian matrices with
`A * B = 0`, then `S(A + B) = S(A) + S(B)`. -/
theorem IsHermitian.vonNeumannEntropy_add_of_mul_eq_zero {A B : Matrix m m 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A * B = 0) :
    (A + B).vonNeumannEntropy = A.vonNeumannEntropy + B.vonNeumannEntropy := by
  rw [vonNeumannEntropy_def, vonNeumannEntropy_def, vonNeumannEntropy_def,
    cfc_add_of_mul_eq_zero hA hB hAB Real.negMulLog_zero, trace_add, map_add]

/-- **Orthogonal additivity of base-2 von Neumann entropy**: if `A` and `B` are Hermitian with
`A * B = 0`, then `S₂(A + B) = S₂(A) + S₂(B)`. -/
theorem IsHermitian.vonNeumannEntropyTwo_add_of_mul_eq_zero {A B : Matrix m m 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A * B = 0) :
    (A + B).vonNeumannEntropyTwo = A.vonNeumannEntropyTwo + B.vonNeumannEntropyTwo := by
  simp only [vonNeumannEntropyTwo_def, hA.vonNeumannEntropy_add_of_mul_eq_zero hB hAB, add_div]

/-- For any finite collection of pairwise orthogonal Hermitian matrices `{ρᵢ}_{i ∈ s}`
(`ρᵢ * ρⱼ = 0` for `i ≠ j`), `S(∑ᵢ ρᵢ) = ∑ᵢ S(ρᵢ)`. -/
theorem vonNeumannEntropy_sum_of_pairwise_mul_eq_zero {ι : Type*} (s : Finset ι)
    {ρ : ι → Matrix m m 𝕜} (hρ : ∀ i ∈ s, (ρ i).IsHermitian)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ i * ρ j = 0) :
    (∑ i ∈ s, ρ i).vonNeumannEntropy = ∑ i ∈ s, (ρ i).vonNeumannEntropy := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have haH := hρ a (Finset.mem_insert_self a s)
    have hsH : (∑ i ∈ s, ρ i).IsHermitian := by
      rw [IsHermitian, conjTranspose_sum]
      exact Finset.sum_congr rfl fun i hi ↦ (hρ i (Finset.mem_insert_of_mem hi)).eq
    have hmul : ρ a * ∑ i ∈ s, ρ i = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun i hi ↦ horth a (Finset.mem_insert_self a s) i
        (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    rw [haH.vonNeumannEntropy_add_of_mul_eq_zero hsH hmul,
      ih (fun i hi ↦ hρ i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij ↦ horth i (Finset.mem_insert_of_mem hi) j
          (Finset.mem_insert_of_mem hj) hij)]

/-- Base-2 von Neumann entropy is additive over finite sums of pairwise orthogonal Hermitian
matrices. -/
theorem vonNeumannEntropyTwo_sum_of_pairwise_mul_eq_zero {ι : Type*} (s : Finset ι)
    {ρ : ι → Matrix m m 𝕜} (hρ : ∀ i ∈ s, (ρ i).IsHermitian)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ i * ρ j = 0) :
    (∑ i ∈ s, ρ i).vonNeumannEntropyTwo = ∑ i ∈ s, (ρ i).vonNeumannEntropyTwo := by
  simp only [vonNeumannEntropyTwo_def,
    vonNeumannEntropy_sum_of_pairwise_mul_eq_zero s hρ horth, ← Finset.sum_div]

private lemma vonNeumannEntropy_of_injective_embed {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {f : α → β} (hf : Function.Injective f) {T : Matrix α α 𝕜}
    {B : Matrix β β 𝕜}
    (hB : (Matrix.of fun x j ↦ if x = f j then (1 : 𝕜) else 0) * T *
      (Matrix.of fun x j ↦ if x = f j then (1 : 𝕜) else 0)ᴴ = B) :
    B.vonNeumannEntropy = T.vonNeumannEntropy := by
  let W : Matrix β α 𝕜 := Matrix.of fun x j ↦ if x = f j then 1 else 0
  have hW : Wᴴ * W = 1 := by
    ext i j
    simp [W, Matrix.mul_apply, Matrix.one_apply, hf.eq_iff, eq_comm]
  rw [← hB, vonNeumannEntropy_conj_of_conjTranspose_mul_self hW]

/-- The von Neumann entropy of a block-diagonal Hermitian matrix `fromBlocks T₁ 0 0 T₂` equals
`T₁.vonNeumannEntropy + T₂.vonNeumannEntropy`. -/
private theorem vonNeumannEntropy_fromBlocks_zero {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {T₁ : Matrix ι₁ ι₁ 𝕜} {T₂ : Matrix ι₂ ι₂ 𝕜}
    (hT₁ : T₁.IsHermitian) (hT₂ : T₂.IsHermitian) :
    (Matrix.fromBlocks T₁ 0 0 T₂).vonNeumannEntropy =
      T₁.vonNeumannEntropy + T₂.vonNeumannEntropy := by
  let B₁ : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝕜 := Matrix.fromBlocks T₁ 0 0 0
  let B₂ : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝕜 := Matrix.fromBlocks 0 0 0 T₂
  have hsum_blk : Matrix.fromBlocks T₁ 0 0 T₂ = B₁ + B₂ := by
    ext (i | i) (j | j) <;> simp [B₁, B₂]
  have hB₁H : B₁.IsHermitian := hT₁.fromBlocks_zero isHermitian_zero
  have hB₂H : B₂.IsHermitian := isHermitian_zero.fromBlocks_zero hT₂
  have hmul : B₁ * B₂ = 0 := by
    ext (i | i) (j | j) <;> simp [B₁, B₂, fromBlocks_multiply]
  have h1 : B₁.vonNeumannEntropy = T₁.vonNeumannEntropy :=
    vonNeumannEntropy_of_injective_embed Sum.inl_injective <| by
      ext (i | i) (j | j) <;> simp [B₁, Matrix.mul_apply]
  have h2 : B₂.vonNeumannEntropy = T₂.vonNeumannEntropy :=
    vonNeumannEntropy_of_injective_embed Sum.inr_injective <| by
      ext (i | i) (j | j) <;> simp [B₂, Matrix.mul_apply]
  rw [hsum_blk, hB₁H.vonNeumannEntropy_add_of_mul_eq_zero hB₂H hmul, h1, h2]

/-- Base-2 von Neumann entropy of a block-diagonal Hermitian matrix `fromBlocks T₁ 0 0 T₂`. -/
theorem vonNeumannEntropyTwo_fromBlocks_zero {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {T₁ : Matrix ι₁ ι₁ 𝕜} {T₂ : Matrix ι₂ ι₂ 𝕜}
    (hT₁ : T₁.IsHermitian) (hT₂ : T₂.IsHermitian) :
    (Matrix.fromBlocks T₁ 0 0 T₂).vonNeumannEntropyTwo =
      T₁.vonNeumannEntropyTwo + T₂.vonNeumannEntropyTwo := by
  simp only [vonNeumannEntropyTwo_def, vonNeumannEntropy_fromBlocks_zero hT₁ hT₂, add_div]

end OrthogonalAdditivity

/-! ### Section 4: Pure-State Ensemble Gram Duality -/

section PureEnsembleGram

variable {ι 𝕜 m : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]

/-- **Gram-matrix duality for pure-state ensembles**: for nonnegative weights `w : ι → ℝ` and
vectors `u : ι → m → 𝕜`, the von Neumann entropy of `∑ i, w i • pureVecDensity (u i)` equals the
von Neumann entropy of its weighted Gram matrix `(√(w i) * √(w j) * (star (u i) ⬝ᵥ u j))`. -/
theorem vonNeumannEntropy_sum_smul_pureVecDensity_eq_gram {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (u : ι → m → 𝕜) :
    (∑ i, w i • pureVecDensity (u i)).vonNeumannEntropy =
      (Matrix.of fun i j : ι ↦
        ((√(w i) * √(w j) : ℝ) : 𝕜) * (star (u i) ⬝ᵥ u j)).vonNeumannEntropy := by
  let A : Matrix m ι 𝕜 := Matrix.of fun x i ↦ (√(w i) : 𝕜) * u i x
  have hAA : A * Aᴴ = ∑ i, w i • pureVecDensity (u i) := by
    ext x y
    simp only [Matrix.mul_apply, conjTranspose_apply, A, Matrix.of_apply, Matrix.sum_apply,
      Matrix.smul_apply, pureVecDensity_apply, RCLike.real_smul_eq_coe_mul, star_mul,
      RCLike.star_def, RCLike.conj_ofReal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : ((√(w i) : 𝕜) * (√(w i) : 𝕜)) = (w i : 𝕜) := by
      rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (hw i)]
    calc ((√(w i) : 𝕜) * u i x) * (star (u i y) * (√(w i) : 𝕜))
        = ((√(w i) : 𝕜) * (√(w i) : 𝕜)) * (u i x * star (u i y)) := by ring
      _ = (w i : 𝕜) * (u i x * star (u i y)) := by rw [hsq]
  have hAA' : Aᴴ * A = Matrix.of fun i j : ι ↦
      ((√(w i) * √(w j) : ℝ) : 𝕜) * (star (u i) ⬝ᵥ u j) := by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, A, Matrix.of_apply, star_mul,
      RCLike.star_def, RCLike.conj_ofReal, dotProduct, Pi.star_apply, Finset.mul_sum,
      RCLike.ofReal_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change ((starRingEnd 𝕜) (u i x) * (√(w i) : 𝕜)) * ((√(w j) : 𝕜) * u j x) =
      ((√(w i) : 𝕜) * (√(w j) : 𝕜)) * ((starRingEnd 𝕜) (u i x) * u j x)
    ring
  rw [← hAA, ← hAA', vonNeumannEntropy_mul_conjTranspose_eq]

/-- Base-2 Gram-matrix duality for weighted pure-state ensembles `m → 𝕜`. -/
theorem vonNeumannEntropyTwo_sum_smul_pureVecDensity_eq_gram {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (u : ι → m → 𝕜) :
    (∑ i, w i • pureVecDensity (u i)).vonNeumannEntropyTwo =
      (Matrix.of fun i j : ι ↦
        ((√(w i) * √(w j) : ℝ) : 𝕜) * (star (u i) ⬝ᵥ u j)).vonNeumannEntropyTwo := by
  simp only [vonNeumannEntropyTwo_def, vonNeumannEntropy_sum_smul_pureVecDensity_eq_gram hw]

/-- **Gram-matrix duality for `EuclideanSpace` pure-state ensembles**: the von Neumann entropy of
`∑ i, w i • pureStateDensity (ψ i)` equals that of the weighted Gram matrix
`(√(w i) * √(w j) * ⟪ψ i, ψ j⟫_𝕜)`. -/
theorem vonNeumannEntropy_sum_smul_pureStateDensity_eq_gram {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (ψ : ι → EuclideanSpace 𝕜 m) :
    (∑ i, w i • pureStateDensity (ψ i)).vonNeumannEntropy =
      (Matrix.of fun i j : ι ↦
        ((√(w i) * √(w j) : ℝ) : 𝕜) * ⟪ψ i, ψ j⟫_𝕜).vonNeumannEntropy := by
  have h := vonNeumannEntropy_sum_smul_pureVecDensity_eq_gram hw (fun i ↦ (ψ i).ofLp)
  simp only [pureStateDensity_def]
  convert h using 3
  ext i j
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- Base-2 Gram-matrix duality for `EuclideanSpace` pure-state ensembles. -/
theorem vonNeumannEntropyTwo_sum_smul_pureStateDensity_eq_gram {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (ψ : ι → EuclideanSpace 𝕜 m) :
    (∑ i, w i • pureStateDensity (ψ i)).vonNeumannEntropyTwo =
      (Matrix.of fun i j : ι ↦
        ((√(w i) * √(w j) : ℝ) : 𝕜) * ⟪ψ i, ψ j⟫_𝕜).vonNeumannEntropyTwo := by
  simp only [vonNeumannEntropyTwo_def, vonNeumannEntropy_sum_smul_pureStateDensity_eq_gram hw]

end PureEnsembleGram

/-! ### Section 5: Spectrum and Entropy of Equicorrelated Matrices -/

section Equicorrelated

private lemma charpoly_allOnes {ι R : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [CommRing R] :
    (allOnes ι ι R).charpoly =
      Polynomial.X ^ (Fintype.card ι - 1) * (Polynomial.X - Polynomial.C (Fintype.card ι : R)) := by
  rcases subsingleton_or_nontrivial R with hsub | _
  · exact Subsingleton.elim _ _
  let φ : (ι → R) →ₗ[R] R := ∑ i : ι, LinearMap.proj i
  let v : ι → R := fun _ ↦ 1
  have hlin : (allOnes ι ι R).toLin' = φ.smulRight v := by
    ext j i
    simp [Matrix.toLin'_apply', Matrix.mulVec, dotProduct, φ, v]
  have hd : 1 ≤ Module.finrank R (ι → R) := by
    rw [Module.finrank_pi]
    exact Fintype.card_pos
  have hφv : φ v = (Fintype.card ι : R) := by
    simp [φ, v]
  rw [← Matrix.charpoly_toLin' (allOnes ι ι R), hlin,
    LinearMap.charpoly_smulRight hd φ v, Module.finrank_pi, hφv]

/-- **Characteristic polynomial of an equicorrelated matrix**: for nonempty finite `ι`,
`(a • 1 + b • allOnes ι ι R).charpoly = (X - C a)^(card ι - 1) * (X - C (a + card ι * b))`. -/
theorem charpoly_smul_one_add_smul_allOnes {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [CommRing R] (a b : R) :
    (a • (1 : Matrix ι ι R) + b • allOnes ι ι R).charpoly =
      (Polynomial.X - Polynomial.C a) ^ (Fintype.card ι - 1) *
        (Polynomial.X - Polynomial.C (a + (Fintype.card ι : R) * b)) := by
  rcases subsingleton_or_nontrivial R with hsub | _
  · exact Subsingleton.elim _ _
  have hcomm : a • (1 : Matrix ι ι R) + b • allOnes ι ι R =
      b • allOnes ι ι R + a • (1 : Matrix ι ι R) := add_comm _ _
  rw [hcomm, ← Matrix.charpoly_toLin', map_add, map_smul, map_smul, Matrix.toLin'_one]
  change (b • (allOnes ι ι R).toLin' + a • (1 : Module.End R (ι → R))).charpoly = _
  rw [LinearMap.charpoly_smul_add_smul, Matrix.charpoly_toLin', charpoly_allOnes,
    Polynomial.mul_scaleRoots' _ _ b (by
      rw [Polynomial.leadingCoeff_X_pow, (Polynomial.monic_X_sub_C _).leadingCoeff, mul_one]
      exact one_ne_zero),
    Polynomial.pow_scaleRoots' _ b _ (by simp),
    show (Polynomial.X : Polynomial R).scaleRoots b = Polynomial.X by
      simpa using Polynomial.X_sub_C_scaleRoots (0 : R) b,
    Polynomial.X_sub_C_scaleRoots]
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.sub_comp,
    Polynomial.C_comp]
  rw [sub_sub, ← Polynomial.C_add]

private lemma vonNeumannEntropy_diagonal_ofReal {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] (d : ι → ℝ) :
    (diagonal fun i ↦ (d i : 𝕜)).vonNeumannEntropy = ∑ i, Real.negMulLog (d i) := by
  let D : Matrix ι ι 𝕜 := diagonal fun i ↦ (d i : 𝕜)
  have hD : D.IsHermitian := isHermitian_diagonal_ofReal d
  change D.vonNeumannEntropy = _
  rw [vonNeumannEntropy_def]
  have hdiag (i : ι) : (cfc Real.negMulLog D) i i = (Real.negMulLog (d i) : 𝕜) := by
    let ei : EuclideanSpace 𝕜 ι := EuclideanSpace.single i (1 : 𝕜)
    have heig : toEuclideanLin D ei = (d i : 𝕜) • ei := by
      ext j
      simp [D, ei, toLpLin_apply, PiLp.single_apply, RCLike.real_smul_eq_coe_mul]
    have hcfc := hD.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.negMulLog heig
    have hcoord := congrFun (congrArg WithLp.ofLp hcfc) i
    simpa [ei, toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.single_apply,
      RCLike.real_smul_eq_coe_mul] using hcoord
  simp only [Matrix.trace, diag_apply, hdiag, map_sum, RCLike.ofReal_re]

/-- **Von Neumann entropy of a real-parameter equicorrelated Hermitian matrix**: for nonempty finite
`ι` and `a, b : ℝ`,
`S(a • 1 + b • allOnes ι ι 𝕜) = negMulLog (a + card ι * b) + (card ι - 1) * negMulLog a`. -/
theorem vonNeumannEntropy_smul_one_add_smul_allOnes {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (a b : ℝ) :
    ((a : 𝕜) • (1 : Matrix ι ι 𝕜) + (b : 𝕜) • allOnes ι ι 𝕜).vonNeumannEntropy =
      Real.negMulLog (a + (Fintype.card ι : ℝ) * b) +
        ((Fintype.card ι : ℝ) - 1) * Real.negMulLog a := by
  let M : Matrix ι ι 𝕜 := (a : 𝕜) • 1 + (b : 𝕜) • allOnes ι ι 𝕜
  have hM : M.IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_one,
      conjTranspose_smul, conjTranspose_allOnes]
    simp [M]
  let i0 : ι := Classical.arbitrary ι
  let d : ι → ℝ := fun i ↦ if i = i0 then a + (Fintype.card ι : ℝ) * b else a
  let D : Matrix ι ι 𝕜 := diagonal fun i ↦ (d i : 𝕜)
  have hD : D.IsHermitian := isHermitian_diagonal_ofReal d
  have hcharM : M.charpoly =
      (Polynomial.X - Polynomial.C (a : 𝕜)) ^ (Fintype.card ι - 1) *
        (Polynomial.X - Polynomial.C ((a : 𝕜) + (Fintype.card ι : 𝕜) * (b : 𝕜))) := by
    simpa [M] using charpoly_smul_one_add_smul_allOnes (ι := ι) (a : 𝕜) (b : 𝕜)
  have hcharD : D.charpoly =
      (Polynomial.X - Polynomial.C (a : 𝕜)) ^ (Fintype.card ι - 1) *
        (Polynomial.X - Polynomial.C ((a : 𝕜) + (Fintype.card ι : 𝕜) * (b : 𝕜))) := by
    rw [charpoly_diagonal, ← Finset.mul_prod_erase Finset.univ
      (fun i : ι ↦ Polynomial.X - Polynomial.C (d i : 𝕜)) (Finset.mem_univ i0)]
    have hprod : ∏ i ∈ Finset.univ.erase i0, (Polynomial.X - Polynomial.C (d i : 𝕜)) =
        (Polynomial.X - Polynomial.C (a : 𝕜)) ^ (Fintype.card ι - 1) := by
      have hcongr : ∏ i ∈ Finset.univ.erase i0, (Polynomial.X - Polynomial.C (d i : 𝕜)) =
          ∏ _i ∈ Finset.univ.erase i0, (Polynomial.X - Polynomial.C (a : 𝕜)) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
        simp [d, hne]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ]
    have hi0 : (d i0 : 𝕜) = (a : 𝕜) + (Fintype.card ι : 𝕜) * (b : 𝕜) := by
      simp [d]
    rw [hprod, hi0, mul_comm]
  have hchar : M.charpoly = D.charpoly := hcharM.trans hcharD.symm
  have heig : hM.eigenvalues = hD.eigenvalues :=
    (hM.eigenvalues_eq_eigenvalues_iff hD).mpr hchar
  rw [hM.vonNeumannEntropy_eq_sum_negMulLog, heig, ← hD.vonNeumannEntropy_eq_sum_negMulLog,
    vonNeumannEntropy_diagonal_ofReal]
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ Real.negMulLog (d i)) (Finset.mem_univ i0)]
  have hrest : ∑ i ∈ Finset.univ.erase i0, Real.negMulLog (d i) =
      ((Fintype.card ι : ℝ) - 1) * Real.negMulLog a := by
    have hcongr : ∑ i ∈ Finset.univ.erase i0, Real.negMulLog (d i) =
        ∑ _i ∈ Finset.univ.erase i0, Real.negMulLog a := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
      simp [d, hne]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos), Nat.cast_one]
  rw [hrest]
  simp [d]

/-- Base-2 von Neumann entropy of an equicorrelated matrix `(a : 𝕜) • 1 + (b : 𝕜) • allOnes`. -/
theorem vonNeumannEntropyTwo_smul_one_add_smul_allOnes {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (a b : ℝ) :
    ((a : 𝕜) • (1 : Matrix ι ι 𝕜) + (b : 𝕜) • allOnes ι ι 𝕜).vonNeumannEntropyTwo =
      Real.negMulLogTwo (a + (Fintype.card ι : ℝ) * b) +
        ((Fintype.card ι : ℝ) - 1) * Real.negMulLogTwo a := by
  simp only [vonNeumannEntropyTwo_def, Real.negMulLogTwo_def,
    vonNeumannEntropy_smul_one_add_smul_allOnes, add_div, mul_div_assoc']

end Equicorrelated

end Matrix
