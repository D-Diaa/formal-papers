module

public import PaperLib.Probability.RandomMatrix.DeterminantalProjection
public import PaperLib.LinearAlgebra.Determinant.Pfaffian

import PaperLib.LinearAlgebra.Determinant.PfaffianPath
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# de Bruijn Integration Identities for Pfaffians

Under standard Lean axioms, algebraic finite-sum and general `SigmaFinite` measure-theoretic
de Bruijn integration identities expressing expectations and weighted sums of determinants paired
with alternating Pfaffians as single Pfaffians:

* Universal signed pair-matching identity over any `[CommRing R]`.
* Discrete weighted-sum and `SigmaFinite` measure de Bruijn identities.
* Concrete finite-ring and two-point Dirac (`δ_0 + δ_1`) witnesses.

## Main declarations

* `ProbabilityTheory.isAlternating_sub_transpose`,
  `ProbabilityTheory.sum_perm_prod_pair_eq_factorial_mul_pfaffian`
* `ProbabilityTheory.isAlternating_pullbackMatrix`,
  `ProbabilityTheory.isAlternating_pullbackMatrix_real`,
  `ProbabilityTheory.isAlternating_deBruijnSumGram`,
  `ProbabilityTheory.sum_det_mul_pfaffian_eq_factorial_mul_pfaffian`
* `ProbabilityTheory.isAlternating_deBruijnIntegralGram`,
  `ProbabilityTheory.integrable_det_mul_pfaffian_measure`,
  `ProbabilityTheory.integral_det_mul_pfaffian_measure`,
  `ProbabilityTheory.deBruijn_integral_eq_pfaffian_measure`
* `ProbabilityTheory.deBruijn_sum_twoPoint_witness`,
  `ProbabilityTheory.deBruijn_integral_twoPoint_witness`
-/

public section

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators

namespace ProbabilityTheory

/-! ### 1. Alternating Matrix Constructors -/

section AlternatingHelpers

/-- For any square matrix `K` over a commutative ring `R`, the antisymmetrization `K - Kᵀ` is
alternating (including zero diagonal entries in characteristic `2`). -/
theorem isAlternating_sub_transpose {n : ℕ} {R : Type*} [CommRing R]
    (K : Matrix (Fin n) (Fin n) R) : (K - Kᵀ).IsAlternating :=
  isAlternating_iff.mpr
    ⟨by rw [transpose_sub, transpose_transpose, neg_sub], fun i ↦ sub_self (K i i)⟩

/-- Pullback of an alternating kernel `A : ι → ι → R` along any `x : Fin n → ι` yields an
alternating `n × n` matrix. -/
theorem isAlternating_pullbackMatrix {R ι : Type*} [AddGroup R] {n : ℕ} {A : ι → ι → R}
    (hA_symm : ∀ a b, A b a = -A a b) (hA_diag : ∀ a, A a a = 0) (x : Fin n → ι) :
    (Matrix.of fun i j : Fin n ↦ A (x i) (x j)).IsAlternating :=
  isAlternating_iff.mpr
    ⟨by ext i j; simp [hA_symm (x i) (x j)], fun i ↦ by simp [hA_diag (x i)]⟩

/-- Real pullback of an antisymmetric kernel `A : α → α → ℝ` along `x : Fin n → α` yields an
alternating `n × n` real matrix. -/
theorem isAlternating_pullbackMatrix_real {α : Type*} {n : ℕ} {A : α → α → ℝ}
    (hA : ∀ a b, A b a = -A a b) (x : Fin n → α) :
    (Matrix.of fun i j : Fin n ↦ A (x i) (x j)).IsAlternating :=
  isAlternating_pullbackMatrix hA (fun a ↦ by linarith [hA a a]) x

/-- The discrete de Bruijn Gram matrix `(∑ a b, w a * w b * f i a * A a b * f j b)_{i,j}` is
alternating over every commutative ring `R` whenever `A` is alternating. -/
theorem isAlternating_deBruijnSumGram {R ι : Type*} [CommRing R] [Fintype ι] {n : ℕ}
    (w : ι → R) (f : Fin n → ι → R) {A : ι → ι → R}
    (hA_symm : ∀ a b, A b a = -A a b) (hA_diag : ∀ a, A a a = 0) :
    (Matrix.of fun i j : Fin n ↦
      ∑ a : ι, ∑ b : ι, w a * w b * f i a * A a b * f j b).IsAlternating := by
  refine isAlternating_iff.mpr ⟨?_, fun i ↦ ?_⟩
  · ext i j
    simp only [transpose_apply, Matrix.neg_apply, of_apply, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hA_symm a b]; ring
  · simp only [of_apply, ← Finset.sum_product']
    refine Finset.sum_ninvolution Prod.swap (fun p ↦ ?_) (fun p hp hswap ↦ ?_) (by simp)
      Prod.swap_swap
    · simp only [Prod.fst_swap, Prod.snd_swap, hA_symm p.1 p.2]; ring
    · obtain ⟨a, b⟩ := p; obtain rfl : a = b := congrArg Prod.fst hswap.symm
      simp [hA_diag a] at hp

/-- The integral de Bruijn Gram matrix `(∫ p, f i p.1 * A p.1 p.2 * f j p.2 ∂(μ.prod μ))_{i,j}`
is alternating whenever `A : α → α → ℝ` is antisymmetric and `μ` is `SigmaFinite`. -/
theorem isAlternating_deBruijnIntegralGram {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] {n : ℕ} (f : Fin n → α → ℝ) {A : α → α → ℝ}
    (hA : ∀ a b, A b a = -A a b) :
    (Matrix.of fun i j : Fin n ↦
      ∫ p : α × α, f i p.1 * A p.1 p.2 * f j p.2 ∂(μ.prod μ)).IsAlternating := by
  have htr : ∀ i j : Fin n,
      (∫ p : α × α, f j p.1 * A p.1 p.2 * f i p.2 ∂(μ.prod μ)) =
        -(∫ p : α × α, f i p.1 * A p.1 p.2 * f j p.2 ∂(μ.prod μ)) := fun i j ↦ by
    calc ∫ p : α × α, f j p.1 * A p.1 p.2 * f i p.2 ∂(μ.prod μ)
        = ∫ p : α × α, f j p.2 * A p.2 p.1 * f i p.1 ∂(μ.prod μ) := by
          rw [← (Measure.measurePreserving_swap (μ := μ) (ν := μ)).integral_comp
            (MeasurableEquiv.prodComm (α := α) (β := α)).measurableEmbedding]; rfl
      _ = ∫ p : α × α, -(f i p.1 * A p.1 p.2 * f j p.2) ∂(μ.prod μ) :=
          integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
            dsimp only; rw [hA p.1 p.2]; ring)
      _ = -(∫ p : α × α, f i p.1 * A p.1 p.2 * f j p.2 ∂(μ.prod μ)) := integral_neg _
  refine isAlternating_iff.mpr ⟨?_, fun i ↦ ?_⟩
  · ext i j; simp only [transpose_apply, Matrix.neg_apply, of_apply]; exact htr i j
  · simp only [of_apply]; linarith [htr i i]

end AlternatingHelpers

/-! ### 2. Private Permutation-Pairing Machinery and `MeasurePreserving` Equivalences -/

section PermPairing

private lemma pfaffian_submatrix_perm_commRing {R : Type*} [CommRing R] {m : ℕ}
    {M : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hM : M.IsAlternating)
    (σ : Equiv.Perm (Fin (2 * m))) :
    (hM.submatrix σ).pfaffian = (Equiv.Perm.sign σ : R) * hM.pfaffian := by
  let P : Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
    (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) R).submatrix id σ
  have hcong : Pᵀ * M * P = M.submatrix σ σ := by
    ext i j; simp [P, Matrix.mul_apply, Matrix.one_apply]
  have hdet : P.det = (Equiv.Perm.sign σ : R) := by
    simpa [P] using Matrix.det_permute' σ (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
  rw [Matrix.IsAlternating.pfaffian_eq_of_eq (hM.submatrix σ) (hM.congr P) rfl
    (fun i j ↦ congrFun (congrFun hcong.symm i) j), hM.pfaffian_congr P, hdet]

private lemma sign_mul_sign_commRing {R : Type*} [CommRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private def pairFinTwoEquiv (N : ℕ) : Fin N × Fin 2 ≃ Fin (2 * N) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun k := (⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, by omega⟩)
  left_inv p := by ext <;> dsimp only <;> have := p.1.isLt <;> have := p.2.isLt <;> omega
  right_inv k := by ext; dsimp only; omega

private lemma prod_univ_pairFinTwo {R : Type*} [CommMonoid R] {N : ℕ} (h : Fin (2 * N) → R) :
    ∏ k : Fin (2 * N), h k =
      ∏ r : Fin N, h ⟨2 * r.1, by omega⟩ * h ⟨2 * r.1 + 1, by omega⟩ := by
  rw [← (pairFinTwoEquiv N).prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun r _ ↦ ?_; rw [Fin.prod_univ_two]; rfl

private def evenSlotEmb (N : ℕ) : Fin N ↪ Fin (2 * N) :=
  ⟨fun r ↦ ⟨2 * r.1, by omega⟩,
    fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

private def oddSlotEmb (N : ℕ) : Fin N ↪ Fin (2 * N) :=
  ⟨fun r ↦ ⟨2 * r.1 + 1, by omega⟩,
    fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

private lemma evenSlotEmb_ne_oddSlotEmb (N : ℕ) (r s : Fin N) :
    evenSlotEmb N r ≠ oddSlotEmb N s := fun h ↦ by
  have hv := congrArg Fin.val h; change 2 * r.1 = 2 * s.1 + 1 at hv; omega

private lemma evenSlotEmb_notMem_range_oddSlotEmb (N : ℕ) (r : Fin N) :
    evenSlotEmb N r ∉ Set.range (oddSlotEmb N) :=
  fun ⟨s, hs⟩ ↦ evenSlotEmb_ne_oddSlotEmb N r s hs.symm

private lemma oddSlotEmb_notMem_range_evenSlotEmb (N : ℕ) (r : Fin N) :
    oddSlotEmb N r ∉ Set.range (evenSlotEmb N) :=
  fun ⟨s, hs⟩ ↦ evenSlotEmb_ne_oddSlotEmb N s r hs

private def blockPairPerm {N : ℕ} (ρ : Equiv.Perm (Fin N)) : Equiv.Perm (Fin (2 * N)) :=
  ρ.viaFintypeEmbedding (evenSlotEmb N) * ρ.viaFintypeEmbedding (oddSlotEmb N)

private lemma blockPairPerm_even {N : ℕ} (ρ : Equiv.Perm (Fin N)) (r : Fin N) :
    blockPairPerm ρ ⟨2 * r.1, by omega⟩ = ⟨2 * (ρ r).1, by omega⟩ := by
  change (ρ.viaFintypeEmbedding (evenSlotEmb N) * ρ.viaFintypeEmbedding (oddSlotEmb N))
    (evenSlotEmb N r) = evenSlotEmb N (ρ r)
  rw [Equiv.Perm.mul_apply, Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _
    (evenSlotEmb_notMem_range_oddSlotEmb N r), Equiv.Perm.viaFintypeEmbedding_apply_image]

private lemma blockPairPerm_odd {N : ℕ} (ρ : Equiv.Perm (Fin N)) (r : Fin N) :
    blockPairPerm ρ ⟨2 * r.1 + 1, by omega⟩ = ⟨2 * (ρ r).1 + 1, by omega⟩ := by
  change (ρ.viaFintypeEmbedding (evenSlotEmb N) * ρ.viaFintypeEmbedding (oddSlotEmb N))
    (oddSlotEmb N r) = oddSlotEmb N (ρ r)
  rw [Equiv.Perm.mul_apply, Equiv.Perm.viaFintypeEmbedding_apply_image,
    Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _
      (oddSlotEmb_notMem_range_evenSlotEmb N (ρ r))]

private lemma sign_blockPairPerm {N : ℕ} (ρ : Equiv.Perm (Fin N)) :
    Equiv.Perm.sign (blockPairPerm ρ) = 1 := by
  rw [blockPairPerm, map_mul, Equiv.Perm.viaFintypeEmbedding_sign,
    Equiv.Perm.viaFintypeEmbedding_sign]
  rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h | h <;> simp [h]

private def swapPairPerm (N : ℕ) (r : Fin N) : Equiv.Perm (Fin (2 * N)) :=
  Equiv.swap ⟨2 * r.1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩

private lemma sign_swapPairPerm (N : ℕ) (r : Fin N) :
    Equiv.Perm.sign (swapPairPerm N r) = -1 :=
  Equiv.Perm.sign_swap (evenSlotEmb_ne_oddSlotEmb N r r)

private lemma swapPairPerm_even_of_ne {N : ℕ} {r s : Fin N} (hrs : s ≠ r) :
    swapPairPerm N r ⟨2 * s.1, by omega⟩ = ⟨2 * s.1, by omega⟩ :=
  Equiv.swap_apply_of_ne_of_ne
    (fun h ↦ hrs (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
    (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)

private lemma swapPairPerm_odd_of_ne {N : ℕ} {r s : Fin N} (hrs : s ≠ r) :
    swapPairPerm N r ⟨2 * s.1 + 1, by omega⟩ = ⟨2 * s.1 + 1, by omega⟩ :=
  Equiv.swap_apply_of_ne_of_ne
    (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    (fun h ↦ hrs (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))

private def flipPrefixPerm {N : ℕ} (ε : Fin N → Bool) :
    ∀ k : ℕ, k ≤ N → Equiv.Perm (Fin (2 * N))
  | 0, _ => 1
  | k + 1, hk =>
    flipPrefixPerm ε k (Nat.le_of_succ_le hk) *
      (if ε ⟨k, hk⟩ then swapPairPerm N ⟨k, hk⟩ else 1)

private def flipPairPerm {N : ℕ} (ε : Fin N → Bool) : Equiv.Perm (Fin (2 * N)) :=
  flipPrefixPerm ε N le_rfl

private lemma flipPrefixPerm_even_odd {N : ℕ} (ε : Fin N → Bool) :
    ∀ (k : ℕ) (hk : k ≤ N) (r : Fin N),
      flipPrefixPerm ε k hk ⟨2 * r.1, by omega⟩ =
          (if r.1 < k ∧ ε r then ⟨2 * r.1 + 1, by omega⟩ else ⟨2 * r.1, by omega⟩) ∧
        flipPrefixPerm ε k hk ⟨2 * r.1 + 1, by omega⟩ =
          (if r.1 < k ∧ ε r then ⟨2 * r.1, by omega⟩ else ⟨2 * r.1 + 1, by omega⟩)
  | 0, _, r => by simp [flipPrefixPerm]
  | k + 1, hk, r => by
    have ih := flipPrefixPerm_even_odd ε k (Nat.le_of_succ_le hk) r
    rw [flipPrefixPerm]
    by_cases hrk : r.1 = k
    · obtain rfl : r = ⟨k, hk⟩ := Fin.ext hrk
      simp only [lt_self_iff_false, false_and, ↓reduceIte] at ih
      simp only [lt_add_iff_pos_right, Nat.zero_lt_succ, true_and, Equiv.Perm.mul_apply]
      by_cases hε : ε ⟨k, hk⟩
      · simp only [hε, ↓reduceIte, swapPairPerm]
        exact ⟨by rw [Equiv.swap_apply_left, ih.2], by rw [Equiv.swap_apply_right, ih.1]⟩
      · simp only [hε, Bool.false_eq_true, ↓reduceIte, Equiv.Perm.one_apply]; exact ih
    · have hne : r ≠ ⟨k, hk⟩ := fun h ↦ hrk (congrArg Fin.val h)
      have hiff : (r.1 < k + 1 ∧ ε r = true) ↔ (r.1 < k ∧ ε r = true) := by
        simp [show r.1 < k + 1 ↔ r.1 < k by omega]
      simp only [Equiv.Perm.mul_apply, hiff]
      by_cases hε : ε ⟨k, hk⟩
      · simp only [hε, ↓reduceIte, swapPairPerm_even_of_ne hne, swapPairPerm_odd_of_ne hne]
        exact ih
      · simp only [hε, Bool.false_eq_true, ↓reduceIte, Equiv.Perm.one_apply]; exact ih

private lemma flipPairPerm_even {N : ℕ} (ε : Fin N → Bool) (r : Fin N) :
    flipPairPerm ε ⟨2 * r.1, by omega⟩ =
      if ε r then ⟨2 * r.1 + 1, by omega⟩ else ⟨2 * r.1, by omega⟩ := by
  simpa [flipPairPerm, r.isLt] using (flipPrefixPerm_even_odd ε N le_rfl r).1

private lemma flipPairPerm_odd {N : ℕ} (ε : Fin N → Bool) (r : Fin N) :
    flipPairPerm ε ⟨2 * r.1 + 1, by omega⟩ =
      if ε r then ⟨2 * r.1, by omega⟩ else ⟨2 * r.1 + 1, by omega⟩ := by
  simpa [flipPairPerm, r.isLt] using (flipPrefixPerm_even_odd ε N le_rfl r).2

private lemma sign_flipPrefixPerm {R : Type*} [CommRing R] {N : ℕ} (ε : Fin N → Bool) :
    ∀ (k : ℕ) (hk : k ≤ N),
      (Equiv.Perm.sign (flipPrefixPerm ε k hk) : R) =
        ∏ r : Fin N, if r.1 < k ∧ ε r then (-1 : R) else 1
  | 0, _ => by simp [flipPrefixPerm]
  | k + 1, hk => by
    rw [flipPrefixPerm, map_mul, Units.val_mul, Int.cast_mul,
      sign_flipPrefixPerm ε k (Nat.le_of_succ_le hk)]
    let rk : Fin N := ⟨k, hk⟩
    have hstep : (Equiv.Perm.sign (if ε rk then swapPairPerm N rk else 1) : R) =
        if ε rk then (-1 : R) else 1 := by by_cases hε : ε rk <;> simp [hε, sign_swapPairPerm]
    have hsplit : (∏ r : Fin N, if r.1 < k + 1 ∧ ε r then (-1 : R) else 1) =
        (if ε rk then (-1 : R) else 1) *
          ∏ r : Fin N, if r.1 < k ∧ ε r then (-1 : R) else 1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ rk),
        ← Finset.mul_prod_erase Finset.univ (fun r ↦ if r.1 < k ∧ ε r then (-1 : R) else 1)
          (Finset.mem_univ rk)]
      have hrk1 : (if rk.1 < k + 1 ∧ ε rk then (-1 : R) else 1) =
          if ε rk then (-1 : R) else 1 := by simp [rk]
      have hrk0 : (if rk.1 < k ∧ ε rk then (-1 : R) else 1) = 1 := by simp [rk]
      rw [hrk1, hrk0, one_mul]; congr 1
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hne : r.1 ≠ k := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
      simp [show r.1 < k + 1 ↔ r.1 < k by omega]
    rw [hstep, hsplit, mul_comm]

private lemma sign_flipPairPerm {R : Type*} [CommRing R] {N : ℕ} (ε : Fin N → Bool) :
    (Equiv.Perm.sign (flipPairPerm ε) : R) = ∏ r : Fin N, if ε r then (-1 : R) else 1 := by
  simpa [flipPairPerm] using sign_flipPrefixPerm (R := R) ε N le_rfl

private def pairPermCombine {N : ℕ} (σ : Equiv.Perm (Fin (2 * N)))
    (ρ : Equiv.Perm (Fin N)) (ε : Fin N → Bool) : Equiv.Perm (Fin (2 * N)) :=
  σ * (blockPairPerm ρ * flipPairPerm ε)

private lemma pairPermCombine_even {N : ℕ} (σ : Equiv.Perm (Fin (2 * N)))
    (ρ : Equiv.Perm (Fin N)) (ε : Fin N → Bool) (r : Fin N) :
    pairPermCombine σ ρ ε ⟨2 * r.1, by omega⟩ =
      if ε r then σ ⟨2 * (ρ r).1 + 1, by omega⟩ else σ ⟨2 * (ρ r).1, by omega⟩ := by
  rw [pairPermCombine, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, flipPairPerm_even]
  by_cases hε : ε r <;> simp [hε, blockPairPerm_even, blockPairPerm_odd]

private lemma pairPermCombine_odd {N : ℕ} (σ : Equiv.Perm (Fin (2 * N)))
    (ρ : Equiv.Perm (Fin N)) (ε : Fin N → Bool) (r : Fin N) :
    pairPermCombine σ ρ ε ⟨2 * r.1 + 1, by omega⟩ =
      if ε r then σ ⟨2 * (ρ r).1, by omega⟩ else σ ⟨2 * (ρ r).1 + 1, by omega⟩ := by
  rw [pairPermCombine, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, flipPairPerm_odd]
  by_cases hε : ε r <;> simp [hε, blockPairPerm_even, blockPairPerm_odd]

private lemma sign_pairPermCombine {R : Type*} [CommRing R] {N : ℕ}
    (σ : Equiv.Perm (Fin (2 * N))) (ρ : Equiv.Perm (Fin N)) (ε : Fin N → Bool) :
    (Equiv.Perm.sign (pairPermCombine σ ρ ε) : R) =
      (Equiv.Perm.sign σ : R) * ∏ r : Fin N, if ε r then (-1 : R) else 1 := by
  rw [pairPermCombine, map_mul, map_mul, sign_blockPairPerm, one_mul, Units.val_mul, Int.cast_mul,
    sign_flipPairPerm]

private lemma perm_eq_one_of_strictMono {N : ℕ} {π : Equiv.Perm (Fin N)}
    (hπ : StrictMono π) : π = 1 := by
  have hle : ∀ k : ℕ, (hk : k < N) → k ≤ (π ⟨k, hk⟩).1 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; rcases k with _ | k
      · exact Nat.zero_le _
      · exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih k (Nat.lt_succ_self k) (by omega))
          (hπ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))))
  have hsum : ∑ r : Fin N, (((π r : ℕ) : ℤ) - (r : ℕ)) = 0 := by
    simp only [Finset.sum_sub_distrib]
    rw [Equiv.sum_comp π (fun r : Fin N ↦ ((r : ℕ) : ℤ)), sub_self]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
    sub_nonneg.mpr (Int.ofNat_le.mpr (hle r.1 r.2))).mp hsum
  ext r; have hr := h0 r (Finset.mem_univ r)
  change (π r : ℕ) = ((1 : Equiv.Perm (Fin N)) r : ℕ)
  simp only [Equiv.Perm.one_apply]; omega

private lemma min_pairPermCombine {N : ℕ} {σ : Equiv.Perm (Fin (2 * N))}
    (hσ : PaperLib.Matrix.IsPfaffianPerm σ) (ρ : Equiv.Perm (Fin N)) (ε : Fin N → Bool)
    (s : Fin N) :
    min (pairPermCombine σ ρ ε ⟨2 * s.1, by omega⟩)
        (pairPermCombine σ ρ ε ⟨2 * s.1 + 1, by omega⟩) =
      σ ⟨2 * (ρ s).1, by omega⟩ := by
  have hlt := hσ.1 (ρ s); rw [pairPermCombine_even, pairPermCombine_odd]
  by_cases hε : ε s <;> simp [hε, min_eq_left hlt.le, min_eq_right hlt.le]

private lemma pairPermCombine_inj {N : ℕ}
    {σ₁ σ₂ : Equiv.Perm (Fin (2 * N))} (hσ₁ : PaperLib.Matrix.IsPfaffianPerm σ₁)
    (hσ₂ : PaperLib.Matrix.IsPfaffianPerm σ₂) {ρ₁ ρ₂ : Equiv.Perm (Fin N)}
    {ε₁ ε₂ : Fin N → Bool}
    (heq : pairPermCombine σ₁ ρ₁ ε₁ = pairPermCombine σ₂ ρ₂ ε₂) :
    σ₁ = σ₂ ∧ ρ₁ = ρ₂ ∧ ε₁ = ε₂ := by
  have hmin : ∀ s : Fin N, σ₁ ⟨2 * (ρ₁ s).1, by omega⟩ = σ₂ ⟨2 * (ρ₂ s).1, by omega⟩ := fun s ↦ by
    have hm := congrArg₂ min (congrFun (congrArg DFunLike.coe heq) ⟨2 * s.1, by omega⟩)
      (congrFun (congrArg DFunLike.coe heq) ⟨2 * s.1 + 1, by omega⟩)
    rwa [min_pairPermCombine hσ₁, min_pairPermCombine hσ₂] at hm
  have hidx : ∀ r : Fin N,
      (⟨2 * (ρ₁ (ρ₁⁻¹ r)).1, by omega⟩ : Fin (2 * N)) = ⟨2 * r.1, by omega⟩ := fun r ↦
    Fin.ext (congrArg (2 * Fin.val ·) (Equiv.apply_symm_apply ρ₁ r))
  have hpi : ρ₂ * ρ₁⁻¹ = 1 := perm_eq_one_of_strictMono fun a b hab ↦ by
    have hlt1 : σ₁ ⟨2 * a.1, by omega⟩ < σ₁ ⟨2 * b.1, by omega⟩ := hσ₁.2 a b hab
    have ha := hmin (ρ₁⁻¹ a); have hb := hmin (ρ₁⁻¹ b); rw [hidx a] at ha; rw [hidx b] at hb
    change σ₁ ⟨2 * a.1, by omega⟩ = σ₂ ⟨2 * ((ρ₂ * ρ₁⁻¹) a).1, by omega⟩ at ha
    change σ₁ ⟨2 * b.1, by omega⟩ = σ₂ ⟨2 * ((ρ₂ * ρ₁⁻¹) b).1, by omega⟩ at hb
    rw [ha, hb] at hlt1; by_contra hba
    rcases lt_or_ge ((ρ₂ * ρ₁⁻¹) b) ((ρ₂ * ρ₁⁻¹) a) with hlt2 | hge2
    · exact hlt1.not_gt (hσ₂.2 _ _ hlt2)
    · rcases eq_or_lt_of_le hge2 with heq2 | hlt2'
      · exact hab.ne ((ρ₂ * ρ₁⁻¹).injective heq2)
      · exact hba hlt2'
  obtain rfl : ρ₁ = ρ₂ := (mul_inv_eq_one.mp hpi).symm
  have hpair : ∀ r : Fin N,
      σ₁ ⟨2 * r.1, by omega⟩ = σ₂ ⟨2 * r.1, by omega⟩ ∧
        σ₁ ⟨2 * r.1 + 1, by omega⟩ = σ₂ ⟨2 * r.1 + 1, by omega⟩ := fun r ↦ by
    let s := ρ₁⁻¹ r; have hrs : ρ₁ s = r := Equiv.apply_symm_apply ρ₁ r
    have heven : (⟨2 * (ρ₁ s).1, by omega⟩ : Fin (2 * N)) = ⟨2 * r.1, by omega⟩ :=
      Fin.ext (congrArg (2 * Fin.val ·) hrs)
    have hodd : (⟨2 * (ρ₁ s).1 + 1, by omega⟩ : Fin (2 * N)) = ⟨2 * r.1 + 1, by omega⟩ :=
      Fin.ext (by simp [hrs])
    have hm := hmin s; rw [heven] at hm; refine ⟨hm, ?_⟩
    have h1 := congrFun (congrArg DFunLike.coe heq) ⟨2 * s.1, by omega⟩
    have h2 := congrFun (congrArg DFunLike.coe heq) ⟨2 * s.1 + 1, by omega⟩
    rw [pairPermCombine_even, pairPermCombine_even, heven, hodd] at h1
    rw [pairPermCombine_odd, pairPermCombine_odd, heven, hodd] at h2
    by_cases h1ε : ε₁ s <;> by_cases h2ε : ε₂ s
    · simp only [h1ε, h2ε, ↓reduceIte] at h1; exact h1
    · simp only [h1ε, h2ε, Bool.false_eq_true, ↓reduceIte] at h1
      exfalso; have hlt₁ := hσ₁.1 r; rw [h1, ← hm] at hlt₁; exact lt_irrefl _ hlt₁
    · simp only [h1ε, h2ε, Bool.false_eq_true, ↓reduceIte] at h1
      exfalso; have hlt₂ := hσ₂.1 r; rw [← h1, hm] at hlt₂; exact lt_irrefl _ hlt₂
    · simp only [h1ε, h2ε, Bool.false_eq_true, ↓reduceIte] at h2; exact h2
  obtain rfl : σ₁ = σ₂ := Equiv.ext fun k ↦ by
    have hk := k.isLt; rcases Nat.mod_two_eq_zero_or_one k.1 with hm | hm
    · rw [show k = ⟨2 * (⟨k.1 / 2, by omega⟩ : Fin N).1, by omega⟩ from
        Fin.ext (by dsimp only; omega)]
      exact (hpair ⟨k.1 / 2, by omega⟩).1
    · rw [show k = ⟨2 * (⟨k.1 / 2, by omega⟩ : Fin N).1 + 1, by omega⟩ from
        Fin.ext (by dsimp only; omega)]
      exact (hpair ⟨k.1 / 2, by omega⟩).2
  refine ⟨rfl, rfl, funext fun s ↦ ?_⟩
  have hmul : flipPairPerm ε₁ = flipPairPerm ε₂ := mul_left_cancel (mul_left_cancel heq)
  have hs := congrFun (congrArg DFunLike.coe hmul) ⟨2 * s.1, by omega⟩
  rw [flipPairPerm_even, flipPairPerm_even] at hs
  by_cases h1 : ε₁ s <;> by_cases h2 : ε₂ s <;> simp [h1, h2] at hs ⊢

private lemma exists_pairPermCombine {N : ℕ} (τ : Equiv.Perm (Fin (2 * N))) :
    ∃ (σ : Equiv.Perm (Fin (2 * N))) (ρ : Equiv.Perm (Fin N)) (ε : Fin N → Bool),
      PaperLib.Matrix.IsPfaffianPerm σ ∧ pairPermCombine σ ρ ε = τ := by
  let a : Fin N → Fin (2 * N) := fun s ↦ min (τ ⟨2 * s.1, by omega⟩) (τ ⟨2 * s.1 + 1, by omega⟩)
  let b : Fin N → Fin (2 * N) := fun s ↦ max (τ ⟨2 * s.1, by omega⟩) (τ ⟨2 * s.1 + 1, by omega⟩)
  have ha_inj : Function.Injective a := fun s₁ s₂ h ↦ by
    by_contra hne
    rcases min_choice (τ ⟨2 * s₁.1, by omega⟩) (τ ⟨2 * s₁.1 + 1, by omega⟩) with h1 | h1 <;>
      rcases min_choice (τ ⟨2 * s₂.1, by omega⟩) (τ ⟨2 * s₂.1 + 1, by omega⟩) with h2 | h2
    · have hc := congrArg Fin.val (τ.injective (h1.symm.trans (h.trans h2)))
      dsimp at hc; exact hne (Fin.ext (by omega))
    · have hc := congrArg Fin.val (τ.injective (h1.symm.trans (h.trans h2))); dsimp at hc; omega
    · have hc := congrArg Fin.val (τ.injective (h1.symm.trans (h.trans h2))); dsimp at hc; omega
    · have hc := congrArg Fin.val (τ.injective (h1.symm.trans (h.trans h2)))
      dsimp at hc; exact hne (Fin.ext (by omega))
  let S : Finset (Fin (2 * N)) := Finset.univ.image a
  have hcard : S.card = N := by
    rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin]
  let e : Fin N ↪o Fin (2 * N) := S.orderEmbOfFin hcard
  have hex : ∀ r : Fin N, ∃ s : Fin N, a s = e r := fun r ↦
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hcard r) |> fun ⟨s, _, hs⟩ ↦ ⟨s, hs⟩
  let invρ : Fin N → Fin N := fun r ↦ Classical.choose (hex r)
  have hinv_spec : ∀ r : Fin N, a (invρ r) = e r := fun r ↦ Classical.choose_spec (hex r)
  have hinv_inj : Function.Injective invρ := fun r₁ r₂ h ↦
    e.injective ((hinv_spec r₁).symm.trans ((congrArg a h).trans (hinv_spec r₂)))
  let ρ : Equiv.Perm (Fin N) :=
    (Equiv.ofBijective invρ (Finite.injective_iff_bijective.mp hinv_inj)).symm
  let ε : Fin N → Bool := fun s ↦ decide (τ ⟨2 * s.1 + 1, by omega⟩ < τ ⟨2 * s.1, by omega⟩)
  let σ : Equiv.Perm (Fin (2 * N)) := τ * (blockPairPerm ρ * flipPairPerm ε)⁻¹
  have hcomb : pairPermCombine σ ρ ε = τ := by
    rw [pairPermCombine, mul_assoc, inv_mul_cancel, mul_one]
  have hev_odd (r : Fin N) :
      σ ⟨2 * r.1, by omega⟩ = e r ∧ σ ⟨2 * r.1 + 1, by omega⟩ = b (ρ.symm r) := by
    let s := ρ.symm r; have hrs : ρ s = r := ρ.apply_symm_apply r
    have heven : (⟨2 * (ρ s).1, by omega⟩ : Fin (2 * N)) = ⟨2 * r.1, by omega⟩ :=
      Fin.ext (congrArg (2 * Fin.val ·) hrs)
    have hodd : (⟨2 * (ρ s).1 + 1, by omega⟩ : Fin (2 * N)) = ⟨2 * r.1 + 1, by omega⟩ :=
      Fin.ext (by simp [hrs])
    have h1 := congrFun (congrArg DFunLike.coe hcomb) ⟨2 * s.1, by omega⟩
    have h2 := congrFun (congrArg DFunLike.coe hcomb) ⟨2 * s.1 + 1, by omega⟩
    rw [pairPermCombine_even, heven, hodd] at h1; rw [pairPermCombine_odd, heven, hodd] at h2
    have ha_eq : a s = e r := hinv_spec r; rw [← ha_eq]; dsimp [a, b]
    by_cases hlt : τ ⟨2 * s.1 + 1, by omega⟩ < τ ⟨2 * s.1, by omega⟩
    · have hε : ε s = true := by simp [ε, hlt]
      simp only [hε, ↓reduceIte] at h1 h2
      exact ⟨by rw [min_eq_right hlt.le, h2], by rw [max_eq_left hlt.le, h1]⟩
    · have hε : ε s = false := by simp [ε, hlt]
      simp only [hε, Bool.false_eq_true, ↓reduceIte] at h1 h2
      exact ⟨by rw [min_eq_left (not_lt.mp hlt), h1], by rw [max_eq_right (not_lt.mp hlt), h2]⟩
  refine ⟨σ, ρ, ε, ⟨fun r ↦ ?_, fun r₁ r₂ hlt ↦ ?_⟩, hcomb⟩
  · have hs : ρ.symm r = invρ r := rfl
    rw [(hev_odd r).1, (hev_odd r).2, hs, ← hinv_spec r]
    have hne : τ ⟨2 * (invρ r).1, by omega⟩ ≠ τ ⟨2 * (invρ r).1 + 1, by omega⟩ := by
      intro h; have hv := congrArg Fin.val (τ.injective h); dsimp at hv; omega
    exact lt_of_le_of_ne min_le_max (by
      dsimp [a, b]; rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact hne
      · rw [min_eq_right hgt.le, max_eq_left hgt.le]; exact hne.symm)
  · rw [(hev_odd r₁).1, (hev_odd r₂).1]; exact e.strictMono hlt

private def sumPairEquiv {N : ℕ} (σ : Equiv.Perm (Fin (2 * N))) :
    Fin N ⊕ Fin N ≃ Fin (2 * N) where
  toFun := Sum.elim (fun r ↦ σ ⟨2 * r.1, by omega⟩) (fun r ↦ σ ⟨2 * r.1 + 1, by omega⟩)
  invFun k := if (σ.symm k).1 % 2 = 0
    then Sum.inl ⟨(σ.symm k).1 / 2, by omega⟩ else Sum.inr ⟨(σ.symm k).1 / 2, by omega⟩
  left_inv := by
    rintro (r | r)
    · simp [show (2 * r.1) % 2 = 0 by omega]
    · simp only [Sum.elim_inr, Equiv.symm_apply_apply]
      simp only [show (2 * r.1 + 1) % 2 ≠ 0 by omega, ↓reduceIte]
      exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
  right_inv k := by
    have hk := (σ.symm k).isLt; dsimp only; split_ifs with h
    · simp only [Sum.elim_inl]
      rw [show (⟨2 * ((σ.symm k).1 / 2), by omega⟩ : Fin (2 * N)) = σ.symm k from
        Fin.ext (by dsimp only; omega), Equiv.apply_symm_apply]
    · simp only [Sum.elim_inr]
      rw [show (⟨2 * ((σ.symm k).1 / 2) + 1, by omega⟩ : Fin (2 * N)) = σ.symm k from
        Fin.ext (by dsimp only; omega), Equiv.apply_symm_apply]

private def pairIdxEquiv {ι : Type*} {N : ℕ} (σ : Equiv.Perm (Fin (2 * N))) :
    (Fin N → ι × ι) ≃ (Fin (2 * N) → ι) :=
  ((Equiv.arrowProdEquivProdArrow (Fin N) (fun _ ↦ ι) (fun _ ↦ ι)).trans
    (Equiv.sumPiEquivProdPi (fun _ : Fin N ⊕ Fin N ↦ ι)).symm).trans
    (Equiv.piCongrLeft (fun _ : Fin (2 * N) ↦ ι) (sumPairEquiv σ))

private lemma pairIdxEquiv_even {ι : Type*} {N : ℕ} (σ : Equiv.Perm (Fin (2 * N)))
    (z : Fin N → ι × ι) (r : Fin N) : pairIdxEquiv σ z (σ ⟨2 * r.1, by omega⟩) = (z r).1 := by
  change (Equiv.piCongrLeft (fun _ : Fin (2 * N) ↦ ι) (sumPairEquiv σ))
    ((Equiv.sumPiEquivProdPi (fun _ : Fin N ⊕ Fin N ↦ ι)).symm
      ((fun s ↦ (z s).1), (fun s ↦ (z s).2))) (sumPairEquiv σ (Sum.inl r)) = (z r).1
  rw [Equiv.piCongrLeft_apply_apply]; rfl

private lemma pairIdxEquiv_odd {ι : Type*} {N : ℕ} (σ : Equiv.Perm (Fin (2 * N)))
    (z : Fin N → ι × ι) (r : Fin N) : pairIdxEquiv σ z (σ ⟨2 * r.1 + 1, by omega⟩) = (z r).2 := by
  change (Equiv.piCongrLeft (fun _ : Fin (2 * N) ↦ ι) (sumPairEquiv σ))
    ((Equiv.sumPiEquivProdPi (fun _ : Fin N ⊕ Fin N ↦ ι)).symm
      ((fun s ↦ (z s).1), (fun s ↦ (z s).2))) (sumPairEquiv σ (Sum.inr r)) = (z r).2
  rw [Equiv.piCongrLeft_apply_apply]; rfl

private def pairProdMeasEquiv {α : Type*} [MeasurableSpace α] {N : ℕ}
    (σ : Equiv.Perm (Fin (2 * N))) : (Fin N → α × α) ≃ᵐ (Fin (2 * N) → α) :=
  ((MeasurableEquiv.arrowProdEquivProdArrow α α (Fin N)).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin N ⊕ Fin N ↦ α)).symm).trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * N) ↦ α) (sumPairEquiv σ))

private lemma pairProdMeasEquiv_even {α : Type*} [MeasurableSpace α] {N : ℕ}
    (σ : Equiv.Perm (Fin (2 * N))) (z : Fin N → α × α) (r : Fin N) :
    pairProdMeasEquiv σ z (σ ⟨2 * r.1, by omega⟩) = (z r).1 := by
  change (Equiv.piCongrLeft (fun _ : Fin (2 * N) ↦ α) (sumPairEquiv σ))
    ((Equiv.sumPiEquivProdPi (fun _ : Fin N ⊕ Fin N ↦ α)).symm
      ((fun s ↦ (z s).1), (fun s ↦ (z s).2))) (sumPairEquiv σ (Sum.inl r)) = (z r).1
  rw [Equiv.piCongrLeft_apply_apply]; rfl

private lemma pairProdMeasEquiv_odd {α : Type*} [MeasurableSpace α] {N : ℕ}
    (σ : Equiv.Perm (Fin (2 * N))) (z : Fin N → α × α) (r : Fin N) :
    pairProdMeasEquiv σ z (σ ⟨2 * r.1 + 1, by omega⟩) = (z r).2 := by
  change (Equiv.piCongrLeft (fun _ : Fin (2 * N) ↦ α) (sumPairEquiv σ))
    ((Equiv.sumPiEquivProdPi (fun _ : Fin N ⊕ Fin N ↦ α)).symm
      ((fun s ↦ (z s).1), (fun s ↦ (z s).2))) (sumPairEquiv σ (Sum.inr r)) = (z r).2
  rw [Equiv.piCongrLeft_apply_apply]; rfl

private lemma measurePreserving_pairProdMeasEquiv {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] {N : ℕ} (σ : Equiv.Perm (Fin (2 * N))) :
    MeasurePreserving (pairProdMeasEquiv σ)
      (Measure.pi fun _ : Fin N ↦ μ.prod μ) (Measure.pi fun _ : Fin (2 * N) ↦ μ) :=
  ((MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (2 * N) ↦ μ)
      (sumPairEquiv σ)).comp
    (MeasureTheory.measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin N ⊕ Fin N ↦ μ))).comp
    (MeasureTheory.measurePreserving_arrowProdEquivProdArrow α α (Fin N)
      (fun _ : Fin N ↦ μ) (fun _ : Fin N ↦ μ))

end PermPairing

/-! ### 3. Universal Pair-Matching Sum and Discrete de Bruijn Identities -/

section DiscreteDeBruijn

/-- **Universal signed pair-matching identity.** Over every commutative ring `R` and for every
`2N × 2N` matrix `K`, summing `sign τ * ∏ r, K (τ (2r)) (τ (2r + 1))` over all permutations
`τ : Equiv.Perm (Fin (2 * N))` equals `N! * Pf(K - Kᵀ)`. -/
theorem sum_perm_prod_pair_eq_factorial_mul_pfaffian {R : Type*} [CommRing R] {N : ℕ}
    (K : Matrix (Fin (2 * N)) (Fin (2 * N)) R) :
    ∑ τ : Equiv.Perm (Fin (2 * N)), (Equiv.Perm.sign τ : R) *
        ∏ r : Fin N, K (τ ⟨2 * r.1, by omega⟩) (τ ⟨2 * r.1 + 1, by omega⟩) =
      (N.factorial : R) * (isAlternating_sub_transpose K).pfaffian := by
  classical
  let T := (Finset.univ.filter (PaperLib.Matrix.IsPfaffianPerm (m := N))) ×ˢ
    ((Finset.univ : Finset (Equiv.Perm (Fin N))) ×ˢ (Finset.univ : Finset (Fin N → Bool)))
  have hbij :
      ∑ p ∈ T, (Equiv.Perm.sign (pairPermCombine p.1 p.2.1 p.2.2) : R) *
          ∏ r : Fin N, K (pairPermCombine p.1 p.2.1 p.2.2 ⟨2 * r.1, by omega⟩)
            (pairPermCombine p.1 p.2.1 p.2.2 ⟨2 * r.1 + 1, by omega⟩) =
        ∑ τ : Equiv.Perm (Fin (2 * N)), (Equiv.Perm.sign τ : R) *
          ∏ r : Fin N, K (τ ⟨2 * r.1, by omega⟩) (τ ⟨2 * r.1 + 1, by omega⟩) := by
    refine Finset.sum_bij (fun p _ ↦ pairPermCombine p.1 p.2.1 p.2.2)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨σ₁, ρ₁, ε₁⟩ hp₁ ⟨σ₂, ρ₂, ε₂⟩ hp₂ heq
      simp only [T, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      obtain ⟨rfl, rfl, rfl⟩ := pairPermCombine_inj hp₁.1 hp₂.1 heq; rfl
    · intro τ _; obtain ⟨σ, ρ, ε, hσ, hcomb⟩ := exists_pairPermCombine τ
      exact ⟨(σ, ρ, ε), by
        simp only [T, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hσ, trivial⟩, hcomb⟩
  rw [← hbij]; dsimp only [T]; rw [Finset.sum_product]
  have hinner (σ : Equiv.Perm (Fin (2 * N))) :
      ∑ x ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))) ×ˢ
          (Finset.univ : Finset (Fin N → Bool)),
          (Equiv.Perm.sign (pairPermCombine σ x.1 x.2) : R) *
            ∏ r : Fin N, K (pairPermCombine σ x.1 x.2 ⟨2 * r.1, by omega⟩)
              (pairPermCombine σ x.1 x.2 ⟨2 * r.1 + 1, by omega⟩) =
        (N.factorial : R) * ((Equiv.Perm.sign σ : R) *
          ∏ r : Fin N, (K - Kᵀ) (σ ⟨2 * r.1, by omega⟩) (σ ⟨2 * r.1 + 1, by omega⟩)) := by
    rw [Finset.sum_product]
    have hρ (ρ : Equiv.Perm (Fin N)) :
        ∑ ε : Fin N → Bool, (Equiv.Perm.sign (pairPermCombine σ ρ ε) : R) *
            ∏ r : Fin N, K (pairPermCombine σ ρ ε ⟨2 * r.1, by omega⟩)
              (pairPermCombine σ ρ ε ⟨2 * r.1 + 1, by omega⟩) =
          (Equiv.Perm.sign σ : R) *
            ∏ r : Fin N, (K - Kᵀ) (σ ⟨2 * r.1, by omega⟩) (σ ⟨2 * r.1 + 1, by omega⟩) := by
      have hterm (ε : Fin N → Bool) :
          (Equiv.Perm.sign (pairPermCombine σ ρ ε) : R) *
              ∏ r : Fin N, K (pairPermCombine σ ρ ε ⟨2 * r.1, by omega⟩)
                (pairPermCombine σ ρ ε ⟨2 * r.1 + 1, by omega⟩) =
            (Equiv.Perm.sign σ : R) * ∏ r : Fin N,
              if ε r then -K (σ ⟨2 * (ρ r).1 + 1, by omega⟩) (σ ⟨2 * (ρ r).1, by omega⟩)
              else K (σ ⟨2 * (ρ r).1, by omega⟩) (σ ⟨2 * (ρ r).1 + 1, by omega⟩) := by
        rw [sign_pairPermCombine, mul_assoc, ← Finset.prod_mul_distrib]
        congr 1; refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [pairPermCombine_even, pairPermCombine_odd]; by_cases hε : ε r <;> simp [hε]
      simp_rw [hterm, ← Finset.mul_sum]; congr 1
      rw [← Fintype.prod_sum (fun (r : Fin N) (b : Bool) ↦
        if b then -K (σ ⟨2 * (ρ r).1 + 1, by omega⟩) (σ ⟨2 * (ρ r).1, by omega⟩)
        else K (σ ⟨2 * (ρ r).1, by omega⟩) (σ ⟨2 * (ρ r).1 + 1, by omega⟩))]
      rw [Fintype.prod_equiv ρ
        (fun r : Fin N ↦ ∑ b : Bool,
          if b then -K (σ ⟨2 * (ρ r).1 + 1, by omega⟩) (σ ⟨2 * (ρ r).1, by omega⟩)
          else K (σ ⟨2 * (ρ r).1, by omega⟩) (σ ⟨2 * (ρ r).1 + 1, by omega⟩))
        (fun s : Fin N ↦ ∑ b : Bool,
          if b then -K (σ ⟨2 * s.1 + 1, by omega⟩) (σ ⟨2 * s.1, by omega⟩)
          else K (σ ⟨2 * s.1, by omega⟩) (σ ⟨2 * s.1 + 1, by omega⟩)) fun _ ↦ rfl]
      exact Finset.prod_congr rfl fun r _ ↦ by
        simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Matrix.sub_apply,
          Matrix.transpose_apply]
        ring
    simp_rw [hρ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun σ _ ↦ hinner σ, ← Finset.mul_sum]
  congr 1
  exact (PaperLib.Matrix.IsAlternating.pfaffian_eq_sum_isPfaffianPerm
    (isAlternating_sub_transpose K)).symm

/-- **Discrete finite-sum de Bruijn identity.** Over any commutative ring `R`, finite index
type `ι`, weight `w : ι → R`, functions `f : Fin (2 * N) → ι → R`, and alternating kernel
`A : ι → ι → R`, summing `(∏ k, w (x k)) * det[f_j(x_i)] * Pf[A(x_i, x_j)]` over `x`
equals `(2N)! * Pf[∑ a b, w a w b f_i a A a b f_j b]`. -/
theorem sum_det_mul_pfaffian_eq_factorial_mul_pfaffian
    {R ι : Type*} [CommRing R] [Fintype ι] {N : ℕ}
    (w : ι → R) (f : Fin (2 * N) → ι → R) {A : ι → ι → R}
    (hA_symm : ∀ a b, A b a = -A a b) (hA_diag : ∀ a, A a a = 0) :
    ∑ x : Fin (2 * N) → ι, (∏ k : Fin (2 * N), w (x k)) *
        (Matrix.of fun i j : Fin (2 * N) ↦ f j (x i)).det *
        (isAlternating_pullbackMatrix hA_symm hA_diag x).pfaffian =
      ((2 * N).factorial : R) *
        (isAlternating_deBruijnSumGram w f hA_symm hA_diag).pfaffian := by
  have hdet (x : Fin (2 * N) → ι) :
      (Matrix.of fun i j : Fin (2 * N) ↦ f j (x i)).det =
        ∑ τ : Equiv.Perm (Fin (2 * N)), (Equiv.Perm.sign τ : R) *
          ∏ k : Fin (2 * N), f (τ k) (x k) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_; simp [Units.smul_def, zsmul_eq_mul]
  simp_rw [hdet, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  have hτ (τ : Equiv.Perm (Fin (2 * N))) :
      ∑ x : Fin (2 * N) → ι, (∏ k : Fin (2 * N), w (x k)) *
          ((Equiv.Perm.sign τ : R) * ∏ k : Fin (2 * N), f (τ k) (x k)) *
          (isAlternating_pullbackMatrix hA_symm hA_diag x).pfaffian =
        ∑ y : Fin (2 * N) → ι, (∏ k : Fin (2 * N), w (y k) * f k (y k)) *
          (isAlternating_pullbackMatrix hA_symm hA_diag y).pfaffian := by
    refine (Fintype.sum_equiv (Equiv.piCongrLeft (fun _ : Fin (2 * N) ↦ ι) τ.symm)
      (fun y ↦ (∏ k : Fin (2 * N), w (y k) * f k (y k)) *
        (isAlternating_pullbackMatrix hA_symm hA_diag y).pfaffian)
      (fun x ↦ (∏ k : Fin (2 * N), w (x k)) *
        ((Equiv.Perm.sign τ : R) * ∏ k : Fin (2 * N), f (τ k) (x k)) *
        (isAlternating_pullbackMatrix hA_symm hA_diag x).pfaffian) fun y ↦ ?_).symm
    have hfun : (Equiv.piCongrLeft (fun _ : Fin (2 * N) ↦ ι) τ.symm y) = fun k ↦ y (τ k) :=
      funext fun k ↦ by simp [Equiv.piCongrLeft_apply_eq_cast]
    rw [hfun]; dsimp only
    have hw : ∏ k : Fin (2 * N), w (y (τ k)) = ∏ k : Fin (2 * N), w (y k) :=
      Fintype.prod_equiv τ _ (fun k ↦ w (y k)) fun _ ↦ rfl
    have hf : ∏ k : Fin (2 * N), f (τ k) (y (τ k)) = ∏ k : Fin (2 * N), f k (y k) :=
      Fintype.prod_equiv τ _ (fun k ↦ f k (y k)) fun _ ↦ rfl
    have hpf : (isAlternating_pullbackMatrix hA_symm hA_diag (fun k ↦ y (τ k))).pfaffian =
        (Equiv.Perm.sign τ : R) * (isAlternating_pullbackMatrix hA_symm hA_diag y).pfaffian :=
      (Matrix.IsAlternating.pfaffian_eq_of_eq _
        ((isAlternating_pullbackMatrix hA_symm hA_diag y).submatrix τ) rfl fun _ _ ↦ rfl).trans
        (pfaffian_submatrix_perm_commRing (isAlternating_pullbackMatrix hA_symm hA_diag y) τ)
    rw [hw, hf, hpf]; simp_rw [Finset.prod_mul_distrib]
    rw [show (∏ k, w (y k)) * ((Equiv.Perm.sign τ : R) * ∏ k, f k (y k)) *
        ((Equiv.Perm.sign τ : R) * (isAlternating_pullbackMatrix hA_symm hA_diag y).pfaffian) =
        ((Equiv.Perm.sign τ : R) * (Equiv.Perm.sign τ : R)) *
          ((∏ k, w (y k)) * (∏ k, f k (y k)) *
            (isAlternating_pullbackMatrix hA_symm hA_diag y).pfaffian) by ring,
      sign_mul_sign_commRing, one_mul]
  rw [Finset.sum_congr rfl fun τ _ ↦ hτ τ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]; congr 1
  simp_rw [PaperLib.Matrix.IsAlternating.pfaffian_eq_sum_isPfaffianPerm
      (isAlternating_pullbackMatrix hA_symm hA_diag _),
    Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm,
    PaperLib.Matrix.IsAlternating.pfaffian_eq_sum_isPfaffianPerm
      (isAlternating_deBruijnSumGram w f hA_symm hA_diag)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hprod_split (y : Fin (2 * N) → ι) :
      (∏ k : Fin (2 * N), w (y k) * f k (y k)) *
          ((Equiv.Perm.sign σ : R) * ∏ r : Fin N,
            A (y (σ ⟨2 * r.1, by omega⟩)) (y (σ ⟨2 * r.1 + 1, by omega⟩))) =
        (Equiv.Perm.sign σ : R) * ∏ r : Fin N,
          (w (y (σ ⟨2 * r.1, by omega⟩)) * w (y (σ ⟨2 * r.1 + 1, by omega⟩)) *
            f (σ ⟨2 * r.1, by omega⟩) (y (σ ⟨2 * r.1, by omega⟩)) *
            A (y (σ ⟨2 * r.1, by omega⟩)) (y (σ ⟨2 * r.1 + 1, by omega⟩)) *
            f (σ ⟨2 * r.1 + 1, by omega⟩) (y (σ ⟨2 * r.1 + 1, by omega⟩))) := by
    rw [← Fintype.prod_equiv σ _ _ fun _ ↦ rfl, prod_univ_pairFinTwo, mul_left_comm,
      ← Finset.prod_mul_distrib]
    congr 1; refine Finset.prod_congr rfl fun r _ ↦ by ring
  simp_rw [hprod_split, ← Finset.mul_sum]; congr 1
  rw [(Fintype.sum_equiv (pairIdxEquiv σ)
    (fun z : Fin N → ι × ι ↦ ∏ r : Fin N,
      w (z r).1 * w (z r).2 * f (σ ⟨2 * r.1, by omega⟩) (z r).1 * A (z r).1 (z r).2 *
        f (σ ⟨2 * r.1 + 1, by omega⟩) (z r).2)
    (fun y : Fin (2 * N) → ι ↦ ∏ r : Fin N,
      w (y (σ ⟨2 * r.1, by omega⟩)) * w (y (σ ⟨2 * r.1 + 1, by omega⟩)) *
        f (σ ⟨2 * r.1, by omega⟩) (y (σ ⟨2 * r.1, by omega⟩)) *
        A (y (σ ⟨2 * r.1, by omega⟩)) (y (σ ⟨2 * r.1 + 1, by omega⟩)) *
        f (σ ⟨2 * r.1 + 1, by omega⟩) (y (σ ⟨2 * r.1 + 1, by omega⟩)))
    fun z ↦ by simp only [pairIdxEquiv_even, pairIdxEquiv_odd]).symm]
  rw [← Fintype.prod_sum (fun (r : Fin N) (q : ι × ι) ↦
    w q.1 * w q.2 * f (σ ⟨2 * r.1, by omega⟩) q.1 * A q.1 q.2 *
      f (σ ⟨2 * r.1 + 1, by omega⟩) q.2)]
  refine Finset.prod_congr rfl fun r _ ↦ ?_; simp only [Fintype.sum_prod_type, Matrix.of_apply]

end DiscreteDeBruijn

/-! ### 4. General `SigmaFinite` Measure de Bruijn Integration Identity -/

section MeasureDeBruijn

private lemma integrable_isPfaffianPerm_term {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {N : ℕ}
    {f : Fin (2 * N) → α → ℝ} {A : α → α → ℝ}
    (hInt : ∀ i j, Integrable (fun p : α × α ↦ f i p.1 * A p.1 p.2 * f j p.2) (μ.prod μ))
    (τ σ : Equiv.Perm (Fin (2 * N))) :
    Integrable (fun x : Fin (2 * N) → α ↦
      (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin N,
        (f (τ (σ ⟨2 * r.1, by omega⟩)) (x (σ ⟨2 * r.1, by omega⟩)) *
          A (x (σ ⟨2 * r.1, by omega⟩)) (x (σ ⟨2 * r.1 + 1, by omega⟩)) *
          f (τ (σ ⟨2 * r.1 + 1, by omega⟩)) (x (σ ⟨2 * r.1 + 1, by omega⟩))))
      (Measure.pi fun _ : Fin (2 * N) ↦ μ) := by
  let G : (Fin (2 * N) → α) → ℝ := fun x ↦ (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin N,
    (f (τ (σ ⟨2 * r.1, by omega⟩)) (x (σ ⟨2 * r.1, by omega⟩)) *
      A (x (σ ⟨2 * r.1, by omega⟩)) (x (σ ⟨2 * r.1 + 1, by omega⟩)) *
      f (τ (σ ⟨2 * r.1 + 1, by omega⟩)) (x (σ ⟨2 * r.1 + 1, by omega⟩)))
  let F : Fin N → α × α → ℝ := fun r p ↦
    f (τ (σ ⟨2 * r.1, by omega⟩)) p.1 * A p.1 p.2 * f (τ (σ ⟨2 * r.1 + 1, by omega⟩)) p.2
  have hF : Integrable (fun z : Fin N → α × α ↦ (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin N, F r (z r))
      (Measure.pi fun _ : Fin N ↦ μ.prod μ) :=
    (Integrable.fintype_prod (f := F) fun r ↦ hInt (τ (σ ⟨2 * r.1, by omega⟩))
      (τ (σ ⟨2 * r.1 + 1, by omega⟩))).const_mul _
  have hcomp : (fun z : Fin N → α × α ↦ G (pairProdMeasEquiv σ z)) =
      fun z : Fin N → α × α ↦ (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin N, F r (z r) := by
    funext z; dsimp only [G, F]; congr 1; refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [pairProdMeasEquiv_even, pairProdMeasEquiv_odd]
  refine ((measurePreserving_pairProdMeasEquiv μ σ).integrable_comp_emb
    (pairProdMeasEquiv σ).measurableEmbedding).mp ?_
  change Integrable (fun z : Fin N → α × α ↦ G (pairProdMeasEquiv σ z))
    (Measure.pi fun _ : Fin N ↦ μ.prod μ)
  rw [hcomp]; exact hF

private lemma prod_mul_pfaffian_eq_sum_isPfaffianPerm {α : Type*} {N : ℕ}
    (f : Fin (2 * N) → α → ℝ) {A : α → α → ℝ} (hA : ∀ a b, A b a = -A a b)
    (τ : Equiv.Perm (Fin (2 * N))) (x : Fin (2 * N) → α) :
    (∏ k : Fin (2 * N), f (τ k) (x k)) * (isAlternating_pullbackMatrix_real hA x).pfaffian =
      ∑ σ ∈ Finset.univ.filter (PaperLib.Matrix.IsPfaffianPerm (m := N)),
        (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin N,
          (f (τ (σ ⟨2 * r.1, by omega⟩)) (x (σ ⟨2 * r.1, by omega⟩)) *
            A (x (σ ⟨2 * r.1, by omega⟩)) (x (σ ⟨2 * r.1 + 1, by omega⟩)) *
            f (τ (σ ⟨2 * r.1 + 1, by omega⟩)) (x (σ ⟨2 * r.1 + 1, by omega⟩))) := by
  rw [PaperLib.Matrix.IsAlternating.pfaffian_eq_sum_isPfaffianPerm
      (isAlternating_pullbackMatrix_real hA x),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Fintype.prod_equiv σ _ _ fun _ ↦ rfl, prod_univ_pairFinTwo, mul_left_comm,
    ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun r _ ↦ ?_; simp only [Matrix.of_apply]; ring

private lemma det_mul_pfaffian_eq_sum_perm {α : Type*} {N : ℕ}
    (f : Fin (2 * N) → α → ℝ) {A : α → α → ℝ} (hA : ∀ a b, A b a = -A a b)
    (x : Fin (2 * N) → α) :
    (Matrix.of fun i j : Fin (2 * N) ↦ f j (x i)).det *
        (isAlternating_pullbackMatrix_real hA x).pfaffian =
      ∑ τ : Equiv.Perm (Fin (2 * N)), (Equiv.Perm.sign τ : ℝ) *
        ((∏ k : Fin (2 * N), f (τ k) (x k)) *
          (isAlternating_pullbackMatrix_real hA x).pfaffian) := by
  rw [← Matrix.det_transpose, Matrix.det_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ ↦ by simp [Units.smul_def, zsmul_eq_mul, mul_assoc]

private lemma integrable_perm_prod_pfaffian {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {N : ℕ}
    {f : Fin (2 * N) → α → ℝ} {A : α → α → ℝ} (hA : ∀ a b, A b a = -A a b)
    (hInt : ∀ i j, Integrable (fun p : α × α ↦ f i p.1 * A p.1 p.2 * f j p.2) (μ.prod μ))
    (τ : Equiv.Perm (Fin (2 * N))) :
    Integrable (fun x : Fin (2 * N) → α ↦
      (∏ k : Fin (2 * N), f (τ k) (x k)) * (isAlternating_pullbackMatrix_real hA x).pfaffian)
      (Measure.pi fun _ : Fin (2 * N) ↦ μ) := by
  rw [show (fun x ↦ (∏ k : Fin (2 * N), f (τ k) (x k)) *
      (isAlternating_pullbackMatrix_real hA x).pfaffian) = _ from
    funext (prod_mul_pfaffian_eq_sum_isPfaffianPerm f hA τ)]
  exact integrable_finsetSum _ fun σ _ ↦ integrable_isPfaffianPerm_term hInt τ σ

/-- **Integrability of the de Bruijn integrand.** Under a `SigmaFinite` measure `μ`, if
`A : α → α → ℝ` is antisymmetric and `f_i(u) A(u, v) f_j(v) ∈ L¹(μ × μ)` for all `i, j`, then
`x ↦ det[f_j(x_i)] * Pf[A(x_i, x_j)]` is integrable on `Measure.pi (fun _ ↦ μ)`. -/
theorem integrable_det_mul_pfaffian_measure {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {N : ℕ}
    {f : Fin (2 * N) → α → ℝ} {A : α → α → ℝ} (hA : ∀ a b, A b a = -A a b)
    (hInt : ∀ i j, Integrable (fun p : α × α ↦ f i p.1 * A p.1 p.2 * f j p.2) (μ.prod μ)) :
    Integrable (fun x : Fin (2 * N) → α ↦
      (Matrix.of fun i j : Fin (2 * N) ↦ f j (x i)).det *
        (isAlternating_pullbackMatrix_real hA x).pfaffian)
      (Measure.pi fun _ : Fin (2 * N) ↦ μ) := by
  rw [show (fun x ↦ (Matrix.of fun i j : Fin (2 * N) ↦ f j (x i)).det *
      (isAlternating_pullbackMatrix_real hA x).pfaffian) = _ from
    funext (det_mul_pfaffian_eq_sum_perm f hA)]
  exact integrable_finsetSum _ fun τ _ ↦ (integrable_perm_prod_pfaffian hA hInt τ).const_mul _

/-- **Unnormalized de Bruijn integration identity on a `SigmaFinite` measure `μ`**:
`∫ det[f_j(x_i)] * Pf[A(x_i, x_j)] ∂μ^{2N} = (2N)! * Pf[∫ f_i(u) A(u, v) f_j(v) ∂(μ × μ)]`. -/
theorem integral_det_mul_pfaffian_measure {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {N : ℕ}
    {f : Fin (2 * N) → α → ℝ} {A : α → α → ℝ} (hA : ∀ a b, A b a = -A a b)
    (hInt : ∀ i j, Integrable (fun p : α × α ↦ f i p.1 * A p.1 p.2 * f j p.2) (μ.prod μ)) :
    ∫ x : Fin (2 * N) → α,
        (Matrix.of fun i j : Fin (2 * N) ↦ f j (x i)).det *
          (isAlternating_pullbackMatrix_real hA x).pfaffian
        ∂(Measure.pi fun _ : Fin (2 * N) ↦ μ) =
      ((2 * N).factorial : ℝ) * (isAlternating_deBruijnIntegralGram μ f hA).pfaffian := by
  rw [show (fun x ↦ (Matrix.of fun i j : Fin (2 * N) ↦ f j (x i)).det *
      (isAlternating_pullbackMatrix_real hA x).pfaffian) = _ from
    funext (det_mul_pfaffian_eq_sum_perm f hA),
    integral_finsetSum _ fun τ _ ↦ (integrable_perm_prod_pfaffian hA hInt τ).const_mul _]
  have hτ (τ : Equiv.Perm (Fin (2 * N))) :
      ∫ x : Fin (2 * N) → α,
          (Equiv.Perm.sign τ : ℝ) * ((∏ k : Fin (2 * N), f (τ k) (x k)) *
            (isAlternating_pullbackMatrix_real hA x).pfaffian)
          ∂(Measure.pi fun _ : Fin (2 * N) ↦ μ) =
        ∫ x : Fin (2 * N) → α,
          (∏ k : Fin (2 * N), f k (x k)) * (isAlternating_pullbackMatrix_real hA x).pfaffian
          ∂(Measure.pi fun _ : Fin (2 * N) ↦ μ) := by
    rw [integral_const_mul]
    let g : (Fin (2 * N) → α) → ℝ := fun x ↦
      (∏ k : Fin (2 * N), f (τ k) (x k)) * (isAlternating_pullbackMatrix_real hA x).pfaffian
    have hmp := (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (2 * N) ↦ μ)
      τ.symm).integral_comp' g
    have hperm_int :
        ∫ x : Fin (2 * N) → α, g x ∂(Measure.pi fun _ : Fin (2 * N) ↦ μ) =
          ∫ y : Fin (2 * N) → α,
            (Equiv.Perm.sign τ : ℝ) * ((∏ k : Fin (2 * N), f k (y k)) *
              (isAlternating_pullbackMatrix_real hA y).pfaffian)
            ∂(Measure.pi fun _ : Fin (2 * N) ↦ μ) := by
      rw [← hmp]; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      have hy : (MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * N) ↦ α) τ.symm y) =
          fun k ↦ y (τ k) := funext fun k ↦ by
        simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
      dsimp only [g]; rw [hy]
      have hf : ∏ k : Fin (2 * N), f (τ k) (y (τ k)) = ∏ k : Fin (2 * N), f k (y k) :=
        Fintype.prod_equiv τ _ _ fun _ ↦ rfl
      have hpf : (isAlternating_pullbackMatrix_real hA (fun k ↦ y (τ k))).pfaffian =
          (Equiv.Perm.sign τ : ℝ) * (isAlternating_pullbackMatrix_real hA y).pfaffian :=
        (Matrix.IsAlternating.pfaffian_eq_of_eq _
          ((isAlternating_pullbackMatrix_real hA y).submatrix τ) rfl fun _ _ ↦ rfl).trans
          (pfaffian_submatrix_perm_commRing (isAlternating_pullbackMatrix_real hA y) τ)
      rw [hf, hpf, mul_left_comm]
    rw [hperm_int, integral_const_mul, ← mul_assoc, sign_mul_sign_commRing, one_mul]
  rw [Finset.sum_congr rfl fun τ _ ↦ hτ τ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]; congr 1
  have hpf_expand :
      (fun x : Fin (2 * N) → α ↦
        (∏ k : Fin (2 * N), f k (x k)) * (isAlternating_pullbackMatrix_real hA x).pfaffian) =
      fun x : Fin (2 * N) → α ↦
        ∑ σ ∈ Finset.univ.filter (PaperLib.Matrix.IsPfaffianPerm (m := N)),
          (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin N,
            (f (σ ⟨2 * r.1, by omega⟩) (x (σ ⟨2 * r.1, by omega⟩)) *
              A (x (σ ⟨2 * r.1, by omega⟩)) (x (σ ⟨2 * r.1 + 1, by omega⟩)) *
              f (σ ⟨2 * r.1 + 1, by omega⟩) (x (σ ⟨2 * r.1 + 1, by omega⟩))) :=
    funext fun x ↦ by simpa using prod_mul_pfaffian_eq_sum_isPfaffianPerm f hA 1 x
  rw [hpf_expand, integral_finsetSum _ fun σ _ ↦ by
      simpa using integrable_isPfaffianPerm_term hInt 1 σ,
    PaperLib.Matrix.IsAlternating.pfaffian_eq_sum_isPfaffianPerm
      (isAlternating_deBruijnIntegralGram μ f hA)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  let F : Fin N → α × α → ℝ := fun r q ↦
    f (σ ⟨2 * r.1, by omega⟩) q.1 * A q.1 q.2 * f (σ ⟨2 * r.1 + 1, by omega⟩) q.2
  let hfun : (Fin (2 * N) → α) → ℝ := fun x ↦ ∏ r : Fin N,
    f (σ ⟨2 * r.1, by omega⟩) (x (σ ⟨2 * r.1, by omega⟩)) *
      A (x (σ ⟨2 * r.1, by omega⟩)) (x (σ ⟨2 * r.1 + 1, by omega⟩)) *
      f (σ ⟨2 * r.1 + 1, by omega⟩) (x (σ ⟨2 * r.1 + 1, by omega⟩))
  rw [integral_const_mul, ← (measurePreserving_pairProdMeasEquiv μ σ).integral_comp' hfun]
  have hcomp : (fun z : Fin N → α × α ↦ hfun (pairProdMeasEquiv σ z)) =
      fun z : Fin N → α × α ↦ ∏ r : Fin N, F r (z r) := by
    funext z; dsimp only [hfun, F]; refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [pairProdMeasEquiv_even, pairProdMeasEquiv_odd]
  rw [hcomp, MeasureTheory.integral_fintype_prod_eq_prod F]; rfl

/-- **de Bruijn integration identity on a `SigmaFinite` measure `μ`**:
`((2 * N)!)⁻¹ * ∫ det[f_j(x_i)] * Pf[A(x_i, x_j)] ∂μ^{2N} = Pf[∫ f_i(u) A(u, v) f_j(v) ∂(μ × μ)]`.
-/
theorem deBruijn_integral_eq_pfaffian_measure {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {N : ℕ}
    {f : Fin (2 * N) → α → ℝ} {A : α → α → ℝ} (hA : ∀ a b, A b a = -A a b)
    (hInt : ∀ i j, Integrable (fun p : α × α ↦ f i p.1 * A p.1 p.2 * f j p.2) (μ.prod μ)) :
    ((2 * N).factorial : ℝ)⁻¹ *
        ∫ x : Fin (2 * N) → α,
          (Matrix.of fun i j : Fin (2 * N) ↦ f j (x i)).det *
            (isAlternating_pullbackMatrix_real hA x).pfaffian
          ∂(Measure.pi fun _ : Fin (2 * N) ↦ μ) =
      (isAlternating_deBruijnIntegralGram μ f hA).pfaffian := by
  rw [integral_det_mul_pfaffian_measure hA hInt, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * N))), one_mul]

end MeasureDeBruijn

/-! ### 5. Concrete Discrete-Ring and Two-Point Dirac Witnesses -/

section Witnesses

private lemma integrable_twoPoint_prod (F : ℝ × ℝ → ℝ) :
    Integrable F
      ((Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)).prod
        (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ))) := by
  rw [Measure.add_prod, Measure.prod_add, Measure.prod_add, Measure.dirac_prod_dirac,
    Measure.dirac_prod_dirac, Measure.dirac_prod_dirac, Measure.dirac_prod_dirac]
  exact ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).add_measure
    ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp)))

private lemma integral_twoPoint_prod (F : ℝ × ℝ → ℝ) :
    ∫ p : ℝ × ℝ, F p
        ∂((Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)).prod
          (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ))) =
      F (0, 0) + F (0, 1) + (F (1, 0) + F (1, 1)) := by
  rw [Measure.add_prod, Measure.prod_add, Measure.prod_add, Measure.dirac_prod_dirac,
    Measure.dirac_prod_dirac, Measure.dirac_prod_dirac, Measure.dirac_prod_dirac,
    integral_add_measure
      ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp)))
      ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))),
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]

/-- Non-vacuity witness for the discrete de Bruijn identity over an arbitrary commutative ring
`R`: on `N = 1`, `ι = Fin 2`, basis indicators, and `A = !![0, c; -c, 0]`, both sides equal
`(2 : R) * (w 0 * w 1 * c)`. -/
theorem deBruijn_sum_twoPoint_witness {R : Type*} [CommRing R] (w : Fin 2 → R) (c : R) :
    let f : Fin (2 * 1) → Fin 2 → R := fun i j ↦ if i.1 = j.1 then 1 else 0
    let A : Fin 2 → Fin 2 → R := fun a b ↦ if a < b then c else if b < a then -c else 0
    have hA_symm : ∀ a b, A b a = -A a b := fun a b ↦ by
      rcases lt_trichotomy a b with h | rfl | h
      · simp [A, h, lt_asymm h]
      · simp [A]
      · simp [A, h, lt_asymm h]
    have hA_diag : ∀ a, A a a = 0 := fun a ↦ by simp [A]
    ∑ x : Fin (2 * 1) → Fin 2, (∏ k : Fin (2 * 1), w (x k)) *
        (Matrix.of fun i j : Fin (2 * 1) ↦ f j (x i)).det *
        (isAlternating_pullbackMatrix hA_symm hA_diag x).pfaffian =
      (2 : R) * (w 0 * w 1 * c) ∧
    ((2 * 1).factorial : R) *
        (isAlternating_deBruijnSumGram w f hA_symm hA_diag).pfaffian =
      (2 : R) * (w 0 * w 1 * c) := by
  intro f A hA_symm hA_diag
  have hrhs : ((2 * 1).factorial : R) *
      (isAlternating_deBruijnSumGram w f hA_symm hA_diag).pfaffian =
      (2 : R) * (w 0 * w 1 * c) := by
    rw [Matrix.IsAlternating.pfaffian_one]; simp [f, A, Fin.sum_univ_two, Nat.factorial]
  refine ⟨?_, hrhs⟩
  rw [sum_det_mul_pfaffian_eq_factorial_mul_pfaffian w f hA_symm hA_diag, hrhs]

/-- Concrete witness for `deBruijn_integral_eq_pfaffian_measure` on `N = 1`, `μ = δ_0 + δ_1`,
`f = ![1_{0}, 1_{1}]`, and `A(x, y) = y - x`, where the raw integral equals `2` and the
normalized de Bruijn Pfaffian equals `1`. -/
theorem deBruijn_integral_twoPoint_witness :
    let μ : Measure ℝ := Measure.dirac 0 + Measure.dirac 1
    let f : Fin (2 * 1) → ℝ → ℝ := ![({0} : Set ℝ).indicator 1, ({1} : Set ℝ).indicator 1]
    let A : ℝ → ℝ → ℝ := fun x y ↦ y - x
    have hA : ∀ a b, A b a = -A a b := fun a b ↦ by simp only [A]; ring
    ((2 * 1).factorial : ℝ)⁻¹ *
        ∫ x : Fin (2 * 1) → ℝ,
          (Matrix.of fun i j : Fin (2 * 1) ↦ f j (x i)).det *
            (isAlternating_pullbackMatrix_real hA x).pfaffian
          ∂(Measure.pi fun _ : Fin (2 * 1) ↦ μ) = 1 ∧
      (isAlternating_deBruijnIntegralGram μ f hA).pfaffian = 1 := by
  intro μ f A hA
  have hgram : (isAlternating_deBruijnIntegralGram μ f hA).pfaffian = 1 := by
    rw [Matrix.IsAlternating.pfaffian_one]
    simp only [Matrix.of_apply, μ, integral_twoPoint_prod, f, A]; norm_num
  refine ⟨?_, hgram⟩
  rw [deBruijn_integral_eq_pfaffian_measure hA (fun _ _ ↦ integrable_twoPoint_prod _), hgram]

end Witnesses

end ProbabilityTheory

end

end
