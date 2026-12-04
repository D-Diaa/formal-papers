module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Toroidal Shimura Compactifications and Hilbert Modular Volumes

This module develops the intersection-theoretic and arithmetic Chern-height foundations of
toroidal Shimura compactifications, Hirzebruch cusp resolutions on Hilbert modular surfaces,
boundary curve orthogonality of Baily--Borel pullbacks of Petersson-metrized automorphic line
bundles, toroidal fan subdivision invariance, and canonical vs log-canonical discrepancies:

1. **Hirzebruch cusp chains, closed cycles, and negative-definite boundary forms**:
   `hirzebruchChainMatrix`, `HirzebruchCuspChain`, `hirzebruchCycleMatrix`, and
   `HirzebruchCuspCycle`, telescoping identities `hirzebruchChain_quadratic_telescope` and
   `hirzebruchCycle_quadratic_telescope`, strict negative-definiteness on `ℝ^m \ {0}`
   (`hirzebruchChainMatrix_neg_def`, `hirzebruchCycleMatrix_neg_def`), and kernel triviality.
2. **Pre-log-log Petersson potentials, Baily--Borel pullbacks, and volume proportionality**:
   `ToroidalCuspCone`, `peterssonLogPotential`, zero Lelong slope
   `peterssonLogPotential_lelongSlope_tendsto_zero` vs twisted Lelong slope
   `twistedPeterssonPotential_lelongSlope_tendsto`, `BailyBorelPullbackSheaf`, boundary
   orthogonality `purePullback_cuspCurve_degree_zero`, and Mumford--BKK proportionality
   `mumford_hilbert_volume_proportionality` and `shimura_toroidal_volume_and_height_scaling`.
3. **Toroidal fan subdivision invariance and canonical vs log-canonical discrepancy**:
   `ToroidalRefinementMorphism`, `toroidal_fan_refinement_height_invariant`, crossing blowup
   `blowupFirstCrossingMorphism`, and canonical vs log-canonical discrepancy
   `logCanonical_sub_canonical_selfIntersection` and `hirzebruch_minimal_surface_canonical_sq`.
4. **Sharpness counterexamples and concrete Hilbert modular witnesses**:
   Boundary-twist strict drop and broken orthogonality (`boundaryTwist_selfIntersection_strict_lt`,
   `boundaryTwist_breaks_cuspCurve_orthogonality`), chain determinants `2, 5, 4` for
   `![2], ![3, 2], ![2, 2, 2]`, and `ℚ(√5)` / `ℚ(√2)` cusp and level-`2` icosahedral witnesses.

## Main declarations

- `hirzebruchChainMatrix`, `HirzebruchCuspChain`, `hirzebruchChain_quadratic_telescope`,
  `hirzebruchChainMatrix_neg_def`, `hirzebruchChainRealMatrix_mulVec_eq_zero_iff`.
- `hirzebruchCycleMatrix`, `HirzebruchCuspCycle`, `hirzebruchCycle_quadratic_telescope`,
  `hirzebruchCycleMatrix_neg_def`, `hirzebruchCycle_reducedDivisor_selfIntersection`.
- `ToroidalCuspCone`, `peterssonLogPotential`, `peterssonLogPotential_lelongSlope_tendsto_zero`,
  `twistedPeterssonPotential_lelongSlope_tendsto`.
- `BailyBorelPullbackSheaf`, `purePullback_cuspCurve_degree_zero`,
  `mumford_hilbert_volume_proportionality`, `shimura_toroidal_volume_and_height_scaling`.
- `ToroidalRefinementMorphism`, `toroidal_fan_refinement_height_invariant`,
  `blowupFirstCrossingMorphism`, `logCanonical_sub_canonical_selfIntersection`.
- `boundaryTwist_selfIntersection_strict_lt`, `boundaryTwist_breaks_cuspCurve_orthogonality`,
  `det_neg_hirzebruchChainMatrix_two`, `det_neg_hirzebruchChainMatrix_three_two`,
  `det_neg_hirzebruchChainMatrix_two_two_two`, `qSqrtFive_levelTwo_noether_genus`.

## Source correspondence

- Literature: Mumford, *Invent. Math.* 42 (1977), 239--272. Burgos Gil, Kramer, and Kuhn,
  *J. Inst. Math. Jussieu* 6 (2007), 1--172. van der Geer, *Hilbert Modular Surfaces*,
  Springer-Verlag, 1988.
- Labels: `\label{def:hsv-hirzebruch-chain}`, `\label{thm:hsv-hirzebruch-chain-neg-def}`,
  `\label{def:hsv-hirzebruch-cycle}`, `\label{thm:hsv-hirzebruch-cycle-neg-def}`,
  `\label{def:hsv-petersson-potential}`, `\label{thm:hsv-petersson-zero-lelong}`,
  `\label{def:hsv-baily-borel-bundle}`, `\label{thm:hsv-mumford-volume-proportionality}`,
  `\label{def:hsv-toroidal-refinement}`, `\label{thm:hsv-toroidal-subdivision-invariance}`,
  `\label{thm:hsv-canonical-discrepancy}`, `\label{thm:hsv-boundary-twist-sharpness}`,
  `\label{prop:hsv-concrete-witnesses}`.
-/

@[expose] public section

namespace AlgebraicGeometry.Arakelov.ToroidalHeight.HilbertShimuraVolume

open Filter Topology

/-! ### 1. Hirzebruch Cusp Chains, Closed Cycles, and Negative-Definite Boundary Forms -/

/-- Standard basis vector `eᵢ : Fin m → ℝ` representing the `i`-th cusp resolution curve `Eᵢ`. -/
def cuspCurveBasis {m : ℕ} (i : Fin m) : Fin m → ℝ := fun j ↦ if j = i then 1 else 0

@[scoped simp]
lemma cuspCurveBasis_self {m : ℕ} (i : Fin m) : cuspCurveBasis i i = 1 := by simp [cuspCurveBasis]

/-- Vanishing of `cuspCurveBasis i` away from `i`. -/
lemma cuspCurveBasis_ne {m : ℕ} {i j : Fin m} (h : j ≠ i) : cuspCurveBasis i j = 0 := by
  simp [cuspCurveBasis, h]

private lemma mulVec_cuspCurveBasis {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (i r : Fin m) :
    (M.mulVec (cuspCurveBasis i)) r = M r i := by
  simp only [Matrix.mulVec, dotProduct, cuspCurveBasis, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_eq_single i fun _ hj ↦ by simp [hj]]
  simp

private lemma cuspCurveBasis_dotProduct {m : ℕ} (i : Fin m) (v : Fin m → ℝ) :
    dotProduct (cuspCurveBasis i) v = v i := by
  simp only [dotProduct, cuspCurveBasis, ite_mul, one_mul, zero_mul]
  rw [Fintype.sum_eq_single i fun _ hj ↦ by simp [hj]]
  simp

private lemma symm_dotProduct_mulVec {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsSymm) (u v : Fin m → ℝ) :
    dotProduct u (M.mulVec v) = dotProduct v (M.mulVec u) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : M j i = M i j := congrFun (congrFun hM i) j
  rw [hij]
  ring

private lemma diag_indicator_quad {m : ℕ} (b : Fin m → ℤ) (c : Fin m → ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, c i * (if i = j then -(b i : ℝ) else 0) * c j) =
      -(∑ i : Fin m, (b i : ℝ) * c i ^ 2) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_eq_single i fun _ hj ↦ by simp [Ne.symm hj]]
  simp
  ring

/-- Symmetric `m × m` integer tridiagonal intersection matrix of a linear Hirzebruch chain
`E₀, ..., E_{m-1}` with `Eᵢ² = -bᵢ` and `Eᵢ · E_{i+1} = 1`. -/
def hirzebruchChainMatrix {m : ℕ} (b : Fin m → ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j ↦
    if i = j then -b i else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1 else 0

/-- Real-valued tridiagonal intersection matrix associated to `hirzebruchChainMatrix b`. -/
def hirzebruchChainRealMatrix {m : ℕ} (b : Fin m → ℤ) : Matrix (Fin m) (Fin m) ℝ :=
  (hirzebruchChainMatrix b).map Int.cast

@[scoped simp]
lemma hirzebruchChainMatrix_diag {m : ℕ} (b : Fin m → ℤ) (i : Fin m) :
    hirzebruchChainMatrix b i i = -b i := by simp [hirzebruchChainMatrix]

@[scoped simp]
lemma hirzebruchChainRealMatrix_diag {m : ℕ} (b : Fin m → ℤ) (i : Fin m) :
    hirzebruchChainRealMatrix b i i = -(b i : ℝ) := by
  simp [hirzebruchChainRealMatrix, hirzebruchChainMatrix]

/-- Adjacent curves `(i, j)` with `i + 1 = j` meet transversely with multiplicity `1`. -/
lemma hirzebruchChainMatrix_adj_right {m : ℕ} (b : Fin m → ℤ) {i j : Fin m}
    (hij : (i : ℕ) + 1 = (j : ℕ)) : hirzebruchChainMatrix b i j = 1 := by
  have hne : i ≠ j := fun h ↦ by
    rw [h] at hij
    omega
  simp [hirzebruchChainMatrix, hne, hij]

/-- Adjacent curves `(i, j)` with `j + 1 = i` meet transversely with multiplicity `1`. -/
lemma hirzebruchChainMatrix_adj_left {m : ℕ} (b : Fin m → ℤ) {i j : Fin m}
    (hij : (j : ℕ) + 1 = (i : ℕ)) : hirzebruchChainMatrix b i j = 1 := by
  have hne : i ≠ j := fun h ↦ by
    rw [h] at hij
    omega
  simp [hirzebruchChainMatrix, hne, hij]

/-- Non-identical, non-adjacent curve components in a Hirzebruch chain are disjoint. -/
lemma hirzebruchChainMatrix_eq_zero_of_nonadj {m : ℕ} (b : Fin m → ℤ) {i j : Fin m}
    (hne : i ≠ j) (h₁ : (i : ℕ) + 1 ≠ (j : ℕ)) (h₂ : (j : ℕ) + 1 ≠ (i : ℕ)) :
    hirzebruchChainMatrix b i j = 0 := by simp [hirzebruchChainMatrix, hne, h₁, h₂]

/-- The integer Hirzebruch chain intersection matrix is symmetric. -/
theorem hirzebruchChainMatrix_isSymm {m : ℕ} (b : Fin m → ℤ) :
    (hirzebruchChainMatrix b).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, hirzebruchChainMatrix, Matrix.of_apply]
  by_cases hij : j = i
  · subst hij
    simp
  · simp only [hij, Ne.symm hij, ↓reduceIte]
    by_cases h1 : (j : ℕ) + 1 = (i : ℕ)
    · simp [h1]
    · by_cases h2 : (i : ℕ) + 1 = (j : ℕ)
      · simp [h2]
      · simp [h1, h2]

/-- The real Hirzebruch chain intersection matrix is symmetric. -/
theorem hirzebruchChainRealMatrix_isSymm {m : ℕ} (b : Fin m → ℤ) :
    (hirzebruchChainRealMatrix b).IsSymm := by
  ext i j
  simp only [hirzebruchChainRealMatrix, Matrix.transpose_apply, Matrix.map_apply]
  exact congrArg Int.cast (congrFun (congrFun (hirzebruchChainMatrix_isSymm b) i) j)

/-- Admissible linear Hirzebruch cusp resolution chain of `m` rational curves with `2 ≤ bᵢ`. -/
structure HirzebruchCuspChain (m : ℕ) where
  /-- Opposite self-intersection integers `bᵢ = -Eᵢ²`. -/
  selfNeg : Fin m → ℤ
  /-- Minimal-resolution admissibility `-Eᵢ² ≥ 2` on every rational chain component. -/
  two_le_selfNeg : ∀ i : Fin m, 2 ≤ selfNeg i

/-- Real intersection matrix of an admissible `HirzebruchCuspChain`. -/
def HirzebruchCuspChain.realMatrix {m : ℕ} (C : HirzebruchCuspChain m) :
    Matrix (Fin m) (Fin m) ℝ := hirzebruchChainRealMatrix C.selfNeg

/-- Real self-intersection quadratic form `c ↦ ⟨c, I_b c⟩` on `E_c = ∑ cᵢ Eᵢ`. -/
def HirzebruchCuspChain.quadForm {m : ℕ} (C : HirzebruchCuspChain m) (c : Fin m → ℝ) : ℝ :=
  dotProduct c (C.realMatrix.mulVec c)

/-- Reduced boundary divisor vector `(1, ..., 1)` representing `D = ∑ Eᵢ`. -/
def HirzebruchCuspChain.reducedDivisor {m : ℕ} (_ : HirzebruchCuspChain m) : Fin m → ℝ :=
  fun _ ↦ 1

private lemma adj_indicator_sum {n : ℕ} {u v : Fin (n + 1)} (huv : (u : ℕ) + 1 = (v : ℕ)) :
    (∑ k : Fin n, if u = k.castSucc ∧ v = k.succ then (1 : ℝ) else 0) = 1 := by
  let k₀ : Fin n := ⟨(u : ℕ), by omega⟩
  rw [Fintype.sum_eq_single k₀]
  · have hu : u = k₀.castSucc := Fin.ext (by simp [k₀])
    have hv : v = k₀.succ := Fin.ext (by simp [k₀, ← huv])
    simp [hu, hv]
  · intro k hk_ne
    simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_and]
    intro huk _
    apply hk_ne
    apply Fin.ext
    have hv : (u : ℕ) = (k : ℕ) := by simpa [Fin.val_castSucc] using congrArg Fin.val huk
    simpa [k₀] using hv.symm

private lemma hirzebruchChainRealMatrix_entry_decomp {n : ℕ} (b : Fin (n + 1) → ℤ)
    (i j : Fin (n + 1)) :
    hirzebruchChainRealMatrix b i j =
      (if i = j then -(b i : ℝ) else 0) +
        (∑ k : Fin n, if i = k.castSucc ∧ j = k.succ then (1 : ℝ) else 0) +
        (∑ k : Fin n, if i = k.succ ∧ j = k.castSucc then (1 : ℝ) else 0) := by
  simp only [hirzebruchChainRealMatrix, hirzebruchChainMatrix, Matrix.map_apply, Matrix.of_apply]
  have hdisj : ∀ (u v : Fin (n + 1)), (u : ℕ) + 1 ≠ (v : ℕ) →
      ∀ k : Fin n, ¬(u = k.castSucc ∧ v = k.succ) := by
    intro u v hne k ⟨h1, h2⟩
    apply hne
    simp [h1, h2, Fin.val_castSucc]
  by_cases hij : i = j
  · subst hij
    have h1 : ∀ k : Fin n, ¬(i = k.castSucc ∧ i = k.succ) := hdisj i i (by omega)
    have h2 : ∀ k : Fin n, ¬(i = k.succ ∧ i = k.castSucc) := fun k ⟨a, h⟩ ↦ h1 k ⟨h, a⟩
    simp [h1, h2]
  · simp only [hij, ↓reduceIte]
    by_cases hr : (i : ℕ) + 1 = (j : ℕ)
    · have hl : ∀ k : Fin n, ¬(i = k.succ ∧ j = k.castSucc) :=
        fun k ⟨a, h⟩ ↦ hdisj j i (by omega) k ⟨h, a⟩
      simp [hr, adj_indicator_sum hr, hl]
    · by_cases hl : (j : ℕ) + 1 = (i : ℕ)
      · have hs1 : ∀ k : Fin n, ¬(i = k.castSucc ∧ j = k.succ) := hdisj i j hr
        have hs2 : (∑ k : Fin n, if i = k.succ ∧ j = k.castSucc then (1 : ℝ) else 0) = 1 := by
          simpa only [and_comm] using adj_indicator_sum hl
        simp [hr, hl, hs1, hs2]
      · have hs1 : ∀ k : Fin n, ¬(i = k.castSucc ∧ j = k.succ) := hdisj i j hr
        have hs2 : ∀ k : Fin n, ¬(i = k.succ ∧ j = k.castSucc) :=
          fun k ⟨a, h⟩ ↦ hdisj j i hl k ⟨h, a⟩
        simp [hr, hl, hs1, hs2]

private lemma sum_adj_indicator_eval {n : ℕ} (c : Fin (n + 1) → ℝ)
    (f g : Fin n → Fin (n + 1)) :
    (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        c i * (∑ k : Fin n, if i = f k ∧ j = g k then (1 : ℝ) else 0) * c j) =
      ∑ k : Fin n, c (f k) * c (g k) := by
  calc
    _ = ∑ i : Fin (n + 1), ∑ k : Fin n, ∑ j : Fin (n + 1),
          if i = f k ∧ j = g k then c i * c j else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs
      · ring
      · ring
    _ = ∑ k : Fin n, ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          if i = f k ∧ j = g k then c i * c j else 0 := Finset.sum_comm
    _ = ∑ k : Fin n, c (f k) * c (g k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fintype.sum_eq_single (f k) fun _ hi ↦ by simp [hi],
        Fintype.sum_eq_single (g k) fun _ hj ↦ by simp [hj]]
      simp

/-- Explicit bilinear expansion of the Hirzebruch tridiagonal quadratic form. -/
theorem hirzebruchChain_quadratic_expansion {n : ℕ} (b : Fin (n + 1) → ℤ)
    (c : Fin (n + 1) → ℝ) :
    dotProduct c ((hirzebruchChainRealMatrix b).mulVec c) =
      -(∑ i : Fin (n + 1), (b i : ℝ) * c i ^ 2) +
        2 * ∑ k : Fin n, c k.castSucc * c k.succ := by
  simp only [dotProduct, Matrix.mulVec]
  have hadj2 :
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          c i * (∑ k : Fin n, if i = k.succ ∧ j = k.castSucc then (1 : ℝ) else 0) * c j) =
        ∑ k : Fin n, c k.castSucc * c k.succ := by
    rw [sum_adj_indicator_eval c Fin.succ Fin.castSucc]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  calc
    (∑ i : Fin (n + 1), c i * ∑ j : Fin (n + 1), hirzebruchChainRealMatrix b i j * c j) =
        (∑ i, ∑ j, c i * (if i = j then -(b i : ℝ) else 0) * c j) +
          (∑ i, ∑ j,
              c i * (∑ k : Fin n, if i = k.castSucc ∧ j = k.succ then (1 : ℝ) else 0) * c j) +
          (∑ i, ∑ j,
              c i * (∑ k : Fin n, if i = k.succ ∧ j = k.castSucc then (1 : ℝ) else 0) * c j) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hirzebruchChainRealMatrix_entry_decomp b i j]
      ring
    _ = -(∑ i : Fin (n + 1), (b i : ℝ) * c i ^ 2) +
          2 * ∑ k : Fin n, c k.castSucc * c k.succ := by
      rw [diag_indicator_quad b c, sum_adj_indicator_eval c Fin.castSucc Fin.succ, hadj2]
      ring

/-- **Hirzebruch Chain Telescoping Sum-of-Squares Identity**: for `m = n + 1 ≥ 1`,
`⟨c, I_b c⟩ = -c₀² - c_n² - ∑ (c_k - c_{k+1})² - ∑ (b_i - 2) c_i²`. -/
theorem hirzebruchChain_quadratic_telescope {n : ℕ} (b : Fin (n + 1) → ℤ)
    (c : Fin (n + 1) → ℝ) :
    dotProduct c ((hirzebruchChainRealMatrix b).mulVec c) =
      -c 0 ^ 2 - c (Fin.last n) ^ 2 -
        (∑ k : Fin n, (c k.castSucc - c k.succ) ^ 2) -
        ∑ i : Fin (n + 1), ((b i : ℝ) - 2) * c i ^ 2 := by
  rw [hirzebruchChain_quadratic_expansion]
  have hcast := Fin.sum_univ_castSucc fun i : Fin (n + 1) ↦ c i ^ 2
  have hsucc := Fin.sum_univ_succ fun i : Fin (n + 1) ↦ c i ^ 2
  have hdiff : (∑ k : Fin n, (c k.castSucc - c k.succ) ^ 2) =
      (∑ k : Fin n, c k.castSucc ^ 2) + (∑ k : Fin n, c k.succ ^ 2) -
        2 * ∑ k : Fin n, c k.castSucc * c k.succ := by
    have hsq : (∑ k : Fin n, (c k.castSucc - c k.succ) ^ 2) =
        ∑ k : Fin n, (c k.castSucc ^ 2 + c k.succ ^ 2 - 2 * (c k.castSucc * c k.succ)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hb : (∑ i : Fin (n + 1), ((b i : ℝ) - 2) * c i ^ 2) =
      (∑ i : Fin (n + 1), (b i : ℝ) * c i ^ 2) - 2 * ∑ i : Fin (n + 1), c i ^ 2 := by
    have hmul : (∑ i : Fin (n + 1), ((b i : ℝ) - 2) * c i ^ 2) =
        ∑ i : Fin (n + 1), ((b i : ℝ) * c i ^ 2 - 2 * c i ^ 2) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- **Strict Negative-Definiteness of Hirzebruch Chain Matrices**: whenever `∀ i, 2 ≤ b i`,
`⟨c, I_b c⟩ < 0` for every non-zero `c ∈ ℝ^m \ {0}`. -/
theorem hirzebruchChainMatrix_neg_def {m : ℕ} (b : Fin m → ℤ) (hb : ∀ i : Fin m, 2 ≤ b i) :
    ∀ c : Fin m → ℝ, c ≠ 0 → dotProduct c ((hirzebruchChainRealMatrix b).mulVec c) < 0 := by
  cases m with
  | zero => exact fun c hc ↦ False.elim (hc (Subsingleton.elim c 0))
  | succ n =>
    intro c hc
    rw [hirzebruchChain_quadratic_telescope]
    have hsq0 : 0 ≤ c 0 ^ 2 := sq_nonneg (c 0)
    have hsqL : 0 ≤ c (Fin.last n) ^ 2 := sq_nonneg (c (Fin.last n))
    have hdiff_nonneg : 0 ≤ ∑ k : Fin n, (c k.castSucc - c k.succ) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hb_nonneg : 0 ≤ ∑ i : Fin (n + 1), ((b i : ℝ) - 2) * c i ^ 2 := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hbi : (2 : ℝ) ≤ (b i : ℝ) := by exact_mod_cast hb i
      exact mul_nonneg (by linarith) (sq_nonneg _)
    by_contra hnot
    push Not at hnot
    have hc0 : c 0 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hdiff_zero : (∑ k : Fin n, (c k.castSucc - c k.succ) ^ 2) = 0 := by linarith
    have hstep : ∀ k : Fin n, c k.castSucc = c k.succ := by
      have hall :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (c k.castSucc - c k.succ))).mp
          hdiff_zero
      exact fun k ↦ by linarith [sq_eq_zero_iff.mp (hall k (Finset.mem_univ k))]
    have hall_zero : ∀ i : Fin (n + 1), c i = 0 :=
      Fin.induction hc0 fun k ih ↦ (hstep k).symm.trans ih
    exact hc (funext hall_zero)

/-- Every admissible `HirzebruchCuspChain` has strictly negative-definite quadratic form. -/
theorem HirzebruchCuspChain.quadForm_neg_of_ne_zero {m : ℕ} (C : HirzebruchCuspChain m)
    {c : Fin m → ℝ} (hc : c ≠ 0) : C.quadForm c < 0 :=
  hirzebruchChainMatrix_neg_def C.selfNeg C.two_le_selfNeg c hc

/-- Nondegeneracy of the Hirzebruch chain intersection matrix: `I_b c = 0 ↔ c = 0`. -/
theorem hirzebruchChainRealMatrix_mulVec_eq_zero_iff {m : ℕ} (b : Fin m → ℤ)
    (hb : ∀ i : Fin m, 2 ≤ b i) (c : Fin m → ℝ) :
    (hirzebruchChainRealMatrix b).mulVec c = 0 ↔ c = 0 := by
  refine ⟨fun hmul ↦ ?_, fun hc ↦ by rw [hc, Matrix.mulVec_zero]⟩
  by_contra hc
  have hneg := hirzebruchChainMatrix_neg_def b hb c hc
  rw [hmul, dotProduct_zero] at hneg
  exact lt_irrefl 0 hneg

/-- Reduced boundary self-intersection on a linear Hirzebruch chain: `D² = -2 - ∑ (bᵢ - 2)`. -/
theorem hirzebruchChain_reducedDivisor_selfIntersection {n : ℕ} (b : Fin (n + 1) → ℤ) :
    dotProduct (fun _ : Fin (n + 1) ↦ (1 : ℝ))
        ((hirzebruchChainRealMatrix b).mulVec (fun _ ↦ 1)) =
      -2 - ∑ i : Fin (n + 1), ((b i : ℝ) - 2) := by
  rw [hirzebruchChain_quadratic_telescope]
  simp
  norm_num

/-- Cyclic successor on `Fin (n + 1)` indexing adjacent curves on a closed cusp cycle. -/
def cuspCyclicSucc {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) :=
  if h : (i : ℕ) + 1 < n + 1 then ⟨(i : ℕ) + 1, h⟩ else 0

/-- Cyclic predecessor on `Fin (n + 1)` inverse to `cuspCyclicSucc`. -/
def cuspCyclicPred {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) :=
  if (i : ℕ) = 0 then Fin.last n else ⟨(i : ℕ) - 1, by omega⟩

/-- Cyclic shift permutation on `Fin (n + 1)`. -/
def cuspCyclicEquiv (n : ℕ) : Equiv.Perm (Fin (n + 1)) where
  toFun := cuspCyclicSucc
  invFun := cuspCyclicPred
  left_inv i := by
    apply Fin.ext
    by_cases h1 : (i : ℕ) + 1 < n + 1
    · simp [cuspCyclicSucc, cuspCyclicPred, h1]
    · have hi : (i : ℕ) = n := by omega
      simp [cuspCyclicSucc, cuspCyclicPred, Fin.last, hi]
  right_inv i := by
    apply Fin.ext
    by_cases h0 : (i : ℕ) = 0
    · simp [cuspCyclicSucc, cuspCyclicPred, h0, Fin.last]
    · have hlt : (i : ℕ) - 1 + 1 < n + 1 := by omega
      simp [cuspCyclicSucc, cuspCyclicPred, h0, hlt]
      omega

/-- Unified integer intersection matrix of a closed Hirzebruch cusp cycle of length `n + 1`
(nodal curve `-b₀ + 2` for `n = 0`, double-intersection cycle for `n = 1`, polygon for `n ≥ 2`). -/
def hirzebruchCycleMatrix {n : ℕ} (b : Fin (n + 1) → ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j ↦
    (if i = j then -b i else 0) +
      (if cuspCyclicSucc i = j then 1 else 0) + (if cuspCyclicSucc j = i then 1 else 0)

/-- Real-valued closed Hirzebruch cusp cycle intersection matrix. -/
def hirzebruchCycleRealMatrix {n : ℕ} (b : Fin (n + 1) → ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := (hirzebruchCycleMatrix b).map Int.cast

/-- Admissible closed Hirzebruch cusp resolution cycle (`2 ≤ bᵢ` and `∃ i₀, 3 ≤ b_{i₀}`). -/
structure HirzebruchCuspCycle (n : ℕ) where
  /-- Opposite self-intersection weights `bᵢ` from the periodic minus-continued fraction. -/
  selfNeg : Fin (n + 1) → ℤ
  /-- Minimal-resolution bound `2 ≤ bᵢ` for all cyclic components. -/
  two_le_selfNeg : ∀ i : Fin (n + 1), 2 ≤ selfNeg i
  /-- Hyperbolic cusp condition: at least one cyclic weight satisfies `3 ≤ b_{i₀}`. -/
  exists_three_le : ∃ i₀ : Fin (n + 1), 3 ≤ selfNeg i₀

/-- **Closed Hirzebruch Cycle Telescoping Identity**:
`⟨c, C_b c⟩ = -∑ (cᵢ - c_{succ(i)})² - ∑ (bᵢ - 2) cᵢ²`. -/
theorem hirzebruchCycle_quadratic_telescope {n : ℕ} (b : Fin (n + 1) → ℤ)
    (c : Fin (n + 1) → ℝ) :
    dotProduct c ((hirzebruchCycleRealMatrix b).mulVec c) =
      -(∑ i : Fin (n + 1), (c i - c (cuspCyclicSucc i)) ^ 2) -
        ∑ i : Fin (n + 1), ((b i : ℝ) - 2) * c i ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, hirzebruchCycleRealMatrix, hirzebruchCycleMatrix,
    Matrix.map_apply, Matrix.of_apply, Int.cast_add, Int.cast_ite, Int.cast_neg, Int.cast_zero,
    Int.cast_one]
  have hadj1 : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      c i * (if cuspCyclicSucc i = j then (1 : ℝ) else 0) * c j) =
        ∑ i : Fin (n + 1), c i * c (cuspCyclicSucc i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Fintype.sum_eq_single (cuspCyclicSucc i) fun _ hj ↦ by simp [Ne.symm hj]]
      simp
  have hadj2 : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      c i * (if cuspCyclicSucc j = i then (1 : ℝ) else 0) * c j) =
        ∑ j : Fin (n + 1), c j * c (cuspCyclicSucc j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_eq_single (cuspCyclicSucc j) fun _ hi ↦ by simp [Ne.symm hi]]
    simp [mul_comm]
  have hexp :
      (∑ i : Fin (n + 1), c i * ∑ j : Fin (n + 1),
          ((if i = j then -(b i : ℝ) else 0) + (if cuspCyclicSucc i = j then (1 : ℝ) else 0) +
            (if cuspCyclicSucc j = i then (1 : ℝ) else 0)) * c j) =
        -(∑ i : Fin (n + 1), (b i : ℝ) * c i ^ 2) +
          2 * ∑ i : Fin (n + 1), c i * c (cuspCyclicSucc i) := by
    trans ((∑ i, ∑ j, c i * (if i = j then -(b i : ℝ) else 0) * c j) +
        (∑ i, ∑ j, c i * (if cuspCyclicSucc i = j then (1 : ℝ) else 0) * c j) +
        (∑ i, ∑ j, c i * (if cuspCyclicSucc j = i then (1 : ℝ) else 0) * c j))
    · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [diag_indicator_quad b c, hadj1, hadj2]
      ring
  have hperm := Equiv.sum_comp (cuspCyclicEquiv n) fun x ↦ c x ^ 2
  have hsq : (∑ i : Fin (n + 1), (c i - c (cuspCyclicSucc i)) ^ 2) =
      2 * (∑ i : Fin (n + 1), c i ^ 2) - 2 * ∑ i : Fin (n + 1), c i * c (cuspCyclicSucc i) := by
    have hterm : (∑ i : Fin (n + 1), (c i - c (cuspCyclicSucc i)) ^ 2) =
        ∑ i : Fin (n + 1),
          (c i ^ 2 + c (cuspCyclicSucc i) ^ 2 - 2 * (c i * c (cuspCyclicSucc i))) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    change (∑ i : Fin (n + 1), c i ^ 2) + (∑ i : Fin (n + 1), c (cuspCyclicEquiv n i) ^ 2) -
        2 * ∑ i : Fin (n + 1), c i * c (cuspCyclicSucc i) = _
    linarith
  have hb_exp : (∑ i : Fin (n + 1), ((b i : ℝ) - 2) * c i ^ 2) =
      (∑ i : Fin (n + 1), (b i : ℝ) * c i ^ 2) - 2 * ∑ i : Fin (n + 1), c i ^ 2 := by
    have hterm : (∑ i : Fin (n + 1), ((b i : ℝ) - 2) * c i ^ 2) =
        ∑ i : Fin (n + 1), ((b i : ℝ) * c i ^ 2 - 2 * c i ^ 2) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

private lemma const_of_cuspCyclicSucc_eq {n : ℕ} {c : Fin (n + 1) → ℝ}
    (hstep : ∀ i : Fin (n + 1), c i = c (cuspCyclicSucc i)) (i : Fin (n + 1)) : c i = c 0 := by
  have hnat : ∀ k : ℕ, (hk : k < n + 1) → c ⟨k, hk⟩ = c 0 := by
    intro k
    induction k with
    | zero => exact fun _ ↦ rfl
    | succ m ih =>
      intro hm
      have hm_lt : m < n + 1 := by omega
      have hsucc : cuspCyclicSucc (⟨m, hm_lt⟩ : Fin (n + 1)) = ⟨m + 1, hm⟩ := by
        simp [cuspCyclicSucc, hm]
      rw [← hsucc, ← hstep ⟨m, hm_lt⟩, ih hm_lt]
  exact hnat (i : ℕ) i.isLt

/-- **Strict Negative-Definiteness of Closed Hirzebruch Cusp Cycles**: when `2 ≤ bᵢ` for all `i`
and `3 ≤ b_{i₀}` for some `i₀`, `⟨c, C_b c⟩ < 0` for every `c ∈ ℝ^{n+1} \ {0}`. -/
theorem hirzebruchCycleMatrix_neg_def {n : ℕ} (b : Fin (n + 1) → ℤ)
    (hb : ∀ i : Fin (n + 1), 2 ≤ b i) (hb3 : ∃ i₀ : Fin (n + 1), 3 ≤ b i₀) :
    ∀ c : Fin (n + 1) → ℝ, c ≠ 0 →
      dotProduct c ((hirzebruchCycleRealMatrix b).mulVec c) < 0 := by
  rcases hb3 with ⟨i₀, hi₀⟩
  intro c hc
  rw [hirzebruchCycle_quadratic_telescope]
  have hdiff_nonneg : 0 ≤ ∑ i : Fin (n + 1), (c i - c (cuspCyclicSucc i)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb_term_nonneg : ∀ i : Fin (n + 1), 0 ≤ ((b i : ℝ) - 2) * c i ^ 2 := fun i ↦ by
    have hbi : (2 : ℝ) ≤ (b i : ℝ) := by exact_mod_cast hb i
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hb_nonneg : 0 ≤ ∑ i : Fin (n + 1), ((b i : ℝ) - 2) * c i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ hb_term_nonneg i
  by_contra hnot
  push Not at hnot
  have hdiff_zero : (∑ i : Fin (n + 1), (c i - c (cuspCyclicSucc i)) ^ 2) = 0 := by linarith
  have hb_zero : (∑ i : Fin (n + 1), ((b i : ℝ) - 2) * c i ^ 2) = 0 := by linarith
  have hstep : ∀ i : Fin (n + 1), c i = c (cuspCyclicSucc i) := by
    have hall :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ ↦ sq_nonneg (c i - c (cuspCyclicSucc i)))).mp hdiff_zero
    exact fun i ↦ by linarith [sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))]
  have hterm_zero : ((b i₀ : ℝ) - 2) * c i₀ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hb_term_nonneg i).mp hb_zero i₀
      (Finset.mem_univ i₀)
  have hbi₀ : (3 : ℝ) ≤ (b i₀ : ℝ) := by exact_mod_cast hi₀
  have hci₀ : c i₀ = 0 := by
    rcases mul_eq_zero.mp hterm_zero with h1 | h2
    · linarith
    · exact sq_eq_zero_iff.mp h2
  have hc0 : c 0 = 0 := (const_of_cuspCyclicSucc_eq hstep i₀).symm.trans hci₀
  have hall_zero : ∀ i : Fin (n + 1), c i = 0 :=
    fun i ↦ (const_of_cuspCyclicSucc_eq hstep i).trans hc0
  exact hc (funext hall_zero)

/-- **Sharpness of `∃ i₀, 3 ≤ b i₀` on Closed Cycles**: if `bᵢ = 2` for every `i`, `(1, ..., 1)`
has zero self-intersection. -/
theorem hirzebruchCycleMatrix_const_zero_of_all_two {n : ℕ} (b : Fin (n + 1) → ℤ)
    (hb : ∀ i : Fin (n + 1), b i = 2) :
    dotProduct (fun _ : Fin (n + 1) ↦ (1 : ℝ))
        ((hirzebruchCycleRealMatrix b).mulVec (fun _ ↦ 1)) = 0 := by
  rw [hirzebruchCycle_quadratic_telescope]
  simp [hb]

/-- **Van der Geer's Cusp Cycle Self-Intersection Formula**: `D² = -∑ (bᵢ - 2)`. -/
theorem hirzebruchCycle_reducedDivisor_selfIntersection {n : ℕ} (b : Fin (n + 1) → ℤ) :
    dotProduct (fun _ : Fin (n + 1) ↦ (1 : ℝ))
        ((hirzebruchCycleRealMatrix b).mulVec (fun _ ↦ 1)) =
      -(∑ i : Fin (n + 1), ((b i : ℝ) - 2)) := by
  rw [hirzebruchCycle_quadratic_telescope]
  simp

/-! ### 2. Pre-Log-Log Petersson Potentials, Baily--Borel Pullbacks, and Mumford Proportionality -/

/-- Unimodular `2`-dimensional totally positive cone generated by `(α₁, α₂)` and `(β₁, β₂)`. -/
structure ToroidalCuspCone where
  /-- First embedding component of the first ray generator. -/
  α₁ : ℝ
  /-- Second embedding component of the first ray generator. -/
  α₂ : ℝ
  /-- First embedding component of the second ray generator. -/
  β₁ : ℝ
  /-- Second embedding component of the second ray generator. -/
  β₂ : ℝ
  /-- Total positivity of `α₁`. -/
  α₁_pos : 0 < α₁
  /-- Total positivity of `α₂`. -/
  α₂_pos : 0 < α₂
  /-- Total positivity of `β₁`. -/
  β₁_pos : 0 < β₁
  /-- Total positivity of `β₂`. -/
  β₂_pos : 0 < β₂
  /-- Unimodularity `(α₁ β₂ - α₂ β₁)² = 1`. -/
  unimodular_det : (α₁ * β₂ - α₂ * β₁) ^ 2 = 1

/-- First upper-half-plane imaginary coordinate `y₁ = (α₁ log(1/r₁) + β₁ log(1/r₂)) / (2π)`. -/
noncomputable def toroidalImaginaryFirst (σ : ToroidalCuspCone) (r₁ r₂ : ℝ) : ℝ :=
  (σ.α₁ * Real.log (1 / r₁) + σ.β₁ * Real.log (1 / r₂)) / (2 * Real.pi)

/-- Second upper-half-plane imaginary coordinate `y₂ = (α₂ log(1/r₁) + β₂ log(1/r₂)) / (2π)`. -/
noncomputable def toroidalImaginarySecond (σ : ToroidalCuspCone) (r₁ r₂ : ℝ) : ℝ :=
  (σ.α₂ * Real.log (1 / r₁) + σ.β₂ * Real.log (1 / r₂)) / (2 * Real.pi)

/-- Logarithmic Kähler potential `-k log(16 π² y₁ y₂)` of the weight-`(k, k)` Petersson metric. -/
noncomputable def peterssonLogPotential (k : ℤ) (y₁ y₂ : ℝ) : ℝ :=
  -(k : ℝ) * Real.log (16 * Real.pi ^ 2 * y₁ * y₂)

/-- Exact toroidal coordinate identity expressing `16 π² y₁ y₂` as a product of positive logs. -/
theorem sixteen_pi_sq_mul_toroidalImaginary_eq (σ : ToroidalCuspCone) (r₁ r₂ : ℝ) :
    16 * Real.pi ^ 2 * toroidalImaginaryFirst σ r₁ r₂ * toroidalImaginarySecond σ r₁ r₂ =
      4 * (σ.α₁ * Real.log (1 / r₁) + σ.β₁ * Real.log (1 / r₂)) *
        (σ.α₂ * Real.log (1 / r₁) + σ.β₂ * Real.log (1 / r₂)) := by
  simp only [toroidalImaginaryFirst, toroidalImaginarySecond]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Positivity of `16 π² y₁ y₂` on the punctured toroidal bidisk `0 < r₁ < 1`, `0 < r₂ < 1`. -/
theorem sixteen_pi_sq_mul_toroidalImaginary_pos (σ : ToroidalCuspCone) {r₁ r₂ : ℝ}
    (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) :
    0 < 16 * Real.pi ^ 2 * toroidalImaginaryFirst σ r₁ r₂ *
        toroidalImaginarySecond σ r₁ r₂ := by
  rw [sixteen_pi_sq_mul_toroidalImaginary_eq]
  have hl1 : 0 < Real.log (1 / r₁) := Real.log_pos (one_lt_one_div hr₁0 hr₁1)
  have hl2 : 0 < Real.log (1 / r₂) := Real.log_pos (one_lt_one_div hr₂0 hr₂1)
  have hf1 : 0 < σ.α₁ * Real.log (1 / r₁) + σ.β₁ * Real.log (1 / r₂) :=
    add_pos (mul_pos σ.α₁_pos hl1) (mul_pos σ.β₁_pos hl2)
  have hf2 : 0 < σ.α₂ * Real.log (1 / r₁) + σ.β₂ * Real.log (1 / r₂) :=
    add_pos (mul_pos σ.α₂_pos hl1) (mul_pos σ.β₂_pos hl2)
  positivity

/-- **Analytic Zero-Lelong-Slope Theorem for Pre-Log-Log Petersson Potentials**: as
`t = log(1/|q₁|) → +∞` at fixed `u₂ = log(1/|q₂|) > 0`, the Lelong quotient tends to `0`. -/
theorem peterssonLogPotential_lelongSlope_tendsto_zero (σ : ToroidalCuspCone) (k : ℤ)
    {u₂ : ℝ} (hu₂ : 0 < u₂) :
    Tendsto
      (fun t : ℝ ↦
        (-(k : ℝ) * Real.log (4 * (σ.α₁ * t + σ.β₁ * u₂) * (σ.α₂ * t + σ.β₂ * u₂))) / t)
      atTop (nhds 0) := by
  let A : ℝ := 4 * σ.α₁ * σ.α₂
  let B : ℝ := 4 * (σ.α₁ + σ.β₁ * u₂) * (σ.α₂ + σ.β₂ * u₂)
  have hA_pos : 0 < A := mul_pos (mul_pos (by norm_num) σ.α₁_pos) σ.α₂_pos
  have hB_pos : 0 < B :=
    mul_pos (mul_pos (by norm_num) (add_pos σ.α₁_pos (mul_pos σ.β₁_pos hu₂)))
      (add_pos σ.α₂_pos (mul_pos σ.β₂_pos hu₂))
  have hlog_div : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlim (C : ℝ) :
      Tendsto (fun t : ℝ ↦ Real.log C / t + 2 * (Real.log t / t)) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).add (hlog_div.const_mul 2)
  have hsplit (C t : ℝ) :
      (Real.log C + ↑(2 : ℕ) * Real.log t) / t = Real.log C / t + 2 * (Real.log t / t) := by
    push_cast
    ring
  have hcore :
      Tendsto
        (fun t : ℝ ↦ Real.log (4 * (σ.α₁ * t + σ.β₁ * u₂) * (σ.α₂ * t + σ.β₂ * u₂)) / t)
        atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim A) (hlim B) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := by linarith
      have hf1 : σ.α₁ * t ≤ σ.α₁ * t + σ.β₁ * u₂ := by linarith [mul_pos σ.β₁_pos hu₂]
      have hf2 : σ.α₂ * t ≤ σ.α₂ * t + σ.β₂ * u₂ := by linarith [mul_pos σ.β₂_pos hu₂]
      have hmul := mul_le_mul hf1 hf2 (mul_nonneg σ.α₂_pos.le ht_pos.le)
        (le_trans (mul_nonneg σ.α₁_pos.le ht_pos.le) hf1)
      have hAle : A * t ^ 2 ≤ 4 * (σ.α₁ * t + σ.β₁ * u₂) * (σ.α₂ * t + σ.β₂ * u₂) := by
        dsimp [A]
        nlinarith
      have hlog_le := Real.log_le_log (mul_pos hA_pos (sq_pos_of_pos ht_pos)) hAle
      rw [Real.log_mul hA_pos.ne' (sq_pos_of_pos ht_pos).ne', Real.log_pow] at hlog_le
      linarith [div_le_div_of_nonneg_right hlog_le ht_pos.le, hsplit A t]
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := by linarith
      have hf1_pos : 0 < σ.α₁ * t + σ.β₁ * u₂ :=
        add_pos (mul_pos σ.α₁_pos ht_pos) (mul_pos σ.β₁_pos hu₂)
      have hf2_pos : 0 < σ.α₂ * t + σ.β₂ * u₂ :=
        add_pos (mul_pos σ.α₂_pos ht_pos) (mul_pos σ.β₂_pos hu₂)
      have hf1_le : σ.α₁ * t + σ.β₁ * u₂ ≤ (σ.α₁ + σ.β₁ * u₂) * t := by
        nlinarith [mul_pos σ.β₁_pos hu₂]
      have hf2_le : σ.α₂ * t + σ.β₂ * u₂ ≤ (σ.α₂ + σ.β₂ * u₂) * t := by
        nlinarith [mul_pos σ.β₂_pos hu₂]
      have hmul := mul_le_mul hf1_le hf2_le hf2_pos.le (le_trans hf1_pos.le hf1_le)
      have hBle : 4 * (σ.α₁ * t + σ.β₁ * u₂) * (σ.α₂ * t + σ.β₂ * u₂) ≤ B * t ^ 2 := by
        dsimp [B]
        nlinarith
      have hlog_le := Real.log_le_log (by positivity) hBle
      rw [Real.log_mul hB_pos.ne' (sq_pos_of_pos ht_pos).ne', Real.log_pow] at hlog_le
      linarith [div_le_div_of_nonneg_right hlog_le ht_pos.le, hsplit B t]
  have hmul := hcore.const_mul (-(k : ℝ))
  simp only [mul_zero] at hmul
  exact hmul.congr fun _ ↦ by ring

/-- Twisting the Petersson pre-log-log potential by `c₁ · t` produces asymptotic Lelong slope
`c₁` as `t = log(1/|q₁|) → +∞`. -/
theorem twistedPeterssonPotential_lelongSlope_tendsto (σ : ToroidalCuspCone) (k : ℤ) (c₁ : ℝ)
    {u₂ : ℝ} (hu₂ : 0 < u₂) :
    Tendsto
      (fun t : ℝ ↦
        ((-(k : ℝ) * Real.log (4 * (σ.α₁ * t + σ.β₁ * u₂) * (σ.α₂ * t + σ.β₂ * u₂))) +
          c₁ * t) / t)
      atTop (nhds c₁) := by
  have hsum := (peterssonLogPotential_lelongSlope_tendsto_zero σ k hu₂).add
    (tendsto_const_nhds (x := c₁))
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have ht_ne : t ≠ 0 := ht.ne'
  field_simp [ht_ne]

/-- Local Baily--Borel cusp trivialization lemma: if `N · deg_{Eᵢ}(L) = 0` for `N ≥ 1`, then
`deg_{Eᵢ}(L) = 0` for every cusp curve `Eᵢ`. -/
theorem degree_eq_zero_of_cusp_torsion_trivialization {m N : ℕ} (hN : 0 < N)
    (degE : Fin m → ℤ) (htriv : ∀ i : Fin m, (N : ℤ) * degE i = 0) (i : Fin m) :
    degE i = 0 := by
  have hN_ne : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  exact (mul_eq_zero.mp (htriv i)).resolve_left hN_ne

/-- Symmetric bilinear intersection pairing on the resolved modular + cusp lattice
`ℝ × (Fin m → ℝ)` of `π : X̄_Σ → X^BB` (`χ_orb(X) = 4 ν`). -/
def resolvedIntersectionPairing {m : ℕ} (ν : ℚ) (b : Fin m → ℤ)
    (x y : ℝ × (Fin m → ℝ)) : ℝ :=
  2 * (ν : ℝ) * x.1 * y.1 + dotProduct x.2 ((hirzebruchChainRealMatrix b).mulVec y.2)

@[scoped simp]
lemma resolvedIntersectionPairing_pure_left {m : ℕ} (ν : ℚ) (b : Fin m → ℤ) (w : ℝ)
    (c : Fin m → ℝ) : resolvedIntersectionPairing ν b (w, 0) (0, c) = 0 := by
  simp [resolvedIntersectionPairing]

@[scoped simp]
lemma resolvedIntersectionPairing_pure_right {m : ℕ} (ν : ℚ) (b : Fin m → ℤ) (w : ℝ)
    (c : Fin m → ℝ) : resolvedIntersectionPairing ν b (0, c) (w, 0) = 0 := by
  simp [resolvedIntersectionPairing]

/-- Symmetry of the resolved Baily--Borel + Hirzebruch cusp intersection pairing. -/
theorem resolvedIntersectionPairing_symm {m : ℕ} (ν : ℚ) (b : Fin m → ℤ)
    (x y : ℝ × (Fin m → ℝ)) :
    resolvedIntersectionPairing ν b x y = resolvedIntersectionPairing ν b y x := by
  simp only [resolvedIntersectionPairing]
  linarith [symm_dotProduct_mulVec (hirzebruchChainRealMatrix_isSymm b) x.2 y.2]

/-- **Hodge-Index Signature `(1, m)` on the Resolved Modular + Cusp Lattice**. -/
theorem resolvedIntersectionPairing_hodge_signature {m : ℕ} {ν : ℚ} (hν : 0 < ν)
    (b : Fin m → ℤ) (hb : ∀ i : Fin m, 2 ≤ b i) :
    (∀ w : ℝ, w ≠ 0 → 0 < resolvedIntersectionPairing ν b (w, 0) (w, 0)) ∧
      (∀ w : ℝ, ∀ c : Fin m → ℝ, resolvedIntersectionPairing ν b (w, 0) (0, c) = 0) ∧
      (∀ c : Fin m → ℝ, c ≠ 0 → resolvedIntersectionPairing ν b (0, c) (0, c) < 0) := by
  refine ⟨fun w hw ↦ ?_, fun _ _ ↦ by simp [resolvedIntersectionPairing], fun c hc ↦ ?_⟩
  · simp only [resolvedIntersectionPairing, zero_dotProduct, add_zero]
    have hνr : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν
    nlinarith [mul_self_pos.mpr hw]
  · simp only [resolvedIntersectionPairing]
    linarith [hirzebruchChainMatrix_neg_def b hb c hc]

/-- Parallel weight-`(k, k)` Petersson-metrized automorphic line bundle `π* 𝓜̄_k` on a
toroidally resolved Hilbert modular surface `π : X̄_Σ → X^BB` with boundary twist `∑ cᵢ Eᵢ`. -/
structure BailyBorelPullbackSheaf (m : ℕ) where
  /-- Admissible Hirzebruch cusp resolution chain on the toroidal boundary. -/
  cuspChain : HirzebruchCuspChain m
  /-- Normalized Hodge product volume `ν(X) = ∫_{X(ℂ)} η₁ ∧ η₂ > 0` (`χ_orb(X) = 4 ν(X)`). -/
  hodgeVolume : ℚ
  /-- Positivity of the hyperbolic Hodge volume. -/
  hodgeVolume_pos : 0 < hodgeVolume
  /-- Arithmetic Burgos--Kramer--Kuhn cubic self-intersection height `h_BB(𝓜̄₁)` of weight `1`. -/
  unitArithmeticHeight : ℝ
  /-- Parallel automorphic weight `k ∈ ℤ` (`k = 2` corresponds to `ω_{X̄_Σ}(D)`). -/
  weight : ℤ
  /-- Real boundary divisor twist coefficients `c : Fin m → ℝ` (`0` for untwisted `π* 𝓜̄_k`). -/
  boundaryTwist : Fin m → ℝ

/-- Untwisted Baily--Borel pullback `π* 𝓜̄_k` with pre-log-log Petersson metric (`c = 0`). -/
def BailyBorelPullbackSheaf.purePullback {m : ℕ} (C : HirzebruchCuspChain m) (ν : ℚ)
    (hν : 0 < ν) (hBB : ℝ) (k : ℤ) : BailyBorelPullbackSheaf m := ⟨C, ν, hν, hBB, k, 0⟩

/-- Twists a `BailyBorelPullbackSheaf` by an additional boundary divisor `E_c = ∑ cᵢ Eᵢ`. -/
def BailyBorelPullbackSheaf.twistByBoundary {m : ℕ} (L : BailyBorelPullbackSheaf m)
    (c : Fin m → ℝ) : BailyBorelPullbackSheaf m := { L with boundaryTwist := L.boundaryTwist + c }

/-- Gauss--Bonnet--Euler orbifold volume `χ_orb(X) = 4 ν(X)` (`= 2 ζ_F(-1)` for `PSL₂(𝓞_F)`). -/
def BailyBorelPullbackSheaf.eulerVolume {m : ℕ} (L : BailyBorelPullbackSheaf m) : ℚ :=
  4 * L.hodgeVolume

/-- Underlying resolved divisor class `(k, c) ∈ ℝ × (Fin m → ℝ)` of `L`. -/
def BailyBorelPullbackSheaf.divisorClass {m : ℕ} (L : BailyBorelPullbackSheaf m) :
    ℝ × (Fin m → ℝ) := ((L.weight : ℝ), L.boundaryTwist)

/-- Geometric self-intersection `(π* c₁(𝓜_k) + E_c)²` on `X̄_Σ`. -/
def BailyBorelPullbackSheaf.geometricSelfIntersection {m : ℕ}
    (L : BailyBorelPullbackSheaf m) : ℝ :=
  resolvedIntersectionPairing L.hodgeVolume L.cuspChain.selfNeg L.divisorClass L.divisorClass

/-- Intersection degree `(π* c₁(𝓜_k) + E_c) · Eᵢ` along the `i`-th cusp resolution curve. -/
def BailyBorelPullbackSheaf.cuspCurveDegree {m : ℕ} (L : BailyBorelPullbackSheaf m)
    (i : Fin m) : ℝ :=
  resolvedIntersectionPairing L.hodgeVolume L.cuspChain.selfNeg L.divisorClass (0, cuspCurveBasis i)

/-- Total squared Lelong defect `∑ cᵢ²` along the toroidal boundary divisor `D = ∑ Eᵢ`. -/
def BailyBorelPullbackSheaf.lelongDefectNormSq {m : ℕ} (L : BailyBorelPullbackSheaf m) : ℝ :=
  ∑ i : Fin m, L.boundaryTwist i ^ 2

@[scoped simp]
lemma purePullback_boundaryTwist {m : ℕ} (C : HirzebruchCuspChain m) (ν : ℚ) (hν : 0 < ν)
    (hBB : ℝ) (k : ℤ) :
    (BailyBorelPullbackSheaf.purePullback C ν hν hBB k).boundaryTwist = 0 := rfl

/-- **Geometric and Arithmetic Cusp-Curve Orthogonality**: `deg_{Eᵢ}(π* 𝓜_k) = 0` for every
`Eᵢ`, and the boundary Lelong defect vanishes identically. -/
theorem purePullback_cuspCurve_degree_zero {m : ℕ} (C : HirzebruchCuspChain m) (ν : ℚ)
    (hν : 0 < ν) (hBB : ℝ) (k : ℤ) :
    (∀ i : Fin m,
        (BailyBorelPullbackSheaf.purePullback C ν hν hBB k).cuspCurveDegree i = 0) ∧
      (BailyBorelPullbackSheaf.purePullback C ν hν hBB k).lelongDefectNormSq = 0 := by
  refine ⟨fun _ ↦ ?_, ?_⟩
  · simp [BailyBorelPullbackSheaf.cuspCurveDegree, BailyBorelPullbackSheaf.purePullback,
      BailyBorelPullbackSheaf.divisorClass, resolvedIntersectionPairing]
  · simp [BailyBorelPullbackSheaf.lelongDefectNormSq, BailyBorelPullbackSheaf.purePullback]

/-- **Mumford's Volume Proportionality Formula on Hilbert Modular Surfaces**:
`vol_ℂ(π* 𝓜̄_k) = 2 k² ν(X) = (1/2) k² χ_orb(X)`. -/
theorem mumford_hilbert_volume_proportionality {m : ℕ} (C : HirzebruchCuspChain m) (ν : ℚ)
    (hν : 0 < ν) (hBB : ℝ) (k : ℤ) :
    let L := BailyBorelPullbackSheaf.purePullback C ν hν hBB k
    L.geometricSelfIntersection = 2 * (k : ℝ) ^ 2 * (ν : ℝ) ∧
      L.geometricSelfIntersection = ((k : ℝ) ^ 2 / 2) * (L.eulerVolume : ℝ) := by
  dsimp [BailyBorelPullbackSheaf.purePullback,
    BailyBorelPullbackSheaf.geometricSelfIntersection, BailyBorelPullbackSheaf.divisorClass,
    BailyBorelPullbackSheaf.eulerVolume, resolvedIntersectionPairing]
  simp only [Matrix.mulVec_zero, dotProduct_zero, add_zero, Rat.cast_mul, Rat.cast_ofNat]
  exact ⟨by ring, by ring⟩

/-- Quadratic scaling of the Baily--Borel Petersson volume in the parallel weight `k`. -/
theorem mumford_volume_weight_quadratic {m : ℕ} (C : HirzebruchCuspChain m) (ν : ℚ)
    (hν : 0 < ν) (hBB : ℝ) (r k : ℤ) :
    (BailyBorelPullbackSheaf.purePullback C ν hν hBB (r * k)).geometricSelfIntersection =
      (r : ℝ) ^ 2 *
        (BailyBorelPullbackSheaf.purePullback C ν hν hBB k).geometricSelfIntersection := by
  rw [(mumford_hilbert_volume_proportionality C ν hν hBB (r * k)).1,
    (mumford_hilbert_volume_proportionality C ν hν hBB k).1]
  push_cast
  ring

/-- Linear scaling of the Baily--Borel Petersson volume in finite level index `d ≥ 1`. -/
theorem mumford_volume_level_index_linear {m : ℕ} (C : HirzebruchCuspChain m) (ν : ℚ)
    (hν : 0 < ν) {d : ℕ} (hd : 0 < d) (hBB : ℝ) (k : ℤ) :
    let hdν : 0 < (d : ℚ) * ν := mul_pos (by exact_mod_cast hd) hν
    (BailyBorelPullbackSheaf.purePullback C ((d : ℚ) * ν) hdν ((d : ℝ) * hBB)
        k).geometricSelfIntersection =
      (d : ℝ) *
        (BailyBorelPullbackSheaf.purePullback C ν hν hBB k).geometricSelfIntersection := by
  intro hdν
  rw [(mumford_hilbert_volume_proportionality C ((d : ℚ) * ν) hdν ((d : ℝ) * hBB) k).1,
    (mumford_hilbert_volume_proportionality C ν hν hBB k).1]
  push_cast
  ring

/-- Higher-dimensional toroidal Shimura volume (`k^d`) and BKK height (`k^(d+1)`) scaling. -/
theorem shimura_toroidal_volume_and_height_scaling (d : ℕ) (vol₁ hBB₁ : ℝ) (r k : ℤ) :
    ((r * k : ℤ) : ℝ) ^ d * vol₁ = (r : ℝ) ^ d * ((k : ℝ) ^ d * vol₁) ∧
      ((r * k : ℤ) : ℝ) ^ (d + 1) * hBB₁ =
        (r : ℝ) ^ (d + 1) * ((k : ℝ) ^ (d + 1) * hBB₁) := by
  push_cast
  exact ⟨by ring, by ring⟩

/-! ### 3. Toroidal Fan Subdivision Invariance vs Canonical / Log-Canonical Discrepancy -/

/-- Unimodular toroidal fan refinement morphism `ρ : X̄_{Σ'} → X̄_Σ` in dimension `d`. -/
structure ToroidalRefinementMorphism (d m m' : ℕ) where
  /-- Boundary intersection matrix on `X̄_Σ`. -/
  sourceMatrix : Matrix (Fin m) (Fin m) ℝ
  /-- Boundary intersection matrix on `X̄_{Σ'}`. -/
  targetMatrix : Matrix (Fin m') (Fin m') ℝ
  /-- Linear total-transform pullback `ρ*` on boundary divisor vectors. -/
  pullbackBoundary : (Fin m → ℝ) →ₗ[ℝ] (Fin m' → ℝ)
  /-- Pullback preserves pairwise boundary intersection pairings. -/
  pullback_isometry : ∀ c₁ c₂ : Fin m → ℝ,
    dotProduct (pullbackBoundary c₁) (targetMatrix.mulVec (pullbackBoundary c₂)) =
      dotProduct c₁ (sourceMatrix.mulVec c₂)
  /-- Exceptional boundary divisor vector `E_exc` introduced by the fan refinement. -/
  exceptionalDivisor : Fin m' → ℝ
  /-- Projection formula orthogonality `(ρ* c) · E_exc = 0` for every boundary divisor `c`. -/
  pullback_orthog_exceptional : ∀ c : Fin m → ℝ,
    dotProduct (pullbackBoundary c) (targetMatrix.mulVec exceptionalDivisor) = 0

/-- Composition of unimodular toroidal fan refinements `Σ'' → Σ' → Σ`. -/
def ToroidalRefinementMorphism.comp {d m m' m'' : ℕ}
    (ρ₂ : ToroidalRefinementMorphism d m' m'') (ρ₁ : ToroidalRefinementMorphism d m m')
    (hcompat : ρ₂.sourceMatrix = ρ₁.targetMatrix) : ToroidalRefinementMorphism d m m'' where
  sourceMatrix := ρ₁.sourceMatrix
  targetMatrix := ρ₂.targetMatrix
  pullbackBoundary := ρ₂.pullbackBoundary.comp ρ₁.pullbackBoundary
  pullback_isometry c₁ c₂ := by
    simp only [LinearMap.comp_apply]
    rw [ρ₂.pullback_isometry, hcompat, ρ₁.pullback_isometry]
  exceptionalDivisor := ρ₂.exceptionalDivisor
  pullback_orthog_exceptional c := ρ₂.pullback_orthog_exceptional (ρ₁.pullbackBoundary c)

/-- Geometric top self-intersection `(π* c₁(𝓜_k) + E_c)^d` with boundary matrix `M`. -/
def toroidalTopGeometricDegree {d m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (vol₁ : ℝ) (k : ℤ) (c : Fin m → ℝ) : ℝ :=
  (k : ℝ) ^ d * vol₁ + dotProduct c (M.mulVec c)

/-- Arithmetic Burgos--Kramer--Kuhn top height `deĝ(ĉ₁(π* 𝓜̄_k + E_c)^{d+1})`. -/
def toroidalTopArithmeticHeight {d m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hBB₁ : ℝ) (k : ℤ) (c : Fin m → ℝ) : ℝ :=
  (k : ℝ) ^ (d + 1) * hBB₁ + dotProduct c (M.mulVec c)

@[scoped simp]
lemma toroidalTopGeometricDegree_pure {d m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (vol₁ : ℝ) (k : ℤ) :
    toroidalTopGeometricDegree (d := d) M vol₁ k 0 = (k : ℝ) ^ d * vol₁ := by
  simp [toroidalTopGeometricDegree]

@[scoped simp]
lemma toroidalTopArithmeticHeight_pure {d m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hBB₁ : ℝ) (k : ℤ) :
    toroidalTopArithmeticHeight (d := d) M hBB₁ k 0 = (k : ℝ) ^ (d + 1) * hBB₁ := by
  simp [toroidalTopArithmeticHeight]

/-- **Toroidal Fan Subdivision Invariance of Geometric Top Chern Numbers**. -/
theorem toroidal_fan_refinement_volume_invariant {d m m' : ℕ}
    (ρ : ToroidalRefinementMorphism d m m') (vol₁ : ℝ) (k : ℤ) (c : Fin m → ℝ) :
    toroidalTopGeometricDegree (d := d) ρ.targetMatrix vol₁ k (ρ.pullbackBoundary c) =
      toroidalTopGeometricDegree (d := d) ρ.sourceMatrix vol₁ k c ∧
      toroidalTopGeometricDegree (d := d) ρ.targetMatrix vol₁ k (ρ.pullbackBoundary 0) =
        (k : ℝ) ^ d * vol₁ :=
  ⟨by simp [toroidalTopGeometricDegree, ρ.pullback_isometry], by simp⟩

/-- **Toroidal Fan Subdivision Invariance of Arithmetic Burgos--Kramer--Kuhn Heights**. -/
theorem toroidal_fan_refinement_height_invariant {d m m' : ℕ}
    (ρ : ToroidalRefinementMorphism d m m') (hBB₁ : ℝ) (k : ℤ) (c : Fin m → ℝ) :
    toroidalTopArithmeticHeight (d := d) ρ.targetMatrix hBB₁ k (ρ.pullbackBoundary c) =
      toroidalTopArithmeticHeight (d := d) ρ.sourceMatrix hBB₁ k c ∧
      toroidalTopArithmeticHeight (d := d) ρ.targetMatrix hBB₁ k (ρ.pullbackBoundary 0) =
        toroidalTopArithmeticHeight (d := d) ρ.sourceMatrix hBB₁ k 0 :=
  ⟨by simp [toroidalTopArithmeticHeight, ρ.pullback_isometry], by simp⟩

/-- **Common-Refinement Fan Independence**: any two admissible fans `Σ₁, Σ₂` admitting a common
refinement `Σ₁₂` yield identical Baily--Borel arithmetic heights. -/
theorem toroidal_common_refinement_height_invariant {d m₁ m₂ m₁₂ : ℕ}
    (ρ₁ : ToroidalRefinementMorphism d m₁ m₁₂) (ρ₂ : ToroidalRefinementMorphism d m₂ m₁₂)
    (hcompat : ρ₁.targetMatrix = ρ₂.targetMatrix) (hBB₁ : ℝ) (k : ℤ) :
    toroidalTopArithmeticHeight (d := d) ρ₁.sourceMatrix hBB₁ k 0 =
      toroidalTopArithmeticHeight (d := d) ρ₂.sourceMatrix hBB₁ k 0 ∧
      toroidalTopArithmeticHeight (d := d) ρ₁.targetMatrix hBB₁ k (ρ₁.pullbackBoundary 0) =
        toroidalTopArithmeticHeight (d := d) ρ₂.targetMatrix hBB₁ k (ρ₂.pullbackBoundary 0) := by
  rw [hcompat]
  simp

/-- Subdivided chain weights obtained by blowing up `E₀ ∩ E₁` into `(b₀ + 1, 1, b₁ + 1, ...)`. -/
def blowupFirstCrossingWeights {n : ℕ} (b : Fin (n + 2) → ℤ) : Fin (n + 3) → ℤ :=
  Fin.cons (b 0 + 1) (Fin.cons 1 (Fin.cons (b 1 + 1) (fun j : Fin n ↦ b j.succ.succ)))

/-- Linear total-transform pullback `ρ*` inserting multiplicity `c₀ + c₁` along `E_exc`. -/
def blowupFirstCrossingPullback (n : ℕ) : (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (n + 3) → ℝ) where
  toFun c := Fin.cons (c 0) (Fin.cons (c 0 + c 1) (fun j : Fin (n + 1) ↦ c j.succ))
  map_add' c₁ c₂ := by
    ext i
    refine Fin.cases (by simp) (fun i₁ ↦ Fin.cases ?_ (fun _ ↦ by simp) i₁) i
    simp
    ring
  map_smul' r c := by
    ext i
    refine Fin.cases (by simp) (fun i₁ ↦ Fin.cases ?_ (fun _ ↦ by simp) i₁) i
    simp
    ring

/-- Self-intersection `E_exc² = -1` of the exceptional curve `cuspCurveBasis (Fin.succ 0)`. -/
theorem blowupFirstCrossing_exc_selfIntersection {n : ℕ} (b : Fin (n + 2) → ℤ) :
    dotProduct (cuspCurveBasis (Fin.succ (0 : Fin (n + 2))))
      ((hirzebruchChainRealMatrix (blowupFirstCrossingWeights b)).mulVec
        (cuspCurveBasis (Fin.succ (0 : Fin (n + 2))))) = -1 := by
  rw [cuspCurveBasis_dotProduct, mulVec_cuspCurveBasis, hirzebruchChainRealMatrix_diag]
  simp [blowupFirstCrossingWeights]

/-- Projection-formula orthogonality `(ρ* E_c) · E_exc = 0` for the crossing blowup. -/
theorem blowupFirstCrossing_pullback_orthog_exc {n : ℕ} (b : Fin (n + 2) → ℤ)
    (c : Fin (n + 2) → ℝ) :
    dotProduct (blowupFirstCrossingPullback n c)
      ((hirzebruchChainRealMatrix (blowupFirstCrossingWeights b)).mulVec
        (cuspCurveBasis (Fin.succ (0 : Fin (n + 2))))) = 0 := by
  let e₁ : Fin (n + 3) := Fin.succ 0
  let e₂ : Fin (n + 3) := Fin.succ (Fin.succ 0)
  simp only [dotProduct]
  simp_rw [mulVec_cuspCurveBasis]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h01 : hirzebruchChainRealMatrix (blowupFirstCrossingWeights b) 0 e₁ = 1 := by
    have hadj := hirzebruchChainMatrix_adj_right (blowupFirstCrossingWeights b)
      (i := (0 : Fin (n + 3))) (j := e₁) rfl
    simp only [hirzebruchChainRealMatrix, Matrix.map_apply, hadj, Int.cast_one]
  have h11 : hirzebruchChainRealMatrix (blowupFirstCrossingWeights b) e₁ e₁ = -1 := by
    simp [e₁, blowupFirstCrossingWeights]
  have h21 : hirzebruchChainRealMatrix (blowupFirstCrossingWeights b) e₂ e₁ = 1 := by
    have hadj := hirzebruchChainMatrix_adj_left (blowupFirstCrossingWeights b)
      (i := e₂) (j := e₁) rfl
    simp only [hirzebruchChainRealMatrix, Matrix.map_apply, hadj, Int.cast_one]
  have htail :
      (∑ x : Fin n,
          blowupFirstCrossingPullback n c x.succ.succ.succ *
            hirzebruchChainRealMatrix (blowupFirstCrossingWeights b) x.succ.succ.succ e₁) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hvalx : (x.succ.succ.succ : ℕ) = (x : ℕ) + 3 := rfl
    have hvale1 : (e₁ : ℕ) = 1 := rfl
    have hz : hirzebruchChainMatrix (blowupFirstCrossingWeights b) x.succ.succ.succ e₁ = 0 :=
      hirzebruchChainMatrix_eq_zero_of_nonadj _
        (fun h ↦ Nat.ne_of_gt (by omega : (e₁ : ℕ) < (x.succ.succ.succ : ℕ)) (congrArg Fin.val h))
        (fun h ↦ by omega) (fun h ↦ by omega)
    simp [hirzebruchChainRealMatrix, hz]
  change blowupFirstCrossingPullback n c 0 *
        hirzebruchChainRealMatrix (blowupFirstCrossingWeights b) 0 e₁ +
      (blowupFirstCrossingPullback n c e₁ *
          hirzebruchChainRealMatrix (blowupFirstCrossingWeights b) e₁ e₁ +
        (blowupFirstCrossingPullback n c e₂ *
            hirzebruchChainRealMatrix (blowupFirstCrossingWeights b) e₂ e₁ + _)) = 0
  rw [htail, h01, h11, h21]
  change c 0 * 1 + ((c 0 + c 1) * -1 + (c 1 * 1 + 0)) = 0
  ring

/-- Exact bilinear pullback isometry `⟨ρ* c₁, I_{b'} (ρ* c₂)⟩ = ⟨c₁, I_b c₂⟩` under blowup. -/
theorem blowupFirstCrossing_pullback_isometry {n : ℕ} (b : Fin (n + 2) → ℤ)
    (c₁ c₂ : Fin (n + 2) → ℝ) :
    dotProduct (blowupFirstCrossingPullback n c₁)
      ((hirzebruchChainRealMatrix (blowupFirstCrossingWeights b)).mulVec
        (blowupFirstCrossingPullback n c₂)) =
      dotProduct c₁ ((hirzebruchChainRealMatrix b).mulVec c₂) := by
  have hpol : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ), M.IsSymm → ∀ u v : Fin m → ℝ,
      dotProduct u (M.mulVec v) =
        (dotProduct (u + v) (M.mulVec (u + v)) -
          dotProduct u (M.mulVec u) - dotProduct v (M.mulVec v)) / 2 := by
    intro m M hsymm u v
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct,
      symm_dotProduct_mulVec hsymm v u]
    ring
  have hquad : ∀ c : Fin (n + 2) → ℝ,
      dotProduct (blowupFirstCrossingPullback n c)
        ((hirzebruchChainRealMatrix (blowupFirstCrossingWeights b)).mulVec
          (blowupFirstCrossingPullback n c)) =
        dotProduct c ((hirzebruchChainRealMatrix b).mulVec c) := by
    intro c
    have hlhs :
        dotProduct (blowupFirstCrossingPullback n c)
          ((hirzebruchChainRealMatrix (blowupFirstCrossingWeights b)).mulVec
            (blowupFirstCrossingPullback n c)) =
          -((b 0 : ℝ) + 1) * c 0 ^ 2 - (c 0 + c 1) ^ 2 - ((b 1 : ℝ) + 1) * c 1 ^ 2 -
            (∑ i : Fin n, (b i.succ.succ : ℝ) * c i.succ.succ ^ 2) +
            2 * (c 0 * (c 0 + c 1) + (c 0 + c 1) * c 1 +
              ∑ k : Fin n, c k.castSucc.succ * c k.succ.succ) := by
      rw [hirzebruchChain_quadratic_expansion, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [blowupFirstCrossingWeights, blowupFirstCrossingPullback, LinearMap.coe_mk,
        AddHom.coe_mk, Fin.castSucc_zero, Fin.castSucc_succ, Fin.cons_zero, Fin.cons_succ,
        Int.cast_add, Int.cast_one]
      rw [Fin.succ_zero_eq_one]
      ring
    have hrhs :
        dotProduct c ((hirzebruchChainRealMatrix b).mulVec c) =
          -(b 0 : ℝ) * c 0 ^ 2 - (b 1 : ℝ) * c 1 ^ 2 -
            (∑ i : Fin n, (b i.succ.succ : ℝ) * c i.succ.succ ^ 2) +
            2 * (c 0 * c 1 + ∑ k : Fin n, c k.castSucc.succ * c k.succ.succ) := by
      rw [hirzebruchChain_quadratic_expansion, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ]
      simp only [Fin.castSucc_zero, Fin.castSucc_succ]
      rw [Fin.succ_zero_eq_one]
      ring
    rw [hlhs, hrhs]
    ring
  rw [hpol _ (hirzebruchChainRealMatrix_isSymm _) _ _,
    hpol _ (hirzebruchChainRealMatrix_isSymm _) c₁ c₂,
    ← map_add (blowupFirstCrossingPullback n) c₁ c₂, hquad (c₁ + c₂), hquad c₁, hquad c₂]

/-- Explicit `ToroidalRefinementMorphism` constructed from blowing up `E₀ ∩ E₁`. -/
def blowupFirstCrossingMorphism {n : ℕ} (b : Fin (n + 2) → ℤ) :
    ToroidalRefinementMorphism 2 (n + 2) (n + 3) where
  sourceMatrix := hirzebruchChainRealMatrix b
  targetMatrix := hirzebruchChainRealMatrix (blowupFirstCrossingWeights b)
  pullbackBoundary := blowupFirstCrossingPullback n
  pullback_isometry := blowupFirstCrossing_pullback_isometry b
  exceptionalDivisor := cuspCurveBasis (Fin.succ 0)
  pullback_orthog_exceptional := blowupFirstCrossing_pullback_orthog_exc b

/-- Under the crossing blowup, `D_{Σ'} = ρ* D_Σ - E_exc` and `D_{Σ'}² = D_Σ² - 1`, leaving the
log-canonical class `K_{Σ'} + D_{Σ'} = ρ*(K_Σ + D_Σ)` invariant. -/
theorem blowupFirstCrossing_logCanonical_invariant {n : ℕ} (b : Fin (n + 2) → ℤ) :
    let D₀ : Fin (n + 2) → ℝ := fun _ ↦ 1
    let D₁ : Fin (n + 3) → ℝ := fun _ ↦ 1
    let E_exc : Fin (n + 3) → ℝ := cuspCurveBasis (Fin.succ 0)
    D₁ = blowupFirstCrossingPullback n D₀ - E_exc ∧
      dotProduct D₁ ((hirzebruchChainRealMatrix (blowupFirstCrossingWeights b)).mulVec D₁) =
        dotProduct D₀ ((hirzebruchChainRealMatrix b).mulVec D₀) - 1 := by
  intro D₀ D₁ E_exc
  have hD : D₁ = blowupFirstCrossingPullback n D₀ - E_exc := by
    ext i
    refine Fin.cases ?_ (fun i₁ ↦ Fin.cases ?_ (fun i₂ ↦ ?_) i₁) i
    · simp [D₁, D₀, E_exc, blowupFirstCrossingPullback, cuspCurveBasis]
    · simp [D₁, D₀, E_exc, blowupFirstCrossingPullback, cuspCurveBasis]
    · have hne : i₂.succ.succ ≠ Fin.succ (0 : Fin (n + 2)) :=
        fun h ↦ Nat.ne_of_gt (by omega : 1 < (i₂ : ℕ) + 2) (congrArg Fin.val h)
      simp only [D₁, D₀, E_exc, blowupFirstCrossingPullback, LinearMap.coe_mk, AddHom.coe_mk,
        Pi.sub_apply, Fin.cons_succ, cuspCurveBasis_ne hne, sub_zero]
  refine ⟨hD, ?_⟩
  let u : Fin (n + 3) → ℝ := blowupFirstCrossingPullback n D₀
  let M' : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ :=
    hirzebruchChainRealMatrix (blowupFirstCrossingWeights b)
  have horth1 : dotProduct u (M'.mulVec E_exc) = 0 := blowupFirstCrossing_pullback_orthog_exc b D₀
  have horth2 : dotProduct E_exc (M'.mulVec u) = 0 := by
    rw [symm_dotProduct_mulVec (hirzebruchChainRealMatrix_isSymm _) E_exc u, horth1]
  have hexc : dotProduct E_exc (M'.mulVec E_exc) = -1 := blowupFirstCrossing_exc_selfIntersection b
  have hiso : dotProduct u (M'.mulVec u) =
      dotProduct D₀ ((hirzebruchChainRealMatrix b).mulVec D₀) :=
    blowupFirstCrossing_pullback_isometry b D₀ D₀
  change dotProduct D₁ (M'.mulVec D₁) = _
  have hD' : D₁ = u - E_exc := hD
  rw [hD', Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    horth1, horth2, hexc, hiso]
  ring

/-- **Interior Chain Curve Canonical Adjunction**: for `0 < i` and `i + 1 < m`, `K = π* 𝓜₂ - D`
satisfies `K · Eᵢ = bᵢ - 2 ≥ 0` and `Eᵢ² + K · Eᵢ = -2`. -/
theorem canonical_chain_interior_curve_intersection {m : ℕ} (C : HirzebruchCuspChain m)
    (ν : ℚ) {i : Fin m} (hi_lo : 0 < (i : ℕ)) (hi_hi : (i : ℕ) + 1 < m) :
    let K : ℝ × (Fin m → ℝ) := (2, -C.reducedDivisor)
    let Eᵢ : ℝ × (Fin m → ℝ) := (0, cuspCurveBasis i)
    resolvedIntersectionPairing ν C.selfNeg K Eᵢ = (C.selfNeg i : ℝ) - 2 ∧
      0 ≤ resolvedIntersectionPairing ν C.selfNeg K Eᵢ ∧
      resolvedIntersectionPairing ν C.selfNeg Eᵢ Eᵢ +
          resolvedIntersectionPairing ν C.selfNeg K Eᵢ = -2 := by
  intro K Eᵢ
  let iPrev : Fin m := ⟨(i : ℕ) - 1, by omega⟩
  let iNext : Fin m := ⟨(i : ℕ) + 1, hi_hi⟩
  have hprev_val : (iPrev : ℕ) + 1 = (i : ℕ) := Nat.sub_add_cancel hi_lo
  have hnext_val : (i : ℕ) + 1 = (iNext : ℕ) := rfl
  have hne_pi : iPrev ≠ i :=
    fun h ↦ Nat.ne_of_lt (by omega : (iPrev : ℕ) < (i : ℕ)) (congrArg Fin.val h)
  have hne_ni : iNext ≠ i :=
    fun h ↦ Nat.ne_of_gt (by omega : (i : ℕ) < (iNext : ℕ)) (congrArg Fin.val h)
  have hne_pn : iPrev ≠ iNext :=
    fun h ↦ Nat.ne_of_lt (by omega : (iPrev : ℕ) < (iNext : ℕ)) (congrArg Fin.val h)
  have hDE : dotProduct C.reducedDivisor (C.realMatrix.mulVec (cuspCurveBasis i)) =
      2 - (C.selfNeg i : ℝ) := by
    simp only [HirzebruchCuspChain.reducedDivisor, HirzebruchCuspChain.realMatrix,
      dotProduct, one_mul]
    simp_rw [mulVec_cuspCurveBasis]
    rw [← Finset.sum_subset (Finset.subset_univ ({iPrev, i, iNext} : Finset (Fin m)))]
    · have hm1 : iPrev ∉ ({i, iNext} : Finset (Fin m)) := by simp [hne_pi, hne_pn]
      have hm2 : i ∉ ({iNext} : Finset (Fin m)) := by simp [hne_ni.symm]
      rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_singleton]
      have hp : hirzebruchChainRealMatrix C.selfNeg iPrev i = 1 := by
        simp [hirzebruchChainRealMatrix, hirzebruchChainMatrix_adj_right C.selfNeg hprev_val]
      have hn : hirzebruchChainRealMatrix C.selfNeg iNext i = 1 := by
        simp [hirzebruchChainRealMatrix, hirzebruchChainMatrix_adj_left C.selfNeg hnext_val]
      rw [hp, hirzebruchChainRealMatrix_diag, hn]
      ring
    · intro r _ hr_not
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr_not
      rcases hr_not with ⟨hr1, hr2, hr3⟩
      have hz : hirzebruchChainMatrix C.selfNeg r i = 0 :=
        hirzebruchChainMatrix_eq_zero_of_nonadj _ hr2
          (fun h ↦ hr1 (Fin.ext (Nat.sub_eq_of_eq_add h.symm).symm))
          (fun h ↦ hr3 (Fin.ext h.symm))
      simp [hirzebruchChainRealMatrix, hz]
  have hKE : resolvedIntersectionPairing ν C.selfNeg K Eᵢ = (C.selfNeg i : ℝ) - 2 := by
    simp only [K, Eᵢ, resolvedIntersectionPairing, mul_zero, zero_add, neg_dotProduct]
    change -dotProduct C.reducedDivisor (C.realMatrix.mulVec (cuspCurveBasis i)) = _
    linarith
  have hEE : resolvedIntersectionPairing ν C.selfNeg Eᵢ Eᵢ = -(C.selfNeg i : ℝ) := by
    simp only [Eᵢ, resolvedIntersectionPairing, mul_zero, zero_add]
    rw [cuspCurveBasis_dotProduct, mulVec_cuspCurveBasis, hirzebruchChainRealMatrix_diag]
  have hbi : (2 : ℝ) ≤ (C.selfNeg i : ℝ) := by exact_mod_cast C.two_le_selfNeg i
  exact ⟨hKE, by linarith, by linarith⟩

/-- **Closed Cusp Cycle Canonical Intersection Formula**: `-⟨1, C_b eᵢ⟩ = bᵢ - 2 ≥ 0`. -/
theorem canonical_cycle_curve_intersection {n : ℕ} (C : HirzebruchCuspCycle n)
    (i : Fin (n + 1)) :
    -dotProduct (fun _ : Fin (n + 1) ↦ (1 : ℝ))
        ((hirzebruchCycleRealMatrix C.selfNeg).mulVec (cuspCurveBasis i)) =
      (C.selfNeg i : ℝ) - 2 ∧
      0 ≤ -dotProduct (fun _ : Fin (n + 1) ↦ (1 : ℝ))
        ((hirzebruchCycleRealMatrix C.selfNeg).mulVec (cuspCurveBasis i)) := by
  have hDE : dotProduct (fun _ : Fin (n + 1) ↦ (1 : ℝ))
      ((hirzebruchCycleRealMatrix C.selfNeg).mulVec (cuspCurveBasis i)) =
        2 - (C.selfNeg i : ℝ) := by
    simp only [dotProduct, one_mul]
    simp_rw [mulVec_cuspCurveBasis]
    simp only [hirzebruchCycleRealMatrix, hirzebruchCycleMatrix, Matrix.map_apply, Matrix.of_apply,
      Int.cast_add, Int.cast_ite, Int.cast_neg, Int.cast_zero, Int.cast_one]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hs1 : (∑ r : Fin (n + 1), if r = i then -(C.selfNeg r : ℝ) else 0) =
        -(C.selfNeg i : ℝ) := by
      rw [Fintype.sum_eq_single i fun _ hr ↦ by simp [hr]]
      simp
    have hs2 : (∑ r : Fin (n + 1), if cuspCyclicSucc r = i then (1 : ℝ) else 0) = 1 := by
      have hinv : cuspCyclicSucc (cuspCyclicPred i) = i := (cuspCyclicEquiv n).right_inv i
      have hleft : ∀ r : Fin (n + 1), cuspCyclicPred (cuspCyclicSucc r) = r :=
        (cuspCyclicEquiv n).left_inv
      rw [Fintype.sum_eq_single (cuspCyclicPred i)]
      · simp [hinv]
      · intro r hr
        have hne : cuspCyclicSucc r ≠ i := fun h ↦ hr (hleft r ▸ congrArg cuspCyclicPred h)
        simp [hne]
    have hs3 : (∑ r : Fin (n + 1), if cuspCyclicSucc i = r then (1 : ℝ) else 0) = 1 := by
      rw [Fintype.sum_eq_single (cuspCyclicSucc i) fun _ hr ↦ by simp [Ne.symm hr]]
      simp
    rw [hs1, hs2, hs3]
    ring
  have hbi : (2 : ℝ) ≤ (C.selfNeg i : ℝ) := by exact_mod_cast C.two_le_selfNeg i
  exact ⟨by linarith, by linarith⟩

/-- **Canonical vs Log-Canonical Self-Intersection Identity**: `K² = (π* 𝓜₂)² + D²`. -/
theorem canonical_selfIntersection_eq_logCanonical_add_boundary {m : ℕ}
    (C : HirzebruchCuspChain m) (ν : ℚ) :
    resolvedIntersectionPairing ν C.selfNeg (2, -C.reducedDivisor) (2, -C.reducedDivisor) =
      resolvedIntersectionPairing ν C.selfNeg (2, 0) (2, 0) +
        resolvedIntersectionPairing ν C.selfNeg (0, C.reducedDivisor) (0, C.reducedDivisor) := by
  simp only [resolvedIntersectionPairing, Matrix.mulVec_zero, dotProduct_zero,
    Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, mul_zero, zero_add, add_zero]

/-- **Strict Log-Canonical Minus Canonical Self-Intersection Discrepancy**: for `m = n + 1 ≥ 1`,
`(π* 𝓜₂)² - K² = -D² > 0`. -/
theorem logCanonical_sub_canonical_selfIntersection {n : ℕ}
    (C : HirzebruchCuspChain (n + 1)) (ν : ℚ) :
    let L₂ : ℝ × (Fin (n + 1) → ℝ) := (2, 0)
    let D : ℝ × (Fin (n + 1) → ℝ) := (0, C.reducedDivisor)
    let K : ℝ × (Fin (n + 1) → ℝ) := (2, -C.reducedDivisor)
    resolvedIntersectionPairing ν C.selfNeg L₂ L₂ -
        resolvedIntersectionPairing ν C.selfNeg K K =
      -resolvedIntersectionPairing ν C.selfNeg D D ∧
      0 < resolvedIntersectionPairing ν C.selfNeg L₂ L₂ -
        resolvedIntersectionPairing ν C.selfNeg K K := by
  intro L₂ D K
  have heq := canonical_selfIntersection_eq_logCanonical_add_boundary C ν
  have hD_ne : C.reducedDivisor ≠ 0 := fun h ↦ by
    have h0 : C.reducedDivisor 0 = 0 := congrFun h 0
    simp [HirzebruchCuspChain.reducedDivisor] at h0
  have hD_neg : resolvedIntersectionPairing ν C.selfNeg D D < 0 := by
    simp only [D, resolvedIntersectionPairing, mul_zero, zero_add]
    exact C.quadForm_neg_of_ne_zero hD_ne
  exact ⟨by linarith, by linarith⟩

/-- **Hirzebruch's Minimal Hilbert Modular Surface Canonical Square Formula**:
`K² = 2 χ_orb - ∑ (bᵢ - 2) < 2 χ_orb`. -/
theorem hirzebruch_minimal_surface_canonical_sq {n : ℕ} (C : HirzebruchCuspCycle n) (ν : ℚ) :
    let logCanSq : ℝ := 2 * (4 * (ν : ℝ))
    let cuspSq : ℝ :=
      dotProduct (fun _ : Fin (n + 1) ↦ (1 : ℝ))
        ((hirzebruchCycleRealMatrix C.selfNeg).mulVec (fun _ ↦ 1))
    logCanSq + cuspSq = 2 * (4 * (ν : ℝ)) - ∑ i : Fin (n + 1), ((C.selfNeg i : ℝ) - 2) ∧
      logCanSq + cuspSq < logCanSq := by
  intro logCanSq cuspSq
  have hcusp := hirzebruchCycle_reducedDivisor_selfIntersection C.selfNeg
  have hones_ne : (fun _ : Fin (n + 1) ↦ (1 : ℝ)) ≠ 0 := fun h ↦ by
    have h0 : (1 : ℝ) = 0 := congrFun h 0
    norm_num at h0
  have hneg : cuspSq < 0 :=
    hirzebruchCycleMatrix_neg_def C.selfNeg C.two_le_selfNeg C.exists_three_le _ hones_ne
  exact ⟨by linarith, by linarith⟩

/-! ### 4. Sharpness Counterexamples and Concrete Hilbert Modular Witnesses -/

/-- **Sharpness Counterexample I**: twisting `π* 𝓜_k` by any non-zero boundary divisor `E_c`
(`c ≠ 0`) strictly decreases self-intersection: `(π* 𝓜_k + E_c)² = (π* 𝓜_k)² + E_c² < (π* 𝓜_k)²`. -/
theorem boundaryTwist_selfIntersection_strict_lt {m : ℕ} (C : HirzebruchCuspChain m) (ν : ℚ)
    (hν : 0 < ν) (hBB : ℝ) (k : ℤ) {c : Fin m → ℝ} (hc : c ≠ 0) :
    let L := BailyBorelPullbackSheaf.purePullback C ν hν hBB k
    let L_tw := L.twistByBoundary c
    L_tw.geometricSelfIntersection = L.geometricSelfIntersection + C.quadForm c ∧
      L_tw.geometricSelfIntersection < L.geometricSelfIntersection := by
  intro L L_tw
  have heq : L_tw.geometricSelfIntersection = L.geometricSelfIntersection + C.quadForm c := by
    simp [L, L_tw, BailyBorelPullbackSheaf.purePullback,
      BailyBorelPullbackSheaf.twistByBoundary,
      BailyBorelPullbackSheaf.geometricSelfIntersection,
      BailyBorelPullbackSheaf.divisorClass, HirzebruchCuspChain.quadForm,
      HirzebruchCuspChain.realMatrix, resolvedIntersectionPairing]
  exact ⟨heq, by linarith [C.quadForm_neg_of_ne_zero hc]⟩

/-- **Sharpness Counterexample II**: any non-zero boundary twist `c ≠ 0` introduces both positive
Lelong defect `0 < ∑ cᵢ²` and non-zero intersection `(π* 𝓜_k + E_c) · Eᵢ ≠ 0` for some `i`. -/
theorem boundaryTwist_breaks_cuspCurve_orthogonality {m : ℕ} (C : HirzebruchCuspChain m)
    (ν : ℚ) (hν : 0 < ν) (hBB : ℝ) (k : ℤ) {c : Fin m → ℝ} (hc : c ≠ 0) :
    let L_tw := (BailyBorelPullbackSheaf.purePullback C ν hν hBB k).twistByBoundary c
    0 < L_tw.lelongDefectNormSq ∧ ∃ i : Fin m, L_tw.cuspCurveDegree i ≠ 0 := by
  intro L_tw
  have hex_nz : ∃ j : Fin m, c j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hc (funext hall)
  rcases hex_nz with ⟨j₀, hj₀⟩
  have hlelong : 0 < L_tw.lelongDefectNormSq := by
    simp only [L_tw, BailyBorelPullbackSheaf.lelongDefectNormSq,
      BailyBorelPullbackSheaf.twistByBoundary, BailyBorelPullbackSheaf.purePullback, zero_add]
    have hle : c j₀ ^ 2 ≤ ∑ i : Fin m, c i ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg (c i)) (Finset.mem_univ j₀)
    linarith [sq_pos_of_ne_zero hj₀]
  refine ⟨hlelong, ?_⟩
  by_contra horth
  push Not at horth
  have hmul_zero : C.realMatrix.mulVec c = 0 := by
    ext i
    have hi := horth i
    simp only [L_tw, BailyBorelPullbackSheaf.cuspCurveDegree,
      BailyBorelPullbackSheaf.twistByBoundary, BailyBorelPullbackSheaf.purePullback,
      BailyBorelPullbackSheaf.divisorClass, resolvedIntersectionPairing, zero_add, mul_zero] at hi
    rw [symm_dotProduct_mulVec (hirzebruchChainRealMatrix_isSymm C.selfNeg) c (cuspCurveBasis i),
      cuspCurveBasis_dotProduct] at hi
    exact hi
  exact hc ((hirzebruchChainRealMatrix_mulVec_eq_zero_iff C.selfNeg C.two_le_selfNeg c).mp
    hmul_zero)

/-- **Sharpness Counterexample III (Closed Cusp Cycles)**: every `c ≠ 0` on an admissible closed
cycle satisfies `⟨c, C_b c⟩ < 0` and `(C_b c)ᵢ ≠ 0` for some `i`. -/
theorem boundaryTwist_cycle_sharpness {n : ℕ} (C : HirzebruchCuspCycle n)
    {c : Fin (n + 1) → ℝ} (hc : c ≠ 0) :
    dotProduct c ((hirzebruchCycleRealMatrix C.selfNeg).mulVec c) < 0 ∧
      ∃ i : Fin (n + 1), ((hirzebruchCycleRealMatrix C.selfNeg).mulVec c) i ≠ 0 := by
  have hneg := hirzebruchCycleMatrix_neg_def C.selfNeg C.two_le_selfNeg C.exists_three_le c hc
  refine ⟨hneg, ?_⟩
  by_contra hall
  push Not at hall
  have hzero : (hirzebruchCycleRealMatrix C.selfNeg).mulVec c = 0 := funext hall
  rw [hzero, dotProduct_zero] at hneg
  exact lt_irrefl 0 hneg

/-- Concrete `A₁` Hirzebruch cusp chain (`m = 1`, `b = ![2]`). -/
def chainWitnessA1 : HirzebruchCuspChain 1 := ⟨![2], by decide⟩

/-- Concrete Jung--Hirzebruch `(3, 2)` cusp chain (`m = 2`, continued fraction `5/2`). -/
def chainWitnessThreeTwo : HirzebruchCuspChain 2 := ⟨![3, 2], by decide⟩

/-- Concrete `A₃` Hirzebruch cusp chain (`m = 3`, `b = ![2, 2, 2]`). -/
def chainWitnessA3 : HirzebruchCuspChain 3 := ⟨![2, 2, 2], by decide⟩

/-- Sanity check for `m = 1`, `b = ![2]`: `det(-I_{![2]}) = 2`. -/
theorem det_neg_hirzebruchChainMatrix_two : (-hirzebruchChainMatrix ![2]).det = 2 := by
  rw [Matrix.det_fin_one]
  simp [hirzebruchChainMatrix]

/-- Sanity check for `m = 2`, `b = ![3, 2]`: `det(-I_{![3, 2]}) = 5`. -/
theorem det_neg_hirzebruchChainMatrix_three_two : (-hirzebruchChainMatrix ![3, 2]).det = 5 := by
  rw [Matrix.det_fin_two]
  have h01 := hirzebruchChainMatrix_adj_right ![3, 2] (i := 0) (j := 1) (by simp)
  have h10 := hirzebruchChainMatrix_adj_left ![3, 2] (i := 1) (j := 0) (by simp)
  simp [h01, h10]

/-- Sanity check for `m = 3`, `b = ![2, 2, 2]`: `det(-I_{![2, 2, 2]}) = 4`. -/
theorem det_neg_hirzebruchChainMatrix_two_two_two :
    (-hirzebruchChainMatrix ![2, 2, 2]).det = 4 := by
  rw [Matrix.det_fin_three]
  have h01 := hirzebruchChainMatrix_adj_right ![2, 2, 2] (i := 0) (j := 1) (by simp)
  have h10 := hirzebruchChainMatrix_adj_left ![2, 2, 2] (i := 1) (j := 0) (by simp)
  have h12 := hirzebruchChainMatrix_adj_right ![2, 2, 2] (i := 1) (j := 2) (by simp)
  have h21 := hirzebruchChainMatrix_adj_left ![2, 2, 2] (i := 2) (j := 1) (by simp)
  have h02 : hirzebruchChainMatrix ![2, 2, 2] 0 2 = 0 :=
    hirzebruchChainMatrix_eq_zero_of_nonadj _ (by decide) (by decide) (by decide)
  have h20 : hirzebruchChainMatrix ![2, 2, 2] 2 0 = 0 :=
    hirzebruchChainMatrix_eq_zero_of_nonadj _ (by decide) (by decide) (by decide)
  simp [h01, h10, h12, h21, h02, h20]

/-- Exact `1`-periodic Hirzebruch continued-fraction fixed point `3 - 1/w = w` for
`w = (3 + √5)/2 > 1` (`ℚ(√5)` cusp unit). -/
theorem qSqrtFive_hirzebruch_period :
    let w : ℝ := (3 + Real.sqrt 5) / 2
    1 < w ∧ 3 - 1 / w = w := by
  intro w
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hw_gt : 1 < w := by linarith [show w = (3 + Real.sqrt 5) / 2 from rfl]
  have hw_ne : w ≠ 0 := by linarith
  refine ⟨hw_gt, ?_⟩
  dsimp only [w] at hw_ne ⊢
  field_simp [hw_ne]
  nlinarith [hs5_sq]

/-- Exact `2`-periodic Hirzebruch continued-fraction fixed point `4 - 1/(2 - 1/w) = w` for
`w = 2 + √2` (`ℚ(√2)` cusp generator, `b = ![4, 2]`). -/
theorem qSqrtTwo_hirzebruch_period :
    let w : ℝ := 2 + Real.sqrt 2
    0 < 2 - 1 / w ∧ 4 - 1 / (2 - 1 / w) = w := by
  intro w
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hw_gt : 2 < w := by linarith [show w = 2 + Real.sqrt 2 from rfl]
  have hw_ne : w ≠ 0 := by linarith
  have hden_pos : 0 < 2 - 1 / w := by
    linarith [(div_lt_one (by linarith : 0 < w)).mpr (by linarith : 1 < w)]
  refine ⟨hden_pos, ?_⟩
  have hnum_ne : 2 * w - 1 ≠ 0 := by linarith
  have h1 : 2 - 1 / w = (2 * w - 1) / w := by rw [sub_div, mul_div_cancel_right₀ 2 hw_ne]
  rw [h1, one_div_div]
  apply mul_right_cancel₀ hnum_ne
  rw [sub_mul, div_mul_cancel₀ w hnum_ne]
  dsimp only [w]
  nlinarith [hs2_sq]

/-- Admissible `1`-component nodal Hirzebruch cusp cycle `b = ![3]` for `PSL₂(𝓞_{ℚ(√5)})`. -/
def qSqrtFiveCuspCycle : HirzebruchCuspCycle 0 := ⟨![3], by decide, ⟨0, by decide⟩⟩

/-- Admissible `2`-component Hirzebruch cusp cycle `b = ![4, 2]` for `PSL₂(𝓞_{ℚ(√2)})`. -/
def qSqrtTwoCuspCycle : HirzebruchCuspCycle 1 := ⟨![4, 2], by decide, ⟨0, by decide⟩⟩

/-- **Hirzebruch's Level-`2` Icosahedral Surface Sanity Check for `ℚ(√5)`**: `(π* 𝓜₂)² = 8`,
`5` cusps of `3`-cycle `![3, 3, 3]` give `5 · (-3) = -15`, `K² = -7`, `χ_top = 19`, and
Noether's arithmetic genus `(K² + χ_top) / 12 = 1`. -/
theorem qSqrtFive_levelTwo_noether_genus :
    let χEulerOpen : ℝ := ((60 : ℚ) * (2 * (1 / 30 : ℚ)) : ℚ)
    let logCanSq : ℝ := 2 * χEulerOpen
    let singleCuspSq : ℝ :=
      dotProduct (fun _ : Fin 3 ↦ (1 : ℝ))
        ((hirzebruchCycleRealMatrix ![3, 3, 3]).mulVec (fun _ ↦ 1))
    let KSq : ℝ := logCanSq + 5 * singleCuspSq
    logCanSq = 8 ∧ singleCuspSq = -3 ∧ KSq = -7 ∧ (KSq + (χEulerOpen + 15)) / 12 = 1 := by
  intro χEulerOpen logCanSq singleCuspSq KSq
  have hcusp : singleCuspSq = -3 := by
    dsimp [singleCuspSq]
    rw [hirzebruchCycle_reducedDivisor_selfIntersection, Fin.sum_univ_three]
    norm_num
  have hlog : logCanSq = 8 := by norm_num [logCanSq, χEulerOpen]
  have hK : KSq = -7 := by norm_num [KSq, hlog, hcusp]
  exact ⟨hlog, hcusp, hK, by norm_num [χEulerOpen, hK]⟩

/-- Ground `A₁` log-canonical Baily--Borel pullback sheaf (`k = 2`). -/
def a1LogCanonicalPullbackSheaf : BailyBorelPullbackSheaf 1 :=
  BailyBorelPullbackSheaf.purePullback chainWitnessA1 (1 / 12) (by norm_num) 1 2
/-- Ground Jung--Hirzebruch `(3, 2)` weight-`4` Baily--Borel pullback sheaf. -/
def jungWeightFourPullbackSheaf : BailyBorelPullbackSheaf 2 :=
  BailyBorelPullbackSheaf.purePullback chainWitnessThreeTwo (1 / 6) (by norm_num) 2 4
/-- Ground `A₂` crossing blowup toroidal refinement morphism. -/
noncomputable def a2CrossingRefinement : ToroidalRefinementMorphism 2 2 3 :=
  blowupFirstCrossingMorphism ![2, 2]
/-- Ground Jung--Hirzebruch `(3, 2)` crossing blowup toroidal refinement morphism. -/
noncomputable def jungCrossingRefinement : ToroidalRefinementMorphism 2 2 3 :=
  blowupFirstCrossingMorphism ![3, 2]
/-- Ground unimodular `(2, 1)`-`(1, 1)` totally positive toroidal cusp cone (`det = 1`). -/
def unitShearToroidalCuspCone : ToroidalCuspCone :=
  ⟨2, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
/-- Ground unimodular `(3, 2)`-`(1, 1)` Jung--Hirzebruch toroidal cusp cone (`det = 1`). -/
def jungShearToroidalCuspCone : ToroidalCuspCone :=
  ⟨3, 2, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end AlgebraicGeometry.Arakelov.ToroidalHeight.HilbertShimuraVolume
