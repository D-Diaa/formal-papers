module

public import PaperLib.Analysis.Fourier.BoundaryWavelet.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log

/-!
# Dyadic Re-indexing of Multiresolution Level Bases on `[0, 1]`

Foundational carrier and index-bijection theory converting a $2^K$-refinement ($K \ge 2$,
$M = 2^K \ge 4$) smooth boundary-adapted multiwavelet basis on `Set.Icc (0 : ℝ) 1` into a dyadic
`PaperLib.MeasureTheory.BoundaryWaveletMRA`, proved in Lean with standard axioms:

1. **`MultiresolutionLevelBasis`**: continuous $C^m([0, 1])$ orthonormal Hilbert basis of
   `Lp ℝ 2 unitIccComapMeasure` with `baseRank + extraDim` coarse functions,
   `baseRank * (2 ^ refinementExp - 1) * (2 ^ refinementExp) ^ n` detail functions at level `n`,
   `m + 1` vanishing polynomial moments, two-sided $M^{n/2}$ scaling, and per-level overlap.
2. **`cumDim`**: cumulative dimension `R * M ^ n + E` with telescoping step and doubling
   separation `2 * cumDim R E M n < cumDim R E M (n + 1)` for `M ≥ 4`, `R ≥ 1`, `E ≤ R`.
3. **`levelIndexEquiv` and `dyadicIndexEquiv`**: explicit bijections from `ℕ` to the $M$-adic
   level index type and to the dyadic MRA index type above coarse scale `J₀`.
4. **`boundaryWaveletMRAOfMultiresolutionLevels`**: converts any `MultiresolutionLevelBasis m`
   into a `BoundaryWaveletMRA m` at coarse scale `J₀ = Nat.log 2 (R + E) + 1` with preserved
   vanishing moments, two-sided $2^{j/2}$ supremum constants, and overlap at most
   `2 * L.levelOverlap`.

## Main declarations

- `PaperLib.MeasureTheory.MultiresolutionLevelBasis`, `PaperLib.MeasureTheory.cumDim`,
  `PaperLib.MeasureTheory.cumDim_zero`,
  `PaperLib.MeasureTheory.cumDim_succ`, `PaperLib.MeasureTheory.cumDim_strictMono`,
  `PaperLib.MeasureTheory.two_mul_cumDim_lt`,
  `PaperLib.MeasureTheory.two_mul_cumDim_succ_lt`, `PaperLib.MeasureTheory.levelIndexEquiv`,
  `PaperLib.MeasureTheory.dyadicIndexEquiv`,
  `PaperLib.MeasureTheory.boundaryWaveletMRAOfMultiresolutionLevels`,
  `PaperLib.MeasureTheory.wavelet_boundaryWaveletMRAOfMultiresolutionLevels_eq_detail`.
-/

public section

noncomputable section

open Function Set

open MeasureTheory

namespace PaperLib.MeasureTheory

/-! ### 1. Multiresolution level-basis carrier -/

/-- A $2^K$-refinement ($K \ge 2$, $M = 2^K \ge 4$) smooth boundary-adapted multiwavelet
orthonormal basis of $L^2([0, 1])$ of regularity order `m : ℕ` whose cumulative dimension up to
level `n` is `baseRank * M ^ n + extraDim`. -/
structure MultiresolutionLevelBasis (m : ℕ) where
  /-- Refinement exponent $K \ge 2$ defining the branching factor $M = 2^K \ge 4$. -/
  refinementExp : ℕ
  /-- Lower bound $2 \le K$ ensuring $M = 2^K \ge 4$. -/
  two_le_refinementExp : 2 ≤ refinementExp
  /-- Base rank $R \ge 1$ scaling the number of functions per refinement block. -/
  baseRank : ℕ
  /-- Positivity $1 \le R$. -/
  one_le_baseRank : 1 ≤ baseRank
  /-- Extra boundary dimension $E \le R$ in the coarse space. -/
  extraDim : ℕ
  /-- Boundary dimension bound $E \le R$. -/
  extraDim_le_baseRank : extraDim ≤ baseRank
  /-- Coarse scaling functions on `[0, 1]`. -/
  coarse : Fin (baseRank + extraDim) → C(Set.Icc (0 : ℝ) 1, ℝ)
  /-- Detail multiwavelets at level `n` on `[0, 1]`. -/
  detail : ∀ n : ℕ,
    Fin (baseRank * (2 ^ refinementExp - 1) * (2 ^ refinementExp) ^ n) →
      C(Set.Icc (0 : ℝ) 1, ℝ)
  /-- Lower $L^\infty$ level-scaling constant $c > 0$. -/
  lowerConst : ℝ
  /-- Upper $L^\infty$ level-scaling constant $C \ge c$. -/
  upperConst : ℝ
  /-- Strict positivity of `lowerConst`. -/
  lowerConst_pos : 0 < lowerConst
  /-- Ordering `lowerConst ≤ upperConst`. -/
  lowerConst_le_upperConst : lowerConst ≤ upperConst
  /-- Uniform per-level pointwise support overlap bound $N \ge 1$. -/
  levelOverlap : ℕ
  /-- Positivity $1 \le N$. -/
  one_le_levelOverlap : 1 ≤ levelOverlap
  /-- $C^m([0, 1])$ smoothness of every coarse function. -/
  contDiffOn_coarse : ∀ k : Fin (baseRank + extraDim),
    ContDiffOn ℝ m (fun x : ℝ ↦ if hx : x ∈ Set.Icc (0 : ℝ) 1 then coarse k ⟨x, hx⟩ else 0)
      (Set.Icc (0 : ℝ) 1)
  /-- $C^m([0, 1])$ smoothness of every detail function. -/
  contDiffOn_detail : ∀ (n : ℕ)
    (k : Fin (baseRank * (2 ^ refinementExp - 1) * (2 ^ refinementExp) ^ n)),
    ContDiffOn ℝ m
      (fun x : ℝ ↦ if hx : x ∈ Set.Icc (0 : ℝ) 1 then detail n k ⟨x, hx⟩ else 0)
      (Set.Icc (0 : ℝ) 1)
  /-- Combined orthonormal Hilbert basis of `Lp ℝ 2 unitIccComapMeasure`. -/
  hilbertBasis :
    HilbertBasis
      (Fin (baseRank + extraDim) ⊕
        (Σ n : ℕ, Fin (baseRank * (2 ^ refinementExp - 1) * (2 ^ refinementExp) ^ n)))
      ℝ (Lp ℝ 2 unitIccComapMeasure)
  /-- Compatibility of `hilbertBasis` on coarse indices `Sum.inl k`. -/
  hilbertBasis_inl : ∀ k : Fin (baseRank + extraDim),
    hilbertBasis (Sum.inl k) = (coarse k).toLp 2 unitIccComapMeasure ℝ
  /-- Compatibility of `hilbertBasis` on detail indices `Sum.inr ⟨n, k⟩`. -/
  hilbertBasis_inr : ∀ (n : ℕ)
    (k : Fin (baseRank * (2 ^ refinementExp - 1) * (2 ^ refinementExp) ^ n)),
    hilbertBasis (Sum.inr ⟨n, k⟩) = (detail n k).toLp 2 unitIccComapMeasure ℝ
  /-- Vanishing polynomial moments up to degree `m` for every detail function. -/
  vanishing_moment : ∀ (n : ℕ)
    (k : Fin (baseRank * (2 ^ refinementExp - 1) * (2 ^ refinementExp) ^ n))
    (d : ℕ), d ≤ m →
    ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ d * detail n k x ∂unitIccComapMeasure = 0
  /-- Lower $L^\infty([0, 1])$ scaling bound $c\,M^{n/2} \le \|\psi_{n, k}\|_\infty$. -/
  norm_lower : ∀ (n : ℕ)
    (k : Fin (baseRank * (2 ^ refinementExp - 1) * (2 ^ refinementExp) ^ n)),
    lowerConst * ((2 : ℝ) ^ (refinementExp : ℝ)) ^ ((n : ℝ) / 2) ≤ ‖detail n k‖
  /-- Upper $L^\infty([0, 1])$ scaling bound $\|\psi_{n, k}\|_\infty \le C\,M^{n/2}$. -/
  norm_upper : ∀ (n : ℕ)
    (k : Fin (baseRank * (2 ^ refinementExp - 1) * (2 ^ refinementExp) ^ n)),
    ‖detail n k‖ ≤ upperConst * ((2 : ℝ) ^ (refinementExp : ℝ)) ^ ((n : ℝ) / 2)
  /-- Per-level pointwise support overlap bound. -/
  ncard_support_le : ∀ (n : ℕ) (x : Set.Icc (0 : ℝ) 1),
    {k : Fin (baseRank * (2 ^ refinementExp - 1) * (2 ^ refinementExp) ^ n) |
      detail n k x ≠ 0}.ncard ≤ levelOverlap

namespace MultiresolutionLevelBasis

attribute [simp, grind =] hilbertBasis_inl hilbertBasis_inr

variable {m : ℕ} (L : MultiresolutionLevelBasis m)

/-- The branching factor $M = 2^K$ is at least $4$. -/
theorem four_le_refinementFactor : 4 ≤ 2 ^ L.refinementExp :=
  (show 4 = 2 ^ 2 by norm_num).trans_le (Nat.pow_le_pow_right (by omega) L.two_le_refinementExp)

/-- Strict positivity of `L.upperConst`. -/
theorem upperConst_pos : 0 < L.upperConst :=
  L.lowerConst_pos.trans_le L.lowerConst_le_upperConst

/-- Every coarse function has unit $L^2([0, 1])$ norm. -/
@[simp]
theorem norm_coarse_toLp (k : Fin (L.baseRank + L.extraDim)) :
    ‖(L.coarse k).toLp 2 unitIccComapMeasure ℝ‖ = 1 := by
  rw [← L.hilbertBasis_inl k]; exact L.hilbertBasis.orthonormal.1 (Sum.inl k)

/-- Every detail function has unit $L^2([0, 1])$ norm. -/
@[simp]
theorem norm_detail_toLp (n : ℕ)
    (k : Fin (L.baseRank * (2 ^ L.refinementExp - 1) * (2 ^ L.refinementExp) ^ n)) :
    ‖(L.detail n k).toLp 2 unitIccComapMeasure ℝ‖ = 1 := by
  rw [← L.hilbertBasis_inr n k]; exact L.hilbertBasis.orthonormal.1 (Sum.inr ⟨n, k⟩)

/-- Every coarse function satisfies `1 ≤ ‖L.coarse k‖`. -/
theorem one_le_norm_coarse (k : Fin (L.baseRank + L.extraDim)) : 1 ≤ ‖L.coarse k‖ := by
  simpa only [L.norm_coarse_toLp k] using norm_toLp_unitIccComapMeasure_le_norm (L.coarse k)

/-- Every detail function satisfies `1 ≤ ‖L.detail n k‖`. -/
theorem one_le_norm_detail (n : ℕ)
    (k : Fin (L.baseRank * (2 ^ L.refinementExp - 1) * (2 ^ L.refinementExp) ^ n)) :
    1 ≤ ‖L.detail n k‖ := by
  simpa only [L.norm_detail_toLp n k] using norm_toLp_unitIccComapMeasure_le_norm (L.detail n k)

end MultiresolutionLevelBasis

/-! ### 2. Cumulative dimension arithmetic -/

/-- Cumulative dimension $R M^n + E$ of a multiresolution level basis up to level `n`. -/
def cumDim (R E M n : ℕ) : ℕ := R * M ^ n + E

/-- Definitional unfolding of `cumDim`. -/
theorem cumDim_def (R E M n : ℕ) : cumDim R E M n = R * M ^ n + E := by rfl

/-- At level `0`, the cumulative dimension is `R + E`. -/
@[simp, grind =]
theorem cumDim_zero (R E M : ℕ) : cumDim R E M 0 = R + E := by simp [cumDim]

/-- Telescoping step `cumDim R E M (n + 1) = cumDim R E M n + R * (M - 1) * M ^ n` when `1 ≤ M`.
-/
theorem cumDim_succ {R E M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    cumDim R E M (n + 1) = cumDim R E M n + R * (M - 1) * M ^ n := by
  simp only [cumDim]
  calc R * M ^ (n + 1) + E
      = R * (M ^ n * ((M - 1) + 1)) + E := by rw [pow_succ, Nat.sub_add_cancel hM]
    _ = R * M ^ n + E + R * (M - 1) * M ^ n := by ring

/-- `cumDim R E M` is strictly monotone in the level whenever `1 ≤ R` and `2 ≤ M`. -/
theorem cumDim_strictMono {R E M : ℕ} (hR : 1 ≤ R) (hM : 2 ≤ M) :
    StrictMono (cumDim R E M) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [cumDim_succ (by omega)]
  have hpos : 0 < R * (M - 1) * M ^ n :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos (by omega))
  omega

/-- Doubling separation `2 * cumDim R E M n < cumDim R E M (n + 1)` whenever `1 ≤ R`, `E ≤ R`,
and `4 ≤ M`. -/
theorem two_mul_cumDim_lt {R E M : ℕ} (hR : 1 ≤ R) (hE : E ≤ R) (hM : 4 ≤ M) (n : ℕ) :
    2 * cumDim R E M n < cumDim R E M (n + 1) := by
  simp only [cumDim]
  have hRM : R ≤ R * M ^ n := Nat.le_mul_of_pos_right R (Nat.one_le_pow n M (by omega))
  have hmul : 4 * (R * M ^ n) ≤ R * M ^ (n + 1) := by
    rw [pow_succ]
    calc 4 * (R * M ^ n) = R * M ^ n * 4 := by ring
      _ ≤ R * M ^ n * M := Nat.mul_le_mul_left _ hM
      _ = R * (M ^ n * M) := by ring
  omega

/-- Successor form of doubling separation: `2 * cumDim R E M (n + 1) < cumDim R E M (n + 2)`
whenever `1 ≤ R`, `E ≤ R`, and `4 ≤ M`. -/
theorem two_mul_cumDim_succ_lt {R E M : ℕ} (hR : 1 ≤ R) (hE : E ≤ R) (hM : 4 ≤ M) (n : ℕ) :
    2 * cumDim R E M (n + 1) < cumDim R E M (n + 2) :=
  two_mul_cumDim_lt hR hE hM (n + 1)

/-! ### 3. Explicit level-index and dyadic-index bijections -/

private theorem exists_lt_cumDim_succ {R E M : ℕ} (hR : 1 ≤ R) (hM : 2 ≤ M) (i : ℕ) :
    ∃ n : ℕ, i < cumDim R E M (n + 1) :=
  ⟨i, (Nat.lt_succ_self i).trans_le ((cumDim_strictMono hR hM).id_le (i + 1))⟩

private def cumDimLevel {R E M : ℕ} (hR : 1 ≤ R) (hM : 2 ≤ M) (i : ℕ) : ℕ :=
  Nat.find (exists_lt_cumDim_succ (E := E) hR hM i)

private theorem lt_cumDim_cumDimLevel_succ {R E M : ℕ} (hR : 1 ≤ R) (hM : 2 ≤ M) (i : ℕ) :
    i < cumDim R E M (cumDimLevel (E := E) hR hM i + 1) :=
  Nat.find_spec (exists_lt_cumDim_succ (E := E) hR hM i)

private theorem cumDim_cumDimLevel_le {R E M : ℕ} (hR : 1 ≤ R) (hM : 2 ≤ M) {i : ℕ}
    (hi : R + E ≤ i) : cumDim R E M (cumDimLevel (E := E) hR hM i) ≤ i := by
  cases hn : cumDimLevel (E := E) hR hM i with
  | zero => simpa only [cumDim_zero] using hi
  | succ m =>
    have hlt : m < Nat.find (exists_lt_cumDim_succ (E := E) hR hM i) := by
      change m < cumDimLevel (E := E) hR hM i; omega
    exact Nat.le_of_not_lt (Nat.find_min (exists_lt_cumDim_succ (E := E) hR hM i) hlt)

private theorem cumDimLevel_eq_of_mem {R E M : ℕ} (hR : 1 ≤ R) (hM : 2 ≤ M) {i n : ℕ}
    (hlo : cumDim R E M n ≤ i) (hhi : i < cumDim R E M (n + 1)) :
    cumDimLevel (E := E) hR hM i = n := by
  have hmono := cumDim_strictMono (E := E) hR hM
  have hi : R + E ≤ i :=
    ((cumDim_zero R E M).symm.trans_le (hmono.monotone (Nat.zero_le n))).trans hlo
  have h1 := cumDim_cumDimLevel_le (E := E) hR hM hi
  have h2 := lt_cumDim_cumDimLevel_succ (E := E) hR hM i
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := hmono.monotone (show cumDimLevel (E := E) hR hM i + 1 ≤ n by omega); omega
  · have := hmono.monotone (show n + 1 ≤ cumDimLevel (E := E) hR hM i by omega); omega

private theorem two_le_two_pow_of_two_le {K : ℕ} (hK : 2 ≤ K) : 2 ≤ 2 ^ K :=
  (show 2 = 2 ^ 1 by norm_num).trans_le (Nat.pow_le_pow_right (by omega) (by omega))

private theorem sigma_level_ext {K R n₁ n₂ : ℕ}
    {l₁ : Fin (R * (2 ^ K - 1) * (2 ^ K) ^ n₁)} {l₂ : Fin (R * (2 ^ K - 1) * (2 ^ K) ^ n₂)}
    (hn : n₁ = n₂) (hl : l₁.1 = l₂.1) :
    (⟨n₁, l₁⟩ : Σ n : ℕ, Fin (R * (2 ^ K - 1) * (2 ^ K) ^ n)) = ⟨n₂, l₂⟩ := by
  subst hn; exact congrArg (Sigma.mk n₁) (Fin.ext hl)

private theorem sigma_dyadic_ext {J₀ j₁ j₂ : ℕ} {hj₁ : J₀ ≤ j₁} {hj₂ : J₀ ≤ j₂}
    {k₁ : Fin (2 ^ j₁)} {k₂ : Fin (2 ^ j₂)} (hj : j₁ = j₂) (hk : k₁.1 = k₂.1) :
    (⟨⟨j₁, hj₁⟩, k₁⟩ : Σ j : {j : ℕ // J₀ ≤ j}, Fin (2 ^ j.1)) = ⟨⟨j₂, hj₂⟩, k₂⟩ := by
  subst hj; exact congrArg (Sigma.mk (⟨j₁, hj₁⟩ : {j : ℕ // J₀ ≤ j})) (Fin.ext hk)

/-- Explicit bijection between `ℕ` and the $2^K$-refinement level index type
`Fin (R + E) ⊕ (Σ n : ℕ, Fin (R * (2 ^ K - 1) * (2 ^ K) ^ n))`, mapping `i < R + E` to
`Sum.inl ⟨i, _⟩` and `cumDim R E (2 ^ K) n ≤ i < cumDim R E (2 ^ K) (n + 1)` to
`Sum.inr ⟨n, ⟨i - cumDim R E (2 ^ K) n, _⟩⟩`. -/
def levelIndexEquiv (K R E : ℕ) (hK : 2 ≤ K) (hR : 1 ≤ R) :
    ℕ ≃ Fin (R + E) ⊕ (Σ n : ℕ, Fin (R * (2 ^ K - 1) * (2 ^ K) ^ n)) where
  toFun i :=
    if hi : i < R + E then Sum.inl ⟨i, hi⟩
    else
      let hM : 2 ≤ 2 ^ K := two_le_two_pow_of_two_le hK
      let n := cumDimLevel (E := E) hR hM i
      have hlo : cumDim R E (2 ^ K) n ≤ i := cumDim_cumDimLevel_le (E := E) hR hM (by omega)
      have hhi : i < cumDim R E (2 ^ K) (n + 1) := lt_cumDim_cumDimLevel_succ (E := E) hR hM i
      have hsucc := cumDim_succ (R := R) (E := E) (M := 2 ^ K) (by omega) n
      Sum.inr ⟨n, ⟨i - cumDim R E (2 ^ K) n, by omega⟩⟩
  invFun
    | Sum.inl k => k.1
    | Sum.inr ⟨n, l⟩ => cumDim R E (2 ^ K) n + l.1
  left_inv i := by
    by_cases hi : i < R + E
    · simp only [hi, ↓reduceDIte]
    · simp only [hi, ↓reduceDIte]
      have hlo := cumDim_cumDimLevel_le (E := E) hR (two_le_two_pow_of_two_le hK)
        (by omega : R + E ≤ i)
      omega
  right_inv := by
    rintro (k | ⟨n, l⟩)
    · simp only [k.2, ↓reduceDIte]
    · have hM := two_le_two_pow_of_two_le hK
      have hhi : cumDim R E (2 ^ K) n + l.1 < cumDim R E (2 ^ K) (n + 1) := by
        rw [cumDim_succ (by omega)]; exact Nat.add_lt_add_left l.2 _
      have hnot : ¬ (cumDim R E (2 ^ K) n + l.1 < R + E) := by
        have h0 : R + E ≤ cumDim R E (2 ^ K) n := by
          simpa only [cumDim_zero] using
            (cumDim_strictMono (E := E) hR hM).monotone (Nat.zero_le n)
        omega
      have hlev := cumDimLevel_eq_of_mem hR hM (Nat.le_add_right _ l.1) hhi
      simp only [hnot, ↓reduceDIte]
      refine congrArg Sum.inr (sigma_level_ext hlev ?_)
      dsimp only; rw [hlev]; omega

/-- Evaluation of `(levelIndexEquiv K R E hK hR).symm` on coarse indices. -/
@[simp, grind =]
theorem levelIndexEquiv_symm_inl (K R E : ℕ) (hK : 2 ≤ K) (hR : 1 ≤ R) (k : Fin (R + E)) :
    (levelIndexEquiv K R E hK hR).symm (Sum.inl k) = k.1 := by rfl

/-- Evaluation of `(levelIndexEquiv K R E hK hR).symm` on detail indices. -/
@[simp, grind =]
theorem levelIndexEquiv_symm_inr (K R E : ℕ) (hK : 2 ≤ K) (hR : 1 ≤ R) (n : ℕ)
    (l : Fin (R * (2 ^ K - 1) * (2 ^ K) ^ n)) :
    (levelIndexEquiv K R E hK hR).symm (Sum.inr ⟨n, l⟩) = cumDim R E (2 ^ K) n + l.1 := by rfl

/-- Forward evaluation of `levelIndexEquiv` below `R + E`. -/
theorem levelIndexEquiv_apply_of_lt {K R E i : ℕ} (hK : 2 ≤ K) (hR : 1 ≤ R) (hi : i < R + E) :
    levelIndexEquiv K R E hK hR i = Sum.inl ⟨i, hi⟩ :=
  (levelIndexEquiv K R E hK hR).eq_symm_apply.1 rfl

/-- Forward evaluation of `levelIndexEquiv` on the `n`-th level interval
`[cumDim R E (2 ^ K) n, cumDim R E (2 ^ K) (n + 1))`. -/
theorem levelIndexEquiv_apply_of_mem_level {K R E i n : ℕ} (hK : 2 ≤ K) (hR : 1 ≤ R)
    (hlo : cumDim R E (2 ^ K) n ≤ i) (hhi : i < cumDim R E (2 ^ K) (n + 1)) :
    levelIndexEquiv K R E hK hR i =
      Sum.inr ⟨n, ⟨i - cumDim R E (2 ^ K) n, by
        have hsucc := cumDim_succ (R := R) (E := E) (Nat.one_le_two_pow (n := K)) n; omega⟩⟩ := by
  refine (levelIndexEquiv K R E hK hR).eq_symm_apply.1 ?_
  rw [levelIndexEquiv_symm_inr]; dsimp only; omega

/-- Every index `i ≥ R + E` maps under `levelIndexEquiv` into a detail slot `Sum.inr ⟨n, l⟩`
whose level `n` brackets `i`. -/
theorem exists_levelIndexEquiv_inr_of_ge {K R E i : ℕ} (hK : 2 ≤ K) (hR : 1 ≤ R)
    (hi : R + E ≤ i) :
    ∃ (n : ℕ) (l : Fin (R * (2 ^ K - 1) * (2 ^ K) ^ n)),
      levelIndexEquiv K R E hK hR i = Sum.inr ⟨n, l⟩ ∧
        cumDim R E (2 ^ K) n ≤ i ∧ i < cumDim R E (2 ^ K) (n + 1) := by
  have hM := two_le_two_pow_of_two_le hK
  let n := cumDimLevel (E := E) hR hM i
  have hlo : cumDim R E (2 ^ K) n ≤ i := cumDim_cumDimLevel_le (E := E) hR hM hi
  have hhi : i < cumDim R E (2 ^ K) (n + 1) := lt_cumDim_cumDimLevel_succ (E := E) hR hM i
  exact ⟨n, ⟨i - cumDim R E (2 ^ K) n, by
    have hsucc := cumDim_succ (R := R) (E := E) (M := 2 ^ K) (by omega) n; omega⟩,
    levelIndexEquiv_apply_of_mem_level hK hR hlo hhi, hlo, hhi⟩

/-- Explicit bijection between `ℕ` and the dyadic MRA index type
`Fin (2 ^ J₀) ⊕ (Σ j : {j : ℕ // J₀ ≤ j}, Fin (2 ^ j.1))`, mapping `i < 2 ^ J₀` to
`Sum.inl ⟨i, _⟩` and `2 ^ j ≤ i < 2 ^ (j + 1)` (`j = Nat.log 2 i ≥ J₀`) to
`Sum.inr ⟨⟨j, _⟩, ⟨i - 2 ^ j, _⟩⟩`. -/
def dyadicIndexEquiv (J₀ : ℕ) :
    ℕ ≃ Fin (2 ^ J₀) ⊕ (Σ j : {j : ℕ // J₀ ≤ j}, Fin (2 ^ j.1)) where
  toFun i :=
    if hi : i < 2 ^ J₀ then Sum.inl ⟨i, hi⟩
    else
      let j := Nat.log 2 i
      have hj : J₀ ≤ j := Nat.le_log_of_pow_le Nat.one_lt_two (by omega)
      have hne : i ≠ 0 := by have := Nat.two_pow_pos J₀; omega
      have hlo : 2 ^ j ≤ i := Nat.pow_log_le_self 2 hne
      have hhi : i < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two i
      Sum.inr ⟨⟨j, hj⟩, ⟨i - 2 ^ j, by dsimp only; rw [pow_succ] at hhi; omega⟩⟩
  invFun
    | Sum.inl k => k.1
    | Sum.inr ⟨j, k⟩ => 2 ^ j.1 + k.1
  left_inv i := by
    by_cases hi : i < 2 ^ J₀
    · simp only [hi, ↓reduceDIte]
    · simp only [hi, ↓reduceDIte]
      have hlo := Nat.pow_log_le_self 2 (by have := Nat.two_pow_pos J₀; omega : i ≠ 0)
      omega
  right_inv := by
    rintro (k | ⟨⟨j, hj⟩, k⟩)
    · simp only [k.2, ↓reduceDIte]
    · have hpow : 2 ^ J₀ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
      have hk : k.1 < 2 ^ j := k.2
      have hnot : ¬ (2 ^ j + k.1 < 2 ^ J₀) := by omega
      have hlog : Nat.log 2 (2 ^ j + k.1) = j := by
        rw [Nat.log_eq_iff (Or.inr ⟨by omega, by have := Nat.two_pow_pos j; omega⟩)]
        exact ⟨Nat.le_add_right _ _, by rw [pow_succ]; omega⟩
      simp only [hnot, ↓reduceDIte]
      refine congrArg Sum.inr (sigma_dyadic_ext hlog ?_)
      dsimp only; rw [hlog]; omega

/-- Evaluation of `(dyadicIndexEquiv J₀).symm` on coarse indices. -/
@[simp, grind =]
theorem dyadicIndexEquiv_symm_inl (J₀ : ℕ) (k : Fin (2 ^ J₀)) :
    (dyadicIndexEquiv J₀).symm (Sum.inl k) = k.1 := by rfl

/-- Evaluation of `(dyadicIndexEquiv J₀).symm` on detail indices. -/
@[simp, grind =]
theorem dyadicIndexEquiv_symm_inr (J₀ : ℕ) (j : {j : ℕ // J₀ ≤ j}) (k : Fin (2 ^ j.1)) :
    (dyadicIndexEquiv J₀).symm (Sum.inr ⟨j, k⟩) = 2 ^ j.1 + k.1 := by rfl

/-- Forward evaluation of `dyadicIndexEquiv` below `2 ^ J₀`. -/
theorem dyadicIndexEquiv_apply_of_lt {J₀ i : ℕ} (hi : i < 2 ^ J₀) :
    dyadicIndexEquiv J₀ i = Sum.inl ⟨i, hi⟩ :=
  (dyadicIndexEquiv J₀).eq_symm_apply.1 rfl

/-- Forward evaluation of `dyadicIndexEquiv` on the dyadic block `[2 ^ j, 2 ^ (j + 1))`. -/
theorem dyadicIndexEquiv_apply_of_mem_block {J₀ j i : ℕ} (hj : J₀ ≤ j)
    (hlo : 2 ^ j ≤ i) (hhi : i < 2 ^ (j + 1)) :
    dyadicIndexEquiv J₀ i =
      Sum.inr ⟨⟨j, hj⟩, ⟨i - 2 ^ j, by dsimp only; rw [pow_succ] at hhi; omega⟩⟩ := by
  refine (dyadicIndexEquiv J₀).eq_symm_apply.1 ?_
  rw [dyadicIndexEquiv_symm_inr]; dsimp only; omega

/-! ### 4. Conversion to `BoundaryWaveletMRA` -/

private def hilbertBasisReindex {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (b : HilbertBasis ι ℝ E) (e : κ ≃ ι) : HilbertBasis κ ℝ E :=
  HilbertBasis.mk (b.orthonormal.comp _ e.injective) (by
    rw [e.surjective.range_comp b, b.dense_span])

private theorem hilbertBasisReindex_apply {ι κ E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (b : HilbertBasis ι ℝ E) (e : κ ≃ ι) (k : κ) :
    hilbertBasisReindex b e k = b (e k) := by
  rw [hilbertBasisReindex, HilbertBasis.coe_mk, Function.comp_apply]

private theorem rpow_half_eq_sqrt_pow (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    a ^ ((n : ℝ) / 2) = Real.sqrt (a ^ n) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast a n, ← Real.rpow_mul ha, div_eq_mul_inv, one_div]

private theorem refinement_rpow_eq_sqrt (K n : ℕ) :
    ((2 : ℝ) ^ (K : ℝ)) ^ ((n : ℝ) / 2) = Real.sqrt (((2 ^ K : ℕ) : ℝ) ^ n) := by
  rw [rpow_half_eq_sqrt_pow _ (Real.rpow_nonneg zero_le_two _), Real.rpow_natCast, Nat.cast_pow,
    Nat.cast_ofNat]

private theorem reindex_lower_le_upper {m : ℕ} (L : MultiresolutionLevelBasis m) :
    L.lowerConst / Real.sqrt (((L.baseRank : ℝ) + L.extraDim) * (2 : ℝ) ^ L.refinementExp) ≤
      L.upperConst * Real.sqrt (2 / (L.baseRank : ℝ)) := by
  have hR_pos : (0 : ℝ) < L.baseRank := Nat.cast_pos.2 L.one_le_baseRank
  have hM_ge : (4 : ℝ) ≤ (2 : ℝ) ^ L.refinementExp := by exact_mod_cast L.four_le_refinementFactor
  have hdenom_pos : 0 < ((L.baseRank : ℝ) + L.extraDim) * (2 : ℝ) ^ L.refinementExp := by positivity
  have hmul : (L.baseRank : ℝ) * 4 ≤
      ((L.baseRank : ℝ) + L.extraDim) * (2 : ℝ) ^ L.refinementExp :=
    mul_le_mul (le_add_of_nonneg_right (Nat.cast_nonneg _)) hM_ge (by positivity) (by positivity)
  have hprod_ge : (1 : ℝ) ≤
      (2 / (L.baseRank : ℝ)) * (((L.baseRank : ℝ) + L.extraDim) * (2 : ℝ) ^ L.refinementExp) := by
    have h8 : (8 : ℝ) ≤ (2 / (L.baseRank : ℝ)) *
        (((L.baseRank : ℝ) + L.extraDim) * (2 : ℝ) ^ L.refinementExp) :=
      (show (8 : ℝ) = (2 / (L.baseRank : ℝ)) * ((L.baseRank : ℝ) * 4) by field_simp; ring).trans_le
        (mul_le_mul_of_nonneg_left hmul (by positivity))
    linarith
  have hinv_le : 1 / Real.sqrt (((L.baseRank : ℝ) + L.extraDim) * (2 : ℝ) ^ L.refinementExp) ≤
      Real.sqrt (2 / (L.baseRank : ℝ)) := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 hdenom_pos), ← Real.sqrt_mul (by positivity), ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hprod_ge
  rw [← mul_one_div]
  exact mul_le_mul L.lowerConst_le_upperConst hinv_le (by positivity) L.upperConst_pos.le

private theorem reindex_norm_lower {m : ℕ} (L : MultiresolutionLevelBasis m) {j n : ℕ}
    (l : Fin (L.baseRank * (2 ^ L.refinementExp - 1) * (2 ^ L.refinementExp) ^ n))
    (hhi : 2 ^ j < cumDim L.baseRank L.extraDim (2 ^ L.refinementExp) (n + 1)) :
    (L.lowerConst / Real.sqrt (((L.baseRank : ℝ) + L.extraDim) * (2 : ℝ) ^ L.refinementExp)) *
      (2 : ℝ) ^ ((j : ℝ) / 2) ≤ ‖L.detail n l‖ := by
  let M := 2 ^ L.refinementExp
  have hnat : 2 ^ j ≤ (L.baseRank + L.extraDim) * M * M ^ n := by
    have hE := Nat.le_mul_of_pos_right L.extraDim (Nat.one_le_pow (n + 1) M (Nat.two_pow_pos _))
    refine hhi.le.trans ?_
    simp only [cumDim]
    calc L.baseRank * M ^ (n + 1) + L.extraDim
        ≤ L.baseRank * M ^ (n + 1) + L.extraDim * M ^ (n + 1) := Nat.add_le_add_left hE _
      _ = (L.baseRank + L.extraDim) * M * M ^ n := by rw [← add_mul, pow_succ]; ring
  have hreal : (2 : ℝ) ^ j ≤
      (((L.baseRank : ℝ) + L.extraDim) * (2 : ℝ) ^ L.refinementExp) *
        (((2 ^ L.refinementExp : ℕ) : ℝ) ^ n) := by
    have hcast : ((2 ^ j : ℕ) : ℝ) ≤ (((L.baseRank + L.extraDim) * M * M ^ n : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa only [M, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hdenom_pos : 0 < ((L.baseRank : ℝ) + L.extraDim) * (2 : ℝ) ^ L.refinementExp := by
    have : (0 : ℝ) < L.baseRank := Nat.cast_pos.2 L.one_le_baseRank; positivity
  have hdiv : (2 : ℝ) ^ ((j : ℝ) / 2) /
      Real.sqrt (((L.baseRank : ℝ) + L.extraDim) * (2 : ℝ) ^ L.refinementExp) ≤
      ((2 : ℝ) ^ (L.refinementExp : ℝ)) ^ ((n : ℝ) / 2) := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 hdenom_pos), mul_comm, rpow_half_eq_sqrt_pow 2 zero_le_two j,
      refinement_rpow_eq_sqrt, ← Real.sqrt_mul hdenom_pos.le]
    exact Real.sqrt_le_sqrt hreal
  calc (L.lowerConst / Real.sqrt (((L.baseRank : ℝ) + L.extraDim) * (2 : ℝ) ^ L.refinementExp)) *
        (2 : ℝ) ^ ((j : ℝ) / 2)
      = L.lowerConst * ((2 : ℝ) ^ ((j : ℝ) / 2) /
          Real.sqrt (((L.baseRank : ℝ) + L.extraDim) * (2 : ℝ) ^ L.refinementExp)) := by ring
    _ ≤ L.lowerConst * ((2 : ℝ) ^ (L.refinementExp : ℝ)) ^ ((n : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hdiv L.lowerConst_pos.le
    _ ≤ ‖L.detail n l‖ := L.norm_lower n l

private theorem reindex_norm_upper {m : ℕ} (L : MultiresolutionLevelBasis m) {j n : ℕ}
    (l : Fin (L.baseRank * (2 ^ L.refinementExp - 1) * (2 ^ L.refinementExp) ^ n))
    (hlo : cumDim L.baseRank L.extraDim (2 ^ L.refinementExp) n < 2 ^ (j + 1)) :
    ‖L.detail n l‖ ≤
      (L.upperConst * Real.sqrt (2 / (L.baseRank : ℝ))) * (2 : ℝ) ^ ((j : ℝ) / 2) := by
  have hR_pos : (0 : ℝ) < L.baseRank := Nat.cast_pos.2 L.one_le_baseRank
  have hnat : L.baseRank * (2 ^ L.refinementExp) ^ n ≤ 2 * 2 ^ j := by
    simp only [cumDim] at hlo; rw [pow_succ'] at hlo; omega
  have hdiv : ((2 ^ L.refinementExp : ℕ) : ℝ) ^ n ≤ (2 / (L.baseRank : ℝ)) * (2 : ℝ) ^ j := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hR_pos, mul_comm]
    have hcast : ((L.baseRank * (2 ^ L.refinementExp) ^ n : ℕ) : ℝ) ≤ ((2 * 2 ^ j : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hsqrt : ((2 : ℝ) ^ (L.refinementExp : ℝ)) ^ ((n : ℝ) / 2) ≤
      Real.sqrt (2 / (L.baseRank : ℝ)) * (2 : ℝ) ^ ((j : ℝ) / 2) := by
    rw [refinement_rpow_eq_sqrt, rpow_half_eq_sqrt_pow 2 zero_le_two j,
      ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hdiv
  calc ‖L.detail n l‖
      ≤ L.upperConst * ((2 : ℝ) ^ (L.refinementExp : ℝ)) ^ ((n : ℝ) / 2) := L.norm_upper n l
    _ ≤ L.upperConst * (Real.sqrt (2 / (L.baseRank : ℝ)) * (2 : ℝ) ^ ((j : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hsqrt L.upperConst_pos.le
    _ = (L.upperConst * Real.sqrt (2 / (L.baseRank : ℝ))) * (2 : ℝ) ^ ((j : ℝ) / 2) :=
        (mul_assoc _ _ _).symm

private def levelBasisFn {m : ℕ} (L : MultiresolutionLevelBasis m) :
    Fin (L.baseRank + L.extraDim) ⊕
      (Σ n : ℕ, Fin (L.baseRank * (2 ^ L.refinementExp - 1) * (2 ^ L.refinementExp) ^ n)) →
      C(Set.Icc (0 : ℝ) 1, ℝ)
  | Sum.inl k => L.coarse k
  | Sum.inr ⟨n, l⟩ => L.detail n l

private theorem reindex_ncard_support_le {m : ℕ} (L : MultiresolutionLevelBasis m)
    {j : ℕ} (hj : Nat.log 2 (L.baseRank + L.extraDim) + 1 ≤ j) (x : Set.Icc (0 : ℝ) 1) :
    {k : Fin (2 ^ j) |
      levelBasisFn L (levelIndexEquiv L.refinementExp L.baseRank L.extraDim
        L.two_le_refinementExp L.one_le_baseRank (2 ^ j + k.1)) x ≠ 0}.ncard ≤
      2 * L.levelOverlap := by
  have hM4 := L.four_le_refinementFactor
  have hM2 : 2 ≤ 2 ^ L.refinementExp := by omega
  have hRE_lt := Nat.lt_pow_succ_log_self Nat.one_lt_two (L.baseRank + L.extraDim)
  have hpow := Nat.pow_le_pow_right (n := 2) (by omega) hj
  let n₀ := cumDimLevel (E := L.extraDim) L.one_le_baseRank hM2 (2 ^ j)
  have hn₀_lo : cumDim L.baseRank L.extraDim (2 ^ L.refinementExp) n₀ ≤ 2 ^ j :=
    cumDim_cumDimLevel_le (E := L.extraDim) L.one_le_baseRank hM2 (by omega)
  have hn₀_hi : 2 ^ j < cumDim L.baseRank L.extraDim (2 ^ L.refinementExp) (n₀ + 1) :=
    lt_cumDim_cumDimLevel_succ (E := L.extraDim) L.one_le_baseRank hM2 (2 ^ j)
  have hdouble :
      2 * cumDim L.baseRank L.extraDim (2 ^ L.refinementExp) (n₀ + 1) <
        cumDim L.baseRank L.extraDim (2 ^ L.refinementExp) (n₀ + 1 + 1) :=
    two_mul_cumDim_succ_lt L.one_le_baseRank L.extraDim_le_baseRank hM4 n₀
  have hsucc0 := cumDim_succ (R := L.baseRank) (E := L.extraDim)
    (M := 2 ^ L.refinementExp) (by omega) n₀
  have hsucc1 := cumDim_succ (R := L.baseRank) (E := L.extraDim)
    (M := 2 ^ L.refinementExp) (by omega) (n₀ + 1)
  let φ : Fin (2 ^ j) →
      Fin (L.baseRank * (2 ^ L.refinementExp - 1) * (2 ^ L.refinementExp) ^ n₀) ⊕
      Fin (L.baseRank * (2 ^ L.refinementExp - 1) * (2 ^ L.refinementExp) ^ (n₀ + 1)) := fun k ↦
    if hk : 2 ^ j + k.1 < cumDim L.baseRank L.extraDim (2 ^ L.refinementExp) (n₀ + 1) then
      Sum.inl ⟨2 ^ j + k.1 - cumDim L.baseRank L.extraDim (2 ^ L.refinementExp) n₀, by omega⟩
    else
      Sum.inr ⟨2 ^ j + k.1 - cumDim L.baseRank L.extraDim (2 ^ L.refinementExp) (n₀ + 1), by
        have := k.2; omega⟩
  have hφ_inj : Function.Injective φ := fun k₁ k₂ h ↦ by
    dsimp only [φ] at h
    by_cases h1 : 2 ^ j + k₁.1 < cumDim L.baseRank L.extraDim (2 ^ L.refinementExp) (n₀ + 1) <;>
      by_cases h2 : 2 ^ j + k₂.1 < cumDim L.baseRank L.extraDim (2 ^ L.refinementExp) (n₀ + 1) <;>
      simp only [h1, h2, ↓reduceDIte] at h
    · have hv := congrArg Fin.val (Sum.inl.inj h); dsimp only at hv; exact Fin.ext (by omega)
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · have hv := congrArg Fin.val (Sum.inr.inj h); dsimp only at hv; exact Fin.ext (by omega)
  let S : Set (Fin (2 ^ j)) :=
    {k | levelBasisFn L (levelIndexEquiv L.refinementExp L.baseRank L.extraDim
      L.two_le_refinementExp L.one_le_baseRank (2 ^ j + k.1)) x ≠ 0}
  let A₀ : Set (Fin (L.baseRank * (2 ^ L.refinementExp - 1) * (2 ^ L.refinementExp) ^ n₀)) :=
    {l | L.detail n₀ l x ≠ 0}
  let A₁ : Set (Fin (L.baseRank * (2 ^ L.refinementExp - 1) * (2 ^ L.refinementExp) ^ (n₀ + 1))) :=
    {l | L.detail (n₀ + 1) l x ≠ 0}
  have himg : φ '' S ⊆ (Sum.inl '' A₀) ∪ (Sum.inr '' A₁) := by
    rintro _ ⟨k, hkS, rfl⟩
    have hkS' : levelBasisFn L (levelIndexEquiv L.refinementExp L.baseRank L.extraDim
        L.two_le_refinementExp L.one_le_baseRank (2 ^ j + k.1)) x ≠ 0 := hkS
    dsimp only [φ]
    by_cases hk : 2 ^ j + k.1 < cumDim L.baseRank L.extraDim (2 ^ L.refinementExp) (n₀ + 1)
    · simp only [hk, ↓reduceDIte]
      refine Or.inl ⟨⟨2 ^ j + k.1 - cumDim L.baseRank L.extraDim (2 ^ L.refinementExp) n₀,
        by omega⟩, ?_, rfl⟩
      rw [levelIndexEquiv_apply_of_mem_level (E := L.extraDim) L.two_le_refinementExp
        L.one_le_baseRank (n := n₀) (by omega) hk] at hkS'
      exact hkS'
    · simp only [hk, ↓reduceDIte]
      refine Or.inr ⟨⟨2 ^ j + k.1 - cumDim L.baseRank L.extraDim (2 ^ L.refinementExp) (n₀ + 1),
        by have := k.2; omega⟩, ?_, rfl⟩
      rw [levelIndexEquiv_apply_of_mem_level (E := L.extraDim) (i := 2 ^ j + k.1)
        L.two_le_refinementExp L.one_le_baseRank (n := n₀ + 1) (by omega)
        (by have := k.2; omega)] at hkS'
      exact hkS'
  calc S.ncard
      = (φ '' S).ncard := (Set.ncard_image_of_injective S hφ_inj).symm
    _ ≤ ((Sum.inl '' A₀) ∪ (Sum.inr '' A₁)).ncard := Set.ncard_le_ncard himg
    _ ≤ (Sum.inl '' A₀).ncard + (Sum.inr '' A₁).ncard := Set.ncard_union_le _ _
    _ = A₀.ncard + A₁.ncard := by
        rw [Set.ncard_image_of_injective A₀ Sum.inl_injective,
          Set.ncard_image_of_injective A₁ Sum.inr_injective]
    _ ≤ L.levelOverlap + L.levelOverlap :=
        Nat.add_le_add (L.ncard_support_le n₀ x) (L.ncard_support_le (n₀ + 1) x)
    _ = 2 * L.levelOverlap := (two_mul _).symm

/-- Re-index a $2^K$-refinement `MultiresolutionLevelBasis m` into a dyadic
`BoundaryWaveletMRA m` with coarse scale `Nat.log 2 (L.baseRank + L.extraDim) + 1`, preserving all
vanishing polynomial moments on detail wavelets, two-sided $2^{j/2}$ supremum scaling, and
pointwise support overlap at most `2 * L.levelOverlap`. -/
def boundaryWaveletMRAOfMultiresolutionLevels {m : ℕ} (L : MultiresolutionLevelBasis m) :
    BoundaryWaveletMRA m :=
  let J₀ := Nat.log 2 (L.baseRank + L.extraDim) + 1
  let e := (dyadicIndexEquiv J₀).symm.trans
    (levelIndexEquiv L.refinementExp L.baseRank L.extraDim
      L.two_le_refinementExp L.one_le_baseRank)
  have hRE_lt : L.baseRank + L.extraDim < 2 ^ J₀ :=
    Nat.lt_pow_succ_log_self Nat.one_lt_two (L.baseRank + L.extraDim)
  have hc'_pos : 0 <
      L.lowerConst / Real.sqrt (((L.baseRank : ℝ) + L.extraDim) * (2 : ℝ) ^ L.refinementExp) := by
    have : (0 : ℝ) < L.baseRank := Nat.cast_pos.2 L.one_le_baseRank
    exact div_pos L.lowerConst_pos (Real.sqrt_pos.2 (by positivity))
  have hdetail_idx (j : ℕ) (hj : J₀ ≤ j) (k : Fin (2 ^ j)) :
      ∃ (n : ℕ)
        (l : Fin (L.baseRank * (2 ^ L.refinementExp - 1) * (2 ^ L.refinementExp) ^ n)),
        e (Sum.inr ⟨⟨j, hj⟩, k⟩) = Sum.inr ⟨n, l⟩ ∧
          cumDim L.baseRank L.extraDim (2 ^ L.refinementExp) n ≤ 2 ^ j + k.1 ∧
          2 ^ j + k.1 < cumDim L.baseRank L.extraDim (2 ^ L.refinementExp) (n + 1) := by
    have hpow := Nat.pow_le_pow_right (n := 2) (by omega) hj
    simpa only [e, Equiv.trans_apply, dyadicIndexEquiv_symm_inr] using
      exists_levelIndexEquiv_inr_of_ge (E := L.extraDim) L.two_le_refinementExp
        L.one_le_baseRank (by omega : L.baseRank + L.extraDim ≤ 2 ^ j + k.1)
  { coarseScale := J₀
    scaling := fun k ↦ levelBasisFn L (e (Sum.inl k))
    wavelet := fun j hj k ↦ levelBasisFn L (e (Sum.inr ⟨⟨j, hj⟩, k⟩))
    lowerConst :=
      L.lowerConst / Real.sqrt (((L.baseRank : ℝ) + L.extraDim) * (2 : ℝ) ^ L.refinementExp)
    upperConst := L.upperConst * Real.sqrt (2 / (L.baseRank : ℝ))
    lowerConst_pos := hc'_pos
    lowerConst_le_upperConst := reindex_lower_le_upper L
    overlapBound := 2 * L.levelOverlap
    one_le_overlapBound := by have := L.one_le_levelOverlap; omega
    contDiffOn_scaling := fun k ↦ by
      cases e (Sum.inl k) with
      | inl k' => exact L.contDiffOn_coarse k'
      | inr nl => exact L.contDiffOn_detail nl.1 nl.2
    contDiffOn_wavelet := fun j hj k ↦ by
      cases e (Sum.inr ⟨⟨j, hj⟩, k⟩) with
      | inl k' => exact L.contDiffOn_coarse k'
      | inr nl => exact L.contDiffOn_detail nl.1 nl.2
    hilbertBasis := hilbertBasisReindex L.hilbertBasis e
    hilbertBasis_inl := fun k ↦ by
      rw [hilbertBasisReindex_apply]
      cases e (Sum.inl k) with
      | inl k' => exact L.hilbertBasis_inl k'
      | inr nl => exact L.hilbertBasis_inr nl.1 nl.2
    hilbertBasis_inr := fun j k ↦ by
      rw [hilbertBasisReindex_apply]
      cases e (Sum.inr ⟨j, k⟩) with
      | inl k' => exact L.hilbertBasis_inl k'
      | inr nl => exact L.hilbertBasis_inr nl.1 nl.2
    vanishing_moment := fun j hj k d hd ↦ by
      rcases hdetail_idx j hj k with ⟨n, l, heq, -, -⟩
      rw [heq]; exact L.vanishing_moment n l d hd
    norm_lower := fun j hj k ↦ by
      rcases hdetail_idx j hj k with ⟨n, l, heq, -, hhi⟩
      rw [heq]; exact reindex_norm_lower L l (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hhi)
    norm_upper := fun j hj k ↦ by
      rcases hdetail_idx j hj k with ⟨n, l, heq, hlo, -⟩
      rw [heq]
      exact reindex_norm_upper L l (by rw [pow_succ]; have := k.2; omega)
    ncard_support_le := fun j hj x ↦ by
      simpa only [e, Equiv.trans_apply, dyadicIndexEquiv_symm_inr] using
        reindex_ncard_support_le L hj x }

/-- Coarse scale of `boundaryWaveletMRAOfMultiresolutionLevels L`. -/
@[simp]
theorem coarseScale_boundaryWaveletMRAOfMultiresolutionLevels {m : ℕ}
    (L : MultiresolutionLevelBasis m) :
    (boundaryWaveletMRAOfMultiresolutionLevels L).coarseScale =
      Nat.log 2 (L.baseRank + L.extraDim) + 1 := by rfl

/-- Lower supremum-scaling constant of `boundaryWaveletMRAOfMultiresolutionLevels L`. -/
@[simp]
theorem lowerConst_boundaryWaveletMRAOfMultiresolutionLevels {m : ℕ}
    (L : MultiresolutionLevelBasis m) :
    (boundaryWaveletMRAOfMultiresolutionLevels L).lowerConst =
      L.lowerConst /
        Real.sqrt (((L.baseRank : ℝ) + L.extraDim) * (2 : ℝ) ^ L.refinementExp) := by rfl

/-- Upper supremum-scaling constant of `boundaryWaveletMRAOfMultiresolutionLevels L`. -/
@[simp]
theorem upperConst_boundaryWaveletMRAOfMultiresolutionLevels {m : ℕ}
    (L : MultiresolutionLevelBasis m) :
    (boundaryWaveletMRAOfMultiresolutionLevels L).upperConst =
      L.upperConst * Real.sqrt (2 / (L.baseRank : ℝ)) := by rfl

/-- Overlap bound of `boundaryWaveletMRAOfMultiresolutionLevels L`. -/
@[simp]
theorem overlapBound_boundaryWaveletMRAOfMultiresolutionLevels {m : ℕ}
    (L : MultiresolutionLevelBasis m) :
    (boundaryWaveletMRAOfMultiresolutionLevels L).overlapBound = 2 * L.levelOverlap := by rfl

/-- Every detail wavelet of `boundaryWaveletMRAOfMultiresolutionLevels L` is an original detail
function `L.detail n l` whose level `n` brackets the linear index `2 ^ j + k.1`. -/
theorem wavelet_boundaryWaveletMRAOfMultiresolutionLevels_eq_detail {m : ℕ}
    (L : MultiresolutionLevelBasis m) (j : ℕ)
    (hj : (boundaryWaveletMRAOfMultiresolutionLevels L).coarseScale ≤ j) (k : Fin (2 ^ j)) :
    ∃ (n : ℕ)
      (l : Fin (L.baseRank * (2 ^ L.refinementExp - 1) * (2 ^ L.refinementExp) ^ n)),
      (boundaryWaveletMRAOfMultiresolutionLevels L).wavelet j hj k = L.detail n l ∧
        cumDim L.baseRank L.extraDim (2 ^ L.refinementExp) n ≤ 2 ^ j + k.1 ∧
        2 ^ j + k.1 < cumDim L.baseRank L.extraDim (2 ^ L.refinementExp) (n + 1) := by
  have hj' : Nat.log 2 (L.baseRank + L.extraDim) + 1 ≤ j := hj
  have hRE_lt := Nat.lt_pow_succ_log_self Nat.one_lt_two (L.baseRank + L.extraDim)
  have hpow := Nat.pow_le_pow_right (n := 2) (by omega) hj'
  rcases exists_levelIndexEquiv_inr_of_ge (E := L.extraDim) L.two_le_refinementExp
      L.one_le_baseRank (by omega : L.baseRank + L.extraDim ≤ 2 ^ j + k.1) with
      ⟨n, l, heq, hlo, hhi⟩
  refine ⟨n, l, ?_, hlo, hhi⟩
  unfold boundaryWaveletMRAOfMultiresolutionLevels
  dsimp only
  rw [Equiv.trans_apply, dyadicIndexEquiv_symm_inr, heq]
  rfl

end PaperLib.MeasureTheory
