module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Approximation

/-!
# ReLU Hat Partitions of Unity, Zero-Preserving Products, and Architecture Padding

This module provides the foundational partition-of-unity, zero-preserving multiplication, and
uniform-architecture padding primitives for everywhere-uniform deep ReLU approximation:

1. **Univariate and tensor-product ReLU hat functions**: `hatReluFun`, its depth-2 width-3 ReLU
   realization `ANN.hat1DRelu`, exact 1D partitions of unity `sum_range_hatReluFun_eq_one` and
   `sum_fin_hatReluFun_eq_one`, grid vertices `gridPoint`, multivariate hat basis `multiHatFun`,
   exact multivariate partition of unity `sum_multiHatFun_eq_one`, local support radius
   `norm_sub_gridPoint_le_of_multiHatFun_ne_zero`, and active-cell sparsity
   `card_filter_multiHatFun_ne_zero_le` (`≤ 2^z`).
2. **Zero-preserving symmetric Yarotsky multiplication and unit-interval product networks**:
   `ANN.symAbsSumDiff`, `ANN.symMulRelu`, `ANN.symClipMulUnit`, `ANN.symProdUnitRelu`, together with
   accuracy bounds (`ANN.abs_realizeAt_symMulRelu_sub_le`, `ANN.realizeAt_symProdUnitRelu_spec`)
   and exact vanishing on zero inputs (`ANN.realizeAt_symMulRelu_eq_zero_of_left_zero`,
   `ANN.realizeAt_symMulRelu_eq_zero_of_right_zero`,
   `ANN.realizeAt_symProdUnitRelu_eq_zero_of_exists_zero`), ensuring that inactive partition cells
   contribute identically zero without clipping artifacts.
3. **Uniform-width and uniform-depth architecture padding**: `ANN.padUniformWidthDepth` and
   `ANN.padUniformWidthDepthGen`, padding arbitrary ReLU networks to prescribed depth `D` and
   constant hidden width `W` while preserving `inDim`, `outDim`, and `realize relu`.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace NeuralNetwork

/-! ### Univariate and Multivariate ReLU Hat Functions -/

/-- Univariate piecewise-linear ReLU hat function
`hatReluFun t = relu (t + 1) - 2 * relu t + relu (t - 1)`. -/
def hatReluFun (t : ℝ) : ℝ := relu (t + 1) - 2 * relu t + relu (t - 1)

lemma hatReluFun_def (t : ℝ) :
    hatReluFun t = relu (t + 1) - 2 * relu t + relu (t - 1) := rfl

/-- Closed-form expression `hatReluFun t = max (1 - |t|) 0`. -/
theorem hatReluFun_eq_max_one_sub_abs (t : ℝ) : hatReluFun t = max (1 - |t|) 0 := by
  rw [hatReluFun, relu_def, relu_def, relu_def]
  rcases le_total t (-1) with h1 | h1
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
      abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
  · rcases le_total t 0 with h2 | h2
    · rw [max_eq_left (by linarith), max_eq_right h2, max_eq_right (by linarith),
        abs_of_nonpos h2, max_eq_left (by linarith)]; ring
    · rcases le_total t 1 with h3 | h3
      · rw [max_eq_left (by linarith), max_eq_left h2, max_eq_right (by linarith),
          abs_of_nonneg h2, max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_left h2, max_eq_left (by linarith),
          abs_of_nonneg h2, max_eq_right (by linarith)]; ring

lemma hatReluFun_nonneg (t : ℝ) : 0 ≤ hatReluFun t := by
  rw [hatReluFun_eq_max_one_sub_abs]; exact le_max_right _ _

lemma hatReluFun_le_one (t : ℝ) : hatReluFun t ≤ 1 := by
  rw [hatReluFun_eq_max_one_sub_abs]; exact max_le (sub_le_self 1 (abs_nonneg t)) zero_le_one

lemma abs_hatReluFun_le_one (t : ℝ) : |hatReluFun t| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hatReluFun_nonneg t], hatReluFun_le_one t⟩

/-- Compact support of `hatReluFun`: vanishes whenever `1 ≤ |t|`. -/
theorem hatReluFun_eq_zero_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : hatReluFun t = 0 := by
  rw [hatReluFun_eq_max_one_sub_abs]; exact max_eq_right (sub_nonpos.mpr ht)

/-- Linear tent formula on `[-1, 1]`: `hatReluFun t = 1 - |t|` whenever `|t| ≤ 1`. -/
theorem hatReluFun_eq_one_sub_abs {t : ℝ} (ht : |t| ≤ 1) : hatReluFun t = 1 - |t| := by
  rw [hatReluFun_eq_max_one_sub_abs]; exact max_eq_left (sub_nonneg.mpr ht)

@[simp, grind =] lemma hatReluFun_zero : hatReluFun 0 = 1 := by
  simp [hatReluFun_eq_max_one_sub_abs]

/-- `hatReluFun` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_hatReluFun : LipschitzWith 1 hatReluFun := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, hatReluFun_eq_max_one_sub_abs]
  calc |max (1 - |x|) 0 - max (1 - |y|) 0| ≤ |(1 - |x|) - (1 - |y|)| :=
        abs_max_sub_max_le_abs _ _ 0
    _ = |(|y| - |x|)| := by ring_nf
    _ ≤ |y - x| := abs_abs_sub_abs_le_abs_sub y x
    _ = |x - y| := abs_sub_comm y x

namespace ANN

/-- Depth-2, width-3 chain realizing `x ↦ hatReluFun (scale * x - shift)` under `relu`. -/
def hat1DReluChain (scale shift : ℝ) : ANNChain 1 1 :=
  ANNChain.cons
    ⟨Matrix.of fun _ _ ↦ scale, ![(-shift + 1 : ℝ), -shift, -shift - 1]⟩
    (ANNChain.single ⟨Matrix.of fun _ (j : Fin 3) ↦ (![1, -2, 1] : Fin 3 → ℝ) j, 0⟩)

/-- Depth-2, width-3 ReLU network realizing `x ↦ hatReluFun (scale * x - shift)`. -/
def hat1DRelu (scale shift : ℝ) : ANN := ANN.mk 1 1 (hat1DReluChain scale shift)

@[simp, grind =] lemma inDim_hat1DRelu (s t : ℝ) : (hat1DRelu s t).inDim = 1 := rfl

@[simp, grind =] lemma outDim_hat1DRelu (s t : ℝ) : (hat1DRelu s t).outDim = 1 := rfl

@[simp, grind =] lemma length_hat1DRelu (s t : ℝ) : (hat1DRelu s t).length = 2 := rfl

@[simp, grind =] lemma maxHiddenWidth_hat1DRelu (scale shift : ℝ) :
    (hat1DRelu scale shift).maxHiddenWidth = 3 := by
  rw [maxHiddenWidth_def, length_hat1DRelu]
  have hset : Finset.Ico 1 2 = {1} := by decide
  rw [hset, Finset.sup_singleton]; rfl

lemma hasPosDims_hat1DRelu (scale shift : ℝ) : (hat1DRelu scale shift).HasPosDims := by
  change (hat1DReluChain scale shift).HasPosDims; simp [hat1DReluChain]

/-- Exact realization of `ANN.hat1DRelu scale shift` under `relu`. -/
theorem realizeAt_hat1DRelu (scale shift : ℝ) (x : Fin 1 → ℝ) :
    (hat1DRelu scale shift).realizeAt relu
        (inDim_hat1DRelu scale shift) (outDim_hat1DRelu scale shift) x 0 =
      hatReluFun (scale * x 0 - shift) := by
  change (hat1DReluChain scale shift).realize relu x 0 = _
  simp only [hat1DReluChain, ANNChain.realize_cons, ANNChain.realize_single,
    AffineLayer.eval_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_one,
    Matrix.of_apply, Pi.add_apply, Pi.zero_apply, multidimAct_apply, Fin.isValue, hatReluFun]
  rw [show (![(1 : ℝ), -2, 1] 0) = 1 from rfl, show (![(1 : ℝ), -2, 1] 1) = -2 from rfl,
    show (![(1 : ℝ), -2, 1] 2) = 1 from rfl,
    show (![(-shift + 1 : ℝ), -shift, -shift - 1] 0) = -shift + 1 from rfl,
    show (![(-shift + 1 : ℝ), -shift, -shift - 1] 1) = -shift from rfl,
    show (![(-shift + 1 : ℝ), -shift, -shift - 1] 2) = -shift - 1 from rfl]; ring

end ANN

/-- **Exact 1D ReLU Hat Partition of Unity** on `[0, 1]`: for every `N ≥ 1` and `u ∈ [0, 1]`,
`∑ m ∈ Finset.range (N + 1), hatReluFun (N * u - m) = 1`. -/
theorem sum_range_hatReluFun_eq_one {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ∑ m ∈ Finset.range (N + 1), hatReluFun ((N : ℝ) * u - (m : ℝ)) = 1 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set k : ℕ := min (Nat.floor ((N : ℝ) * u)) (N - 1)
  have hk_lt : k < N := by omega
  have hk_le_nu : (k : ℝ) ≤ (N : ℝ) * u :=
    le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le (mul_nonneg (le_of_lt hNpos) hu.1))
  have hnu_le_k1 : (N : ℝ) * u ≤ (k : ℝ) + 1 := by
    by_cases hfl : Nat.floor ((N : ℝ) * u) ≤ N - 1
    · rw [show k = Nat.floor ((N : ℝ) * u) from min_eq_left hfl]
      exact le_of_lt (Nat.lt_floor_add_one _)
    · rw [show (k : ℝ) + 1 = (N : ℝ) by exact_mod_cast (by omega : k + 1 = N)]; nlinarith [hu.2]
  have hvanish : ∀ m ∈ Finset.range (N + 1), m ∉ ({k, k + 1} : Finset ℕ) →
      hatReluFun ((N : ℝ) * u - (m : ℝ)) = 0 := fun m _ hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    apply hatReluFun_eq_zero_of_one_le_abs
    by_cases hmk : m < k
    · have : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ k)
      exact le_trans (by linarith) (le_abs_self _)
    · have : (k : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ m)
      exact le_trans (by linarith) (neg_le_abs _)
  rw [← Finset.sum_subset (fun m hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)) hvanish,
    Finset.sum_pair (by omega),
    hatReluFun_eq_one_sub_abs (abs_le.mpr ⟨by linarith, by linarith⟩),
    hatReluFun_eq_one_sub_abs (by rw [abs_le]; push_cast; exact ⟨by linarith, by linarith⟩),
    abs_of_nonneg (by linarith), abs_of_nonpos (by push_cast; linarith)]
  push_cast; ring

/-- `Fin (N + 1)`-indexed form of the exact 1D ReLU hat partition of unity on `[0, 1]`. -/
theorem sum_fin_hatReluFun_eq_one {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ∑ m : Fin (N + 1), hatReluFun ((N : ℝ) * u - (m : ℝ)) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ hatReluFun ((N : ℝ) * u - (m : ℝ)))]
  exact sum_range_hatReluFun_eq_one hN hu

/-- At any real number `y`, at most two indices `m : Fin (N + 1)` satisfy
`hatReluFun (y - m) ≠ 0`. -/
theorem card_filter_hatReluFun_ne_zero_le (N : ℕ) (y : ℝ) :
    (Finset.univ.filter (fun m : Fin (N + 1) ↦ hatReluFun (y - (m : ℝ)) ≠ 0)).card ≤ 2 := by
  set S := Finset.univ.filter (fun m : Fin (N + 1) ↦ hatReluFun (y - (m : ℝ)) ≠ 0)
  rcases S.eq_empty_or_nonempty with hS | hne
  · simp [hS]
  · set m₀ := S.min' hne
    have hm₀ : |y - (m₀ : ℝ)| < 1 := by
      by_contra hle; push Not at hle
      exact (Finset.mem_filter.mp (S.min'_mem hne)).2 (hatReluFun_eq_zero_of_one_le_abs hle)
    have hsub : S.image Fin.val ⊆ ({m₀.val, m₀.val + 1} : Finset ℕ) := by
      intro k hk; rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
      have hm1 : |y - (m : ℝ)| < 1 := by
        by_contra hle; push Not at hle
        exact (Finset.mem_filter.mp hm).2 (hatReluFun_eq_zero_of_one_le_abs hle)
      have h1 : y - 1 < (m₀ : ℝ) := by linarith [(abs_lt.mp hm₀).2]
      have h2 : (m : ℝ) < y + 1 := by linarith [(abs_lt.mp hm1).1]
      have hnat : m.val < m₀.val + 2 := by exact_mod_cast (by linarith : (m.val : ℝ) < m₀.val + 2)
      have hle_nat : m₀.val ≤ m.val := S.min'_le m hm
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    calc S.card = (S.image Fin.val).card :=
          (Finset.card_image_of_injective S Fin.val_injective).symm
      _ ≤ ({m₀.val, m₀.val + 1} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two

/-- Grid vertex `((m j : ℝ) / N)_j` in `EuclideanSpace ℝ (Fin z)` indexed by
`m : Fin z → Fin (N + 1)`. -/
noncomputable def gridPoint {z : ℕ} (N : ℕ) (m : Fin z → Fin (N + 1)) :
    EuclideanSpace ℝ (Fin z) :=
  WithLp.toLp 2 (fun j : Fin z ↦ ((m j : ℕ) : ℝ) / (N : ℝ))

@[simp, grind =] lemma gridPoint_apply {z : ℕ} (N : ℕ) (m : Fin z → Fin (N + 1)) (j : Fin z) :
    gridPoint N m j = ((m j : ℕ) : ℝ) / (N : ℝ) := rfl

/-- Every grid vertex `gridPoint N m` (`1 ≤ N`) lies in `unitCube z`. -/
theorem gridPoint_mem_unitCube {z N : ℕ} (hN : 1 ≤ N) (m : Fin z → Fin (N + 1)) :
    gridPoint N m ∈ unitCube z := fun j ↦ by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  exact ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hNpos),
    (div_le_one hNpos).mpr (by exact_mod_cast Nat.lt_succ_iff.mp (m j).isLt)⟩

/-- Tensor-product multivariate ReLU hat basis function
`multiHatFun N m x = ∏ j : Fin z, hatReluFun (N * x j - m j)`. -/
def multiHatFun {z : ℕ} (N : ℕ) (m : Fin z → Fin (N + 1)) (x : EuclideanSpace ℝ (Fin z)) : ℝ :=
  ∏ j : Fin z, hatReluFun ((N : ℝ) * x j - (m j : ℝ))

lemma multiHatFun_def {z : ℕ} (N : ℕ) (m : Fin z → Fin (N + 1)) (x : EuclideanSpace ℝ (Fin z)) :
    multiHatFun N m x = ∏ j : Fin z, hatReluFun ((N : ℝ) * x j - (m j : ℝ)) := rfl

lemma multiHatFun_nonneg {z : ℕ} (N : ℕ) (m : Fin z → Fin (N + 1))
    (x : EuclideanSpace ℝ (Fin z)) : 0 ≤ multiHatFun N m x :=
  Finset.prod_nonneg fun _ _ ↦ hatReluFun_nonneg _

lemma multiHatFun_le_one {z : ℕ} (N : ℕ) (m : Fin z → Fin (N + 1))
    (x : EuclideanSpace ℝ (Fin z)) : multiHatFun N m x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ hatReluFun_nonneg _) (fun _ _ ↦ hatReluFun_le_one _)

/-- **Exact Multivariate ReLU Hat Partition of Unity** on `unitCube z`: for every `N ≥ 1` and
`x ∈ unitCube z`, `∑ m : Fin z → Fin (N + 1), multiHatFun N m x = 1`. -/
theorem sum_multiHatFun_eq_one {z N : ℕ} (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin z)}
    (hx : x ∈ unitCube z) :
    ∑ m : Fin z → Fin (N + 1), multiHatFun N m x = 1 := by
  simp only [multiHatFun]
  rw [← Fintype.prod_sum (fun (j : Fin z) (k : Fin (N + 1)) ↦
    hatReluFun ((N : ℝ) * x j - (k : ℝ)))]
  exact Finset.prod_eq_one fun j _ ↦ sum_fin_hatReluFun_eq_one hN (hx j)

/-- Euclidean support radius bound: if `1 ≤ N` and `multiHatFun N m x ≠ 0`, then
`‖x - gridPoint N m‖ ≤ √z / N`. -/
theorem norm_sub_gridPoint_le_of_multiHatFun_ne_zero {z N : ℕ} (hN : 1 ≤ N)
    {m : Fin z → Fin (N + 1)} {x : EuclideanSpace ℝ (Fin z)}
    (hm : multiHatFun N m x ≠ 0) :
    ‖x - gridPoint N m‖ ≤ Real.sqrt (z : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hcoord : ∀ j : Fin z, |x j - gridPoint N m j| ≤ 1 / (N : ℝ) := fun j ↦ by
    have hj_ne : hatReluFun ((N : ℝ) * x j - (m j : ℝ)) ≠ 0 := fun hj0 ↦
      hm (Finset.prod_eq_zero (Finset.mem_univ j) hj0)
    have habs : |(N : ℝ) * x j - (m j : ℝ)| < 1 := by
      by_contra hle; push Not at hle; exact hj_ne (hatReluFun_eq_zero_of_one_le_abs hle)
    have heq : (N : ℝ) * x j - (m j : ℝ) = (N : ℝ) * (x j - gridPoint N m j) := by
      rw [gridPoint_apply]; have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos; field_simp [hNne]
    rw [heq, abs_mul, abs_of_pos hNpos, mul_comm] at habs
    exact le_of_lt ((lt_div_iff₀ hNpos).mpr habs)
  have hsq : ‖x - gridPoint N m‖ ^ 2 ≤ (z : ℝ) / ((N : ℝ) ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin z, ‖(x - gridPoint N m) j‖ ^ 2
        ≤ ∑ _j : Fin z, (1 / (N : ℝ)) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
      _ = (z : ℝ) / ((N : ℝ) ^ 2) := by simp; ring
  calc ‖x - gridPoint N m‖
      = Real.sqrt (‖x - gridPoint N m‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((z : ℝ) / ((N : ℝ) ^ 2)) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (z : ℝ) / (N : ℝ) := by
        rw [Real.sqrt_div (Nat.cast_nonneg z), Real.sqrt_sq (le_of_lt hNpos)]

/-- At any point `x`, at most `2^z` grid indices `m : Fin z → Fin (N + 1)` have
`multiHatFun N m x ≠ 0`. -/
theorem card_filter_multiHatFun_ne_zero_le (z N : ℕ) (x : EuclideanSpace ℝ (Fin z)) :
    (Finset.univ.filter (fun m : Fin z → Fin (N + 1) ↦ multiHatFun N m x ≠ 0)).card ≤ 2 ^ z := by
  let S : Fin z → Finset (Fin (N + 1)) := fun j ↦
    Finset.univ.filter (fun k : Fin (N + 1) ↦ hatReluFun ((N : ℝ) * x j - (k : ℝ)) ≠ 0)
  have hsub : Finset.univ.filter (fun m : Fin z → Fin (N + 1) ↦ multiHatFun N m x ≠ 0) ⊆
      Fintype.piFinset S := fun m hm ↦ Fintype.mem_piFinset.mpr fun j ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hj0 ↦
      (Finset.mem_filter.mp hm).2 (Finset.prod_eq_zero (Finset.mem_univ j) hj0)⟩
  calc (Finset.univ.filter (fun m : Fin z → Fin (N + 1) ↦ multiHatFun N m x ≠ 0)).card
      ≤ (Fintype.piFinset S).card := Finset.card_le_card hsub
    _ = ∏ j : Fin z, (S j).card := Fintype.card_piFinset S
    _ ≤ ∏ _j : Fin z, 2 := by
        gcongr with j; exact card_filter_hatReluFun_ne_zero_le N ((N : ℝ) * x j)
    _ = 2 ^ z := by simp

/-! ### Symmetric Multiplication and Unit-Interval Product Networks -/

namespace ANN

/-- Dimension-transported realization of a binary parallelization `Φ₁.parallel₂ Φ₂ h`. -/
theorem realizeAt_parallel₂ (Φ₁ Φ₂ : ANN) (h : Φ₁.length = Φ₂.length) (a : ℝ → ℝ)
    {m₁ n₁ m₂ n₂ : ℕ} (hin₁ : Φ₁.inDim = m₁) (hout₁ : Φ₁.outDim = n₁)
    (hin₂ : Φ₂.inDim = m₂) (hout₂ : Φ₂.outDim = n₂)
    (x₁ : Fin m₁ → ℝ) (x₂ : Fin m₂ → ℝ) :
    (Φ₁.parallel₂ Φ₂ h).realizeAt a
        ((inDim_parallel₂ Φ₁ Φ₂ h).trans (congrArg₂ (· + ·) hin₁ hin₂))
        ((outDim_parallel₂ Φ₁ Φ₂ h).trans (congrArg₂ (· + ·) hout₁ hout₂))
        (Fin.append x₁ x₂) =
      Fin.append (Φ₁.realizeAt a hin₁ hout₁ x₁) (Φ₂.realizeAt a hin₂ hout₂ x₂) := by
  subst hin₁; subst hout₁; subst hin₂; subst hout₂
  exact realize_parallel₂ Φ₁ Φ₂ h a x₁ x₂

private lemma sym_relu_add_relu_neg (t : ℝ) : relu t + relu (-t) = |t| := by
  rw [relu_def, relu_def]
  rcases le_total 0 t with ht | ht
  · rw [max_eq_left ht, max_eq_right (by linarith), add_zero, abs_of_nonneg ht]
  · rw [max_eq_right ht, max_eq_left (by linarith), zero_add, abs_of_nonpos ht]

/-- Depth-2, width-4 ReLU network realizing
`(x, y) ↦ (|(2 * B)⁻¹ * (x + y)|, |(2 * B)⁻¹ * (x - y)|)`. -/
noncomputable def symAbsSumDiff (B : ℝ) : ANN :=
  ANN.mk 2 2
    (ANNChain.cons
      ⟨Matrix.of fun (i : Fin 4) (j : Fin 2) ↦
        if i = 0 then (2 * B)⁻¹
        else if i = 1 then -(2 * B)⁻¹
        else if i = 2 then (if j = 0 then (2 * B)⁻¹ else -(2 * B)⁻¹)
        else (if j = 0 then -(2 * B)⁻¹ else (2 * B)⁻¹),
       0⟩
      (ANNChain.single
        ⟨Matrix.of fun (i : Fin 2) (j : Fin 4) ↦
          if i = 0 then (if j = 0 ∨ j = 1 then 1 else 0)
          else (if j = 2 ∨ j = 3 then 1 else 0),
         0⟩))

@[simp, grind =] lemma inDim_symAbsSumDiff (B : ℝ) : (symAbsSumDiff B).inDim = 2 := rfl

@[simp, grind =] lemma outDim_symAbsSumDiff (B : ℝ) : (symAbsSumDiff B).outDim = 2 := rfl

@[simp, grind =] lemma length_symAbsSumDiff (B : ℝ) : (symAbsSumDiff B).length = 2 := rfl

@[simp, grind =] lemma maxHiddenWidth_symAbsSumDiff (B : ℝ) :
    (symAbsSumDiff B).maxHiddenWidth = 4 := by
  rw [maxHiddenWidth_def, length_symAbsSumDiff]
  have hset : Finset.Ico 1 2 = {1} := by decide
  rw [hset, Finset.sup_singleton]; rfl

/-- Exact realization formula for `ANN.symAbsSumDiff B` under `relu`. -/
theorem realizeAt_symAbsSumDiff (B : ℝ) (v : Fin 2 → ℝ) :
    (symAbsSumDiff B).realizeAt relu (inDim_symAbsSumDiff B) (outDim_symAbsSumDiff B) v 0 =
      |(2 * B)⁻¹ * (v 0 + v 1)| ∧
    (symAbsSumDiff B).realizeAt relu (inDim_symAbsSumDiff B) (outDim_symAbsSumDiff B) v 1 =
      |(2 * B)⁻¹ * (v 0 - v 1)| := by
  have hpos1 : (2 * B)⁻¹ * v 0 + (2 * B)⁻¹ * v 1 = (2 * B)⁻¹ * (v 0 + v 1) := by ring
  have hneg1 : -(2 * B)⁻¹ * v 0 + -(2 * B)⁻¹ * v 1 = -((2 * B)⁻¹ * (v 0 + v 1)) := by ring
  have hpos2 : (2 * B)⁻¹ * v 0 + -(2 * B)⁻¹ * v 1 = (2 * B)⁻¹ * (v 0 - v 1) := by ring
  have hneg2 : -(2 * B)⁻¹ * v 0 + (2 * B)⁻¹ * v 1 = -((2 * B)⁻¹ * (v 0 - v 1)) := by ring
  constructor
  · change (symAbsSumDiff B).realize relu v (0 : Fin 2) = _
    simp only [symAbsSumDiff, realize_mk, ANNChain.realize_cons, ANNChain.realize_single,
      AffineLayer.eval_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two,
      Matrix.of_apply, Pi.add_apply, Pi.zero_apply, multidimAct_apply, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, true_or, or_true, or_self, one_mul, zero_mul, add_zero]
    rw [hpos1, hneg1, sym_relu_add_relu_neg]
  · change (symAbsSumDiff B).realize relu v (1 : Fin 2) = _
    simp only [symAbsSumDiff, realize_mk, ANNChain.realize_cons, ANNChain.realize_single,
      AffineLayer.eval_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two,
      Matrix.of_apply, Pi.add_apply, Pi.zero_apply, multidimAct_apply, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, true_or, or_true, or_self, one_mul, zero_mul, zero_add, add_zero]
    rw [hpos2, hneg2, sym_relu_add_relu_neg]

/-- Symmetric Yarotsky ReLU multiplication network `ℝ² → ℝ¹` of depth `m + 2` and hidden width
`≤ 10`, built from `symAbsSumDiff`, parallel `yarotskySquareRelu` branches, and a linear readout,
vanishing identically whenever either input coordinate is zero. -/
noncomputable def symMulRelu (B : ℝ) (m : ℕ) : ANN :=
  let readout : ANN :=
    matrixANN (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then B ^ 2 else -(B ^ 2))
  let sqPair : ANN := (yarotskySquareRelu m).parallel₂ (yarotskySquareRelu m) rfl
  (readout.comp sqPair (by rw [inDim_matrixANN, outDim_parallel₂, outDim_yarotskySquareRelu])).comp
    (symAbsSumDiff B)
    (by rw [inDim_comp, inDim_parallel₂, inDim_yarotskySquareRelu, outDim_symAbsSumDiff])

@[simp, grind =] lemma inDim_symMulRelu (B : ℝ) (m : ℕ) : (symMulRelu B m).inDim = 2 := rfl

@[simp, grind =] lemma outDim_symMulRelu (B : ℝ) (m : ℕ) : (symMulRelu B m).outDim = 1 := rfl

@[simp, grind =] lemma length_symMulRelu (B : ℝ) (m : ℕ) :
    (symMulRelu B m).length = m + 2 := by
  rw [symMulRelu, length_comp, length_comp, length_matrixANN, length_parallel₂,
    length_yarotskySquareRelu, length_symAbsSumDiff]
  omega

lemma maxHiddenWidth_symMulRelu_le (B : ℝ) (m : ℕ) :
    (symMulRelu B m).maxHiddenWidth ≤ 10 := by
  rw [symMulRelu, maxHiddenWidth_comp, maxHiddenWidth_comp, maxHiddenWidth_matrixANN, zero_max]
  refine max_le ?_ (by rw [maxHiddenWidth_symAbsSumDiff]; omega)
  exact le_trans (maxHiddenWidth_parallel₂_le (yarotskySquareRelu m) (yarotskySquareRelu m) rfl)
    (by have h := maxHiddenWidth_yarotskySquareRelu_le m; omega)

private lemma realizeAt_symMulRelu_eq (B : ℝ) (m : ℕ) (v : Fin 2 → ℝ) :
    let a : ℝ := |(2 * B)⁻¹ * (v 0 + v 1)|
    let b : ℝ := |(2 * B)⁻¹ * (v 0 - v 1)|
    (symMulRelu B m).realizeAt relu (inDim_symMulRelu B m) (outDim_symMulRelu B m) v 0 =
      B ^ 2 * ((yarotskySquareRelu m).realizeAt relu
          (inDim_yarotskySquareRelu m) (outDim_yarotskySquareRelu m) ![a] 0 -
        (yarotskySquareRelu m).realizeAt relu
          (inDim_yarotskySquareRelu m) (outDim_yarotskySquareRelu m) ![b] 0) := by
  intro a b
  let W : Matrix (Fin 1) (Fin 2) ℝ :=
    Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then B ^ 2 else -(B ^ 2)
  let readout : ANN := matrixANN W
  let sqPair : ANN := (yarotskySquareRelu m).parallel₂ (yarotskySquareRelu m) rfl
  have h12 : readout.inDim = sqPair.outDim := by
    rw [inDim_matrixANN, outDim_parallel₂, outDim_yarotskySquareRelu]
  have h23 : (readout.comp sqPair h12).inDim = (symAbsSumDiff B).outDim := by
    rw [inDim_comp, inDim_parallel₂, inDim_yarotskySquareRelu, outDim_symAbsSumDiff]
  have hcomp1 := realizeAt_comp (readout.comp sqPair h12) (symAbsSumDiff B) h23 relu
    (inDim_symAbsSumDiff B) (outDim_symAbsSumDiff B)
    (by rw [inDim_comp, inDim_parallel₂, inDim_yarotskySquareRelu]) (outDim_comp _ _ _) v
  have hcomp2 := realizeAt_comp readout sqPair h12 relu
    (by rw [inDim_parallel₂, inDim_yarotskySquareRelu])
    (by rw [outDim_parallel₂, outDim_yarotskySquareRelu])
    (inDim_matrixANN W) (outDim_matrixANN W)
    ((symAbsSumDiff B).realizeAt relu (inDim_symAbsSumDiff B) (outDim_symAbsSumDiff B) v)
  have hpair_in : (symAbsSumDiff B).realizeAt relu
      (inDim_symAbsSumDiff B) (outDim_symAbsSumDiff B) v = Fin.append ![a] ![b] := by
    obtain ⟨h0, h1⟩ := realizeAt_symAbsSumDiff B v
    ext i; fin_cases i
    · change _ = Fin.append ![a] ![b] (Fin.castAdd 1 (0 : Fin 1))
      rw [Fin.append_left]; exact h0
    · change _ = Fin.append ![a] ![b] (Fin.natAdd 1 (0 : Fin 1))
      rw [Fin.append_right]; exact h1
  have hpar := realizeAt_parallel₂ (yarotskySquareRelu m) (yarotskySquareRelu m) rfl relu
    (inDim_yarotskySquareRelu m) (outDim_yarotskySquareRelu m)
    (inDim_yarotskySquareRelu m) (outDim_yarotskySquareRelu m) ![a] ![b]
  have hfull :
      (symMulRelu B m).realizeAt relu (inDim_symMulRelu B m) (outDim_symMulRelu B m) v =
        readout.realizeAt relu (inDim_matrixANN W) (outDim_matrixANN W)
          (Fin.append
            ((yarotskySquareRelu m).realizeAt relu
              (inDim_yarotskySquareRelu m) (outDim_yarotskySquareRelu m) ![a])
            ((yarotskySquareRelu m).realizeAt relu
              (inDim_yarotskySquareRelu m) (outDim_yarotskySquareRelu m) ![b])) := by
    refine hcomp1.trans (hcomp2.trans ?_)
    rw [hpair_in, hpar]
  rw [congrFun hfull 0]
  have hmat :
      ∀ w : Fin 2 → ℝ,
        readout.realizeAt relu (inDim_matrixANN W) (outDim_matrixANN W) w 0 =
          B ^ 2 * w 0 - B ^ 2 * w 1 := fun w ↦ by
    simp [realizeAt_apply, readout, W, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
  rw [hmat]
  have hleft :
      Fin.append
          ((yarotskySquareRelu m).realizeAt relu
            (inDim_yarotskySquareRelu m) (outDim_yarotskySquareRelu m) ![a])
          ((yarotskySquareRelu m).realizeAt relu
            (inDim_yarotskySquareRelu m) (outDim_yarotskySquareRelu m) ![b]) 0 =
        (yarotskySquareRelu m).realizeAt relu
          (inDim_yarotskySquareRelu m) (outDim_yarotskySquareRelu m) ![a] 0 := by
    rw [show (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) from rfl, Fin.append_left]
  have hright :
      Fin.append
          ((yarotskySquareRelu m).realizeAt relu
            (inDim_yarotskySquareRelu m) (outDim_yarotskySquareRelu m) ![a])
          ((yarotskySquareRelu m).realizeAt relu
            (inDim_yarotskySquareRelu m) (outDim_yarotskySquareRelu m) ![b]) 1 =
        (yarotskySquareRelu m).realizeAt relu
          (inDim_yarotskySquareRelu m) (outDim_yarotskySquareRelu m) ![b] 0 := by
    rw [show (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) from Fin.ext (by simp), Fin.append_right]
  rw [hleft, hright]; ring

/-- `ANN.symMulRelu B m` outputs `0` identically when its first input is `0`. -/
theorem realizeAt_symMulRelu_eq_zero_of_left_zero (B : ℝ) (m : ℕ) (y : ℝ) :
    (symMulRelu B m).realizeAt relu (inDim_symMulRelu B m) (outDim_symMulRelu B m)
      ![0, y] 0 = 0 := by
  rw [realizeAt_symMulRelu_eq]; simp [abs_neg]

/-- `ANN.symMulRelu B m` outputs `0` identically when its second input is `0`. -/
theorem realizeAt_symMulRelu_eq_zero_of_right_zero (B : ℝ) (m : ℕ) (x : ℝ) :
    (symMulRelu B m).realizeAt relu (inDim_symMulRelu B m) (outDim_symMulRelu B m)
      ![x, 0] 0 = 0 := by
  rw [realizeAt_symMulRelu_eq]; simp

/-- Uniform approximation error of `ANN.symMulRelu B m` on `[-B, B]^2` for `0 < B`. -/
theorem abs_realizeAt_symMulRelu_sub_le {B : ℝ} (hB : 0 < B) (m : ℕ) {x y : ℝ}
    (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |(symMulRelu B m).realizeAt relu (inDim_symMulRelu B m) (outDim_symMulRelu B m) ![x, y] 0 -
        x * y| ≤ 2 * B ^ 2 * (4⁻¹ : ℝ) ^ (m + 1) := by
  set a : ℝ := |(2 * B)⁻¹ * (x + y)|
  set b : ℝ := |(2 * B)⁻¹ * (x - y)|
  have ha : a ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨abs_nonneg _, ?_⟩
    dsimp only [a]
    rw [abs_mul, abs_inv, abs_of_pos (by linarith : 0 < 2 * B), inv_mul_le_one₀ (by linarith)]
    exact le_trans (abs_add_le x y) (by linarith)
  have hb : b ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨abs_nonneg _, ?_⟩
    dsimp only [b]
    rw [abs_mul, abs_inv, abs_of_pos (by linarith : 0 < 2 * B), inv_mul_le_one₀ (by linarith)]
    exact le_trans (abs_sub x y) (by linarith)
  have hpol : B ^ 2 * (a ^ 2 - b ^ 2) = x * y := by
    have hBne : B ≠ 0 := ne_of_gt hB
    simp only [a, b, sq_abs, mul_pow, inv_pow]; field_simp; ring
  rw [realizeAt_symMulRelu_eq]
  change |B ^ 2 * ((yarotskySquareRelu m).realizeAt relu
      (inDim_yarotskySquareRelu m) (outDim_yarotskySquareRelu m) ![a] 0 -
    (yarotskySquareRelu m).realizeAt relu
      (inDim_yarotskySquareRelu m) (outDim_yarotskySquareRelu m) ![b] 0) - x * y| ≤ _
  rw [← hpol]
  set sa := (yarotskySquareRelu m).realizeAt relu
    (inDim_yarotskySquareRelu m) (outDim_yarotskySquareRelu m) ![a] 0
  set sb := (yarotskySquareRelu m).realizeAt relu
    (inDim_yarotskySquareRelu m) (outDim_yarotskySquareRelu m) ![b] 0
  have hdiff : B ^ 2 * (sa - sb) - B ^ 2 * (a ^ 2 - b ^ 2) =
      B ^ 2 * ((sa - a ^ 2) - (sb - b ^ 2)) := by ring
  rw [hdiff, abs_mul, abs_of_nonneg (sq_nonneg B)]
  have hea := abs_realizeAt_yarotskySquareRelu_sub_le m ha
  have heb := abs_realizeAt_yarotskySquareRelu_sub_le m hb
  calc B ^ 2 * |(sa - a ^ 2) - (sb - b ^ 2)|
      ≤ B ^ 2 * ((4⁻¹ : ℝ) ^ (m + 1) + (4⁻¹ : ℝ) ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left (le_trans (abs_sub _ _) (add_le_add hea heb)) (sq_nonneg B)
    _ = 2 * B ^ 2 * (4⁻¹ : ℝ) ^ (m + 1) := by ring

/-- Clipped unit-interval binary ReLU multiplication network `clipRelu 1 • symMulRelu 1 m`. -/
noncomputable def symClipMulUnit (m : ℕ) : ANN :=
  (clipRelu 1).comp (symMulRelu 1 m) (by rw [inDim_clipRelu, outDim_symMulRelu])

@[simp, grind =] lemma inDim_symClipMulUnit (m : ℕ) : (symClipMulUnit m).inDim = 2 := rfl

@[simp, grind =] lemma outDim_symClipMulUnit (m : ℕ) : (symClipMulUnit m).outDim = 1 := rfl

@[simp, grind =] lemma length_symClipMulUnit (m : ℕ) : (symClipMulUnit m).length = m + 3 := by
  rw [symClipMulUnit, length_comp, length_clipRelu, length_symMulRelu]; omega

lemma maxHiddenWidth_symClipMulUnit_le (m : ℕ) : (symClipMulUnit m).maxHiddenWidth ≤ 10 := by
  rw [symClipMulUnit, maxHiddenWidth_comp, maxHiddenWidth_clipRelu]
  exact max_le (by omega) (maxHiddenWidth_symMulRelu_le 1 m)

lemma realizeAt_symClipMulUnit (m : ℕ) (v : Fin 2 → ℝ) :
    (symClipMulUnit m).realizeAt relu (inDim_symClipMulUnit m) (outDim_symClipMulUnit m) v 0 =
      (clipRelu 1).realizeAt relu (inDim_clipRelu 1) (outDim_clipRelu 1)
        ((symMulRelu 1 m).realizeAt relu (inDim_symMulRelu 1 m) (outDim_symMulRelu 1 m) v) 0 := by
  dsimp only [symClipMulUnit]
  exact congrFun (realizeAt_comp (clipRelu 1) (symMulRelu 1 m) _ relu
    (inDim_symMulRelu 1 m) (outDim_symMulRelu 1 m) (inDim_clipRelu 1) (outDim_clipRelu 1) v) 0

lemma realizeAt_symClipMulUnit_eq_zero_of_zero (m : ℕ) {x y : ℝ} (hxy : x = 0 ∨ y = 0) :
    (symClipMulUnit m).realizeAt relu (inDim_symClipMulUnit m) (outDim_symClipMulUnit m)
      ![x, y] 0 = 0 := by
  rw [realizeAt_symClipMulUnit]
  have hmul : (symMulRelu 1 m).realizeAt relu
      (inDim_symMulRelu 1 m) (outDim_symMulRelu 1 m) ![x, y] = ![0] := by
    ext i; fin_cases i; rcases hxy with rfl | rfl
    · exact realizeAt_symMulRelu_eq_zero_of_left_zero 1 m y
    · exact realizeAt_symMulRelu_eq_zero_of_right_zero 1 m x
  rw [hmul, realizeAt_clipRelu zero_le_one ![0]]; norm_num

/-- Auxiliary dimension-indexed constructor for `symProdUnitRelu`. -/
noncomputable def symProdUnitReluAux : (j : ℕ) → ℕ → {Φ : ANN // Φ.inDim = j ∧ Φ.outDim = 1}
  | 0, _ => ⟨affineANN (0 : Matrix (Fin 1) (Fin 0) ℝ) (fun _ ↦ 1), rfl, rfl⟩
  | 1, _ => ⟨matrixANN (1 : Matrix (Fin 1) (Fin 1) ℝ), rfl, rfl⟩
  | j + 2, m =>
    let prev := symProdUnitReluAux (j + 1) m
    let par := prev.1.parallel₂ (idReluIter 1 (prev.1.length - 1))
      (by rw [length_idReluIter]; have := prev.1.one_le_length; omega)
    let net := (symClipMulUnit m).comp par
      (by rw [inDim_symClipMulUnit, outDim_parallel₂, prev.2.2, outDim_idReluIter])
    ⟨net, by rw [inDim_comp, inDim_parallel₂, prev.2.1, inDim_idReluIter], rfl⟩

/-- Iterated `j`-fold unit-interval ReLU product network approximating
`(x₀, ..., x_{j-1}) ↦ ∏ i, x i` on `[-1, 1]^j`, with output clipped to `[-1, 1]`,
depth `≤ j * (m + 2) + 1`, hidden width `≤ 2 * j + 10`, and exact vanishing whenever at least
one input coordinate is zero (`1 ≤ j`). -/
noncomputable def symProdUnitRelu (j m : ℕ) : ANN := (symProdUnitReluAux j m).1

@[simp, grind =] lemma inDim_symProdUnitRelu (j m : ℕ) : (symProdUnitRelu j m).inDim = j :=
  (symProdUnitReluAux j m).2.1

@[simp, grind =] lemma outDim_symProdUnitRelu (j m : ℕ) : (symProdUnitRelu j m).outDim = 1 :=
  (symProdUnitReluAux j m).2.2

/-- Depth upper bound for `ANN.symProdUnitRelu j m`:
`(symProdUnitRelu j m).length ≤ j * (m + 2) + 1`. -/
theorem length_symProdUnitRelu_le : ∀ j m, (symProdUnitRelu j m).length ≤ j * (m + 2) + 1
  | 0, _ => by simp [symProdUnitRelu, symProdUnitReluAux]
  | 1, _ => by simp [symProdUnitRelu, symProdUnitReluAux]
  | j + 2, m => by
    have ih := length_symProdUnitRelu_le (j + 1) m
    have h1 := (symProdUnitRelu (j + 1) m).one_le_length
    dsimp only [symProdUnitRelu, symProdUnitReluAux]
    rw [length_comp, length_parallel₂, length_symClipMulUnit]
    have hmul : (j + 2) * (m + 2) + 1 = ((j + 1) * (m + 2) + 1) + (m + 2) := by ring
    change (m + 3) + (symProdUnitRelu (j + 1) m).length - 1 ≤ _
    omega

/-- Hidden-width upper bound for `ANN.symProdUnitRelu j m`:
`(symProdUnitRelu j m).maxHiddenWidth ≤ 2 * j + 10`. -/
theorem maxHiddenWidth_symProdUnitRelu_le :
    ∀ j m, (symProdUnitRelu j m).maxHiddenWidth ≤ 2 * j + 10
  | 0, _ => by simp [symProdUnitRelu, symProdUnitReluAux]
  | 1, _ => by simp [symProdUnitRelu, symProdUnitReluAux]
  | j + 2, m => by
    have ih := maxHiddenWidth_symProdUnitRelu_le (j + 1) m
    dsimp only [symProdUnitRelu, symProdUnitReluAux]
    rw [maxHiddenWidth_comp]
    refine max_le (le_trans (maxHiddenWidth_symClipMulUnit_le m) (by omega)) ?_
    have hpar := maxHiddenWidth_parallel₂_le (symProdUnitRelu (j + 1) m)
      (idReluIter 1 ((symProdUnitRelu (j + 1) m).length - 1))
      (by rw [length_idReluIter]; have := (symProdUnitRelu (j + 1) m).one_le_length; omega)
    have hid := maxHiddenWidth_idReluIter_le 1 ((symProdUnitRelu (j + 1) m).length - 1)
    exact le_trans hpar (by change (symProdUnitRelu (j + 1) m).maxHiddenWidth + _ ≤ _; omega)

private lemma realizeAt_symProdUnitRelu_succ_succ (j m : ℕ) (x : Fin (j + 2) → ℝ) :
    let xInit : Fin (j + 1) → ℝ := fun i ↦ x i.castSucc
    let xLast : ℝ := x (Fin.last (j + 1))
    let p : ℝ := (symProdUnitRelu (j + 1) m).realizeAt relu
      (inDim_symProdUnitRelu (j + 1) m) (outDim_symProdUnitRelu (j + 1) m) xInit 0
    (symProdUnitRelu (j + 2) m).realizeAt relu
        (inDim_symProdUnitRelu (j + 2) m) (outDim_symProdUnitRelu (j + 2) m) x 0 =
      (symClipMulUnit m).realizeAt relu
        (inDim_symClipMulUnit m) (outDim_symClipMulUnit m) ![p, xLast] 0 := by
  intro xInit xLast p
  let prev := symProdUnitRelu (j + 1) m
  let idNet := idReluIter 1 (prev.length - 1)
  have hlen : prev.length = idNet.length := by
    rw [length_idReluIter]; have := prev.one_le_length; omega
  have hdim : (symClipMulUnit m).inDim = (prev.parallel₂ idNet hlen).outDim := by
    rw [inDim_symClipMulUnit, outDim_parallel₂, outDim_symProdUnitRelu, outDim_idReluIter]
  have happ : x = Fin.append xInit ![xLast] := by
    ext i; refine Fin.lastCases ?_ (fun i₁ ↦ ?_) i
    · have hlast : Fin.last (j + 1) = Fin.natAdd (j + 1) (0 : Fin 1) := Fin.ext (by simp)
      rw [hlast, Fin.append_right]; rfl
    · have hcast : i₁.castSucc = Fin.castAdd 1 i₁ := Fin.ext (by simp)
      rw [hcast, Fin.append_left]; simp [xInit, hcast]
  have hcomp := realizeAt_comp (symClipMulUnit m) (prev.parallel₂ idNet hlen) hdim relu
    ((inDim_parallel₂ prev idNet hlen).trans
      (congrArg₂ (· + ·) (inDim_symProdUnitRelu (j + 1) m) (inDim_idReluIter 1 _)))
    ((outDim_parallel₂ prev idNet hlen).trans
      (congrArg₂ (· + ·) (outDim_symProdUnitRelu (j + 1) m) (outDim_idReluIter 1 _)))
    (inDim_symClipMulUnit m) (outDim_symClipMulUnit m) x
  have hpar := realizeAt_parallel₂ prev idNet hlen relu
    (inDim_symProdUnitRelu (j + 1) m) (outDim_symProdUnitRelu (j + 1) m)
    (inDim_idReluIter 1 (prev.length - 1)) (outDim_idReluIter 1 (prev.length - 1))
    xInit ![xLast]
  have hid : idNet.realizeAt relu
      (inDim_idReluIter 1 (prev.length - 1)) (outDim_idReluIter 1 (prev.length - 1)) ![xLast] =
      ![xLast] :=
    realize_idReluIter 1 (prev.length - 1) ![xLast]
  have hvec :
      Fin.append (prev.realizeAt relu (inDim_symProdUnitRelu (j + 1) m)
        (outDim_symProdUnitRelu (j + 1) m) xInit) ![xLast] = ![p, xLast] := by
    ext k; fin_cases k <;> rfl
  have hstep :
      (symProdUnitRelu (j + 2) m).realizeAt relu
          (inDim_symProdUnitRelu (j + 2) m) (outDim_symProdUnitRelu (j + 2) m) x =
        ((symClipMulUnit m).comp (prev.parallel₂ idNet hlen) hdim).realizeAt relu
          ((inDim_comp _ _ _).trans ((inDim_parallel₂ prev idNet hlen).trans
            (congrArg₂ (· + ·) (inDim_symProdUnitRelu (j + 1) m) (inDim_idReluIter 1 _))))
          (outDim_symClipMulUnit m) x :=
    rfl
  rw [congrFun hstep 0, congrFun hcomp 0]
  conv_lhs => rw [happ]
  rw [hpar, hid, hvec]

private lemma abs_prod_le_one_aux : ∀ {j : ℕ} (x : Fin j → ℝ),
    (∀ i, |x i| ≤ 1) → |∏ i : Fin j, x i| ≤ 1
  | 0, _, _ => by simp
  | j + 1, x, hx => by
    rw [Fin.prod_univ_castSucc, abs_mul]
    have ih := abs_prod_le_one_aux (fun i : Fin j ↦ x i.castSucc) (fun i ↦ hx i.castSucc)
    calc |∏ i : Fin j, x i.castSucc| * |x (Fin.last j)|
        ≤ 1 * 1 := mul_le_mul ih (hx (Fin.last j)) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Accuracy and range bound for `ANN.symProdUnitRelu j m` on `[-1, 1]^j`. -/
theorem realizeAt_symProdUnitRelu_spec :
    ∀ (j m : ℕ) (x : Fin j → ℝ), (∀ i, |x i| ≤ 1) →
      |(symProdUnitRelu j m).realizeAt relu
          (inDim_symProdUnitRelu j m) (outDim_symProdUnitRelu j m) x 0| ≤ 1 ∧
      |(symProdUnitRelu j m).realizeAt relu
          (inDim_symProdUnitRelu j m) (outDim_symProdUnitRelu j m) x 0 - ∏ i : Fin j, x i| ≤
        (j : ℝ) * (2 * (4⁻¹ : ℝ) ^ (m + 1))
  | 0, m, x, _ => by
    have h0 : (symProdUnitRelu 0 m).realizeAt relu
        (inDim_symProdUnitRelu 0 m) (outDim_symProdUnitRelu 0 m) x 0 = 1 := by
      simp [symProdUnitRelu, symProdUnitReluAux]
    rw [h0]; simp
  | 1, m, x, hx => by
    have h1 : (symProdUnitRelu 1 m).realizeAt relu
        (inDim_symProdUnitRelu 1 m) (outDim_symProdUnitRelu 1 m) x 0 = x 0 := by
      simp [symProdUnitRelu, symProdUnitReluAux]
    rw [h1]; refine ⟨hx 0, ?_⟩; rw [Fin.prod_univ_one, sub_self, abs_zero]; positivity
  | j + 2, m, x, hx => by
    let xInit : Fin (j + 1) → ℝ := fun i ↦ x i.castSucc
    let xLast : ℝ := x (Fin.last (j + 1))
    have hxInit : ∀ i, |xInit i| ≤ 1 := fun i ↦ hx i.castSucc
    have hxLast : |xLast| ≤ 1 := hx (Fin.last (j + 1))
    obtain ⟨ihBnd, ihErr⟩ := realizeAt_symProdUnitRelu_spec (j + 1) m xInit hxInit
    set p : ℝ := (symProdUnitRelu (j + 1) m).realizeAt relu
      (inDim_symProdUnitRelu (j + 1) m) (outDim_symProdUnitRelu (j + 1) m) xInit 0
    set P : ℝ := ∏ i : Fin (j + 1), xInit i
    have hProd : ∏ i : Fin (j + 2), x i = P * xLast := Fin.prod_univ_castSucc x
    have hPBnd : |P| ≤ 1 := abs_prod_le_one_aux xInit hxInit
    have hPfull : |P * xLast| ≤ 1 := by
      rw [abs_mul]
      calc |P| * |xLast| ≤ 1 * 1 := mul_le_mul hPBnd hxLast (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    rw [realizeAt_symProdUnitRelu_succ_succ, realizeAt_symClipMulUnit, hProd]
    refine ⟨abs_realizeAt_clipRelu_le zero_le_one _, ?_⟩
    set mv := (symMulRelu 1 m).realizeAt relu
      (inDim_symMulRelu 1 m) (outDim_symMulRelu 1 m) ![p, xLast]
    have hclip := abs_realizeAt_clipRelu_sub_le zero_le_one mv hPfull
    have hmul := abs_realizeAt_symMulRelu_sub_le zero_lt_one m ihBnd hxLast
    have htri : |mv 0 - P * xLast| ≤ |mv 0 - p * xLast| + |p - P| * |xLast| := by
      calc |mv 0 - P * xLast|
          = |(mv 0 - p * xLast) + (p - P) * xLast| := by ring_nf
        _ ≤ |mv 0 - p * xLast| + |(p - P) * xLast| := abs_add_le _ _
        _ = |mv 0 - p * xLast| + |p - P| * |xLast| := by rw [abs_mul]
    have hstep1 : |p - P| * |xLast| ≤ ((j + 1 : ℕ) : ℝ) * (2 * (4⁻¹ : ℝ) ^ (m + 1)) :=
      le_trans (mul_le_of_le_one_right (abs_nonneg _) hxLast) ihErr
    calc |(clipRelu 1).realizeAt relu (inDim_clipRelu 1) (outDim_clipRelu 1) mv 0 - P * xLast|
        ≤ |mv 0 - P * xLast| := hclip
      _ ≤ 2 * 1 ^ 2 * (4⁻¹ : ℝ) ^ (m + 1) +
            ((j + 1 : ℕ) : ℝ) * (2 * (4⁻¹ : ℝ) ^ (m + 1)) := le_trans htri (add_le_add hmul hstep1)
      _ = ((j + 2 : ℕ) : ℝ) * (2 * (4⁻¹ : ℝ) ^ (m + 1)) := by push_cast; ring

/-- `ANN.symProdUnitRelu j m` (`1 ≤ j`) evaluates identically to `0` whenever at least one
input coordinate vanishes. -/
theorem realizeAt_symProdUnitRelu_eq_zero_of_exists_zero :
    ∀ {j : ℕ} (_hj : 1 ≤ j) (m : ℕ) (x : Fin j → ℝ), (∃ i : Fin j, x i = 0) →
      (symProdUnitRelu j m).realizeAt relu
          (inDim_symProdUnitRelu j m) (outDim_symProdUnitRelu j m) x 0 = 0
  | 0, hj, _, _, _ => absurd hj (by omega)
  | 1, _, m, x, ⟨i, hi⟩ => by
    fin_cases i; simpa [symProdUnitRelu, symProdUnitReluAux] using hi
  | j + 2, _, m, x, ⟨i, hi⟩ => by
    let xInit : Fin (j + 1) → ℝ := fun i₁ ↦ x i₁.castSucc
    let xLast : ℝ := x (Fin.last (j + 1))
    rw [realizeAt_symProdUnitRelu_succ_succ]
    apply realizeAt_symClipMulUnit_eq_zero_of_zero m
    exact Fin.lastCases Or.inr (fun i₁ hcast ↦
      Or.inl (realizeAt_symProdUnitRelu_eq_zero_of_exists_zero (by omega) m xInit ⟨i₁, hcast⟩)) i hi

end ANN

/-! ### Uniform-Width and Uniform-Depth Architecture Padding -/

namespace AffineLayer

/-- Zero-pad the input dimension of an `AffineLayer i o` from `i` to `W` (`i ≤ W`). -/
def padIn {i o : ℕ} (L : AffineLayer i o) (W : ℕ) (_hi : i ≤ W) : AffineLayer W o where
  weight := Matrix.of fun r j ↦ if h : j.val < i then L.weight r ⟨j.val, h⟩ else 0
  bias := L.bias

/-- Zero-pad the output dimension of an `AffineLayer i o` from `o` to `W` (`o ≤ W`). -/
def padOut {i o : ℕ} (L : AffineLayer i o) (W : ℕ) (_ho : o ≤ W) : AffineLayer i W where
  weight := Matrix.of fun r j ↦ if h : r.val < o then L.weight ⟨r.val, h⟩ j else 0
  bias := fun r ↦ if h : r.val < o then L.bias ⟨r.val, h⟩ else 0

lemma eval_padIn_eq {i o W : ℕ} (L : AffineLayer i o) (hi : i ≤ W) (y : Fin W → ℝ)
    (_hy : ∀ j : Fin W, i ≤ j.val → y j = 0) :
    (L.padIn W hi).eval y = L.eval (fun q : Fin i ↦ y ⟨q.val, lt_of_lt_of_le q.isLt hi⟩) := by
  ext r; simp only [eval_apply, padIn, Matrix.mulVec, dotProduct, Matrix.of_apply]; congr 1
  have h1 : (∑ j : Fin W, (if h : j.val < i then L.weight r ⟨j.val, h⟩ else 0) * y j) =
      ∑ k ∈ Finset.range W,
        if h : k < W then (if h' : k < i then L.weight r ⟨k, h'⟩ else 0) * y ⟨k, h⟩ else 0 :=
    Finset.sum_bij (fun j _ ↦ j.val) (fun j _ ↦ Finset.mem_range.mpr j.isLt)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ ↦ by simp [j.isLt])
  have h2 : (∑ q : Fin i, L.weight r q * y ⟨q.val, lt_of_lt_of_le q.isLt hi⟩) =
      ∑ k ∈ Finset.range i,
        if h : k < i then L.weight r ⟨k, h⟩ * y ⟨k, lt_of_lt_of_le h hi⟩ else 0 :=
    Finset.sum_bij (fun q _ ↦ q.val) (fun q _ ↦ Finset.mem_range.mpr q.isLt)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
      (fun q _ ↦ by simp [q.isLt])
  rw [h1, h2, ← Finset.sum_subset (Finset.range_mono hi)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk; simp [hk, lt_of_lt_of_le hk hi]
  · intro k hk hki; rw [Finset.mem_range] at hk hki; simp [hk, hki]

end AffineLayer

/-- Support and nonnegativity invariant preserved across padded ReLU hidden layers. -/
@[reducible] def SupportedNonneg (W i : ℕ) (y : Fin W → ℝ) : Prop :=
  (∀ j : Fin W, 0 ≤ y j) ∧ (∀ j : Fin W, i ≤ j.val → y j = 0)

lemma supportedNonneg_relu_padOut {i o : ℕ} (W : ℕ) (L : AffineLayer i o) (ho : o ≤ W)
    (x : Fin i → ℝ) :
    let z := multidimAct relu ((L.padOut W ho).eval x)
    SupportedNonneg W o z ∧
      (fun q : Fin o ↦ z ⟨q.val, lt_of_lt_of_le q.isLt ho⟩) = multidimAct relu (L.eval x) := by
  intro z; refine ⟨⟨fun j ↦ relu_nonneg _, fun j hj ↦ ?_⟩, ?_⟩
  · have hjnot : ¬ (j.val < o) := by omega
    simp [z, AffineLayer.padOut, AffineLayer.eval_def, Matrix.mulVec, dotProduct, hjnot]
  · ext q; simp [z, AffineLayer.padOut, AffineLayer.eval_def, Matrix.mulVec, dotProduct, q.isLt]

namespace ANNChain

/-- Identity affine layer `x ↦ x` on `ℝ^W`. -/
def idLayer (W : ℕ) : AffineLayer W W := ⟨(1 : Matrix (Fin W) (Fin W) ℝ), 0⟩

lemma multidimAct_relu_idLayer {W : ℕ} {y : Fin W → ℝ} (hy : ∀ j : Fin W, 0 ≤ y j) :
    multidimAct relu ((idLayer W).eval y) = y := by
  ext j; rw [idLayer, AffineLayer.eval_def, Matrix.one_mulVec]; simp [relu_eq_self_of_nonneg (hy j)]

/-- Prepend `k` identity layers `idLayer W` to a chain `c : ANNChain W n`. -/
def prependIdLayers (W : ℕ) : ℕ → {n : ℕ} → ANNChain W n → ANNChain W n
  | 0, _, c => c
  | k + 1, _, c => cons (idLayer W) (prependIdLayers W k c)

@[simp, grind =] lemma length_prependIdLayers (W : ℕ) :
    ∀ (k : ℕ) {n : ℕ} (c : ANNChain W n), (prependIdLayers W k c).length = c.length + k
  | 0, _, _ => rfl
  | k + 1, _, c => by simp [prependIdLayers, length_prependIdLayers W k c]; omega

lemma dimAt_prependIdLayers_of_lt (W : ℕ) :
    ∀ (k : ℕ) {n : ℕ} (c : ANNChain W n) {j : ℕ},
      (∀ i < c.length, c.dimAt i = W) → j < c.length + k →
      (prependIdLayers W k c).dimAt j = W
  | 0, _, c, j, hc, hj => hc j hj
  | k + 1, _, c, 0, _, _ => rfl
  | k + 1, _, c, j + 1, hc, hj => dimAt_prependIdLayers_of_lt W k c hc (by omega)

lemma realize_prependIdLayers (W : ℕ) :
    ∀ (k : ℕ) {n : ℕ} (c : ANNChain W n) {y : Fin W → ℝ},
      (∀ j : Fin W, 0 ≤ y j) → (prependIdLayers W k c).realize relu y = c.realize relu y
  | 0, _, _, _, _ => rfl
  | k + 1, _, c, y, hy => by
      rw [prependIdLayers, realize_cons, multidimAct_relu_idLayer hy]
      exact realize_prependIdLayers W k c hy

lemma inner_dimAt_le {W i k n : ℕ} (head : AffineLayer i k) (tail : ANNChain k n)
    (hdim : ∀ j < (cons head tail).length, (cons head tail).dimAt j ≤ W) :
    ∀ j < tail.length, tail.dimAt j ≤ W := fun j hj ↦ hdim (j + 1) (by simp; omega)

/-- Pad interior layers of `c : ANNChain i n` to width `W` and insert `extra` identity layers
before the final layer. -/
def padInnerDepth (W extra : ℕ) :
    {i n : ℕ} → (c : ANNChain i n) → (∀ j < c.length, c.dimAt j ≤ W) → ANNChain W n
  | _, _, single L, hdim => prependIdLayers W extra (single (L.padIn W (hdim 0 (by simp))))
  | _, _, cons head tail, hdim =>
      cons ((head.padIn W (hdim 0 (by simp))).padOut W
          (hdim 1 (by simp [ANNChain.length_pos tail])))
        (padInnerDepth W extra tail (inner_dimAt_le head tail hdim))

lemma length_padInnerDepth (W extra : ℕ) :
    ∀ {i n : ℕ} (c : ANNChain i n) (hdim : ∀ j < c.length, c.dimAt j ≤ W),
      (padInnerDepth W extra c hdim).length = c.length + extra
  | _, _, single L, hdim => by
      dsimp only [padInnerDepth]; rw [length_prependIdLayers, length_single, length_single]
  | _, _, cons head tail, hdim => by
      dsimp only [padInnerDepth]
      rw [length_cons, length_padInnerDepth W extra tail (inner_dimAt_le head tail hdim),
        length_cons]; omega

lemma dimAt_padInnerDepth_of_lt (W extra : ℕ) :
    ∀ {i n : ℕ} (c : ANNChain i n) (hdim : ∀ j < c.length, c.dimAt j ≤ W)
      {k : ℕ}, k < c.length + extra → (padInnerDepth W extra c hdim).dimAt k = W
  | _, _, single L, hdim, k, hk => by
      dsimp only [padInnerDepth]
      have hk1 : k < 1 + extra := by rwa [length_single] at hk
      have hlen1 : (single (L.padIn W (hdim 0 (by simp)))).length + extra = 1 + extra := by
        rw [length_single]
      exact dimAt_prependIdLayers_of_lt W extra (single (L.padIn W _))
        (fun j hj ↦ by rw [length_single] at hj; obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; rfl)
        (hlen1 ▸ hk1)
  | _, _, cons head tail, hdim, 0, _ => rfl
  | _, _, cons head tail, hdim, k + 1, hk => by
      dsimp only [padInnerDepth]; rw [dimAt_cons_succ]
      have hk' : k + 1 < tail.length + 1 + extra := by rwa [length_cons] at hk
      exact dimAt_padInnerDepth_of_lt W extra tail (inner_dimAt_le head tail hdim) (by omega)

lemma realize_padInnerDepth (W extra : ℕ) :
    ∀ {i n : ℕ} (c : ANNChain i n) (hdim : ∀ j < c.length, c.dimAt j ≤ W)
      {y : Fin W → ℝ}, SupportedNonneg W i y →
      (padInnerDepth W extra c hdim).realize relu y =
        c.realize relu (fun q : Fin i ↦
          y ⟨q.val, lt_of_lt_of_le q.isLt (hdim 0 (ANNChain.length_pos c))⟩)
  | _, _, single L, hdim, y, hy => by
      dsimp only [padInnerDepth]
      rw [realize_prependIdLayers W extra _ hy.1, realize_single, realize_single]
      exact L.eval_padIn_eq (hdim 0 (ANNChain.length_pos (single L))) y hy.2
  | _, _, cons head tail, hdim, y, hy => by
      dsimp only [padInnerDepth]; rw [realize_cons, realize_cons]
      have hsupp := supportedNonneg_relu_padOut W
        (head.padIn W (hdim 0 (ANNChain.length_pos (cons head tail))))
        (hdim 1 (by simp [ANNChain.length_pos tail])) y
      rw [realize_padInnerDepth W extra tail (inner_dimAt_le head tail hdim) hsupp.1, hsupp.2,
        head.eval_padIn_eq (hdim 0 (ANNChain.length_pos (cons head tail))) y hy.2]

lemma tail_dimAt_le {W m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (hW : ∀ i, 1 ≤ i → i < (cons head tail).length → (cons head tail).dimAt i ≤ W) :
    ∀ j < tail.length, tail.dimAt j ≤ W := fun j hj ↦ hW (j + 1) (by omega) (by simp; omega)

/-- Pad a chain `c : ANNChain m n` (`2 ≤ c.length`) to exact length `D` and constant hidden
width `W`. -/
def padChain (W D : ℕ) {m n : ℕ} (c : ANNChain m n) (hL : 2 ≤ c.length) (_hD : c.length ≤ D)
    (hW : ∀ k, 1 ≤ k → k < c.length → c.dimAt k ≤ W) : ANNChain m n :=
  match c with
  | single _ => False.elim (by simp at hL)
  | cons head tail =>
      cons (head.padOut W (hW 1 le_rfl (by simp [ANNChain.length_pos tail])))
        (padInnerDepth W (D - (tail.length + 1)) tail (tail_dimAt_le head tail hW))

lemma length_padChain (W D : ℕ) {m n : ℕ} (c : ANNChain m n) (hL : 2 ≤ c.length)
    (hD : c.length ≤ D) (hW : ∀ k, 1 ≤ k → k < c.length → c.dimAt k ≤ W) :
    (padChain W D c hL hD hW).length = D := by
  rcases c with _ | ⟨head, tail⟩
  · simp at hL
  · dsimp only [padChain]; rw [length_cons, length_padInnerDepth]
    simp only [length_cons] at hD; omega

lemma dimAt_padChain (W D : ℕ) {m n : ℕ} (c : ANNChain m n) (hL : 2 ≤ c.length)
    (hD : c.length ≤ D) (hW : ∀ k, 1 ≤ k → k < c.length → c.dimAt k ≤ W)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < D) :
    (padChain W D c hL hD hW).dimAt k = W := by
  rcases c with _ | ⟨head, tail⟩
  · simp at hL
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    dsimp only [padChain]; rw [dimAt_cons_succ]; simp only [length_cons] at hD
    exact dimAt_padInnerDepth_of_lt W (D - (tail.length + 1)) tail _ (by omega)

lemma realize_padChain (W D : ℕ) {m n : ℕ} (c : ANNChain m n) (hL : 2 ≤ c.length)
    (hD : c.length ≤ D) (hW : ∀ k, 1 ≤ k → k < c.length → c.dimAt k ≤ W) (x : Fin m → ℝ) :
    (padChain W D c hL hD hW).realize relu x = c.realize relu x := by
  rcases c with _ | ⟨head, tail⟩
  · simp at hL
  · dsimp only [padChain]; rw [realize_cons, realize_cons]
    have hsupp := supportedNonneg_relu_padOut W head
      (hW 1 le_rfl (by simp [ANNChain.length_pos tail])) x
    rw [realize_padInnerDepth W (D - (tail.length + 1)) tail _ hsupp.1, hsupp.2]

end ANNChain

namespace ANN

/-- Pad a multi-layer network `Φ` (`2 ≤ Φ.length`) to exact depth `D` (`Φ.length ≤ D`) and
exact hidden width `W` (`Φ.maxHiddenWidth ≤ W`) at every hidden layer `1 ≤ k < D`, preserving
`inDim`, `outDim`, and exact ReLU realization `realize relu`. -/
def padUniformWidthDepth (Φ : ANN) (D W : ℕ) (hL : 2 ≤ Φ.length)
    (hD : Φ.length ≤ D) (hW : Φ.maxHiddenWidth ≤ W) : ANN :=
  ⟨Φ.inDim, Φ.outDim, ANNChain.padChain W D Φ.chain hL hD
    (fun _ hk₁ hk₂ ↦ le_trans (Φ.dimAt_le_maxHiddenWidth hk₁ hk₂) hW)⟩

@[simp, grind =] lemma inDim_padUniformWidthDepth (Φ : ANN) (D W : ℕ) (hL : 2 ≤ Φ.length)
    (hD : Φ.length ≤ D) (hW : Φ.maxHiddenWidth ≤ W) :
    (padUniformWidthDepth Φ D W hL hD hW).inDim = Φ.inDim := rfl

@[simp, grind =] lemma outDim_padUniformWidthDepth (Φ : ANN) (D W : ℕ) (hL : 2 ≤ Φ.length)
    (hD : Φ.length ≤ D) (hW : Φ.maxHiddenWidth ≤ W) :
    (padUniformWidthDepth Φ D W hL hD hW).outDim = Φ.outDim := rfl

@[simp, grind =] theorem length_padUniformWidthDepth (Φ : ANN) (D W : ℕ) (hL : 2 ≤ Φ.length)
    (hD : Φ.length ≤ D) (hW : Φ.maxHiddenWidth ≤ W) :
    (padUniformWidthDepth Φ D W hL hD hW).length = D :=
  ANNChain.length_padChain W D Φ.chain hL hD _

theorem dimAt_padUniformWidthDepth (Φ : ANN) (D W : ℕ) (hL : 2 ≤ Φ.length)
    (hD : Φ.length ≤ D) (hW : Φ.maxHiddenWidth ≤ W) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < D) :
    (padUniformWidthDepth Φ D W hL hD hW).dimAt k = W :=
  ANNChain.dimAt_padChain W D Φ.chain hL hD _ hk₁ hk₂

@[simp, grind =] theorem maxHiddenWidth_padUniformWidthDepth (Φ : ANN) (D W : ℕ)
    (hL : 2 ≤ Φ.length) (hD : Φ.length ≤ D) (hW : Φ.maxHiddenWidth ≤ W) :
    (padUniformWidthDepth Φ D W hL hD hW).maxHiddenWidth = W := by
  have hlen := length_padUniformWidthDepth Φ D W hL hD hW
  apply le_antisymm
  · rw [maxHiddenWidth_le_iff, hlen]
    exact fun k hk₁ hk₂ ↦ le_of_eq (dimAt_padUniformWidthDepth Φ D W hL hD hW hk₁ hk₂)
  · have h1lt : 1 < (padUniformWidthDepth Φ D W hL hD hW).length := by omega
    have hle := (padUniformWidthDepth Φ D W hL hD hW).dimAt_le_maxHiddenWidth le_rfl h1lt
    rwa [dimAt_padUniformWidthDepth Φ D W hL hD hW le_rfl (by omega)] at hle

theorem hasPosDims_padUniformWidthDepth (Φ : ANN) (D W : ℕ) (hL : 2 ≤ Φ.length)
    (hD : Φ.length ≤ D) (hW : Φ.maxHiddenWidth ≤ W)
    (hin : 0 < Φ.inDim) (hout : 0 < Φ.outDim) (hWpos : 0 < W) :
    (padUniformWidthDepth Φ D W hL hD hW).HasPosDims := by
  rw [hasPosDims_iff, length_padUniformWidthDepth]; intro k hk
  by_cases hk0 : k = 0
  · subst hk0; exact hin
  · by_cases hkD : k = D
    · subst k; have h := (padUniformWidthDepth Φ D W hL hD hW).dimAt_length
      rw [length_padUniformWidthDepth, outDim_padUniformWidthDepth] at h
      rw [h]; exact hout
    · rw [dimAt_padUniformWidthDepth Φ D W hL hD hW (by omega) (by omega)]; exact hWpos

theorem realizeAt_padUniformWidthDepth (Φ : ANN) (D W : ℕ) (hL : 2 ≤ Φ.length)
    (hD : Φ.length ≤ D) (hW : Φ.maxHiddenWidth ≤ W) (x : Fin Φ.inDim → ℝ) :
    (padUniformWidthDepth Φ D W hL hD hW).realizeAt relu
        (inDim_padUniformWidthDepth Φ D W hL hD hW)
        (outDim_padUniformWidthDepth Φ D W hL hD hW) x =
      Φ.realize relu x :=
  ANNChain.realize_padChain W D Φ.chain hL hD _ x

private lemma maxHiddenWidth_idRelu (d : ℕ) : (idRelu d).maxHiddenWidth = 2 * d := by
  rw [maxHiddenWidth_def, length_idRelu]
  have hset : Finset.Ico 1 2 = {1} := by decide
  rw [hset, Finset.sup_singleton, dimAt_idRelu_one]

/-- Pad a single-layer network by appending an output identity ReLU layer `idRelu Φ.outDim`. -/
def padSingleOut (Φ : ANN) (D W : ℕ) (hD : Φ.length + 1 ≤ D)
    (hW : max Φ.maxHiddenWidth (2 * Φ.outDim) ≤ W) : ANN :=
  padUniformWidthDepth ((idRelu Φ.outDim).comp Φ (inDim_idRelu _)) D W
    (by have := Φ.one_le_length; rw [length_comp, length_idRelu]; omega)
    (by have := Φ.one_le_length; rw [length_comp, length_idRelu]; omega)
    (by have := le_trans (le_max_left _ _) hW
        have := le_trans (le_max_right _ _) hW
        rw [maxHiddenWidth_comp, maxHiddenWidth_idRelu]; omega)

private lemma inDim_padSingleOut (Φ : ANN) (D W : ℕ) (hD : Φ.length + 1 ≤ D)
    (hW : max Φ.maxHiddenWidth (2 * Φ.outDim) ≤ W) :
    (padSingleOut Φ D W hD hW).inDim = Φ.inDim := rfl

private lemma outDim_padSingleOut (Φ : ANN) (D W : ℕ) (hD : Φ.length + 1 ≤ D)
    (hW : max Φ.maxHiddenWidth (2 * Φ.outDim) ≤ W) :
    (padSingleOut Φ D W hD hW).outDim = Φ.outDim := outDim_idRelu Φ.outDim

private lemma realizeAt_padSingleOut (Φ : ANN) (D W : ℕ) (hD : Φ.length + 1 ≤ D)
    (hW : max Φ.maxHiddenWidth (2 * Φ.outDim) ≤ W) (x : Fin Φ.inDim → ℝ) :
    (padSingleOut Φ D W hD hW).realizeAt relu
        (inDim_padSingleOut Φ D W hD hW) (outDim_padSingleOut Φ D W hD hW) x =
      Φ.realize relu x := by
  let Ψ := (idRelu Φ.outDim).comp Φ (inDim_idRelu _)
  have hL : 2 ≤ Ψ.length := by have := Φ.one_le_length; rw [length_comp, length_idRelu]; omega
  have hD' : Ψ.length ≤ D := by have := Φ.one_le_length; rw [length_comp, length_idRelu]; omega
  have hW' : Ψ.maxHiddenWidth ≤ W := by
    have := le_trans (le_max_left _ _) hW
    have := le_trans (le_max_right _ _) hW
    rw [maxHiddenWidth_comp, maxHiddenWidth_idRelu]; omega
  ext i
  have hout_Ψ : Ψ.outDim = Φ.outDim := (outDim_comp _ _ _).trans (outDim_idRelu Φ.outDim)
  have h1 :
      (padSingleOut Φ D W hD hW).realizeAt relu
          (inDim_padSingleOut Φ D W hD hW) (outDim_padSingleOut Φ D W hD hW) x i =
        (Ψ.padUniformWidthDepth D W hL hD' hW').realizeAt relu
          (inDim_padUniformWidthDepth Ψ D W hL hD' hW')
          (outDim_padUniformWidthDepth Ψ D W hL hD' hW') x (i.cast hout_Ψ.symm) := rfl
  have h2 := congrFun (realizeAt_padUniformWidthDepth Ψ D W hL hD' hW' x) (i.cast hout_Ψ.symm)
  have h3 :
      Ψ.realize relu x (i.cast hout_Ψ.symm) =
        (idRelu Φ.outDim).realizeAt relu (inDim_idRelu Φ.outDim) (outDim_idRelu Φ.outDim)
          (Φ.realize relu x) i :=
    (congrFun (realize_comp (idRelu Φ.outDim) Φ (inDim_idRelu _) relu x) _).trans rfl
  exact h1.trans (h2.trans (h3.trans (congrFun (realize_idRelu Φ.outDim (Φ.realize relu x)) i)))

/-- Pad a single-layer network by prepending an input identity ReLU layer `idRelu Φ.inDim`. -/
def padSingleIn (Φ : ANN) (D W : ℕ) (hD : Φ.length + 1 ≤ D)
    (hW : max Φ.maxHiddenWidth (2 * Φ.inDim) ≤ W) : ANN :=
  padUniformWidthDepth (Φ.comp (idRelu Φ.inDim) (outDim_idRelu _).symm) D W
    (by have := Φ.one_le_length; rw [length_comp, length_idRelu]; omega)
    (by have := Φ.one_le_length; rw [length_comp, length_idRelu]; omega)
    (by have := le_trans (le_max_left _ _) hW
        have := le_trans (le_max_right _ _) hW
        rw [maxHiddenWidth_comp, maxHiddenWidth_idRelu]; omega)

private lemma inDim_padSingleIn (Φ : ANN) (D W : ℕ) (hD : Φ.length + 1 ≤ D)
    (hW : max Φ.maxHiddenWidth (2 * Φ.inDim) ≤ W) :
    (padSingleIn Φ D W hD hW).inDim = Φ.inDim := inDim_idRelu Φ.inDim

private lemma outDim_padSingleIn (Φ : ANN) (D W : ℕ) (hD : Φ.length + 1 ≤ D)
    (hW : max Φ.maxHiddenWidth (2 * Φ.inDim) ≤ W) :
    (padSingleIn Φ D W hD hW).outDim = Φ.outDim := rfl

private lemma realizeAt_padSingleIn (Φ : ANN) (D W : ℕ) (hD : Φ.length + 1 ≤ D)
    (hW : max Φ.maxHiddenWidth (2 * Φ.inDim) ≤ W) (x : Fin Φ.inDim → ℝ) :
    (padSingleIn Φ D W hD hW).realizeAt relu
        (inDim_padSingleIn Φ D W hD hW) (outDim_padSingleIn Φ D W hD hW) x =
      Φ.realize relu x := by
  let Ψ := Φ.comp (idRelu Φ.inDim) (outDim_idRelu _).symm
  have hL : 2 ≤ Ψ.length := by have := Φ.one_le_length; rw [length_comp, length_idRelu]; omega
  have hD' : Ψ.length ≤ D := by have := Φ.one_le_length; rw [length_comp, length_idRelu]; omega
  have hW' : Ψ.maxHiddenWidth ≤ W := by
    have := le_trans (le_max_left _ _) hW
    have := le_trans (le_max_right _ _) hW
    rw [maxHiddenWidth_comp, maxHiddenWidth_idRelu]; omega
  have hin_Ψ : Ψ.inDim = Φ.inDim := (inDim_comp _ _ _).trans (inDim_idRelu Φ.inDim)
  have h1 :
      (padSingleIn Φ D W hD hW).realizeAt relu
          (inDim_padSingleIn Φ D W hD hW) (outDim_padSingleIn Φ D W hD hW) x =
        (Ψ.padUniformWidthDepth D W hL hD' hW').realizeAt relu
          (inDim_padUniformWidthDepth Ψ D W hL hD' hW')
          (outDim_padUniformWidthDepth Ψ D W hL hD' hW') (castVec hin_Ψ x) := rfl
  have h2 := realizeAt_padUniformWidthDepth Ψ D W hL hD' hW' (castVec hin_Ψ x)
  have h3 :
      Ψ.realize relu (castVec hin_Ψ x) =
        Φ.realize relu ((idRelu Φ.inDim).realizeAt relu
          (inDim_idRelu Φ.inDim) (outDim_idRelu Φ.inDim) x) :=
    (realize_comp Φ (idRelu Φ.inDim) (outDim_idRelu _).symm relu
      (castVec (inDim_idRelu Φ.inDim) x)).trans rfl
  exact h1.trans (h2.trans (h3.trans (congrArg (Φ.realize relu) (realize_idRelu Φ.inDim x))))

/-- General uniform-width and uniform-depth padding handling both multi-layer networks
(`2 ≤ Φ.length`) and single-layer affine networks (`D = 1` or `2 * min Φ.inDim Φ.outDim ≤ W`). -/
def padUniformWidthDepthGen (Φ : ANN) (D W : ℕ) (hD : Φ.length ≤ D)
    (hW : Φ.maxHiddenWidth ≤ W)
    (hOK : 2 ≤ Φ.length ∨ D = 1 ∨ 2 * min Φ.inDim Φ.outDim ≤ W) : ANN :=
  if h2 : 2 ≤ Φ.length then padUniformWidthDepth Φ D W h2 hD hW
  else if h1 : D = 1 then Φ
  else if hout : 2 * Φ.outDim ≤ W then
    padSingleOut Φ D W (Nat.succ_le_of_lt (lt_of_le_of_ne hD (fun heq ↦ by
      have := Φ.one_le_length; omega))) (max_le hW hout)
  else
    padSingleIn Φ D W (Nat.succ_le_of_lt (lt_of_le_of_ne hD (fun heq ↦ by
      have := Φ.one_le_length; omega))) (max_le hW (by
        rcases hOK with h2' | h1' | hmin
        · exact absurd h2' h2
        · exact absurd h1' h1
        · rcases le_total Φ.inDim Φ.outDim with hio | hoi
          · rw [min_eq_left hio] at hmin; exact hmin
          · rw [min_eq_right hoi] at hmin; exact absurd hmin hout))

@[simp, grind =] lemma inDim_padUniformWidthDepthGen (Φ : ANN) (D W : ℕ) (hD : Φ.length ≤ D)
    (hW : Φ.maxHiddenWidth ≤ W)
    (hOK : 2 ≤ Φ.length ∨ D = 1 ∨ 2 * min Φ.inDim Φ.outDim ≤ W) :
    (padUniformWidthDepthGen Φ D W hD hW hOK).inDim = Φ.inDim := by
  unfold padUniformWidthDepthGen padSingleOut padSingleIn; split_ifs <;> simp

@[simp, grind =] lemma outDim_padUniformWidthDepthGen (Φ : ANN) (D W : ℕ) (hD : Φ.length ≤ D)
    (hW : Φ.maxHiddenWidth ≤ W)
    (hOK : 2 ≤ Φ.length ∨ D = 1 ∨ 2 * min Φ.inDim Φ.outDim ≤ W) :
    (padUniformWidthDepthGen Φ D W hD hW hOK).outDim = Φ.outDim := by
  unfold padUniformWidthDepthGen padSingleOut padSingleIn; split_ifs <;> simp

@[simp, grind =] theorem length_padUniformWidthDepthGen (Φ : ANN) (D W : ℕ) (hD : Φ.length ≤ D)
    (hW : Φ.maxHiddenWidth ≤ W)
    (hOK : 2 ≤ Φ.length ∨ D = 1 ∨ 2 * min Φ.inDim Φ.outDim ≤ W) :
    (padUniformWidthDepthGen Φ D W hD hW hOK).length = D := by
  unfold padUniformWidthDepthGen padSingleOut padSingleIn; split_ifs with h2 h1
  · exact length_padUniformWidthDepth Φ D W h2 hD hW
  · have := Φ.one_le_length; omega
  · exact length_padUniformWidthDepth _ D W _ _ _
  · exact length_padUniformWidthDepth _ D W _ _ _

theorem dimAt_padUniformWidthDepthGen (Φ : ANN) (D W : ℕ) (hD : Φ.length ≤ D)
    (hW : Φ.maxHiddenWidth ≤ W)
    (hOK : 2 ≤ Φ.length ∨ D = 1 ∨ 2 * min Φ.inDim Φ.outDim ≤ W)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < D) :
    (padUniformWidthDepthGen Φ D W hD hW hOK).dimAt k = W := by
  unfold padUniformWidthDepthGen padSingleOut padSingleIn; split_ifs with h2 h1
  · exact dimAt_padUniformWidthDepth Φ D W h2 hD hW hk₁ hk₂
  · omega
  · exact dimAt_padUniformWidthDepth _ D W _ _ _ hk₁ hk₂
  · exact dimAt_padUniformWidthDepth _ D W _ _ _ hk₁ hk₂

theorem realizeAt_padUniformWidthDepthGen (Φ : ANN) (D W : ℕ) (hD : Φ.length ≤ D)
    (hW : Φ.maxHiddenWidth ≤ W)
    (hOK : 2 ≤ Φ.length ∨ D = 1 ∨ 2 * min Φ.inDim Φ.outDim ≤ W)
    (x : Fin Φ.inDim → ℝ) :
    (padUniformWidthDepthGen Φ D W hD hW hOK).realizeAt relu
        (inDim_padUniformWidthDepthGen Φ D W hD hW hOK)
        (outDim_padUniformWidthDepthGen Φ D W hD hW hOK) x =
      Φ.realize relu x := by
  have hin := inDim_padUniformWidthDepthGen Φ D W hD hW hOK
  have hout := outDim_padUniformWidthDepthGen Φ D W hD hW hOK
  change (padUniformWidthDepthGen Φ D W hD hW hOK).realizeAt relu hin hout x = Φ.realize relu x
  revert hin hout; generalize hΨ : padUniformWidthDepthGen Φ D W hD hW hOK = Ψ; intro hin hout
  by_cases h2 : 2 ≤ Φ.length
  · have hdef : Ψ = padUniformWidthDepth Φ D W h2 hD hW :=
      hΨ.symm.trans (by simp [padUniformWidthDepthGen, h2])
    subst hdef; exact realizeAt_padUniformWidthDepth Φ D W h2 hD hW x
  · by_cases h1 : D = 1
    · have hdef : Ψ = Φ := hΨ.symm.trans (by simp [padUniformWidthDepthGen, h2, h1])
      subst hdef; rfl
    · have hD1 : Φ.length + 1 ≤ D := Nat.succ_le_of_lt (lt_of_le_of_ne hD (fun heq ↦ by
        have := Φ.one_le_length; omega))
      by_cases hout_le : 2 * Φ.outDim ≤ W
      · have hdef : Ψ = padSingleOut Φ D W hD1 (max_le hW hout_le) :=
          hΨ.symm.trans (by simp [padUniformWidthDepthGen, h2, h1, hout_le])
        subst hdef; exact realizeAt_padSingleOut Φ D W hD1 (max_le hW hout_le) x
      · have hin_le : 2 * Φ.inDim ≤ W := by
          rcases hOK with h2' | h1' | hmin
          · exact absurd h2' h2
          · exact absurd h1' h1
          · rcases le_total Φ.inDim Φ.outDim with hio | hoi
            · rw [min_eq_left hio] at hmin; exact hmin
            · rw [min_eq_right hoi] at hmin; exact absurd hmin hout_le
        have hdef : Ψ = padSingleIn Φ D W hD1 (max_le hW hin_le) :=
          hΨ.symm.trans (by simp [padUniformWidthDepthGen, h2, h1, hout_le])
        subst hdef; exact realizeAt_padSingleIn Φ D W hD1 (max_le hW hin_le) x

end ANN

end NeuralNetwork
