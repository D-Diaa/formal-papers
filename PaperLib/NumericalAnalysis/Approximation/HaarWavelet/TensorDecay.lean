module

public import PaperLib.NumericalAnalysis.Approximation.HaarWavelet.Collocation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Dimensional Tensor Haar Wavelets and Decay Estimates

Two-dimensional tensor-product Haar wavelets on $[0, 1)^2$, their bridge to
`PaperLib.MeasureTheory.HaarIndex.haarFun`, $L^2([0, 1)^2)$ orthogonality, dyadic
square-averaging formulas for truncated 2D Haar partial sums, and sharp two-dimensional Haar
inner-product, coefficient, and projection decay estimates under $\ell^1$-Lipschitz and bounded
mixed-difference regularity together with sharpness benchmarks.

## Main declarations

* `PaperLib.HaarWavelet.haarWavelet2D`, `PaperLib.HaarWavelet.haarIndex2D`,
  `PaperLib.HaarWavelet.haarWavelet2D_eq_haarFun`: 2D tensor Haar wavelets
  $h_{i_1}(x) h_{i_2}(y)$ bridged to `PaperLib.MeasureTheory.HaarIndex.haarFun`.
* `PaperLib.HaarWavelet.haarInner2D`, `PaperLib.HaarWavelet.haarCoeff2D`,
  `PaperLib.HaarWavelet.haarPartialSum2D`, `PaperLib.HaarWavelet.setIntegral_haarWavelet2D_mul`,
  `PaperLib.HaarWavelet.haarPartialSum2D_two_mul_pow_eq_cellAvg`: 2D Haar inner products,
  coefficients, partial sums, orthogonality, and dyadic square averaging.
* `PaperLib.HaarWavelet.abs_haarInner2D_le_of_lipschitz`,
  `PaperLib.HaarWavelet.abs_haarCoeff2D_le_of_lipschitz`,
  `PaperLib.HaarWavelet.abs_haarCoeff2D_le_of_lipschitz_tail`,
  `PaperLib.HaarWavelet.abs_sub_haarPartialSum2D_le_of_lipschitz`,
  `PaperLib.HaarWavelet.setIntegral_prod_sq_sub_haarPartialSum2D_le_of_lipschitz`: 2D
  $\ell^1$-Lipschitz decay on interior, equal-scale, boundary, and tail modes, plus uniform and
  $L^2$ projection rates.
* `PaperLib.HaarWavelet.abs_haarInner2D_le_of_mixed_diff`,
  `PaperLib.HaarWavelet.abs_haarCoeff2D_le_of_mixed_diff`,
  `PaperLib.HaarWavelet.abs_mixed_diff_le_of_deriv_le`,
  `PaperLib.HaarWavelet.abs_mixed_diff_le_of_interior_deriv_le`: 2D bounded mixed-difference decay
  and mixed-derivative sufficiency on $[0, 1]^2$ or $(0, 1)^2$.
* `PaperLib.HaarWavelet.haarInner2D_min_haarIndex_zero`,
  `PaperLib.HaarWavelet.haarCoeff2D_min_haarIndex_zero`, `PaperLib.HaarWavelet.haarInner2D_mul`,
  `PaperLib.HaarWavelet.haarCoeff2D_mul`: sharpness benchmarks $\min(x, y)$ and $x y$ on
  $[0, 1]^2$.
-/

public section

open MeasureTheory Set Filter
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal Topology

namespace PaperLib.HaarWavelet

/-! ### 1. Two-Dimensional Tensor Haar System, Orthogonality, and Square Averaging -/

/-- Two-dimensional tensor Haar wavelet $h_{i_1}(x) h_{i_2}(y)$ on $[0, 1)^2$. -/
noncomputable def haarWavelet2D (i₁ i₂ : ℕ) (x y : ℝ) : ℝ :=
  haarWavelet 0 1 i₁ x * haarWavelet 0 1 i₂ y

theorem haarWavelet2D_def (i₁ i₂ : ℕ) (x y : ℝ) :
    haarWavelet2D i₁ i₂ x y = haarWavelet 0 1 i₁ x * haarWavelet 0 1 i₂ y := by rfl

/-- Two-dimensional `PaperLib.MeasureTheory.HaarIndex 2` corresponding to breadth-first indices
$(i_1, i_2)$. -/
def haarIndex2D (i₁ i₂ : ℕ) : PaperLib.MeasureTheory.HaarIndex 2 where
  shape := ![if i₁ = 1 then 0 else haarLevel i₁ + 1, if i₂ = 1 then 0 else haarLevel i₂ + 1]
  pos := ![if i₁ = 1 then 0 else haarTrans i₁, if i₂ = 1 then 0 else haarTrans i₂]

theorem haarIndex2D_def (i₁ i₂ : ℕ) :
    haarIndex2D i₁ i₂ =
      { shape := ![if i₁ = 1 then 0 else haarLevel i₁ + 1, if i₂ = 1 then 0 else haarLevel i₂ + 1]
        pos := ![if i₁ = 1 then 0 else haarTrans i₁, if i₂ = 1 then 0 else haarTrans i₂] } := by rfl

/-- Every `haarIndex2D i₁ i₂` satisfies `PaperLib.MeasureTheory.HaarIndex.InUnitCube`. -/
theorem inUnitCube_haarIndex2D (i₁ i₂ : ℕ) : (haarIndex2D i₁ i₂).InUnitCube := by
  intro r
  have hp (i : ℕ) :
      (if i = 1 then 0 else haarTrans i) <
        PaperLib.MeasureTheory.haarPosBound (if i = 1 then 0 else haarLevel i + 1) := by
    by_cases h1 : i = 1
    · simp [h1]
    · simp only [h1, ↓reduceIte, PaperLib.MeasureTheory.haarPosBound_succ]
      rw [← haarScale_def]
      exact haarTrans_lt_haarScale i
  fin_cases r <;> simpa [haarIndex2D] using hp _

/-- Bridge from `haarWavelet2D i₁ i₂` to `PaperLib.MeasureTheory.HaarIndex.haarFun` for
$i_1, i_2 \ge 1$. -/
theorem haarWavelet2D_eq_haarFun {i₁ i₂ : ℕ} (hi₁ : 1 ≤ i₁) (hi₂ : 1 ≤ i₂) (x y : ℝ) :
    haarWavelet2D i₁ i₂ x y = (haarIndex2D i₁ i₂).haarFun ![x, y] := by
  have h1D {i : ℕ} (hi : 1 ≤ i) (t : ℝ) :
      haarWavelet 0 1 i t =
        PaperLib.MeasureTheory.haar1D (if i = 1 then 0 else haarLevel i + 1)
          (if i = 1 then 0 else haarTrans i) t := by
    rcases eq_or_lt_of_le hi with rfl | hi2
    · simp only [↓reduceIte]; exact congrFun haarWavelet_zero_one_one t
    · simp only [show i ≠ 1 by omega, ↓reduceIte]
      exact congrFun (haarWavelet_zero_one_of_two_le hi2) t
  rw [haarWavelet2D_def, PaperLib.MeasureTheory.HaarIndex.haarFun_def, Fin.prod_univ_two]
  simp only [haarIndex2D, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h1D hi₁ x, h1D hi₂ y]

/-- Unnormalized 2D Haar inner product
$I_{i_1, i_2}(f) = \int_{[0, 1)} \int_{[0, 1)} f(x, y) h_{i_1}(x) h_{i_2}(y)\,dy\,dx$. -/
noncomputable def haarInner2D (f : ℝ → ℝ → ℝ) (i₁ i₂ : ℕ) : ℝ :=
  ∫ x in Set.Ico (0 : ℝ) 1, ∫ y in Set.Ico (0 : ℝ) 1, f x y * haarWavelet2D i₁ i₂ x y

theorem haarInner2D_def (f : ℝ → ℝ → ℝ) (i₁ i₂ : ℕ) :
    haarInner2D f i₁ i₂ =
      ∫ x in Set.Ico (0 : ℝ) 1, ∫ y in Set.Ico (0 : ℝ) 1, f x y * haarWavelet2D i₁ i₂ x y := by rfl

/-- Normalized 2D Haar coefficient $a_{i_1, i_2}(f) = m_{i_1} m_{i_2} I_{i_1, i_2}(f)$. -/
noncomputable def haarCoeff2D (f : ℝ → ℝ → ℝ) (i₁ i₂ : ℕ) : ℝ :=
  (haarScale i₁ : ℝ) * (haarScale i₂ : ℝ) * haarInner2D f i₁ i₂

theorem haarCoeff2D_def (f : ℝ → ℝ → ℝ) (i₁ i₂ : ℕ) :
    haarCoeff2D f i₁ i₂ = (haarScale i₁ : ℝ) * (haarScale i₂ : ℝ) * haarInner2D f i₁ i₂ := by rfl

/-- Truncated 2D tensor Haar partial sum
$(S_N^{(2)} f)(x, y) = \sum_{i_1 = 1}^N \sum_{i_2 = 1}^N a_{i_1, i_2}(f) h_{i_1}(x) h_{i_2}(y)$. -/
noncomputable def haarPartialSum2D (N : ℕ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∑ i₁ ∈ Finset.Icc 1 N, ∑ i₂ ∈ Finset.Icc 1 N, haarCoeff2D f i₁ i₂ * haarWavelet2D i₁ i₂ x y

theorem haarPartialSum2D_def (N : ℕ) (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    haarPartialSum2D N f x y =
      ∑ i₁ ∈ Finset.Icc 1 N, ∑ i₂ ∈ Finset.Icc 1 N,
        haarCoeff2D f i₁ i₂ * haarWavelet2D i₁ i₂ x y := by rfl

@[simp, grind =] theorem haarPartialSum2D_zero (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    haarPartialSum2D 0 f x y = 0 := by simp [haarPartialSum2D_def]

private lemma volume_restrict_prod_eq (s t : Set ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict (s ×ˢ t) =
      (volume.restrict s).prod (volume.restrict t) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

private lemma prod_Ico_ne_top (a b c d : ℝ) :
    (volume : Measure (ℝ × ℝ)) (Set.Ico a b ×ˢ Set.Ico c d) ≠ ⊤ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

private lemma integrableOn_prod_mul_haarWavelet2D {f : ℝ → ℝ → ℝ}
    (hf : IntegrableOn (Function.uncurry f) (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) volume)
    (i₁ i₂ : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2 * haarWavelet2D i₁ i₂ p.1 p.2)
      (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) volume := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ haarWavelet2D i₁ i₂ p.1 p.2) :=
    ((measurable_haarWavelet 0 1 i₁).comp measurable_fst).mul
      ((measurable_haarWavelet 0 1 i₂).comp measurable_snd)
  refine hf.norm.mono' (hf.aestronglyMeasurable.mul hm.aestronglyMeasurable.restrict)
    (Eventually.of_forall fun p ↦ ?_)
  simp only [Real.norm_eq_abs, haarWavelet2D_def, abs_mul]
  have h12 : |haarWavelet 0 1 i₁ p.1| * |haarWavelet 0 1 i₂ p.2| ≤ 1 :=
    (mul_le_mul (abs_haarWavelet_le_one 0 1 i₁ p.1) (abs_haarWavelet_le_one 0 1 i₂ p.2)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact (mul_le_mul_of_nonneg_left h12 (abs_nonneg _)).trans_eq (mul_one _)

/-- Product-integral representation of `haarInner2D` on $[0, 1)^2$ for $f \in L^1([0, 1)^2)$. -/
theorem haarInner2D_eq_setIntegral_prod {f : ℝ → ℝ → ℝ}
    (hf : IntegrableOn (Function.uncurry f) (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) volume)
    (i₁ i₂ : ℕ) :
    haarInner2D f i₁ i₂ =
      ∫ p in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1,
        f p.1 p.2 * haarWavelet2D i₁ i₂ p.1 p.2 := by
  have hint := integrableOn_prod_mul_haarWavelet2D hf i₁ i₂
  rw [IntegrableOn, volume_restrict_prod_eq] at hint
  rw [haarInner2D_def, ← integral_prod _ hint, ← volume_restrict_prod_eq]

/-- Fubini coordinate swap for `haarInner2D` when $f \in L^1([0, 1)^2)$. -/
theorem haarInner2D_swap {f : ℝ → ℝ → ℝ}
    (hf : IntegrableOn (Function.uncurry f) (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) volume)
    (i₁ i₂ : ℕ) :
    haarInner2D f i₁ i₂ = haarInner2D (fun y x ↦ f x y) i₂ i₁ := by
  have hint := integrableOn_prod_mul_haarWavelet2D hf i₁ i₂
  rw [IntegrableOn, volume_restrict_prod_eq] at hint
  rw [haarInner2D_def, ← integral_prod _ hint, integral_prod_symm _ hint, haarInner2D_def]
  refine setIntegral_congr_fun measurableSet_Ico fun y _ ↦
    setIntegral_congr_fun measurableSet_Ico fun x _ ↦ ?_
  rw [haarWavelet2D_def, haarWavelet2D_def]; ring

/-- Iterated-integral $L^2([0, 1)^2)$ orthogonality of 2D tensor Haar wavelets for
$i_1, i_2, j_1, j_2 \ge 1$. -/
theorem setIntegral_haarWavelet2D_mul {i₁ i₂ j₁ j₂ : ℕ}
    (hi₁ : 1 ≤ i₁) (hi₂ : 1 ≤ i₂) (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂) :
    (∫ x in Set.Ico (0 : ℝ) 1, ∫ y in Set.Ico (0 : ℝ) 1,
      haarWavelet2D i₁ i₂ x y * haarWavelet2D j₁ j₂ x y) =
      if i₁ = j₁ ∧ i₂ = j₂ then ((haarScale i₁ : ℝ) * (haarScale i₂ : ℝ))⁻¹ else 0 := by
  have hrew (x y : ℝ) :
      haarWavelet2D i₁ i₂ x y * haarWavelet2D j₁ j₂ x y =
        (haarWavelet 0 1 i₁ x * haarWavelet 0 1 j₁ x) *
          (haarWavelet 0 1 i₂ y * haarWavelet 0 1 j₂ y) := by
    rw [haarWavelet2D_def, haarWavelet2D_def]; ring
  simp_rw [hrew, integral_const_mul, integral_mul_const,
    setIntegral_Ico_haarWavelet_mul zero_le_one hi₁ hj₁,
    setIntegral_Ico_haarWavelet_mul zero_le_one hi₂ hj₂, sub_zero]
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2, one_div, mul_comm]

/-- Product-measure $L^2([0, 1)^2)$ orthogonality of 2D tensor Haar wavelets on
$[0, 1) \times [0, 1)$. -/
theorem setIntegral_prod_haarWavelet2D_mul {i₁ i₂ j₁ j₂ : ℕ}
    (hi₁ : 1 ≤ i₁) (hi₂ : 1 ≤ i₂) (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂) :
    (∫ p in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1,
      haarWavelet2D i₁ i₂ p.1 p.2 * haarWavelet2D j₁ j₂ p.1 p.2) =
      if i₁ = j₁ ∧ i₂ = j₂ then ((haarScale i₁ : ℝ) * (haarScale i₂ : ℝ))⁻¹ else 0 := by
  have hf : IntegrableOn (Function.uncurry (haarWavelet2D i₁ i₂))
      (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) volume := by
    simpa only [Function.uncurry_def, one_mul] using
      integrableOn_prod_mul_haarWavelet2D (f := fun _ _ ↦ 1)
        (integrableOn_const (C := (1 : ℝ)) (hs := prod_Ico_ne_top 0 1 0 1)) i₁ i₂
  rw [← haarInner2D_eq_setIntegral_prod hf j₁ j₂, haarInner2D_def]
  exact setIntegral_haarWavelet2D_mul hi₁ hi₂ hj₁ hj₂

private lemma partition_prod_haarGridNode (J : ℕ) :
    (⋃ k : Fin (2 * 2 ^ J) × Fin (2 * 2 ^ J),
      Set.Ico (haarGridNode 0 1 J k.1.1) (haarGridNode 0 1 J (k.1.1 + 1)) ×ˢ
        Set.Ico (haarGridNode 0 1 J k.2.1) (haarGridNode 0 1 J (k.2.1 + 1))) =
      Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by
  ext ⟨x, y⟩; simp only [Set.mem_iUnion, Set.mem_prod, Prod.exists]
  have hp := Set.ext_iff.mp (partition_Ico_haarGridNode zero_le_one J)
  simp only [Set.mem_iUnion] at hp; rw [← hp x, ← hp y]
  exact ⟨fun ⟨k₁, k₂, h1, h2⟩ ↦ ⟨⟨k₁, h1⟩, ⟨k₂, h2⟩⟩,
    fun ⟨⟨k₁, h1⟩, ⟨k₂, h2⟩⟩ ↦ ⟨k₁, k₂, h1, h2⟩⟩

private lemma setIntegral_prod_eq_sum_haarGridNode (J : ℕ) {g : ℝ × ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) volume) :
    ∫ p in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1, g p =
      ∑ k : Fin (2 * 2 ^ J) × Fin (2 * 2 ^ J),
        ∫ p in Set.Ico (haarGridNode 0 1 J k.1.1) (haarGridNode 0 1 J (k.1.1 + 1)) ×ˢ
          Set.Ico (haarGridNode 0 1 J k.2.1) (haarGridNode 0 1 J (k.2.1 + 1)), g p := by
  have hdisj : Pairwise (fun a b : Fin (2 * 2 ^ J) × Fin (2 * 2 ^ J) ↦
      Disjoint
        (Set.Ico (haarGridNode 0 1 J a.1.1) (haarGridNode 0 1 J (a.1.1 + 1)) ×ˢ
          Set.Ico (haarGridNode 0 1 J a.2.1) (haarGridNode 0 1 J (a.2.1 + 1)))
        (Set.Ico (haarGridNode 0 1 J b.1.1) (haarGridNode 0 1 J (b.1.1 + 1)) ×ˢ
          Set.Ico (haarGridNode 0 1 J b.2.1) (haarGridNode 0 1 J (b.2.1 + 1)))) := by
    intro a b hne; rw [Set.disjoint_left]; rintro ⟨x, y⟩ ⟨hx1, hy1⟩ ⟨hx2, hy2⟩
    have hpd := pairwise_disjoint_Ico_haarGridNode zero_le_one J
    by_cases h1 : a.1 = b.1
    · exact Set.disjoint_left.mp (hpd (fun h2 ↦ hne (Prod.ext h1 h2))) hy1 hy2
    · exact Set.disjoint_left.mp (hpd h1) hx1 hx2
  rw [← partition_prod_haarGridNode J]
  exact integral_iUnion_fintype (fun _ ↦ measurableSet_Ico.prod measurableSet_Ico) hdisj
    (fun k ↦ hg.mono_set (Set.prod_mono (haarGridNode_Ico_subset zero_le_one k.1.2)
      (haarGridNode_Ico_subset zero_le_one k.2.2)))

/-- Product-integral dyadic square-averaging formula for `haarPartialSum2D (2 * 2 ^ J) f` on each
resolution-$J$ dyadic square $Q_{k_1, k_2} \subset [0, 1)^2$. -/
theorem haarPartialSum2D_two_mul_pow_eq_cellAvg_prod {f : ℝ → ℝ → ℝ}
    (hf : IntegrableOn (Function.uncurry f) (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) volume)
    (J : ℕ) (k₁ k₂ : Fin (2 * 2 ^ J)) {x y : ℝ}
    (hx : x ∈ Set.Ico (haarGridNode 0 1 J k₁.1) (haarGridNode 0 1 J (k₁.1 + 1)))
    (hy : y ∈ Set.Ico (haarGridNode 0 1 J k₂.1) (haarGridNode 0 1 J (k₂.1 + 1))) :
    haarPartialSum2D (2 * 2 ^ J) f x y =
      (2 * 2 ^ J : ℝ) ^ 2 *
        ∫ p in Set.Ico (haarGridNode 0 1 J k₁.1) (haarGridNode 0 1 J (k₁.1 + 1)) ×ˢ
          Set.Ico (haarGridNode 0 1 J k₂.1) (haarGridNode 0 1 J (k₂.1 + 1)), f p.1 p.2 := by
  let cell (l : Fin (2 * 2 ^ J)) := Set.Ico (haarGridNode 0 1 J l.1) (haarGridNode 0 1 J (l.1 + 1))
  let Jf (l₁ l₂ : Fin (2 * 2 ^ J)) := ∫ p in cell l₁ ×ˢ cell l₂, f p.1 p.2
  have hbij1 {g : ℕ → ℝ} :
      ∑ i ∈ Finset.Icc 1 (2 * 2 ^ J), g i = ∑ r : Fin (2 * 2 ^ J), g (r.1 + 1) := by
    refine (Finset.sum_bij (fun (r : Fin (2 * 2 ^ J)) _ ↦ r.1 + 1)
      (fun _ _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
      (fun i hi ↦ ?_) (fun _ _ ↦ rfl)).symm
    rw [Finset.mem_Icc] at hi; exact ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  have hinner (r₁ r₂ : Fin (2 * 2 ^ J)) : haarInner2D f (r₁.1 + 1) (r₂.1 + 1) =
      ∑ l₁ : Fin (2 * 2 ^ J), ∑ l₂ : Fin (2 * 2 ^ J),
        Jf l₁ l₂ * haarMatrix 0 1 J r₁ l₁ * haarMatrix 0 1 J r₂ l₂ := by
    rw [haarInner2D_eq_setIntegral_prod hf,
      setIntegral_prod_eq_sum_haarGridNode J (integrableOn_prod_mul_haarWavelet2D hf _ _),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
    rw [setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico)
      (g := fun p ↦ f p.1 p.2 * (haarMatrix 0 1 J r₁ l₁ * haarMatrix 0 1 J r₂ l₂)) fun p hp ↦ by
        rw [haarWavelet2D_def, haarWavelet_eq_haarMatrix_of_mem_Ico zero_lt_one J r₁ l₁ hp.1,
          haarWavelet_eq_haarMatrix_of_mem_Ico zero_lt_one J r₂ l₂ hp.2],
      integral_mul_const, mul_assoc]
  rw [haarPartialSum2D_def, hbij1]
  simp_rw [hbij1, haarWavelet2D_def, haarWavelet_eq_haarMatrix_of_mem_Ico zero_lt_one J _ k₁ hx,
    haarWavelet_eq_haarMatrix_of_mem_Ico zero_lt_one J _ k₂ hy, haarCoeff2D_def, hinner]
  have hortho (l k : Fin (2 * 2 ^ J)) :
      ∑ r : Fin (2 * 2 ^ J), haarMatrixInv 0 1 J l r * haarMatrix 0 1 J r k =
        if l = k then 1 else 0 := by
    change (haarMatrixInv 0 1 J * haarMatrix 0 1 J) l k = _
    rw [inv_mul_haarMatrix zero_lt_one J, Matrix.one_apply]
  have hswap :
      ∑ r₁ : Fin (2 * 2 ^ J), ∑ r₂ : Fin (2 * 2 ^ J),
          (haarScale (r₁.1 + 1) : ℝ) * (haarScale (r₂.1 + 1) : ℝ) *
            (∑ l₁ : Fin (2 * 2 ^ J), ∑ l₂ : Fin (2 * 2 ^ J),
              Jf l₁ l₂ * haarMatrix 0 1 J r₁ l₁ * haarMatrix 0 1 J r₂ l₂) *
            (haarMatrix 0 1 J r₁ k₁ * haarMatrix 0 1 J r₂ k₂) =
        ∑ l₁ : Fin (2 * 2 ^ J), ∑ l₂ : Fin (2 * 2 ^ J),
          (2 * 2 ^ J : ℝ) ^ 2 * Jf l₁ l₂ *
            (∑ r₁ : Fin (2 * 2 ^ J), haarMatrixInv 0 1 J l₁ r₁ * haarMatrix 0 1 J r₁ k₁) *
            (∑ r₂ : Fin (2 * 2 ^ J), haarMatrixInv 0 1 J l₂ r₂ * haarMatrix 0 1 J r₂ k₂) := by
    simp_rw [haarMatrixInv_apply, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => arg 2; ext r₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext l₁; arg 2; ext r₁; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext l₁; rw [Finset.sum_comm]
    conv_rhs => arg 2; ext l₁; arg 2; ext l₂; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦
      Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
    field_simp
  rw [hswap]
  simp only [hortho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

/-- Iterated-integral dyadic square-averaging formula for `haarPartialSum2D (2 * 2 ^ J) f` on each
resolution-$J$ dyadic square $Q_{k_1, k_2} \subset [0, 1)^2$. -/
theorem haarPartialSum2D_two_mul_pow_eq_cellAvg {f : ℝ → ℝ → ℝ}
    (hf : IntegrableOn (Function.uncurry f) (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) volume)
    (J : ℕ) (k₁ k₂ : Fin (2 * 2 ^ J)) {x y : ℝ}
    (hx : x ∈ Set.Ico (haarGridNode 0 1 J k₁.1) (haarGridNode 0 1 J (k₁.1 + 1)))
    (hy : y ∈ Set.Ico (haarGridNode 0 1 J k₂.1) (haarGridNode 0 1 J (k₂.1 + 1))) :
    haarPartialSum2D (2 * 2 ^ J) f x y =
      (2 * 2 ^ J : ℝ) ^ 2 *
        ∫ u in Set.Ico (haarGridNode 0 1 J k₁.1) (haarGridNode 0 1 J (k₁.1 + 1)),
          ∫ v in Set.Ico (haarGridNode 0 1 J k₂.1) (haarGridNode 0 1 J (k₂.1 + 1)), f u v := by
  rw [haarPartialSum2D_two_mul_pow_eq_cellAvg_prod hf J k₁ k₂ hx hy]
  have hcell : IntegrableOn (Function.uncurry f)
      (Set.Ico (haarGridNode 0 1 J k₁.1) (haarGridNode 0 1 J (k₁.1 + 1)) ×ˢ
        Set.Ico (haarGridNode 0 1 J k₂.1) (haarGridNode 0 1 J (k₂.1 + 1))) volume :=
    hf.mono_set (Set.prod_mono (haarGridNode_Ico_subset zero_le_one k₁.2)
      (haarGridNode_Ico_subset zero_le_one k₂.2))
  rw [IntegrableOn, volume_restrict_prod_eq] at hcell
  rw [volume_restrict_prod_eq, integral_prod (fun p : ℝ × ℝ ↦ f p.1 p.2) hcell]

/-! ### 2. Two-Dimensional $\ell^1$-Lipschitz Haar Decay and Projection Rates -/

private abbrev Lip2D (f : ℝ → ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ x₁ ∈ Set.Icc (0 : ℝ) 1, ∀ y₁ ∈ Set.Icc (0 : ℝ) 1,
    ∀ x₂ ∈ Set.Icc (0 : ℝ) 1, ∀ y₂ ∈ Set.Icc (0 : ℝ) 1,
      |f x₁ y₁ - f x₂ y₂| ≤ C * (|x₁ - x₂| + |y₁ - y₂|)

private lemma continuousOn_prod_of_lipschitz2D {f : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : Lip2D f C) : ContinuousOn (Function.uncurry f) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
  fun p hp ↦ Metric.continuousWithinAt_iff.mpr fun ε hε ↦
    ⟨ε / (2 * C + 1), div_pos hε (by linarith), fun q hq hdist ↦ by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
      rw [Real.dist_eq, Function.uncurry_apply_pair, Function.uncurry_apply_pair]
      have hsum : C * (|q.1 - p.1| + |q.2 - p.2|) ≤ 2 * C * (ε / (2 * C + 1)) := by
        nlinarith [hdist.1.le, hdist.2.le]
      have hlt : 2 * C * (ε / (2 * C + 1)) < (2 * C + 1) * (ε / (2 * C + 1)) :=
        mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
      exact (hf q.1 hq.1 q.2 hq.2 p.1 hp.1 p.2 hp.2).trans_lt
        (hsum.trans_lt (hlt.trans_eq (mul_div_cancel₀ ε (by linarith))))⟩

private lemma integrableOn_prod_Ico_of_continuousOn {f : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry f) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :
    IntegrableOn (Function.uncurry f) (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) volume :=
  (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)

private lemma setIntegral_Ico_abs_haarWavelet (i : ℕ) (hi : 1 ≤ i) :
    ∫ x in Set.Ico (0 : ℝ) 1, |haarWavelet 0 1 i x| = 1 / (haarScale i : ℝ) := by
  have hsq : ∀ x, |haarWavelet 0 1 i x| = haarWavelet 0 1 i x * haarWavelet 0 1 i x := fun x ↦ by
    rcases haarWavelet_mem_values 0 1 i x with h | h | h <;> rw [h] <;> norm_num
  simp_rw [hsq]
  rw [setIntegral_Ico_haarWavelet_mul zero_le_one hi hi, ite_eq_left rfl, sub_zero]

private lemma abs_haarInner2D_le_coord {f : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : Lip2D f C)
    {i₁ i₂ : ℕ} (hi₁ : 1 ≤ i₁) (hi₂ : 2 ≤ i₂) :
    |haarInner2D f i₁ i₂| ≤ C / (4 * (haarScale i₁ : ℝ) * (haarScale i₂ : ℝ) ^ 2) := by
  have hint := integrableOn_prod_mul_haarWavelet2D
    (integrableOn_prod_Ico_of_continuousOn (continuousOn_prod_of_lipschitz2D hC hf)) i₁ i₂
  rw [IntegrableOn, volume_restrict_prod_eq] at hint
  have hinner_int : IntegrableOn
      (fun x ↦ ∫ y in Set.Ico (0 : ℝ) 1, f x y * haarWavelet2D i₁ i₂ x y)
      (Set.Ico (0 : ℝ) 1) volume := hint.integral_prod_left
  have hpt : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      |∫ y in Set.Ico (0 : ℝ) 1, f x y * haarWavelet2D i₁ i₂ x y| ≤
        |haarWavelet 0 1 i₁ x| * (C / (4 * (haarScale i₂ : ℝ) ^ 2)) := fun x hx ↦ by
    have hpull : (∫ y in Set.Ico (0 : ℝ) 1, f x y * haarWavelet2D i₁ i₂ x y) =
        haarWavelet 0 1 i₁ x * haarInner1D (f x) i₂ := by
      rw [haarInner1D_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ico fun y _ ↦ ?_
      rw [haarWavelet2D_def]; ring
    have hlip_y : ∀ y₁ ∈ Set.Icc (0 : ℝ) 1, ∀ y₂ ∈ Set.Icc (0 : ℝ) 1,
        |f x y₁ - f x y₂| ≤ C * |y₁ - y₂| := fun y₁ hy₁ y₂ hy₂ ↦ by
      simpa only [sub_self, abs_zero, zero_add] using
        hf x (Set.Ico_subset_Icc_self hx) y₁ hy₁ x (Set.Ico_subset_Icc_self hx) y₂ hy₂
    rw [hpull, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_haarInner1D_le_of_lipschitz hC hlip_y hi₂) (abs_nonneg _)
  rw [haarInner2D_def]
  calc |∫ x in Set.Ico (0 : ℝ) 1, ∫ y in Set.Ico (0 : ℝ) 1, f x y * haarWavelet2D i₁ i₂ x y|
      ≤ ∫ x in Set.Ico (0 : ℝ) 1,
          |∫ y in Set.Ico (0 : ℝ) 1, f x y * haarWavelet2D i₁ i₂ x y| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun x ↦ ∫ y in Set.Ico (0 : ℝ) 1, f x y * haarWavelet2D i₁ i₂ x y)
    _ ≤ ∫ x in Set.Ico (0 : ℝ) 1,
          |haarWavelet 0 1 i₁ x| * (C / (4 * (haarScale i₂ : ℝ) ^ 2)) :=
        setIntegral_mono_on hinner_int.norm
          (((integrable_haarWavelet 0 1 i₁).norm.integrableOn).mul_const _) measurableSet_Ico hpt
    _ = C / (4 * (haarScale i₁ : ℝ) * (haarScale i₂ : ℝ) ^ 2) := by
        rw [integral_mul_const, setIntegral_Ico_abs_haarWavelet i₁ hi₁]
        have hm1 : (haarScale i₁ : ℝ) ≠ 0 := by exact_mod_cast (haarScale_pos i₁).ne'
        have hm2 : (haarScale i₂ : ℝ) ≠ 0 := by exact_mod_cast (haarScale_pos i₂).ne'
        field_simp

private lemma lipschitz2D_swap {f : ℝ → ℝ → ℝ} {C : ℝ} (hf : Lip2D f C) :
     Lip2D (fun y x ↦ f x y) C :=
  fun y₁ hy₁ x₁ hx₁ y₂ hy₂ x₂ hx₂ ↦ by rw [add_comm]; exact hf x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂

/-- Two-dimensional $\ell^1$-Lipschitz Haar inner-product decay for $i_1, i_2 \ge 2$:
$|I_{i_1, i_2}(f)| \le C / (4 m_1 m_2 \max(m_1, m_2))$. -/
theorem abs_haarInner2D_le_of_lipschitz {f : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x₁ ∈ Set.Icc (0 : ℝ) 1, ∀ y₁ ∈ Set.Icc (0 : ℝ) 1,
      ∀ x₂ ∈ Set.Icc (0 : ℝ) 1, ∀ y₂ ∈ Set.Icc (0 : ℝ) 1,
        |f x₁ y₁ - f x₂ y₂| ≤ C * (|x₁ - x₂| + |y₁ - y₂|))
    {i₁ i₂ : ℕ} (hi₁ : 2 ≤ i₁) (hi₂ : 2 ≤ i₂) :
    |haarInner2D f i₁ i₂| ≤
      C / (4 * (haarScale i₁ : ℝ) * (haarScale i₂ : ℝ) *
        max (haarScale i₁ : ℝ) (haarScale i₂ : ℝ)) := by
  rcases le_total (haarScale i₁ : ℝ) (haarScale i₂ : ℝ) with hle | hge
  · rw [max_eq_right hle]
    exact (abs_haarInner2D_le_coord hC hf (by omega) hi₂).trans_eq (by ring)
  · rw [max_eq_left hge,
      haarInner2D_swap (integrableOn_prod_Ico_of_continuousOn
        (continuousOn_prod_of_lipschitz2D hC hf))]
    exact (abs_haarInner2D_le_coord hC (lipschitz2D_swap hf) (by omega) hi₁).trans_eq (by ring)

/-- Equal-scale specialization $|I_{i_1, i_2}(f)| \le C / (4 m_1^3)$ for $2 \le i_1, i_2$ with
$m_1 = m_2$. -/
theorem abs_haarInner2D_le_of_lipschitz_eq_scale {f : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x₁ ∈ Set.Icc (0 : ℝ) 1, ∀ y₁ ∈ Set.Icc (0 : ℝ) 1,
      ∀ x₂ ∈ Set.Icc (0 : ℝ) 1, ∀ y₂ ∈ Set.Icc (0 : ℝ) 1,
        |f x₁ y₁ - f x₂ y₂| ≤ C * (|x₁ - x₂| + |y₁ - y₂|))
    {i₁ i₂ : ℕ} (hi₁ : 2 ≤ i₁) (hi₂ : 2 ≤ i₂) (hsc : haarScale i₁ = haarScale i₂) :
    |haarInner2D f i₁ i₂| ≤ C / (4 * (haarScale i₁ : ℝ) ^ 3) := by
  refine (abs_haarInner2D_le_of_lipschitz hC hf hi₁ hi₂).trans_eq ?_
  rw [← hsc, max_self]; ring

/-- Two-dimensional $\ell^1$-Lipschitz Haar coefficient decay for $i_1, i_2 \ge 2$:
$|a_{i_1, i_2}(f)| \le C / (4 \max(m_1, m_2))$. -/
theorem abs_haarCoeff2D_le_of_lipschitz {f : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x₁ ∈ Set.Icc (0 : ℝ) 1, ∀ y₁ ∈ Set.Icc (0 : ℝ) 1,
      ∀ x₂ ∈ Set.Icc (0 : ℝ) 1, ∀ y₂ ∈ Set.Icc (0 : ℝ) 1,
        |f x₁ y₁ - f x₂ y₂| ≤ C * (|x₁ - x₂| + |y₁ - y₂|))
    {i₁ i₂ : ℕ} (hi₁ : 2 ≤ i₁) (hi₂ : 2 ≤ i₂) :
    |haarCoeff2D f i₁ i₂| ≤ C / (4 * max (haarScale i₁ : ℝ) (haarScale i₂ : ℝ)) := by
  have hm1 : (0 : ℝ) < (haarScale i₁ : ℝ) := by exact_mod_cast haarScale_pos i₁
  have hm2 : (0 : ℝ) < (haarScale i₂ : ℝ) := by exact_mod_cast haarScale_pos i₂
  have hmax : (0 : ℝ) < max (haarScale i₁ : ℝ) (haarScale i₂ : ℝ) := lt_max_of_lt_left hm1
  rw [haarCoeff2D_def, abs_mul, abs_mul, abs_of_pos hm1, abs_of_pos hm2]
  calc (haarScale i₁ : ℝ) * (haarScale i₂ : ℝ) * |haarInner2D f i₁ i₂|
      ≤ (haarScale i₁ : ℝ) * (haarScale i₂ : ℝ) *
          (C / (4 * (haarScale i₁ : ℝ) * (haarScale i₂ : ℝ) *
            max (haarScale i₁ : ℝ) (haarScale i₂ : ℝ))) :=
        mul_le_mul_of_nonneg_left (abs_haarInner2D_le_of_lipschitz hC hf hi₁ hi₂)
          (mul_nonneg hm1.le hm2.le)
    _ = C / (4 * max (haarScale i₁ : ℝ) (haarScale i₂ : ℝ)) := by
        have h1 := hm1.ne'; have h2 := hm2.ne'; have hm := hmax.ne'; field_simp

/-- Equal-scale specialization $|a_{i_1, i_2}(f)| \le C / (4 m_1)$ for $2 \le i_1, i_2$ with
$m_1 = m_2$. -/
theorem abs_haarCoeff2D_le_of_lipschitz_eq_scale {f : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x₁ ∈ Set.Icc (0 : ℝ) 1, ∀ y₁ ∈ Set.Icc (0 : ℝ) 1,
      ∀ x₂ ∈ Set.Icc (0 : ℝ) 1, ∀ y₂ ∈ Set.Icc (0 : ℝ) 1,
        |f x₁ y₁ - f x₂ y₂| ≤ C * (|x₁ - x₂| + |y₁ - y₂|))
    {i₁ i₂ : ℕ} (hi₁ : 2 ≤ i₁) (hi₂ : 2 ≤ i₂) (hsc : haarScale i₁ = haarScale i₂) :
    |haarCoeff2D f i₁ i₂| ≤ C / (4 * (haarScale i₁ : ℝ)) := by
  refine (abs_haarCoeff2D_le_of_lipschitz hC hf hi₁ hi₂).trans_eq ?_
  rw [← hsc, max_self]

/-- Boundary scaling mode bound $|I_{i_1, 1}(f)| \le C / (4 m_1^2)$ for $i_1 \ge 2$. -/
theorem abs_haarInner2D_right_one_le_of_lipschitz {f : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x₁ ∈ Set.Icc (0 : ℝ) 1, ∀ y₁ ∈ Set.Icc (0 : ℝ) 1,
      ∀ x₂ ∈ Set.Icc (0 : ℝ) 1, ∀ y₂ ∈ Set.Icc (0 : ℝ) 1,
        |f x₁ y₁ - f x₂ y₂| ≤ C * (|x₁ - x₂| + |y₁ - y₂|))
    {i₁ : ℕ} (hi₁ : 2 ≤ i₁) :
    |haarInner2D f i₁ 1| ≤ C / (4 * (haarScale i₁ : ℝ) ^ 2) := by
  rw [haarInner2D_swap (integrableOn_prod_Ico_of_continuousOn
    (continuousOn_prod_of_lipschitz2D hC hf))]
  simpa only [haarScale_one, Nat.cast_one, mul_one] using
    abs_haarInner2D_le_coord hC (lipschitz2D_swap hf) le_rfl hi₁

/-- Boundary scaling mode coefficient bound $|a_{i_1, 1}(f)| \le C / (4 m_1)$ for $i_1 \ge 2$. -/
theorem abs_haarCoeff2D_right_one_le_of_lipschitz {f : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x₁ ∈ Set.Icc (0 : ℝ) 1, ∀ y₁ ∈ Set.Icc (0 : ℝ) 1,
      ∀ x₂ ∈ Set.Icc (0 : ℝ) 1, ∀ y₂ ∈ Set.Icc (0 : ℝ) 1,
        |f x₁ y₁ - f x₂ y₂| ≤ C * (|x₁ - x₂| + |y₁ - y₂|))
    {i₁ : ℕ} (hi₁ : 2 ≤ i₁) :
    |haarCoeff2D f i₁ 1| ≤ C / (4 * (haarScale i₁ : ℝ)) := by
  have hm1 : (0 : ℝ) < (haarScale i₁ : ℝ) := by exact_mod_cast haarScale_pos i₁
  rw [haarCoeff2D_def, haarScale_one, Nat.cast_one, mul_one, abs_mul, abs_of_pos hm1]
  calc (haarScale i₁ : ℝ) * |haarInner2D f i₁ 1|
      ≤ (haarScale i₁ : ℝ) * (C / (4 * (haarScale i₁ : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (abs_haarInner2D_right_one_le_of_lipschitz hC hf hi₁) hm1.le
    _ = C / (4 * (haarScale i₁ : ℝ)) := by have h1 := hm1.ne'; field_simp

/-- Boundary scaling mode bound $|I_{1, i_2}(f)| \le C / (4 m_2^2)$ for $i_2 \ge 2$. -/
theorem abs_haarInner2D_left_one_le_of_lipschitz {f : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x₁ ∈ Set.Icc (0 : ℝ) 1, ∀ y₁ ∈ Set.Icc (0 : ℝ) 1,
      ∀ x₂ ∈ Set.Icc (0 : ℝ) 1, ∀ y₂ ∈ Set.Icc (0 : ℝ) 1,
        |f x₁ y₁ - f x₂ y₂| ≤ C * (|x₁ - x₂| + |y₁ - y₂|))
    {i₂ : ℕ} (hi₂ : 2 ≤ i₂) :
    |haarInner2D f 1 i₂| ≤ C / (4 * (haarScale i₂ : ℝ) ^ 2) := by
  simpa only [haarScale_one, Nat.cast_one, mul_one] using
    abs_haarInner2D_le_coord hC hf le_rfl hi₂

/-- Boundary scaling mode coefficient bound $|a_{1, i_2}(f)| \le C / (4 m_2)$ for $i_2 \ge 2$. -/
theorem abs_haarCoeff2D_left_one_le_of_lipschitz {f : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x₁ ∈ Set.Icc (0 : ℝ) 1, ∀ y₁ ∈ Set.Icc (0 : ℝ) 1,
      ∀ x₂ ∈ Set.Icc (0 : ℝ) 1, ∀ y₂ ∈ Set.Icc (0 : ℝ) 1,
        |f x₁ y₁ - f x₂ y₂| ≤ C * (|x₁ - x₂| + |y₁ - y₂|))
    {i₂ : ℕ} (hi₂ : 2 ≤ i₂) :
    |haarCoeff2D f 1 i₂| ≤ C / (4 * (haarScale i₂ : ℝ)) := by
  have hm2 : (0 : ℝ) < (haarScale i₂ : ℝ) := by exact_mod_cast haarScale_pos i₂
  rw [haarCoeff2D_def, haarScale_one, Nat.cast_one, one_mul, abs_mul, abs_of_pos hm2]
  calc (haarScale i₂ : ℝ) * |haarInner2D f 1 i₂|
      ≤ (haarScale i₂ : ℝ) * (C / (4 * (haarScale i₂ : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (abs_haarInner2D_left_one_le_of_lipschitz hC hf hi₂) hm2.le
    _ = C / (4 * (haarScale i₂ : ℝ)) := by have h2 := hm2.ne'; field_simp

/-- Combined 2D $\ell^1$-Lipschitz tail bound: whenever $i_1, i_2 \ge 1$ and either
$i_1 > 2 \cdot 2^J$ or $i_2 > 2 \cdot 2^J$, $|a_{i_1, i_2}(f)| \le C / (8 \cdot 2^J)$. -/
theorem abs_haarCoeff2D_le_of_lipschitz_tail {f : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x₁ ∈ Set.Icc (0 : ℝ) 1, ∀ y₁ ∈ Set.Icc (0 : ℝ) 1,
      ∀ x₂ ∈ Set.Icc (0 : ℝ) 1, ∀ y₂ ∈ Set.Icc (0 : ℝ) 1,
        |f x₁ y₁ - f x₂ y₂| ≤ C * (|x₁ - x₂| + |y₁ - y₂|))
    {J i₁ i₂ : ℕ} (hi₁ : 1 ≤ i₁) (hi₂ : 1 ≤ i₂)
    (htail : 2 * 2 ^ J < i₁ ∨ 2 * 2 ^ J < i₂) :
    |haarCoeff2D f i₁ i₂| ≤ C / (8 * (2 ^ J : ℝ)) := by
  have hsc_lt {i : ℕ} (h : 2 * 2 ^ J < i) : 2 ≤ i ∧ 2 * (2 ^ J : ℝ) ≤ (haarScale i : ℝ) := by
    refine ⟨by have := Nat.two_pow_pos J; omega, ?_⟩
    have hj : J + 1 ≤ haarLevel i := Nat.succ_le_of_lt (lt_haarLevel_iff.mpr h)
    have hpow : 2 * 2 ^ J ≤ haarScale i := by
      rw [haarScale_def, ← pow_succ']; exact Nat.pow_le_pow_right two_pos hj
    exact_mod_cast hpow
  rcases htail with h1 | h2
  · obtain ⟨hi₁2, hsc⟩ := hsc_lt h1
    rcases eq_or_lt_of_le hi₂ with rfl | hi₂2
    · exact (abs_haarCoeff2D_right_one_le_of_lipschitz hC hf hi₁2).trans
        (div_le_div_of_nonneg_left hC (by positivity) (by linarith))
    · exact (abs_haarCoeff2D_le_of_lipschitz hC hf hi₁2 hi₂2).trans
        (div_le_div_of_nonneg_left hC (by positivity)
          (by linarith [le_max_left (haarScale i₁ : ℝ) (haarScale i₂ : ℝ)]))
  · obtain ⟨hi₂2, hsc⟩ := hsc_lt h2
    rcases eq_or_lt_of_le hi₁ with rfl | hi₁2
    · exact (abs_haarCoeff2D_left_one_le_of_lipschitz hC hf hi₂2).trans
        (div_le_div_of_nonneg_left hC (by positivity) (by linarith))
    · exact (abs_haarCoeff2D_le_of_lipschitz hC hf hi₁2 hi₂2).trans
        (div_le_div_of_nonneg_left hC (by positivity)
          (by linarith [le_max_right (haarScale i₁ : ℝ) (haarScale i₂ : ℝ)]))

private lemma volume_real_gridSquare (J : ℕ) (k₁ k₂ : Fin (2 * 2 ^ J)) :
    volume.real (Set.Ico (haarGridNode 0 1 J k₁.1) (haarGridNode 0 1 J (k₁.1 + 1)) ×ˢ
      Set.Ico (haarGridNode 0 1 J k₂.1) (haarGridNode 0 1 J (k₂.1 + 1))) =
      ((2 * 2 ^ J : ℝ) ^ 2)⁻¹ := by
  have hstep : 0 ≤ haarGridStep 0 1 J := (haarGridStep_pos zero_lt_one J).le
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
    haarGridNode_succ_sub, haarGridNode_succ_sub, ← ENNReal.ofReal_mul hstep,
    ENNReal.toReal_ofReal (mul_nonneg hstep hstep), haarGridStep_zero_one]
  field_simp

/-- Uniform pointwise error bound $|f(x, y) - (S_{2 \cdot 2^J}^{(2)} f)(x, y)| \le C / 2^J$ on
$[0, 1)^2$ for a 2D $\ell^1$-Lipschitz function $f$. -/
theorem abs_sub_haarPartialSum2D_le_of_lipschitz {f : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x₁ ∈ Set.Icc (0 : ℝ) 1, ∀ y₁ ∈ Set.Icc (0 : ℝ) 1,
      ∀ x₂ ∈ Set.Icc (0 : ℝ) 1, ∀ y₂ ∈ Set.Icc (0 : ℝ) 1,
        |f x₁ y₁ - f x₂ y₂| ≤ C * (|x₁ - x₂| + |y₁ - y₂|))
    (J : ℕ) {x y : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    |f x y - haarPartialSum2D (2 * 2 ^ J) f x y| ≤ C / (2 ^ J : ℝ) := by
  have hp := Set.ext_iff.mp (partition_Ico_haarGridNode zero_le_one J)
  obtain ⟨k₁, hk₁⟩ := Set.mem_iUnion.mp ((hp x).mpr hx)
  obtain ⟨k₂, hk₂⟩ := Set.mem_iUnion.mp ((hp y).mpr hy)
  let Q := Set.Ico (haarGridNode 0 1 J k₁.1) (haarGridNode 0 1 J (k₁.1 + 1)) ×ˢ
    Set.Ico (haarGridNode 0 1 J k₂.1) (haarGridNode 0 1 J (k₂.1 + 1))
  have hint := integrableOn_prod_Ico_of_continuousOn (continuousOn_prod_of_lipschitz2D hC hf)
  have hQ_sub : Q ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 :=
    Set.prod_mono (haarGridNode_Ico_subset zero_le_one k₁.2)
      (haarGridNode_Ico_subset zero_le_one k₂.2)
  have hint_Q : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) Q volume := hint.mono_set hQ_sub
  rw [haarPartialSum2D_two_mul_pow_eq_cellAvg_prod hint J k₁ k₂ hk₁ hk₂]
  have hvol := volume_real_gridSquare J k₁ k₂
  have h2 : (2 * 2 ^ J : ℝ) ^ 2 ≠ 0 := by positivity
  have hconst : f x y = (2 * 2 ^ J : ℝ) ^ 2 * ∫ _p in Q, f x y := by
    rw [setIntegral_const, smul_eq_mul, hvol, mul_inv_cancel_left₀ h2]
  have hci : IntegrableOn (fun _ : ℝ × ℝ ↦ f x y) Q volume :=
    integrableOn_const (C := f x y) (hs := prod_Ico_ne_top _ _ _ _)
  have hdiff : f x y - (2 * 2 ^ J : ℝ) ^ 2 * ∫ p in Q, f p.1 p.2 =
      (2 * 2 ^ J : ℝ) ^ 2 * ∫ p in Q, (f x y - f p.1 p.2) := by
    rw [integral_sub hci hint_Q, mul_sub, ← hconst]
  rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * 2 ^ J : ℝ) ^ 2)]
  have hpt : ∀ p ∈ Q, |f x y - f p.1 p.2| ≤ C / (2 ^ J : ℝ) := fun p hpQ ↦ by
    have hp_Icc : p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Set.Ico_subset_Icc_self (hQ_sub hpQ).1, Set.Ico_subset_Icc_self (hQ_sub hpQ).2⟩
    have hs1 := haarGridNode_succ_sub 0 1 J k₁.1; have hs2 := haarGridNode_succ_sub 0 1 J k₂.1
    have hdx : |x - p.1| ≤ haarGridStep 0 1 J :=
      abs_le.mpr ⟨by linarith [hk₁.1, hpQ.1.2], by linarith [hk₁.2, hpQ.1.1]⟩
    have hdy : |y - p.2| ≤ haarGridStep 0 1 J :=
      abs_le.mpr ⟨by linarith [hk₂.1, hpQ.2.2], by linarith [hk₂.2, hpQ.2.1]⟩
    calc |f x y - f p.1 p.2|
        ≤ C * (|x - p.1| + |y - p.2|) :=
          hf x (Set.Ico_subset_Icc_self hx) y (Set.Ico_subset_Icc_self hy) p.1 hp_Icc.1 p.2 hp_Icc.2
      _ ≤ C * (haarGridStep 0 1 J + haarGridStep 0 1 J) :=
          mul_le_mul_of_nonneg_left (add_le_add hdx hdy) hC
      _ = C / (2 ^ J : ℝ) := by
          rw [haarGridStep_zero_one]; have hp2 : (2 ^ J : ℝ) ≠ 0 := by positivity
          field_simp; ring
  have hnorm_le : |∫ p in Q, (f x y - f p.1 p.2)| ≤ ∫ p in Q, |f x y - f p.1 p.2| := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun p : ℝ × ℝ ↦ f x y - f p.1 p.2)
  have hmono_le : ∫ p in Q, |f x y - f p.1 p.2| ≤ ∫ _p in Q, C / (2 ^ J : ℝ) :=
    setIntegral_mono_on (hci.sub hint_Q).norm
      (integrableOn_const (C := C / (2 ^ J : ℝ)) (hs := prod_Ico_ne_top _ _ _ _))
      (measurableSet_Ico.prod measurableSet_Ico) hpt
  calc (2 * 2 ^ J : ℝ) ^ 2 * |∫ p in Q, (f x y - f p.1 p.2)|
      ≤ (2 * 2 ^ J : ℝ) ^ 2 * ∫ _p in Q, C / (2 ^ J : ℝ) := by
        gcongr; exact hnorm_le.trans hmono_le
    _ = C / (2 ^ J : ℝ) := by rw [setIntegral_const, smul_eq_mul, hvol, mul_inv_cancel_left₀ h2]

private lemma integrableOn_prod_sq_sub_haarPartialSum2D_of_lipschitz {f : ℝ → ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : Lip2D f C) (J : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ (f p.1 p.2 - haarPartialSum2D (2 * 2 ^ J) f p.1 p.2) ^ 2)
      (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) volume := by
  have hint := integrableOn_prod_Ico_of_continuousOn (continuousOn_prod_of_lipschitz2D hC hf)
  have hm_S : Measurable (fun p : ℝ × ℝ ↦ haarPartialSum2D (2 * 2 ^ J) f p.1 p.2) :=
    Finset.measurable_sum _ fun i₁ _ ↦ Finset.measurable_sum _ fun i₂ _ ↦
      measurable_const.mul (((measurable_haarWavelet 0 1 i₁).comp measurable_fst).mul
        ((measurable_haarWavelet 0 1 i₂).comp measurable_snd))
  refine (integrableOn_const (C := (C / (2 ^ J : ℝ)) ^ 2) (hs := prod_Ico_ne_top 0 1 0 1)).mono'
    ((hint.aestronglyMeasurable.sub hm_S.aestronglyMeasurable.restrict).pow 2) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_haarPartialSum2D_le_of_lipschitz hC hf J hp.1 hp.2)
    2

/-- Squared $L^2([0, 1)^2)$ Haar projection rate (product-measure form) for a 2D $\ell^1$-Lipschitz
function: $\iint_{[0, 1)^2} (f - S_{2 \cdot 2^J}^{(2)} f)^2 \le C^2 / (4 \cdot (2^J)^2)$. -/
theorem setIntegral_prod_sq_sub_haarPartialSum2D_le_of_lipschitz {f : ℝ → ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C)
    (hf : ∀ x₁ ∈ Set.Icc (0 : ℝ) 1, ∀ y₁ ∈ Set.Icc (0 : ℝ) 1,
      ∀ x₂ ∈ Set.Icc (0 : ℝ) 1, ∀ y₂ ∈ Set.Icc (0 : ℝ) 1,
        |f x₁ y₁ - f x₂ y₂| ≤ C * (|x₁ - x₂| + |y₁ - y₂|))
    (J : ℕ) :
    ∫ p in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1,
        (f p.1 p.2 - haarPartialSum2D (2 * 2 ^ J) f p.1 p.2) ^ 2 ≤
      C ^ 2 / (4 * (2 ^ J : ℝ) ^ 2) := by
  have hcont := continuousOn_prod_of_lipschitz2D hC hf
  have hint := integrableOn_prod_Ico_of_continuousOn hcont
  let err (p : ℝ × ℝ) := (f p.1 p.2 - haarPartialSum2D (2 * 2 ^ J) f p.1 p.2) ^ 2
  rw [setIntegral_prod_eq_sum_haarGridNode J
    (integrableOn_prod_sq_sub_haarPartialSum2D_of_lipschitz hC hf J)]
  have hdist_colloc (k : Fin (2 * 2 ^ J)) {z : ℝ}
      (hz : z ∈ Set.Ico (haarGridNode 0 1 J k.1) (haarGridNode 0 1 J (k.1 + 1))) :
      |z - haarCollocNode 0 1 J k| ≤ haarGridStep 0 1 J / 2 := by
    have hs := haarGridNode_succ_sub 0 1 J k.1
    rw [haarCollocNode_def]; exact abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hcell_le : ∀ k : Fin (2 * 2 ^ J) × Fin (2 * 2 ^ J),
      ∫ p in Set.Ico (haarGridNode 0 1 J k.1.1) (haarGridNode 0 1 J (k.1.1 + 1)) ×ˢ
        Set.Ico (haarGridNode 0 1 J k.2.1) (haarGridNode 0 1 J (k.2.1 + 1)), err p ≤
        ((2 * 2 ^ J : ℝ) ^ 2)⁻¹ * (C ^ 2 / (4 * (2 ^ J : ℝ) ^ 2)) := fun ⟨k₁, k₂⟩ ↦ by
    let Q := Set.Ico (haarGridNode 0 1 J k₁.1) (haarGridNode 0 1 J (k₁.1 + 1)) ×ˢ
      Set.Ico (haarGridNode 0 1 J k₂.1) (haarGridNode 0 1 J (k₂.1 + 1))
    have hQ_sub : Q ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 :=
      Set.prod_mono (haarGridNode_Ico_subset zero_le_one k₁.2)
        (haarGridNode_Ico_subset zero_le_one k₂.2)
    have hvol := volume_real_gridSquare J k₁ k₂
    let m := (2 * 2 ^ J : ℝ) ^ 2 * ∫ p in Q, f p.1 p.2
    let c₁ := haarCollocNode 0 1 J k₁; let c₂ := haarCollocNode 0 1 J k₂; let K := f c₁ c₂
    have hcongr : ∫ p in Q, err p = ∫ p in Q, (f p.1 p.2 - m) ^ 2 :=
      setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico) fun p hp ↦ by
        dsimp only [err, m]
        rw [haarPartialSum2D_two_mul_pow_eq_cellAvg_prod hint J k₁ k₂ hp.1 hp.2]
    have hfQ : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) Q volume := hint.mono_set hQ_sub
    have hsq_int (v : ℝ) : IntegrableOn (fun p : ℝ × ℝ ↦ (f p.1 p.2 - v) ^ 2) Q volume :=
      ((hcont.sub continuousOn_const).pow 2 |>.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (hQ_sub.trans (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self))
    have hpyth_Q : ∫ p in Q, (f p.1 p.2 - K) ^ 2 =
        (∫ p in Q, (f p.1 p.2 - m) ^ 2) + volume.real Q * (m - K) ^ 2 := by
      have hexp : ∀ p : ℝ × ℝ, (f p.1 p.2 - K) ^ 2 =
          ((f p.1 p.2 - m) ^ 2 + (m - K) ^ 2) + 2 * (m - K) * (f p.1 p.2 - m) := fun _ ↦ by ring
      have hc1 : IntegrableOn (fun _ : ℝ × ℝ ↦ (m - K) ^ 2) Q volume :=
        integrableOn_const (C := (m - K) ^ 2) (hs := prod_Ico_ne_top _ _ _ _)
      have hfm_c1 : IntegrableOn (fun p : ℝ × ℝ ↦ (f p.1 p.2 - m) ^ 2 + (m - K) ^ 2) Q volume :=
        (hsq_int m).add hc1
      have hcm : IntegrableOn (fun _ : ℝ × ℝ ↦ m) Q volume :=
        integrableOn_const (C := m) (hs := prod_Ico_ne_top _ _ _ _)
      have hc2 : IntegrableOn (fun p : ℝ × ℝ ↦ 2 * (m - K) * (f p.1 p.2 - m)) Q volume :=
        (hfQ.sub hcm).const_mul (2 * (m - K))
      rw [setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico) fun p _ ↦ hexp p,
        integral_add hfm_c1 hc2, integral_add (hsq_int m) hc1, integral_const_mul,
        integral_sub hfQ hcm, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
      dsimp only [m]; rw [hvol]
      field_simp; ring
    have hvar_le : ∫ p in Q, (f p.1 p.2 - m) ^ 2 ≤ ∫ p in Q, (f p.1 p.2 - K) ^ 2 := by
      have hnn : 0 ≤ volume.real Q * (m - K) ^ 2 := mul_nonneg measureReal_nonneg (sq_nonneg _)
      linarith
    have hpt_K : ∀ p ∈ Q, (f p.1 p.2 - K) ^ 2 ≤ C ^ 2 / (4 * (2 ^ J : ℝ) ^ 2) := fun p hpQ ↦ by
      have hc1_mem := Set.Ioo_subset_Icc_self (haarCollocNode_mem_Ioo zero_lt_one J k₁)
      have hc2_mem := Set.Ioo_subset_Icc_self (haarCollocNode_mem_Ioo zero_lt_one J k₂)
      have hp_Icc : p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨Set.Ico_subset_Icc_self (hQ_sub hpQ).1, Set.Ico_subset_Icc_self (hQ_sub hpQ).2⟩
      have hlip : |f p.1 p.2 - K| ≤ C / (2 * (2 ^ J : ℝ)) := by
        calc |f p.1 p.2 - K|
            ≤ C * (|p.1 - c₁| + |p.2 - c₂|) := hf p.1 hp_Icc.1 p.2 hp_Icc.2 c₁ hc1_mem c₂ hc2_mem
          _ ≤ C * (haarGridStep 0 1 J / 2 + haarGridStep 0 1 J / 2) :=
              mul_le_mul_of_nonneg_left
                (add_le_add (hdist_colloc k₁ hpQ.1) (hdist_colloc k₂ hpQ.2)) hC
          _ = C / (2 * (2 ^ J : ℝ)) := by rw [haarGridStep_zero_one]; ring
      calc (f p.1 p.2 - K) ^ 2 = |f p.1 p.2 - K| ^ 2 := (sq_abs _).symm
        _ ≤ (C / (2 * (2 ^ J : ℝ))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlip 2
        _ = C ^ 2 / (4 * (2 ^ J : ℝ) ^ 2) := by ring
    rw [hcongr]
    exact hvar_le.trans ((setIntegral_mono_on (hsq_int K)
      (integrableOn_const (C := C ^ 2 / (4 * (2 ^ J : ℝ) ^ 2)) (hs := prod_Ico_ne_top _ _ _ _))
      (measurableSet_Ico.prod measurableSet_Ico) hpt_K).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, hvol]))
  calc ∑ k : Fin (2 * 2 ^ J) × Fin (2 * 2 ^ J),
          ∫ p in Set.Ico (haarGridNode 0 1 J k.1.1) (haarGridNode 0 1 J (k.1.1 + 1)) ×ˢ
            Set.Ico (haarGridNode 0 1 J k.2.1) (haarGridNode 0 1 J (k.2.1 + 1)), err p
      ≤ ∑ _k : Fin (2 * 2 ^ J) × Fin (2 * 2 ^ J),
          ((2 * 2 ^ J : ℝ) ^ 2)⁻¹ * (C ^ 2 / (4 * (2 ^ J : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun k _ ↦ hcell_le k
    _ = C ^ 2 / (4 * (2 ^ J : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp

/-- Squared $L^2([0, 1)^2)$ Haar projection rate (iterated-integral form) for a 2D
$\ell^1$-Lipschitz function. -/
theorem setIntegral_sq_sub_haarPartialSum2D_le_of_lipschitz {f : ℝ → ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C)
    (hf : ∀ x₁ ∈ Set.Icc (0 : ℝ) 1, ∀ y₁ ∈ Set.Icc (0 : ℝ) 1,
      ∀ x₂ ∈ Set.Icc (0 : ℝ) 1, ∀ y₂ ∈ Set.Icc (0 : ℝ) 1,
        |f x₁ y₁ - f x₂ y₂| ≤ C * (|x₁ - x₂| + |y₁ - y₂|))
    (J : ℕ) :
    (∫ x in Set.Ico (0 : ℝ) 1, ∫ y in Set.Ico (0 : ℝ) 1,
        (f x y - haarPartialSum2D (2 * 2 ^ J) f x y) ^ 2) ≤
      C ^ 2 / (4 * (2 ^ J : ℝ) ^ 2) := by
  have herr_int := integrableOn_prod_sq_sub_haarPartialSum2D_of_lipschitz hC hf J
  rw [IntegrableOn, volume_restrict_prod_eq] at herr_int
  rw [← integral_prod _ herr_int, ← volume_restrict_prod_eq]
  exact setIntegral_prod_sq_sub_haarPartialSum2D_le_of_lipschitz hC hf J

/-! ### 3. Bounded Mixed-Difference Decay and Sharpness Benchmarks -/

private lemma prod_image_add_eq {s t : Set ℝ} {u v : ℝ} :
    ((fun x ↦ x + u) '' s) ×ˢ ((fun y ↦ y + v) '' t) =
      (fun p : ℝ × ℝ ↦ (p.1 + u, p.2 + v)) '' (s ×ˢ t) := by
  ext ⟨x, y⟩; simp only [Set.mem_prod, Set.mem_image, Prod.exists]
  exact ⟨fun ⟨⟨x₀, hx₀, h1⟩, ⟨y₀, hy₀, h2⟩⟩ ↦ ⟨x₀, y₀, ⟨hx₀, hy₀⟩, Prod.ext h1 h2⟩,
    fun ⟨x₀, y₀, ⟨hx₀, hy₀⟩, h⟩ ↦ ⟨⟨x₀, hx₀, congrArg Prod.fst h⟩, ⟨y₀, hy₀, congrArg Prod.snd h⟩⟩⟩

private lemma measurePreserving_prod_add (u v : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 + u, p.2 + v)) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (measurePreserving_add_right volume u).prod (measurePreserving_add_right volume v)

private lemma integral_prod_add_eq {f : ℝ × ℝ → ℝ} {s t s' t' : Set ℝ} {u v : ℝ}
    (hs : s' = (fun x ↦ x + u) '' s) (ht : t' = (fun y ↦ y + v) '' t) :
    (∫ p in s' ×ˢ t', f p) = ∫ p in s ×ˢ t, f (p.1 + u, p.2 + v) := by
  let φ : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.addRight u).prodCongr (MeasurableEquiv.addRight v)
  have heq : s' ×ˢ t' = φ '' (s ×ˢ t) := by rw [hs, ht, prod_image_add_eq]; rfl
  rw [heq]
  exact (measurePreserving_prod_add u v).setIntegral_image_emb φ.measurableEmbedding f (s ×ˢ t)

private lemma integrableOn_prod_comp_add {f : ℝ × ℝ → ℝ} {s t s' t' : Set ℝ} {u v : ℝ}
    (hs : s' = (fun x ↦ x + u) '' s) (ht : t' = (fun y ↦ y + v) '' t)
    (hf : IntegrableOn f (s' ×ˢ t') volume) :
    IntegrableOn (fun p : ℝ × ℝ ↦ f (p.1 + u, p.2 + v)) (s ×ˢ t) volume := by
  let φ : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.addRight u).prodCongr (MeasurableEquiv.addRight v)
  have heq : s' ×ˢ t' = φ '' (s ×ˢ t) := by rw [hs, ht, prod_image_add_eq]; rfl
  rw [heq] at hf
  exact ((measurePreserving_prod_add u v).integrableOn_image φ.measurableEmbedding).mp hf

private lemma Ico_shift_eq {a b c δ : ℝ} (h1 : b - a = δ) (h2 : c - b = δ) :
    Set.Ico b c = (fun x ↦ x + δ) '' Set.Ico a b := by
  ext x; simp only [Set.mem_Ico, Set.mem_image]
  exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨x - δ, ⟨by linarith [hx1], by linarith [hx2]⟩, by ring⟩,
    fun ⟨y, ⟨hy1, hy2⟩, hy⟩ ↦ ⟨by linarith [hy1, hy], by linarith [hy2, hy]⟩⟩

private lemma haarInner2D_of_two_le_eq_four_corners {f : ℝ → ℝ → ℝ}
    (hf_int : IntegrableOn (Function.uncurry f) (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) volume)
    {i₁ i₂ : ℕ} (hi₁ : 2 ≤ i₁) (hi₂ : 2 ≤ i₂) :
    haarInner2D f i₁ i₂ =
      ∫ p in Set.Ico (haarNode1 0 1 i₁) (haarNode2 0 1 i₁) ×ˢ
          Set.Ico (haarNode1 0 1 i₂) (haarNode2 0 1 i₂),
        (f p.1 p.2 - f (p.1 + 1 / (2 * (haarScale i₁ : ℝ))) p.2 -
          f p.1 (p.2 + 1 / (2 * (haarScale i₂ : ℝ))) +
          f (p.1 + 1 / (2 * (haarScale i₁ : ℝ))) (p.2 + 1 / (2 * (haarScale i₂ : ℝ)))) := by
  let a₁ := haarNode1 0 1 i₁; let b₁ := haarNode2 0 1 i₁; let c₁ := haarNode3 0 1 i₁
  let a₂ := haarNode1 0 1 i₂; let b₂ := haarNode2 0 1 i₂; let c₂ := haarNode3 0 1 i₂
  let δ₁ := 1 / (2 * (haarScale i₁ : ℝ)); let δ₂ := 1 / (2 * (haarScale i₂ : ℝ))
  have ha₁0 := le_haarNode1 zero_le_one i₁; have hab₁ := haarNode1_le_haarNode2 zero_le_one i₁
  have hbc₁ := haarNode2_le_haarNode3 zero_le_one i₁; have hc₁1 := haarNode3_le zero_le_one i₁
  have ha₂0 := le_haarNode1 zero_le_one i₂; have hab₂ := haarNode1_le_haarNode2 zero_le_one i₂
  have hbc₂ := haarNode2_le_haarNode3 zero_le_one i₂; have hc₂1 := haarNode3_le zero_le_one i₂
  have himg1 := Ico_shift_eq (δ := δ₁) (by simpa [a₁, b₁, δ₁] using haarNode2_sub_haarNode1 0 1 i₁)
    (by simpa [b₁, c₁, δ₁] using haarNode3_sub_haarNode2 0 1 i₁)
  have himg2 := Ico_shift_eq (δ := δ₂) (by simpa [a₂, b₂, δ₂] using haarNode2_sub_haarNode1 0 1 i₂)
    (by simpa [b₂, c₂, δ₂] using haarNode3_sub_haarNode2 0 1 i₂)
  let L₁ := Set.Ico a₁ b₁; let R₁ := Set.Ico b₁ c₁
  let L₂ := Set.Ico a₂ b₂; let R₂ := Set.Ico b₂ c₂
  have hL₁_sub : L₁ ⊆ Set.Ico 0 1 := fun _ hx ↦ ⟨ha₁0.trans hx.1, hx.2.trans_le (hbc₁.trans hc₁1)⟩
  have hR₁_sub : R₁ ⊆ Set.Ico 0 1 := fun _ hx ↦ ⟨(ha₁0.trans hab₁).trans hx.1, hx.2.trans_le hc₁1⟩
  have hL₂_sub : L₂ ⊆ Set.Ico 0 1 := fun _ hx ↦ ⟨ha₂0.trans hx.1, hx.2.trans_le (hbc₂.trans hc₂1)⟩
  have hR₂_sub : R₂ ⊆ Set.Ico 0 1 := fun _ hx ↦ ⟨(ha₂0.trans hab₂).trans hx.1, hx.2.trans_le hc₂1⟩
  have ind_prod (s t : Set ℝ) (p : ℝ × ℝ) :
      (s ×ˢ t).indicator (Function.uncurry f) p =
        f p.1 p.2 * s.indicator 1 p.1 * t.indicator 1 p.2 := by
    rcases p with ⟨x, y⟩; by_cases hs : x ∈ s <;> by_cases ht : y ∈ t <;> simp [hs, ht]
  have hcongr (p : ℝ × ℝ) : f p.1 p.2 * haarWavelet2D i₁ i₂ p.1 p.2 =
      ((L₁ ×ˢ L₂).indicator (Function.uncurry f) p -
          (R₁ ×ˢ L₂).indicator (Function.uncurry f) p -
        (L₁ ×ˢ R₂).indicator (Function.uncurry f) p) +
        (R₁ ×ˢ R₂).indicator (Function.uncurry f) p := by
    rw [haarWavelet2D_def, haarWavelet_of_two_le 0 1 hi₁ p.1, haarWavelet_of_two_le 0 1 hi₂ p.2,
      ind_prod L₁ L₂ p, ind_prod R₁ L₂ p, ind_prod L₁ R₂ p, ind_prod R₁ R₂ p]; ring
  have hint_ind (s t : Set ℝ) (hs : s ⊆ Set.Ico 0 1) (ht : t ⊆ Set.Ico 0 1)
      (hms : MeasurableSet s) (hmt : MeasurableSet t) :
      IntegrableOn ((s ×ˢ t).indicator (Function.uncurry f))
        (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) volume :=
    ((hf_int.mono_set (Set.prod_mono hs ht)).integrable_indicator (hms.prod hmt)).integrableOn
  have h1 := hint_ind L₁ L₂ hL₁_sub hL₂_sub measurableSet_Ico measurableSet_Ico
  have h2 := hint_ind R₁ L₂ hR₁_sub hL₂_sub measurableSet_Ico measurableSet_Ico
  have h3 := hint_ind L₁ R₂ hL₁_sub hR₂_sub measurableSet_Ico measurableSet_Ico
  have h4 := hint_ind R₁ R₂ hR₁_sub hR₂_sub measurableSet_Ico measurableSet_Ico
  have h12_i : IntegrableOn (fun p ↦ (L₁ ×ˢ L₂).indicator (Function.uncurry f) p -
      (R₁ ×ˢ L₂).indicator (Function.uncurry f) p)
      (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) volume := h1.sub h2
  have h123_i : IntegrableOn (fun p ↦ ((L₁ ×ˢ L₂).indicator (Function.uncurry f) p -
      (R₁ ×ˢ L₂).indicator (Function.uncurry f) p) -
      (L₁ ×ˢ R₂).indicator (Function.uncurry f) p)
      (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) volume := h12_i.sub h3
  have himg0 (s : Set ℝ) : s = (fun x ↦ x + (0 : ℝ)) '' s := by simp
  have hf1 : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (L₁ ×ˢ L₂) volume :=
    hf_int.mono_set (Set.prod_mono hL₁_sub hL₂_sub)
  have hf2 : IntegrableOn (fun p : ℝ × ℝ ↦ f (p.1 + δ₁) p.2) (L₁ ×ˢ L₂) volume := by
    simpa only [add_zero, Function.uncurry_apply_pair] using
      integrableOn_prod_comp_add himg1 (himg0 L₂) (hf_int.mono_set (Set.prod_mono hR₁_sub hL₂_sub))
  have hf3 : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 (p.2 + δ₂)) (L₁ ×ˢ L₂) volume := by
    simpa only [add_zero, Function.uncurry_apply_pair] using
      integrableOn_prod_comp_add (himg0 L₁) himg2 (hf_int.mono_set (Set.prod_mono hL₁_sub hR₂_sub))
  have hf4 : IntegrableOn (fun p : ℝ × ℝ ↦ f (p.1 + δ₁) (p.2 + δ₂)) (L₁ ×ˢ L₂) volume :=
    integrableOn_prod_comp_add himg1 himg2 (hf_int.mono_set (Set.prod_mono hR₁_sub hR₂_sub))
  have hf12 : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2 - f (p.1 + δ₁) p.2) (L₁ ×ˢ L₂) volume :=
    hf1.sub hf2
  have hf123 : IntegrableOn (fun p : ℝ × ℝ ↦
      f p.1 p.2 - f (p.1 + δ₁) p.2 - f p.1 (p.2 + δ₂)) (L₁ ×ˢ L₂) volume := hf12.sub hf3
  rw [haarInner2D_eq_setIntegral_prod hf_int,
    setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico) fun p _ ↦ hcongr p,
    integral_add h123_i h4, integral_sub h12_i h3, integral_sub h1 h2]
  simp only [L₁, R₁, L₂, R₂, setIntegral_indicator (measurableSet_Ico.prod measurableSet_Ico),
    Set.inter_eq_right.mpr (Set.prod_mono hL₁_sub hL₂_sub),
    Set.inter_eq_right.mpr (Set.prod_mono hR₁_sub hL₂_sub),
    Set.inter_eq_right.mpr (Set.prod_mono hL₁_sub hR₂_sub),
    Set.inter_eq_right.mpr (Set.prod_mono hR₁_sub hR₂_sub)]
  rw [integral_prod_add_eq himg1 (himg0 L₂), integral_prod_add_eq (himg0 L₁) himg2,
    integral_prod_add_eq himg1 himg2]
  simp only [Function.uncurry_def, add_zero]
  rw [← integral_sub hf1 hf2, ← integral_sub hf12 hf3, ← integral_add hf123 hf4]

/-- Two-dimensional bounded mixed-difference Haar inner-product decay for $f \in L^1([0, 1)^2)$ and
$i_1, i_2 \ge 2$: $|I_{i_1, i_2}(f)| \le C / (16 m_1^2 m_2^2)$. -/
theorem abs_haarInner2D_le_of_mixed_diff {f : ℝ → ℝ → ℝ} {C : ℝ}
    (hf_int : IntegrableOn (Function.uncurry f) (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) volume)
    (hmix : ∀ x₁ ∈ Set.Icc (0 : ℝ) 1, ∀ x₂ ∈ Set.Icc (0 : ℝ) 1,
      ∀ y₁ ∈ Set.Icc (0 : ℝ) 1, ∀ y₂ ∈ Set.Icc (0 : ℝ) 1,
        |f x₁ y₁ - f x₂ y₁ - f x₁ y₂ + f x₂ y₂| ≤ C * |x₁ - x₂| * |y₁ - y₂|)
    {i₁ i₂ : ℕ} (hi₁ : 2 ≤ i₁) (hi₂ : 2 ≤ i₂) :
    |haarInner2D f i₁ i₂| ≤ C / (16 * (haarScale i₁ : ℝ) ^ 2 * (haarScale i₂ : ℝ) ^ 2) := by
  let a₁ := haarNode1 0 1 i₁; let b₁ := haarNode2 0 1 i₁; let c₁ := haarNode3 0 1 i₁
  let a₂ := haarNode1 0 1 i₂; let b₂ := haarNode2 0 1 i₂; let c₂ := haarNode3 0 1 i₂
  let δ₁ := 1 / (2 * (haarScale i₁ : ℝ)); let δ₂ := 1 / (2 * (haarScale i₂ : ℝ))
  have ha₁0 := le_haarNode1 zero_le_one i₁; have hbc₁ := haarNode2_le_haarNode3 zero_le_one i₁
  have hc₁1 := haarNode3_le zero_le_one i₁; have ha₂0 := le_haarNode1 zero_le_one i₂
  have hbc₂ := haarNode2_le_haarNode3 zero_le_one i₂; have hc₂1 := haarNode3_le zero_le_one i₂
  have h12_1 : b₁ - a₁ = δ₁ := by simpa only [sub_zero] using haarNode2_sub_haarNode1 0 1 i₁
  have h23_1 : c₁ - b₁ = δ₁ := by simpa only [sub_zero] using haarNode3_sub_haarNode2 0 1 i₁
  have h12_2 : b₂ - a₂ = δ₂ := by simpa only [sub_zero] using haarNode2_sub_haarNode1 0 1 i₂
  have h23_2 : c₂ - b₂ = δ₂ := by simpa only [sub_zero] using haarNode3_sub_haarNode2 0 1 i₂
  have hδ₁ : 0 ≤ δ₁ := by dsimp only [δ₁]; positivity
  have hδ₂ : 0 ≤ δ₂ := by dsimp only [δ₂]; positivity
  let Q := Set.Ico a₁ b₁ ×ˢ Set.Ico a₂ b₂
  have hvol : volume.real Q = δ₁ * δ₂ := by
    rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
      Real.volume_Ico, h12_1, h12_2, ← ENNReal.ofReal_mul hδ₁,
      ENNReal.toReal_ofReal (mul_nonneg hδ₁ hδ₂)]
  have hpt : ∀ p ∈ Q,
      ‖f p.1 p.2 - f (p.1 + δ₁) p.2 - f p.1 (p.2 + δ₂) + f (p.1 + δ₁) (p.2 + δ₂)‖ ≤
        C * δ₁ * δ₂ := fun p hp ↦ by
    have hx1 : p.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨ha₁0.trans hp.1.1, hp.1.2.le.trans (hbc₁.trans hc₁1)⟩
    have hx2 : p.1 + δ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    have hy1 : p.2 ∈ Set.Icc (0 : ℝ) 1 := ⟨ha₂0.trans hp.2.1, hp.2.2.le.trans (hbc₂.trans hc₂1)⟩
    have hy2 : p.2 + δ₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    rw [Real.norm_eq_abs]
    calc |f p.1 p.2 - f (p.1 + δ₁) p.2 - f p.1 (p.2 + δ₂) + f (p.1 + δ₁) (p.2 + δ₂)|
        ≤ C * |p.1 - (p.1 + δ₁)| * |p.2 - (p.2 + δ₂)| :=
          hmix p.1 hx1 (p.1 + δ₁) hx2 p.2 hy1 (p.2 + δ₂) hy2
      _ = C * δ₁ * δ₂ := by
          rw [show p.1 - (p.1 + δ₁) = -δ₁ by ring, show p.2 - (p.2 + δ₂) = -δ₂ by ring,
            abs_neg, abs_neg, abs_of_nonneg hδ₁, abs_of_nonneg hδ₂]
  rw [haarInner2D_of_two_le_eq_four_corners hf_int hi₁ hi₂]
  have hnorm := norm_setIntegral_le_of_norm_le_const (prod_Ico_ne_top a₁ b₁ a₂ b₂).lt_top hpt
  rw [Real.norm_eq_abs, hvol] at hnorm
  refine hnorm.trans_eq ?_
  dsimp only [δ₁, δ₂]
  have hm1 : (haarScale i₁ : ℝ) ≠ 0 := by exact_mod_cast (haarScale_pos i₁).ne'
  have hm2 : (haarScale i₂ : ℝ) ≠ 0 := by exact_mod_cast (haarScale_pos i₂).ne'
  field_simp; ring

/-- Two-dimensional bounded mixed-difference Haar coefficient decay for $f \in L^1([0, 1)^2)$ and
$i_1, i_2 \ge 2$: $|a_{i_1, i_2}(f)| \le C / (16 m_1 m_2)$. -/
theorem abs_haarCoeff2D_le_of_mixed_diff {f : ℝ → ℝ → ℝ} {C : ℝ}
    (hf_int : IntegrableOn (Function.uncurry f) (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) volume)
    (hmix : ∀ x₁ ∈ Set.Icc (0 : ℝ) 1, ∀ x₂ ∈ Set.Icc (0 : ℝ) 1,
      ∀ y₁ ∈ Set.Icc (0 : ℝ) 1, ∀ y₂ ∈ Set.Icc (0 : ℝ) 1,
        |f x₁ y₁ - f x₂ y₁ - f x₁ y₂ + f x₂ y₂| ≤ C * |x₁ - x₂| * |y₁ - y₂|)
    {i₁ i₂ : ℕ} (hi₁ : 2 ≤ i₁) (hi₂ : 2 ≤ i₂) :
    |haarCoeff2D f i₁ i₂| ≤ C / (16 * (haarScale i₁ : ℝ) * (haarScale i₂ : ℝ)) := by
  have hm1 : (0 : ℝ) < (haarScale i₁ : ℝ) := by exact_mod_cast haarScale_pos i₁
  have hm2 : (0 : ℝ) < (haarScale i₂ : ℝ) := by exact_mod_cast haarScale_pos i₂
  rw [haarCoeff2D_def, abs_mul, abs_mul, abs_of_pos hm1, abs_of_pos hm2]
  calc (haarScale i₁ : ℝ) * (haarScale i₂ : ℝ) * |haarInner2D f i₁ i₂|
      ≤ (haarScale i₁ : ℝ) * (haarScale i₂ : ℝ) *
          (C / (16 * (haarScale i₁ : ℝ) ^ 2 * (haarScale i₂ : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (abs_haarInner2D_le_of_mixed_diff hf_int hmix hi₁ hi₂)
          (mul_nonneg hm1.le hm2.le)
    _ = C / (16 * (haarScale i₁ : ℝ) * (haarScale i₂ : ℝ)) := by
        have h1 := hm1.ne'; have h2 := hm2.ne'; field_simp

/-- Sufficiency of bounded mixed derivative on $[0, 1]^2$: if $f(\cdot, y)$ has $y$-differentiable
derivative $f_x(\cdot, y)$ within $[0, 1]$ with $|f_{xy}| \le C$ on $[0, 1]^2$, then
$|f(x_1, y_1) - f(x_2, y_1) - f(x_1, y_2) + f(x_2, y_2)| \le C |x_1 - x_2| |y_1 - y_2|$. -/
theorem abs_mixed_diff_le_of_deriv_le {f : ℝ → ℝ → ℝ} {fx fxy : ℝ → ℝ → ℝ} {C : ℝ}
    (hfx : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ f t y) (fx x y) (Set.Icc (0 : ℝ) 1) x)
    (hfxy : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ fx x s) (fxy x y) (Set.Icc (0 : ℝ) 1) y)
    (hbound : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |fxy x y| ≤ C)
    {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1)
    (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1) (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1) :
    |f x₁ y₁ - f x₂ y₁ - f x₁ y₂ + f x₂ y₂| ≤ C * |x₁ - x₂| * |y₁ - y₂| := by
  let g (t : ℝ) := f t y₁ - f t y₂
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g (fx t y₁ - fx t y₂) (Set.Icc (0 : ℝ) 1) t := fun t ht ↦
    (hfx t ht y₁ hy₁).sub (hfx t ht y₂ hy₂)
  have hfx_lip : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖fx t y₁ - fx t y₂‖ ≤ C * ‖y₁ - y₂‖ := fun t ht ↦
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun s hs ↦ hfxy t ht s hs)
      (fun s hs ↦ by simpa only [Real.norm_eq_abs] using hbound t ht s hs)
      (convex_Icc (0 : ℝ) 1) hy₂ hy₁
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hg hfx_lip (convex_Icc (0 : ℝ) 1) hx₂ hx₁
  simpa only [g, Real.norm_eq_abs, mul_assoc, mul_comm |y₁ - y₂| |x₁ - x₂|,
    show f x₁ y₁ - f x₁ y₂ - (f x₂ y₁ - f x₂ y₂) =
      f x₁ y₁ - f x₂ y₁ - f x₁ y₂ + f x₂ y₂ by ring] using hmv

/-- Mixed-partial corollary for Haar inner products when $f \in L^1([0, 1)^2)$ and
$|f_{xy}| \le C$ on $[0, 1]^2$. -/
theorem abs_haarInner2D_le_of_mixed_deriv_le {f : ℝ → ℝ → ℝ} {fx fxy : ℝ → ℝ → ℝ} {C : ℝ}
    (hf_int : IntegrableOn (Function.uncurry f) (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) volume)
    (hfx : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ f t y) (fx x y) (Set.Icc (0 : ℝ) 1) x)
    (hfxy : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ fx x s) (fxy x y) (Set.Icc (0 : ℝ) 1) y)
    (hbound : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |fxy x y| ≤ C)
    {i₁ i₂ : ℕ} (hi₁ : 2 ≤ i₁) (hi₂ : 2 ≤ i₂) :
    |haarInner2D f i₁ i₂| ≤ C / (16 * (haarScale i₁ : ℝ) ^ 2 * (haarScale i₂ : ℝ) ^ 2) :=
  abs_haarInner2D_le_of_mixed_diff hf_int
    (fun _ hx₁ _ hx₂ _ hy₁ _ hy₂ ↦
      abs_mixed_diff_le_of_deriv_le hfx hfxy hbound hx₁ hx₂ hy₁ hy₂)
    hi₁ hi₂

/-- Mixed-partial corollary for Haar coefficients when $f \in L^1([0, 1)^2)$ and $|f_{xy}| \le C$
on $[0, 1]^2$. -/
theorem abs_haarCoeff2D_le_of_mixed_deriv_le {f : ℝ → ℝ → ℝ} {fx fxy : ℝ → ℝ → ℝ} {C : ℝ}
    (hf_int : IntegrableOn (Function.uncurry f) (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) volume)
    (hfx : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ f t y) (fx x y) (Set.Icc (0 : ℝ) 1) x)
    (hfxy : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ fx x s) (fxy x y) (Set.Icc (0 : ℝ) 1) y)
    (hbound : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |fxy x y| ≤ C)
    {i₁ i₂ : ℕ} (hi₁ : 2 ≤ i₁) (hi₂ : 2 ≤ i₂) :
    |haarCoeff2D f i₁ i₂| ≤ C / (16 * (haarScale i₁ : ℝ) * (haarScale i₂ : ℝ)) :=
  abs_haarCoeff2D_le_of_mixed_diff hf_int
    (fun _ hx₁ _ hx₂ _ hy₁ _ hy₂ ↦
      abs_mixed_diff_le_of_deriv_le hfx hfxy hbound hx₁ hx₂ hy₁ hy₂)
    hi₁ hi₂

/-- Sufficiency of bounded interior mixed derivative on $(0, 1)^2$: if $f$ is continuous on
$[0, 1]^2$ and possesses partial derivatives $f_x$ and $f_{xy}$ on $(0, 1)^2$ with
$|f_{xy}(x, y)| \le C$ on $(0, 1)^2$, then $f$ satisfies the bounded mixed-difference estimate on
$[0, 1]^2$. -/
theorem abs_mixed_diff_le_of_interior_deriv_le {f fx fxy : ℝ → ℝ → ℝ} {C : ℝ}
    (hcont : ContinuousOn (Function.uncurry f) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hfx : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ f t y) (fx x y) x)
    (hfxy : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ fx x s) (fxy x y) y)
    (hbound : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, |fxy x y| ≤ C)
    {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1)
    (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1) (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1) :
    |f x₁ y₁ - f x₂ y₁ - f x₁ y₂ + f x₂ y₂| ≤ C * |x₁ - x₂| * |y₁ - y₂| := by
  have hint_mv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      ∀ z ∈ Set.Ioo (0 : ℝ) 1, ∀ w ∈ Set.Ioo (0 : ℝ) 1,
        |f u z - f v z - f u w + f v w| ≤ C * |u - v| * |z - w| := fun u hu v hv z hz w hw ↦ by
    have huv : Set.uIcc u v ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht ↦
      ⟨lt_of_lt_of_le (lt_min hu.1 hv.1) ht.1, lt_of_le_of_lt ht.2 (max_lt hu.2 hv.2)⟩
    have hzw : Set.uIcc z w ⊆ Set.Ioo (0 : ℝ) 1 := fun s hs ↦
      ⟨lt_of_lt_of_le (lt_min hz.1 hw.1) hs.1, lt_of_le_of_lt hs.2 (max_lt hz.2 hw.2)⟩
    have hfx_lip : ∀ t ∈ Set.uIcc u v, ‖fx t z - fx t w‖ ≤ C * ‖z - w‖ := fun t ht ↦
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hfxy t (huv ht) s (hzw hs)).hasDerivWithinAt)
        (fun s hs ↦ by simpa only [Real.norm_eq_abs] using hbound t (huv ht) s (hzw hs))
        (convex_uIcc z w) Set.right_mem_uIcc Set.left_mem_uIcc
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t ↦ f t z - f t w)
      (fun t ht ↦ ((hfx t (huv ht) z hz).sub (hfx t (huv ht) w hw)).hasDerivWithinAt)
      hfx_lip (convex_uIcc u v) Set.right_mem_uIcc Set.left_mem_uIcc
    simpa only [Real.norm_eq_abs, mul_assoc, mul_comm |z - w| |u - v|,
      show f u z - f u w - (f v z - f v w) = f u z - f v z - f u w + f v w by ring] using hmv
  let r (n : ℕ) : ℝ := ((n : ℝ) + 2)⁻¹
  let φ (n : ℕ) (t : ℝ) : ℝ := (1 - r n) * t + r n / 2
  have hφ_Ioo (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : φ n t ∈ Set.Ioo (0 : ℝ) 1 := by
    have hp : 0 < r n := inv_pos.mpr (by positivity)
    have hl : r n ≤ 1 / 2 := by
      dsimp only [r]; rw [one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    refine ⟨?_, ?_⟩ <;> dsimp only [φ] <;> nlinarith [ht.1, ht.2]
  have hr_tend : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have hφ_tend (t : ℝ) : Tendsto (fun n ↦ φ n t) atTop (𝓝 t) := by
    have h0 : Tendsto (fun n ↦ (1 - r n) * t + r n / 2) atTop (𝓝 (((1 : ℝ) - 0) * t + 0 / 2)) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hr_tend).mul_const t).add (hr_tend.div_const 2)
    rwa [show ((1 : ℝ) - 0) * t + 0 / 2 = t by ring] at h0
  have hf_tend {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
      Tendsto (fun n ↦ f (φ n x) (φ n y)) atTop (𝓝 (f x y)) :=
    (hcont (x, y) ⟨hx, hy⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hφ_tend x).prodMk_nhds (hφ_tend y))
        (Eventually.of_forall fun n ↦
          ⟨Set.Ioo_subset_Icc_self (hφ_Ioo n hx), Set.Ioo_subset_Icc_self (hφ_Ioo n hy)⟩))
  exact le_of_tendsto_of_tendsto
    (((((hf_tend hx₁ hy₁).sub (hf_tend hx₂ hy₁)).sub (hf_tend hx₁ hy₂)).add
      (hf_tend hx₂ hy₂)).abs)
    ((tendsto_const_nhds.mul ((hφ_tend x₁).sub (hφ_tend x₂)).abs).mul
      ((hφ_tend y₁).sub (hφ_tend y₂)).abs)
    (Eventually.of_forall fun n ↦
      hint_mv _ (hφ_Ioo n hx₁) _ (hφ_Ioo n hx₂) _ (hφ_Ioo n hy₁) _ (hφ_Ioo n hy₂))

/-- Interior mixed-partial corollary for 2D Haar inner products: if $f$ is continuous on $[0, 1]^2$
and $|f_{xy}| \le C$ on $(0, 1)^2$, then $|I_{i_1, i_2}(f)| \le C / (16 m_1^2 m_2^2)$ for
$i_1, i_2 \ge 2$. -/
theorem abs_haarInner2D_le_of_interior_mixed_deriv_le {f fx fxy : ℝ → ℝ → ℝ} {C : ℝ}
    (hcont : ContinuousOn (Function.uncurry f) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hfx : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ f t y) (fx x y) x)
    (hfxy : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ fx x s) (fxy x y) y)
    (hbound : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, |fxy x y| ≤ C)
    {i₁ i₂ : ℕ} (hi₁ : 2 ≤ i₁) (hi₂ : 2 ≤ i₂) :
    |haarInner2D f i₁ i₂| ≤ C / (16 * (haarScale i₁ : ℝ) ^ 2 * (haarScale i₂ : ℝ) ^ 2) :=
  abs_haarInner2D_le_of_mixed_diff (integrableOn_prod_Ico_of_continuousOn hcont)
    (fun _ hx₁ _ hx₂ _ hy₁ _ hy₂ ↦
      abs_mixed_diff_le_of_interior_deriv_le hcont hfx hfxy hbound hx₁ hx₂ hy₁ hy₂)
    hi₁ hi₂

/-- Interior mixed-partial corollary for 2D Haar coefficients: if $f$ is continuous on $[0, 1]^2$
and $|f_{xy}| \le C$ on $(0, 1)^2$, then $|a_{i_1, i_2}(f)| \le C / (16 m_1 m_2)$ for
$i_1, i_2 \ge 2$. -/
theorem abs_haarCoeff2D_le_of_interior_mixed_deriv_le {f fx fxy : ℝ → ℝ → ℝ} {C : ℝ}
    (hcont : ContinuousOn (Function.uncurry f) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hfx : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ f t y) (fx x y) x)
    (hfxy : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ fx x s) (fxy x y) y)
    (hbound : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, |fxy x y| ≤ C)
    {i₁ i₂ : ℕ} (hi₁ : 2 ≤ i₁) (hi₂ : 2 ≤ i₂) :
    |haarCoeff2D f i₁ i₂| ≤ C / (16 * (haarScale i₁ : ℝ) * (haarScale i₂ : ℝ)) :=
  abs_haarCoeff2D_le_of_mixed_diff (integrableOn_prod_Ico_of_continuousOn hcont)
    (fun _ hx₁ _ hx₂ _ hy₁ _ hy₂ ↦
      abs_mixed_diff_le_of_interior_deriv_le hcont hfx hfxy hbound hx₁ hx₂ hy₁ hy₂)
    hi₁ hi₂

/-- The benchmark function $\min(x, y)$ satisfies the 2D $\ell^1$-Lipschitz bound with $C = 1$. -/
theorem abs_min_sub_min_le (x₁ y₁ x₂ y₂ : ℝ) :
    |min x₁ y₁ - min x₂ y₂| ≤ |x₁ - x₂| + |y₁ - y₂| := by
  have h1d (a b c : ℝ) : |min a c - min b c| ≤ |a - b| := by
    rcases le_total a c with hac | hac <;> rcases le_total b c with hbc | hbc
    · rw [min_eq_left hac, min_eq_left hbc]
    · rw [min_eq_left hac, min_eq_right hbc, abs_of_nonpos (by linarith)]
      have := neg_le_abs (a - b); linarith
    · rw [min_eq_right hac, min_eq_left hbc, abs_of_nonneg (by linarith)]
      have := le_abs_self (a - b); linarith
    · rw [min_eq_right hac, min_eq_right hbc, sub_self, abs_zero]; exact abs_nonneg _
  calc |min x₁ y₁ - min x₂ y₂|
      = |(min x₁ y₁ - min x₂ y₁) + (min x₂ y₁ - min x₂ y₂)| := by ring_nf
    _ ≤ |min x₁ y₁ - min x₂ y₁| + |min x₂ y₁ - min x₂ y₂| := abs_add_le _ _
    _ = |min x₁ y₁ - min x₂ y₁| + |min y₁ x₂ - min y₂ x₂| := by rw [min_comm x₂ y₁, min_comm x₂ y₂]
    _ ≤ |x₁ - x₂| + |y₁ - y₂| := add_le_add (h1d x₁ x₂ y₁) (h1d y₁ y₂ x₂)

private lemma intervalIntegral_id_zero (b : ℝ) : ∫ x in (0 : ℝ)..b, x = b ^ 2 / 2 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) b, HasDerivAt (fun t ↦ t ^ 2 / 2) x x := fun x _ ↦ by
    convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 b)]
  ring

private lemma integrableOn_min_shift (u v a b c d : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ min (p.1 + u) (p.2 + v))
      (Set.Ico a b ×ˢ Set.Ico c d) volume :=
  (((continuous_fst.add continuous_const).min
    (continuous_snd.add continuous_const)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)

private lemma integral_Ico_min_on_square (δ : ℝ) (hδ : 0 ≤ δ) :
    ∫ x in Set.Ico (0 : ℝ) δ, ∫ y in Set.Ico (0 : ℝ) δ, min x y = δ ^ 3 / 3 := by
  have hinner (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) δ) :
      ∫ y in Set.Ico (0 : ℝ) δ, min x y = x * δ - x ^ 2 / 2 := by
    rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hδ]
    have hsplit : ∫ y in (0 : ℝ)..δ, min x y = (∫ y in (0 : ℝ)..x, y) + ∫ _ in x..δ, x := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((continuous_const.min continuous_id').intervalIntegrable 0 x)
        ((continuous_const.min continuous_id').intervalIntegrable x δ)]
      congr 1
      · exact intervalIntegral.integral_congr fun y hy ↦ min_eq_right ((Set.uIcc_of_le hx.1 ▸ hy).2)
      · exact intervalIntegral.integral_congr fun y hy ↦
          min_eq_left ((Set.uIcc_of_le hx.2.le ▸ hy).1)
    rw [hsplit, intervalIntegral_id_zero, intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [setIntegral_congr_fun measurableSet_Ico hinner,
    MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hδ]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) δ,
      HasDerivAt (fun t ↦ t ^ 2 / 2 * δ - t ^ 3 / 6) (x * δ - x ^ 2 / 2) x := fun x _ ↦ by
    convert (((hasDerivAt_pow 2 x).div_const 2).mul_const δ).sub
      ((hasDerivAt_pow 3 x).div_const 6) using 1
    ring
  have hint_poly : IntervalIntegrable (fun x ↦ x * δ - x ^ 2 / 2) volume 0 δ :=
    ((continuous_id.mul continuous_const).sub
      ((continuous_id.pow 2).div_const 2)).intervalIntegrable 0 δ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_poly]; ring

private lemma integral_Ico_min_on_off_square (δ : ℝ) (hδ : 0 ≤ δ) :
    ∫ x in Set.Ico (0 : ℝ) δ, ∫ y in Set.Ico δ (2 * δ), min x y = δ ^ 3 / 2 := by
  have hinner (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) δ) :
      ∫ y in Set.Ico δ (2 * δ), min x y = x * δ := by
    rw [setIntegral_congr_fun measurableSet_Ico (g := fun _ ↦ x) fun y hy ↦
        min_eq_left (hx.2.le.trans hy.1),
      setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico,
      show 2 * δ - δ = δ by ring, ENNReal.toReal_ofReal hδ, mul_comm]
  rw [setIntegral_congr_fun measurableSet_Ico hinner,
    MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hδ,
    intervalIntegral.integral_mul_const, intervalIntegral_id_zero]; ring

private lemma integral_Ico_min_on_top_square (δ : ℝ) (hδ : 0 ≤ δ) :
    ∫ x in Set.Ico δ (2 * δ), ∫ y in Set.Ico δ (2 * δ), min x y = 4 * δ ^ 3 / 3 := by
  have hint_top : IntegrableOn (fun p : ℝ × ℝ ↦ min p.1 p.2)
      (Set.Ico δ (2 * δ) ×ˢ Set.Ico δ (2 * δ)) volume := by
    simpa only [add_zero] using integrableOn_min_shift 0 0 δ (2 * δ) δ (2 * δ)
  have heq : ∫ x in Set.Ico δ (2 * δ), ∫ y in Set.Ico δ (2 * δ), min x y =
      ∫ p in Set.Ico δ (2 * δ) ×ˢ Set.Ico δ (2 * δ), min p.1 p.2 := by
    rw [IntegrableOn, volume_restrict_prod_eq] at hint_top
    rw [volume_restrict_prod_eq, integral_prod _ hint_top]
  have himg := Ico_shift_eq (a := 0) (b := δ) (c := 2 * δ) (δ := δ) (by ring) (by ring)
  have hshift : (fun p : ℝ × ℝ ↦ min (p.1 + δ) (p.2 + δ)) =
      fun p : ℝ × ℝ ↦ δ + min p.1 p.2 := funext fun p ↦ by rw [min_add_add_right, add_comm]
  have hint_00 : IntegrableOn (fun p : ℝ × ℝ ↦ min p.1 p.2)
      (Set.Ico (0 : ℝ) δ ×ˢ Set.Ico (0 : ℝ) δ) volume := by
    simpa only [add_zero] using integrableOn_min_shift 0 0 0 δ 0 δ
  have hint_add : Integrable (fun p : ℝ × ℝ ↦ δ + min p.1 p.2)
      ((volume.restrict (Set.Ico (0 : ℝ) δ)).prod (volume.restrict (Set.Ico (0 : ℝ) δ))) := by
    rw [← volume_restrict_prod_eq]
    exact (integrableOn_const (C := δ) (hs := prod_Ico_ne_top 0 δ 0 δ)).add hint_00
  have hne_δ : volume (Set.Ico (0 : ℝ) δ) ≠ ⊤ := by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  rw [heq, integral_prod_add_eq himg himg, hshift, volume_restrict_prod_eq,
    integral_prod _ hint_add]
  have hinner (x : ℝ) :
      ∫ y in Set.Ico (0 : ℝ) δ, (δ + min x y) = δ ^ 2 + ∫ y in Set.Ico (0 : ℝ) δ, min x y := by
    have hint_y : IntegrableOn (fun y ↦ min x y) (Set.Ico (0 : ℝ) δ) volume :=
      ((continuous_const.min continuous_id).continuousOn.integrableOn_compact
        (isCompact_Icc (a := (0 : ℝ)) (b := δ))).mono_set Set.Ico_subset_Icc_self
    rw [integral_add (integrableOn_const (C := δ) (hs := hne_δ)) hint_y,
      setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico, sub_zero,
      ENNReal.toReal_ofReal hδ]; ring
  rw [setIntegral_congr_fun measurableSet_Ico fun x _ ↦ hinner x]
  have hint_x : IntegrableOn (fun x ↦ ∫ y in Set.Ico (0 : ℝ) δ, min x y)
      (Set.Ico (0 : ℝ) δ) volume := by
    rw [IntegrableOn, volume_restrict_prod_eq] at hint_00; exact hint_00.integral_prod_left
  rw [integral_add (integrableOn_const (C := δ ^ 2) (hs := hne_δ)) hint_x,
    setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico, sub_zero,
    ENNReal.toReal_ofReal hδ, integral_Ico_min_on_square δ hδ]; ring

/-- Sharpness benchmark for 2D $\ell^1$-Lipschitz decay:
$I_{2^j + 1, 2^j + 1}(\min) = 1 / (12 \cdot 2^{3j})$. -/
theorem haarInner2D_min_haarIndex_zero (j : ℕ) :
    haarInner2D min (haarIndex j 0) (haarIndex j 0) = 1 / (12 * (2 ^ j : ℝ) ^ 3) := by
  let i := haarIndex j 0
  have hi2 : 2 ≤ i := two_le_haarIndex j 0
  have hk0 : 0 < 2 ^ j := Nat.two_pow_pos j
  have hsc : (haarScale i : ℝ) = (2 ^ j : ℝ) := by
    rw [haarScale_haarIndex hk0, Nat.cast_pow, Nat.cast_ofNat]
  let δ := 1 / (2 * (2 ^ j : ℝ))
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hn1 : haarNode1 0 1 i = 0 := by rw [haarNode1_def, haarTrans_haarIndex hk0]; simp
  have hn2 : haarNode2 0 1 i = δ := by rw [haarNode2_def, haarTrans_haarIndex hk0, hsc]; simp [δ]
  have hf_int : IntegrableOn (Function.uncurry min)
      (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) volume := by
    simpa only [Function.uncurry_def, add_zero] using integrableOn_min_shift 0 0 0 1 0 1
  rw [haarInner2D_of_two_le_eq_four_corners hf_int hi2 hi2]
  simp_rw [hn1, hn2, hsc]
  change ∫ p in Set.Ico (0 : ℝ) δ ×ˢ Set.Ico (0 : ℝ) δ,
      (min p.1 p.2 - min (p.1 + δ) p.2 - min p.1 (p.2 + δ) + min (p.1 + δ) (p.2 + δ)) = _
  have h00 : IntegrableOn (fun p : ℝ × ℝ ↦ min p.1 p.2) (Set.Ico 0 δ ×ˢ Set.Ico 0 δ) volume := by
    simpa only [add_zero] using integrableOn_min_shift 0 0 0 δ 0 δ
  have h10 : IntegrableOn (fun p : ℝ × ℝ ↦ min (p.1 + δ) p.2)
      (Set.Ico 0 δ ×ˢ Set.Ico 0 δ) volume := by
    simpa only [add_zero] using integrableOn_min_shift δ 0 0 δ 0 δ
  have h01 : IntegrableOn (fun p : ℝ × ℝ ↦ min p.1 (p.2 + δ))
      (Set.Ico 0 δ ×ˢ Set.Ico 0 δ) volume := by
    simpa only [add_zero] using integrableOn_min_shift 0 δ 0 δ 0 δ
  have h11 := integrableOn_min_shift δ δ 0 δ 0 δ
  have h00_10 : IntegrableOn (fun p : ℝ × ℝ ↦ min p.1 p.2 - min (p.1 + δ) p.2)
      (Set.Ico 0 δ ×ˢ Set.Ico 0 δ) volume := h00.sub h10
  have h00_10_01 : IntegrableOn
      (fun p : ℝ × ℝ ↦ min p.1 p.2 - min (p.1 + δ) p.2 - min p.1 (p.2 + δ))
      (Set.Ico 0 δ ×ˢ Set.Ico 0 δ) volume := h00_10.sub h01
  rw [integral_add h00_10_01 h11, integral_sub h00_10 h01, integral_sub h00 h10]
  have himg1 := Ico_shift_eq (a := 0) (b := δ) (c := 2 * δ) (δ := δ) (by ring) (by ring)
  have himg0 : Set.Ico (0 : ℝ) δ = (fun x ↦ x + (0 : ℝ)) '' Set.Ico 0 δ := by simp
  have hi_00 : ∫ p in Set.Ico (0 : ℝ) δ ×ˢ Set.Ico (0 : ℝ) δ, min p.1 p.2 = δ ^ 3 / 3 := by
    rw [volume_restrict_prod_eq, integral_prod _ (by rwa [← volume_restrict_prod_eq])]
    exact integral_Ico_min_on_square δ hδ
  have hi_01 : ∫ p in Set.Ico (0 : ℝ) δ ×ˢ Set.Ico (0 : ℝ) δ, min p.1 (p.2 + δ) = δ ^ 3 / 2 := by
    have h := integral_prod_add_eq (f := fun p : ℝ × ℝ ↦ min p.1 p.2) himg0 himg1
    simp only [add_zero] at h
    have hmin : IntegrableOn (fun p : ℝ × ℝ ↦ min p.1 p.2)
        (Set.Ico 0 δ ×ˢ Set.Ico δ (2 * δ)) volume := by
      simpa only [add_zero] using integrableOn_min_shift 0 0 0 δ δ (2 * δ)
    rw [← h, volume_restrict_prod_eq, integral_prod _ (by rwa [← volume_restrict_prod_eq])]
    exact integral_Ico_min_on_off_square δ hδ
  have hi_10 : ∫ p in Set.Ico (0 : ℝ) δ ×ˢ Set.Ico (0 : ℝ) δ, min (p.1 + δ) p.2 = δ ^ 3 / 2 := by
    have hswap : (fun p : ℝ × ℝ ↦ min (p.1 + δ) p.2) = fun p : ℝ × ℝ ↦ min p.2 (p.1 + δ) :=
      funext fun p ↦ min_comm _ _
    have hsw : Integrable (fun p : ℝ × ℝ ↦ min p.2 (p.1 + δ))
        ((volume.restrict (Set.Ico 0 δ)).prod (volume.restrict (Set.Ico 0 δ))) := by
      rw [← volume_restrict_prod_eq]
      exact h10.congr_fun (fun p _ ↦ min_comm _ _) (measurableSet_Ico.prod measurableSet_Ico)
    rw [hswap, volume_restrict_prod_eq, integral_prod_symm _ hsw,
      ← integral_prod (fun p : ℝ × ℝ ↦ min p.1 (p.2 + δ)) (by rwa [← volume_restrict_prod_eq]),
      ← volume_restrict_prod_eq]
    exact hi_01
  have hi_11 : ∫ p in Set.Ico (0 : ℝ) δ ×ˢ Set.Ico (0 : ℝ) δ, min (p.1 + δ) (p.2 + δ) =
      4 * δ ^ 3 / 3 := by
    have h := integral_prod_add_eq (f := fun p : ℝ × ℝ ↦ min p.1 p.2) himg1 himg1
    have hmin : IntegrableOn (fun p : ℝ × ℝ ↦ min p.1 p.2)
        (Set.Ico δ (2 * δ) ×ˢ Set.Ico δ (2 * δ)) volume := by
      simpa only [add_zero] using integrableOn_min_shift 0 0 δ (2 * δ) δ (2 * δ)
    rw [← h, volume_restrict_prod_eq, integral_prod _ (by rwa [← volume_restrict_prod_eq])]
    exact integral_Ico_min_on_top_square δ hδ
  rw [hi_00, hi_10, hi_01, hi_11]; dsimp only [δ]
  have hp : (2 ^ j : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- Sharpness benchmark for 2D $\ell^1$-Lipschitz Haar coefficients:
$a_{2^j + 1, 2^j + 1}(\min) = 1 / (12 \cdot 2^j)$. -/
theorem haarCoeff2D_min_haarIndex_zero (j : ℕ) :
    haarCoeff2D min (haarIndex j 0) (haarIndex j 0) = 1 / (12 * (2 ^ j : ℝ)) := by
  have hk0 : 0 < 2 ^ j := Nat.two_pow_pos j
  rw [haarCoeff2D_def, haarScale_haarIndex hk0, haarInner2D_min_haarIndex_zero]; push_cast
  have hp : (2 ^ j : ℝ) ≠ 0 := by positivity
  field_simp

/-- The bilinear product $g(x, y) = x y$ satisfies the 2D $\ell^1$-Lipschitz condition on
$[0, 1]^2$ with $C = 1$. -/
theorem abs_mul_sub_mul_le_on_Icc {x₁ y₁ x₂ y₂ : ℝ}
    (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1) (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1) :
    |x₁ * y₁ - x₂ * y₂| ≤ |x₁ - x₂| + |y₁ - y₂| := by
  calc |x₁ * y₁ - x₂ * y₂|
      = |(x₁ - x₂) * y₁ + x₂ * (y₁ - y₂)| := by ring_nf
    _ ≤ |(x₁ - x₂) * y₁| + |x₂ * (y₁ - y₂)| := abs_add_le _ _
    _ = |x₁ - x₂| * |y₁| + |x₂| * |y₁ - y₂| := by rw [abs_mul, abs_mul]
    _ ≤ |x₁ - x₂| * 1 + 1 * |y₁ - y₂| := by
        gcongr
        · rw [abs_of_nonneg hy₁.1]; exact hy₁.2
        · rw [abs_of_nonneg hx₂.1]; exact hx₂.2
    _ = |x₁ - x₂| + |y₁ - y₂| := by ring

/-- Exact mixed-difference identity for $g(x, y) = x y$. -/
theorem abs_mixed_diff_mul (x₁ x₂ y₁ y₂ : ℝ) :
    |x₁ * y₁ - x₂ * y₁ - x₁ * y₂ + x₂ * y₂| = |x₁ - x₂| * |y₁ - y₂| := by
  rw [show x₁ * y₁ - x₂ * y₁ - x₁ * y₂ + x₂ * y₂ = (x₁ - x₂) * (y₁ - y₂) by ring, abs_mul]

/-- Exact 1D Haar inner product $\int_{[0, 1)} x h_i(x)\,dx = -1 / (4 m_i^2)$ for $i \ge 2$. -/
theorem haarInner1D_id {i : ℕ} (hi : 2 ≤ i) :
    haarInner1D (fun x ↦ x) i = -1 / (4 * (haarScale i : ℝ) ^ 2) := by
  rw [haarInner1D_of_two_le_eq_sub_shift (continuous_id'.continuousOn.integrableOn_Icc.mono_set
    Set.Ico_subset_Icc_self) hi]
  let a := haarNode1 0 1 i; let b := haarNode2 0 1 i; let δ := 1 / (2 * (haarScale i : ℝ))
  have h12 : b - a = δ := by simpa only [sub_zero] using haarNode2_sub_haarNode1 0 1 i
  have hsub : (fun x : ℝ ↦ x - (x + δ)) = fun _ ↦ -δ := funext fun x ↦ by ring
  change ∫ x in a..b, (x - (x + δ)) = _
  rw [hsub, intervalIntegral.integral_const, smul_eq_mul, h12]; dsimp only [δ]
  have hm : (haarScale i : ℝ) ≠ 0 := by exact_mod_cast (haarScale_pos i).ne'
  field_simp; ring

/-- Sharpness benchmark for 2D bounded mixed-difference decay:
$I_{i_1, i_2}(x y) = 1 / (16 m_1^2 m_2^2)$ for all $i_1, i_2 \ge 2$. -/
theorem haarInner2D_mul {i₁ i₂ : ℕ} (hi₁ : 2 ≤ i₁) (hi₂ : 2 ≤ i₂) :
    haarInner2D (fun x y ↦ x * y) i₁ i₂ =
      1 / (16 * (haarScale i₁ : ℝ) ^ 2 * (haarScale i₂ : ℝ) ^ 2) := by
  have hrew (x y : ℝ) : (x * y) * haarWavelet2D i₁ i₂ x y =
      (x * haarWavelet 0 1 i₁ x) * (y * haarWavelet 0 1 i₂ y) := by rw [haarWavelet2D_def]; ring
  rw [haarInner2D_def]
  simp_rw [hrew, integral_const_mul, integral_mul_const, ← haarInner1D_def,
    haarInner1D_id hi₁, haarInner1D_id hi₂]
  have hm1 : (haarScale i₁ : ℝ) ≠ 0 := by exact_mod_cast (haarScale_pos i₁).ne'
  have hm2 : (haarScale i₂ : ℝ) ≠ 0 := by exact_mod_cast (haarScale_pos i₂).ne'
  field_simp; ring

/-- Sharpness benchmark for 2D bounded mixed-difference Haar coefficients:
$a_{i_1, i_2}(x y) = 1 / (16 m_1 m_2)$ for all $i_1, i_2 \ge 2$. -/
theorem haarCoeff2D_mul {i₁ i₂ : ℕ} (hi₁ : 2 ≤ i₁) (hi₂ : 2 ≤ i₂) :
    haarCoeff2D (fun x y ↦ x * y) i₁ i₂ =
      1 / (16 * (haarScale i₁ : ℝ) * (haarScale i₂ : ℝ)) := by
  rw [haarCoeff2D_def, haarInner2D_mul hi₁ hi₂]
  have hm1 : (haarScale i₁ : ℝ) ≠ 0 := by exact_mod_cast (haarScale_pos i₁).ne'
  have hm2 : (haarScale i₂ : ℝ) ≠ 0 := by exact_mod_cast (haarScale_pos i₂).ne'
  field_simp

end PaperLib.HaarWavelet
