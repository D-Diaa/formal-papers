module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Topology.Order.Basic

/-!
# Two-Layer Neural Networks, Canonical ReLU Representations, Clipping, and Subset Lipschitz
Seminorms

Foundational definitions and calculus for two-layer neural network robustness analysis:

1. **Unit-interval clipping (`NeuralNetwork.clipReal`)**: truncation `t ↦ max (-1) (min 1 t)` onto
   `[-1, 1]`, range bounds, `1`-Lipschitz continuity, fixed-point characterization on `[-1, 1]`,
   and quadratic contraction `(clipReal a - y) ^ 2 ≤ (a - y) ^ 2` for `|y| ≤ 1`.
2. **Complementary `NeuralNetwork.relu` lemmas**: `NeuralNetwork.relu_one` (`relu 1 = 1`) and
   `NeuralNetwork.relu_neg_eq` (`relu (-t) = relu t - t`), supplementing
   `PaperLib.NumericalAnalysis.NeuralNetwork.Operations`.
3. **Extended and real Lipschitz seminorms on subsets (`Metric.eLipOn`, `Metric.lipOn`)**: infimal
   extended Lipschitz constant `eLipOn D f` on `D : Set E` and its real-valued coercion `lipOn D f`,
   equivalences with `LipschitzOnWith` and pairwise distance bounds, subset monotonicity, `EqOn`
   congruence, composition submultiplicativity, and seminorm triangle and scaling inequalities.
4. **Two-layer neural network architecture (`NeuralNetwork.TwoLayerNet`)**: width-`m` two-layer
   network with hidden weights, hidden biases, output weights, and linear-affine skip connection
   (`NeuralNetwork.TwoLayerNet.evalFn`), zero-width simplification, continuity, and explicit global
   Lipschitz constant.
5. **Canonical ReLU representation (`NeuralNetwork.CanonicalReLUNet`)**: Breiman–Arora normalized
   canonical representation with unit-norm directions `unitDir`, thresholds `threshold`, nonzero
   coefficients `coeff`, ball-canonical (`NeuralNetwork.CanonicalReLUNet.IsBallCanonical`) and
   sphere-canonical (`NeuralNetwork.CanonicalReLUNet.IsSphereCanonical`) predicates, embedding
   `NeuralNetwork.CanonicalReLUNet.toTwoLayerNet` preserving `evalFn NeuralNetwork.relu`, and
   nontrivial `EuclideanSpace ℝ (Fin 3)` witnesses.

## Main declarations

- `NeuralNetwork.clipReal`, `NeuralNetwork.clipReal_def`, `NeuralNetwork.clipReal_mem_Icc`,
  `NeuralNetwork.abs_clipReal_le_one`, `NeuralNetwork.lipschitzWith_clipReal`,
  `NeuralNetwork.sq_clipReal_sub_le_of_abs_le_one`, `NeuralNetwork.clipReal_eq_self_of_abs_le_one`,
  `NeuralNetwork.clipReal_zero`.
- `NeuralNetwork.relu_one`, `NeuralNetwork.relu_neg_eq`.
- `Metric.eLipOn`, `Metric.lipOn`, `Metric.eLipOn_def`, `Metric.lipOn_def`,
  `Metric.lipOn_nonneg`, `Metric.eLipOn_le_iff`, `Metric.lipschitzOnWith_iff_eLipOn_le`,
  `Metric.edist_le_eLipOn_mul`, `Metric.dist_le_lipOn_mul_of_ne_top`,
  `Metric.dist_le_of_eLipOn_le_ofReal`, `Metric.eLipOn_mono`, `Metric.eLipOn_congr`,
  `Metric.eLipOn_comp_le`, `Metric.eLipOn_const`, `Metric.eLipOn_add_le`,
  `Metric.eLipOn_smul_le`, `Metric.eLipOn_ne_top_iff_exists_lipschitzOnWith`.
- `NeuralNetwork.TwoLayerNet`, `NeuralNetwork.TwoLayerNet.evalFn`,
  `NeuralNetwork.TwoLayerNet.evalFn_def`, `NeuralNetwork.TwoLayerNet.evalFn_apply`,
  `NeuralNetwork.TwoLayerNet.evalFn_zero_width`, `NeuralNetwork.TwoLayerNet.continuous_evalFn`,
  `NeuralNetwork.TwoLayerNet.lipschitzWith_evalFn`.
- `NeuralNetwork.CanonicalReLUNet`, `NeuralNetwork.CanonicalReLUNet.evalFn`,
  `NeuralNetwork.CanonicalReLUNet.evalFn_def`, `NeuralNetwork.CanonicalReLUNet.evalFn_apply`,
  `NeuralNetwork.CanonicalReLUNet.IsBallCanonical`,
  `NeuralNetwork.CanonicalReLUNet.IsSphereCanonical`,
  `NeuralNetwork.CanonicalReLUNet.toTwoLayerNet`,
  `NeuralNetwork.CanonicalReLUNet.toTwoLayerNet_evalFn_relu`,
  `NeuralNetwork.exists_nontrivial_canonicalReLUNet_ball`,
  `NeuralNetwork.exists_nontrivial_canonicalReLUNet_sphere`.
-/

@[expose] public section

open Metric Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace InnerProductSpace

private lemma max_sub_max_le_abs (c a b : ℝ) : max c a - max c b ≤ |a - b| := by
  rw [sub_le_iff_le_add]
  refine max_le (by linarith [le_max_left c b, abs_nonneg (a - b)]) ?_
  linarith [le_max_right c b, le_abs_self (a - b)]

private lemma abs_max_sub_max_le (c a b : ℝ) : |max c a - max c b| ≤ |a - b| :=
  abs_sub_le_iff.mpr ⟨max_sub_max_le_abs c a b,
    (max_sub_max_le_abs c b a).trans_eq (abs_sub_comm b a)⟩

private lemma min_sub_min_le_abs (c a b : ℝ) : min c a - min c b ≤ |a - b| := by
  rw [sub_le_iff_le_add]
  rcases le_total c b with hcb | hbc
  · rw [min_eq_left hcb]
    linarith [min_le_left c a, abs_nonneg (a - b)]
  · rw [min_eq_right hbc]
    linarith [min_le_right c a, le_abs_self (a - b)]

private lemma abs_min_sub_min_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| :=
  abs_sub_le_iff.mpr ⟨min_sub_min_le_abs c a b,
    (min_sub_min_le_abs c b a).trans_eq (abs_sub_comm b a)⟩

/-! ### 1. Unit-Interval Clipping (`NeuralNetwork.clipReal`) -/

namespace NeuralNetwork

section ClipReal

/-- Clip a real number `t` to the closed unit interval `[-1, 1]`. -/
def clipReal (t : ℝ) : ℝ := max (-1) (min 1 t)

/-- Definitional unfolding of `NeuralNetwork.clipReal`. -/
theorem clipReal_def (t : ℝ) : clipReal t = max (-1) (min 1 t) := rfl

@[simp]
theorem neg_one_le_clipReal (t : ℝ) : -1 ≤ clipReal t :=
  le_max_left (-1) (min 1 t)

@[simp]
theorem clipReal_le_one (t : ℝ) : clipReal t ≤ 1 :=
  max_le (by norm_num) (min_le_left 1 t)

/-- `clipReal t` lies in the closed unit interval `[-1, 1]`. -/
theorem clipReal_mem_Icc (t : ℝ) : clipReal t ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨neg_one_le_clipReal t, clipReal_le_one t⟩

/-- Absolute value of `clipReal t` is at most `1`. -/
theorem abs_clipReal_le_one (t : ℝ) : |clipReal t| ≤ 1 :=
  abs_le.mpr (clipReal_mem_Icc t)

/-- The unit-interval clipping map `NeuralNetwork.clipReal` is `1`-Lipschitz. -/
theorem lipschitzWith_clipReal : LipschitzWith 1 clipReal := by
  refine LipschitzWith.mk_one fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, clipReal_def, clipReal_def]
  exact (abs_max_sub_max_le (-1) (min 1 x) (min 1 y)).trans (abs_min_sub_min_le 1 x y)

/-- Clipping onto `[-1, 1]` does not increase squared distance to any target `y` with `|y| ≤ 1`. -/
theorem sq_clipReal_sub_le_of_abs_le_one (a : ℝ) {y : ℝ} (hy : |y| ≤ 1) :
    (clipReal a - y) ^ 2 ≤ (a - y) ^ 2 := by
  obtain ⟨hy_lo, hy_hi⟩ := abs_le.mp hy
  rw [clipReal_def]
  rcases le_total a (-1) with ha_lo | ha_lo
  · rw [min_eq_right (by linarith), max_eq_left ha_lo]
    nlinarith
  · rw [max_eq_right (le_min (by norm_num) ha_lo)]
    rcases le_total a 1 with ha_hi | ha_hi
    · rw [min_eq_right ha_hi]
    · rw [min_eq_left ha_hi]
      nlinarith

/-- `NeuralNetwork.clipReal` acts as the identity on `[-1, 1]`. -/
theorem clipReal_eq_self_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : clipReal t = t := by
  obtain ⟨ht_lo, ht_hi⟩ := abs_le.mp ht
  rw [clipReal_def, min_eq_right ht_hi, max_eq_right ht_lo]

@[simp]
theorem clipReal_zero : clipReal 0 = 0 := by
  norm_num [clipReal_def]

end ClipReal

/-! ### 2. Complementary Identities for `NeuralNetwork.relu` -/

section ReluLemmas

@[simp]
theorem relu_one : relu 1 = 1 := by
  norm_num [relu_def]

/-- Reflection identity `relu (-t) = relu t - t` for `NeuralNetwork.relu`. -/
theorem relu_neg_eq (t : ℝ) : relu (-t) = relu t - t := by
  have h := relu_sub_relu_neg t
  linarith

end ReluLemmas

end NeuralNetwork

/-! ### 3. Extended and Real Lipschitz Seminorms on Subsets (`Metric.eLipOn`, `Metric.lipOn`) -/

namespace Metric

section SubsetLipschitz

/-- Infimal extended Lipschitz constant of `f : E → F` on a subset `D : Set E`. -/
noncomputable def eLipOn {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    (D : Set E) (f : E → F) : ℝ≥0∞ :=
  sInf {K : ℝ≥0∞ | ∀ x ∈ D, ∀ y ∈ D, edist (f x) (f y) ≤ K * edist x y}

/-- Real-valued Lipschitz seminorm of `f : E → F` on a subset `D : Set E` (totalized to `0` if
`eLipOn D f = ⊤`). -/
noncomputable def lipOn {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    (D : Set E) (f : E → F) : ℝ :=
  (eLipOn D f).toReal

/-- Definitional unfolding of `Metric.eLipOn`. -/
theorem eLipOn_def {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    (D : Set E) (f : E → F) :
    eLipOn D f = sInf {K : ℝ≥0∞ | ∀ x ∈ D, ∀ y ∈ D, edist (f x) (f y) ≤ K * edist x y} :=
  rfl

/-- Definitional unfolding of `Metric.lipOn`. -/
theorem lipOn_def {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    (D : Set E) (f : E → F) :
    lipOn D f = (eLipOn D f).toReal :=
  rfl

/-- `lipOn D f` is always nonnegative. -/
theorem lipOn_nonneg {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    (D : Set E) (f : E → F) : 0 ≤ lipOn D f :=
  ENNReal.toReal_nonneg

private lemma edist_le_eLipOn_mul_of_ne_top_aux {E F : Type*}
    [PseudoMetricSpace E] [PseudoEMetricSpace F]
    {D : Set E} {f : E → F} (hK : eLipOn D f ≠ ⊤)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    edist (f x) (f y) ≤ eLipOn D f * edist x y := by
  let S : Set ℝ≥0∞ := {K : ℝ≥0∞ | ∀ u ∈ D, ∀ v ∈ D, edist (f u) (f v) ≤ K * edist u v}
  have hS_ne : S.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have htop : eLipOn D f = ⊤ := by simp [eLipOn_def, S, h_empty]
    exact hK htop
  rcases eq_or_ne (edist x y) 0 with h0 | h0
  · obtain ⟨K₀, hK₀⟩ := hS_ne
    have hle : edist (f x) (f y) ≤ K₀ * edist x y := hK₀ x hx y hy
    rw [h0, mul_zero] at hle ⊢
    exact hle
  · have hlt_top : edist x y ≠ ⊤ := edist_ne_top x y
    have hdiv_le : edist (f x) (f y) / edist x y ≤ eLipOn D f := by
      refine le_sInf fun K hK_mem ↦ ?_
      rw [ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl hlt_top)]
      exact hK_mem x hx y hy
    rwa [ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl hlt_top)] at hdiv_le

/-- Characterization of `eLipOn D f ≤ K` on metric domains for any extended constant
`K : ℝ≥0∞`. -/
theorem eLipOn_le_iff {E F : Type*} [MetricSpace E] [PseudoEMetricSpace F]
    {D : Set E} {f : E → F} {K : ℝ≥0∞} :
    eLipOn D f ≤ K ↔ ∀ x ∈ D, ∀ y ∈ D, edist (f x) (f y) ≤ K * edist x y := by
  refine ⟨fun hK x hx y hy ↦ ?_, fun h ↦ sInf_le h⟩
  rcases eq_or_ne (eLipOn D f) ⊤ with htop | hne_top
  · rw [htop, top_le_iff] at hK
    subst hK
    rcases eq_or_ne x y with rfl | hxy
    · simp
    · have hpos : edist x y ≠ 0 := mt edist_eq_zero.mp hxy
      rw [ENNReal.top_mul hpos]
      exact le_top
  · exact (edist_le_eLipOn_mul_of_ne_top_aux hne_top hx hy).trans (by gcongr)

/-- Equivalence between `LipschitzOnWith K f D` and `eLipOn D f ≤ (K : ℝ≥0∞)` for `K : ℝ≥0`. -/
theorem lipschitzOnWith_iff_eLipOn_le {E F : Type*} [PseudoMetricSpace E] [PseudoEMetricSpace F]
    {K : ℝ≥0} {f : E → F} {D : Set E} :
    LipschitzOnWith K f D ↔ eLipOn D f ≤ (K : ℝ≥0∞) := by
  refine ⟨fun h ↦ sInf_le fun x hx y hy ↦ h hx hy, fun h x hx y hy ↦ ?_⟩
  have hne_top : eLipOn D f ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top h
  exact (edist_le_eLipOn_mul_of_ne_top_aux hne_top hx hy).trans (by gcongr)

/-- Pointwise extended Lipschitz bound using `eLipOn D f` on metric domains. -/
theorem edist_le_eLipOn_mul {E F : Type*} [MetricSpace E] [PseudoEMetricSpace F]
    {D : Set E} {f : E → F} {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    edist (f x) (f y) ≤ eLipOn D f * edist x y :=
  eLipOn_le_iff.mp le_rfl x hx y hy

/-- Pointwise real Lipschitz bound `dist (f x) (f y) ≤ lipOn D f * dist x y` when
`eLipOn D f ≠ ⊤`. -/
theorem dist_le_lipOn_mul_of_ne_top {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {D : Set E} {f : E → F} (hK : eLipOn D f ≠ ⊤)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    dist (f x) (f y) ≤ lipOn D f * dist x y := by
  have hed : edist (f x) (f y) ≤ eLipOn D f * edist x y :=
    edist_le_eLipOn_mul_of_ne_top_aux hK hx hy
  rw [dist_edist, dist_edist, lipOn_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hK (edist_ne_top x y)) hed

/-- Pointwise real Lipschitz bound `dist (f x) (f y) ≤ L * dist x y` from
`eLipOn D f ≤ ENNReal.ofReal L` and `0 ≤ L`. -/
theorem dist_le_of_eLipOn_le_ofReal {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {D : Set E} {f : E → F} {L : ℝ} (hf : eLipOn D f ≤ ENNReal.ofReal L) (hL : 0 ≤ L)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    dist (f x) (f y) ≤ L * dist x y := by
  have hne_top : eLipOn D f ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf
  have hdist := dist_le_lipOn_mul_of_ne_top hne_top hx hy
  have hle : lipOn D f ≤ L := by
    rw [lipOn_def, ← ENNReal.ofReal_toReal hne_top]
    exact (ENNReal.ofReal_le_ofReal_iff hL).mp (by simpa [ENNReal.ofReal_toReal hne_top] using hf)
  exact hdist.trans (mul_le_mul_of_nonneg_right hle dist_nonneg)

/-- Subset monotonicity of `Metric.eLipOn`: if `D₁ ⊆ D₂`, then `eLipOn D₁ f ≤ eLipOn D₂ f`. -/
theorem eLipOn_mono {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    {D₁ D₂ : Set E} (hD : D₁ ⊆ D₂) (f : E → F) :
    eLipOn D₁ f ≤ eLipOn D₂ f :=
  sInf_le_sInf fun _ h x hx y hy ↦ h x (hD hx) y (hD hy)

/-- Congruence of `Metric.eLipOn` under `Set.EqOn f g D`. -/
theorem eLipOn_congr {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    {D : Set E} {f g : E → F} (hfg : Set.EqOn f g D) :
    eLipOn D f = eLipOn D g := by
  simp only [eLipOn_def]
  congr 1
  ext K
  refine ⟨fun h x hx y hy ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · rw [← hfg hx, ← hfg hy]
    exact h x hx y hy
  · rw [hfg hx, hfg hy]
    exact h x hx y hy

/-- Submultiplicativity of `Metric.eLipOn` under function composition. -/
theorem eLipOn_comp_le {E F G : Type*}
    [PseudoMetricSpace E] [MetricSpace F] [PseudoEMetricSpace G]
    (D : Set E) (f : E → F) (g : F → G) :
    eLipOn D (g ∘ f) ≤ eLipOn (f '' D) g * eLipOn D f := by
  rcases eq_or_ne (eLipOn D f) 0 with hf0 | hf0
  · have hne_top : eLipOn D f ≠ ⊤ := by simp [hf0]
    have hconst : ∀ x ∈ D, ∀ y ∈ D, f x = f y := fun x hx y hy ↦ by
      have hed := edist_le_eLipOn_mul_of_ne_top_aux hne_top hx hy
      rw [hf0, zero_mul, nonpos_iff_eq_zero] at hed
      exact eq_of_edist_eq_zero hed
    have h0 : eLipOn D (g ∘ f) ≤ 0 := sInf_le fun x hx y hy ↦ by
      simp [hconst x hx y hy]
    simpa [hf0] using h0
  · rcases eq_or_ne (eLipOn (f '' D) g) ⊤ with hg_top | hg_top
    · rw [hg_top, ENNReal.top_mul hf0]
      exact le_top
    · rcases eq_or_ne (eLipOn D f) ⊤ with hf_top | hf_top
      · rcases eq_or_ne (eLipOn (f '' D) g) 0 with hg0 | hg0
        · have h0 : eLipOn D (g ∘ f) ≤ 0 := sInf_le fun x hx y hy ↦ by
            have hed := edist_le_eLipOn_mul_of_ne_top_aux hg_top
              (mem_image_of_mem f hx) (mem_image_of_mem f hy)
            simpa [hg0] using hed
          simpa [hg0] using h0
        · rw [hf_top, ENNReal.mul_top hg0]
          exact le_top
      · have hle : ∀ K₂ > eLipOn (f '' D) g, ∀ K₁ > eLipOn D f,
            eLipOn D (g ∘ f) ≤ K₂ * K₁ := by
          intro K₂ hK₂ K₁ hK₁
          refine sInf_le fun x hx y hy ↦ ?_
          have h1 : edist (f x) (f y) ≤ K₁ * edist x y :=
            (edist_le_eLipOn_mul_of_ne_top_aux hf_top hx hy).trans (by gcongr)
          have h2 : edist (g (f x)) (g (f y)) ≤ K₂ * edist (f x) (f y) :=
            (edist_le_eLipOn_mul_of_ne_top_aux hg_top
              (mem_image_of_mem f hx) (mem_image_of_mem f hy)).trans (by gcongr)
          exact h2.trans ((by gcongr : K₂ * edist (f x) (f y) ≤ K₂ * (K₁ * edist x y)).trans_eq
            (mul_assoc K₂ K₁ _).symm)
        have hstep1 : ∀ K₂ > eLipOn (f '' D) g, eLipOn D (g ∘ f) ≤ K₂ * eLipOn D f := by
          intro K₂ hK₂
          rcases eq_or_ne K₂ ⊤ with rfl | hK₂_top
          · rw [ENNReal.top_mul hf0]
            exact le_top
          · rcases eq_or_ne K₂ 0 with rfl | hK₂0
            · exact (not_lt_of_ge bot_le hK₂).elim
            · rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hK₂0) (Or.inl hK₂_top),
                ← ENNReal.iInf_gt_eq_self (eLipOn D f)]
              refine le_iInf₂ fun K₁ hK₁ ↦ ?_
              rw [ENNReal.div_le_iff_le_mul (Or.inl hK₂0) (Or.inl hK₂_top), mul_comm]
              exact hle K₂ hK₂ K₁ hK₁
        rcases eq_or_ne (eLipOn (f '' D) g) 0 with hg0 | hg0
        · have h0 : eLipOn D (g ∘ f) ≤ 0 := sInf_le fun x hx y hy ↦ by
            have hed := edist_le_eLipOn_mul_of_ne_top_aux hg_top
              (mem_image_of_mem f hx) (mem_image_of_mem f hy)
            simpa [hg0] using hed
          simpa [hg0] using h0
        · rw [← ENNReal.div_le_iff_le_mul (Or.inl hf0) (Or.inl hf_top),
            ← ENNReal.iInf_gt_eq_self (eLipOn (f '' D) g)]
          refine le_iInf₂ fun K₂ hK₂ ↦ ?_
          rw [ENNReal.div_le_iff_le_mul (Or.inl hf0) (Or.inl hf_top)]
          exact hstep1 K₂ hK₂

@[simp]
theorem eLipOn_const {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    (D : Set E) (c : F) :
    eLipOn D (fun _ ↦ c) = 0 :=
  le_antisymm (sInf_le fun _ _ _ _ ↦ by simp) bot_le

@[simp]
theorem eLipOn_empty {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F] (f : E → F) :
    eLipOn ∅ f = 0 :=
  le_antisymm (sInf_le fun _ h ↦ h.elim) bot_le

/-- A globally `K`-Lipschitz function satisfies `eLipOn D f ≤ (K : ℝ≥0∞)` on every subset `D`. -/
theorem eLipOn_le_of_lipschitzWith {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    {K : ℝ≥0} {f : E → F} (hf : LipschitzWith K f) (D : Set E) :
    eLipOn D f ≤ (K : ℝ≥0∞) :=
  sInf_le fun x _ y _ ↦ hf x y

/-- Characterization of `eLipOn D f ≤ ENNReal.ofReal L` in terms of `dist` when `0 ≤ L`. -/
theorem eLipOn_le_ofReal_iff {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {D : Set E} {f : E → F} {L : ℝ} (hL : 0 ≤ L) :
    eLipOn D f ≤ ENNReal.ofReal L ↔ ∀ x ∈ D, ∀ y ∈ D, dist (f x) (f y) ≤ L * dist x y := by
  rw [ENNReal.ofReal_eq_coe_nnreal hL, ← lipschitzOnWith_iff_eLipOn_le,
    lipschitzOnWith_iff_dist_le_mul]
  rfl

/-- Subadditivity of `Metric.eLipOn`: `eLipOn D (f + g) ≤ eLipOn D f + eLipOn D g`. -/
theorem eLipOn_add_le {E F : Type*} [PseudoEMetricSpace E] [SeminormedAddCommGroup F]
    (D : Set E) (f g : E → F) :
    eLipOn D (f + g) ≤ eLipOn D f + eLipOn D g := by
  rw [eLipOn_def, eLipOn_def, eLipOn_def, sInf_eq_iInf, sInf_eq_iInf, sInf_eq_iInf]
  refine ENNReal.le_iInf₂_add_iInf₂ fun K₁ hK₁ K₂ hK₂ ↦ ?_
  refine iInf_le_of_le (K₁ + K₂) (iInf_le _ fun x hx y hy ↦ ?_)
  calc edist (f x + g x) (f y + g y)
    _ ≤ edist (f x) (f y) + edist (g x) (g y) := edist_add_add_le _ _ _ _
    _ ≤ K₁ * edist x y + K₂ * edist x y := add_le_add (hK₁ x hx y hy) (hK₂ x hx y hy)
    _ = (K₁ + K₂) * edist x y := (add_mul K₁ K₂ _).symm

/-- Scalar-multiplication bound for `Metric.eLipOn`: `eLipOn D (c • f) ≤ ‖c‖₊ * eLipOn D f`. -/
theorem eLipOn_smul_le {E F : Type*} [PseudoEMetricSpace E]
    {𝕜 : Type*} [NormedDivisionRing 𝕜] [SeminormedAddCommGroup F] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
    (D : Set E) (c : 𝕜) (f : E → F) :
    eLipOn D (c • f) ≤ (‖c‖₊ : ℝ≥0∞) * eLipOn D f := by
  rcases eq_or_ne c 0 with rfl | hc
  · have hzero : ((0 : 𝕜) • f) = fun _ ↦ (0 : F) := by ext x; simp
    rw [hzero, eLipOn_const]
    simp
  · have hc_pos : (‖c‖₊ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (nnNorm_ne_zero_iff.mpr hc)
    rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hc_pos) (Or.inl ENNReal.coe_ne_top),
      eLipOn_def]
    refine le_sInf fun K hK ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hc_pos) (Or.inl ENNReal.coe_ne_top), mul_comm]
    refine sInf_le fun x hx y hy ↦ ?_
    calc edist (c • f x) (c • f y)
      _ ≤ (‖c‖₊ : ℝ≥0∞) * edist (f x) (f y) := edist_smul_le c (f x) (f y)
      _ ≤ (‖c‖₊ : ℝ≥0∞) * (K * edist x y) := by gcongr; exact hK x hx y hy
      _ = ((‖c‖₊ : ℝ≥0∞) * K) * edist x y := (mul_assoc _ _ _).symm

/-- Finiteness of `eLipOn D f` is equivalent to the existence of a finite Lipschitz constant
`K : ℝ≥0` on `D`. -/
theorem eLipOn_ne_top_iff_exists_lipschitzOnWith {E F : Type*}
    [PseudoMetricSpace E] [PseudoEMetricSpace F] (D : Set E) (f : E → F) :
    eLipOn D f ≠ ⊤ ↔ ∃ K : ℝ≥0, LipschitzOnWith K f D := by
  refine ⟨fun h ↦ ⟨(eLipOn D f).toNNReal, ?_⟩, fun ⟨K, hK⟩ ↦ ?_⟩
  · rw [lipschitzOnWith_iff_eLipOn_le, ENNReal.coe_toNNReal h]
  · rw [lipschitzOnWith_iff_eLipOn_le] at hK
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top hK

end SubsetLipschitz

end Metric

/-! ### 4. Two-Layer Neural Network Architecture (`NeuralNetwork.TwoLayerNet`) -/

namespace NeuralNetwork

section TwoLayerArchitecture

/-- Parameters of a two-layer neural network on an inner product space `E` with `m` hidden units
and a linear-affine skip connection. -/
@[ext]
structure TwoLayerNet (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m : ℕ) where
  /-- Output-layer scalar weights. -/
  outWeight : Fin m → ℝ
  /-- Hidden-layer weight vectors. -/
  hiddenWeight : Fin m → E
  /-- Hidden-layer scalar biases. -/
  hiddenBias : Fin m → ℝ
  /-- Direct linear skip-connection weight vector. -/
  skipWeight : E
  /-- Direct scalar output bias. -/
  skipBias : ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

/-- Realization `x ↦ (∑ k, outWeight k * ψ (⟪hiddenWeight k, x⟫_ℝ + hiddenBias k)) +
⟪skipWeight, x⟫_ℝ + skipBias` of a two-layer neural network with activation `ψ`. -/
def TwoLayerNet.evalFn (net : TwoLayerNet E m) (ψ : ℝ → ℝ) (x : E) : ℝ :=
  (∑ k : Fin m, net.outWeight k * ψ (⟪net.hiddenWeight k, x⟫_ℝ + net.hiddenBias k)) +
    ⟪net.skipWeight, x⟫_ℝ + net.skipBias

/-- Definitional unfolding of `NeuralNetwork.TwoLayerNet.evalFn`. -/
theorem TwoLayerNet.evalFn_def (net : TwoLayerNet E m) (ψ : ℝ → ℝ) (x : E) :
    net.evalFn ψ x =
      (∑ k : Fin m, net.outWeight k * ψ (⟪net.hiddenWeight k, x⟫_ℝ + net.hiddenBias k)) +
        ⟪net.skipWeight, x⟫_ℝ + net.skipBias :=
  rfl

@[simp, grind =]
theorem TwoLayerNet.evalFn_apply (net : TwoLayerNet E m) (ψ : ℝ → ℝ) (x : E) :
    net.evalFn ψ x =
      (∑ k : Fin m, net.outWeight k * ψ (⟪net.hiddenWeight k, x⟫_ℝ + net.hiddenBias k)) +
        ⟪net.skipWeight, x⟫_ℝ + net.skipBias :=
  rfl

/-- Simplification of `NeuralNetwork.TwoLayerNet.evalFn` at width `m = 0`. -/
theorem TwoLayerNet.evalFn_zero_width (net : TwoLayerNet E 0) (ψ : ℝ → ℝ) (x : E) :
    net.evalFn ψ x = ⟪net.skipWeight, x⟫_ℝ + net.skipBias := by
  simp

/-- Continuity of `TwoLayerNet.evalFn ψ` whenever the activation `ψ` is continuous. -/
theorem TwoLayerNet.continuous_evalFn (net : TwoLayerNet E m) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Continuous (net.evalFn ψ) := by
  unfold TwoLayerNet.evalFn
  fun_prop

/-- Global Lipschitz bound for `TwoLayerNet.evalFn ψ` whenever `ψ` is `K`-Lipschitz. -/
theorem TwoLayerNet.lipschitzWith_evalFn (net : TwoLayerNet E m) {ψ : ℝ → ℝ} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) :
    LipschitzWith
      ((∑ k : Fin m, ‖net.outWeight k‖₊ * K * ‖net.hiddenWeight k‖₊) + ‖net.skipWeight‖₊)
      (net.evalFn ψ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, TwoLayerNet.evalFn_apply, TwoLayerNet.evalFn_apply]
  have hsub :
      ((∑ k : Fin m, net.outWeight k * ψ (⟪net.hiddenWeight k, x⟫_ℝ + net.hiddenBias k)) +
          ⟪net.skipWeight, x⟫_ℝ + net.skipBias) -
        ((∑ k : Fin m, net.outWeight k * ψ (⟪net.hiddenWeight k, y⟫_ℝ + net.hiddenBias k)) +
          ⟪net.skipWeight, y⟫_ℝ + net.skipBias) =
      (∑ k : Fin m, net.outWeight k * (ψ (⟪net.hiddenWeight k, x⟫_ℝ + net.hiddenBias k) -
        ψ (⟪net.hiddenWeight k, y⟫_ℝ + net.hiddenBias k))) + ⟪net.skipWeight, x - y⟫_ℝ := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, inner_sub_right]
    ring
  rw [hsub]
  have hterm : ∀ k : Fin m,
      |net.outWeight k * (ψ (⟪net.hiddenWeight k, x⟫_ℝ + net.hiddenBias k) -
        ψ (⟪net.hiddenWeight k, y⟫_ℝ + net.hiddenBias k))| ≤
      |net.outWeight k| * K * ‖net.hiddenWeight k‖ * dist x y := by
    intro k
    rw [abs_mul, ← Real.dist_eq]
    have hψ_dist : dist (ψ (⟪net.hiddenWeight k, x⟫_ℝ + net.hiddenBias k))
        (ψ (⟪net.hiddenWeight k, y⟫_ℝ + net.hiddenBias k)) ≤
        (K : ℝ) * ‖net.hiddenWeight k‖ * dist x y := by
      calc dist (ψ (⟪net.hiddenWeight k, x⟫_ℝ + net.hiddenBias k))
            (ψ (⟪net.hiddenWeight k, y⟫_ℝ + net.hiddenBias k))
        _ ≤ (K : ℝ) * dist (⟪net.hiddenWeight k, x⟫_ℝ + net.hiddenBias k)
              (⟪net.hiddenWeight k, y⟫_ℝ + net.hiddenBias k) := hψ.dist_le_mul _ _
        _ = (K : ℝ) * |⟪net.hiddenWeight k, x - y⟫_ℝ| := by
            rw [Real.dist_eq, inner_sub_right]
            ring_nf
        _ ≤ (K : ℝ) * (‖net.hiddenWeight k‖ * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) K.coe_nonneg
        _ = (K : ℝ) * ‖net.hiddenWeight k‖ * dist x y := by
            rw [dist_eq_norm, mul_assoc]
    calc |net.outWeight k| * dist (ψ (⟪net.hiddenWeight k, x⟫_ℝ + net.hiddenBias k))
          (ψ (⟪net.hiddenWeight k, y⟫_ℝ + net.hiddenBias k))
      _ ≤ |net.outWeight k| * ((K : ℝ) * ‖net.hiddenWeight k‖ * dist x y) :=
          mul_le_mul_of_nonneg_left hψ_dist (abs_nonneg _)
      _ = |net.outWeight k| * K * ‖net.hiddenWeight k‖ * dist x y := by ring
  calc |(∑ k : Fin m, net.outWeight k * (ψ (⟪net.hiddenWeight k, x⟫_ℝ + net.hiddenBias k) -
          ψ (⟪net.hiddenWeight k, y⟫_ℝ + net.hiddenBias k))) + ⟪net.skipWeight, x - y⟫_ℝ|
    _ ≤ |∑ k : Fin m, net.outWeight k * (ψ (⟪net.hiddenWeight k, x⟫_ℝ + net.hiddenBias k) -
          ψ (⟪net.hiddenWeight k, y⟫_ℝ + net.hiddenBias k))| + |⟪net.skipWeight, x - y⟫_ℝ| :=
        abs_add_le _ _
    _ ≤ (∑ k : Fin m, |net.outWeight k * (ψ (⟪net.hiddenWeight k, x⟫_ℝ + net.hiddenBias k) -
          ψ (⟪net.hiddenWeight k, y⟫_ℝ + net.hiddenBias k))|) + ‖net.skipWeight‖ * dist x y := by
        refine add_le_add (Finset.abs_sum_le_sum_abs _ _) ?_
        rw [dist_eq_norm]
        exact abs_real_inner_le_norm _ _
    _ ≤ (∑ k : Fin m, |net.outWeight k| * K * ‖net.hiddenWeight k‖ * dist x y) +
          ‖net.skipWeight‖ * dist x y :=
        add_le_add (Finset.sum_le_sum fun k _ ↦ hterm k) le_rfl
    _ = (((∑ k : Fin m, ‖net.outWeight k‖₊ * K * ‖net.hiddenWeight k‖₊) +
          ‖net.skipWeight‖₊ : ℝ≥0) : ℝ) * dist x y := by
        rw [NNReal.coe_add, NNReal.coe_sum, add_mul, Finset.sum_mul]
        simp_rw [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs]

end TwoLayerArchitecture

/-! ### 5. Canonical ReLU Representation (`NeuralNetwork.CanonicalReLUNet`) -/

section CanonicalRepresentation

/-- Breiman–Arora canonical ReLU representation with `m₀` hinge units (`unitDir`, `threshold`,
`coeff`) and an affine skip component (`skipWeight`, `skipBias`). -/
@[ext]
structure CanonicalReLUNet (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m₀ : ℕ) where
  /-- Direct linear skip-connection weight vector. -/
  skipWeight : E
  /-- Direct scalar output bias. -/
  skipBias : ℝ
  /-- Output scalar coefficients for each canonical ReLU hinge unit. -/
  coeff : Fin m₀ → ℝ
  /-- Unit direction vectors for each canonical ReLU hinge unit. -/
  unitDir : Fin m₀ → E
  /-- Scalar thresholds for each canonical ReLU hinge unit. -/
  threshold : Fin m₀ → ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m₀ : ℕ}

/-- Realization `x ↦ ⟪skipWeight, x⟫_ℝ + skipBias +
∑ j, coeff j * relu (⟪unitDir j, x⟫_ℝ - threshold j)` of a canonical ReLU network. -/
def CanonicalReLUNet.evalFn (net : CanonicalReLUNet E m₀) (x : E) : ℝ :=
  ⟪net.skipWeight, x⟫_ℝ + net.skipBias +
    ∑ j : Fin m₀, net.coeff j * relu (⟪net.unitDir j, x⟫_ℝ - net.threshold j)

/-- Definitional unfolding of `NeuralNetwork.CanonicalReLUNet.evalFn`. -/
theorem CanonicalReLUNet.evalFn_def (net : CanonicalReLUNet E m₀) (x : E) :
    net.evalFn x =
      ⟪net.skipWeight, x⟫_ℝ + net.skipBias +
        ∑ j : Fin m₀, net.coeff j * relu (⟪net.unitDir j, x⟫_ℝ - net.threshold j) :=
  rfl

@[simp, grind =]
theorem CanonicalReLUNet.evalFn_apply (net : CanonicalReLUNet E m₀) (x : E) :
    net.evalFn x =
      ⟪net.skipWeight, x⟫_ℝ + net.skipBias +
        ∑ j : Fin m₀, net.coeff j * relu (⟪net.unitDir j, x⟫_ℝ - net.threshold j) :=
  rfl

/-- Ball-canonical representation condition of radius `R`: all coefficients are nonzero, all
direction vectors have norm `1`, all thresholds lie in `(-R, R)`, and distinct indices define
distinct hyperplanes `{x | ⟪unitDir j, x⟫_ℝ = threshold j}`. -/
def CanonicalReLUNet.IsBallCanonical (net : CanonicalReLUNet E m₀) (R : ℝ) : Prop :=
  ∀ j : Fin m₀, net.coeff j ≠ 0 ∧ ‖net.unitDir j‖ = 1 ∧ net.threshold j ∈ Set.Ioo (-R) R ∧
    ∀ l : Fin m₀, j ≠ l →
      {x : E | ⟪net.unitDir j, x⟫_ℝ = net.threshold j} ≠
        {x : E | ⟪net.unitDir l, x⟫_ℝ = net.threshold l}

/-- Sphere-canonical representation condition: all coefficients are nonzero, all direction vectors
have norm `1`, all thresholds lie in `[0, 1)`, and distinct indices define distinct hyperplanes
`{x | ⟪unitDir j, x⟫_ℝ = threshold j}`. -/
def CanonicalReLUNet.IsSphereCanonical (net : CanonicalReLUNet E m₀) : Prop :=
  ∀ j : Fin m₀, net.coeff j ≠ 0 ∧ ‖net.unitDir j‖ = 1 ∧
    net.threshold j ∈ Set.Ico (0 : ℝ) 1 ∧
    ∀ l : Fin m₀, j ≠ l →
      {x : E | ⟪net.unitDir j, x⟫_ℝ = net.threshold j} ≠
        {x : E | ⟪net.unitDir l, x⟫_ℝ = net.threshold l}

/-- Embed a `CanonicalReLUNet E m₀` into a `TwoLayerNet E m₀` with hidden biases `-threshold`. -/
def CanonicalReLUNet.toTwoLayerNet (net : CanonicalReLUNet E m₀) : TwoLayerNet E m₀ where
  outWeight := net.coeff
  hiddenWeight := net.unitDir
  hiddenBias := fun j ↦ -net.threshold j
  skipWeight := net.skipWeight
  skipBias := net.skipBias

/-- `NeuralNetwork.CanonicalReLUNet.toTwoLayerNet` preserves `evalFn` under `relu`. -/
theorem CanonicalReLUNet.toTwoLayerNet_evalFn_relu (net : CanonicalReLUNet E m₀) (x : E) :
    net.toTwoLayerNet.evalFn relu x = net.evalFn x := by
  simp only [TwoLayerNet.evalFn_apply, CanonicalReLUNet.evalFn_apply,
    CanonicalReLUNet.toTwoLayerNet, ← sub_eq_add_neg]
  ring

/-- Continuity of `NeuralNetwork.CanonicalReLUNet.evalFn`. -/
theorem CanonicalReLUNet.continuous_evalFn (net : CanonicalReLUNet E m₀) :
    Continuous net.evalFn := by
  have h : net.evalFn = net.toTwoLayerNet.evalFn relu := by
    ext x
    exact (net.toTwoLayerNet_evalFn_relu x).symm
  rw [h]
  exact net.toTwoLayerNet.continuous_evalFn NeuralNetwork.lipschitzWith_relu.continuous

/-- Global Lipschitz bound for `NeuralNetwork.CanonicalReLUNet.evalFn`. -/
theorem CanonicalReLUNet.lipschitzWith_evalFn (net : CanonicalReLUNet E m₀) :
    LipschitzWith
      ((∑ j : Fin m₀, ‖net.coeff j‖₊ * ‖net.unitDir j‖₊) + ‖net.skipWeight‖₊)
      net.evalFn := by
  have h : net.evalFn = net.toTwoLayerNet.evalFn relu := by
    ext x
    exact (net.toTwoLayerNet_evalFn_relu x).symm
  rw [h]
  simpa [CanonicalReLUNet.toTwoLayerNet] using
    net.toTwoLayerNet.lipschitzWith_evalFn NeuralNetwork.lipschitzWith_relu

private noncomputable def canonicalWitnessFin3 :
    CanonicalReLUNet (EuclideanSpace ℝ (Fin 3)) 2 where
  skipWeight := 0
  skipBias := 0
  coeff := ![1, -1]
  unitDir := ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
  threshold := ![0, 1 / 2]

private lemma canonicalWitnessFin3_hyperplane_ne (j l : Fin 2) (hjl : j ≠ l) :
    {x : EuclideanSpace ℝ (Fin 3) |
      ⟪canonicalWitnessFin3.unitDir j, x⟫_ℝ = canonicalWitnessFin3.threshold j} ≠
      {x : EuclideanSpace ℝ (Fin 3) |
        ⟪canonicalWitnessFin3.unitDir l, x⟫_ℝ = canonicalWitnessFin3.threshold l} := by
  have h01 : {x : EuclideanSpace ℝ (Fin 3) |
      ⟪canonicalWitnessFin3.unitDir 0, x⟫_ℝ = canonicalWitnessFin3.threshold 0} ≠
      {x : EuclideanSpace ℝ (Fin 3) |
        ⟪canonicalWitnessFin3.unitDir 1, x⟫_ℝ = canonicalWitnessFin3.threshold 1} := by
    intro heq
    have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ {x : EuclideanSpace ℝ (Fin 3) |
        ⟪canonicalWitnessFin3.unitDir 0, x⟫_ℝ = canonicalWitnessFin3.threshold 0} := by
      simp [canonicalWitnessFin3]
    rw [heq] at h0
    simp [canonicalWitnessFin3] at h0
  fin_cases j <;> fin_cases l
  · exact (hjl rfl).elim
  · exact h01
  · exact h01.symm
  · exact (hjl rfl).elim

/-- Non-vacuity witness: existence of a nontrivial width-`2` ball-canonical ReLU network on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_nontrivial_canonicalReLUNet_ball :
    ∃ net : CanonicalReLUNet (EuclideanSpace ℝ (Fin 3)) 2, net.IsBallCanonical 1 := by
  refine ⟨canonicalWitnessFin3, fun j ↦ ?_⟩
  refine ⟨?_, ?_, ?_, canonicalWitnessFin3_hyperplane_ne j⟩
  · fin_cases j <;> simp [canonicalWitnessFin3]
  · fin_cases j <;> simp [canonicalWitnessFin3]
  · fin_cases j <;> norm_num [canonicalWitnessFin3]

/-- Non-vacuity witness: existence of a nontrivial width-`2` sphere-canonical ReLU network on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_nontrivial_canonicalReLUNet_sphere :
    ∃ net : CanonicalReLUNet (EuclideanSpace ℝ (Fin 3)) 2, net.IsSphereCanonical := by
  refine ⟨canonicalWitnessFin3, fun j ↦ ?_⟩
  refine ⟨?_, ?_, ?_, canonicalWitnessFin3_hyperplane_ne j⟩
  · fin_cases j <;> simp [canonicalWitnessFin3]
  · fin_cases j <;> simp [canonicalWitnessFin3]
  · fin_cases j <;> norm_num [canonicalWitnessFin3]

end CanonicalRepresentation

end NeuralNetwork
