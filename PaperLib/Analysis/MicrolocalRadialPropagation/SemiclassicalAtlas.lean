module

public import PaperLib.Analysis.MicrolocalRadialPropagation.BoundaryGeometry
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
public import TauCeti.Geometry.Manifold.Boundary.Charts
public import TauCeti.Geometry.Manifold.DerivationBundle
public import TauCeti.Geometry.Manifold.PartitionOfUnity.Square

import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Adapted Box Atlases and Half-Cube Smooth Division

Geometric atlas infrastructure on a compact smooth $(n + 1)$-dimensional manifold with boundary
$(X, \rho)$ supporting Vasy's semiclassical boundary $\mathrm{b}$-calculus:

1. **Half-cube smooth division (`divCoordZero`)**: smooth factoring $f(x_0, y) = x_0 g(x_0, y)$
   on convex half-cubes via `Convex.contDiffOn_integral_smul_of_contDiffOn`, giving $\rho = b_i x_0$
   with $b_i > 0$ on every boundary chart.
2. **Adapted finite box atlas (`AdaptedAtlas`)**: finite cover of compact $X$ by boundary half-cube
   and interior open-cube charts, square-sum partition of unity $\sum_i \chi_i^2 = 1$, nested smooth
   cutoffs $\chi_i \prec \chi^{(1)}_i \prec \chi^{(2)}_i \prec \chi^{(3)}_i$ and outer cutoff
   $\chi^{(4)}_i$, boundary defining factors $b_i > 0$, global smooth coordinate functions
   `coordFun`, global positive factors `bGlobal`, and boundary coordinate ratios `bRatio`.

## Main declarations

- `Microlocal.SemiclassicalAnalysis.halfCube`, `Microlocal.SemiclassicalAnalysis.openCube`,
  `Microlocal.SemiclassicalAnalysis.divCoordZero`,
  `Microlocal.SemiclassicalAnalysis.contDiffOn_divCoordZero_halfCube`,
  `Microlocal.SemiclassicalAnalysis.coordZero_smul_divCoordZero_eq`.
- `Microlocal.SemiclassicalAnalysis.exists_smooth_cutoff_tsupport`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.coordFun`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.bGlobal`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.bRatio`,
  `Microlocal.SemiclassicalAnalysis.exists_adaptedAtlas`.
-/

public section

noncomputable section

open Set Topology Filter MeasureTheory
open scoped Manifold ContDiff

universe u

namespace Microlocal

namespace SemiclassicalAnalysis

/-! ### Section 1: Half-Cubes, Open Cubes, and Smooth Division by Coordinate 0 -/

section HalfCubeDivision

variable {n : ℕ}

/-- The zeroth standard basis vector $e_0 \in \mathbb{R}^{n + 1}$. -/
def e0 (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)

@[simp] lemma e0_apply_zero : e0 n 0 = 1 := by
  simp [e0]

@[simp] lemma e0_apply_succ (j : Fin n) : e0 n j.succ = 0 := by
  simp [e0]

/-- Linear scaling of the zeroth coordinate: `(scale0 t z) 0 = t * z 0` and
`(scale0 t z) j.succ = z j.succ`. -/
def scale0 (t : ℝ) (z : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  z + ((t - 1) * z 0) • e0 n

@[simp] lemma scale0_apply_zero (t : ℝ) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    scale0 t z 0 = t * z 0 := by
  simp [scale0]; ring

@[simp] lemma scale0_apply_succ (t : ℝ) (z : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin n) :
    scale0 t z j.succ = z j.succ := by
  simp [scale0]

@[simp] lemma scale0_one (z : EuclideanSpace ℝ (Fin (n + 1))) : scale0 1 z = z := by
  ext a; simp [scale0]

lemma scale0_zero_apply_zero (z : EuclideanSpace ℝ (Fin (n + 1))) : scale0 0 z 0 = 0 := by
  simp

/-- The scaling map `(z, t) ↦ scale0 t z` is smooth on $\mathbb{R}^{n+1} \times \mathbb{R}$. -/
lemma contDiff_scale0 :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ scale0 p.2 p.1) := by
  unfold scale0
  have hproj : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z 0) :=
    (EuclideanSpace.proj (0 : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).contDiff
  have h0 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ p.1 0) :=
    hproj.comp contDiff_fst
  exact contDiff_fst.add (((contDiff_snd.sub contDiff_const).mul h0).smul contDiff_const)

/-- Half-cube $[0, \delta) \times \prod_{j} (c_{j+1} - \delta, c_{j+1} + \delta)$ in
$\mathbb{R}^{n+1}$. -/
def halfCube (c : EuclideanSpace ℝ (Fin (n + 1))) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {z | z 0 ∈ Set.Ico 0 δ ∧ ∀ j : Fin n, z j.succ ∈ Set.Ioo (c j.succ - δ) (c j.succ + δ)}

/-- Open cube $\prod_a (c_a - \delta, c_a + \delta)$ in $\mathbb{R}^{n+1}$. -/
def openCube (c : EuclideanSpace ℝ (Fin (n + 1))) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {z | ∀ a : Fin (n + 1), z a ∈ Set.Ioo (c a - δ) (c a + δ)}

lemma mem_halfCube_iff {c z : EuclideanSpace ℝ (Fin (n + 1))} {δ : ℝ} :
    z ∈ halfCube c δ ↔
      z 0 ∈ Set.Ico 0 δ ∧ ∀ j : Fin n, z j.succ ∈ Set.Ioo (c j.succ - δ) (c j.succ + δ) :=
  Iff.rfl

lemma mem_openCube_iff {c z : EuclideanSpace ℝ (Fin (n + 1))} {δ : ℝ} :
    z ∈ openCube c δ ↔ ∀ a : Fin (n + 1), z a ∈ Set.Ioo (c a - δ) (c a + δ) :=
  Iff.rfl

/-- Every half-cube lies in the closed upper half-space range of `𝓡∂ (n + 1)`. -/
lemma halfCube_subset_range (c : EuclideanSpace ℝ (Fin (n + 1))) (δ : ℝ) :
    halfCube c δ ⊆ Set.range (𝓡∂ (n + 1)) := by
  intro z hz
  rw [range_modelWithCornersEuclideanHalfSpace]
  exact hz.1.1

/-- An open cube of radius $\delta \le c_0$ lies in the range of `𝓡∂ (n + 1)`. -/
lemma openCube_subset_range {c : EuclideanSpace ℝ (Fin (n + 1))} {δ : ℝ} (hδc : δ ≤ c 0) :
    openCube c δ ⊆ Set.range (𝓡∂ (n + 1)) := by
  intro z hz
  rw [range_modelWithCornersEuclideanHalfSpace]
  change 0 ≤ z 0
  have h0 := (hz 0).1
  linarith

/-- Every half-cube `halfCube c δ` is convex. -/
lemma convex_halfCube (c : EuclideanSpace ℝ (Fin (n + 1))) (δ : ℝ) :
    Convex ℝ (halfCube c δ) := by
  intro x hx y hy a b ha hb hab
  have hlt : ∀ {u v w : ℝ}, u < w → v < w → a * u + b * v < w := fun {u v w} hu hv ↦ by
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]; linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 := mul_lt_mul_of_pos_left hu ha_pos
      have h2 := mul_le_mul_of_nonneg_left hv.le hb
      have hsum : a * w + b * w = w := by linear_combination hab * w
      linarith
  have hgt : ∀ {u v w : ℝ}, w < u → w < v → w < a * u + b * v := fun {u v w} hu hv ↦ by
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]; linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 := mul_lt_mul_of_pos_left hu ha_pos
      have h2 := mul_le_mul_of_nonneg_left hv.le hb
      have hsum : a * w + b * w = w := by linear_combination hab * w
      linarith
  refine ⟨⟨?_, ?_⟩, fun j ↦ ⟨?_, ?_⟩⟩
  · change 0 ≤ a * x 0 + b * y 0
    exact add_nonneg (mul_nonneg ha hx.1.1) (mul_nonneg hb hy.1.1)
  · change a * x 0 + b * y 0 < δ
    exact hlt hx.1.2 hy.1.2
  · change c j.succ - δ < a * x j.succ + b * y j.succ
    exact hgt (hx.2 j).1 (hy.2 j).1
  · change a * x j.succ + b * y j.succ < c j.succ + δ
    exact hlt (hx.2 j).2 (hy.2 j).2

/-- Every open cube `openCube c δ` is open in $\mathbb{R}^{n+1}$. -/
lemma isOpen_openCube (c : EuclideanSpace ℝ (Fin (n + 1))) (δ : ℝ) :
    IsOpen (openCube c δ) := by
  have heq : openCube c δ =
      ⋂ a : Fin (n + 1), (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z a) ⁻¹'
        Set.Ioo (c a - δ) (c a + δ) := by
    ext z; simp [openCube]
  rw [heq]
  exact isOpen_iInter_of_finite fun a ↦
    isOpen_Ioo.preimage (EuclideanSpace.proj a).continuous

/-- The open half-cube $(0, \delta) \times \prod_j (c_{j+1} - \delta, c_{j+1} + \delta)$ is
open in $\mathbb{R}^{n+1}$. -/
lemma isOpen_openHalfCube (c : EuclideanSpace ℝ (Fin (n + 1))) (δ : ℝ) :
    IsOpen {z : EuclideanSpace ℝ (Fin (n + 1)) |
      z 0 ∈ Set.Ioo 0 δ ∧ ∀ j : Fin n, z j.succ ∈ Set.Ioo (c j.succ - δ) (c j.succ + δ)} := by
  have heq : {z : EuclideanSpace ℝ (Fin (n + 1)) |
      z 0 ∈ Set.Ioo 0 δ ∧ ∀ j : Fin n, z j.succ ∈ Set.Ioo (c j.succ - δ) (c j.succ + δ)} =
      ((fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z 0) ⁻¹' Set.Ioo 0 δ) ∩
      (⋂ j : Fin n, (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z j.succ) ⁻¹'
        Set.Ioo (c j.succ - δ) (c j.succ + δ)) := by
    ext z; simp
  rw [heq]
  exact (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin (n + 1))).continuous).inter
    (isOpen_iInter_of_finite fun j ↦
      isOpen_Ioo.preimage (EuclideanSpace.proj j.succ).continuous)

/-- The interior of `halfCube c δ` is the open half-cube with $z_0 \in (0, \delta)$. -/
lemma interior_halfCube_eq (c : EuclideanSpace ℝ (Fin (n + 1))) (δ : ℝ) :
    interior (halfCube c δ) = {z : EuclideanSpace ℝ (Fin (n + 1)) |
      z 0 ∈ Set.Ioo 0 δ ∧ ∀ j : Fin n, z j.succ ∈ Set.Ioo (c j.succ - δ) (c j.succ + δ)} := by
  apply subset_antisymm
  · intro z hz
    have hmem : z ∈ halfCube c δ := interior_subset hz
    refine ⟨⟨?_, hmem.1.2⟩, hmem.2⟩
    by_contra hle
    have hz0 : z 0 = 0 := le_antisymm (not_lt.mp hle) hmem.1.1
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
    let w : EuclideanSpace ℝ (Fin (n + 1)) := z - (r / 2) • e0 n
    have hw_dist : dist w z < r := by
      rw [dist_eq_norm]
      have hsub : w - z = -(r / 2) • e0 n := by simp [w, neg_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr)]
      have he0_norm : ‖e0 n‖ = 1 := by simp [e0]
      rw [he0_norm, mul_one]
      linarith
    have hw_mem : w ∈ halfCube c δ := interior_subset (hball hw_dist)
    have hw0 : w 0 = -(r / 2) := by simp [w, hz0]
    linarith [hw_mem.1.1]
  · exact interior_maximal (fun z hz ↦ ⟨⟨hz.1.1.le, hz.1.2⟩, hz.2⟩) (isOpen_openHalfCube c δ)

/-- A half-cube of positive radius has unique derivatives at every point. -/
lemma uniqueDiffOn_halfCube {c : EuclideanSpace ℝ (Fin (n + 1))} {δ : ℝ} (hδ : 0 < δ) :
    UniqueDiffOn ℝ (halfCube c δ) := by
  refine uniqueDiffOn_convex (convex_halfCube c δ) ?_
  rw [interior_halfCube_eq]
  refine ⟨WithLp.toLp 2 (Fin.cons (δ / 2) fun j ↦ c j.succ), ?_⟩
  refine ⟨⟨half_pos hδ, half_lt_self hδ⟩, fun j ↦ ?_⟩
  change c j.succ ∈ Set.Ioo (c j.succ - δ) (c j.succ + δ)
  constructor <;> linarith

/-- Every open cube has unique derivatives at every point. -/
lemma uniqueDiffOn_openCube (c : EuclideanSpace ℝ (Fin (n + 1))) (δ : ℝ) :
    UniqueDiffOn ℝ (openCube c δ) :=
  (isOpen_openCube c δ).uniqueDiffOn

/-- Every point of a positive-radius half-cube lies in the closure of its interior. -/
lemma halfCube_subset_closure_interior {c : EuclideanSpace ℝ (Fin (n + 1))} {δ : ℝ} (hδ : 0 < δ) :
    halfCube c δ ⊆ closure (interior (halfCube c δ)) := by
  intro z hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t : ℝ := min (ε / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (half_pos hε) (half_pos hδ)
  by_cases hz0 : 0 < z 0
  · refine ⟨z, ?_, by simpa using hε⟩
    rw [interior_halfCube_eq]
    exact ⟨⟨hz0, hz.1.2⟩, hz.2⟩
  · have hz0' : z 0 = 0 := le_antisymm (not_lt.mp hz0) hz.1.1
    refine ⟨z + t • e0 n, ?_, ?_⟩
    · rw [interior_halfCube_eq]
      refine ⟨⟨by simp [hz0', ht_pos], ?_⟩, fun j ↦ by simpa using hz.2 j⟩
      have : t < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
      simpa [hz0'] using this
    · rw [dist_eq_norm]
      have hsub : z - (z + t • e0 n) = -(t • e0 n) := by abel
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      have he0_norm : ‖e0 n‖ = 1 := by simp [e0]
      rw [he0_norm, mul_one]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)

/-- The preimage of `halfCube c δ` in `EuclideanHalfSpace (n + 1)` is open. -/
lemma isOpen_preimage_halfCube (c : EuclideanSpace ℝ (Fin (n + 1))) (δ : ℝ) :
    IsOpen ((Subtype.val : EuclideanHalfSpace (n + 1) →
      EuclideanSpace ℝ (Fin (n + 1))) ⁻¹' halfCube c δ) := by
  have heq : (Subtype.val : EuclideanHalfSpace (n + 1) →
      EuclideanSpace ℝ (Fin (n + 1))) ⁻¹' halfCube c δ =
      ((fun x : EuclideanHalfSpace (n + 1) ↦ x.1 0) ⁻¹' Set.Iio δ) ∩
      (⋂ j : Fin n, (fun x : EuclideanHalfSpace (n + 1) ↦ x.1 j.succ) ⁻¹'
        Set.Ioo (c j.succ - δ) (c j.succ + δ)) := by
    ext x
    simp only [mem_preimage, mem_halfCube_iff, mem_Ico, mem_inter_iff, mem_Iio, mem_iInter]
    exact ⟨fun ⟨h0, hj⟩ ↦ ⟨h0.2, hj⟩, fun ⟨h0, hj⟩ ↦ ⟨⟨x.2, h0⟩, hj⟩⟩
  rw [heq]
  exact (isOpen_Iio.preimage ((EuclideanSpace.proj (0 : Fin (n + 1))).continuous.comp
      continuous_subtype_val)).inter
    (isOpen_iInter_of_finite fun j ↦ isOpen_Ioo.preimage
      ((EuclideanSpace.proj j.succ).continuous.comp continuous_subtype_val))

/-- The preimage of `openCube c δ` in `EuclideanHalfSpace (n + 1)` is open. -/
lemma isOpen_preimage_openCube (c : EuclideanSpace ℝ (Fin (n + 1))) (δ : ℝ) :
    IsOpen ((Subtype.val : EuclideanHalfSpace (n + 1) →
      EuclideanSpace ℝ (Fin (n + 1))) ⁻¹' openCube c δ) :=
  (isOpen_openCube c δ).preimage continuous_subtype_val

/-- Scaling the zeroth coordinate by $t \in [0, 1]$ preserves `halfCube c δ`. -/
lemma scale0_mem_halfCube {c z : EuclideanSpace ℝ (Fin (n + 1))} {δ t : ℝ}
    (hz : z ∈ halfCube c δ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    scale0 t z ∈ halfCube c δ := by
  refine ⟨⟨?_, ?_⟩, fun j ↦ by simpa using hz.2 j⟩
  · simp only [scale0_apply_zero]
    exact mul_nonneg ht.1 hz.1.1
  · simp only [scale0_apply_zero]
    exact (mul_le_of_le_one_left hz.1.1 ht.2).trans_lt hz.1.2

/-- Monotonicity of `halfCube c δ` in the radius $\delta$. -/
lemma halfCube_mono {c : EuclideanSpace ℝ (Fin (n + 1))} {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    halfCube c δ₁ ⊆ halfCube c δ₂ := fun _ hz ↦
  ⟨⟨hz.1.1, hz.1.2.trans_le h⟩, fun j ↦ ⟨by linarith [(hz.2 j).1], by linarith [(hz.2 j).2]⟩⟩

/-- Monotonicity of `openCube c δ` in the radius $\delta$. -/
lemma openCube_mono {c : EuclideanSpace ℝ (Fin (n + 1))} {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    openCube c δ₁ ⊆ openCube c δ₂ := fun _ hz a ↦
  ⟨by linarith [(hz a).1], by linarith [(hz a).2]⟩

/-- For $\delta_1 < \delta_2$, the closure of `halfCube c δ₁` lies in `halfCube c δ₂`. -/
lemma closure_halfCube_subset {c : EuclideanSpace ℝ (Fin (n + 1))} {δ₁ δ₂ : ℝ} (h : δ₁ < δ₂) :
    closure (halfCube c δ₁) ⊆ halfCube c δ₂ := by
  let K : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    {z | z 0 ∈ Set.Icc 0 δ₁ ∧ ∀ j : Fin n, z j.succ ∈ Set.Icc (c j.succ - δ₁) (c j.succ + δ₁)}
  have hclosed : IsClosed K := by
    have heq : K =
        ((fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z 0) ⁻¹' Set.Icc 0 δ₁) ∩
        (⋂ j : Fin n, (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z j.succ) ⁻¹'
          Set.Icc (c j.succ - δ₁) (c j.succ + δ₁)) := by
      ext z; simp [K]
    rw [heq]
    exact (isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin (n + 1))).continuous).inter
      (isClosed_iInter fun j ↦ isClosed_Icc.preimage (EuclideanSpace.proj j.succ).continuous)
  have hsub : halfCube c δ₁ ⊆ K :=
    fun z hz ↦ ⟨⟨hz.1.1, hz.1.2.le⟩, fun j ↦ ⟨(hz.2 j).1.le, (hz.2 j).2.le⟩⟩
  refine (closure_minimal hsub hclosed).trans fun z hz ↦ ?_
  exact ⟨⟨hz.1.1, hz.1.2.trans_lt h⟩, fun j ↦ ⟨by linarith [(hz.2 j).1], by linarith [(hz.2 j).2]⟩⟩

/-- For $\delta_1 < \delta_2$, the closure of `openCube c δ₁` lies in `openCube c δ₂`. -/
lemma closure_openCube_subset {c : EuclideanSpace ℝ (Fin (n + 1))} {δ₁ δ₂ : ℝ} (h : δ₁ < δ₂) :
    closure (openCube c δ₁) ⊆ openCube c δ₂ := by
  let K : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    {z | ∀ a : Fin (n + 1), z a ∈ Set.Icc (c a - δ₁) (c a + δ₁)}
  have hclosed : IsClosed K := by
    have heq : K =
        ⋂ a : Fin (n + 1), (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z a) ⁻¹'
          Set.Icc (c a - δ₁) (c a + δ₁) := by
      ext z; simp [K]
    rw [heq]
    exact isClosed_iInter fun a ↦ isClosed_Icc.preimage (EuclideanSpace.proj a).continuous
  have hsub : openCube c δ₁ ⊆ K := fun z hz a ↦ ⟨(hz a).1.le, (hz a).2.le⟩
  refine (closure_minimal hsub hclosed).trans
    fun z hz a ↦ ⟨by linarith [(hz a).1], by linarith [(hz a).2]⟩

private lemma euclideanSpace_norm_le_sum {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    ‖v‖ ≤ ∑ a : Fin m, ‖v a‖ := by
  have hv : v = ∑ a : Fin m, v a • EuclideanSpace.single a (1 : ℝ) := by
    ext b
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hne
      simp [Ne.symm hne]
    · simp
  calc ‖v‖
      = ‖∑ a : Fin m, v a • EuclideanSpace.single a (1 : ℝ)‖ := congrArg norm hv
    _ ≤ ∑ a : Fin m, ‖v a • EuclideanSpace.single a (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ a : Fin m, ‖v a‖ := Finset.sum_congr rfl fun a _ ↦ by simp [norm_smul]

/-- Smooth division by the zeroth coordinate $z_0$ on a convex half-cube via Hadamard's integral
formula $g(z) = \int_0^1 (\partial_0 f)(t z_0, z') \, dt$. -/
def divCoordZero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (s : Set (EuclideanSpace ℝ (Fin (n + 1)))) (f : EuclideanSpace ℝ (Fin (n + 1)) → G)
    (z : EuclideanSpace ℝ (Fin (n + 1))) : G :=
  ∫ t : unitInterval, fderivWithin ℝ f s (scale0 (t : ℝ) z) (e0 n) ∂volume

/-- On $\{z_0 = 0\}$, `divCoordZero s f z` evaluates to the normal derivative
$\partial_0 f(z)$. -/
lemma divCoordZero_at_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (s : Set (EuclideanSpace ℝ (Fin (n + 1)))) (f : EuclideanSpace ℝ (Fin (n + 1)) → G)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz0 : z 0 = 0) :
    divCoordZero s f z = fderivWithin ℝ f s z (e0 n) := by
  have hsc : ∀ t : unitInterval, scale0 (t : ℝ) z = z := fun t ↦ by
    ext a
    simp [scale0, hz0]
  simp_rw [divCoordZero, hsc]
  rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]

/-- Smoothness of `divCoordZero (halfCube c δ) f` for smooth `f` on `halfCube c δ`. -/
theorem contDiffOn_divCoordZero_halfCube {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {c : EuclideanSpace ℝ (Fin (n + 1))} {δ : ℝ} (hδ : 0 < δ)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → G} (hf : ContDiffOn ℝ ∞ f (halfCube c δ)) :
    ContDiffOn ℝ ∞ (divCoordZero (halfCube c δ) f) (halfCube c δ) := by
  let s := halfCube c δ
  let W : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) := s ×ˢ Set.Icc 0 1
  have hsu : UniqueDiffOn ℝ s := uniqueDiffOn_halfCube hδ
  have hW : UniqueDiffOn ℝ W := hsu.prod (uniqueDiffOn_Icc zero_lt_one)
  have hF : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
        fderivWithin ℝ f s (scale0 p.2 p.1) (e0 n)) W := by
    have hfd : ContDiffOn ℝ ∞ (fderivWithin ℝ f s) s :=
      hf.fderivWithin hsu (by simp)
    have hcomp : ContDiffOn ℝ ∞
        (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
          fderivWithin ℝ f s (scale0 p.2 p.1)) W :=
      hfd.comp contDiff_scale0.contDiffOn fun p hp ↦ scale0_mem_halfCube hp.1 hp.2
    exact ((ContinuousLinearMap.apply ℝ G (e0 n)).contDiff.comp_contDiffOn hcomp).of_le (by simp)
  have hres := (convex_halfCube c δ).contDiffOn_integral_smul_of_contDiffOn
    (g := fun _ : unitInterval ↦ (1 : ℝ)) (μ := (volume : Measure unitInterval))
    (ι := Subtype.val) (integrable_const (1 : ℝ)) continuous_subtype_val hsu hW hF
    (fun z hz t ↦ ⟨hz, t.2⟩)
  refine (hres.of_le (by simp)).congr fun z _ ↦ ?_
  simp only [divCoordZero, one_smul]
  rfl

/-- Hadamard factorization $f(z) = z_0 \cdot \mathrm{divCoordZero}(s, f, z)$ on a half-cube for
functions vanishing on $\{z_0 = 0\}$. -/
theorem coordZero_smul_divCoordZero_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {c : EuclideanSpace ℝ (Fin (n + 1))} {δ : ℝ} (hδ : 0 < δ)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → G} (hf : ContDiffOn ℝ ∞ f (halfCube c δ))
    (hf0 : ∀ z ∈ halfCube c δ, z 0 = 0 → f z = 0)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ halfCube c δ) :
    z 0 • divCoordZero (halfCube c δ) f z = f z := by
  by_cases hz0 : z 0 = 0
  · rw [hz0, zero_smul, hf0 z hz hz0]
  have hz0_pos : 0 < z 0 := lt_of_le_of_ne hz.1.1 (Ne.symm hz0)
  let s := halfCube c δ
  let γ : ℝ → G := fun t ↦ f (scale0 t z)
  let γ' : ℝ → G := fun t ↦ z 0 • fderivWithin ℝ f s (scale0 t z) (e0 n)
  have hsu : UniqueDiffOn ℝ s := uniqueDiffOn_halfCube hδ
  have hγ_cont : ContinuousOn γ (Set.Icc 0 1) :=
    hf.continuousOn.comp (contDiff_scale0.continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn fun t ht ↦ scale0_mem_halfCube hz ht
  have hγ'_cont : ContinuousOn γ' (Set.Icc 0 1) := by
    have hfd_cont : ContinuousOn (fun p ↦ fderivWithin ℝ f s p (e0 n)) s :=
      (ContinuousLinearMap.apply ℝ G (e0 n)).continuous.comp_continuousOn
        (hf.continuousOn_fderivWithin hsu (by simp))
    exact continuousOn_const.smul (hfd_cont.comp (contDiff_scale0.continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn fun t ht ↦ scale0_mem_halfCube hz ht)
  have hγ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt γ (γ' t) t := by
    intro t ht
    have hmem_int : scale0 t z ∈ interior s := by
      rw [interior_halfCube_eq]
      refine ⟨⟨?_, ?_⟩, fun j ↦ by simpa using hz.2 j⟩
      · rw [scale0_apply_zero]; exact mul_pos ht.1 hz0_pos
      · rw [scale0_apply_zero]; exact (mul_lt_of_lt_one_left hz0_pos ht.2).trans hz.1.2
    have hfd_at : HasFDerivAt f (fderivWithin ℝ f s (scale0 t z)) (scale0 t z) :=
      ((hf.differentiableOn (by simp) _ (interior_subset hmem_int)).hasFDerivWithinAt).hasFDerivAt
        (mem_interior_iff_mem_nhds.mp hmem_int)
    have hsc_deriv : HasDerivAt (fun r : ℝ ↦ scale0 r z) (z 0 • e0 n) t := by
      unfold scale0
      have h1 : HasDerivAt (fun r : ℝ ↦ (r - 1) * z 0) (z 0) t := by
        simpa using ((hasDerivAt_id t).sub_const 1).mul_const (z 0)
      simpa using (h1.smul_const (e0 n)).const_add z
    have hcomp := hfd_at.comp_hasDerivAt t hsc_deriv
    simpa [γ, γ', Function.comp_def, map_smul] using hcomp
  have hint : IntervalIntegrable γ' volume 0 1 := hγ'_cont.intervalIntegrable_of_Icc zero_le_one
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hγ_cont hγ_deriv hint
  have hγ0 : γ 0 = 0 := hf0 (scale0 0 z) (scale0_mem_halfCube hz ⟨le_rfl, zero_le_one⟩)
    (scale0_zero_apply_zero z)
  have hγ1 : γ 1 = f z := by simp [γ]
  rw [hγ1, hγ0, sub_zero] at hftc
  have hsub : divCoordZero s f z = ∫ t in (0 : ℝ)..1, fderivWithin ℝ f s (scale0 t z) (e0 n) := by
    change ∫ t : Set.Icc (0 : ℝ) 1, fderivWithin ℝ f s (scale0 (t : ℝ) z) (e0 n) ∂
        (Measure.comap Subtype.val volume) = _
    rw [integral_subtype_comap (f := fun t : ℝ ↦ fderivWithin ℝ f s (scale0 t z) (e0 n))
        measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [hsub, ← intervalIntegral.integral_smul]
  exact hftc

end HalfCubeDivision

/-! ### Section 2: Adapted Finite Box Atlas on Compact Manifolds with Boundary -/

section AdaptedAtlas

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (n + 1)) X]

/-- Smooth cutoff equal to `1` on a neighborhood of closed `K` with `tsupport ⊆ U` for open `U`. -/
theorem exists_smooth_cutoff_tsupport [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    [IsManifold (𝓡∂ (n + 1)) ∞ X] {K U : Set X} (hK : IsClosed K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ ψ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯,
      (∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ᶠ x in 𝓝ˢ K, ψ x = 1) ∧ tsupport ψ ⊆ U := by
  obtain ⟨ψ, h0, h1, h01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ (n + 1))
    hU.isClosed_compl hK (by rwa [← subset_compl_iff_disjoint_left, compl_compl]) (n := (⊤ : ℕ∞))
  refine ⟨ψ, h01, h1, ?_⟩
  intro x hx
  by_contra hxU
  have hx_nhds : {y : X | ψ y = 0} ∈ 𝓝 x :=
    (mem_nhdsSet_iff_forall.mp h0 x hxU)
  exact (notMem_tsupport_iff_eventuallyEq.mpr hx_nhds) hx

/-- A finite adapted box-chart atlas on a compact smooth manifold with boundary $(X, \rho)$,
equipped with boundary defining factors $b_i > 0$, square-sum partition of unity
$\sum_i \chi_i^2 = 1$, and nested smooth cutoffs $\chi_i \prec \chi^{(1)}_i \prec \chi^{(2)}_i
\prec \chi^{(3)}_i$ supported inside each chart box. -/
structure AdaptedAtlas (ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) where
  /-- Number of charts in the finite atlas. -/
  card : ℕ
  /-- The atlas has at least one chart. -/
  card_pos : 0 < card
  /-- Base point of chart `i`, defining `extChartAt (𝓡∂ (n + 1)) (center i)`. -/
  center : Fin card → X
  /-- Whether chart `i` is a boundary half-cube chart (`true`) or an interior open-cube chart
  (`false`). -/
  isBdy : Fin card → Bool
  /-- Coordinate box radius $\delta_i > 0$. -/
  radius : Fin card → ℝ
  /-- Positivity of box radii. -/
  radius_pos : ∀ i, 0 < radius i
  /-- Boundary chart centers have zero normal coordinate. -/
  center_zero_of_isBdy : ∀ i, isBdy i = true →
    (extChartAt (𝓡∂ (n + 1)) (center i) (center i)) 0 = 0
  /-- Interior chart boxes stay strictly away from the boundary. -/
  two_radius_lt_of_not_isBdy : ∀ i, isBdy i = false →
    2 * radius i < (extChartAt (𝓡∂ (n + 1)) (center i) (center i)) 0
  /-- Double-radius boxes lie inside the extended chart target. -/
  bigBox_subset_target : ∀ i,
    (if isBdy i then halfCube (extChartAt (𝓡∂ (n + 1)) (center i) (center i)) (2 * radius i)
     else openCube (extChartAt (𝓡∂ (n + 1)) (center i) (center i)) (2 * radius i)) ⊆
      (extChartAt (𝓡∂ (n + 1)) (center i)).target
  /-- Nonnegative smooth functions with $\sum_i \chi_i^2 = 1$ subordinate to the chart boxes. -/
  chi : Fin card → C^∞⟮𝓡∂ (n + 1), X; ℝ⟯
  /-- Nonnegativity of each partition-of-unity function $\chi_i$. -/
  chi_nonneg : ∀ i x, 0 ≤ chi i x
  /-- Square-sum partition-of-unity identity $\sum_i \chi_i(x)^2 = 1$. -/
  sum_chi_sq : ∀ x, ∑ i : Fin card, (chi i x) ^ 2 = 1
  /-- Each $\chi_i$ has topological support contained in the unit-radius chart open set $W_i$. -/
  tsupport_chi_subset : ∀ i, tsupport (chi i) ⊆
    (extChartAt (𝓡∂ (n + 1)) (center i)).source ∩
      (extChartAt (𝓡∂ (n + 1)) (center i)) ⁻¹'
        (if isBdy i then halfCube (extChartAt (𝓡∂ (n + 1)) (center i) (center i)) (radius i)
         else openCube (extChartAt (𝓡∂ (n + 1)) (center i) (center i)) (radius i))
  /-- First nested smooth cutoff $\chi_i \prec \chi^{(1)}_i$. -/
  chi1 : Fin card → C^∞⟮𝓡∂ (n + 1), X; ℝ⟯
  /-- Each cutoff $\chi^{(1)}_i$ takes values in $[0, 1]$. -/
  chi1_mem_Icc : ∀ i x, chi1 i x ∈ Set.Icc (0 : ℝ) 1
  /-- Each $\chi^{(1)}_i$ equals `1` on a neighborhood of $\mathrm{supp}(\chi_i)$. -/
  chi1_one_nhds : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (chi i)), chi1 i x = 1
  /-- Each $\chi^{(1)}_i$ has topological support contained in the unit-radius chart open set. -/
  tsupport_chi1_subset : ∀ i, tsupport (chi1 i) ⊆
    (extChartAt (𝓡∂ (n + 1)) (center i)).source ∩
      (extChartAt (𝓡∂ (n + 1)) (center i)) ⁻¹'
        (if isBdy i then halfCube (extChartAt (𝓡∂ (n + 1)) (center i) (center i)) (radius i)
         else openCube (extChartAt (𝓡∂ (n + 1)) (center i) (center i)) (radius i))
  /-- Second nested smooth cutoff $\chi^{(1)}_i \prec \chi^{(2)}_i$. -/
  chi2 : Fin card → C^∞⟮𝓡∂ (n + 1), X; ℝ⟯
  /-- Each cutoff $\chi^{(2)}_i$ takes values in $[0, 1]$. -/
  chi2_mem_Icc : ∀ i x, chi2 i x ∈ Set.Icc (0 : ℝ) 1
  /-- Each $\chi^{(2)}_i$ equals `1` on a neighborhood of $\mathrm{supp}(\chi^{(1)}_i)$. -/
  chi2_one_nhds : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (chi1 i)), chi2 i x = 1
  /-- Each $\chi^{(2)}_i$ has topological support contained in the unit-radius chart open set. -/
  tsupport_chi2_subset : ∀ i, tsupport (chi2 i) ⊆
    (extChartAt (𝓡∂ (n + 1)) (center i)).source ∩
      (extChartAt (𝓡∂ (n + 1)) (center i)) ⁻¹'
        (if isBdy i then halfCube (extChartAt (𝓡∂ (n + 1)) (center i) (center i)) (radius i)
         else openCube (extChartAt (𝓡∂ (n + 1)) (center i) (center i)) (radius i))
  /-- Third nested smooth cutoff $\chi^{(2)}_i \prec \chi^{(3)}_i$. -/
  chi3 : Fin card → C^∞⟮𝓡∂ (n + 1), X; ℝ⟯
  /-- Each cutoff $\chi^{(3)}_i$ takes values in $[0, 1]$. -/
  chi3_mem_Icc : ∀ i x, chi3 i x ∈ Set.Icc (0 : ℝ) 1
  /-- Each $\chi^{(3)}_i$ equals `1` on a neighborhood of $\mathrm{supp}(\chi^{(2)}_i)$. -/
  chi3_one_nhds : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (chi2 i)), chi3 i x = 1
  /-- Each $\chi^{(3)}_i$ has topological support contained in the unit-radius chart open set. -/
  tsupport_chi3_subset : ∀ i, tsupport (chi3 i) ⊆
    (extChartAt (𝓡∂ (n + 1)) (center i)).source ∩
      (extChartAt (𝓡∂ (n + 1)) (center i)) ⁻¹'
        (if isBdy i then halfCube (extChartAt (𝓡∂ (n + 1)) (center i) (center i)) (radius i)
         else openCube (extChartAt (𝓡∂ (n + 1)) (center i) (center i)) (radius i))
  /-- Outer smooth cutoff equal to `1` on the closure of the unit-radius box, supported in the
  double-radius box. -/
  chi4 : Fin card → C^∞⟮𝓡∂ (n + 1), X; ℝ⟯
  /-- Each outer cutoff $\chi^{(4)}_i$ takes values in $[0, 1]$. -/
  chi4_mem_Icc : ∀ i x, chi4 i x ∈ Set.Icc (0 : ℝ) 1
  /-- Each $\chi^{(4)}_i$ equals `1` on a neighborhood of $\overline{W_i}$. -/
  chi4_one_nhds : ∀ i, ∀ᶠ x in 𝓝ˢ (closure ((extChartAt (𝓡∂ (n + 1)) (center i)).source ∩
    (extChartAt (𝓡∂ (n + 1)) (center i)) ⁻¹'
      (if isBdy i then halfCube (extChartAt (𝓡∂ (n + 1)) (center i) (center i)) (radius i)
       else openCube (extChartAt (𝓡∂ (n + 1)) (center i) (center i)) (radius i)))), chi4 i x = 1
  /-- Each $\chi^{(4)}_i$ has topological support contained in the double-radius chart open set. -/
  tsupport_chi4_subset : ∀ i, tsupport (chi4 i) ⊆
    (extChartAt (𝓡∂ (n + 1)) (center i)).source ∩
      (extChartAt (𝓡∂ (n + 1)) (center i)) ⁻¹'
        (if isBdy i then halfCube (extChartAt (𝓡∂ (n + 1)) (center i) (center i)) (2 * radius i)
         else openCube (extChartAt (𝓡∂ (n + 1)) (center i) (center i)) (2 * radius i))
  /-- Positive smooth boundary defining factor $b_i > 0$ on the double-radius box satisfying
  $\rho(e_i^{-1}(z)) = z_0 b_i(z)$ on boundary charts. -/
  bFactor : Fin card → EuclideanSpace ℝ (Fin (n + 1)) → ℝ
  /-- Smoothness of `bFactor i` on the double-radius coordinate box. -/
  bFactor_contDiffOn : ∀ i, ContDiffOn ℝ ∞ (bFactor i)
    (if isBdy i then halfCube (extChartAt (𝓡∂ (n + 1)) (center i) (center i)) (2 * radius i)
     else openCube (extChartAt (𝓡∂ (n + 1)) (center i) (center i)) (2 * radius i))
  /-- Strict positivity of `bFactor i` on the double-radius coordinate box. -/
  bFactor_pos : ∀ i, ∀ z ∈
    (if isBdy i then halfCube (extChartAt (𝓡∂ (n + 1)) (center i) (center i)) (2 * radius i)
     else openCube (extChartAt (𝓡∂ (n + 1)) (center i) (center i)) (2 * radius i)),
    0 < bFactor i z
  /-- Factorization $\rho(e_i^{-1}(z)) = z_0 b_i(z)$ on boundary charts. -/
  rho_eq_coordZero_mul_bFactor : ∀ i, isBdy i = true →
    ∀ z ∈ halfCube (extChartAt (𝓡∂ (n + 1)) (center i) (center i)) (2 * radius i),
      ρ ((extChartAt (𝓡∂ (n + 1)) (center i)).symm z) = z 0 * bFactor i z

namespace AdaptedAtlas

variable {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (A : AdaptedAtlas ρ)

/-- The extended chart of atlas member `i`. -/
@[expose] def extChart (i : Fin A.card) : PartialEquiv X (EuclideanSpace ℝ (Fin (n + 1))) :=
  extChartAt (𝓡∂ (n + 1)) (A.center i)

/-- The unit-radius coordinate box of chart `i`. -/
@[expose] def box (i : Fin A.card) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  if A.isBdy i then halfCube (A.extChart i (A.center i)) (A.radius i)
  else openCube (A.extChart i (A.center i)) (A.radius i)

/-- The double-radius coordinate box of chart `i`. -/
@[expose] def bigBox (i : Fin A.card) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  if A.isBdy i then halfCube (A.extChart i (A.center i)) (2 * A.radius i)
  else openCube (A.extChart i (A.center i)) (2 * A.radius i)

/-- The chart open set $W_i \subseteq X$ corresponding to `box i`. -/
@[expose] def chartOpen (i : Fin A.card) : Set X :=
  (A.extChart i).source ∩ (A.extChart i) ⁻¹' A.box i

/-- The enlarged chart open set $\widetilde{W}_i \subseteq X$ corresponding to `bigBox i`. -/
@[expose] def bigChartOpen (i : Fin A.card) : Set X :=
  (A.extChart i).source ∩ (A.extChart i) ⁻¹' A.bigBox i

lemma extChart_def (i : Fin A.card) :
    A.extChart i = extChartAt (𝓡∂ (n + 1)) (A.center i) := rfl

/-- The source of `extChart i` coincides with the source of the chart at `center i`. -/
lemma extChart_source_eq (i : Fin A.card) :
    (A.extChart i).source = (chartAt (EuclideanHalfSpace (n + 1)) (A.center i)).source :=
  extChartAt_source (I := 𝓡∂ (n + 1)) (A.center i)

lemma box_def (i : Fin A.card) :
    A.box i = if A.isBdy i then halfCube (A.extChart i (A.center i)) (A.radius i)
      else openCube (A.extChart i (A.center i)) (A.radius i) := rfl

lemma bigBox_def (i : Fin A.card) :
    A.bigBox i = if A.isBdy i then halfCube (A.extChart i (A.center i)) (2 * A.radius i)
      else openCube (A.extChart i (A.center i)) (2 * A.radius i) := rfl

lemma chartOpen_def (i : Fin A.card) :
    A.chartOpen i = (A.extChart i).source ∩ (A.extChart i) ⁻¹' A.box i := rfl

lemma bigChartOpen_def (i : Fin A.card) :
    A.bigChartOpen i = (A.extChart i).source ∩ (A.extChart i) ⁻¹' A.bigBox i := rfl

/-- The unit-radius chart open sets `chartOpen i` cover $X$. -/
lemma exists_mem_chartOpen (x : X) : ∃ i : Fin A.card, x ∈ A.chartOpen i := by
  by_contra hnone
  push Not at hnone
  have h0 : ∑ i : Fin A.card, (A.chi i x) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hnot : x ∉ tsupport (A.chi i) := fun h ↦ hnone i (A.tsupport_chi_subset i h)
    rw [image_eq_zero_of_notMem_tsupport hnot, zero_pow two_ne_zero]
  linarith [A.sum_chi_sq x]

/-- Each chart center `center i` lies in its unit-radius chart open set `chartOpen i`. -/
lemma center_mem_chartOpen (i : Fin A.card) : A.center i ∈ A.chartOpen i := by
  refine ⟨by rw [A.extChart_def]; exact mem_extChartAt_source (A.center i), ?_⟩
  rw [mem_preimage, A.box_def]
  cases hbi : A.isBdy i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    intro a; exact ⟨by linarith [A.radius_pos i], by linarith [A.radius_pos i]⟩
  · simp only [↓reduceIte]
    have hc0 : (A.extChart i (A.center i)) 0 = 0 := A.center_zero_of_isBdy i hbi
    refine ⟨⟨by linarith [hc0], by linarith [hc0, A.radius_pos i]⟩, fun j ↦ ?_⟩
    exact ⟨by linarith [A.radius_pos i], by linarith [A.radius_pos i]⟩

/-- The unit-radius box `box i` is contained in the double-radius box `bigBox i`. -/
lemma box_subset_bigBox (i : Fin A.card) : A.box i ⊆ A.bigBox i := by
  unfold box bigBox
  have hle : A.radius i ≤ 2 * A.radius i := by linarith [A.radius_pos i]
  cases A.isBdy i
  · exact openCube_mono hle
  · exact halfCube_mono hle

/-- The unit-radius box `box i` lies inside the target of `extChart i`. -/
lemma box_subset_target (i : Fin A.card) : A.box i ⊆ (A.extChart i).target :=
  (A.box_subset_bigBox i).trans (A.bigBox_subset_target i)

/-- The unit-radius box `box i` has unique derivatives at every point. -/
lemma uniqueDiffOn_box (i : Fin A.card) : UniqueDiffOn ℝ (A.box i) := by
  unfold box
  cases A.isBdy i
  · exact uniqueDiffOn_openCube _ _
  · exact uniqueDiffOn_halfCube (A.radius_pos i)

/-- The double-radius box `bigBox i` has unique derivatives at every point. -/
lemma uniqueDiffOn_bigBox (i : Fin A.card) : UniqueDiffOn ℝ (A.bigBox i) := by
  unfold bigBox
  cases A.isBdy i
  · exact uniqueDiffOn_openCube _ _
  · exact uniqueDiffOn_halfCube (by linarith [A.radius_pos i])

/-- Each unit-radius chart set `chartOpen i` is open in $X$. -/
lemma isOpen_chartOpen (i : Fin A.card) : IsOpen (A.chartOpen i) := by
  let e := chartAt (EuclideanHalfSpace (n + 1)) (A.center i)
  have heq : A.chartOpen i =
      e.source ∩ e ⁻¹' ((Subtype.val : EuclideanHalfSpace (n + 1) →
        EuclideanSpace ℝ (Fin (n + 1))) ⁻¹' A.box i) := by
    ext x
    simp [chartOpen, extChart, extChartAt, modelWithCornersEuclideanHalfSpace_toFun, e]
  rw [heq]
  exact e.continuousOn.isOpen_inter_preimage e.open_source (by
    unfold box; cases A.isBdy i
    · exact isOpen_preimage_openCube _ _
    · exact isOpen_preimage_halfCube _ _)

/-- Each double-radius chart set `bigChartOpen i` is open in $X$. -/
lemma isOpen_bigChartOpen (i : Fin A.card) : IsOpen (A.bigChartOpen i) := by
  let e := chartAt (EuclideanHalfSpace (n + 1)) (A.center i)
  have heq : A.bigChartOpen i =
      e.source ∩ e ⁻¹' ((Subtype.val : EuclideanHalfSpace (n + 1) →
        EuclideanSpace ℝ (Fin (n + 1))) ⁻¹' A.bigBox i) := by
    ext x
    simp [bigChartOpen, extChart, extChartAt, modelWithCornersEuclideanHalfSpace_toFun, e]
  rw [heq]
  exact e.continuousOn.isOpen_inter_preimage e.open_source (by
    unfold bigBox; cases A.isBdy i
    · exact isOpen_preimage_openCube _ _
    · exact isOpen_preimage_halfCube _ _)

/-- The unit-radius chart open set `chartOpen i` is contained in `bigChartOpen i`. -/
lemma chartOpen_subset_bigChartOpen (i : Fin A.card) : A.chartOpen i ⊆ A.bigChartOpen i :=
  fun _ hx ↦ ⟨hx.1, A.box_subset_bigBox i hx.2⟩

/-- The unit-radius chart open set `chartOpen i` is contained in `(extChart i).source`. -/
lemma chartOpen_subset_source (i : Fin A.card) : A.chartOpen i ⊆ (A.extChart i).source :=
  inter_subset_left

/-- The double-radius chart open set `bigChartOpen i` is contained in `(extChart i).source`. -/
lemma bigChartOpen_subset_source (i : Fin A.card) : A.bigChartOpen i ⊆ (A.extChart i).source :=
  inter_subset_left

/-- On a Hausdorff manifold, the closure of `chartOpen i` is contained in `bigChartOpen i`. -/
lemma closure_chartOpen_subset_bigChartOpen [T2Space X] (i : Fin A.card) :
    closure (A.chartOpen i) ⊆ A.bigChartOpen i := by
  have hsub : closure (A.box i) ⊆ A.bigBox i := by
    unfold box bigBox
    have hlt : A.radius i < 2 * A.radius i := by linarith [A.radius_pos i]
    cases A.isBdy i
    · exact closure_openCube_subset hlt
    · exact closure_halfCube_subset hlt
  have hK : IsCompact ((A.extChart i).symm '' closure (A.box i)) := by
    have hcb : IsCompact (closure (A.box i)) := by
      unfold box
      cases hbi : A.isBdy i
      · refine (isCompact_closedBall (A.extChart i (A.center i))
            ((n + 1 : ℝ) * (2 * A.radius i))).of_isClosed_subset isClosed_closure ?_
        refine closure_minimal (fun z hz ↦ ?_) Metric.isClosed_closedBall
        rw [Metric.mem_closedBall, dist_eq_norm]
        calc ‖z - A.extChart i (A.center i)‖
            ≤ ∑ a : Fin (n + 1), ‖(z - A.extChart i (A.center i)) a‖ :=
              euclideanSpace_norm_le_sum _
          _ ≤ ∑ _a : Fin (n + 1), (2 * A.radius i) := by
              refine Finset.sum_le_sum fun a _ ↦ ?_
              rw [PiLp.sub_apply, Real.norm_eq_abs, abs_le]
              constructor <;> linarith [(hz a).1, (hz a).2, A.radius_pos i]
          _ = (n + 1 : ℝ) * (2 * A.radius i) := by simp
      · refine (isCompact_closedBall (A.extChart i (A.center i))
            ((n + 1 : ℝ) * (2 * A.radius i))).of_isClosed_subset isClosed_closure ?_
        refine closure_minimal (fun z hz ↦ ?_) Metric.isClosed_closedBall
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hc0 : (A.extChart i (A.center i)) 0 = 0 := A.center_zero_of_isBdy i hbi
        calc ‖z - A.extChart i (A.center i)‖
            ≤ ∑ a : Fin (n + 1), ‖(z - A.extChart i (A.center i)) a‖ :=
              euclideanSpace_norm_le_sum _
          _ ≤ ∑ _a : Fin (n + 1), (2 * A.radius i) := by
              refine Finset.sum_le_sum fun a _ ↦ ?_
              rw [PiLp.sub_apply, Real.norm_eq_abs, abs_le]
              refine Fin.cases ?_ (fun j ↦ ?_) a
              · rw [hc0, sub_zero]; constructor <;> linarith [hz.1.1, hz.1.2, A.radius_pos i]
              · constructor <;> linarith [(hz.2 j).1, (hz.2 j).2, A.radius_pos i]
          _ = (n + 1 : ℝ) * (2 * A.radius i) := by simp
    exact hcb.image_of_continuousOn
      ((continuousOn_extChartAt_symm (A.center i)).mono (hsub.trans (A.bigBox_subset_target i)))
  have hsub_img : A.chartOpen i ⊆ (A.extChart i).symm '' closure (A.box i) := by
    intro x hx
    exact ⟨A.extChart i x, subset_closure hx.2, (A.extChart i).left_inv hx.1⟩
  refine (closure_minimal hsub_img hK.isClosed).trans ?_
  rintro x ⟨z, hz, rfl⟩
  have hzt : z ∈ (A.extChart i).target := A.bigBox_subset_target i (hsub hz)
  refine ⟨(A.extChart i).map_target hzt, ?_⟩
  rw [mem_preimage, (A.extChart i).right_inv hzt]
  exact hsub hz

/-- The inverse extended chart maps `box i` into `chartOpen i`. -/
lemma mem_chartOpen_symm {i : Fin A.card} {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i) :
    (A.extChart i).symm z ∈ A.chartOpen i := by
  have hzt : z ∈ (A.extChart i).target := A.box_subset_target i hz
  refine ⟨(A.extChart i).map_target hzt, ?_⟩
  rwa [mem_preimage, (A.extChart i).right_inv hzt]

/-- The inverse extended chart maps `bigBox i` into `bigChartOpen i`. -/
lemma mem_bigChartOpen_symm {i : Fin A.card} {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ A.bigBox i) : (A.extChart i).symm z ∈ A.bigChartOpen i := by
  have hzt : z ∈ (A.extChart i).target := A.bigBox_subset_target i hz
  refine ⟨(A.extChart i).map_target hzt, ?_⟩
  rwa [mem_preimage, (A.extChart i).right_inv hzt]

/-- On an interior chart, the zeroth extended-chart coordinate is strictly positive on
`bigChartOpen i`. -/
lemma extChart_zero_pos_of_not_isBdy {i : Fin A.card} (hi : A.isBdy i = false)
    {x : X} (hx : x ∈ A.bigChartOpen i) : 0 < (A.extChart i x) 0 := by
  have hmem : A.extChart i x ∈ openCube (A.extChart i (A.center i)) (2 * A.radius i) := by
    simpa [bigChartOpen, bigBox, hi] using hx.2
  have hlt : 2 * A.radius i < (A.extChart i (A.center i)) 0 := by
    rw [A.extChart_def]; exact A.two_radius_lt_of_not_isBdy i hi
  linarith [(hmem 0).1]

/-- Every point of `bigChartOpen i` in an interior chart is an interior point of $X$. -/
lemma isInteriorPoint_of_not_isBdy
    {i : Fin A.card} (hi : A.isBdy i = false)
    {x : X} (hx : x ∈ A.bigChartOpen i) : (𝓡∂ (n + 1)).IsInteriorPoint x := by
  rw [TauCeti.ModelWithCorners.isInteriorPoint_euclideanHalfSpace_iff
    (e := chartAt (EuclideanHalfSpace (n + 1)) (A.center i))
    (by simpa [extChart, extChartAt_source] using hx.1)]
  exact A.extChart_zero_pos_of_not_isBdy hi hx

/-- Interior points are dense in every unit-radius chart open set `chartOpen i`. -/
lemma chartOpen_subset_closure_interior (i : Fin A.card) :
    A.chartOpen i ⊆ closure (A.chartOpen i ∩ {x : X | (𝓡∂ (n + 1)).IsInteriorPoint x}) := by
  intro x hx
  have hmem_cl : A.extChart i x ∈ closure (interior (A.box i)) := by
    unfold box
    cases hbi : A.isBdy i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [(isOpen_openCube _ _).interior_eq]
      exact subset_closure (by simpa [chartOpen, box, hbi] using hx.2)
    · simp only [↓reduceIte]
      exact halfCube_subset_closure_interior (A.radius_pos i)
        (by simpa [chartOpen, box, hbi] using hx.2)
  have himg : (A.extChart i).symm '' interior (A.box i) ⊆
      A.chartOpen i ∩ {y : X | (𝓡∂ (n + 1)).IsInteriorPoint y} := by
    rintro y ⟨z, hz, rfl⟩
    have hzm : z ∈ A.box i := interior_subset hz
    have hyw : (A.extChart i).symm z ∈ A.chartOpen i := A.mem_chartOpen_symm hzm
    refine ⟨hyw, ?_⟩
    change (𝓡∂ (n + 1)).IsInteriorPoint ((A.extChart i).symm z)
    rw [TauCeti.ModelWithCorners.isInteriorPoint_euclideanHalfSpace_iff
      (e := chartAt (EuclideanHalfSpace (n + 1)) (A.center i))
      (by simpa [extChart, extChartAt_source] using hyw.1)]
    have hrz : A.extChart i ((A.extChart i).symm z) = z :=
      (A.extChart i).right_inv (A.box_subset_target i hzm)
    change 0 < (A.extChart i ((A.extChart i).symm z)) 0
    rw [hrz]
    cases hbi : A.isBdy i
    · exact A.extChart_zero_pos_of_not_isBdy hbi (A.chartOpen_subset_bigChartOpen i hyw) |>.trans_eq
        (congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v 0) hrz)
    · simp only [box, hbi, ↓reduceIte, interior_halfCube_eq] at hz
      exact hz.1.1
  have hx_eq : x = (A.extChart i).symm (A.extChart i x) := ((A.extChart i).left_inv hx.1).symm
  rw [hx_eq]
  have hcl_img : (A.extChart i).symm (A.extChart i x) ∈
      closure ((A.extChart i).symm '' interior (A.box i)) := by
    have hcontAt : ContinuousAt (A.extChart i).symm (A.extChart i x) :=
      continuousAt_extChartAt_symm' hx.1
    rw [mem_closure_iff_nhds] at hmem_cl ⊢
    intro t ht
    obtain ⟨w, hw1, hw2⟩ := hmem_cl ((A.extChart i).symm ⁻¹' t) (hcontAt.preimage_mem_nhds ht)
    exact ⟨(A.extChart i).symm w, hw1, ⟨w, hw2, rfl⟩⟩
  exact closure_mono himg hcl_img

/-- Interior points are dense in every open subset $U \subseteq X$. -/
lemma dense_inter_isInteriorPoint (A : AdaptedAtlas ρ)
    {U : Set X} (hU : IsOpen U) :
    U ⊆ closure (U ∩ {x : X | (𝓡∂ (n + 1)).IsInteriorPoint x}) := by
  intro x hx
  obtain ⟨i, hi⟩ := A.exists_mem_chartOpen x
  have hcl := A.chartOpen_subset_closure_interior i hi
  rw [mem_closure_iff_nhds] at hcl ⊢
  intro t ht
  obtain ⟨y, hy1, hy2⟩ := hcl (t ∩ U) (Filter.inter_mem ht (hU.mem_nhds hx))
  exact ⟨y, hy1.1, ⟨hy1.2, hy2.2⟩⟩

/-- Global smooth coordinate function agreeing with `(extChart i x) a` on `chartOpen i`. -/
def coordFun [IsManifold (𝓡∂ (n + 1)) ∞ X] (i : Fin A.card) (a : Fin (n + 1)) :
    C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ :=
  ⟨(A.extChart i).source.indicator (fun x ↦ A.chi4 i x * (A.extChart i x) a), by
    refine contMDiff_of_tsupport fun x hx ↦ ?_
    have hx4 : x ∈ tsupport (A.chi4 i) := by
      refine closure_minimal (fun y hy ↦ ?_) (isClosed_tsupport (A.chi4 i)) hx
      by_cases hys : y ∈ (A.extChart i).source
      · have hyne : A.chi4 i y ≠ 0 := by
          intro h0
          apply hy
          simp [Set.indicator_of_mem hys, h0]
        exact subset_tsupport _ hyne
      · exact absurd (by simp [Set.indicator_of_notMem hys]) hy
    have hxs : x ∈ (A.extChart i).source := (A.tsupport_chi4_subset i hx4).1
    refine ContMDiffAt.congr_of_eventuallyEq
      (f := fun y ↦ A.chi4 i y * (A.extChart i y) a) ?_
      (Filter.eventually_of_mem ((isOpen_extChartAt_source (A.center i)).mem_nhds hxs)
        fun y hy ↦ Set.indicator_of_mem hy _)
    have hproj : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, ℝ) ∞
        (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z a) (A.extChart i x) :=
      ((EuclideanSpace.proj a : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).contDiff).contMDiff
        |>.contMDiffAt
    have hcoord : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (A.extChart i y) a) x :=
      hproj.comp x (contMDiffAt_extChartAt' (by simpa [extChart, extChartAt_source] using hxs))
    exact (A.chi4 i).contMDiff.contMDiffAt.mul hcoord⟩

/-- On `chartOpen i`, the global coordinate function `coordFun i a` equals `(extChart i x) a`. -/
lemma coordFun_apply_of_mem [IsManifold (𝓡∂ (n + 1)) ∞ X] {i : Fin A.card} {a : Fin (n + 1)}
    {x : X} (hx : x ∈ A.chartOpen i) :
    A.coordFun i a x = (A.extChart i x) a := by
  have h1 : A.chi4 i x = 1 := (A.chi4_one_nhds i).self_of_nhdsSet _ (subset_closure hx)
  change (A.extChart i).source.indicator (fun y ↦ A.chi4 i y * (A.extChart i y) a) x = _
  rw [Set.indicator_of_mem hx.1, h1, one_mul]

/-- Globally smooth strictly positive function agreeing with `bFactor i ∘ extChart i` on
`chartOpen i`. -/
def bGlobal [IsManifold (𝓡∂ (n + 1)) ∞ X] (i : Fin A.card) : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ :=
  ⟨fun x ↦ 1 + (A.bigChartOpen i).indicator
      (fun y ↦ A.chi4 i y * (A.bFactor i (A.extChart i y) - 1)) x, by
    intro x
    by_cases hx : x ∈ A.bigChartOpen i
    · refine ContMDiffAt.congr_of_eventuallyEq
        (f := fun y ↦ 1 + A.chi4 i y * (A.bFactor i (A.extChart i y) - 1)) ?_
        (Filter.eventually_of_mem ((A.isOpen_bigChartOpen i).mem_nhds hx)
          fun y hy ↦ by dsimp only; rw [Set.indicator_of_mem hy])
      have hb_cd : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞
          (fun y ↦ A.bFactor i (A.extChart i y)) x := by
        have h1 : ContMDiffWithinAt (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
            (A.extChart i) (A.bigChartOpen i) x :=
          (contMDiffAt_extChartAt'
            (by simpa [extChart, extChartAt_source] using hx.1)).contMDiffWithinAt
        have h2 : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, ℝ) ∞
            (A.bFactor i) (A.bigBox i) (A.extChart i x) :=
          (A.bFactor_contDiffOn i).contMDiffOn _ hx.2
        have hcomp := h2.comp x h1 fun y hy ↦ hy.2
        exact hcomp.contMDiffAt ((A.isOpen_bigChartOpen i).mem_nhds hx)
      exact contMDiffAt_const.add
        ((A.chi4 i).contMDiff.contMDiffAt.mul (hb_cd.sub contMDiffAt_const))
    · have hx4 : x ∉ tsupport (A.chi4 i) := fun h ↦ hx (A.tsupport_chi4_subset i h)
      refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport (A.chi4 i)).isOpen_compl.mem_nhds hx4] with y hy
      have h0 : A.chi4 i y = 0 := image_eq_zero_of_notMem_tsupport hy
      by_cases hyb : y ∈ A.bigChartOpen i
      · rw [Set.indicator_of_mem hyb, h0, zero_mul, add_zero]
      · rw [Set.indicator_of_notMem hyb, add_zero]⟩

/-- The global boundary defining factor `bGlobal i` is strictly positive everywhere on $X$. -/
lemma bGlobal_pos [IsManifold (𝓡∂ (n + 1)) ∞ X] (i : Fin A.card) (x : X) : 0 < A.bGlobal i x := by
  change 0 < 1 + (A.bigChartOpen i).indicator
    (fun y ↦ A.chi4 i y * (A.bFactor i (A.extChart i y) - 1)) x
  by_cases hx : x ∈ A.bigChartOpen i
  · rw [Set.indicator_of_mem hx]
    have h01 := A.chi4_mem_Icc i x
    have hb := A.bFactor_pos i (A.extChart i x) hx.2
    by_cases h1 : A.chi4 i x = 1
    · rw [h1]; linarith
    · have hlt : A.chi4 i x < 1 := lt_of_le_of_ne h01.2 h1
      nlinarith [mul_nonneg h01.1 hb.le]
  · rw [Set.indicator_of_notMem hx, add_zero]
    exact zero_lt_one

/-- On `chartOpen i`, `bGlobal i` agrees with `bFactor i ∘ extChart i`. -/
lemma bGlobal_apply_of_mem [IsManifold (𝓡∂ (n + 1)) ∞ X] {i : Fin A.card} {x : X}
    (hx : x ∈ A.chartOpen i) :
    A.bGlobal i x = A.bFactor i (A.extChart i x) := by
  have h1 : A.chi4 i x = 1 := (A.chi4_one_nhds i).self_of_nhdsSet _ (subset_closure hx)
  change 1 + (A.bigChartOpen i).indicator
    (fun y ↦ A.chi4 i y * (A.bFactor i (A.extChart i y) - 1)) x = _
  rw [Set.indicator_of_mem (A.chartOpen_subset_bigChartOpen i hx), h1]
  ring

/-- On a boundary chart `chartOpen i`, $\rho(x) = x_0 \cdot b_i(x)$ in terms of `coordFun` and
`bGlobal`. -/
lemma rho_eq_coordFun_mul_bGlobal [IsManifold (𝓡∂ (n + 1)) ∞ X] {i : Fin A.card}
    (hi : A.isBdy i = true) {x : X} (hx : x ∈ A.chartOpen i) :
    ρ x = A.coordFun i 0 x * A.bGlobal i x := by
  rw [A.coordFun_apply_of_mem hx, A.bGlobal_apply_of_mem hx]
  have hmem : A.extChart i x ∈ halfCube (A.extChart i (A.center i)) (2 * A.radius i) := by
    simpa [bigBox, hi] using A.box_subset_bigBox i hx.2
  have h := A.rho_eq_coordZero_mul_bFactor i hi (A.extChart i x)
    (by rwa [← A.extChart_def i])
  rw [← A.extChart_def i, (A.extChart i).left_inv hx.1] at h
  exact h

/-- Positive smooth boundary coordinate ratio $a_{ij}(x) = b_j(x) / b_i(x)$ on $X$. -/
def bRatio [IsManifold (𝓡∂ (n + 1)) ∞ X] (i j : Fin A.card) : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ :=
  ⟨fun x ↦ A.bGlobal j x * (A.bGlobal i x)⁻¹,
    (A.bGlobal j).contMDiff.mul ((A.bGlobal i).contMDiff.inv₀ fun x ↦ (A.bGlobal_pos i x).ne')⟩

/-- The boundary coordinate ratio `bRatio i j` is strictly positive everywhere on $X$. -/
lemma bRatio_pos [IsManifold (𝓡∂ (n + 1)) ∞ X] (i j : Fin A.card) (x : X) : 0 < A.bRatio i j x :=
  mul_pos (A.bGlobal_pos j x) (inv_pos.mpr (A.bGlobal_pos i x))

/-- On the overlap of two boundary charts, the zeroth coordinates satisfy
$(e_i(x))_0 = a_{ij}(x) (e_j(x))_0$. -/
lemma extChart_zero_eq_bRatio_mul [IsManifold (𝓡∂ (n + 1)) ∞ X] {i j : Fin A.card}
    (hi : A.isBdy i = true) (hj : A.isBdy j = true) {x : X}
    (hxi : x ∈ A.chartOpen i) (hxj : x ∈ A.chartOpen j) :
    (A.extChart i x) 0 = A.bRatio i j x * (A.extChart j x) 0 := by
  have h1 := A.rho_eq_coordFun_mul_bGlobal hi hxi
  have h2 := A.rho_eq_coordFun_mul_bGlobal hj hxj
  rw [A.coordFun_apply_of_mem hxi] at h1
  rw [A.coordFun_apply_of_mem hxj] at h2
  have hbi : A.bGlobal i x ≠ 0 := (A.bGlobal_pos i x).ne'
  change (A.extChart i x) 0 = (A.bGlobal j x * (A.bGlobal i x)⁻¹) * (A.extChart j x) 0
  field_simp [hbi]
  linarith

/-- Every unit-radius coordinate box `box i` lies in the range of `𝓡∂ (n + 1)`. -/
lemma box_subset_range (i : Fin A.card) : A.box i ⊆ Set.range (𝓡∂ (n + 1)) := by
  unfold box
  cases hbi : A.isBdy i
  · have hlt : 2 * A.radius i < (A.extChart i (A.center i)) 0 := by
      rw [A.extChart_def]; exact A.two_radius_lt_of_not_isBdy i hbi
    exact openCube_subset_range (by linarith [A.radius_pos i])
  · exact halfCube_subset_range _ _

/-- An interior point in `chartOpen i` has strictly positive zeroth extended-chart coordinate. -/
lemma extChart_zero_pos_of_isInteriorPoint {i : Fin A.card} {x : X}
    (hx : x ∈ A.chartOpen i) (hint : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    0 < (A.extChart i x) 0 := by
  rw [TauCeti.ModelWithCorners.isInteriorPoint_euclideanHalfSpace_iff
    (e := chartAt (EuclideanHalfSpace (n + 1)) (A.center i))
    (by simpa [extChart, extChartAt_source] using hx.1)] at hint
  exact hint

/-- For an interior point $x \in W_i$, `box i` is a neighborhood of `extChart i x` in
$\mathbb{R}^{n+1}$. -/
lemma box_mem_nhds_of_isInteriorPoint {i : Fin A.card} {x : X}
    (hx : x ∈ A.chartOpen i) (hint : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    A.box i ∈ 𝓝 (A.extChart i x) := by
  refine mem_interior_iff_mem_nhds.mp ?_
  cases hbi : A.isBdy i
  · simp only [box, hbi, Bool.false_eq_true, ↓reduceIte, (isOpen_openCube _ _).interior_eq]
    simpa [chartOpen, box, hbi] using hx.2
  · simp only [box, hbi, ↓reduceIte, interior_halfCube_eq]
    have hx0 := A.extChart_zero_pos_of_isInteriorPoint hx hint
    have hmem : A.extChart i x ∈ halfCube (A.extChart i (A.center i)) (A.radius i) := by
      simpa [chartOpen, box, hbi] using hx.2
    exact ⟨⟨hx0, hmem.1.2⟩, hmem.2⟩

end AdaptedAtlas

/-- Helper: on a boundary chart, `divCoordZero (halfCube c (2δ)) (ρ ∘ ext.symm)` is strictly
positive everywhere on the half-cube. -/
private lemma divCoordZero_rho_pos [IsManifold (𝓡∂ (n + 1)) ∞ X] {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}
    (hρ : IsSmoothBoundaryDefFun ρ) {x₀ : X} {δ : ℝ} (hδ : 0 < δ)
    (hsub : halfCube (extChartAt (𝓡∂ (n + 1)) x₀ x₀) δ ⊆
      (extChartAt (𝓡∂ (n + 1)) x₀).target) :
    ∀ z ∈ halfCube (extChartAt (𝓡∂ (n + 1)) x₀ x₀) δ,
      0 < divCoordZero (halfCube (extChartAt (𝓡∂ (n + 1)) x₀ x₀) δ)
        (fun w ↦ ρ ((extChartAt (𝓡∂ (n + 1)) x₀).symm w)) z := by
  set ext := extChartAt (𝓡∂ (n + 1)) x₀
  set s := halfCube (ext x₀) δ
  let f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun w ↦ ρ (ext.symm w)
  have hf_cd : ContDiffOn ℝ ∞ f s := by
    have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓡∂ (n + 1)) ∞ ext.symm s :=
      (contMDiffOn_extChartAt_symm x₀).mono hsub
    exact (ρ.contMDiff.comp_contMDiffOn h1).contDiffOn
  have hf0 : ∀ w ∈ s, w 0 = 0 → f w = 0 := fun w hw hw0 ↦ by
    have hwt : w ∈ ext.target := hsub hw
    have hws : ext.symm w ∈ (chartAt (EuclideanHalfSpace (n + 1)) x₀).source := by
      simpa [ext, extChartAt_source] using ext.map_target hwt
    have hb : ext.symm w ∈ (𝓡∂ (n + 1)).boundary X := by
      rw [TauCeti.ModelWithCorners.mem_boundary_euclideanHalfSpace_iff hws]
      have hrw := ext.right_inv hwt
      simpa [ext, extChartAt, OpenPartialHomeomorph.extend_coe,
        modelWithCornersEuclideanHalfSpace_toFun] using (congrArg (fun v ↦ v 0) hrw).trans hw0
    exact (hρ.eq_zero_iff _).mpr hb
  intro z hz
  by_cases hz0 : z 0 = 0
  · rw [divCoordZero_at_zero s f hz0]
    have hzt : z ∈ ext.target := hsub hz
    have hzs : ext.symm z ∈ (chartAt (EuclideanHalfSpace (n + 1)) x₀).source := by
      simpa [ext, extChartAt_source] using ext.map_target hzt
    have hfd_at : HasFDerivWithinAt f (fderivWithin ℝ f s z) s z :=
      (hf_cd.differentiableOn (by simp) z hz).hasFDerivWithinAt
    have hnonneg : 0 ≤ fderivWithin ℝ f s z (e0 n) := by
      have hdir : HasDerivWithinAt (fun t : ℝ ↦ f (z + t • e0 n))
          (fderivWithin ℝ f s z (e0 n)) (Set.Ico 0 δ) 0 := by
        have hlin : HasDerivWithinAt (fun t : ℝ ↦ z + t • e0 n) (e0 n) (Set.Ico 0 δ) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e0 n)).const_add z |>.hasDerivWithinAt
        have hmaps : MapsTo (fun t : ℝ ↦ z + t • e0 n) (Set.Ico 0 δ) s := fun t ht ↦ by
          refine ⟨⟨by simp [hz0, ht.1], by simp [hz0, ht.2]⟩, fun j ↦ by simpa using hz.2 j⟩
        have hfd0 : HasFDerivWithinAt f (fderivWithin ℝ f s z) s (z + (0 : ℝ) • e0 n) := by
          simpa using hfd_at
        simpa [Function.comp_def] using hfd0.comp_hasDerivWithinAt 0 hlin hmaps
      have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Ico 0 δ \ {0}] (0 : ℝ) :=
        nhdsWithin_le_iff.mpr <| mem_nhdsWithin.mpr
          ⟨Set.Iio δ, isOpen_Iio, hδ, fun t ⟨ht1, ht2⟩ ↦ ⟨⟨ht2.le, ht1⟩, ht2.ne'⟩⟩
      have htend := (hasDerivWithinAt_iff_tendsto_slope.mp hdir).mono_left hmono
      exact ge_of_tendsto htend (eventually_nhdsWithin_iff.mpr
        (Filter.eventually_of_mem (Iio_mem_nhds hδ) fun t ht hpos ↦ by
          rw [slope_def_field, sub_zero,
            show f (z + (0 : ℝ) • e0 n) = 0 by simpa using hf0 z hz hz0, sub_zero]
          exact div_nonneg (hρ.nonneg _) hpos.le))
    have hsucc_zero : ∀ j : Fin n,
        fderivWithin ℝ f s z (EuclideanSpace.single j.succ (1 : ℝ)) = 0 := by
      intro j
      let ej : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single j.succ (1 : ℝ)
      let ε := min (z j.succ - (ext x₀ j.succ - δ)) ((ext x₀ j.succ + δ) - z j.succ)
      have hε : 0 < ε := lt_min (by linarith [(hz.2 j).1]) (by linarith [(hz.2 j).2])
      have hmaps : MapsTo (fun t : ℝ ↦ z + t • ej) (Set.Ioo (-ε) ε) s := by
        intro t ht
        refine ⟨⟨by simp [ej, hz0], by simp [ej, hz0, hδ]⟩, fun k ↦ ?_⟩
        by_cases hkj : k = j
        · subst hkj
          have h1 : -ε < t := ht.1
          have h2 : t < ε := ht.2
          have h3 : ε ≤ z k.succ - (ext x₀ k.succ - δ) := min_le_left _ _
          have h4 : ε ≤ (ext x₀ k.succ + δ) - z k.succ := min_le_right _ _
          have hej : (z + t • ej) k.succ = z k.succ + t := by simp [ej]
          rw [hej]
          constructor <;> linarith
        · have hne : k.succ ≠ j.succ := fun h ↦ hkj (Fin.succ_inj.mp h)
          have hej : (z + t • ej) k.succ = z k.succ := by simp [ej, hne]
          rw [hej]
          exact hz.2 k
      have hdir : HasDerivAt (fun t : ℝ ↦ f (z + t • ej)) (fderivWithin ℝ f s z ej) 0 := by
        have hlin : HasDerivWithinAt (fun t : ℝ ↦ z + t • ej) ej (Set.Ioo (-ε) ε) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ej).const_add z |>.hasDerivWithinAt
        have hfd0 : HasFDerivWithinAt f (fderivWithin ℝ f s z) s (z + (0 : ℝ) • ej) := by
          simpa using hfd_at
        have hd := hfd0.comp_hasDerivWithinAt 0 hlin hmaps
        exact hd.hasDerivAt (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε)
      have hconst : (fun t : ℝ ↦ f (z + t • ej)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with t ht
        exact hf0 (z + t • ej) (hmaps ht) (by simp [ej, hz0])
      exact hdir.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hconst)
    have hne : fderivWithin ℝ f s z ≠ 0 := by
      intro hzero
      have hbd : (𝓡∂ (n + 1)).IsBoundaryPoint (ext.symm z) :=
        (hρ.eq_zero_iff _).mp (hf0 z hz hz0)
      have hmne := hρ.mfderiv_ne_zero hbd
      let U : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
        {w | w 0 < δ ∧ ∀ j : Fin n, w j.succ ∈ Set.Ioo (ext x₀ j.succ - δ) (ext x₀ j.succ + δ)}
      have hU_open : IsOpen U := by
        have heq' : U =
            ((fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦ w 0) ⁻¹' Set.Iio δ) ∩
            (⋂ j : Fin n, (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦ w j.succ) ⁻¹'
              Set.Ioo (ext x₀ j.succ - δ) (ext x₀ j.succ + δ)) := by
          ext w; simp [U]
        rw [heq']
        exact (isOpen_Iio.preimage (EuclideanSpace.proj (0 : Fin (n + 1))).continuous).inter
          (isOpen_iInter_of_finite fun j ↦
            isOpen_Ioo.preimage (EuclideanSpace.proj j.succ).continuous)
      have hzU : z ∈ U := ⟨hz.1.2, hz.2⟩
      have hnhds_s : s ∈ 𝓝[Set.range (𝓡∂ (n + 1))] z := by
        rw [mem_nhdsWithin]
        refine ⟨U, hU_open, hzU, fun w hw ↦ ?_⟩
        have hw0 : 0 ≤ w 0 := by
          have h := hw.2
          rwa [range_modelWithCornersEuclideanHalfSpace] at h
        exact ⟨⟨hw0, hw.1.1⟩, hw.1.2⟩
      have h2 : HasFDerivWithinAt f (0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
          (Set.range (𝓡∂ (n + 1))) z := by
        rw [← hzero]
        exact hfd_at.mono_of_mem_nhdsWithin hnhds_s
      have hmf0 : mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ρ (ext.symm z) = 0 := by
        have h1 := (hasMFDerivAt_extChartAt (I := 𝓡∂ (n + 1)) hzs).hasMFDerivWithinAt
          (s := ext.source)
        have h2m : HasMFDerivWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, ℝ) f
            (Set.range (𝓡∂ (n + 1))) (ext (ext.symm z))
            (0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (ext (ext.symm z)) →L[ℝ]
              TangentSpace 𝓘(ℝ, ℝ) (f (ext (ext.symm z)))) := by
          rw [ext.right_inv hzt]
          exact h2.hasMFDerivWithinAt
        have hcomp := HasMFDerivWithinAt.comp (ext.symm z) h2m h1
          (fun y hy ↦ extChartAt_target_subset_range x₀ (ext.map_source hy))
        have hcompAt := hcomp.hasMFDerivAt
          ((isOpen_extChartAt_source x₀).mem_nhds (ext.map_target hzt))
        have hρ_at : HasMFDerivAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ρ (ext.symm z) _ :=
          hcompAt.congr_of_eventuallyEq (by
            filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds (ext.map_target hzt)] with y hy
            simp [f, ext.left_inv hy])
        rw [hρ_at.mfderiv]
        ext v
        exact (tangentSpaceCast 𝓘(ℝ, ℝ) ((f ∘ ext) (ext.symm z)) (ρ (ext.symm z))).map_zero
      exact hmne hmf0
    have he0_ne : fderivWithin ℝ f s z (e0 n) ≠ 0 := by
      intro h0
      apply hne
      ext v
      have hv : v = v 0 • e0 n + ∑ j : Fin n, v j.succ • EuclideanSpace.single j.succ (1 : ℝ) := by
        ext a
        refine Fin.cases ?_ (fun j ↦ ?_) a
        · simp [e0]
        · simp only [PiLp.add_apply, PiLp.smul_apply, e0_apply_succ, smul_eq_mul, mul_zero,
            zero_add, WithLp.ofLp_sum, Finset.sum_apply]
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hne
            have hne' : j.succ ≠ k.succ := fun h ↦ hne (Fin.succ_inj.mp h).symm
            simp [hne']
          · simp
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_sum, h0, smul_zero, zero_add]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_smul, hsucc_zero j, smul_zero]
    exact lt_of_le_of_ne hnonneg (Ne.symm he0_ne)
  · have hz0_pos : 0 < z 0 := lt_of_le_of_ne hz.1.1 (Ne.symm hz0)
    have hfac := coordZero_smul_divCoordZero_eq hδ hf_cd hf0 hz
    have hzt : z ∈ ext.target := hsub hz
    have hint : (𝓡∂ (n + 1)).IsInteriorPoint (ext.symm z) := by
      rw [TauCeti.ModelWithCorners.isInteriorPoint_euclideanHalfSpace_iff
        (e := chartAt (EuclideanHalfSpace (n + 1)) x₀)
        (by simpa [ext, extChartAt_source] using ext.map_target hzt)]
      change 0 < (ext (ext.symm z)) 0
      rwa [ext.right_inv hzt]
    have hfpos : 0 < f z := (hρ.pos_iff_isInteriorPoint _).mpr hint
    rw [smul_eq_mul] at hfac
    nlinarith

/-- Existence of an adapted finite box-chart atlas on any nonempty compact manifold with
boundary. -/
theorem exists_adaptedAtlas [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    [IsManifold (𝓡∂ (n + 1)) ∞ X] [Nonempty X] (ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hρ : IsSmoothBoundaryDefFun ρ) : Nonempty (AdaptedAtlas ρ) := by
  -- For each point `x : X`, construct an adapted half-cube or open-cube neighborhood.
  have hloc : ∀ x : X, ∃ (bdy : Bool) (δ : ℝ), 0 < δ ∧
      (bdy = true → (extChartAt (𝓡∂ (n + 1)) x x) 0 = 0) ∧
      (bdy = false → 2 * δ < (extChartAt (𝓡∂ (n + 1)) x x) 0) ∧
      (if bdy then halfCube (extChartAt (𝓡∂ (n + 1)) x x) (2 * δ)
       else openCube (extChartAt (𝓡∂ (n + 1)) x x) (2 * δ)) ⊆
        (extChartAt (𝓡∂ (n + 1)) x).target := by
    intro x
    let e := chartAt (EuclideanHalfSpace (n + 1)) x
    let ext := extChartAt (𝓡∂ (n + 1)) x
    have hxt : e x ∈ e.target := e.map_source (mem_chart_source _ x)
    obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp e.open_target
    have hxU : ext x ∈ U := by
      have : (e x).1 ∈ U := by rwa [← mem_preimage, hU_eq]
      exact this
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open (ext x) hxU
    let δ₀ : ℝ := r / (4 * (n + 1 : ℝ))
    have hδ₀ : 0 < δ₀ := div_pos hr (by positivity)
    have hball_sub : ∀ z : EuclideanSpace ℝ (Fin (n + 1)),
        0 ≤ z 0 → (∀ a : Fin (n + 1), |z a - (ext x) a| < 2 * δ₀) → z ∈ ext.target := by
      intro z hz0 hza
      have hdist : dist z (ext x) < r := by
        rw [dist_eq_norm]
        calc ‖z - ext x‖
            ≤ ∑ a : Fin (n + 1), ‖(z - ext x) a‖ := euclideanSpace_norm_le_sum _
          _ < ∑ _a : Fin (n + 1), (2 * δ₀) := by
              refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦ ?_
              simpa [PiLp.sub_apply, Real.norm_eq_abs] using hza a
          _ = (n + 1 : ℝ) * (2 * δ₀) := by simp
          _ = r / 2 := by dsimp only [δ₀]; field_simp; ring
          _ < r := half_lt_self hr
      have hmem : (⟨z, hz0⟩ : EuclideanHalfSpace (n + 1)) ∈ e.target := by
        rw [← hU_eq]; exact hball hdist
      have hsymm : (𝓡∂ (n + 1)).symm z = ⟨z, hz0⟩ := (𝓡∂ (n + 1)).left_inv ⟨z, hz0⟩
      simpa [ext, extChartAt_target, range_modelWithCornersEuclideanHalfSpace, hsymm] using
        ⟨hz0, hmem⟩
    by_cases hbd : x ∈ (𝓡∂ (n + 1)).boundary X
    · have hx0 : (ext x) 0 = 0 := by
        have hb := (TauCeti.ModelWithCorners.mem_boundary_euclideanHalfSpace_iff
          (mem_chart_source (EuclideanHalfSpace (n + 1)) x)).mp hbd
        exact hb
      refine ⟨true, δ₀, hδ₀, fun _ ↦ hx0, fun h ↦ absurd h (by decide), ?_⟩
      intro z hz
      simp only [↓reduceIte] at hz
      refine hball_sub z hz.1.1 fun a ↦ ?_
      refine Fin.cases ?_ (fun j ↦ ?_) a
      · rw [hx0, sub_zero, abs_of_nonneg hz.1.1]; exact hz.1.2
      · rw [abs_lt]; constructor <;> linarith [(hz.2 j).1, (hz.2 j).2]
    · have hint : (𝓡∂ (n + 1)).IsInteriorPoint x := by
        rwa [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      have hx0 : 0 < (ext x) 0 := by
        change 0 < (chartAt (EuclideanHalfSpace (n + 1)) x x).1 0
        rw [← TauCeti.ModelWithCorners.isInteriorPoint_euclideanHalfSpace_iff
          (mem_chart_source (EuclideanHalfSpace (n + 1)) x)]
        exact hint
      let δ := min δ₀ ((ext x) 0 / 4)
      have hδ : 0 < δ := lt_min hδ₀ (by positivity)
      have h2δ : 2 * δ < (ext x) 0 := by
        have : δ ≤ (ext x) 0 / 4 := min_le_right _ _
        linarith
      refine ⟨false, δ, hδ, fun h ↦ absurd h (by decide), fun _ ↦ h2δ, ?_⟩
      intro z hz
      simp only [Bool.false_eq_true, ↓reduceIte] at hz
      have hz0 : 0 ≤ z 0 := by linarith [(hz 0).1]
      refine hball_sub z hz0 fun a ↦ ?_
      have hle : δ ≤ δ₀ := min_le_left _ _
      rw [abs_lt]; constructor <;> linarith [(hz a).1, (hz a).2]
  choose bdy δ hδ hbdy hint htarget using hloc
  let W : X → Set X := fun x ↦
    (extChartAt (𝓡∂ (n + 1)) x).source ∩
      (extChartAt (𝓡∂ (n + 1)) x) ⁻¹'
        (if bdy x then halfCube (extChartAt (𝓡∂ (n + 1)) x x) (δ x)
         else openCube (extChartAt (𝓡∂ (n + 1)) x x) (δ x))
  have hW_open : ∀ x : X, IsOpen (W x) := fun x ↦ by
    let e := chartAt (EuclideanHalfSpace (n + 1)) x
    have heq : W x = e.source ∩ e ⁻¹' ((Subtype.val : EuclideanHalfSpace (n + 1) →
        EuclideanSpace ℝ (Fin (n + 1))) ⁻¹'
          (if bdy x then halfCube (extChartAt (𝓡∂ (n + 1)) x x) (δ x)
           else openCube (extChartAt (𝓡∂ (n + 1)) x x) (δ x))) := by
      ext y
      simp [W, extChartAt, modelWithCornersEuclideanHalfSpace_toFun, e]
    rw [heq]
    exact e.continuousOn.isOpen_inter_preimage e.open_source (by
      cases bdy x
      · exact isOpen_preimage_openCube _ _
      · exact isOpen_preimage_halfCube _ _)
  have hW_mem : ∀ x : X, x ∈ W x := fun x ↦ by
    refine ⟨mem_extChartAt_source x, ?_⟩
    rw [mem_preimage]
    cases hbx : bdy x
    · intro a; simp [hδ x]
    · refine ⟨⟨by rw [hbdy x hbx], by rw [hbdy x hbx]; exact hδ x⟩,
        fun j ↦ by simp [hδ x]⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W hW_open fun x _ ↦
    mem_iUnion.2 ⟨x, hW_mem x⟩
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨x, hx, _⟩ := mem_iUnion₂.1 (hs (mem_univ x₀))
    exact ⟨x, hx⟩
  let eFin : Fin s.card ≃ s := s.equivFin.symm
  let c : Fin s.card → X := fun i ↦ (eFin i).1
  have hcov : (univ : Set X) ⊆ ⋃ i : Fin s.card, W (c i) := by
    intro x _
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs (mem_univ x))
    exact mem_iUnion.2 ⟨eFin.symm ⟨y, hy⟩, by simpa [c] using hxy⟩
  obtain ⟨pou, hpou_sub, chi, hchi⟩ := SmoothPartitionOfUnity.exists_isSubordinate_sq
    (I := 𝓡∂ (n + 1)) (s := (univ : Set X)) isClosed_univ (fun i ↦ W (c i))
    (fun i ↦ hW_open (c i)) hcov
  have hchi_tsupp : ∀ i : Fin s.card, tsupport (chi i) ⊆ W (c i) := fun i ↦ by
    have hsq : Function.support (chi i) = Function.support (pou i) := by
      ext x
      simp only [Function.mem_support, ne_eq, (hchi i x).2, sq_eq_zero_iff]
    have hts : tsupport (chi i) = tsupport (pou i) := by rw [tsupport, tsupport, hsq]
    rw [hts]
    exact hpou_sub i
  have hchi1 : ∀ i : Fin s.card, ∃ ψ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯,
      (∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ᶠ x in 𝓝ˢ (tsupport (chi i)), ψ x = 1) ∧
        tsupport ψ ⊆ W (c i) := fun i ↦
    exists_smooth_cutoff_tsupport (isClosed_tsupport _) (hW_open (c i)) (hchi_tsupp i)
  choose chi1 hchi1_Icc hchi1_one hchi1_sub using hchi1
  have hchi2 : ∀ i : Fin s.card, ∃ ψ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯,
      (∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ᶠ x in 𝓝ˢ (tsupport (chi1 i)), ψ x = 1) ∧
        tsupport ψ ⊆ W (c i) := fun i ↦
    exists_smooth_cutoff_tsupport (isClosed_tsupport _) (hW_open (c i)) (hchi1_sub i)
  choose chi2 hchi2_Icc hchi2_one hchi2_sub using hchi2
  have hchi3 : ∀ i : Fin s.card, ∃ ψ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯,
      (∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ᶠ x in 𝓝ˢ (tsupport (chi2 i)), ψ x = 1) ∧
        tsupport ψ ⊆ W (c i) := fun i ↦
    exists_smooth_cutoff_tsupport (isClosed_tsupport _) (hW_open (c i)) (hchi2_sub i)
  choose chi3 hchi3_Icc hchi3_one hchi3_sub using hchi3
  let bigW : Fin s.card → Set X := fun i ↦
    (extChartAt (𝓡∂ (n + 1)) (c i)).source ∩
      (extChartAt (𝓡∂ (n + 1)) (c i)) ⁻¹'
        (if bdy (c i) then halfCube (extChartAt (𝓡∂ (n + 1)) (c i) (c i)) (2 * δ (c i))
         else openCube (extChartAt (𝓡∂ (n + 1)) (c i) (c i)) (2 * δ (c i)))
  have hbigW_open : ∀ i : Fin s.card, IsOpen (bigW i) := fun i ↦ by
    let e := chartAt (EuclideanHalfSpace (n + 1)) (c i)
    have heq : bigW i = e.source ∩ e ⁻¹' ((Subtype.val : EuclideanHalfSpace (n + 1) →
        EuclideanSpace ℝ (Fin (n + 1))) ⁻¹'
          (if bdy (c i) then halfCube (extChartAt (𝓡∂ (n + 1)) (c i) (c i)) (2 * δ (c i))
           else openCube (extChartAt (𝓡∂ (n + 1)) (c i) (c i)) (2 * δ (c i)))) := by
      ext y
      simp [bigW, extChartAt, modelWithCornersEuclideanHalfSpace_toFun, e]
    rw [heq]
    exact e.continuousOn.isOpen_inter_preimage e.open_source (by
      cases bdy (c i)
      · exact isOpen_preimage_openCube _ _
      · exact isOpen_preimage_halfCube _ _)
  have hclW_sub : ∀ i : Fin s.card, closure (W (c i)) ⊆ bigW i := fun i ↦ by
    let ext := extChartAt (𝓡∂ (n + 1)) (c i)
    let B := if bdy (c i) then halfCube (ext (c i)) (δ (c i)) else openCube (ext (c i)) (δ (c i))
    let bigB := if bdy (c i) then halfCube (ext (c i)) (2 * δ (c i))
      else openCube (ext (c i)) (2 * δ (c i))
    have hclB : closure B ⊆ bigB := by
      dsimp only [B, bigB]
      have hlt : δ (c i) < 2 * δ (c i) := by linarith [hδ (c i)]
      cases bdy (c i)
      · exact closure_openCube_subset hlt
      · exact closure_halfCube_subset hlt
    have hcb : IsCompact (closure B) := by
      refine (isCompact_closedBall (ext (c i))
          ((n + 1 : ℝ) * (2 * δ (c i)))).of_isClosed_subset isClosed_closure ?_
      refine closure_minimal (fun z hz ↦ ?_) Metric.isClosed_closedBall
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc ‖z - ext (c i)‖
          ≤ ∑ a : Fin (n + 1), ‖(z - ext (c i)) a‖ := euclideanSpace_norm_le_sum _
        _ ≤ ∑ _a : Fin (n + 1), (2 * δ (c i)) := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [PiLp.sub_apply, Real.norm_eq_abs, abs_le]
            dsimp only [B] at hz
            cases hbi : bdy (c i)
            · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hz
              constructor <;> linarith [(hz a).1, (hz a).2, hδ (c i)]
            · simp only [hbi, ↓reduceIte] at hz
              refine Fin.cases ?_ (fun j ↦ ?_) a
              · rw [hbdy (c i) hbi, sub_zero]
                constructor <;> linarith [hz.1.1, hz.1.2, hδ (c i)]
              · constructor <;> linarith [(hz.2 j).1, (hz.2 j).2, hδ (c i)]
        _ = (n + 1 : ℝ) * (2 * δ (c i)) := by simp
    have hK : IsCompact (ext.symm '' closure B) :=
      hcb.image_of_continuousOn
        ((continuousOn_extChartAt_symm (c i)).mono (hclB.trans (htarget (c i))))
    have hsub : W (c i) ⊆ ext.symm '' closure B := fun x hx ↦
      ⟨ext x, subset_closure hx.2, ext.left_inv hx.1⟩
    refine (closure_minimal hsub hK.isClosed).trans ?_
    rintro x ⟨z, hz, rfl⟩
    have hzt : z ∈ ext.target := htarget (c i) (hclB hz)
    refine ⟨ext.map_target hzt, ?_⟩
    rw [mem_preimage, ext.right_inv hzt]
    exact hclB hz
  have hchi4 : ∀ i : Fin s.card, ∃ ψ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯,
      (∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ᶠ x in 𝓝ˢ (closure (W (c i))), ψ x = 1) ∧
        tsupport ψ ⊆ bigW i := fun i ↦
    exists_smooth_cutoff_tsupport isClosed_closure (hbigW_open i) (hclW_sub i)
  choose chi4 hchi4_Icc hchi4_one hchi4_sub using hchi4
  let bFac : Fin s.card → EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun i ↦
    if bdy (c i) then
      divCoordZero (halfCube (extChartAt (𝓡∂ (n + 1)) (c i) (c i)) (2 * δ (c i)))
        (fun w ↦ ρ ((extChartAt (𝓡∂ (n + 1)) (c i)).symm w))
    else fun _ ↦ 1
  refine ⟨⟨s.card, Finset.card_pos.mpr hs_ne, c, fun i ↦ bdy (c i), fun i ↦ δ (c i),
    fun i ↦ hδ (c i), fun i ↦ hbdy (c i), fun i ↦ hint (c i), fun i ↦ htarget (c i),
    chi, fun i x ↦ (hchi i x).1, fun x ↦ ?_, hchi_tsupp,
    chi1, hchi1_Icc, hchi1_one, hchi1_sub,
    chi2, hchi2_Icc, hchi2_one, hchi2_sub,
    chi3, hchi3_Icc, hchi3_one, hchi3_sub,
    chi4, hchi4_Icc, hchi4_one, hchi4_sub,
    bFac, fun i ↦ ?_, fun i z hz ↦ ?_, fun i hi z hz ↦ ?_⟩⟩
  · calc ∑ i : Fin s.card, (chi i x) ^ 2
        = ∑ i : Fin s.card, pou i x := Finset.sum_congr rfl fun i _ ↦ ((hchi i x).2).symm
      _ = ∑ᶠ i : Fin s.card, pou i x := (finsum_eq_sum_of_fintype _).symm
      _ = 1 := pou.sum_eq_one (mem_univ x)
  · dsimp only [bFac]
    cases hbi : bdy (c i)
    · simpa [hbi] using contDiffOn_const
    · simp only [↓reduceIte]
      refine contDiffOn_divCoordZero_halfCube (by linarith [hδ (c i)]) ?_
      have hsub := htarget (c i)
      simp only [hbi, ↓reduceIte] at hsub
      exact (ρ.contMDiff.comp_contMDiffOn
        ((contMDiffOn_extChartAt_symm (c i)).mono hsub)).contDiffOn
  · dsimp only [bFac]
    cases hbi : bdy (c i)
    · simp
    · simp only [hbi, ↓reduceIte] at hz ⊢
      have hsub := htarget (c i)
      simp only [hbi, ↓reduceIte] at hsub
      exact divCoordZero_rho_pos hρ (by linarith [hδ (c i)]) hsub z hz
  · dsimp only [bFac]
    simp only [hi, ↓reduceIte]
    have hsub := htarget (c i)
    simp only [hi, ↓reduceIte] at hsub
    have hf_cd : ContDiffOn ℝ ∞ (fun w ↦ ρ ((extChartAt (𝓡∂ (n + 1)) (c i)).symm w))
        (halfCube (extChartAt (𝓡∂ (n + 1)) (c i) (c i)) (2 * δ (c i))) :=
      (ρ.contMDiff.comp_contMDiffOn
        ((contMDiffOn_extChartAt_symm (c i)).mono hsub)).contDiffOn
    have hf0 : ∀ w ∈ halfCube (extChartAt (𝓡∂ (n + 1)) (c i) (c i)) (2 * δ (c i)),
        w 0 = 0 → ρ ((extChartAt (𝓡∂ (n + 1)) (c i)).symm w) = 0 := fun w hw hw0 ↦ by
      have hwt : w ∈ (extChartAt (𝓡∂ (n + 1)) (c i)).target := hsub hw
      have hws : (extChartAt (𝓡∂ (n + 1)) (c i)).symm w ∈
          (chartAt (EuclideanHalfSpace (n + 1)) (c i)).source := by
        simpa [extChartAt_source] using (extChartAt (𝓡∂ (n + 1)) (c i)).map_target hwt
      have hb : (extChartAt (𝓡∂ (n + 1)) (c i)).symm w ∈ (𝓡∂ (n + 1)).boundary X := by
        rw [TauCeti.ModelWithCorners.mem_boundary_euclideanHalfSpace_iff hws]
        have hrw := (extChartAt (𝓡∂ (n + 1)) (c i)).right_inv hwt
        simpa [extChartAt, OpenPartialHomeomorph.extend_coe,
          modelWithCornersEuclideanHalfSpace_toFun] using (congrArg (fun v ↦ v 0) hrw).trans hw0
      exact (hρ.eq_zero_iff _).mpr hb
    exact (coordZero_smul_divCoordZero_eq (by linarith [hδ (c i)]) hf_cd hf0 hz).symm

end AdaptedAtlas

end SemiclassicalAnalysis

end Microlocal
