module

public import PaperLib.Geometry.Convex.Polytope.Conditioning
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Geometry.Convex.Polytope.NormalCone
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Polytope Directional Scaling Inequalities and Active-Set Reduction

Active-vertex convex combinations, Carathéodory active-set reduction, unified facial scaling
decompositions, and directional scaling inequalities for pyramidal width and vertex-facet distance
on convex polytopes in finite-dimensional real inner product spaces, following Carathéodory
(*Mathematische Annalen* 64, 1907), Lacoste-Julien and Jaggi (*Advances in Neural Information
Processing Systems* 28, 2015), Beck and Shtern (*Mathematical Programming* 164, 2017), and Peña
and Rodríguez (*Mathematics of Operations Research* 44(1), 2019):

- **Active-vertex combinations**: `Convex.IsVertexCombination` representing a point $x \in P$ as a
  strictly positive convex combination of a finite subset $A \subseteq \mathrm{ext}(P)$, with
  convex-hull membership and singleton constructors.
- **Carathéodory active-set reduction**:
  `Convex.IsVertexCombination.exists_subset_card_le_affineDim_add_one` extracting a subset
  $A' \subseteq A$ of cardinality $|A'| \le \dim_{\mathrm{aff}}(P) + 1$ with strictly positive
  weights representing the same point $x$.
- **Unified facial scaling decomposition**: `Convex.exists_face_scaling_of_isVertexCombination`
  producing, for $x \neq y$ with $x$ represented on $A$ and $y \in P$, a scaling factor $t \ge 1$,
  a nonempty proper face $F \in \mathcal{F}^\circ(P)$, a point $z \in F$, and convex weights
  $\beta$ supported on $A \setminus F$ such that
  $t (x - y) = \sum_{v \in A} \beta_v v - z$.
- **Directional scaling inequalities**:
  `Convex.pyramidalWidth_mul_inner_le_of_isVertexCombination` bounding
  $\mathrm{pwidth}(P) \langle r, x - y \rangle \le \langle r, a - w \rangle \|x - y\|$ and
  `Convex.vertexFacetDist_mul_inner_le_card_mul_of_isVertexCombination` bounding
  $\mathrm{vf}(P) \langle r, x - y \rangle \le |A| \langle r, a - w \rangle \|x - y\|$, together
  with sharpness on the unit square $[0, 1]^2 \subset \mathbb{R}^2$
  (`Convex.unitSquare_directionalScaling_sharpness`).

## Main declarations

- `Convex.IsVertexCombination`, `Convex.isVertexCombination_def`,
  `Convex.isVertexCombination_iff`, `Convex.IsVertexCombination.singleton`,
  `Convex.IsVertexCombination.singleton_const`
- `Convex.IsVertexCombination.exists_subset_card_le_affineDim_add_one`
- `Convex.exists_face_scaling_of_isVertexCombination`
- `Convex.pyramidalWidth_mul_inner_le_of_isVertexCombination`
- `Convex.vertexFacetDist_mul_inner_le_card_mul_of_isVertexCombination`
- `Convex.unitSquare_directionalScaling_sharpness`
-/

public section

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Convex

/-! ### 1. Active-vertex combinations -/

section VertexCombination

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Active-set representation of `x` as a strictly positive convex combination of a finite subset
`A` of extreme points of `P`. -/
def IsVertexCombination (P : Set E) (A : Finset E) (γ : E → ℝ) (x : E) : Prop :=
  (↑A : Set E) ⊆ P.extremePoints ℝ ∧ A.Nonempty ∧ (∀ v ∈ A, 0 < γ v) ∧
    (∑ v ∈ A, γ v) = 1 ∧ (∑ v ∈ A, γ v • v) = x

/-- Definitional unfolding of `Convex.IsVertexCombination`. -/
theorem isVertexCombination_def (P : Set E) (A : Finset E) (γ : E → ℝ) (x : E) :
    IsVertexCombination P A γ x =
      ((↑A : Set E) ⊆ P.extremePoints ℝ ∧ A.Nonempty ∧ (∀ v ∈ A, 0 < γ v) ∧
        (∑ v ∈ A, γ v) = 1 ∧ (∑ v ∈ A, γ v • v) = x) := by rfl

/-- Logical characterization of `Convex.IsVertexCombination`. -/
@[simp, grind =]
theorem isVertexCombination_iff {P : Set E} {A : Finset E} {γ : E → ℝ} {x : E} :
    IsVertexCombination P A γ x ↔
      (↑A : Set E) ⊆ P.extremePoints ℝ ∧ A.Nonempty ∧ (∀ v ∈ A, 0 < γ v) ∧
        (∑ v ∈ A, γ v) = 1 ∧ (∑ v ∈ A, γ v • v) = x := by rfl

/-- Every element of an active set `A` in `IsVertexCombination` is an extreme point of `P`. -/
theorem IsVertexCombination.subset_extremePoints {P : Set E} {A : Finset E} {γ : E → ℝ} {x : E}
    (h : IsVertexCombination P A γ x) : (↑A : Set E) ⊆ P.extremePoints ℝ := by exact h.1

/-- The active set `A` of an `IsVertexCombination` is nonempty. -/
theorem IsVertexCombination.nonempty {P : Set E} {A : Finset E} {γ : E → ℝ} {x : E}
    (h : IsVertexCombination P A γ x) : A.Nonempty := by exact h.2.1

/-- Strictly positive active weights on `A`. -/
theorem IsVertexCombination.pos {P : Set E} {A : Finset E} {γ : E → ℝ} {x : E}
    (h : IsVertexCombination P A γ x) {v : E} (hv : v ∈ A) : 0 < γ v := by exact h.2.2.1 v hv

/-- Nonnegative active weights on `A`. -/
theorem IsVertexCombination.nonneg {P : Set E} {A : Finset E} {γ : E → ℝ} {x : E}
    (h : IsVertexCombination P A γ x) {v : E} (hv : v ∈ A) : 0 ≤ γ v := by exact (h.pos hv).le

/-- The active weights on `A` sum to `1`. -/
theorem IsVertexCombination.sum_eq_one {P : Set E} {A : Finset E} {γ : E → ℝ} {x : E}
    (h : IsVertexCombination P A γ x) : (∑ v ∈ A, γ v) = 1 := by exact h.2.2.2.1

/-- Weighted sum identity for `IsVertexCombination`. -/
theorem IsVertexCombination.sum_smul_eq {P : Set E} {A : Finset E} {γ : E → ℝ} {x : E}
    (h : IsVertexCombination P A γ x) : (∑ v ∈ A, γ v • v) = x := by exact h.2.2.2.2

/-- Every element of `A` belongs to `P`. -/
theorem IsVertexCombination.subset_polytope {P : Set E} {A : Finset E} {γ : E → ℝ} {x : E}
    (h : IsVertexCombination P A γ x) : (↑A : Set E) ⊆ P := by
  exact h.subset_extremePoints.trans extremePoints_subset

/-- A point represented by `IsVertexCombination P A γ x` lies in `convexHull ℝ (↑A : Set E)`. -/
theorem IsVertexCombination.mem_convexHull {P : Set E} {A : Finset E} {γ : E → ℝ} {x : E}
    (h : IsVertexCombination P A γ x) : x ∈ convexHull ℝ (↑A : Set E) := by
  exact Finset.mem_convexHull'.mpr ⟨γ, fun _ hv ↦ h.nonneg hv, h.sum_eq_one, h.sum_smul_eq⟩

/-- For convex `P`, any point admitting an `IsVertexCombination` lies in `P`. -/
theorem IsVertexCombination.mem {P : Set E} {A : Finset E} {γ : E → ℝ} {x : E}
    (h : IsVertexCombination P A γ x) (hP : Convex ℝ P) : x ∈ P := by
  exact convexHull_min h.subset_polytope hP h.mem_convexHull

/-- Singleton active-vertex representation at an extreme point `v ∈ P.extremePoints ℝ` for any
weight function assigning `1` to `v`. -/
theorem IsVertexCombination.singleton {P : Set E} {v : E} (hv : v ∈ P.extremePoints ℝ)
    {γ : E → ℝ} (hγ : γ v = 1) : IsVertexCombination P {v} γ v := by
  refine ⟨?_, Finset.singleton_nonempty v, fun u hu ↦ ?_, ?_, ?_⟩
  · rwa [Finset.coe_singleton, singleton_subset_iff]
  · rw [Finset.mem_singleton.mp hu, hγ]; exact zero_lt_one
  · rw [Finset.sum_singleton, hγ]
  · rw [Finset.sum_singleton, hγ, one_smul]

/-- Singleton active-vertex representation at an extreme point `v ∈ P.extremePoints ℝ` with
constant weight `1`. -/
theorem IsVertexCombination.singleton_const {P : Set E} {v : E} (hv : v ∈ P.extremePoints ℝ) :
    IsVertexCombination P {v} (fun _ ↦ 1) v := by
  exact IsVertexCombination.singleton hv rfl

end VertexCombination

/-! ### 2. Carathéodory active-set reduction -/

section CaratheodoryReduction

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- **Carathéodory active-set reduction**: any active-vertex representation of `x` on `A` can be
pruned to a subset `A' ⊆ A` of cardinality at most `affineDim P + 1` with strictly positive weights
representing `x`. -/
theorem IsVertexCombination.exists_subset_card_le_affineDim_add_one
    {P : Set E} {A : Finset E} {γ : E → ℝ} {x : E}
    (h : IsVertexCombination P A γ x) :
    ∃ A' : Finset E, ∃ γ' : E → ℝ,
      A' ⊆ A ∧ A'.card ≤ affineDim P + 1 ∧ IsVertexCombination P A' γ' x := by
  classical
  rcases eq_pos_convex_span_of_mem_convexHull h.mem_convexHull with
    ⟨ι, hfin, z, w, hz_sub, hz_aff, hw_pos, hw_sum, hcm⟩
  let _ : Fintype ι := hfin
  have hinj : Function.Injective z := hz_aff.injective
  let A' : Finset E := Finset.univ.image z
  have hA'_sub : A' ⊆ A := by
    rw [← Finset.coe_subset]; simpa [A'] using hz_sub
  have hι_ne : (Finset.univ : Finset ι).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ i : ι, w i = 0 := by simp [hemp]
    linarith
  have hcard : A'.card ≤ affineDim P + 1 := by
    calc
      A'.card = Fintype.card ι := Finset.card_image_of_injective Finset.univ hinj
      _ ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range z)) + 1 := hz_aff.card_le_finrank_succ
      _ ≤ affineDim P + 1 := by
        rw [affineDim_def]
        exact Nat.add_le_add_right
          (Submodule.finrank_mono (vectorSpan_mono ℝ (hz_sub.trans h.subset_polytope))) 1
  let γ' : E → ℝ := fun v ↦ if hv : ∃ i : ι, z i = v then w hv.choose else 0
  have hγ'_apply (i : ι) : γ' (z i) = w i := by
    have hex : ∃ j : ι, z j = z i := ⟨i, rfl⟩
    simp only [γ', hex, ↓reduceDIte]
    exact congrArg w (hinj hex.choose_spec)
  refine ⟨A', γ', hA'_sub, hcard, (Finset.coe_subset.mpr hA'_sub).trans h.subset_extremePoints,
    hι_ne.image z, ?_, ?_, ?_⟩
  · intro v hv; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv; rw [hγ'_apply]; exact hw_pos i
  · rw [Finset.sum_image (fun _ _ _ _ hij ↦ hinj hij)]; simpa only [hγ'_apply] using hw_sum
  · rw [Finset.sum_image (fun _ _ _ _ hij ↦ hinj hij)]
    simpa only [hγ'_apply, Finset.centerMass_eq_of_sum_1 _ _ hw_sum, id_eq] using hcm

end CaratheodoryReduction

/-! ### 3. Unified facial scaling decomposition -/

section FacialScaling

private lemma subset_face_of_isVertexCombination {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {P F : Set E} {A : Finset E} {γ : E → ℝ} {x : E}
    (hx : IsVertexCombination P A γ x) (hP : Convex ℝ P) (hF : IsFace P F) (hxF : x ∈ F) :
    (↑A : Set E) ⊆ F := by
  classical
  intro v₀ hv₀
  have hv₀A : v₀ ∈ A := Finset.mem_coe.mp hv₀
  rcases (A.erase v₀).eq_empty_or_nonempty with hemp | hne
  · have hsum1 : ∑ v ∈ A, γ v = γ v₀ := by
      rw [← Finset.add_sum_erase A γ hv₀A, hemp, Finset.sum_empty, add_zero]
    have hx_eq : x = v₀ := by
      rw [← hx.sum_smul_eq, ← Finset.add_sum_erase A (fun v ↦ γ v • v) hv₀A, hemp,
        Finset.sum_empty, add_zero, hsum1.symm.trans hx.sum_eq_one, one_smul]
    exact hx_eq ▸ hxF
  · have herase_pos : 0 < ∑ v ∈ A.erase v₀, γ v :=
      Finset.sum_pos (fun v hv ↦ hx.pos (Finset.mem_of_mem_erase hv)) hne
    have hsum_split : γ v₀ + ∑ v ∈ A.erase v₀, γ v = 1 := by
      rw [Finset.add_sum_erase A γ hv₀A, hx.sum_eq_one]
    have hα_pos : 0 < γ v₀ := hx.pos hv₀A
    have hα_lt1 : γ v₀ < 1 := by linarith
    have h1m_pos : 0 < 1 - γ v₀ := sub_pos.mpr hα_lt1
    let q : E := ∑ v ∈ A.erase v₀, ((1 - γ v₀)⁻¹ * γ v) • v
    have hqP : q ∈ P := by
      refine hP.sum_mem (fun v hv ↦ mul_nonneg (inv_nonneg.mpr h1m_pos.le)
        (hx.nonneg (Finset.mem_of_mem_erase hv))) ?_
        (fun v hv ↦ hx.subset_polytope (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hv)))
      rw [← Finset.mul_sum, show ∑ v ∈ A.erase v₀, γ v = 1 - γ v₀ by linarith,
        inv_mul_cancel₀ h1m_pos.ne']
    have hcombo : (1 - γ v₀) • q + γ v₀ • v₀ = x := by
      rw [Finset.smul_sum, show ∑ v ∈ A.erase v₀, (1 - γ v₀) • ((1 - γ v₀)⁻¹ * γ v) • v =
          ∑ v ∈ A.erase v₀, γ v • v from Finset.sum_congr rfl fun v _ ↦ by
            rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ h1m_pos.ne', one_mul],
        add_comm, Finset.add_sum_erase A (fun v ↦ γ v • v) hv₀A, hx.sum_smul_eq]
    exact hF.mem_right_of_open_combo hqP (hx.subset_polytope hv₀) ⟨hα_pos, hα_lt1⟩
      (hcombo.symm ▸ hxF)

private lemma exists_max_scaling_and_separator {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {K : Set W}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) {d : W} (hd0 : d ≠ 0) (hdK : d ∈ K) :
    ∃ (tStar : ℝ) (c : W),
      1 ≤ tStar ∧ tStar • d ∈ K ∧ ‖c‖ = 1 ∧ ∀ w ∈ K, ⟪c, w⟫ ≤ tStar * ⟪c, d⟫ := by
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : W)).mp hK_cpt.isBounded
  let S : Set ℝ := Ici (1 : ℝ) ∩ (fun t : ℝ ↦ t • d) ⁻¹' K
  have hS_cl : IsClosed S :=
    isClosed_Ici.inter (hK_cpt.isClosed.preimage (continuous_id.smul continuous_const))
  have hS_sub : S ⊆ Icc 1 (max 1 (R / ‖d‖)) := fun t ⟨ht1, htd⟩ ↦ ⟨ht1, le_max_of_le_right <| by
    rw [le_div_iff₀ hd_pos]
    have hnorm : ‖t • d‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR htd
    rwa [norm_smul, Real.norm_of_nonneg (zero_le_one.trans ht1)] at hnorm⟩
  obtain ⟨tStar, ⟨ht1, htK⟩, htmax⟩ :=
    (isCompact_Icc.of_isClosed_subset hS_cl hS_sub).exists_isGreatest
      ⟨1, ⟨le_rfl, by simpa [S] using hdK⟩⟩
  let tSeq : ℕ → ℝ := fun k ↦ tStar + ((k : ℝ) + 1)⁻¹
  have hsep_seq (k : ℕ) : ∃ c : W, ‖c‖ = 1 ∧ ∀ w ∈ K, ⟪c, w⟫ ≤ tSeq k * ⟪c, d⟫ := by
    have htk_gt : tStar < tSeq k := by
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      dsimp [tSeq]; linarith [inv_pos.mpr hk_pos]
    have hnotK : tSeq k • d ∉ K := fun hmem ↦ htk_gt.not_ge (htmax ⟨ht1.trans htk_gt.le, hmem⟩)
    obtain ⟨f, u, hfu_lt, hu_lt⟩ :=
      geometric_hahn_banach_closed_point hK_conv hK_cpt.isClosed hnotK
    let v : W := (InnerProductSpace.toDual ℝ W).symm f
    have hv_apply (w : W) : ⟪v, w⟫ = f w := InnerProductSpace.toDual_symm_apply
    have hv_ne : v ≠ 0 := fun hv0 ↦ by
      have hfd := hfu_lt d hdK
      rw [← hv_apply d, hv0, inner_zero_left] at hfd
      rw [← hv_apply (tSeq k • d), hv0, inner_zero_left] at hu_lt; linarith
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    refine ⟨‖v‖⁻¹ • v, by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne'],
      fun w hw ↦ ?_⟩
    rw [real_inner_smul_left, real_inner_smul_left, hv_apply, hv_apply, ← mul_assoc,
      mul_comm (tSeq k) ‖v‖⁻¹, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hv_pos.le)
    have hlt : f w < f (tSeq k • d) := (hfu_lt w hw).trans hu_lt
    rw [map_smul, smul_eq_mul] at hlt
    exact hlt.le
  choose cSeq hc_norm hc_le using hsep_seq
  obtain ⟨c, hc_sph, φ, hφ_mono, hφ_tend⟩ := (isCompact_sphere (0 : W) 1).tendsto_subseq
    fun k ↦ by simpa [Metric.mem_sphere, dist_zero_right] using hc_norm k
  have hc_unit : ‖c‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hc_sph
  have ht_tend : Tendsto (tSeq ∘ φ) atTop (𝓝 tStar) := by
    have hinv : Tendsto (fun k : ℕ ↦ (((φ k : ℝ) + 1)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    simpa [tSeq, Function.comp_def] using tendsto_const_nhds.add hinv
  exact ⟨tStar, c, ht1, htK, hc_unit, fun w hw ↦ le_of_tendsto_of_tendsto
    (hφ_tend.inner tendsto_const_nhds) (ht_tend.mul (hφ_tend.inner tendsto_const_nhds))
    (Filter.Eventually.of_forall fun k ↦ hc_le (φ k) w hw)⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Unified facial scaling decomposition**: for any convex polytope `P`, active-vertex
combination `IsVertexCombination P A γ x`, and point `y ∈ P` with `x ≠ y`, there exist `t ≥ 1`,
a nonempty proper face `F ∈ properNonemptyFaces P`, a point `z ∈ F`, and convex weights `β` on `A`
supported outside `F` such that `t • (x - y) = (∑ v ∈ A, β v • v) - z`. -/
theorem exists_face_scaling_of_isVertexCombination
    {P : Set E} (hP : IsPolytope P) {A : Finset E} {γ : E → ℝ} {x y : E}
    (hx : IsVertexCombination P A γ x) (hy : y ∈ P) (hxy : x ≠ y) :
    ∃ (t : ℝ) (F : Set E) (β : E → ℝ) (z : E),
      1 ≤ t ∧ F ∈ properNonemptyFaces P ∧ z ∈ F ∧
      (∀ v ∈ A, 0 ≤ β v) ∧ (∀ v ∈ A, 0 < β v → v ∉ F) ∧
      (∑ v ∈ A, β v) = 1 ∧
      t • (x - y) = (∑ v ∈ A, β v • v) - z := by
  have hxP : x ∈ P := hx.mem hP.convex
  let m : E := (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y
  have hmP : m ∈ P := hP.convex hxP hy (by norm_num) (by norm_num) (by norm_num)
  let M : Set E := minimalFace P m
  have hMF : IsFace P M := isFace_minimalFace hP hmP
  have hm_int : m ∈ intrinsicInterior ℝ M := mem_intrinsicInterior_minimalFace hP hmP
  have hmM : m ∈ M := mem_minimalFace P m
  have hxM : x ∈ M := hMF.mem_left_of_open_combo hxP hy (by norm_num) hmM
  have hyM : y ∈ M := hMF.mem_right_of_open_combo hxP hy (by norm_num) hmM
  let CA : Set E := convexHull ℝ (↑A : Set E)
  have hCAM : CA ⊆ M :=
    convexHull_min (subset_face_of_isVertexCombination hx hP.convex hMF hxM) (hMF.convex hP.convex)
  let W : Submodule ℝ E := vectorSpan ℝ M
  let KE : Set E := CA - M
  have hKE_sub : KE ⊆ (W : Set E) := by
    rintro _ ⟨u, hu, z, hz, rfl⟩; exact vsub_mem_vectorSpan ℝ (hCAM hu) hz
  let KW : Set W := Subtype.val ⁻¹' KE
  have hKW_cpt : IsCompact KW := by
    rw [Subtype.isCompact_iff, Set.image_preimage_eq_of_subset (Subtype.range_coe ▸ hKE_sub)]
    dsimp [KE]
    rw [sub_eq_add_neg]
    exact (A.finite_toSet.isCompact_convexHull ℝ).add (hP.of_isFace hMF).isCompact.neg
  have hKW_conv : Convex ℝ KW :=
    ((convex_convexHull ℝ (↑A : Set E)).sub (hMF.convex hP.convex)).linear_preimage W.subtype
  let d : W := ⟨x - y, vsub_mem_vectorSpan ℝ hxM hyM⟩
  have hd0 : d ≠ 0 := fun h0 ↦ hxy (sub_eq_zero.mp (congrArg Subtype.val h0))
  obtain ⟨tStar, c, ht1, htKW, hc_unit, hsepW⟩ :=
    exists_max_scaling_and_separator hKW_cpt hKW_conv hd0 (Set.sub_mem_sub hx.mem_convexHull hyM)
  have hsep (u z : E) (hu : u ∈ CA) (hz : z ∈ M) : ⟪(c : E), u - z⟫ ≤ tStar * ⟪(c : E), x - y⟫ :=
    hsepW ⟨u - z, vsub_mem_vectorSpan ℝ (hCAM hu) hz⟩ (Set.sub_mem_sub hu hz)
  obtain ⟨uStar, huStar, zStar, hzStar, hdiff⟩ := htKW
  have ht_eq : tStar • (x - y) = uStar - zStar := hdiff.symm
  have hc_pos : 0 < ⟪(c : E), x - y⟫ := by
    have hc_nn : 0 ≤ ⟪(c : E), x - y⟫ := by
      have h0 := hsep x x hx.mem_convexHull hxM
      rw [sub_self, inner_zero_right] at h0
      exact nonneg_of_mul_nonneg_right h0 (zero_lt_one.trans_le ht1)
    refine lt_of_le_of_ne hc_nn fun hc0 ↦ ?_
    have hm_min (z : E) (hz : z ∈ M) : ⟪(c : E), m⟫ ≤ ⟪(c : E), z⟫ := by
      have hxz : ⟪(c : E), x - z⟫ ≤ 0 := by simpa [← hc0] using hsep x z hx.mem_convexHull hz
      have hxy0 : ⟪(c : E), x⟫ = ⟪(c : E), y⟫ := by
        rw [inner_sub_right] at hc0; exact sub_eq_zero.mp hc0.symm
      have hmx : ⟪(c : E), m⟫ = ⟪(c : E), x⟫ := by
        simp only [m, inner_add_right, real_inner_smul_right, ← hxy0]; ring
      rw [inner_sub_right] at hxz; linarith
    have hc_dir : -(c : E) ∈ (affineSpan ℝ M).direction := direction_affineSpan ℝ M ▸ W.neg_mem c.2
    obtain ⟨ε, hε_pos, hεM⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
      ((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hm_int hc_dir).filter_mono
        nhdsWithin_le_nhds)).exists
    have hle := hm_min (m - ε • (c : E)) (by simpa [sub_eq_add_neg] using hεM)
    have hc_sq : ⟪(c : E), (c : E)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, Submodule.norm_coe, hc_unit, one_pow]
    rw [inner_sub_right, real_inner_smul_right, hc_sq, mul_one] at hle
    linarith [hε_pos]
  have hu_gt_z : ⟪(c : E), zStar⟫ < ⟪(c : E), uStar⟫ := by
    have hpos : 0 < ⟪(c : E), uStar - zStar⟫ := by
      rw [← ht_eq, real_inner_smul_right]; exact mul_pos (zero_lt_one.trans_le ht1) hc_pos
    rwa [inner_sub_right, sub_pos] at hpos
  let F : Set E := supportFaceSet M (-(c : E))
  have hmemF (q : E) : q ∈ F ↔ q ∈ M ∧ ∀ z ∈ M, ⟪(c : E), q⟫ ≤ ⟪(c : E), z⟫ := by
    simp only [F, mem_supportFaceSet_iff, inner_neg_right, neg_le_neg_iff]
    exact and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ by rw [real_inner_comm, real_inner_comm z]
  have hzF : zStar ∈ F := (hmemF zStar).mpr ⟨hzStar, fun z hz ↦ by
    have h := hsep uStar z huStar hz
    rw [← real_inner_smul_right, ht_eq, inner_sub_right, inner_sub_right] at h; linarith⟩
  have hu_not_F : uStar ∉ F := fun huF ↦ hu_gt_z.not_ge (((hmemF uStar).mp huF).2 zStar hzStar)
  have hFP : F ∈ properNonemptyFaces P := mem_properNonemptyFaces_iff.mpr
    ⟨hMF.trans hP (isFace_supportFaceSet M (-(c : E))), ⟨zStar, hzF⟩,
      fun heq ↦ hu_not_F (heq ▸ hMF.subset (hCAM huStar))⟩
  obtain ⟨β, hβ_nn, hβ_sum, hβ_eq⟩ := Finset.mem_convexHull'.mp huStar
  refine ⟨tStar, F, β, zStar, ht1, hFP, hzF, hβ_nn, ?_, hβ_sum, hβ_eq.symm ▸ ht_eq⟩
  intro v hv hβv hvF
  have hv_lt : ⟪(c : E), v⟫ < ⟪(c : E), uStar⟫ :=
    (((hmemF v).mp hvF).2 zStar hzStar).trans_lt hu_gt_z
  have hv_le (w : E) (hw : w ∈ A) : ⟪(c : E), w⟫ ≤ ⟪(c : E), uStar⟫ := by
    have h := hsep w zStar (subset_convexHull ℝ (↑A : Set E) (Finset.mem_coe.mpr hw)) hzStar
    rw [← real_inner_smul_right, ht_eq, inner_sub_right, inner_sub_right] at h; linarith
  have hsum_lt : ∑ w ∈ A, β w * ⟪(c : E), w⟫ < ∑ w ∈ A, β w * ⟪(c : E), uStar⟫ :=
    Finset.sum_lt_sum (fun w hw ↦ mul_le_mul_of_nonneg_left (hv_le w hw) (hβ_nn w hw))
      ⟨v, hv, mul_lt_mul_of_pos_left hv_lt hβv⟩
  have hsum_lhs : ∑ w ∈ A, β w * ⟪(c : E), w⟫ = ⟪(c : E), uStar⟫ := by
    rw [← hβ_eq, inner_sum]; exact Finset.sum_congr rfl fun w _ ↦ by rw [real_inner_smul_right]
  have hsum_rhs : ∑ w ∈ A, β w * ⟪(c : E), uStar⟫ = ⟪(c : E), uStar⟫ := by
    rw [← Finset.sum_mul, hβ_sum, one_mul]
  linarith

end FacialScaling

/-! ### 4. Pyramidal-width directional scaling inequality -/

section ScalingBoundHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma inner_sub_nonneg_of_bounds {P : Set E} {A : Finset E} {γ : E → ℝ} {x r a w : E}
    (hx : IsVertexCombination P A γ x)
    (ha : ∀ v ∈ A, ⟪r, v⟫ ≤ ⟪r, a⟫) (hw : ∀ z ∈ P, ⟪r, w⟫ ≤ ⟪r, z⟫) :
    0 ≤ ⟪r, a - w⟫ := by
  obtain ⟨v₁, hv₁⟩ := hx.nonempty
  have h1 : ⟪r, w⟫ ≤ ⟪r, v₁⟫ := hw v₁ (hx.subset_polytope (Finset.mem_coe.mpr hv₁))
  have h2 : ⟪r, v₁⟫ ≤ ⟪r, a⟫ := ha v₁ hv₁
  rw [inner_sub_right]; linarith

private lemma mul_inner_le_of_face_scaling {P F : Set E} {A : Finset E} {β : E → ℝ}
    {x y r a w z : E} {t : ℝ} (hF : F ∈ properNonemptyFaces P) (hz : z ∈ F)
    (hβ_nn : ∀ v ∈ A, 0 ≤ β v) (hβ_sum : (∑ v ∈ A, β v) = 1)
    (ht_eq : t • (x - y) = (∑ v ∈ A, β v • v) - z)
    (ha : ∀ v ∈ A, ⟪r, v⟫ ≤ ⟪r, a⟫) (hw : ∀ q ∈ P, ⟪r, w⟫ ≤ ⟪r, q⟫) :
    t * ⟪r, x - y⟫ ≤ ⟪r, a - w⟫ := by
  have hu_le : ⟪r, ∑ v ∈ A, β v • v⟫ ≤ ⟪r, a⟫ := by
    rw [inner_sum]
    calc
      ∑ v ∈ A, ⟪r, β v • v⟫ = ∑ v ∈ A, β v * ⟪r, v⟫ :=
        Finset.sum_congr rfl fun v _ ↦ by rw [real_inner_smul_right]
      _ ≤ ∑ v ∈ A, β v * ⟪r, a⟫ :=
        Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (ha v hv) (hβ_nn v hv)
      _ = ⟪r, a⟫ := by rw [← Finset.sum_mul, hβ_sum, one_mul]
  have hz_ge : ⟪r, w⟫ ≤ ⟪r, z⟫ := hw z ((mem_properNonemptyFaces_iff.mp hF).1.subset hz)
  calc
    t * ⟪r, x - y⟫ = ⟪r, ∑ v ∈ A, β v • v⟫ - ⟪r, z⟫ := by
      rw [← real_inner_smul_right, ht_eq, inner_sub_right]
    _ ≤ ⟪r, a⟫ - ⟪r, w⟫ := sub_le_sub hu_le hz_ge
    _ = ⟪r, a - w⟫ := (inner_sub_right r a w).symm

private lemma vectorSpan_image_add_subtype (p₀ : E) (W : Submodule ℝ E) (S : Set W) :
    vectorSpan ℝ ((fun w : W ↦ p₀ + (w : E)) '' S) = Submodule.map W.subtype (vectorSpan ℝ S) := by
  refine le_antisymm ?_ ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
    exact ⟨w₁ - w₂, vsub_mem_vectorSpan ℝ hw₁ hw₂, by simp [vsub_eq_sub, add_sub_add_left_eq_sub]⟩
  · rw [Submodule.map_le_iff_le_comap, vectorSpan_def, Submodule.span_le]
    rintro _ ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    change ((w₁ - w₂ : W) : E) ∈ vectorSpan ℝ ((fun w : W ↦ p₀ + (w : E)) '' S)
    rw [show ((w₁ - w₂ : W) : E) = (p₀ + (w₁ : E)) - (p₀ + (w₂ : E)) by
      simp [add_sub_add_left_eq_sub]]
    exact vsub_mem_vectorSpan ℝ (mem_image_of_mem _ hw₁) (mem_image_of_mem _ hw₂)

private lemma isPolytope_setOf_add_mem {P : Set E} (hP : IsPolytope P) {p₀ : E} (hp₀ : p₀ ∈ P) :
    IsPolytope {w : (affineSpan ℝ P).direction | p₀ + (w : E) ∈ P} := by
  classical
  have hP_conv : Convex ℝ P := hP.convex
  let W : Submodule ℝ E := (affineSpan ℝ P).direction
  obtain ⟨S, hSP⟩ := hP
  have hsW (s : {x // x ∈ S}) : s.1 - p₀ ∈ W := by
    have hsP : s.1 ∈ P := hSP ▸ subset_convexHull ℝ (S : Set E) (Finset.mem_coe.mpr s.2)
    exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ P hsP) (subset_affineSpan ℝ P hp₀)
  let f : {x // x ∈ S} → W := fun s ↦ ⟨s.1 - p₀, hsW s⟩
  let S' : Finset W := S.attach.image f
  refine ⟨S', Subset.antisymm (convexHull_min (fun w hw ↦ ?_)
    (TauCeti.convex_setOf_add_mem hP_conv)) fun w hw ↦ ?_⟩
  · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    change p₀ + (s.1 - p₀) ∈ P; rw [add_sub_cancel]
    exact hSP ▸ subset_convexHull ℝ (S : Set E) (Finset.mem_coe.mpr s.2)
  · have hwP : p₀ + (w : E) ∈ convexHull ℝ (S : Set E) := hSP.symm ▸ (hw : p₀ + (w : E) ∈ P)
    obtain ⟨μ, hμ_nn, hμ_sum, hμ_eq⟩ := Finset.mem_convexHull'.mp hwP
    have hw_eq : w = ∑ s ∈ S.attach, μ s.1 • f s := Subtype.ext <| by
      calc
        (w : E) = (p₀ + (w : E)) - (1 : ℝ) • p₀ := by simp
        _ = (∑ s ∈ S, μ s • s) - (∑ s ∈ S, μ s) • p₀ := by rw [hμ_eq, hμ_sum]
        _ = ∑ s ∈ S, μ s • (s - p₀) := by
              rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun s _ ↦ (smul_sub (μ s) s p₀).symm
        _ = ∑ s ∈ S.attach, μ s.1 • (s.1 - p₀) := (Finset.sum_attach S _).symm
        _ = ↑(∑ s ∈ S.attach, μ s.1 • f s) := by simp [f]
    rw [hw_eq]
    exact (convex_convexHull ℝ (S' : Set W)).sum_mem (fun s _ ↦ hμ_nn s.1 s.2)
      (by rw [Finset.sum_attach]; exact hμ_sum) fun s hs ↦
        subset_convexHull ℝ (S' : Set W) (Finset.mem_coe.mpr (Finset.mem_image_of_mem f hs))

end ScalingBoundHelpers

section PyramidalWidthScaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Pyramidal-width directional scaling inequality** (Lacoste-Julien and Jaggi, 2015; Peña and
Rodríguez, 2019): if `x` admits an active-vertex representation on `A`, `y ∈ P`, `a` upper-bounds
`⟪r, ·⟫` on `A`, `w` lower-bounds `⟪r, ·⟫` on `P`, and `0 ≤ ⟪r, x - y⟫`, then
`pyramidalWidth P * ⟪r, x - y⟫ ≤ ⟪r, a - w⟫ * ‖x - y‖`. -/
theorem pyramidalWidth_mul_inner_le_of_isVertexCombination
    {P : Set E} (hP : IsPolytope P) {A : Finset E} {γ : E → ℝ} {x y r a w : E}
    (hx : IsVertexCombination P A γ x) (hy : y ∈ P)
    (ha : ∀ v ∈ A, ⟪r, v⟫ ≤ ⟪r, a⟫) (hw : ∀ z ∈ P, ⟪r, w⟫ ≤ ⟪r, z⟫)
    (hr : 0 ≤ ⟪r, x - y⟫) :
    pyramidalWidth P * ⟪r, x - y⟫ ≤ ⟪r, a - w⟫ * ‖x - y‖ := by
  classical
  rcases eq_or_lt_of_le hr with hr0 | hr_pos
  · rw [← hr0, mul_zero]
    exact mul_nonneg (inner_sub_nonneg_of_bounds hx ha hw) (norm_nonneg _)
  · have hxy : x ≠ y := fun heq ↦ by simp [heq] at hr_pos
    obtain ⟨t, F, β, z, ht1, hF, hz, hβ_nn, hβ_notF, hβ_sum, ht_eq⟩ :=
      exists_face_scaling_of_isVertexCombination hP hx hy hxy
    let Apos : Finset E := A.filter (fun v ↦ 0 < β v)
    have hzero_off : ∀ v ∈ A, v ∉ Apos → β v = 0 := fun v hv hnot ↦
      le_antisymm (not_lt.mp fun hpos ↦ hnot (Finset.mem_filter.mpr ⟨hv, hpos⟩)) (hβ_nn v hv)
    have hu_opp : ∑ v ∈ A, β v • v ∈ oppositeVertexHull P F := by
      rw [mem_oppositeVertexHull_iff]
      have hsub : (↑Apos : Set E) ⊆ P.extremePoints ℝ \ F := fun v hv ↦ by
        obtain ⟨hvA, hv_pos⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
        exact ⟨hx.subset_extremePoints (Finset.mem_coe.mpr hvA), hβ_notF v hvA hv_pos⟩
      refine convexHull_mono hsub (Finset.mem_convexHull'.mpr ⟨β,
        fun v hv ↦ hβ_nn v (Finset.mem_filter.mp hv).1,
        (Finset.sum_subset (Finset.filter_subset _ A) hzero_off).trans hβ_sum,
        Finset.sum_subset (Finset.filter_subset _ A) fun v hv hnot ↦ by
          rw [hzero_off v hv hnot, zero_smul]⟩)
    have hpwidth : pyramidalWidth P ≤ t * ‖x - y‖ := by
      calc
        pyramidalWidth P ≤ facePyramidalWidth P F := pyramidalWidth_le_facePyramidalWidth hF
        _ ≤ dist z (∑ v ∈ A, β v • v) :=
            facePyramidalWidth_def P F ▸ PaperLib.Metric.setDist_le_dist_of_mem hz hu_opp
        _ = ‖(∑ v ∈ A, β v • v) - z‖ := by rw [dist_comm, dist_eq_norm]
        _ = ‖t • (x - y)‖ := by rw [ht_eq]
        _ = t * ‖x - y‖ := by rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans ht1)]
    have htr : t * ⟪r, x - y⟫ ≤ ⟪r, a - w⟫ :=
      mul_inner_le_of_face_scaling hF hz hβ_nn hβ_sum ht_eq ha hw
    calc
      pyramidalWidth P * ⟪r, x - y⟫
        ≤ (t * ‖x - y‖) * ⟪r, x - y⟫ := mul_le_mul_of_nonneg_right hpwidth hr_pos.le
      _ = (t * ⟪r, x - y⟫) * ‖x - y‖ := by ring
      _ ≤ ⟪r, a - w⟫ * ‖x - y‖ := mul_le_mul_of_nonneg_right htr (norm_nonneg _)

end PyramidalWidthScaling

/-! ### 5. Vertex-facet directional scaling inequality -/

section VertexFacetScaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_separating_subspace_facet {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {P' F' : Set W}
    (hP' : IsPolytope P') (hF'_sub : F' ⊆ P') (hF'_conv : Convex ℝ F') (hF'_ne : F'.Nonempty)
    {u' : {G : Set W // IsFacet P' G} → W} {c' : {G : Set W // IsFacet P' G} → ℝ}
    (hP'_eq : P' = ⋂ G : {G : Set W // IsFacet P' G}, {w : W | ⟪w, u' G⟫ ≤ c' G})
    {w₀ : W} (hw₀P' : w₀ ∈ P')
    (hnot_open : ∀ z' ∈ P', ∀ q' ∈ F', ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t) • z' + t • w₀ ≠ q') :
    ∃ G₀ : {G : Set W // IsFacet P' G}, (∀ w ∈ F', ⟪w, u' G₀⟫ = c' G₀) ∧ ⟪w₀, u' G₀⟫ < c' G₀ := by
  classical
  have : Finite {G : Set W // IsFacet P' G} := hP'.finite_facets
  let _ : Fintype {G : Set W // IsFacet P' G} := Fintype.ofFinite _
  have hle_P' (w : W) (hw : w ∈ P') (G : {G : Set W // IsFacet P' G}) : ⟪w, u' G⟫ ≤ c' G := by
    rw [hP'_eq, mem_iInter] at hw; exact hw G
  let B : Finset {G : Set W // IsFacet P' G} :=
    Finset.univ.filter (fun G ↦ ¬ ∀ w ∈ F', ⟪w, u' G⟫ = c' G)
  obtain ⟨q', hq'F', hq'_lt⟩ : ∃ q' ∈ F', ∀ G ∈ B, ⟪q', u' G⟫ < c' G := by
    rcases B.eq_empty_or_nonempty with hBe | hBne
    · obtain ⟨q', hq'⟩ := hF'_ne
      exact ⟨q', hq', fun _ hG ↦ False.elim (by rw [hBe] at hG; exact Finset.notMem_empty _ hG)⟩
    · have hex (G : {G : Set W // IsFacet P' G}) (hG : G ∈ B) : ∃ w ∈ F', ⟪w, u' G⟫ < c' G := by
        have hnot := (Finset.mem_filter.mp hG).2; push Not at hnot
        obtain ⟨w, hwF', hne⟩ := hnot
        exact ⟨w, hwF', lt_of_le_of_ne (hle_P' w (hF'_sub hwF') G) hne⟩
      choose pts hptsF' hpts_lt using hex
      let pt : {G : Set W // IsFacet P' G} → W := fun G ↦ if hG : G ∈ B then pts G hG else 0
      have hcard : (0 : ℝ) < B.card := Nat.cast_pos.mpr hBne.card_pos
      have hsum1 : ∑ _G ∈ B, (B.card : ℝ)⁻¹ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
      refine ⟨∑ I ∈ B, (B.card : ℝ)⁻¹ • pt I,
        hF'_conv.sum_mem (fun _ _ ↦ inv_nonneg.mpr hcard.le) hsum1
          (fun I hI ↦ by simpa [pt, hI] using hptsF' I hI), fun G hG ↦ ?_⟩
      have hsum_lt : ∑ I ∈ B, ⟪pt I, u' G⟫ < (B.card : ℝ) * c' G := by
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_lt_sum
          (f := fun I ↦ ⟪pt I, u' G⟫) (g := fun _ ↦ c' G)
          (fun I hI ↦ by simpa [pt, hI] using hle_P' _ (hF'_sub (hptsF' I hI)) G)
          ⟨G, hG, by simpa [pt, hG] using hpts_lt G hG⟩
      calc
        ⟪∑ I ∈ B, (B.card : ℝ)⁻¹ • pt I, u' G⟫
          = (B.card : ℝ)⁻¹ * ∑ I ∈ B, ⟪pt I, u' G⟫ := by
              rw [sum_inner, Finset.mul_sum]
              exact Finset.sum_congr rfl fun I _ ↦ by rw [real_inner_smul_left]
        _ < (B.card : ℝ)⁻¹ * ((B.card : ℝ) * c' G) :=
              mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hcard)
        _ = c' G := inv_mul_cancel_left₀ hcard.ne' (c' G)
  by_contra hnone; push Not at hnone
  have hw₀_eq (G : {G : Set W // IsFacet P' G}) (hG : G ∉ B) : ⟪w₀, u' G⟫ = c' G :=
    le_antisymm (hle_P' w₀ hw₀P' G) (hnone G fun w hw ↦
      by_contra fun hne ↦ hG (Finset.mem_filter.mpr ⟨Finset.mem_univ G, fun h ↦ hne (h w hw)⟩))
  let Mbd : ℝ := 1 + ∑ G ∈ B, |⟪q' - w₀, u' G⟫| / (c' G - ⟪q', u' G⟫)
  have hterm_nn (G : {G : Set W // IsFacet P' G}) (hG : G ∈ B) :
      0 ≤ |⟪q' - w₀, u' G⟫| / (c' G - ⟪q', u' G⟫) :=
    div_nonneg (abs_nonneg _) (sub_pos.mpr (hq'_lt G hG)).le
  have hM_pos : 0 < Mbd := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg hterm_nn)
  let ε : ℝ := Mbd⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr hM_pos
  let z' : W := q' + ε • (q' - w₀)
  have hz'P' : z' ∈ P' := by
    rw [hP'_eq, mem_iInter]; intro G
    simp only [mem_ofPred_eq, z', inner_add_left, real_inner_smul_left]
    by_cases hGB : G ∈ B
    · have hle_M : |⟪q' - w₀, u' G⟫| / (c' G - ⟪q', u' G⟫) ≤ Mbd := by
        have := Finset.single_le_sum hterm_nn hGB; dsimp [Mbd]; linarith
      have hmul : ε * |⟪q' - w₀, u' G⟫| ≤ c' G - ⟪q', u' G⟫ := by
        rw [inv_mul_le_iff₀ hM_pos]; rw [div_le_iff₀ (sub_pos.mpr (hq'_lt G hGB))] at hle_M
        linarith
      linarith [mul_le_mul_of_nonneg_left (le_abs_self ⟪q' - w₀, u' G⟫) hε_pos.le]
    · have hq_eq : ⟪q', u' G⟫ = c' G := by_contra fun hne ↦
        hGB (Finset.mem_filter.mpr ⟨Finset.mem_univ G, fun h ↦ hne (h q' hq'F')⟩)
      rw [inner_sub_left, hq_eq, hw₀_eq G hGB, sub_self, mul_zero, add_zero]
  let t : ℝ := ε / (1 + ε)
  refine hnot_open z' hz'P' q' hq'F' t
    ⟨div_pos hε_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩ ?_
  have h1mt : 1 - t = (1 + ε)⁻¹ := by dsimp [t]; field_simp; ring
  have ht_eq' : t = (1 + ε)⁻¹ * ε := by dsimp [t]; ring
  rw [h1mt, ht_eq']
  simp only [z', smul_add, smul_sub, smul_smul]
  rw [← add_sub_assoc, ← add_smul, show (1 + ε)⁻¹ + (1 + ε)⁻¹ * ε = 1 by field_simp,
    one_smul, sub_add_cancel]

private lemma exists_facet_normal_bound {P F : Set E} (hP : IsPolytope P)
    (hF : F ∈ properNonemptyFaces P) {v₀ : E} (hv₀ : v₀ ∈ P.extremePoints ℝ) (hv₀F : v₀ ∉ F) :
    ∃ (u : E) (c : ℝ),
      ‖u‖ = 1 ∧ (∀ q ∈ P, ⟪q, u⟫ ≤ c) ∧ (∀ q ∈ F, ⟪q, u⟫ = c) ∧
        vertexFacetDist P ≤ c - ⟪v₀, u⟫ := by
  obtain ⟨hF_face, hF_ne, -⟩ := mem_properNonemptyFaces_iff.mp hF
  obtain ⟨p₀, hp₀_int⟩ := (hF_ne.mono hF_face.subset).intrinsicInterior hP.convex
  have hp₀P : p₀ ∈ P := intrinsicInterior_subset hp₀_int
  let W : Submodule ℝ E := (affineSpan ℝ P).direction
  have hsubW {x : E} (hx : x ∈ P) : x - p₀ ∈ W :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ P hx) (subset_affineSpan ℝ P hp₀P)
  let P' : Set W := {w : W | p₀ + (w : E) ∈ P}
  have hP' : IsPolytope P' := isPolytope_setOf_add_mem hP hp₀P
  have hP'_int : (interior P').Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.mpr
      (TauCeti.setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hp₀_int)⟩
  obtain ⟨u', c', huc', hP'_eq⟩ := hP'.eq_iInter_facet_halfspace hP'_int
  let F' : Set W := {w : W | p₀ + (w : E) ∈ F}
  obtain ⟨z₀, hz₀F⟩ := hF_ne
  let w₀ : W := ⟨v₀ - p₀, hsubW (extremePoints_subset hv₀)⟩
  have hw₀P' : w₀ ∈ P' := by
    change p₀ + (v₀ - p₀) ∈ P; rw [add_sub_cancel]; exact extremePoints_subset hv₀
  have hF'_conv : Convex ℝ F' := fun u hu v hv a b ha hb hab ↦ by
    change p₀ + ((a • u + b • v : W) : E) ∈ F
    rw [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower]
    rw [show p₀ + (a • (u : E) + b • (v : E)) =
        a • (p₀ + (u : E)) + b • (p₀ + (v : E)) by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]]
    exact hF_face.convex hP.convex hu hv ha hb hab
  obtain ⟨G₀, hG₀_eqF, hw₀_lt⟩ := exists_separating_subspace_facet (P' := P') (F' := F') hP'
    (fun _ hw ↦ hF_face.subset hw) hF'_conv
    ⟨⟨z₀ - p₀, hsubW (hF_face.subset hz₀F)⟩, by change p₀ + (z₀ - p₀) ∈ F; rwa [add_sub_cancel]⟩
    hP'_eq hw₀P' fun z' hz'P' q' hq'F' t ht hcomb ↦ hv₀F <| by
      refine hF_face.mem_right_of_open_combo hz'P' (extremePoints_subset hv₀) ht ?_
      have hv₀_eq : v₀ = p₀ + (w₀ : E) := by simp [w₀]
      have hcoe := congrArg (fun w : W ↦ p₀ + (w : E)) hcomb
      have hlhs : (1 - t) • (p₀ + (z' : E)) + t • v₀ = p₀ + ↑((1 - t) • z' + t • w₀) := by
        rw [hv₀_eq, Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
          smul_add, smul_add]
        calc
          (1 - t) • p₀ + (1 - t) • (z' : E) + (t • p₀ + t • (w₀ : E))
            = ((1 - t) + t) • p₀ + ((1 - t) • (z' : E) + t • (w₀ : E)) := by
                rw [add_smul]; abel
          _ = p₀ + ((1 - t) • (z' : E) + t • (w₀ : E)) := by rw [sub_add_cancel, one_smul]
      exact (hlhs.trans hcoe).symm ▸ hq'F'
  let u : E := (u' G₀ : E)
  let c : ℝ := c' G₀ + ⟪p₀, u⟫
  have hu_norm : ‖u‖ = 1 := by rw [Submodule.norm_coe, (huc' G₀).1]
  have hP_le (q : E) (hq : q ∈ P) : ⟪q, u⟫ ≤ c := by
    have hmem : (⟨q - p₀, hsubW hq⟩ : W) ∈ P' := by change p₀ + (q - p₀) ∈ P; rwa [add_sub_cancel]
    rw [hP'_eq, mem_iInter] at hmem
    have h := hmem G₀; change ⟪q - p₀, u⟫ ≤ c' G₀ at h
    have hsplit : ⟪q, u⟫ = ⟪q - p₀, u⟫ + ⟪p₀, u⟫ := by rw [← inner_add_left, sub_add_cancel]
    linarith
  have hF_eq (q : E) (hq : q ∈ F) : ⟪q, u⟫ = c := by
    have h := hG₀_eqF ⟨q - p₀, hsubW (hF_face.subset hq)⟩
      (by change p₀ + (q - p₀) ∈ F; rwa [add_sub_cancel])
    change ⟪q - p₀, u⟫ = c' G₀ at h
    have hsplit : ⟪q, u⟫ = ⟪q - p₀, u⟫ + ⟪p₀, u⟫ := by rw [← inner_add_left, sub_add_cancel]
    linarith
  refine ⟨u, c, hu_norm, hP_le, hF_eq, ?_⟩
  let H : Set E := (fun w : W ↦ p₀ + (w : E)) '' G₀.1
  obtain ⟨h₀, hh₀G⟩ := G₀.2.nonempty
  have hH_supp : H = supportFaceSet P u := by
    ext x; simp only [H, mem_image, mem_supportFaceSet_iff]
    refine ⟨by rintro ⟨w, hwG, rfl⟩; refine ⟨G₀.2.isFace.subset hwG, fun y hyP ↦ ?_⟩
               rw [inner_add_left, show ⟪(w : E), u⟫ = c' G₀ from (huc' G₀).2.2.2 w hwG]
               linarith [hP_le y hyP],
      fun ⟨hxP, hmax⟩ ↦ ⟨⟨x - p₀, hsubW hxP⟩, ?_, by simp⟩⟩
    rw [(huc' G₀).2.2.1, mem_supportFaceSet_iff]
    refine ⟨by change p₀ + (x - p₀) ∈ P; rwa [add_sub_cancel], fun y hyP' ↦ ?_⟩
    have h1 := hmax (p₀ + (y : E)) hyP'; rw [inner_add_left] at h1
    change ⟪(y : E), u⟫ ≤ ⟪x - p₀, u⟫; rw [inner_sub_left]; linarith
  have hv₀_lt_c : ⟪v₀, u⟫ < c := by
    have hsplit : ⟪v₀, u⟫ = ⟪w₀, u' G₀⟫ + ⟪p₀, u⟫ := by
      change ⟪v₀, u⟫ = ⟪v₀ - p₀, u⟫ + ⟪p₀, u⟫; rw [← inner_add_left, sub_add_cancel]
    linarith
  have hv₀_not_H : v₀ ∉ H := by
    rintro ⟨w, hwG, hw_eq⟩
    have : ⟪v₀, u⟫ = c := by
      rw [← hw_eq, inner_add_left, show ⟪(w : E), u⟫ = c' G₀ from (huc' G₀).2.2.2 w hwG, add_comm]
    linarith
  have hP_img : (fun w : W ↦ p₀ + (w : E)) '' P' = P := by
    ext x; exact ⟨by rintro ⟨w, hw, rfl⟩; exact hw,
      fun hx ↦ ⟨⟨x - p₀, hsubW hx⟩, by change p₀ + (x - p₀) ∈ P; rwa [add_sub_cancel], by simp⟩⟩
  have hH_facet : IsFacet P H := by
    refine ⟨hH_supp ▸ isFace_supportFaceSet P u, ⟨p₀ + (h₀ : E), mem_image_of_mem _ hh₀G⟩,
      fun heq ↦ hv₀_not_H (heq ▸ extremePoints_subset hv₀), ?_⟩
    rw [affineDim_def, affineDim_def, vectorSpan_image_add_subtype, ← hP_img,
      vectorSpan_image_add_subtype, Submodule.finrank_map_subtype_eq W,
      Submodule.finrank_map_subtype_eq W]
    exact G₀.2.finrank_vectorSpan
  let L : W →ₗ[ℝ] ℝ := (innerSL ℝ (u' G₀)).toLinearMap
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have hev := LinearMap.congr_fun h0 (u' G₀)
    simp only [L, ContinuousLinearMap.coe_coe, innerSL_apply_apply, LinearMap.zero_apply,
      real_inner_self_eq_norm_sq, (huc' G₀).1, one_pow] at hev; norm_num at hev
  have hker_eq : vectorSpan ℝ G₀.1 = LinearMap.ker L := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      simp only [L, ContinuousLinearMap.coe_coe, innerSL_apply_apply, vsub_eq_sub, inner_sub_right]
      rw [real_inner_comm, (huc' G₀).2.2.2 w₁ hw₁, real_inner_comm, (huc' G₀).2.2.2 w₂ hw₂,
        sub_self]
    · have hdim_ker := Module.Dual.finrank_ker_add_one_of_ne_zero hL_ne
      have hmap := vectorSpan_image_add_subtype p₀ W P'; rw [hP_img] at hmap
      have hdim_P' : Module.finrank ℝ (vectorSpan ℝ P') = Module.finrank ℝ W := by
        rw [← Submodule.finrank_map_subtype_eq W (vectorSpan ℝ P'), ← hmap, ← direction_affineSpan]
      have hdim_G := G₀.2.finrank_vectorSpan; omega
  let δ : ℝ := c - ⟪v₀, u⟫
  have hδ_pos : 0 < δ := sub_pos.mpr hv₀_lt_c
  let wq : W := w₀ + δ • u' G₀
  have hwq_ker : wq - h₀ ∈ vectorSpan ℝ G₀.1 := by
    rw [hker_eq, LinearMap.mem_ker]
    simp only [L, ContinuousLinearMap.coe_coe, innerSL_apply_apply, wq, inner_sub_right,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, (huc' G₀).1, one_pow,
      mul_one]
    have hcw : ⟪u' G₀, w₀⟫ = ⟪w₀, u' G₀⟫ := real_inner_comm _ _
    have hch : ⟪u' G₀, h₀⟫ = c' G₀ := (real_inner_comm _ _).trans ((huc' G₀).2.2.2 h₀ hh₀G)
    have hδ_eq : δ = c' G₀ - ⟪w₀, u' G₀⟫ := by
      dsimp [δ, c]; change c' G₀ + ⟪p₀, u⟫ - ⟪v₀, u⟫ = c' G₀ - ⟪v₀ - p₀, u⟫
      rw [inner_sub_left]; ring
    linarith [hcw, hch]
  have hdirH : ((wq - h₀ : W) : E) ∈ (affineSpan ℝ H).direction := by
    rw [direction_affineSpan, vectorSpan_image_add_subtype]; exact ⟨wq - h₀, hwq_ker, rfl⟩
  let q : E := ((wq - h₀ : W) : E) +ᵥ (p₀ + (h₀ : E))
  have hq_aff : q ∈ affineSpan ℝ H :=
    AffineSubspace.vadd_mem_of_mem_direction hdirH (subset_affineSpan ℝ H (mem_image_of_mem _ hh₀G))
  have hq_eq : q = v₀ + δ • u := by
    simp only [q, wq, w₀, u, vadd_eq_add, Submodule.coe_sub, Submodule.coe_add,
      Submodule.coe_smul_of_tower]; abel
  calc
    vertexFacetDist P ≤ facetVertexDist P H := vertexFacetDist_le_facetVertexDist hH_facet
    _ ≤ dist q v₀ :=
        facetVertexDist_def P H ▸ PaperLib.Metric.setDist_le_dist_of_mem hq_aff ⟨hv₀, hv₀_not_H⟩
    _ = ‖δ • u‖ := by rw [hq_eq, dist_eq_norm, add_sub_cancel_left]
    _ = δ := by rw [norm_smul, Real.norm_of_nonneg hδ_pos.le, hu_norm, mul_one]

/-- **Beck–Shtern vertex-facet directional scaling inequality** (Beck and Shtern, 2017): if `x`
admits an active-vertex representation on `A`, `y ∈ P`, `a` upper-bounds `⟪r, ·⟫` on `A`, `w`
lower-bounds `⟪r, ·⟫` on `P`, and `0 ≤ ⟪r, x - y⟫`, then
`vertexFacetDist P * ⟪r, x - y⟫ ≤ (A.card : ℝ) * ⟪r, a - w⟫ * ‖x - y‖`. -/
theorem vertexFacetDist_mul_inner_le_card_mul_of_isVertexCombination
    {P : Set E} (hP : IsPolytope P) {A : Finset E} {γ : E → ℝ} {x y r a w : E}
    (hx : IsVertexCombination P A γ x) (hy : y ∈ P)
    (ha : ∀ v ∈ A, ⟪r, v⟫ ≤ ⟪r, a⟫) (hw : ∀ z ∈ P, ⟪r, w⟫ ≤ ⟪r, z⟫)
    (hr : 0 ≤ ⟪r, x - y⟫) :
    vertexFacetDist P * ⟪r, x - y⟫ ≤ (A.card : ℝ) * ⟪r, a - w⟫ * ‖x - y‖ := by
  rcases eq_or_lt_of_le hr with hr0 | hr_pos
  · rw [← hr0, mul_zero]
    exact mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (inner_sub_nonneg_of_bounds hx ha hw)) (norm_nonneg _)
  · have hxy : x ≠ y := fun heq ↦ by simp [heq] at hr_pos
    obtain ⟨t, F, β, z, ht1, hF, hz, hβ_nn, hβ_notF, hβ_sum, ht_eq⟩ :=
      exists_face_scaling_of_isVertexCombination hP hx hy hxy
    obtain ⟨v₀, hv₀A, hv₀_max⟩ := A.exists_max_image β hx.nonempty
    have hcard_β : 1 ≤ (A.card : ℝ) * β v₀ := by
      calc
        (1 : ℝ) = ∑ v ∈ A, β v := hβ_sum.symm
        _ ≤ ∑ _v ∈ A, β v₀ := Finset.sum_le_sum hv₀_max
        _ = (A.card : ℝ) * β v₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hx.nonempty.card_pos
    have hβv₀_pos : 0 < β v₀ := pos_of_mul_pos_right (zero_lt_one.trans_le hcard_β) hcard_pos.le
    obtain ⟨u, c, hu_norm, hP_le, hF_eq, hvf_le⟩ :=
      exists_facet_normal_bound hP hF (hx.subset_extremePoints (Finset.mem_coe.mpr hv₀A))
        (hβ_notF v₀ hv₀A hβv₀_pos)
    have hcs : ∑ v ∈ A, β v * (c - ⟪v, u⟫) ≤ t * ‖x - y‖ := by
      have hsum_eq : ∑ v ∈ A, β v * (c - ⟪v, u⟫) = ⟪z - ∑ v ∈ A, β v • v, u⟫ := by
        rw [inner_sub_left, hF_eq z hz, sum_inner]
        calc
          ∑ v ∈ A, β v * (c - ⟪v, u⟫)
            = (∑ v ∈ A, β v * c) - ∑ v ∈ A, β v * ⟪v, u⟫ := by
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun v _ ↦ mul_sub (β v) c ⟪v, u⟫
          _ = c - ∑ v ∈ A, ⟪β v • v, u⟫ := by
                rw [← Finset.sum_mul, hβ_sum, one_mul]; congr 1
                exact Finset.sum_congr rfl fun v _ ↦ by rw [real_inner_smul_left]
      calc
        ∑ v ∈ A, β v * (c - ⟪v, u⟫) = ⟪z - ∑ v ∈ A, β v • v, u⟫ := hsum_eq
        _ ≤ ‖z - ∑ v ∈ A, β v • v‖ * ‖u‖ := real_inner_le_norm _ _
        _ = ‖(∑ v ∈ A, β v • v) - z‖ := by rw [hu_norm, mul_one, norm_sub_rev]
        _ = ‖t • (x - y)‖ := by rw [← ht_eq]
        _ = t * ‖x - y‖ := by rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans ht1)]
    have hvf_bound : vertexFacetDist P ≤ (A.card : ℝ) * (t * ‖x - y‖) := by
      calc
        vertexFacetDist P
          ≤ ((A.card : ℝ) * β v₀) * vertexFacetDist P :=
              le_mul_of_one_le_left (vertexFacetDist_nonneg P) hcard_β
        _ = (A.card : ℝ) * (β v₀ * vertexFacetDist P) := mul_assoc _ _ _
        _ ≤ (A.card : ℝ) * (β v₀ * (c - ⟪v₀, u⟫)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvf_le hβv₀_pos.le) hcard_pos.le
        _ ≤ (A.card : ℝ) * ∑ v ∈ A, β v * (c - ⟪v, u⟫) :=
              mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (fun v hv ↦ mul_nonneg (hβ_nn v hv)
                  (sub_nonneg.mpr (hP_le v (hx.subset_polytope (Finset.mem_coe.mpr hv))))) hv₀A)
                hcard_pos.le
        _ ≤ (A.card : ℝ) * (t * ‖x - y‖) := mul_le_mul_of_nonneg_left hcs hcard_pos.le
    have htr : t * ⟪r, x - y⟫ ≤ ⟪r, a - w⟫ :=
      mul_inner_le_of_face_scaling hF hz hβ_nn hβ_sum ht_eq ha hw
    calc
      vertexFacetDist P * ⟪r, x - y⟫
        ≤ ((A.card : ℝ) * (t * ‖x - y‖)) * ⟪r, x - y⟫ :=
            mul_le_mul_of_nonneg_right hvf_bound hr_pos.le
      _ = (A.card : ℝ) * (t * ⟪r, x - y⟫) * ‖x - y‖ := by ring
      _ ≤ (A.card : ℝ) * ⟪r, a - w⟫ * ‖x - y‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left htr hcard_pos.le) (norm_nonneg _)

end VertexFacetScaling

/-! ### 6. Sharpness witness on the unit square `[0, 1]²` -/

section UnitSquareSharpness

private lemma isPolytope_unitSquare :
    IsPolytope {p : EuclideanSpace ℝ (Fin 2) | ∀ i, p i ∈ Icc (0 : ℝ) 1} := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have heq : {p : EuclideanSpace ℝ (Fin 2) | ∀ i, p i ∈ Icc (0 : ℝ) 1} =
      segment ℝ 0 e₀ + segment ℝ 0 e₁ := by
    ext p; simp only [mem_ofPred_eq, Set.mem_add]
    refine ⟨fun hp ↦ ⟨p 0 • e₀, ⟨1 - p 0, p 0, sub_nonneg.mpr (hp 0).2, (hp 0).1,
        sub_add_cancel 1 _, by simp⟩, p 1 • e₁, ⟨1 - p 1, p 1, sub_nonneg.mpr (hp 1).2, (hp 1).1,
        sub_add_cancel 1 _, by simp⟩, by ext i; fin_cases i <;> simp [e₀, e₁]⟩, ?_⟩
    rintro ⟨u, ⟨a₀, b₀, ha₀, hb₀, hab₀, rfl⟩, v, ⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩, rfl⟩ i
    fin_cases i <;> simp [e₀, e₁] <;> constructor <;> linarith
  rw [heq]
  exact (isPolytope_segment 0 e₀).add (isPolytope_segment 0 e₁)

private lemma single_mem_extremePoints_unitSquare (j : Fin 2) :
    EuclideanSpace.single j (1 : ℝ) ∈
      ({p : EuclideanSpace ℝ (Fin 2) | ∀ i, p i ∈ Icc (0 : ℝ) 1}).extremePoints ℝ := by
  rw [mem_extremePoints]
  refine ⟨fun i ↦ by fin_cases j <;> fin_cases i <;> simp, fun p hp q hq hseg ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, hmix⟩ := hseg
  have hcoord (i : Fin 2) : a * p i + b * q i = (EuclideanSpace.single j (1 : ℝ)) i := by
    have h := congrArg (fun f : EuclideanSpace ℝ (Fin 2) ↦ f i) hmix
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h
  have hc0 := hcoord 0; have hc1 := hcoord 1
  have hp0 := hp 0; have hp1 := hp 1; have hq0 := hq 0; have hq1 := hq 1
  fin_cases j
  · simp at hc0 hc1
    constructor <;> refine PiLp.ext fun i ↦ ?_ <;> fin_cases i <;>
      dsimp [EuclideanSpace.single] <;> simp <;>
      nlinarith [hp0.1, hp0.2, hp1.1, hp1.2, hq0.1, hq0.2, hq1.1, hq1.2]
  · simp at hc0 hc1
    constructor <;> refine PiLp.ext fun i ↦ ?_ <;> fin_cases i <;>
      dsimp [EuclideanSpace.single] <;> simp <;>
      nlinarith [hp0.1, hp0.2, hp1.1, hp1.2, hq0.1, hq0.2, hq1.1, hq1.2]

/-- **Directional scaling sharpness on `[0, 1]²`**: on the unit square
`P = {p : EuclideanSpace ℝ (Fin 2) | ∀ i, p i ∈ Set.Icc 0 1}` with active set `A = {e₀, e₁}`,
midpoint `x = (1 / 2) • e₀ + (1 / 2) • e₁`, origin `y = 0`, direction `r = e₀ + e₁`, active
maximizer `a = e₀`, and global minimizer `w = 0`, `P` is a polytope with strictly positive
pyramidal width, `x` is an active-vertex combination on `A`, `⟪r, x - y⟫ = 1`, and
`pyramidalWidth P ≤ ⟪r, a - w⟫ * ‖x - y‖ = 1 / √2`. -/
theorem unitSquare_directionalScaling_sharpness :
    let P : Set (EuclideanSpace ℝ (Fin 2)) := {p | ∀ i, p i ∈ Icc (0 : ℝ) 1}
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let A : Finset (EuclideanSpace ℝ (Fin 2)) := {e₀, e₁}
    let x : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁
    let y : EuclideanSpace ℝ (Fin 2) := 0
    let r : EuclideanSpace ℝ (Fin 2) := e₀ + e₁
    IsPolytope P ∧ IsVertexCombination P A (fun _ ↦ 1 / 2) x ∧
      0 < pyramidalWidth P ∧ pyramidalWidth P ≤ 1 / Real.sqrt 2 ∧
      ⟪r, x - y⟫ = 1 ∧ ⟪r, e₀ - 0⟫ * ‖x - y‖ = 1 / Real.sqrt 2 := by
  intro P e₀ e₁ A x y r
  have hP : IsPolytope P := isPolytope_unitSquare
  have he₀ : e₀ ∈ P.extremePoints ℝ := single_mem_extremePoints_unitSquare 0
  have he₁ : e₁ ∈ P.extremePoints ℝ := single_mem_extremePoints_unitSquare 1
  have he₀₁ : e₀ ≠ e₁ := fun h ↦ by
    have := congrArg (fun f : EuclideanSpace ℝ (Fin 2) ↦ f 0) h; simp [e₀, e₁] at this
  have hx : IsVertexCombination P A (fun _ ↦ 1 / 2) x := by
    refine ⟨fun v hv ↦ ?_, ⟨e₀, Finset.mem_insert_self _ _⟩, fun _ _ ↦ by norm_num, ?_, ?_⟩
    · simp only [A, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hv
      exact hv.elim (· ▸ he₀) (· ▸ he₁)
    · simp only [A, Finset.sum_pair he₀₁]; norm_num
    · simp only [A, Finset.sum_pair he₀₁]; rfl
  have hr_xy : ⟪r, x - y⟫ = 1 := by
    simp only [r, x, y, sub_zero, inner_add_left, inner_add_right, real_inner_smul_right,
      e₀, e₁, EuclideanSpace.inner_single_right]; norm_num
  have hnorm_x : ‖x - y‖ = 1 / Real.sqrt 2 := by
    have hsq : ‖x - y‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [← real_inner_self_eq_norm_sq, sub_zero]
      simp only [x, inner_add_left, inner_add_right, real_inner_smul_right,
        e₀, e₁, EuclideanSpace.inner_single_right]
      norm_num
    have h12 : (1 / 2 : ℝ) = (1 / Real.sqrt 2) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    rw [← Real.sqrt_sq (norm_nonneg (x - y)), hsq, h12, Real.sqrt_sq (by positivity)]
  have hr_aw : ⟪r, e₀ - 0⟫ = 1 := by
    simp [r, e₀, e₁, inner_add_left, EuclideanSpace.inner_single_right]
  have hrhs : ⟪r, e₀ - 0⟫ * ‖x - y‖ = 1 / Real.sqrt 2 := by rw [hr_aw, hnorm_x, one_mul]
  have hpwidth_le : pyramidalWidth P ≤ 1 / Real.sqrt 2 := by
    have hscale := pyramidalWidth_mul_inner_le_of_isVertexCombination (y := y) (r := r)
      (a := e₀) (w := 0) hP hx
      (fun i ↦ by dsimp [y]; exact ⟨le_rfl, zero_le_one⟩)
      (fun v hv ↦ by
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;>
          simp [r, e₀, e₁, inner_add_left, EuclideanSpace.inner_single_right])
      (fun z hz ↦ by
        rw [inner_zero_right]
        have hrz : ⟪r, z⟫ = z 0 + z 1 := by
          simp [r, e₀, e₁, inner_add_left, EuclideanSpace.inner_single_left]
        rw [hrz]
        linarith [(hz 0).1, (hz 1).1])
      (by linarith)
    rw [hr_xy, mul_one, hrhs] at hscale
    exact hscale
  exact ⟨hP, hx, pyramidalWidth_pos hP ⟨e₀, he₀, e₁, he₁, he₀₁⟩, hpwidth_le, hr_xy, hrhs⟩

end UnitSquareSharpness

end Convex
