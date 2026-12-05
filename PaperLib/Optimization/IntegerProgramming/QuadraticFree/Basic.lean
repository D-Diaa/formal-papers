module

public import PaperLib.Optimization.LatticeFree.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Homogeneous Quadratic-Free Sets, Non-Expansive Sphere Maps, and Exposing Sequences

Foundational theory of homogeneous reverse-norm quadratic-free convex sets, sphere-nonexpansive
maps, their associated intersection cones, and exposing sequences on real inner product spaces and
their `ℓ₂`-products `WithLp 2 (E × F)`:

1. **Homogeneous reverse-norm cone (`quadCone`)**: `Q_h = {z ∈ E ×_2 F | ‖z.fst‖ ≤ ‖z.snd‖}`,
   its squared-norm characterization, closedness, conic and symmetry invariance, and topological
   interior `{z | ‖z.fst‖ < ‖z.snd‖}` when `E` is nontrivial.
2. **Quadratic-free closed convex sets (`IsQuadFree`, `IsMaximalQuadFree`, `IsFullDim`)**:
   equivalence with `Optimization.LatticeFree.IsLatticeFreeOn` and (in finite dimension)
   `Optimization.LatticeFree.IsMaximalLatticeFreeConvex`, affine-span characterization of
   full-dimensionality, and the reverse-norm characterization `∀ z ∈ K, ‖z.snd‖ ≤ ‖z.fst‖` of
   full-dimensional `Q_h`-free sets.
3. **Non-expansive sphere maps (`IsSphereNonexpansive`)**: Lipschitz-`1` equivalence, continuity,
   inner-product characterization `⟪β₁, β₂⟫ ≤ ⟪Γ β₁, Γ β₂⟫`, and conic norm contraction
   `‖∑ i, w i • β i‖ ≤ ‖∑ i, w i • Γ (β i)‖` for nonnegative weights.
4. **Sphere-map cones (`gammaConeSlice`, `gammaCone`)**: closedness, convexity, conic structure,
   `Q_h`-freeness whenever `∀ β, ‖Γ β‖ ≤ 1` and `F` is nontrivial, and the Hahn–Banach
   characterization `IsFullDim (gammaCone (Subtype.val ∘ Γ)) ↔ 0 ∉ convexHull ℝ (range Γ)` for
   non-expansive sphere maps in finite dimension.
5. **Exposing sequences (`IsExposingSeq`)**: monotonicity, closure and convex-hull invariance,
   constant boundary exposing sequences on half-spaces, Hahn–Banach validity transfer to convex
   supersets, and sufficient condition for maximality of `gammaCone Γ`.
6. **Non-vacuity and sharpness witnesses**: the orthogonal-pair map on
   `EuclideanSpace ℝ (Fin 2)` × `EuclideanSpace ℝ (Fin 1)` (satisfying `IsSphereNonexpansive`,
   `0 ∉ convexHull`, `IsFullDim`, `IsQuadFree`, `IsExposingSeq`, and `IsMaximalQuadFree`), paired
   with antipodal and non-contractive sharpness witnesses.

## Main declarations

- `PaperLib.Optimization.QuadraticFree.quadCone`,
  `PaperLib.Optimization.QuadraticFree.interior_quadCone`
- `PaperLib.Optimization.QuadraticFree.IsQuadFree`,
  `PaperLib.Optimization.QuadraticFree.IsMaximalQuadFree`,
  `PaperLib.Optimization.QuadraticFree.IsFullDim`,
  `PaperLib.Optimization.QuadraticFree.isMaximalQuadFree_iff_isMaximalLatticeFreeConvex`,
  `PaperLib.Optimization.QuadraticFree.isFullDim_iff_affineSpan_eq_top`,
  `PaperLib.Optimization.QuadraticFree.isQuadFree_quadCone_iff_forall_norm_snd_le`
- `PaperLib.Optimization.QuadraticFree.IsSphereNonexpansive`,
  `PaperLib.Optimization.QuadraticFree.isSphereNonexpansive_iff_inner_le`,
  `PaperLib.Optimization.QuadraticFree.continuous_of_isSphereNonexpansive`
- `PaperLib.Optimization.QuadraticFree.gammaNormal`,
  `PaperLib.Optimization.QuadraticFree.gammaConeSlice`,
  `PaperLib.Optimization.QuadraticFree.gammaCone`,
  `PaperLib.Optimization.QuadraticFree.isQuadFree_gammaCone_of_norm_le_one`,
  `PaperLib.Optimization.QuadraticFree.isFullDim_gammaCone_iff_zero_notMem_convexHull`
- `PaperLib.Optimization.QuadraticFree.IsExposingSeq`,
  `PaperLib.Optimization.QuadraticFree.inner_le_of_isExposingSeq_of_notMem_interior`,
  `PaperLib.Optimization.QuadraticFree.isMaximalQuadFree_gammaCone_of_forall_isExposingSeq`
- `PaperLib.Optimization.QuadraticFree.orthogonalPairGamma`,
  `PaperLib.Optimization.QuadraticFree.isMaximalQuadFree_gammaCone_orthogonalPairGamma`
-/

public section

open Set Filter Topology
open scoped InnerProductSpace NNReal ENNReal

namespace PaperLib.Optimization.QuadraticFree

private lemma withLp_prod_ext {p : ℝ≥0∞} {α β : Type*}
    {x y : WithLp p (α × β)} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  (WithLp.equiv p (α × β)).injective (Prod.ext h1 h2)

/-! ### 1. Homogeneous reverse-norm cone `quadCone` -/

section QuadCone

/-- The homogeneous reverse-norm cone `{z ∈ E ×_2 F | ‖z.fst‖ ≤ ‖z.snd‖}` on the `ℓ₂`-product
`WithLp 2 (E × F)`, representing the sublevel set `‖z.fst‖^2 - ‖z.snd‖^2 ≤ 0`. -/
def quadCone (E F : Type*) [NormedAddCommGroup E] [NormedAddCommGroup F] :
    Set (WithLp 2 (E × F)) :=
  {z | ‖z.fst‖ ≤ ‖z.snd‖}

lemma quadCone_def (E F : Type*) [NormedAddCommGroup E] [NormedAddCommGroup F] :
    quadCone E F = {z | ‖z.fst‖ ≤ ‖z.snd‖} := by rfl

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

@[simp, grind =]
theorem mem_quadCone_iff {z : WithLp 2 (E × F)} :
    z ∈ quadCone E F ↔ ‖z.fst‖ ≤ ‖z.snd‖ := Iff.rfl

/-- Squared-norm characterization of membership in `quadCone E F`. -/
theorem mem_quadCone_iff_sq_le {z : WithLp 2 (E × F)} :
    z ∈ quadCone E F ↔ ‖z.fst‖ ^ 2 ≤ ‖z.snd‖ ^ 2 :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm

/-- Homogeneous quadratic-form characterization `‖z.fst‖^2 - ‖z.snd‖^2 ≤ 0` of `quadCone E F`. -/
theorem mem_quadCone_iff_sub_sq_nonpos {z : WithLp 2 (E × F)} :
    z ∈ quadCone E F ↔ ‖z.fst‖ ^ 2 - ‖z.snd‖ ^ 2 ≤ 0 :=
  mem_quadCone_iff_sq_le.trans sub_nonpos.symm

/-- The homogeneous reverse-norm cone `quadCone E F` is closed. -/
theorem isClosed_quadCone : IsClosed (quadCone E F) :=
  isClosed_le (continuous_norm.comp (WithLp.continuous_fst 2 E F))
    (continuous_norm.comp (WithLp.continuous_snd 2 E F))

theorem zero_mem_quadCone : (0 : WithLp 2 (E × F)) ∈ quadCone E F := by simp

/-- Negation preserves `quadCone E F`. -/
theorem neg_mem_quadCone {z : WithLp 2 (E × F)} (hz : z ∈ quadCone E F) :
    -z ∈ quadCone E F := by simpa using hz

theorem neg_mem_quadCone_iff {z : WithLp 2 (E × F)} :
    -z ∈ quadCone E F ↔ z ∈ quadCone E F := by simp

/-- Scalar multiplication by any real scalar preserves `quadCone E F`. -/
theorem smul_mem_quadCone [NormedSpace ℝ E] [NormedSpace ℝ F] {t : ℝ}
    {z : WithLp 2 (E × F)} (hz : z ∈ quadCone E F) : t • z ∈ quadCone E F := by
  rw [mem_quadCone_iff, WithLp.smul_fst, WithLp.smul_snd, norm_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left hz (norm_nonneg t)

/-- Any point satisfying `‖z.fst‖ < ‖z.snd‖` lies in the interior of `quadCone E F`. -/
theorem mem_interior_quadCone_of_norm_lt {z : WithLp 2 (E × F)} (h : ‖z.fst‖ < ‖z.snd‖) :
    z ∈ interior (quadCone E F) :=
  interior_maximal (fun _ hw ↦ le_of_lt hw)
    (isOpen_lt (continuous_norm.comp (WithLp.continuous_fst 2 E F))
      (continuous_norm.comp (WithLp.continuous_snd 2 E F))) h

/-- When `E` is nontrivial, `interior (quadCone E F) = {z | ‖z.fst‖ < ‖z.snd‖}`. -/
theorem interior_quadCone [NormedSpace ℝ E] [Nontrivial E] :
    interior (quadCone E F) = {z : WithLp 2 (E × F) | ‖z.fst‖ < ‖z.snd‖} := by
  refine Subset.antisymm (fun z hz ↦ ?_) (fun _ hw ↦ mem_interior_quadCone_of_norm_lt hw)
  refine lt_of_le_of_ne (mem_quadCone_iff.mp (interior_subset hz)) fun heq ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  by_cases hzf : z.fst = 0
  · obtain ⟨u, hu_ne⟩ := exists_ne (0 : E)
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have hzs : ‖z.snd‖ = 0 := by simpa [hzf] using heq.symm
    let δ : ℝ := r / (2 * ‖u‖)
    have hδ : 0 < δ := div_pos hr (by positivity)
    let w : WithLp 2 (E × F) := WithLp.toLp 2 (δ • u, z.snd)
    have hw_dist : dist w z < r := by
      rw [dist_eq_norm, show w - z = WithLp.toLp 2 (δ • u, 0) from
        withLp_prod_ext (by simp [w, hzf]) (by simp [w]),
        WithLp.norm_toLp_fst 2 E F, norm_smul, Real.norm_of_nonneg hδ.le,
        show δ * ‖u‖ = r / 2 by dsimp only [δ]; field_simp]
      exact half_lt_self hr
    have hw_mem := mem_quadCone_iff.mp (interior_subset (hball hw_dist))
    simp only [w, WithLp.toLp_fst, WithLp.toLp_snd, hzs, norm_smul,
      Real.norm_of_nonneg hδ.le] at hw_mem
    nlinarith
  · have hzf_pos : 0 < ‖z.fst‖ := norm_pos_iff.mpr hzf
    let δ : ℝ := r / (2 * ‖z.fst‖)
    have hδ : 0 < δ := div_pos hr (by positivity)
    let w : WithLp 2 (E × F) := WithLp.toLp 2 ((1 + δ) • z.fst, z.snd)
    have hw_dist : dist w z < r := by
      rw [dist_eq_norm, show w - z = WithLp.toLp 2 (δ • z.fst, 0) from
        withLp_prod_ext (by simp [w, add_smul]) (by simp [w]),
        WithLp.norm_toLp_fst 2 E F, norm_smul, Real.norm_of_nonneg hδ.le,
        show δ * ‖z.fst‖ = r / 2 by dsimp only [δ]; field_simp]
      exact half_lt_self hr
    have hw_mem := mem_quadCone_iff.mp (interior_subset (hball hw_dist))
    simp only [w, WithLp.toLp_fst, WithLp.toLp_snd, ← heq, norm_smul,
      Real.norm_of_nonneg (by linarith : 0 ≤ 1 + δ)] at hw_mem
    nlinarith

end QuadCone

/-! ### 2. `S`-free closed convex sets, maximality, and full-dimensionality -/

section QuadFreeCore

variable {X : Type*} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]

/-- A subset `K` of a real topological vector space is **`S`-free** (in the closed-convex
quadratic-free convention) if `K` is closed, convex, and its interior is disjoint from `S`. -/
def IsQuadFree (S K : Set X) : Prop :=
  IsClosed K ∧ Convex ℝ K ∧ Disjoint (interior K) S

lemma isQuadFree_def (S K : Set X) :
    IsQuadFree S K = (IsClosed K ∧ Convex ℝ K ∧ Disjoint (interior K) S) := by rfl

@[grind =]
lemma isQuadFree_iff {S K : Set X} :
    IsQuadFree S K ↔ IsClosed K ∧ Convex ℝ K ∧ Disjoint (interior K) S := Iff.rfl

theorem IsQuadFree.isClosed {S K : Set X} (h : IsQuadFree S K) : IsClosed K := h.1

theorem IsQuadFree.convex {S K : Set X} (h : IsQuadFree S K) : Convex ℝ K := h.2.1

theorem IsQuadFree.disjoint_interior {S K : Set X} (h : IsQuadFree S K) :
    Disjoint (interior K) S := h.2.2

theorem IsQuadFree.isLatticeFreeOn {S K : Set X} (h : IsQuadFree S K) :
    Optimization.LatticeFree.IsLatticeFreeOn S K := h.2.2

/-- Bridge between `IsQuadFree` and `Optimization.LatticeFree.IsLatticeFreeOn`. -/
theorem isQuadFree_iff_isLatticeFreeOn {S K : Set X} :
    IsQuadFree S K ↔
      IsClosed K ∧ Convex ℝ K ∧ Optimization.LatticeFree.IsLatticeFreeOn S K := Iff.rfl

/-- Shrinking the forbidden set `S` preserves `IsQuadFree`. -/
theorem IsQuadFree.anti_left {S₁ S₂ K : Set X} (h : IsQuadFree S₂ K) (hS : S₁ ⊆ S₂) :
    IsQuadFree S₁ K :=
  ⟨h.isClosed, h.convex, h.disjoint_interior.mono_right hS⟩

/-- Any closed convex subset of an `IsQuadFree` set is `IsQuadFree`. -/
theorem IsQuadFree.mono_of_isClosed_convex {S K₁ K₂ : Set X} (h : IsQuadFree S K₂)
    (hclosed : IsClosed K₁) (hconv : Convex ℝ K₁) (hsub : K₁ ⊆ K₂) : IsQuadFree S K₁ :=
  ⟨hclosed, hconv, h.disjoint_interior.mono_left (interior_mono hsub)⟩

/-- The intersection of two `IsQuadFree` sets is `IsQuadFree`. -/
theorem IsQuadFree.inter {S K₁ K₂ : Set X} (h₁ : IsQuadFree S K₁) (h₂ : IsQuadFree S K₂) :
    IsQuadFree S (K₁ ∩ K₂) :=
  h₁.mono_of_isClosed_convex (h₁.isClosed.inter h₂.isClosed) (h₁.convex.inter h₂.convex)
    inter_subset_left

theorem isQuadFree_empty (S : Set X) : IsQuadFree S (∅ : Set X) :=
  ⟨isClosed_empty, convex_empty, by simp⟩

/-- A subset `K` is a **maximal `S`-free closed convex set** if `IsQuadFree S K` holds and `K` is
inclusion-wise maximal among all subsets satisfying `IsQuadFree S`. -/
def IsMaximalQuadFree (S K : Set X) : Prop :=
  IsQuadFree S K ∧ ∀ K' : Set X, IsQuadFree S K' → K ⊆ K' → K' = K

lemma isMaximalQuadFree_def (S K : Set X) :
    IsMaximalQuadFree S K =
      (IsQuadFree S K ∧ ∀ K' : Set X, IsQuadFree S K' → K ⊆ K' → K' = K) := by rfl

@[grind =]
lemma isMaximalQuadFree_iff {S K : Set X} :
    IsMaximalQuadFree S K ↔
      IsQuadFree S K ∧ ∀ K' : Set X, IsQuadFree S K' → K ⊆ K' → K' = K := Iff.rfl

theorem IsMaximalQuadFree.isQuadFree {S K : Set X} (h : IsMaximalQuadFree S K) :
    IsQuadFree S K := h.1

theorem IsMaximalQuadFree.isClosed {S K : Set X} (h : IsMaximalQuadFree S K) :
    IsClosed K := h.1.isClosed

theorem IsMaximalQuadFree.convex {S K : Set X} (h : IsMaximalQuadFree S K) :
    Convex ℝ K := h.1.convex

theorem IsMaximalQuadFree.disjoint_interior {S K : Set X} (h : IsMaximalQuadFree S K) :
    Disjoint (interior K) S := h.1.disjoint_interior

theorem IsMaximalQuadFree.eq_of_subset {S K K' : Set X} (h : IsMaximalQuadFree S K)
    (hK' : IsQuadFree S K') (hsub : K ⊆ K') : K' = K :=
  h.2 K' hK' hsub

end QuadFreeCore

section FullDimCore

variable {X : Type*} [TopologicalSpace X]

/-- A subset `K` of a topological space is **full-dimensional** if its interior is nonempty. -/
def IsFullDim (K : Set X) : Prop := (interior K).Nonempty

lemma isFullDim_def (K : Set X) : IsFullDim K = (interior K).Nonempty := by rfl

@[simp, grind =]
lemma isFullDim_iff {K : Set X} : IsFullDim K ↔ (interior K).Nonempty := Iff.rfl

theorem IsFullDim.nonempty {K : Set X} (h : IsFullDim K) : K.Nonempty :=
  Set.Nonempty.mono interior_subset h

theorem IsFullDim.mono {K₁ K₂ : Set X} (h : IsFullDim K₁) (hsub : K₁ ⊆ K₂) : IsFullDim K₂ :=
  Set.Nonempty.mono (interior_mono hsub) h

end FullDimCore

section LinearEquivInvariance

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- Continuous linear equivalences preserve `IsQuadFree`. -/
theorem IsQuadFree.image_continuousLinearEquiv {S K : Set X} (h : IsQuadFree S K)
    (e : X ≃L[ℝ] Y) : IsQuadFree (e '' S) (e '' K) :=
  ⟨e.toHomeomorph.isClosed_image.mpr h.isClosed, h.convex.linear_image e.toLinearMap,
    h.isLatticeFreeOn.image_continuousLinearEquiv e⟩

theorem isQuadFree_image_continuousLinearEquiv_iff {S K : Set X} (e : X ≃L[ℝ] Y) :
    IsQuadFree (e '' S) (e '' K) ↔ IsQuadFree S K :=
  ⟨fun h ↦ by simpa [Set.image_image] using h.image_continuousLinearEquiv e.symm,
    fun h ↦ h.image_continuousLinearEquiv e⟩

/-- Continuous linear equivalences preserve `IsMaximalQuadFree`. -/
theorem IsMaximalQuadFree.image_continuousLinearEquiv {S K : Set X} (h : IsMaximalQuadFree S K)
    (e : X ≃L[ℝ] Y) : IsMaximalQuadFree (e '' S) (e '' K) := by
  refine ⟨h.isQuadFree.image_continuousLinearEquiv e, fun K' hK' hsub ↦ ?_⟩
  have hsub' : K ⊆ e.symm '' K' := fun x hx ↦ ⟨e x, hsub ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  have hqf' : IsQuadFree S (e.symm '' K') := by
    rw [show S = e.symm '' (e '' S) by ext x; simp]
    exact hK'.image_continuousLinearEquiv e.symm
  calc K' = e '' (e.symm '' K') := by ext y; simp
    _ = e '' K := congrArg (e '' ·) (h.eq_of_subset hqf' hsub')

theorem isMaximalQuadFree_image_continuousLinearEquiv_iff {S K : Set X} (e : X ≃L[ℝ] Y) :
    IsMaximalQuadFree (e '' S) (e '' K) ↔ IsMaximalQuadFree S K :=
  ⟨fun h ↦ by simpa [Set.image_image] using h.image_continuousLinearEquiv e.symm,
    fun h ↦ h.image_continuousLinearEquiv e⟩

/-- Continuous linear equivalences preserve `IsFullDim`. -/
theorem IsFullDim.image_continuousLinearEquiv {K : Set X} (h : IsFullDim K) (e : X ≃L[ℝ] Y) :
    IsFullDim (e '' K) := by
  have hhomeo : e '' interior K = interior (e '' K) := e.toHomeomorph.image_interior K
  rw [isFullDim_iff, ← hhomeo]
  exact h.image e

theorem isFullDim_image_continuousLinearEquiv_iff {K : Set X} (e : X ≃L[ℝ] Y) :
    IsFullDim (e '' K) ↔ IsFullDim K :=
  ⟨fun h ↦ by simpa [Set.image_image] using h.image_continuousLinearEquiv e.symm,
    fun h ↦ h.image_continuousLinearEquiv e⟩

end LinearEquivInvariance

section NormedBridges

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every closed convex full-dimensional set in a real normed space equals
`closure (interior K)`. -/
theorem closure_interior_eq_of_isClosed_of_convex_of_isFullDim {K : Set X}
    (hclosed : IsClosed K) (hconv : Convex ℝ K) (hfull : IsFullDim K) :
    closure (interior K) = K :=
  (hconv.closure_interior_eq_closure_of_nonempty_interior hfull).trans hclosed.closure_eq

/-- On a finite-dimensional real normed space, closure of a convex set preserves its interior. -/
theorem interior_closure_eq_interior_of_convex [FiniteDimensional ℝ X] {K : Set X}
    (hconv : Convex ℝ K) : interior (closure K) = interior K := by
  rcases (interior K).eq_empty_or_nonempty with hemp | hint
  · have hne_top : affineSpan ℝ K ≠ ⊤ := fun htop ↦ by
      obtain ⟨x, hx⟩ := hconv.interior_nonempty_iff_affineSpan_eq_top.mpr htop
      rw [hemp] at hx; exact hx
    have hcl_sub : closure K ⊆ (affineSpan ℝ K : Set X) :=
      closure_minimal (subset_affineSpan ℝ K) (affineSpan ℝ K).isClosed_of_finiteDimensional
    have hcl_ne_top : affineSpan ℝ (closure K) ≠ ⊤ := fun htop ↦
      hne_top (top_unique (htop ▸ affineSpan_le.mpr hcl_sub))
    have hemp' : interior (closure K) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      hcl_ne_top (hconv.closure.interior_nonempty_iff_affineSpan_eq_top.mp ⟨x, hx⟩)
    rw [hemp', hemp]
  · exact hconv.interior_closure_eq_interior_of_nonempty_interior hint

/-- On a finite-dimensional real normed space, the closure of a convex `S`-free set satisfies
`IsQuadFree`. -/
theorem isQuadFree_closure_of_convex [FiniteDimensional ℝ X] {S K : Set X} (hconv : Convex ℝ K)
    (hlf : Optimization.LatticeFree.IsLatticeFreeOn S K) : IsQuadFree S (closure K) :=
  ⟨isClosed_closure, hconv.closure, by rwa [interior_closure_eq_interior_of_convex hconv]⟩

/-- In a finite-dimensional real normed space, `IsMaximalQuadFree S K` is equivalent to
`Optimization.LatticeFree.IsMaximalLatticeFreeConvex S K`. -/
theorem isMaximalQuadFree_iff_isMaximalLatticeFreeConvex [FiniteDimensional ℝ X] {S K : Set X} :
    IsMaximalQuadFree S K ↔ Optimization.LatticeFree.IsMaximalLatticeFreeConvex S K := by
  refine ⟨fun h ↦ ⟨h.convex, h.disjoint_interior, fun K' hconv' hlf' hsub ↦ ?_⟩, fun h ↦
    ⟨⟨h.isClosed, h.convex, h.isLatticeFreeOn⟩,
      fun K' hK' hsub ↦ h.eq_of_subset hK'.convex hK'.isLatticeFreeOn hsub⟩⟩
  have hcl_eq := h.eq_of_subset (isQuadFree_closure_of_convex hconv' hlf')
    (hsub.trans subset_closure)
  exact Subset.antisymm (subset_closure.trans_eq hcl_eq) hsub

/-- On a finite-dimensional real normed space, a convex set is full-dimensional iff its affine span
is `⊤`. -/
theorem isFullDim_iff_affineSpan_eq_top [FiniteDimensional ℝ X] {K : Set X} (hK : Convex ℝ K) :
    IsFullDim K ↔ affineSpan ℝ K = ⊤ :=
  hK.interior_nonempty_iff_affineSpan_eq_top

end NormedBridges

section QuadConeFreeness

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every point of a full-dimensional `quadCone E F`-free set satisfies `‖z.snd‖ ≤ ‖z.fst‖`. -/
theorem norm_snd_le_norm_fst_of_isQuadFree_of_isFullDim {K : Set (WithLp 2 (E × F))}
    (hK : IsQuadFree (quadCone E F) K) (hfull : IsFullDim K) {z : WithLp 2 (E × F)}
    (hz : z ∈ K) : ‖z.snd‖ ≤ ‖z.fst‖ := by
  have hsub : interior K ⊆ {w : WithLp 2 (E × F) | ‖w.snd‖ ≤ ‖w.fst‖} := fun w hw ↦ by
    have hnot : w ∉ quadCone E F := Set.disjoint_left.mp hK.disjoint_interior hw
    change ‖w.snd‖ ≤ ‖w.fst‖
    exact le_of_lt (not_le.mp (mem_quadCone_iff.not.mp hnot))
  have hcl : IsClosed {w : WithLp 2 (E × F) | ‖w.snd‖ ≤ ‖w.fst‖} :=
    isClosed_le (continuous_norm.comp (WithLp.continuous_snd 2 E F))
      (continuous_norm.comp (WithLp.continuous_fst 2 E F))
  rw [← closure_interior_eq_of_isClosed_of_convex_of_isFullDim hK.isClosed hK.convex hfull] at hz
  exact closure_minimal hsub hcl hz

/-- When `F` is nontrivial, any closed convex set contained in `{z | ‖z.snd‖ ≤ ‖z.fst‖}` is
`quadCone E F`-free. -/
theorem isQuadFree_quadCone_of_forall_norm_snd_le [Nontrivial F] {K : Set (WithLp 2 (E × F))}
    (hclosed : IsClosed K) (hconv : Convex ℝ K) (hle : ∀ z ∈ K, ‖z.snd‖ ≤ ‖z.fst‖) :
    IsQuadFree (quadCone E F) K := by
  refine ⟨hclosed, hconv, Set.disjoint_left.mpr fun z hz_int hz_quad ↦ ?_⟩
  have heq : ‖z.fst‖ = ‖z.snd‖ := le_antisymm hz_quad (hle z (interior_subset hz_int))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz_int
  by_cases hzs : z.snd = 0
  · have hzf : ‖z.fst‖ = 0 := by simpa [hzs] using heq
    obtain ⟨v, hv_ne⟩ := exists_ne (0 : F)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let δ : ℝ := r / (2 * ‖v‖)
    have hδ : 0 < δ := div_pos hr (by positivity)
    let w : WithLp 2 (E × F) := WithLp.toLp 2 (z.fst, δ • v)
    have hw_dist : dist w z < r := by
      rw [dist_eq_norm, show w - z = WithLp.toLp 2 (0, δ • v) from
        withLp_prod_ext (by simp [w]) (by simp [w, hzs]),
        WithLp.norm_toLp_snd 2 E F, norm_smul, Real.norm_of_nonneg hδ.le,
        show δ * ‖v‖ = r / 2 by dsimp only [δ]; field_simp]
      exact half_lt_self hr
    have hw_le := hle w (interior_subset (hball hw_dist))
    simp only [w, WithLp.toLp_fst, WithLp.toLp_snd, hzf, norm_smul,
      Real.norm_of_nonneg hδ.le] at hw_le
    nlinarith
  · have hzs_pos : 0 < ‖z.snd‖ := norm_pos_iff.mpr hzs
    let δ : ℝ := r / (2 * ‖z.snd‖)
    have hδ : 0 < δ := div_pos hr (by positivity)
    let w : WithLp 2 (E × F) := WithLp.toLp 2 (z.fst, (1 + δ) • z.snd)
    have hw_dist : dist w z < r := by
      rw [dist_eq_norm, show w - z = WithLp.toLp 2 (0, δ • z.snd) from
        withLp_prod_ext (by simp [w]) (by simp [w, add_smul]),
        WithLp.norm_toLp_snd 2 E F, norm_smul, Real.norm_of_nonneg hδ.le,
        show δ * ‖z.snd‖ = r / 2 by dsimp only [δ]; field_simp]
      exact half_lt_self hr
    have hw_le := hle w (interior_subset (hball hw_dist))
    simp only [w, WithLp.toLp_fst, WithLp.toLp_snd, heq, norm_smul,
      Real.norm_of_nonneg (by linarith : 0 ≤ 1 + δ)] at hw_le
    nlinarith

/-- When `F` is nontrivial, a closed convex full-dimensional set `K` is `quadCone E F`-free iff
`∀ z ∈ K, ‖z.snd‖ ≤ ‖z.fst‖`. -/
theorem isQuadFree_quadCone_iff_forall_norm_snd_le [Nontrivial F] {K : Set (WithLp 2 (E × F))}
    (hclosed : IsClosed K) (hconv : Convex ℝ K) (hfull : IsFullDim K) :
    IsQuadFree (quadCone E F) K ↔ ∀ z ∈ K, ‖z.snd‖ ≤ ‖z.fst‖ :=
  ⟨fun h _ hz ↦ norm_snd_le_norm_fst_of_isQuadFree_of_isFullDim h hfull hz,
    isQuadFree_quadCone_of_forall_norm_snd_le hclosed hconv⟩

end QuadConeFreeness

/-! ### 3. Non-expansive sphere maps -/

section SphereNonexpansiveNormed

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

/-- A map between unit spheres `Γ : sphere 0 1 → sphere 0 1` is **non-expansive** if it is
`1`-Lipschitz with respect to the ambient norms. -/
def IsSphereNonexpansive (Γ : Metric.sphere (0 : F) 1 → Metric.sphere (0 : E) 1) : Prop :=
  ∀ β₁ β₂ : Metric.sphere (0 : F) 1, ‖(Γ β₁ : E) - (Γ β₂ : E)‖ ≤ ‖(β₁ : F) - (β₂ : F)‖

lemma isSphereNonexpansive_def (Γ : Metric.sphere (0 : F) 1 → Metric.sphere (0 : E) 1) :
    IsSphereNonexpansive Γ =
      ∀ β₁ β₂ : Metric.sphere (0 : F) 1, ‖(Γ β₁ : E) - (Γ β₂ : E)‖ ≤ ‖(β₁ : F) - (β₂ : F)‖ := by rfl

@[grind =]
lemma isSphereNonexpansive_iff {Γ : Metric.sphere (0 : F) 1 → Metric.sphere (0 : E) 1} :
    IsSphereNonexpansive Γ ↔
      ∀ β₁ β₂ : Metric.sphere (0 : F) 1, ‖(Γ β₁ : E) - (Γ β₂ : E)‖ ≤ ‖(β₁ : F) - (β₂ : F)‖ :=
  Iff.rfl

/-- `IsSphereNonexpansive Γ` is equivalent to `LipschitzWith 1 Γ`. -/
theorem isSphereNonexpansive_iff_lipschitzWith_one
    {Γ : Metric.sphere (0 : F) 1 → Metric.sphere (0 : E) 1} :
    IsSphereNonexpansive Γ ↔ LipschitzWith 1 Γ := by
  rw [isSphereNonexpansive_iff, lipschitzWith_iff_dist_le_mul]; simp [Subtype.dist_eq, dist_eq_norm]

/-- Every sphere-nonexpansive map is continuous. -/
theorem continuous_of_isSphereNonexpansive
    {Γ : Metric.sphere (0 : F) 1 → Metric.sphere (0 : E) 1} (hΓ : IsSphereNonexpansive Γ) :
    Continuous Γ :=
  (isSphereNonexpansive_iff_lipschitzWith_one.mp hΓ).continuous

alias IsSphereNonexpansive.continuous := continuous_of_isSphereNonexpansive

/-- The ambient-space composition `β ↦ (Γ β : E)` of a sphere-nonexpansive map is continuous. -/
theorem IsSphereNonexpansive.continuous_coe
    {Γ : Metric.sphere (0 : F) 1 → Metric.sphere (0 : E) 1} (hΓ : IsSphereNonexpansive Γ) :
    Continuous fun β ↦ (Γ β : E) :=
  continuous_subtype_val.comp hΓ.continuous

/-- Every constant map between unit spheres is non-expansive. -/
theorem isSphereNonexpansive_const (u : Metric.sphere (0 : E) 1) :
    IsSphereNonexpansive (fun _ : Metric.sphere (0 : F) 1 ↦ u) :=
  fun _ _ ↦ by simp [norm_nonneg]

/-- The identity map on any unit sphere is non-expansive. -/
theorem isSphereNonexpansive_id :
    IsSphereNonexpansive (id : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) :=
  fun _ _ ↦ le_rfl

/-- Composition of sphere-nonexpansive maps is sphere-nonexpansive. -/
theorem IsSphereNonexpansive.comp {Γ₁ : Metric.sphere (0 : F) 1 → Metric.sphere (0 : E) 1}
    {Γ₂ : Metric.sphere (0 : G) 1 → Metric.sphere (0 : F) 1}
    (h₁ : IsSphereNonexpansive Γ₁) (h₂ : IsSphereNonexpansive Γ₂) :
    IsSphereNonexpansive (Γ₁ ∘ Γ₂) :=
  fun β₁ β₂ ↦ (h₁ (Γ₂ β₁) (Γ₂ β₂)).trans (h₂ β₁ β₂)

end SphereNonexpansiveNormed

section SphereNonexpansiveInner

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- On real inner product spaces, `Γ` is sphere-nonexpansive iff `⟪β₁, β₂⟫_ℝ ≤ ⟪Γ β₁, Γ β₂⟫_ℝ`
for all `β₁, β₂`. -/
theorem isSphereNonexpansive_iff_inner_le
    {Γ : Metric.sphere (0 : F) 1 → Metric.sphere (0 : E) 1} :
    IsSphereNonexpansive Γ ↔
      ∀ β₁ β₂ : Metric.sphere (0 : F) 1, ⟪(β₁ : F), (β₂ : F)⟫_ℝ ≤ ⟪(Γ β₁ : E), (Γ β₂ : E)⟫_ℝ := by
  refine forall₂_congr fun β₁ β₂ ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real,
    norm_eq_of_mem_sphere β₁, norm_eq_of_mem_sphere β₂, norm_eq_of_mem_sphere (Γ β₁),
    norm_eq_of_mem_sphere (Γ β₂)]
  constructor <;> intro h <;> linarith

theorem IsSphereNonexpansive.inner_le {Γ : Metric.sphere (0 : F) 1 → Metric.sphere (0 : E) 1}
    (hΓ : IsSphereNonexpansive Γ) (β₁ β₂ : Metric.sphere (0 : F) 1) :
    ⟪(β₁ : F), (β₂ : F)⟫_ℝ ≤ ⟪(Γ β₁ : E), (Γ β₂ : E)⟫_ℝ :=
  isSphereNonexpansive_iff_inner_le.mp hΓ β₁ β₂

/-- For any sphere-nonexpansive map `Γ` and nonnegative weights `w`, conic combinations satisfy
`‖∑ i, w i • β i‖ ≤ ‖∑ i, w i • Γ (β i)‖`. -/
theorem IsSphereNonexpansive.norm_sum_smul_le
    {Γ : Metric.sphere (0 : F) 1 → Metric.sphere (0 : E) 1} (hΓ : IsSphereNonexpansive Γ)
    {ι : Type*} (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (β : ι → Metric.sphere (0 : F) 1) :
    ‖∑ i ∈ s, w i • (β i : F)‖ ≤ ‖∑ i ∈ s, w i • (Γ (β i) : E)‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, sum_inner, sum_inner]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [inner_sum, inner_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  simp only [real_inner_smul_left, real_inner_smul_right]
  have hprod : 0 ≤ w j * w i := mul_nonneg (hw j hj) (hw i hi)
  nlinarith [hΓ.inner_le (β i) (β j)]

end SphereNonexpansiveInner

/-! ### 4. Sphere-map cones `gammaConeSlice` and `gammaCone` -/

section GammaNormalNormed

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- The outer normal `(-Γ β, β) ∈ WithLp 2 (E × F)` defining the half-space inequality associated
with `β` in `gammaConeSlice` and `gammaCone`. -/
def gammaNormal (Γ : Metric.sphere (0 : F) 1 → E) (β : Metric.sphere (0 : F) 1) :
    WithLp 2 (E × F) :=
  WithLp.toLp 2 (-Γ β, (β : F))

lemma gammaNormal_def (Γ : Metric.sphere (0 : F) 1 → E) (β : Metric.sphere (0 : F) 1) :
    gammaNormal Γ β = WithLp.toLp 2 (-Γ β, (β : F)) := by rfl

@[simp]
theorem gammaNormal_fst (Γ : Metric.sphere (0 : F) 1 → E) (β : Metric.sphere (0 : F) 1) :
    (gammaNormal Γ β).fst = -Γ β := by rfl

@[simp]
theorem gammaNormal_snd (Γ : Metric.sphere (0 : F) 1 → E) (β : Metric.sphere (0 : F) 1) :
    (gammaNormal Γ β).snd = (β : F) := by rfl

theorem norm_gammaNormal_sq (Γ : Metric.sphere (0 : F) 1 → E) (β : Metric.sphere (0 : F) 1) :
    ‖gammaNormal Γ β‖ ^ 2 = ‖Γ β‖ ^ 2 + 1 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, gammaNormal_fst, gammaNormal_snd, norm_neg,
    norm_eq_of_mem_sphere β, one_pow]

theorem norm_gammaNormal_of_norm_eq_one {Γ : Metric.sphere (0 : F) 1 → E}
    {β : Metric.sphere (0 : F) 1} (hβ : ‖Γ β‖ = 1) : ‖gammaNormal Γ β‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_gammaNormal_sq, hβ]; norm_num

theorem gammaNormal_ne_zero (Γ : Metric.sphere (0 : F) 1 → E) (β : Metric.sphere (0 : F) 1) :
    gammaNormal Γ β ≠ 0 := fun h0 ↦ by
  have h1 : ‖(gammaNormal Γ β).snd‖ = 1 := norm_eq_of_mem_sphere β
  rw [h0, WithLp.zero_snd, norm_zero] at h1; norm_num at h1

end GammaNormalNormed

section GammaCone

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem inner_gammaNormal_left (Γ : Metric.sphere (0 : F) 1 → E) (β : Metric.sphere (0 : F) 1)
    (z : WithLp 2 (E × F)) :
    ⟪gammaNormal Γ β, z⟫_ℝ = -⟪Γ β, z.fst⟫_ℝ + ⟪(β : F), z.snd⟫_ℝ := by
  simp [gammaNormal]

/-- The sliced sphere-map cone
`C_Γ^I = {z ∈ E ×_2 F | ∀ β ∈ I, -⟪Γ β, z.fst⟫_ℝ + ⟪(β : F), z.snd⟫_ℝ ≤ 0}`. -/
def gammaConeSlice (Γ : Metric.sphere (0 : F) 1 → E) (I : Set (Metric.sphere (0 : F) 1)) :
    Set (WithLp 2 (E × F)) :=
  {z | ∀ β ∈ I, -⟪Γ β, z.fst⟫_ℝ + ⟪(β : F), z.snd⟫_ℝ ≤ 0}

/-- The full sphere-map cone `C_Γ = C_Γ^{univ}` on `WithLp 2 (E × F)`. -/
def gammaCone (Γ : Metric.sphere (0 : F) 1 → E) : Set (WithLp 2 (E × F)) :=
  gammaConeSlice Γ Set.univ

lemma gammaConeSlice_def (Γ : Metric.sphere (0 : F) 1 → E) (I : Set (Metric.sphere (0 : F) 1)) :
    gammaConeSlice Γ I = {z | ∀ β ∈ I, -⟪Γ β, z.fst⟫_ℝ + ⟪(β : F), z.snd⟫_ℝ ≤ 0} := by rfl

lemma gammaCone_def (Γ : Metric.sphere (0 : F) 1 → E) :
    gammaCone Γ = gammaConeSlice Γ Set.univ := by rfl

@[grind =]
theorem mem_gammaConeSlice_iff {Γ : Metric.sphere (0 : F) 1 → E}
    {I : Set (Metric.sphere (0 : F) 1)} {z : WithLp 2 (E × F)} :
    z ∈ gammaConeSlice Γ I ↔ ∀ β ∈ I, -⟪Γ β, z.fst⟫_ℝ + ⟪(β : F), z.snd⟫_ℝ ≤ 0 := Iff.rfl

@[grind =]
theorem mem_gammaCone_iff {Γ : Metric.sphere (0 : F) 1 → E} {z : WithLp 2 (E × F)} :
    z ∈ gammaCone Γ ↔ ∀ β : Metric.sphere (0 : F) 1, -⟪Γ β, z.fst⟫_ℝ + ⟪(β : F), z.snd⟫_ℝ ≤ 0 := by
  simp [gammaCone_def, mem_gammaConeSlice_iff]

theorem mem_gammaConeSlice_iff_inner_gammaNormal {Γ : Metric.sphere (0 : F) 1 → E}
    {I : Set (Metric.sphere (0 : F) 1)} {z : WithLp 2 (E × F)} :
    z ∈ gammaConeSlice Γ I ↔ ∀ β ∈ I, ⟪gammaNormal Γ β, z⟫_ℝ ≤ 0 := by
  simp [mem_gammaConeSlice_iff]

theorem mem_gammaCone_iff_inner_gammaNormal {Γ : Metric.sphere (0 : F) 1 → E}
    {z : WithLp 2 (E × F)} :
    z ∈ gammaCone Γ ↔ ∀ β : Metric.sphere (0 : F) 1, ⟪gammaNormal Γ β, z⟫_ℝ ≤ 0 := by
  simp [mem_gammaCone_iff]

/-- Every sliced cone `gammaConeSlice Γ I` is closed (without any continuity assumption on `Γ`). -/
theorem isClosed_gammaConeSlice (Γ : Metric.sphere (0 : F) 1 → E)
    (I : Set (Metric.sphere (0 : F) 1)) : IsClosed (gammaConeSlice Γ I) := by
  rw [show gammaConeSlice Γ I = ⋂ β ∈ I, {z | ⟪gammaNormal Γ β, z⟫_ℝ ≤ 0} by
    ext z; simp [mem_gammaConeSlice_iff]]
  exact isClosed_biInter fun β _ ↦ isClosed_le (continuous_const.inner continuous_id)
    continuous_const

/-- Every sphere-map cone `gammaCone Γ` is closed. -/
theorem isClosed_gammaCone (Γ : Metric.sphere (0 : F) 1 → E) : IsClosed (gammaCone Γ) :=
  isClosed_gammaConeSlice Γ Set.univ

/-- Every sliced cone `gammaConeSlice Γ I` is convex. -/
theorem convex_gammaConeSlice (Γ : Metric.sphere (0 : F) 1 → E)
    (I : Set (Metric.sphere (0 : F) 1)) : Convex ℝ (gammaConeSlice Γ I) := by
  intro x hx y hy a b ha hb _ β hβ
  rw [← inner_gammaNormal_left, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (by simpa using hx β hβ))
    (mul_nonpos_of_nonneg_of_nonpos hb (by simpa using hy β hβ))

/-- Every sphere-map cone `gammaCone Γ` is convex. -/
theorem convex_gammaCone (Γ : Metric.sphere (0 : F) 1 → E) : Convex ℝ (gammaCone Γ) :=
  convex_gammaConeSlice Γ Set.univ

theorem zero_mem_gammaConeSlice (Γ : Metric.sphere (0 : F) 1 → E)
    (I : Set (Metric.sphere (0 : F) 1)) : (0 : WithLp 2 (E × F)) ∈ gammaConeSlice Γ I := by
  simp [mem_gammaConeSlice_iff]

theorem zero_mem_gammaCone (Γ : Metric.sphere (0 : F) 1 → E) :
    (0 : WithLp 2 (E × F)) ∈ gammaCone Γ := by simp [mem_gammaCone_iff]

theorem add_mem_gammaConeSlice {Γ : Metric.sphere (0 : F) 1 → E}
    {I : Set (Metric.sphere (0 : F) 1)} {x y : WithLp 2 (E × F)}
    (hx : x ∈ gammaConeSlice Γ I) (hy : y ∈ gammaConeSlice Γ I) :
    x + y ∈ gammaConeSlice Γ I := fun β hβ ↦ by
  rw [WithLp.add_fst, WithLp.add_snd, inner_add_right, inner_add_right]
  linarith [hx β hβ, hy β hβ]

theorem add_mem_gammaCone {Γ : Metric.sphere (0 : F) 1 → E} {x y : WithLp 2 (E × F)}
    (hx : x ∈ gammaCone Γ) (hy : y ∈ gammaCone Γ) : x + y ∈ gammaCone Γ :=
  add_mem_gammaConeSlice hx hy

/-- Nonnegative scalar multiplication preserves `gammaConeSlice Γ I`. -/
theorem smul_mem_gammaConeSlice {Γ : Metric.sphere (0 : F) 1 → E}
    {I : Set (Metric.sphere (0 : F) 1)} {t : ℝ} (ht : 0 ≤ t) {z : WithLp 2 (E × F)}
    (hz : z ∈ gammaConeSlice Γ I) : t • z ∈ gammaConeSlice Γ I := fun β hβ ↦ by
  rw [WithLp.smul_fst, WithLp.smul_snd, real_inner_smul_right, real_inner_smul_right,
    show -(t * ⟪Γ β, z.fst⟫_ℝ) + t * ⟪(β : F), z.snd⟫_ℝ =
      t * (-⟪Γ β, z.fst⟫_ℝ + ⟪(β : F), z.snd⟫_ℝ) by ring]
  exact mul_nonpos_of_nonneg_of_nonpos ht (hz β hβ)

/-- Nonnegative scalar multiplication preserves `gammaCone Γ`. -/
theorem smul_mem_gammaCone {Γ : Metric.sphere (0 : F) 1 → E} {t : ℝ} (ht : 0 ≤ t)
    {z : WithLp 2 (E × F)} (hz : z ∈ gammaCone Γ) : t • z ∈ gammaCone Γ :=
  smul_mem_gammaConeSlice ht hz

/-- `gammaConeSlice Γ` is antitone with respect to the index subset `I`. -/
theorem gammaConeSlice_anti {Γ : Metric.sphere (0 : F) 1 → E}
    {I₁ I₂ : Set (Metric.sphere (0 : F) 1)} (hI : I₁ ⊆ I₂) :
    gammaConeSlice Γ I₂ ⊆ gammaConeSlice Γ I₁ :=
  fun _ hz β hβ ↦ hz β (hI hβ)

theorem gammaCone_subset_gammaConeSlice (Γ : Metric.sphere (0 : F) 1 → E)
    (I : Set (Metric.sphere (0 : F) 1)) : gammaCone Γ ⊆ gammaConeSlice Γ I :=
  gammaConeSlice_anti (subset_univ I)

theorem gammaConeSlice_union (Γ : Metric.sphere (0 : F) 1 → E)
    (I₁ I₂ : Set (Metric.sphere (0 : F) 1)) :
    gammaConeSlice Γ (I₁ ∪ I₂) = gammaConeSlice Γ I₁ ∩ gammaConeSlice Γ I₂ := by
  ext z; simp [mem_gammaConeSlice_iff, or_imp, forall_and]

theorem gammaConeSlice_iUnion {ι : Type*} (Γ : Metric.sphere (0 : F) 1 → E)
    (I : ι → Set (Metric.sphere (0 : F) 1)) :
    gammaConeSlice Γ (⋃ i, I i) = ⋂ i, gammaConeSlice Γ (I i) := by
  ext z
  simp only [mem_gammaConeSlice_iff, mem_iUnion, mem_iInter, forall_exists_index]
  exact ⟨fun h i β hβ ↦ h β i hβ, fun h β i hβ ↦ h i β hβ⟩

/-- Whenever `∀ β, ‖Γ β‖ ≤ 1`, every point `z ∈ gammaCone Γ` satisfies `‖z.snd‖ ≤ ‖z.fst‖`. -/
theorem norm_snd_le_norm_fst_of_mem_gammaCone {Γ : Metric.sphere (0 : F) 1 → E}
    (hΓ : ∀ β : Metric.sphere (0 : F) 1, ‖Γ β‖ ≤ 1) {z : WithLp 2 (E × F)}
    (hz : z ∈ gammaCone Γ) : ‖z.snd‖ ≤ ‖z.fst‖ := by
  by_cases hzs : z.snd = 0
  · simp [hzs]
  · have hpos : 0 < ‖z.snd‖ := norm_pos_iff.mpr hzs
    let β : Metric.sphere (0 : F) 1 := ⟨‖z.snd‖⁻¹ • z.snd, by
      simp [norm_smul, inv_mul_cancel₀ hpos.ne']⟩
    have hineq : ⟪(β : F), z.snd⟫_ℝ ≤ ⟪Γ β, z.fst⟫_ℝ := by linarith [mem_gammaCone_iff.mp hz β]
    have hβz : ⟪(β : F), z.snd⟫_ℝ = ‖z.snd‖ := by
      change ⟪‖z.snd‖⁻¹ • z.snd, z.snd⟫_ℝ = ‖z.snd‖
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hpos.ne', one_mul]
    calc ‖z.snd‖ = ⟪(β : F), z.snd⟫_ℝ := hβz.symm
      _ ≤ ⟪Γ β, z.fst⟫_ℝ := hineq
      _ ≤ ‖Γ β‖ * ‖z.fst‖ := real_inner_le_norm (Γ β) z.fst
      _ ≤ 1 * ‖z.fst‖ := mul_le_mul_of_nonneg_right (hΓ β) (norm_nonneg z.fst)
      _ = ‖z.fst‖ := one_mul _

/-- For any nontrivial `F` and any `Γ : sphere 0 1 → E` with `∀ β, ‖Γ β‖ ≤ 1`, `gammaCone Γ` is a
closed convex `quadCone E F`-free set. -/
theorem isQuadFree_gammaCone_of_norm_le_one [Nontrivial F] {Γ : Metric.sphere (0 : F) 1 → E}
    (hΓ : ∀ β : Metric.sphere (0 : F) 1, ‖Γ β‖ ≤ 1) :
    IsQuadFree (quadCone E F) (gammaCone Γ) :=
  isQuadFree_quadCone_of_forall_norm_snd_le (isClosed_gammaCone Γ) (convex_gammaCone Γ)
    fun _ hz ↦ norm_snd_le_norm_fst_of_mem_gammaCone hΓ hz

/-- Every sphere-valued map `Γ : sphere 0 1 → sphere 0 1` on nontrivial `F` generates a
`quadCone E F`-free cone `gammaCone (fun β ↦ (Γ β : E))`. -/
theorem isQuadFree_gammaCone_coe [Nontrivial F]
    (Γ : Metric.sphere (0 : F) 1 → Metric.sphere (0 : E) 1) :
    IsQuadFree (quadCone E F) (gammaCone fun β ↦ (Γ β : E)) :=
  isQuadFree_gammaCone_of_norm_le_one fun β ↦ (norm_eq_of_mem_sphere (Γ β)).le

/-- If `Γ : sphere 0 1 → sphere 0 1` is sphere-nonexpansive and `gammaCone (Subtype.val ∘ Γ)` is
full-dimensional, then `0 ∉ convexHull ℝ (Set.range (fun β ↦ (Γ β : E)))`. -/
theorem zero_notMem_convexHull_of_isFullDim_gammaCone
    {Γ : Metric.sphere (0 : F) 1 → Metric.sphere (0 : E) 1}
    (hΓ : IsSphereNonexpansive Γ) (hfull : IsFullDim (gammaCone fun β ↦ (Γ β : E))) :
    (0 : E) ∉ convexHull ℝ (Set.range fun β ↦ (Γ β : E)) := by
  intro h0
  obtain ⟨z₀, hz₀⟩ := hfull
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀
  have hstrict : ∀ β : Metric.sphere (0 : F) 1,
      -⟪(Γ β : E), z₀.fst⟫_ℝ + ⟪(β : F), z₀.snd⟫_ℝ ≤ -(r / 2) := fun β ↦ by
    let z' : WithLp 2 (E × F) := z₀ + WithLp.toLp 2 (0, (r / 2) • (β : F))
    have hdist : dist z' z₀ < r := by
      rw [dist_eq_norm, add_sub_cancel_left, WithLp.norm_toLp_snd 2 E F, norm_smul,
        Real.norm_of_nonneg (half_pos hr).le, norm_eq_of_mem_sphere β, mul_one]
      exact half_lt_self hr
    have hmem := mem_gammaCone_iff.mp (interior_subset (hball hdist)) β
    have hexp : -⟪(Γ β : E), z'.fst⟫_ℝ + ⟪(β : F), z'.snd⟫_ℝ =
        -⟪(Γ β : E), z₀.fst⟫_ℝ + ⟪(β : F), z₀.snd⟫_ℝ + r / 2 := by
      rw [show z'.fst = z₀.fst by simp [z'], show z'.snd = z₀.snd + (r / 2) • (β : F) by simp [z'],
        inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere β]
      ring
    linarith
  obtain ⟨ι, _, w, x, hw₀, hw₁, hx_mem, hx_sum⟩ := mem_convexHull_iff_exists_fintype.mp h0
  choose β hβ using hx_mem
  have hΓ_sum : ∑ i : ι, w i • (Γ (β i) : E) = 0 := by simpa [hβ] using hx_sum
  have hβ_sum : ∑ i : ι, w i • (β i : F) = 0 := norm_le_zero_iff.mp <| by
    simpa [hΓ_sum] using hΓ.norm_sum_smul_le Finset.univ (fun i _ ↦ hw₀ i) β
  have hsum_le : ∑ i : ι, w i * (-⟪(Γ (β i) : E), z₀.fst⟫_ℝ + ⟪(β i : F), z₀.snd⟫_ℝ) ≤
      ∑ i : ι, w i * (-(r / 2)) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hstrict (β i)) (hw₀ i)
  have h1 : ∑ i : ι, w i * ⟪(Γ (β i) : E), z₀.fst⟫_ℝ = 0 := by
    rw [show (∑ i : ι, w i * ⟪(Γ (β i) : E), z₀.fst⟫_ℝ) = ⟪∑ i : ι, w i • (Γ (β i) : E), z₀.fst⟫_ℝ
      by simp [sum_inner, real_inner_smul_left], hΓ_sum, inner_zero_left]
  have h2 : ∑ i : ι, w i * ⟪(β i : F), z₀.snd⟫_ℝ = 0 := by
    rw [show (∑ i : ι, w i * ⟪(β i : F), z₀.snd⟫_ℝ) = ⟪∑ i : ι, w i • (β i : F), z₀.snd⟫_ℝ
      by simp [sum_inner, real_inner_smul_left], hβ_sum, inner_zero_left]
  have hlhs : ∑ i : ι, w i * (-⟪(Γ (β i) : E), z₀.fst⟫_ℝ + ⟪(β i : F), z₀.snd⟫_ℝ) = 0 := by
    simp [mul_add, Finset.sum_add_distrib, Finset.sum_neg_distrib, h1, h2]
  have hrhs : ∑ i : ι, w i * (-(r / 2)) = -(r / 2) := by rw [← Finset.sum_mul, hw₁, one_mul]
  linarith

/-- On finite-dimensional real inner product spaces, if `Γ : sphere 0 1 → E` is continuous and
`0 ∉ convexHull ℝ (Set.range Γ)`, then `gammaCone Γ` has nonempty interior. -/
theorem isFullDim_gammaCone_of_zero_notMem_convexHull
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {Γ : Metric.sphere (0 : F) 1 → E} (hcont : Continuous Γ)
    (h0 : (0 : E) ∉ convexHull ℝ (Set.range Γ)) : IsFullDim (gammaCone Γ) := by
  let _ : CompactSpace (Metric.sphere (0 : F) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : F) 1)
  have hcomp_range : IsCompact (Set.range Γ) := isCompact_range hcont
  obtain ⟨f, u, hf0, hfu⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (Set.range Γ)) hcomp_range.convexHull.isClosed h0
  have hu_pos : 0 < u := by simpa using hf0
  let x₀ : E := (InnerProductSpace.toDual ℝ E).symm f
  have hx₀_gt : ∀ β : Metric.sphere (0 : F) 1, u < ⟪Γ β, x₀⟫_ℝ := fun β ↦ by
    have hfβ := hfu (Γ β) (subset_convexHull ℝ _ ⟨β, rfl⟩)
    rwa [show f (Γ β) = ⟪Γ β, x₀⟫_ℝ by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]] at hfβ
  obtain ⟨M₀, hM₀⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : E)).mp
    hcomp_range.isBounded
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hΓ_le : ∀ β : Metric.sphere (0 : F) 1, ‖Γ β‖ ≤ M := fun β ↦ by
    have hb : Γ β ∈ Metric.closedBall (0 : E) M₀ := hM₀ ⟨β, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    exact hb.trans (le_max_left M₀ 0)
  let x₁ : E := (2 / u) • x₀
  let z₁ : WithLp 2 (E × F) := WithLp.toLp 2 (x₁, 0)
  let δ : ℝ := 1 / (1 + M)
  have hδ_pos : 0 < δ := div_pos one_pos (by positivity)
  refine ⟨z₁, interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self hδ_pos)⟩
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  rw [mem_gammaCone_iff]
  intro β
  have hsq : ‖z.fst - x₁‖ ^ 2 + ‖z.snd‖ ^ 2 < δ ^ 2 := by
    have h1 : ‖z - z₁‖ ^ 2 < δ ^ 2 := (sq_lt_sq₀ (norm_nonneg _) hδ_pos.le).mpr hz
    rw [WithLp.prod_norm_sq_eq_of_L2] at h1
    simpa [z₁] using h1
  have hfst : ‖z.fst - x₁‖ < δ := by nlinarith [norm_nonneg (z.fst - x₁), sq_nonneg ‖z.snd‖]
  have hsnd : ‖z.snd‖ < δ := by nlinarith [norm_nonneg z.snd, sq_nonneg ‖z.fst - x₁‖]
  have hx₁_gt : 2 < ⟪Γ β, x₁⟫_ℝ := by
    dsimp only [x₁]; rw [real_inner_smul_right]
    have hmul := mul_lt_mul_of_pos_left (hx₀_gt β) (div_pos two_pos hu_pos)
    rwa [div_mul_cancel₀ 2 hu_pos.ne'] at hmul
  have herr_fst : |⟪Γ β, z.fst - x₁⟫_ℝ| ≤ M * δ :=
    (abs_real_inner_le_norm (Γ β) (z.fst - x₁)).trans <|
      (mul_le_mul_of_nonneg_left hfst.le (norm_nonneg (Γ β))).trans <|
        mul_le_mul_of_nonneg_right (hΓ_le β) hδ_pos.le
  have herr_snd : ⟪(β : F), z.snd⟫_ℝ ≤ δ := by
    calc ⟪(β : F), z.snd⟫_ℝ ≤ ‖(β : F)‖ * ‖z.snd‖ := real_inner_le_norm (β : F) z.snd
      _ = ‖z.snd‖ := by rw [norm_eq_of_mem_sphere β, one_mul]
      _ ≤ δ := hsnd.le
  have hsplit : -⟪Γ β, z.fst⟫_ℝ = -⟪Γ β, x₁⟫_ℝ - ⟪Γ β, z.fst - x₁⟫_ℝ := by
    have : ⟪Γ β, z.fst - x₁⟫_ℝ = ⟪Γ β, z.fst⟫_ℝ - ⟪Γ β, x₁⟫_ℝ := inner_sub_right _ _ _
    linarith
  have hsum_δ : (1 + M) * δ = 1 := by dsimp only [δ]; field_simp
  linarith [(abs_le.mp herr_fst).1]

/-- **Full-dimensionality criterion for `gammaCone`**: on finite-dimensional real inner product
spaces, for any sphere-nonexpansive map `Γ : sphere 0 1 → sphere 0 1`, the cone
`gammaCone (fun β ↦ (Γ β : E))` has nonempty interior iff `0 ∉ convexHull ℝ (range Γ)`. -/
theorem isFullDim_gammaCone_iff_zero_notMem_convexHull
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {Γ : Metric.sphere (0 : F) 1 → Metric.sphere (0 : E) 1} (hΓ : IsSphereNonexpansive Γ) :
    IsFullDim (gammaCone fun β ↦ (Γ β : E)) ↔
      (0 : E) ∉ convexHull ℝ (Set.range fun β ↦ (Γ β : E)) :=
  ⟨zero_notMem_convexHull_of_isFullDim_gammaCone hΓ,
    isFullDim_gammaCone_of_zero_notMem_convexHull hΓ.continuous_coe⟩

end GammaCone

/-! ### 5. Exposing sequences and maximality transfer -/

section ExposingSeq

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- A sequence `u : ℕ → X` is an **exposing sequence** for the inequality `⟪α, x⟫_ℝ ≤ αBar` on
`C ⊆ X` if every sequence `(δ t, ε t)` with `‖δ t‖ = ‖α‖`, `∀ x ∈ C, ⟪δ t, x⟫_ℝ ≤ ε t`, and
`ε t ≤ ⟪δ t, u t⟫_ℝ` converges to `(α, αBar)` as `t → ∞`. -/
def IsExposingSeq (C : Set X) (α : X) (αBar : ℝ) (u : ℕ → X) : Prop :=
  ∀ (δ : ℕ → X) (ε : ℕ → ℝ),
    (∀ t, ‖δ t‖ = ‖α‖) →
    (∀ t, ∀ x ∈ C, ⟪δ t, x⟫_ℝ ≤ ε t) →
    (∀ t, ε t ≤ ⟪δ t, u t⟫_ℝ) →
    Filter.Tendsto (fun t ↦ (δ t, ε t)) Filter.atTop (nhds (α, αBar))

lemma isExposingSeq_def (C : Set X) (α : X) (αBar : ℝ) (u : ℕ → X) :
    IsExposingSeq C α αBar u =
      (∀ (δ : ℕ → X) (ε : ℕ → ℝ),
        (∀ t, ‖δ t‖ = ‖α‖) →
        (∀ t, ∀ x ∈ C, ⟪δ t, x⟫_ℝ ≤ ε t) →
        (∀ t, ε t ≤ ⟪δ t, u t⟫_ℝ) →
        Filter.Tendsto (fun t ↦ (δ t, ε t)) Filter.atTop (nhds (α, αBar))) := by rfl

@[grind =]
lemma isExposingSeq_iff {C : Set X} {α : X} {αBar : ℝ} {u : ℕ → X} :
    IsExposingSeq C α αBar u ↔
      ∀ (δ : ℕ → X) (ε : ℕ → ℝ),
        (∀ t, ‖δ t‖ = ‖α‖) →
        (∀ t, ∀ x ∈ C, ⟪δ t, x⟫_ℝ ≤ ε t) →
        (∀ t, ε t ≤ ⟪δ t, u t⟫_ℝ) →
        Filter.Tendsto (fun t ↦ (δ t, ε t)) Filter.atTop (nhds (α, αBar)) := Iff.rfl

/-- Componentwise convergence characterization of `IsExposingSeq`. -/
theorem isExposingSeq_iff_tendsto_and_tendsto {C : Set X} {α : X} {αBar : ℝ} {u : ℕ → X} :
    IsExposingSeq C α αBar u ↔
      ∀ (δ : ℕ → X) (ε : ℕ → ℝ),
        (∀ t, ‖δ t‖ = ‖α‖) →
        (∀ t, ∀ x ∈ C, ⟪δ t, x⟫_ℝ ≤ ε t) →
        (∀ t, ε t ≤ ⟪δ t, u t⟫_ℝ) →
        Filter.Tendsto δ Filter.atTop (nhds α) ∧ Filter.Tendsto ε Filter.atTop (nhds αBar) := by
  simp [IsExposingSeq, Prod.tendsto_iff]

/-- Enlarging the set `C` preserves `IsExposingSeq`. -/
theorem IsExposingSeq.mono_set {C₁ C₂ : Set X} {α : X} {αBar : ℝ} {u : ℕ → X}
    (hsub : C₁ ⊆ C₂) (h : IsExposingSeq C₁ α αBar u) : IsExposingSeq C₂ α αBar u :=
  fun δ ε hnorm hvalid hsep ↦ h δ ε hnorm (fun t x hx ↦ hvalid t x (hsub hx)) hsep

/-- Closure invariance of `IsExposingSeq`. -/
theorem isExposingSeq_closure_iff {C : Set X} {α : X} {αBar : ℝ} {u : ℕ → X} :
    IsExposingSeq (closure C) α αBar u ↔ IsExposingSeq C α αBar u := by
  refine ⟨fun h δ ε hnorm hvalid hsep ↦ h δ ε hnorm (fun t x hx ↦ ?_) hsep,
    fun h ↦ h.mono_set subset_closure⟩
  exact closure_minimal (s := C) (t := {y | ⟪δ t, y⟫_ℝ ≤ ε t}) (fun y hy ↦ hvalid t y hy)
    (isClosed_le (continuous_const.inner continuous_id) continuous_const) hx

/-- Convex-hull invariance of `IsExposingSeq`. -/
theorem isExposingSeq_convexHull_iff {C : Set X} {α : X} {αBar : ℝ} {u : ℕ → X} :
    IsExposingSeq (convexHull ℝ C) α αBar u ↔ IsExposingSeq C α αBar u := by
  refine ⟨fun h δ ε hnorm hvalid hsep ↦ h δ ε hnorm (fun t x hx ↦ ?_) hsep,
    fun h ↦ h.mono_set (subset_convexHull ℝ C)⟩
  refine convexHull_min (s := C) (t := {y | ⟪δ t, y⟫_ℝ ≤ ε t}) (fun y hy ↦ hvalid t y hy)
    (fun a ha b hb p q hp hq hpq ↦ ?_) hx
  change ⟪δ t, p • a + q • b⟫_ℝ ≤ ε t
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have ha' : ⟪δ t, a⟫_ℝ ≤ ε t := ha
  have hb' : ⟪δ t, b⟫_ℝ ≤ ε t := hb
  calc p * ⟪δ t, a⟫_ℝ + q * ⟪δ t, b⟫_ℝ ≤ p * ε t + q * ε t :=
        add_le_add (mul_le_mul_of_nonneg_left ha' hp) (mul_le_mul_of_nonneg_left hb' hq)
    _ = (p + q) * ε t := by ring
    _ = ε t := by rw [hpq, one_mul]

/-- Positive rescaling of `(α, αBar)` preserves `IsExposingSeq`. -/
theorem IsExposingSeq.smul_pos {C : Set X} {α : X} {αBar c : ℝ} {u : ℕ → X} (hc : 0 < c)
    (h : IsExposingSeq C α αBar u) : IsExposingSeq C (c • α) (c * αBar) u := by
  rw [isExposingSeq_iff_tendsto_and_tendsto] at h ⊢
  intro δ ε hnorm hvalid hsep
  let δ' : ℕ → X := fun t ↦ c⁻¹ • δ t
  let ε' : ℕ → ℝ := fun t ↦ c⁻¹ * ε t
  obtain ⟨htδ, htε⟩ := h δ' ε'
    (fun t ↦ by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), hnorm t, norm_smul,
      Real.norm_of_nonneg hc.le, inv_mul_cancel_left₀ hc.ne'])
    (fun t x hx ↦ by
      dsimp only [δ', ε']; rw [real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left (hvalid t x hx) (inv_nonneg.mpr hc.le))
    (fun t ↦ by
      dsimp only [δ', ε']; rw [real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left (hsep t) (inv_nonneg.mpr hc.le))
  exact ⟨by simpa [δ', smul_smul, mul_inv_cancel₀ hc.ne'] using htδ.const_smul c,
    by simpa [ε', ← mul_assoc, mul_inv_cancel₀ hc.ne'] using htε.const_mul c⟩

/-- Linear isometric equivalences preserve `IsExposingSeq`. -/
theorem IsExposingSeq.image_linearIsometryEquiv {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] {C : Set X} {α : X} {αBar : ℝ} {u : ℕ → X}
    (h : IsExposingSeq C α αBar u) (e : X ≃ₗᵢ[ℝ] Y) :
    IsExposingSeq (e '' C) (e α) αBar (e ∘ u) := by
  rw [isExposingSeq_iff_tendsto_and_tendsto] at h ⊢
  intro δ ε hnorm hvalid hsep
  obtain ⟨htδ, htε⟩ := h (e.symm ∘ δ) ε (fun t ↦ by simp [hnorm t])
    (fun t x hx ↦ by rw [← e.inner_map_map]; simpa using hvalid t (e x) ⟨x, hx, rfl⟩)
    (fun t ↦ by rw [← e.inner_map_map]; simpa using hsep t)
  exact ⟨by simpa [Function.comp_def] using (e.continuous.tendsto α).comp htδ, htε⟩

/-- Every boundary point `x₀` (`⟪α, x₀⟫_ℝ = αBar`) of `{x : X | ⟪α, x⟫_ℝ ≤ αBar}` defines a
constant exposing sequence `fun _ ↦ x₀`. -/
theorem isExposingSeq_halfspace_const {α x₀ : X} {αBar : ℝ} (hx₀ : ⟪α, x₀⟫_ℝ = αBar) :
    IsExposingSeq {x : X | ⟪α, x⟫_ℝ ≤ αBar} α αBar (fun _ ↦ x₀) := by
  rw [isExposingSeq_iff_tendsto_and_tendsto]
  intro δ ε hnorm hvalid hsep
  have hx₀_mem : x₀ ∈ {x : X | ⟪α, x⟫_ℝ ≤ αBar} := hx₀.le
  have hδ_eq : ∀ t, δ t = α := fun t ↦ by
    have hε_eq : ε t = ⟪δ t, x₀⟫_ℝ := le_antisymm (hsep t) (hvalid t x₀ hx₀_mem)
    by_cases hα : α = 0
    · subst hα; exact norm_eq_zero.mp (by simpa using hnorm t)
    · have hle_ker : ∀ v : X, ⟪α, v⟫_ℝ ≤ 0 → ⟪δ t, v⟫_ℝ ≤ 0 := fun v hv ↦ by
        have hmem : x₀ + v ∈ {x : X | ⟪α, x⟫_ℝ ≤ αBar} := by
          change ⟪α, x₀ + v⟫_ℝ ≤ αBar
          rw [inner_add_right, hx₀]; linarith
        have h1 := hvalid t (x₀ + v) hmem
        rw [inner_add_right, hε_eq] at h1; linarith
      have hnonneg : 0 ≤ ⟪α, δ t⟫_ℝ := by
        have hneg := hle_ker (-α) (by rw [inner_neg_right, real_inner_self_eq_norm_sq]; nlinarith)
        rw [inner_neg_right, real_inner_comm] at hneg; linarith
      let v : X := ⟪α, α⟫_ℝ • δ t - ⟪α, δ t⟫_ℝ • α
      have hαv : ⟪α, v⟫_ℝ = 0 := by simp only [v, inner_sub_right, real_inner_smul_right]; ring
      have hδv_eq : ⟪δ t, v⟫_ℝ = 0 := le_antisymm (hle_ker v hαv.le) (by
        have := hle_ker (-v) (by simp [hαv]); rw [inner_neg_right] at this; linarith)
      have hexp : ⟪δ t, v⟫_ℝ = ‖α‖ ^ 2 * ‖δ t‖ ^ 2 - ⟪α, δ t⟫_ℝ ^ 2 := by
        simp only [v, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          real_inner_comm]; ring
      rw [hnorm t] at hexp
      have hα_pos : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα)
      have hinner_eq : ⟪α, δ t⟫_ℝ = ‖α‖ ^ 2 := by
        nlinarith [hδv_eq, hexp, sq_nonneg (⟪α, δ t⟫_ℝ - ‖α‖ ^ 2),
          sq_nonneg (⟪α, δ t⟫_ℝ + ‖α‖ ^ 2)]
      have hdiff_sq : ‖δ t - α‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hnorm t, real_inner_comm, hinner_eq]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
  have hε_const : ∀ t, ε t = αBar := fun t ↦ by
    have h1 := hvalid t x₀ hx₀_mem; have h2 := hsep t
    rw [hδ_eq t, hx₀] at h1 h2; exact le_antisymm h2 h1
  rw [show δ = fun _ ↦ α from funext hδ_eq, show ε = fun _ ↦ αBar from funext hε_const]
  exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩

/-- **Validity transfer via exposing sequences**: in a Hilbert space `X`, if `C ⊆ K'` where `K'`
is convex with nonempty interior, `u` exposes `(α, αBar)` on `C`, and `u t` avoids `interior K'`
for all `t`, then `⟪α, z⟫_ℝ ≤ αBar` holds for every `z ∈ K'`. -/
theorem inner_le_of_isExposingSeq_of_notMem_interior [CompleteSpace X]
    {C K' : Set X} (hK' : Convex ℝ K') (hint : (interior K').Nonempty) (hCK' : C ⊆ K')
    {α : X} {αBar : ℝ} {u : ℕ → X}
    (hexp : IsExposingSeq C α αBar u) (hu : ∀ t, u t ∉ interior K') :
    ∀ z ∈ K', ⟪α, z⟫_ℝ ≤ αBar := by
  choose f hf_ne hf_le using fun t : ℕ ↦
    geometric_hahn_banach_of_nonempty_interior_point hK' (hu t) hint
  let v : ℕ → X := fun t ↦ (InnerProductSpace.toDual ℝ X).symm (f t)
  have hv_ne : ∀ t, v t ≠ 0 := fun t h0 ↦
    hf_ne t ((InnerProductSpace.toDual ℝ X).symm.map_eq_zero_iff.mp h0)
  let δ : ℕ → X := fun t ↦ (‖α‖ / ‖v t‖) • v t
  let ε : ℕ → ℝ := fun t ↦ ⟪δ t, u t⟫_ℝ
  have hnorm : ∀ t, ‖δ t‖ = ‖α‖ := fun t ↦ by
    have hv_pos : 0 < ‖v t‖ := norm_pos_iff.mpr (hv_ne t)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg α) hv_pos.le),
      div_mul_cancel₀ ‖α‖ hv_pos.ne']
  have hK'_valid : ∀ t, ∀ z ∈ K', ⟪δ t, z⟫_ℝ ≤ ε t := fun t z hz ↦ by
    dsimp only [δ, ε]; rw [real_inner_smul_left, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left
      (by simpa [v, InnerProductSpace.toDual_symm_apply] using hf_le t z hz)
      (div_nonneg (norm_nonneg α) (norm_nonneg (v t)))
  obtain ⟨htδ, htε⟩ := isExposingSeq_iff_tendsto_and_tendsto.mp hexp δ ε hnorm
    (fun t x hx ↦ hK'_valid t x (hCK' hx)) (fun _ ↦ le_rfl)
  exact fun z hz ↦ le_of_tendsto_of_tendsto (htδ.inner tendsto_const_nhds) htε
    (Eventually.of_forall fun t ↦ hK'_valid t z hz)

end ExposingSeq

section GammaConeMaximality

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Maximality criterion for `gammaCone`**: on Hilbert spaces `E` and `F` with `F` nontrivial, if
`∀ β, ‖Γ β‖ ≤ 1`, `gammaCone Γ` is full-dimensional, and every defining inequality
`(gammaNormal Γ β, 0)` admits an exposing sequence on `gammaCone Γ` contained in `quadCone E F`,
then `gammaCone Γ` is a maximal `quadCone E F`-free closed convex set. -/
theorem isMaximalQuadFree_gammaCone_of_forall_isExposingSeq [Nontrivial F]
    {Γ : Metric.sphere (0 : F) 1 → E} (hΓ : ∀ β : Metric.sphere (0 : F) 1, ‖Γ β‖ ≤ 1)
    (hfull : IsFullDim (gammaCone Γ))
    (hexp : ∀ β : Metric.sphere (0 : F) 1, ∃ u : ℕ → WithLp 2 (E × F),
      IsExposingSeq (gammaCone Γ) (gammaNormal Γ β) 0 u ∧ ∀ t, u t ∈ quadCone E F) :
    IsMaximalQuadFree (quadCone E F) (gammaCone Γ) := by
  refine ⟨isQuadFree_gammaCone_of_norm_le_one hΓ, fun K' hK' hsub ↦ Subset.antisymm ?_ hsub⟩
  intro z hzK'
  rw [mem_gammaCone_iff_inner_gammaNormal]
  intro β
  obtain ⟨u, hu_exp, hu_quad⟩ := hexp β
  exact inner_le_of_isExposingSeq_of_notMem_interior hK'.convex (hfull.mono hsub) hsub hu_exp
    (fun t ht_int ↦ Set.disjoint_left.mp hK'.disjoint_interior ht_int (hu_quad t)) z hzK'

end GammaConeMaximality

/-! ### 6. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive unit vector `+e₀` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1`. -/
noncomputable def posUnitFin1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
  ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩

/-- Negative unit vector `-e₀` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1`. -/
noncomputable def negUnitFin1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
  ⟨-EuclideanSpace.single 0 (1 : ℝ), by simp⟩

@[simp]
theorem posUnitFin1_apply_zero : (posUnitFin1 : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by
  simp [posUnitFin1]

@[simp]
theorem negUnitFin1_apply_zero : (negUnitFin1 : EuclideanSpace ℝ (Fin 1)) 0 = -1 := by
  simp [negUnitFin1]

/-- Every element of `Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1` is `posUnitFin1` or
`negUnitFin1`. -/
theorem eq_posUnitFin1_or_negUnitFin1
    (β : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    β = posUnitFin1 ∨ β = negUnitFin1 := by
  have h1 : ‖(β : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere β, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] at h1
  have hor : (β : EuclideanSpace ℝ (Fin 1)) 0 = 1 ∨ (β : EuclideanSpace ℝ (Fin 1)) 0 = -1 := by
    simpa [Real.norm_eq_abs, sq_abs] using h1
  rcases hor with hpos | hneg
  · left; apply Subtype.ext; apply PiLp.ext; intro i; fin_cases i
    simpa [posUnitFin1] using hpos
  · right; apply Subtype.ext; apply PiLp.ext; intro i; fin_cases i
    simpa [negUnitFin1] using hneg

private lemma finite_sphere_fin1 : Finite (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
  Finite.of_surjective (fun b : Bool ↦ if b then posUnitFin1 else negUnitFin1) fun β ↦ by
    rcases eq_posUnitFin1_or_negUnitFin1 β with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩

/-- Canonical non-expansive sphere map sending `+1 ↦ e₀` and `-1 ↦ e₁` from the unit sphere of
`EuclideanSpace ℝ (Fin 1)` to the unit sphere of `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def orthogonalPairGamma
    (β : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  if 0 ≤ (β : EuclideanSpace ℝ (Fin 1)) 0 then
    ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
  else
    ⟨EuclideanSpace.single 1 (1 : ℝ), by simp⟩

@[simp]
theorem orthogonalPairGamma_posUnitFin1 :
    (orthogonalPairGamma posUnitFin1 : EuclideanSpace ℝ (Fin 2)) =
      EuclideanSpace.single 0 (1 : ℝ) := by simp [orthogonalPairGamma]

@[simp]
theorem orthogonalPairGamma_negUnitFin1 :
    (orthogonalPairGamma negUnitFin1 : EuclideanSpace ℝ (Fin 2)) =
      EuclideanSpace.single 1 (1 : ℝ) := by
  simp [orthogonalPairGamma]; norm_num

/-- `orthogonalPairGamma` is sphere-nonexpansive (`⟪±1, ∓1⟫ = -1 ≤ 0 = ⟪e₀, e₁⟫`). -/
theorem isSphereNonexpansive_orthogonalPairGamma :
    IsSphereNonexpansive orthogonalPairGamma := by
  rw [isSphereNonexpansive_iff_inner_le]; intro β₁ β₂
  rcases eq_posUnitFin1_or_negUnitFin1 β₁ with rfl | rfl <;>
    rcases eq_posUnitFin1_or_negUnitFin1 β₂ with rfl | rfl
  · simp
  · rw [orthogonalPairGamma_posUnitFin1, orthogonalPairGamma_negUnitFin1]
    simp [posUnitFin1, negUnitFin1, EuclideanSpace.inner_single_left]
  · rw [orthogonalPairGamma_negUnitFin1, orthogonalPairGamma_posUnitFin1]
    simp [posUnitFin1, negUnitFin1, EuclideanSpace.inner_single_left]
  · simp

/-- The origin of `EuclideanSpace ℝ (Fin 2)` does not belong to the convex hull of the image of
`orthogonalPairGamma`. -/
theorem zero_notMem_convexHull_orthogonalPairGamma :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉
      convexHull ℝ (Set.range fun β ↦ (orthogonalPairGamma β : EuclideanSpace ℝ (Fin 2))) := by
  intro h0
  let H : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 ≤ x 0 + x 1}
  have hH_conv : Convex ℝ H := fun x hx y hy a b ha hb hab ↦ by
    change 1 ≤ (a • x + b • y) 0 + (a • x + b • y) 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hx' : 1 ≤ x 0 + x 1 := hx; have hy' : 1 ≤ y 0 + y 1 := hy; nlinarith
  have hsub : Set.range (fun β ↦ (orthogonalPairGamma β : EuclideanSpace ℝ (Fin 2))) ⊆ H := by
    rintro _ ⟨β, rfl⟩
    rcases eq_posUnitFin1_or_negUnitFin1 β with rfl | rfl
    · change 1 ≤ (orthogonalPairGamma posUnitFin1 : EuclideanSpace ℝ (Fin 2)) 0 +
        (orthogonalPairGamma posUnitFin1 : EuclideanSpace ℝ (Fin 2)) 1
      rw [orthogonalPairGamma_posUnitFin1]; simp
    · change 1 ≤ (orthogonalPairGamma negUnitFin1 : EuclideanSpace ℝ (Fin 2)) 0 +
        (orthogonalPairGamma negUnitFin1 : EuclideanSpace ℝ (Fin 2)) 1
      rw [orthogonalPairGamma_negUnitFin1]; simp
  have h0H : (1 : ℝ) ≤ (0 : EuclideanSpace ℝ (Fin 2)) 0 + (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    convexHull_min hsub hH_conv h0
  simp at h0H; linarith

/-- The cone `gammaCone` of `orthogonalPairGamma` is full-dimensional. -/
theorem isFullDim_gammaCone_orthogonalPairGamma :
    IsFullDim (gammaCone fun β ↦ (orthogonalPairGamma β : EuclideanSpace ℝ (Fin 2))) :=
  (isFullDim_gammaCone_iff_zero_notMem_convexHull
    isSphereNonexpansive_orthogonalPairGamma).mpr zero_notMem_convexHull_orthogonalPairGamma

/-- The cone `gammaCone` of `orthogonalPairGamma` is `quadCone`-free. -/
theorem isQuadFree_gammaCone_orthogonalPairGamma :
    IsQuadFree (quadCone (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)))
      (gammaCone fun β ↦ (orthogonalPairGamma β : EuclideanSpace ℝ (Fin 2))) :=
  isQuadFree_gammaCone_coe orthogonalPairGamma

/-- Explicit characterization of membership in `gammaCone` for `orthogonalPairGamma`. -/
theorem mem_gammaCone_orthogonalPairGamma_iff
    {z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))} :
    z ∈ gammaCone (fun β ↦ (orthogonalPairGamma β : EuclideanSpace ℝ (Fin 2))) ↔
      z.snd 0 ≤ z.fst 0 ∧ -z.fst 1 ≤ z.snd 0 := by
  rw [mem_gammaCone_iff]
  constructor
  · intro h
    have hp := h posUnitFin1; have hn := h negUnitFin1
    rw [orthogonalPairGamma_posUnitFin1] at hp; rw [orthogonalPairGamma_negUnitFin1] at hn
    simp only [posUnitFin1, negUnitFin1, EuclideanSpace.inner_single_left, inner_neg_left, map_one,
      one_mul] at hp hn
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩ β
    rcases eq_posUnitFin1_or_negUnitFin1 β with rfl | rfl
    · rw [orthogonalPairGamma_posUnitFin1]
      simp only [posUnitFin1, EuclideanSpace.inner_single_left, map_one, one_mul]; linarith
    · rw [orthogonalPairGamma_negUnitFin1]
      simp only [negUnitFin1, inner_neg_left, EuclideanSpace.inner_single_left, map_one, one_mul]
      linarith

private lemma inner_withLp_fin2_fin1
    (w z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))) :
    ⟪w, z⟫_ℝ = w.fst 0 * z.fst 0 + w.fst 1 * z.fst 1 + w.snd 0 * z.snd 0 := by
  rw [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_two, Fin.sum_univ_one]
  simp only [RCLike.inner_apply, conj_trivial]
  change z.fst 0 * w.fst 0 + z.fst 1 * w.fst 1 + z.snd 0 * w.snd 0 =
    w.fst 0 * z.fst 0 + w.fst 1 * z.fst 1 + w.snd 0 * z.snd 0
  ring

/-- Constant exposing sequence in `quadCone` for the `posUnitFin1` facet of
`orthogonalPairGamma`. -/
theorem isExposingSeq_orthogonalPairGamma_pos :
    IsExposingSeq (gammaCone fun β ↦ (orthogonalPairGamma β : EuclideanSpace ℝ (Fin 2)))
      (gammaNormal (fun β ↦ (orthogonalPairGamma β : EuclideanSpace ℝ (Fin 2))) posUnitFin1) 0
      (fun _ ↦ WithLp.toLp 2 (EuclideanSpace.single 0 1, EuclideanSpace.single 0 1)) := by
  let C := gammaCone fun β ↦ (orthogonalPairGamma β : EuclideanSpace ℝ (Fin 2))
  let α := gammaNormal (fun β ↦ (orthogonalPairGamma β : EuclideanSpace ℝ (Fin 2))) posUnitFin1
  let p : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
    WithLp.toLp 2 (EuclideanSpace.single 0 1, EuclideanSpace.single 0 1)
  rw [isExposingSeq_iff_tendsto_and_tendsto]
  intro δ ε hnorm hvalid hsep
  have hpC : p ∈ C := mem_gammaCone_orthogonalPairGamma_iff.mpr (by simp [p])
  have h2pC : (2 : ℝ) • p ∈ C := smul_mem_gammaCone (by norm_num) hpC
  have h0C : (0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))) ∈ C :=
    zero_mem_gammaCone _
  let qPos : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
    WithLp.toLp 2 (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1,
      EuclideanSpace.single 0 1)
  let qNeg : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
    WithLp.toLp 2 (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1,
      EuclideanSpace.single 0 1)
  let r0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
    WithLp.toLp 2 (EuclideanSpace.single 0 1, 0)
  have hqPosC : qPos ∈ C := mem_gammaCone_orthogonalPairGamma_iff.mpr (by simp [qPos])
  have hqNegC : qNeg ∈ C := mem_gammaCone_orthogonalPairGamma_iff.mpr (by simp [qNeg])
  have hr0C : r0 ∈ C := mem_gammaCone_orthogonalPairGamma_iff.mpr (by simp [r0])
  have hpair : ∀ t, δ t = α ∧ ε t = 0 := fun t ↦ by
    set a := (δ t).fst 0; set b := (δ t).fst 1; set c := (δ t).snd 0
    have hε0 : 0 ≤ ε t := by simpa using hvalid t 0 h0C
    have hip : ⟪δ t, p⟫_ℝ = a + c := by rw [inner_withLp_fin2_fin1]; simp [p, a, c]
    have hε_le : ε t ≤ a + c := by have := hsep t; rwa [hip] at this
    have hε_ge : a + c ≤ ε t := by have := hvalid t p hpC; rwa [hip] at this
    have h2ac : 2 * (a + c) ≤ ε t := by
      have := hvalid t ((2 : ℝ) • p) h2pC; rwa [real_inner_smul_right, hip] at this
    have hε_zero : ε t = 0 := by linarith
    have hca : c = -a := by linarith
    have hb_le : b ≤ 0 := by
      have h := hvalid t qPos hqPosC; rw [inner_withLp_fin2_fin1, hε_zero] at h
      simp only [qPos, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.add_apply, PiLp.single_apply,
        Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, add_zero, zero_add, mul_one] at h
      change a + b + c ≤ 0 at h; linarith
    have hb_ge : 0 ≤ b := by
      have h := hvalid t qNeg hqNegC; rw [inner_withLp_fin2_fin1, hε_zero] at h
      simp only [qNeg, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.sub_apply, PiLp.single_apply,
        Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, sub_zero, zero_sub, mul_one,
        mul_neg] at h
      change a + -b + c ≤ 0 at h; linarith
    have hb0 : b = 0 := le_antisymm hb_le hb_ge
    have ha_le : a ≤ 0 := by
      have h := hvalid t r0 hr0C; rw [inner_withLp_fin2_fin1, hε_zero] at h
      simpa [r0, a] using h
    have hnorm_sq : a ^ 2 + b ^ 2 + c ^ 2 = 2 := by
      have hα_sq : ‖α‖ ^ 2 = 2 := by
        rw [norm_gammaNormal_sq, orthogonalPairGamma_posUnitFin1]; norm_num
      have hδ_sq : ‖δ t‖ ^ 2 = 2 := by rw [hnorm t, hα_sq]
      rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_one] at hδ_sq
      simpa [Real.norm_eq_abs, sq_abs, a, b, c] using hδ_sq
    have ha_eq : a = -1 := (sq_eq_one_iff.mp (by nlinarith [hb0, hca] : a ^ 2 = 1)).resolve_left
      (by linarith)
    have hc_eq : c = 1 := by linarith
    refine ⟨withLp_prod_ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun i ↦ ?_), hε_zero⟩
    · fin_cases i
      · change a = α.fst 0; rw [ha_eq]; simp [α, gammaNormal, orthogonalPairGamma_posUnitFin1]
      · change b = α.fst 1; rw [hb0]; simp [α, gammaNormal, orthogonalPairGamma_posUnitFin1]
    · fin_cases i; change c = α.snd 0; rw [hc_eq]; simp [α, gammaNormal, posUnitFin1]
  rw [show δ = fun _ ↦ α from funext fun t ↦ (hpair t).1,
    show ε = fun _ ↦ 0 from funext fun t ↦ (hpair t).2]
  exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩

/-- Constant exposing sequence in `quadCone` for the `negUnitFin1` facet of
`orthogonalPairGamma`. -/
theorem isExposingSeq_orthogonalPairGamma_neg :
    IsExposingSeq (gammaCone fun β ↦ (orthogonalPairGamma β : EuclideanSpace ℝ (Fin 2)))
      (gammaNormal (fun β ↦ (orthogonalPairGamma β : EuclideanSpace ℝ (Fin 2))) negUnitFin1) 0
      (fun _ ↦ WithLp.toLp 2 (EuclideanSpace.single 1 1, -EuclideanSpace.single 0 1)) := by
  let C := gammaCone fun β ↦ (orthogonalPairGamma β : EuclideanSpace ℝ (Fin 2))
  let α := gammaNormal (fun β ↦ (orthogonalPairGamma β : EuclideanSpace ℝ (Fin 2))) negUnitFin1
  let p : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
    WithLp.toLp 2 (EuclideanSpace.single 1 1, -EuclideanSpace.single 0 1)
  rw [isExposingSeq_iff_tendsto_and_tendsto]
  intro δ ε hnorm hvalid hsep
  have hpC : p ∈ C := mem_gammaCone_orthogonalPairGamma_iff.mpr (by simp [p])
  have h2pC : (2 : ℝ) • p ∈ C := smul_mem_gammaCone (by norm_num) hpC
  have h0C : (0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))) ∈ C :=
    zero_mem_gammaCone _
  let qPos : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
    WithLp.toLp 2 (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1,
      -EuclideanSpace.single 0 1)
  let qNeg : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
    WithLp.toLp 2 (-((2⁻¹ : ℝ) • EuclideanSpace.single 0 1) + EuclideanSpace.single 1 1,
      -EuclideanSpace.single 0 1)
  let r1 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
    WithLp.toLp 2 (EuclideanSpace.single 1 1, 0)
  have hqPosC : qPos ∈ C := mem_gammaCone_orthogonalPairGamma_iff.mpr (by simp [qPos])
  have hqNegC : qNeg ∈ C :=
    mem_gammaCone_orthogonalPairGamma_iff.mpr (by simp [qNeg]; norm_num)
  have hr1C : r1 ∈ C := mem_gammaCone_orthogonalPairGamma_iff.mpr (by simp [r1])
  have hpair : ∀ t, δ t = α ∧ ε t = 0 := fun t ↦ by
    set a := (δ t).fst 0; set b := (δ t).fst 1; set c := (δ t).snd 0
    have hε0 : 0 ≤ ε t := by simpa using hvalid t 0 h0C
    have hip : ⟪δ t, p⟫_ℝ = b - c := by rw [inner_withLp_fin2_fin1]; simp [p, b, c]; ring
    have hε_le : ε t ≤ b - c := by have := hsep t; rwa [hip] at this
    have hε_ge : b - c ≤ ε t := by have := hvalid t p hpC; rwa [hip] at this
    have h2bc : 2 * (b - c) ≤ ε t := by
      have := hvalid t ((2 : ℝ) • p) h2pC; rwa [real_inner_smul_right, hip] at this
    have hε_zero : ε t = 0 := by linarith
    have hcb : c = b := by linarith
    have ha_le : a ≤ 0 := by
      have h := hvalid t qPos hqPosC; rw [inner_withLp_fin2_fin1, hε_zero] at h
      simp only [qPos, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.add_apply, PiLp.neg_apply,
        PiLp.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, add_zero, zero_add,
        mul_one, mul_neg] at h
      change a + b + -c ≤ 0 at h; linarith
    have ha_ge : 0 ≤ a := by
      have h := hvalid t qNeg hqNegC; rw [inner_withLp_fin2_fin1, hε_zero] at h
      simp only [qNeg, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.add_apply, PiLp.neg_apply,
        PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
        zero_ne_one, mul_one, mul_zero, neg_zero, add_zero, zero_add, mul_neg] at h
      change -(a * 2⁻¹) + b + -c ≤ 0 at h; linarith
    have ha0 : a = 0 := le_antisymm ha_le ha_ge
    have hb_le : b ≤ 0 := by
      have h := hvalid t r1 hr1C; rw [inner_withLp_fin2_fin1, hε_zero] at h
      simpa [r1, b] using h
    have hnorm_sq : a ^ 2 + b ^ 2 + c ^ 2 = 2 := by
      have hα_sq : ‖α‖ ^ 2 = 2 := by
        rw [norm_gammaNormal_sq, orthogonalPairGamma_negUnitFin1]; norm_num
      have hδ_sq : ‖δ t‖ ^ 2 = 2 := by rw [hnorm t, hα_sq]
      rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_one] at hδ_sq
      simpa [Real.norm_eq_abs, sq_abs, a, b, c] using hδ_sq
    have hb_eq : b = -1 := (sq_eq_one_iff.mp (by nlinarith [ha0, hcb] : b ^ 2 = 1)).resolve_left
      (by linarith)
    have hc_eq : c = -1 := by linarith
    refine ⟨withLp_prod_ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun i ↦ ?_), hε_zero⟩
    · fin_cases i
      · change a = α.fst 0; rw [ha0]; simp [α, gammaNormal, orthogonalPairGamma_negUnitFin1]
      · change b = α.fst 1; rw [hb_eq]; simp [α, gammaNormal, orthogonalPairGamma_negUnitFin1]
    · fin_cases i; change c = α.snd 0; rw [hc_eq]; simp [α, gammaNormal, negUnitFin1]
  rw [show δ = fun _ ↦ α from funext fun t ↦ (hpair t).1,
    show ε = fun _ ↦ 0 from funext fun t ↦ (hpair t).2]
  exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩

/-- The cone `gammaCone` generated by `orthogonalPairGamma` is a **maximal** `quadCone`-free closed
convex set in `WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))`. -/
theorem isMaximalQuadFree_gammaCone_orthogonalPairGamma :
    IsMaximalQuadFree (quadCone (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)))
      (gammaCone fun β ↦ (orthogonalPairGamma β : EuclideanSpace ℝ (Fin 2))) := by
  refine isMaximalQuadFree_gammaCone_of_forall_isExposingSeq
    (fun β ↦ (norm_eq_of_mem_sphere (orthogonalPairGamma β)).le)
    isFullDim_gammaCone_orthogonalPairGamma fun β ↦ ?_
  rcases eq_posUnitFin1_or_negUnitFin1 β with rfl | rfl
  · exact ⟨fun _ ↦ WithLp.toLp 2 (EuclideanSpace.single 0 1, EuclideanSpace.single 0 1),
      isExposingSeq_orthogonalPairGamma_pos, fun _ ↦ by simp⟩
  · exact ⟨fun _ ↦ WithLp.toLp 2 (EuclideanSpace.single 1 1, -EuclideanSpace.single 0 1),
      isExposingSeq_orthogonalPairGamma_neg, fun _ ↦ by simp⟩

/-- Antipodal non-expansive sphere map sending `+1 ↦ e₀` and `-1 ↦ -e₀` on
`EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2)`, illustrating a sphere-nonexpansive map whose
`gammaCone` fails to be full-dimensional because `0 ∈ convexHull ℝ (range Γ)`. -/
noncomputable def antipodalPairGamma
    (β : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  if 0 ≤ (β : EuclideanSpace ℝ (Fin 1)) 0 then
    ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
  else
    ⟨-EuclideanSpace.single 0 (1 : ℝ), by simp⟩

@[simp]
theorem antipodalPairGamma_posUnitFin1 :
    (antipodalPairGamma posUnitFin1 : EuclideanSpace ℝ (Fin 2)) =
      EuclideanSpace.single 0 (1 : ℝ) := by simp [antipodalPairGamma]

@[simp]
theorem antipodalPairGamma_negUnitFin1 :
    (antipodalPairGamma negUnitFin1 : EuclideanSpace ℝ (Fin 2)) =
      -EuclideanSpace.single 0 (1 : ℝ) := by
  simp [antipodalPairGamma]; norm_num

theorem isSphereNonexpansive_antipodalPairGamma :
    IsSphereNonexpansive antipodalPairGamma := by
  rw [isSphereNonexpansive_iff_inner_le]; intro β₁ β₂
  rcases eq_posUnitFin1_or_negUnitFin1 β₁ with rfl | rfl <;>
    rcases eq_posUnitFin1_or_negUnitFin1 β₂ with rfl | rfl
  · simp
  · rw [antipodalPairGamma_posUnitFin1, antipodalPairGamma_negUnitFin1]
    simp [posUnitFin1, negUnitFin1]
  · rw [antipodalPairGamma_negUnitFin1, antipodalPairGamma_posUnitFin1]
    simp [posUnitFin1, negUnitFin1]
  · simp

theorem not_isFullDim_gammaCone_antipodalPairGamma :
    ¬ IsFullDim (gammaCone fun β ↦ (antipodalPairGamma β : EuclideanSpace ℝ (Fin 2))) := by
  rw [isFullDim_gammaCone_iff_zero_notMem_convexHull isSphereNonexpansive_antipodalPairGamma]
  push Not
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hp : e0 ∈ Set.range (fun β ↦ (antipodalPairGamma β : EuclideanSpace ℝ (Fin 2))) :=
    ⟨posUnitFin1, antipodalPairGamma_posUnitFin1⟩
  have hn : -e0 ∈ Set.range (fun β ↦ (antipodalPairGamma β : EuclideanSpace ℝ (Fin 2))) :=
    ⟨negUnitFin1, antipodalPairGamma_negUnitFin1⟩
  simpa [smul_neg] using convex_convexHull ℝ _ (subset_convexHull ℝ _ hp)
    (subset_convexHull ℝ _ hn) (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
    (by norm_num)

/-- **Sharpness of `IsSphereNonexpansive`**: on `EuclideanSpace ℝ (Fin 1)` ×
`EuclideanSpace ℝ (Fin 1)`, there exists a continuous map
`Γ : sphere 0 1 → EuclideanSpace ℝ (Fin 1)` such that `gammaCone Γ` is full-dimensional even though
`0 ∈ convexHull ℝ (Set.range Γ)`. -/
theorem exists_continuous_isFullDim_gammaCone_and_zero_mem_convexHull :
    ∃ Γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → EuclideanSpace ℝ (Fin 1),
      Continuous Γ ∧ IsFullDim (gammaCone Γ) ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈
        convexHull ℝ (Set.range Γ) := by
  let _ : Finite (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) := finite_sphere_fin1
  let _ : DiscreteTopology (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    Finite.instDiscreteTopology
  let v1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let vm2 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-2)
  let Γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → EuclideanSpace ℝ (Fin 1) := fun β ↦
    if 0 ≤ (β : EuclideanSpace ℝ (Fin 1)) 0 then v1 else vm2
  have hΓ_pos : Γ posUnitFin1 = v1 := by simp [Γ]
  have hΓ_neg : Γ negUnitFin1 = vm2 := by simp [Γ]
  have hfull : IsFullDim (gammaCone Γ) := by
    let U : Set (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :=
      {z | z.snd 0 < z.fst 0 ∧ 2 * z.fst 0 < z.snd 0}
    have hU_open : IsOpen U := by
      have hfst0 : Continuous fun z :
          WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦ z.fst 0 :=
        (EuclideanSpace.proj 0).continuous.comp (WithLp.continuous_fst 2 _ _)
      have hsnd0 : Continuous fun z :
          WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦ z.snd 0 :=
        (EuclideanSpace.proj 0).continuous.comp (WithLp.continuous_snd 2 _ _)
      exact (isOpen_lt hsnd0 hfst0).inter (isOpen_lt (continuous_const.mul hfst0) hsnd0)
    have hU_sub : U ⊆ gammaCone Γ := fun z ⟨h1, h2⟩ ↦ mem_gammaCone_iff.mpr fun β ↦ by
      rcases eq_posUnitFin1_or_negUnitFin1 β with rfl | rfl
      · rw [hΓ_pos]
        simp only [v1, posUnitFin1, EuclideanSpace.inner_single_left, map_one, one_mul]; linarith
      · rw [hΓ_neg]
        simp only [vm2, negUnitFin1, inner_neg_left, EuclideanSpace.inner_single_left, map_neg,
          map_ofNat, map_one, one_mul]
        linarith
    let z₀ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      WithLp.toLp 2 (EuclideanSpace.single 0 (-2 : ℝ), EuclideanSpace.single 0 (-3 : ℝ))
    have hz₀U : z₀ ∈ U := by simp [U, z₀]; norm_num
    exact ⟨z₀, interior_maximal hU_sub hU_open hz₀U⟩
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ convexHull ℝ (Set.range Γ) := by
    have hp : v1 ∈ Set.range Γ := ⟨posUnitFin1, hΓ_pos⟩
    have hn : vm2 ∈ Set.range Γ := ⟨negUnitFin1, hΓ_neg⟩
    have hcomb : (2 / 3 : ℝ) • v1 + (1 / 3 : ℝ) • vm2 = 0 := by
      apply PiLp.ext; intro i; fin_cases i; simp [v1, vm2]; ring
    have hmem := convex_convexHull ℝ _ (subset_convexHull ℝ _ hp)
      (subset_convexHull ℝ _ hn) (a := (2 / 3 : ℝ)) (b := (1 / 3 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    rwa [hcomb] at hmem
  exact ⟨Γ, continuous_of_discreteTopology, hfull, h0_mem⟩

end Witnesses

end PaperLib.Optimization.QuadraticFree
