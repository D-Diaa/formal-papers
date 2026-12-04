/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Function

/-!
# Separate Convexity, Multiaffine Maps, and Box-Vertex Extrema

A real-valued function `f : (ι → ℝ) → ℝ` on a Cartesian product space is *separately convex* on a
domain `s ⊆ (ι → ℝ)` (`IsSeparatelyConvexOn s f`) if it is convex along every coordinate-parallel
line segment whose endpoints belong to `s`. Separate convexity is strictly weaker than joint
convexity (`ConvexOn ℝ s f`): norms and `p`-th norm powers (`1 ≤ p`) of *multiaffine* maps
`g : (ι → ℝ) → E` (`IsMultiAffine g`) are separately convex on `ι → ℝ` despite failing joint
convexity whenever bilinear or higher-degree cross terms are present.

On finite-dimensional closed coordinate boxes `boxSet a b = ∏ i, [a i, b i]`, separate convexity
alone—with zero continuity or smoothness hypotheses on `f`—forces every point `x ∈ boxSet a b` to
be dominated in value by a vertex in `boxVertexSet a b = ∏ i, {a i, b i}`. Consequently, `f` is
bounded above on `boxSet a b` and, whenever `∀ i, a i ≤ b i`, attains its global maximum over
`boxSet a b` at a box vertex with `sSup (f '' boxSet a b) = sSup (f '' boxVertexSet a b)`. The
same vertex reduction extends to nonempty finite unions of coordinate boxes.

## Main declarations

* `boxSet`, `boxVertexSet`: closed coordinate box `∏ i, [a i, b i]` and vertex set
  `∏ i, {a i, b i}` in `ι → ℝ`, with `boxSet_def`, `boxVertexSet_def`, `mem_boxSet_iff`,
  `mem_boxVertexSet_iff`, `nonempty_boxVertexSet`, `nonempty_boxSet_iff`,
  `boxVertexSet_subset_boxSet`, `boxVertexSet_subset_boxSet_iff`,
  `nonempty_boxVertexSet_inter_boxSet_iff`, `convex_boxSet`, `isCompact_boxSet`, and
  `finite_boxVertexSet`.
* `IsSeparatelyConvexOn`: separate convexity along coordinate-parallel segments in `s ⊆ (ι → ℝ)`,
  with `isSeparatelyConvexOn_def`, `isSeparatelyConvexOn_iff`, `isSeparatelyConvexOn_of_convexOn`,
  `IsSeparatelyConvexOn.subset`, `IsSeparatelyConvexOn.on_boxSet`, `IsSeparatelyConvexOn.const`,
  `IsSeparatelyConvexOn.add`, `IsSeparatelyConvexOn.smul_nonneg`, `IsSeparatelyConvexOn.sup`,
  `IsSeparatelyConvexOn.comp_monotoneOn_convexOn`, `IsSeparatelyConvexOn.comp_monotone_convex`, and
  the univariate slice characterization `isSeparatelyConvexOn_iff_convexOn_update`.
* `IsMultiAffine`: coordinatewise affine maps `(ι → ℝ) → E` into a real module `E`, with
  `isMultiAffine_def`, `isMultiAffine_iff`, `IsMultiAffine.const`, `IsMultiAffine.proj`,
  `IsMultiAffine.add`, `IsMultiAffine.neg`, `IsMultiAffine.sub`, `IsMultiAffine.smul`,
  `IsMultiAffine.comp_linearMap`, `IsMultiAffine.finset_sum`, `IsMultiAffine.smul_real`,
  `isMultiAffine_finset_prod`, `isMultiAffine_mul_proj`, `IsMultiAffine.isSeparatelyConvexOn_norm`,
  and `IsMultiAffine.isSeparatelyConvexOn_norm_pow`.
* `IsSeparatelyConvexOn.exists_boxVertex_le`, `IsSeparatelyConvexOn.bddAbove_image_boxSet`,
  `IsSeparatelyConvexOn.exists_isMaxOn_boxVertexSet`,
  `IsSeparatelyConvexOn.sSup_boxSet_eq_sSup_boxVertexSet`,
  `IsSeparatelyConvexOn.exists_isMaxOn_iUnion_boxVertexSet`,
  `IsSeparatelyConvexOn.sSup_iUnion_boxSet_eq`: unconditional box-vertex domination, boundedness,
  attainment, and supremum reduction on coordinate boxes and finite unions of boxes.
* `isMultiAffine_complex_cube_witness`, `isMaxOn_norm_sq_complex_cube_witness`,
  `sSup_norm_sq_complex_cube_witness`, `not_isSeparatelyConvexOn_unitSquare_neg_sq`,
  `exists_gt_all_boxVertexSet_unitSquare_neg_sq`: 3D complex multiaffine benchmark on `[-1, 1]^3`
  with exact vertex maximum `10`, and 2D sharpness witness on `[0, 1]^2`.
-/

@[expose] public section

namespace Convex

/-! ### 1. Coordinate boxes and box vertex sets -/

section Box

variable {ι : Type*}

/-- Closed coordinate box `∏ i, [a i, b i]` in `ι → ℝ`. -/
def boxSet (a b : ι → ℝ) : Set (ι → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)

theorem boxSet_def (a b : ι → ℝ) :
    boxSet a b = Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i) :=
  rfl

@[simp, grind =]
theorem mem_boxSet_iff {a b x : ι → ℝ} :
    x ∈ boxSet a b ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i := by
  simp only [boxSet, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]

/-- Vertex set `∏ i, {a i, b i}` of the coordinate box with endpoint profiles `a` and `b`. -/
def boxVertexSet (a b : ι → ℝ) : Set (ι → ℝ) :=
  Set.pi Set.univ fun i ↦ ({a i, b i} : Set ℝ)

theorem boxVertexSet_def (a b : ι → ℝ) :
    boxVertexSet a b = Set.pi Set.univ fun i ↦ ({a i, b i} : Set ℝ) :=
  rfl

@[simp, grind =]
theorem mem_boxVertexSet_iff {a b x : ι → ℝ} :
    x ∈ boxVertexSet a b ↔ ∀ i, x i = a i ∨ x i = b i := by
  simp only [boxVertexSet, Set.mem_pi, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_const]

/-- The lower endpoint profile `a` always belongs to `boxVertexSet a b`. -/
theorem left_mem_boxVertexSet (a b : ι → ℝ) : a ∈ boxVertexSet a b :=
  mem_boxVertexSet_iff.mpr fun _ ↦ Or.inl rfl

/-- The upper endpoint profile `b` always belongs to `boxVertexSet a b`. -/
theorem right_mem_boxVertexSet (a b : ι → ℝ) : b ∈ boxVertexSet a b :=
  mem_boxVertexSet_iff.mpr fun _ ↦ Or.inr rfl

/-- Every vertex set `boxVertexSet a b` is nonempty, witnessed by `a`. -/
@[simp]
theorem nonempty_boxVertexSet (a b : ι → ℝ) : (boxVertexSet a b).Nonempty :=
  ⟨a, left_mem_boxVertexSet a b⟩

/-- When `∀ i, a i ≤ b i`, every vertex in `boxVertexSet a b` belongs to `boxSet a b`. -/
theorem boxVertexSet_subset_boxSet {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i) :
    boxVertexSet a b ⊆ boxSet a b := by
  intro v hv
  rw [mem_boxSet_iff]
  intro i
  rcases mem_boxVertexSet_iff.mp hv i with hvi | hvi
  · exact ⟨hvi.ge, hvi.trans_le (hab i)⟩
  · exact ⟨(hab i).trans hvi.symm.le, hvi.le⟩

/-- The closed box `boxSet a b` is nonempty if and only if `a i ≤ b i` for every `i`. -/
theorem nonempty_boxSet_iff {a b : ι → ℝ} :
    (boxSet a b).Nonempty ↔ ∀ i, a i ≤ b i :=
  ⟨fun ⟨_, hx⟩ i ↦ (mem_boxSet_iff.mp hx i).1.trans (mem_boxSet_iff.mp hx i).2,
    fun hab ↦ ⟨a, boxVertexSet_subset_boxSet hab (left_mem_boxVertexSet a b)⟩⟩

/-- The vertex set `boxVertexSet a b` is contained in `boxSet a b` if and only if `a ≤ b`
coordinatewise. -/
theorem boxVertexSet_subset_boxSet_iff {a b : ι → ℝ} :
    boxVertexSet a b ⊆ boxSet a b ↔ ∀ i, a i ≤ b i :=
  ⟨fun h i ↦ (mem_boxSet_iff.mp (h (left_mem_boxVertexSet a b)) i).2, boxVertexSet_subset_boxSet⟩

/-- The intersection `boxVertexSet a b ∩ boxSet a b` is nonempty if and only if `a ≤ b`
coordinatewise. -/
theorem nonempty_boxVertexSet_inter_boxSet_iff {a b : ι → ℝ} :
    (boxVertexSet a b ∩ boxSet a b).Nonempty ↔ ∀ i, a i ≤ b i :=
  ⟨fun ⟨x, _, hx⟩ ↦ nonempty_boxSet_iff.mp ⟨x, hx⟩,
    fun hab ↦ ⟨a, left_mem_boxVertexSet a b,
      boxVertexSet_subset_boxSet hab (left_mem_boxVertexSet a b)⟩⟩

/-- Every coordinate box `boxSet a b` is convex over `ℝ`. -/
theorem convex_boxSet (a b : ι → ℝ) : Convex ℝ (boxSet a b) :=
  convex_pi fun i _ ↦ convex_Icc (a i) (b i)

/-- Every coordinate box `boxSet a b` is compact in the product topology on `ι → ℝ`. -/
theorem isCompact_boxSet (a b : ι → ℝ) : IsCompact (boxSet a b) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Over a finite index type `ι`, the vertex set `boxVertexSet a b` is finite. -/
theorem finite_boxVertexSet [Finite ι] (a b : ι → ℝ) : (boxVertexSet a b).Finite :=
  Set.Finite.pi fun i ↦ (Set.finite_singleton (b i)).insert (a i)

end Box

/-! ### 2. Separate convexity and univariate coordinate-slice calculus -/

section SeparateConvex

variable {ι : Type*}

/-- A function `f : (ι → ℝ) → ℝ` is separately convex on `s ⊆ (ι → ℝ)` if every axis-parallel
convex combination of points in `s` remains in `s` and satisfies the convexity inequality. -/
def IsSeparatelyConvexOn (s : Set (ι → ℝ)) (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ x ∈ s, ∀ (i : ι) (y : ι → ℝ), y ∈ s → (∀ j, j ≠ i → y j = x j) →
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • x + b • y ∈ s ∧ f (a • x + b • y) ≤ a * f x + b * f y

theorem isSeparatelyConvexOn_def (s : Set (ι → ℝ)) (f : (ι → ℝ) → ℝ) :
    IsSeparatelyConvexOn s f =
      (∀ x ∈ s, ∀ (i : ι) (y : ι → ℝ), y ∈ s → (∀ j, j ≠ i → y j = x j) →
        ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
          a • x + b • y ∈ s ∧ f (a • x + b • y) ≤ a * f x + b * f y) :=
  rfl

@[simp, grind =]
theorem isSeparatelyConvexOn_iff {s : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ} :
    IsSeparatelyConvexOn s f ↔
      ∀ x ∈ s, ∀ (i : ι) (y : ι → ℝ), y ∈ s → (∀ j, j ≠ i → y j = x j) →
        ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
          a • x + b • y ∈ s ∧ f (a • x + b • y) ≤ a * f x + b * f y :=
  Iff.rfl

/-- Every jointly convex function `ConvexOn ℝ s f` on `s ⊆ (ι → ℝ)` is separately convex on `s`. -/
theorem isSeparatelyConvexOn_of_convexOn {s : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ}
    (hf : ConvexOn ℝ s f) : IsSeparatelyConvexOn s f := by
  rw [isSeparatelyConvexOn_iff]
  intro x hx _ y hy _ a b ha hb hab
  exact ⟨hf.1 hx hy ha hb hab, by simpa only [smul_eq_mul] using hf.2 hx hy ha hb hab⟩

/-- Separate convexity restricts from `t` to any convex subset `s ⊆ t`. -/
theorem IsSeparatelyConvexOn.subset {s t : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ}
    (hf : IsSeparatelyConvexOn t f) (hst : s ⊆ t) (hs : Convex ℝ s) :
    IsSeparatelyConvexOn s f := by
  rw [isSeparatelyConvexOn_iff] at hf ⊢
  intro x hx i y hy hyx a b ha hb hab
  exact ⟨hs hx hy ha hb hab, (hf x (hst hx) i y (hst hy) hyx a b ha hb hab).2⟩

/-- Separate convexity on `Set.univ` restricts to every coordinate box `boxSet a b`. -/
theorem IsSeparatelyConvexOn.on_boxSet {f : (ι → ℝ) → ℝ}
    (hf : IsSeparatelyConvexOn Set.univ f) (a b : ι → ℝ) :
    IsSeparatelyConvexOn (boxSet a b) f :=
  hf.subset (Set.subset_univ _) (convex_boxSet a b)

/-- Every constant function on a convex set `s ⊆ (ι → ℝ)` is separately convex on `s`. -/
theorem IsSeparatelyConvexOn.const {s : Set (ι → ℝ)} (hs : Convex ℝ s) (c : ℝ) :
    IsSeparatelyConvexOn s (fun _ ↦ c) :=
  isSeparatelyConvexOn_of_convexOn (convexOn_const c hs)

/-- Pointwise sums of separately convex functions on `s` are separately convex on `s`. -/
theorem IsSeparatelyConvexOn.add {s : Set (ι → ℝ)} {f g : (ι → ℝ) → ℝ}
    (hf : IsSeparatelyConvexOn s f) (hg : IsSeparatelyConvexOn s g) :
    IsSeparatelyConvexOn s (f + g) := by
  rw [isSeparatelyConvexOn_iff] at hf hg ⊢
  intro x hx i y hy hyx a b ha hb hab
  obtain ⟨hmem, hfle⟩ := hf x hx i y hy hyx a b ha hb hab
  obtain ⟨_, hgle⟩ := hg x hx i y hy hyx a b ha hb hab
  refine ⟨hmem, ?_⟩
  simp only [Pi.add_apply]
  linarith

/-- Nonnegative scalar multiples of separately convex functions on `s` are separately convex on
`s`. -/
theorem IsSeparatelyConvexOn.smul_nonneg {s : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ}
    (hf : IsSeparatelyConvexOn s f) {c : ℝ} (hc : 0 ≤ c) :
    IsSeparatelyConvexOn s (c • f) := by
  rw [isSeparatelyConvexOn_iff] at hf ⊢
  intro x hx i y hy hyx a b ha hb hab
  obtain ⟨hmem, hfle⟩ := hf x hx i y hy hyx a b ha hb hab
  refine ⟨hmem, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  calc
    c * f (a • x + b • y) ≤ c * (a * f x + b * f y) := mul_le_mul_of_nonneg_left hfle hc
    _ = a * (c * f x) + b * (c * f y) := by ring

/-- Pointwise maxima of separately convex functions on `s` are separately convex on `s`. -/
theorem IsSeparatelyConvexOn.sup {s : Set (ι → ℝ)} {f g : (ι → ℝ) → ℝ}
    (hf : IsSeparatelyConvexOn s f) (hg : IsSeparatelyConvexOn s g) :
    IsSeparatelyConvexOn s (f ⊔ g) := by
  rw [isSeparatelyConvexOn_iff] at hf hg ⊢
  intro x hx i y hy hyx a b ha hb hab
  obtain ⟨hmem, hfle⟩ := hf x hx i y hy hyx a b ha hb hab
  obtain ⟨_, hgle⟩ := hg x hx i y hy hyx a b ha hb hab
  refine ⟨hmem, ?_⟩
  simp only [Pi.sup_apply, sup_le_iff]
  constructor
  · calc
      f (a • x + b • y) ≤ a * f x + b * f y := hfle
      _ ≤ a * (f x ⊔ g x) + b * (f y ⊔ g y) :=
        add_le_add (mul_le_mul_of_nonneg_left le_sup_left ha)
          (mul_le_mul_of_nonneg_left le_sup_left hb)
  · calc
      g (a • x + b • y) ≤ a * g x + b * g y := hgle
      _ ≤ a * (f x ⊔ g x) + b * (f y ⊔ g y) :=
        add_le_add (mul_le_mul_of_nonneg_left le_sup_right ha)
          (mul_le_mul_of_nonneg_left le_sup_right hb)

/-- Post-composing a separately convex function `f` mapping `s` into `t ⊆ ℝ` with a function
`φ : ℝ → ℝ` that is nondecreasing and convex on `t` yields a separately convex function on `s`. -/
theorem IsSeparatelyConvexOn.comp_monotoneOn_convexOn {s : Set (ι → ℝ)} {t : Set ℝ}
    {f : (ι → ℝ) → ℝ} {φ : ℝ → ℝ} (hf : IsSeparatelyConvexOn s f) (hmaps : Set.MapsTo f s t)
    (hmono : MonotoneOn φ t) (hconv : ConvexOn ℝ t φ) :
    IsSeparatelyConvexOn s (φ ∘ f) := by
  rw [isSeparatelyConvexOn_iff] at hf ⊢
  intro x hx i y hy hyx a b ha hb hab
  obtain ⟨hmem, hfle⟩ := hf x hx i y hy hyx a b ha hb hab
  refine ⟨hmem, ?_⟩
  have hfx : f x ∈ t := hmaps hx
  have hfy : f y ∈ t := hmaps hy
  have hfcombo : f (a • x + b • y) ∈ t := hmaps hmem
  have hlin_mem : a * f x + b * f y ∈ t := by
    simpa only [smul_eq_mul] using hconv.1 hfx hfy ha hb hab
  calc
    φ (f (a • x + b • y)) ≤ φ (a * f x + b * f y) := hmono hfcombo hlin_mem hfle
    _ ≤ a * φ (f x) + b * φ (f y) := by
      simpa only [smul_eq_mul] using hconv.2 hfx hfy ha hb hab

/-- Post-composing a separately convex function with a globally monotone and convex function on `ℝ`
preserves separate convexity. -/
theorem IsSeparatelyConvexOn.comp_monotone_convex {s : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ}
    {φ : ℝ → ℝ} (hf : IsSeparatelyConvexOn s f) (hmono : Monotone φ)
    (hconv : ConvexOn ℝ Set.univ φ) :
    IsSeparatelyConvexOn s (φ ∘ f) :=
  hf.comp_monotoneOn_convexOn (Set.mapsTo_univ f s) (hmono.monotoneOn Set.univ) hconv

end SeparateConvex

section SeparateConvexUpdate

variable {ι : Type*} [DecidableEq ι]

private lemma combo_update_eq (x : ι → ℝ) (i : ι) (t₁ t₂ a b : ℝ) (hab : a + b = 1) :
    a • Function.update x i t₁ + b • Function.update x i t₂ =
      Function.update x i (a * t₁ + b * t₂) := by
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hji : j = i
  · subst hji
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hji]
    linear_combination x j * hab

/-- Under `[DecidableEq ι]`, `f` is separately convex on `s` if and only if for every basepoint
`x : ι → ℝ` and coordinate `i : ι`, the univariate slice `t ↦ f (Function.update x i t)` is convex
on `{t : ℝ | Function.update x i t ∈ s}`. -/
theorem isSeparatelyConvexOn_iff_convexOn_update {s : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ} :
    IsSeparatelyConvexOn s f ↔
      ∀ (x : ι → ℝ) (i : ι),
        ConvexOn ℝ {t : ℝ | Function.update x i t ∈ s} (fun t ↦ f (Function.update x i t)) := by
  rw [isSeparatelyConvexOn_iff]
  constructor
  · intro hf x i
    have hpair : ∀ t₁ ∈ {t : ℝ | Function.update x i t ∈ s},
        ∀ t₂ ∈ {t : ℝ | Function.update x i t ∈ s},
          ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
            Function.update x i (a * t₁ + b * t₂) ∈ s ∧
              f (Function.update x i (a * t₁ + b * t₂)) ≤
                a * f (Function.update x i t₁) + b * f (Function.update x i t₂) := by
      intro t₁ ht₁ t₂ ht₂ a b ha hb hab
      have hoff : ∀ j, j ≠ i → Function.update x i t₂ j = Function.update x i t₁ j := by
        intro j hji
        simp only [Function.update_of_ne hji]
      simpa only [combo_update_eq x i t₁ t₂ a b hab] using
        hf (Function.update x i t₁) ht₁ i (Function.update x i t₂) ht₂ hoff a b ha hb hab
    refine ⟨fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    · simpa only [Set.mem_ofPred_eq, smul_eq_mul] using (hpair t₁ ht₁ t₂ ht₂ a b ha hb hab).1
    · simpa only [smul_eq_mul] using (hpair t₁ ht₁ t₂ ht₂ a b ha hb hab).2
  · intro hslice x hx i y hy hyx a b ha hb hab
    have hupd_x : Function.update x i (x i) = x := Function.update_eq_self i x
    have hupd_y : Function.update x i (y i) = y := by
      ext j
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self]
      · simp only [Function.update_of_ne hji, hyx j hji]
    have hupd_combo : Function.update x i (a * x i + b * y i) = a • x + b • y := by
      rw [← combo_update_eq x i (x i) (y i) a b hab, hupd_x, hupd_y]
    have hx_mem : x i ∈ {t : ℝ | Function.update x i t ∈ s} := by
      simpa only [Set.mem_ofPred_eq, hupd_x] using hx
    have hy_mem : y i ∈ {t : ℝ | Function.update x i t ∈ s} := by
      simpa only [Set.mem_ofPred_eq, hupd_y] using hy
    have hc := hslice x i
    refine ⟨?_, ?_⟩
    · have hmem := hc.1 hx_mem hy_mem ha hb hab
      simpa only [Set.mem_ofPred_eq, smul_eq_mul, hupd_combo] using hmem
    · have hle := hc.2 hx_mem hy_mem ha hb hab
      simpa only [smul_eq_mul, hupd_combo, hupd_x, hupd_y] using hle

end SeparateConvexUpdate

/-! ### 3. Multiaffine maps and norm-power separate convexity -/

section MultiAffineModule

variable {ι E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- A map `g : (ι → ℝ) → E` into a real module `E` is multiaffine (separately affine) if it
preserves affine combinations `a • x + b • y` (`a + b = 1`) along every coordinate axis. -/
def IsMultiAffine (g : (ι → ℝ) → E) : Prop :=
  ∀ (x : ι → ℝ) (i : ι) (y : ι → ℝ), (∀ j, j ≠ i → y j = x j) →
    ∀ a b : ℝ, a + b = 1 → g (a • x + b • y) = a • g x + b • g y

theorem isMultiAffine_def (g : (ι → ℝ) → E) :
    IsMultiAffine g =
      (∀ (x : ι → ℝ) (i : ι) (y : ι → ℝ), (∀ j, j ≠ i → y j = x j) →
        ∀ a b : ℝ, a + b = 1 → g (a • x + b • y) = a • g x + b • g y) :=
  rfl

@[simp, grind =]
theorem isMultiAffine_iff {g : (ι → ℝ) → E} :
    IsMultiAffine g ↔
      ∀ (x : ι → ℝ) (i : ι) (y : ι → ℝ), (∀ j, j ≠ i → y j = x j) →
        ∀ a b : ℝ, a + b = 1 → g (a • x + b • y) = a • g x + b • g y :=
  Iff.rfl

/-- Constant maps `(ι → ℝ) → E` are multiaffine. -/
theorem IsMultiAffine.const (c : E) : IsMultiAffine (fun _ : ι → ℝ ↦ c) := by
  rw [isMultiAffine_iff]
  intro _ _ _ _ a b hab
  rw [← add_smul, hab, one_smul]

/-- Every coordinate evaluation `x ↦ x k` is multiaffine. -/
theorem IsMultiAffine.proj (k : ι) : IsMultiAffine (fun x : ι → ℝ ↦ x k) := by
  rw [isMultiAffine_iff]
  intro x _ y _ a b _
  simp only [Pi.add_apply, Pi.smul_apply]

/-- Pointwise sums of multiaffine maps are multiaffine. -/
theorem IsMultiAffine.add {g₁ g₂ : (ι → ℝ) → E}
    (hg₁ : IsMultiAffine g₁) (hg₂ : IsMultiAffine g₂) :
    IsMultiAffine (g₁ + g₂) := by
  rw [isMultiAffine_iff] at hg₁ hg₂ ⊢
  intro x i y hyx a b hab
  simp only [Pi.add_apply, hg₁ x i y hyx a b hab, hg₂ x i y hyx a b hab, smul_add,
    add_add_add_comm]

/-- Scalar multiples of multiaffine maps under any distributive action commuting with `ℝ` are
multiaffine. -/
theorem IsMultiAffine.smul {α : Type*} [Monoid α] [DistribMulAction α E] [SMulCommClass ℝ α E]
    {g : (ι → ℝ) → E} (hg : IsMultiAffine g) (c : α) :
    IsMultiAffine (c • g) := by
  rw [isMultiAffine_iff] at hg ⊢
  intro x i y hyx a b hab
  simp only [Pi.smul_apply, hg x i y hyx a b hab, smul_add]
  rw [← smul_comm a c, ← smul_comm b c]

/-- Post-composing a multiaffine map with an `ℝ`-linear map yields a multiaffine map. -/
theorem IsMultiAffine.comp_linearMap {g : (ι → ℝ) → E}
    (hg : IsMultiAffine g) (L : E →ₗ[ℝ] F) :
    IsMultiAffine (L ∘ g) := by
  rw [isMultiAffine_iff] at hg ⊢
  intro x i y hyx a b hab
  simp only [Function.comp_apply, hg x i y hyx a b hab, map_add, map_smul]

/-- Finite sums of multiaffine maps are multiaffine. -/
theorem IsMultiAffine.finset_sum {α : Type*} (s : Finset α) {g : α → (ι → ℝ) → E}
    (hg : ∀ k ∈ s, IsMultiAffine (g k)) :
    IsMultiAffine (fun x ↦ ∑ k ∈ s, g k x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using IsMultiAffine.const (0 : E)
  | insert k₀ s hk₀ ih =>
    have hhead : IsMultiAffine (g k₀) := hg k₀ (Finset.mem_insert_self k₀ s)
    have htail : IsMultiAffine (fun x ↦ ∑ k ∈ s, g k x) :=
      ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)
    simpa only [Finset.sum_insert hk₀, Pi.add_def] using hhead.add htail

/-- Scaling a fixed vector `c : E` by a scalar multiaffine map `φ : (ι → ℝ) → ℝ` produces a
multiaffine map `x ↦ φ x • c`. -/
theorem IsMultiAffine.smul_real {φ : (ι → ℝ) → ℝ} (hφ : IsMultiAffine φ) (c : E) :
    IsMultiAffine (fun x ↦ φ x • c) := by
  rw [isMultiAffine_iff] at hφ ⊢
  intro x i y hyx a b hab
  rw [hφ x i y hyx a b hab, add_smul, smul_assoc, smul_assoc]

end MultiAffineModule

section MultiAffineGroup

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Negation preserves multiaffine maps into a real vector space. -/
theorem IsMultiAffine.neg {g : (ι → ℝ) → E} (hg : IsMultiAffine g) :
    IsMultiAffine (-g) := by
  rw [isMultiAffine_iff] at hg ⊢
  intro x i y hyx a b hab
  simp only [Pi.neg_apply, hg x i y hyx a b hab, neg_add, smul_neg]

/-- Pointwise differences of multiaffine maps into a real vector space are multiaffine. -/
theorem IsMultiAffine.sub {g₁ g₂ : (ι → ℝ) → E}
    (hg₁ : IsMultiAffine g₁) (hg₂ : IsMultiAffine g₂) :
    IsMultiAffine (g₁ - g₂) :=
  sub_eq_add_neg g₁ g₂ ▸ hg₁.add hg₂.neg

end MultiAffineGroup

section MultiAffineAlgebra

/-- In any commutative `ℝ`-algebra `A`, a finite product `∏ k ∈ t, (u k + x k • v k)` whose factors
depend on pairwise distinct coordinates `k ∈ t` is multiaffine on `ι → ℝ`. -/
theorem isMultiAffine_finset_prod {ι A : Type*} [CommSemiring A] [Algebra ℝ A]
    (t : Finset ι) (u v : ι → A) :
    IsMultiAffine (fun x : ι → ℝ ↦ ∏ k ∈ t, (u k + x k • v k)) := by
  classical
  rw [isMultiAffine_iff]
  intro x i y hyx a b hab
  have hcombo_off : ∀ k, k ≠ i → (a • x + b • y) k = x k := by
    intro k hki
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hyx k hki]
    linear_combination x k * hab
  by_cases hi : i ∈ t
  · have hrest_y :
        ∏ k ∈ t.erase i, (u k + y k • v k) = ∏ k ∈ t.erase i, (u k + x k • v k) :=
      Finset.prod_congr rfl fun k hk ↦ by rw [hyx k (Finset.ne_of_mem_erase hk)]
    have hrest_c :
        ∏ k ∈ t.erase i, (u k + (a • x + b • y) k • v k) =
          ∏ k ∈ t.erase i, (u k + x k • v k) :=
      Finset.prod_congr rfl fun k hk ↦ by rw [hcombo_off k (Finset.ne_of_mem_erase hk)]
    rw [← Finset.mul_prod_erase t _ hi, ← Finset.mul_prod_erase t _ hi,
      ← Finset.mul_prod_erase t _ hi, hrest_y, hrest_c]
    have hfac :
        u i + (a • x + b • y) i • v i =
          a • (u i + x i • v i) + b • (u i + y i • v i) := by
      have hu : u i = a • u i + b • u i := by rw [← add_smul, hab, one_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_add]
      nth_rw 1 [hu]
      rw [add_smul, mul_smul, mul_smul]
      abel_nf
    rw [hfac, add_mul, smul_mul_assoc, smul_mul_assoc]
  · have hy_eq : ∏ k ∈ t, (u k + y k • v k) = ∏ k ∈ t, (u k + x k • v k) :=
      Finset.prod_congr rfl fun k hk ↦ by rw [hyx k (ne_of_mem_of_not_mem hk hi)]
    have hc_eq : ∏ k ∈ t, (u k + (a • x + b • y) k • v k) = ∏ k ∈ t, (u k + x k • v k) :=
      Finset.prod_congr rfl fun k hk ↦ by rw [hcombo_off k (ne_of_mem_of_not_mem hk hi)]
    rw [hy_eq, hc_eq, ← add_smul, hab, one_smul]

/-- For distinct coordinates `i ≠ j`, the bilinear monomial `x ↦ x i * x j` is multiaffine. -/
theorem isMultiAffine_mul_proj {ι : Type*} {i j : ι} (hij : i ≠ j) :
    IsMultiAffine (fun x : ι → ℝ ↦ x i * x j) := by
  classical
  have hprod := isMultiAffine_finset_prod ({i, j} : Finset ι) (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))
  simpa only [Finset.prod_pair hij, zero_add, smul_eq_mul, mul_one] using hprod

end MultiAffineAlgebra

section MultiAffineNorm

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma convexOn_Ici_pow {p : ℕ} (hp : 1 ≤ p) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ p) := by
  refine ⟨convex_Ici 0, fun u hu v hv a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_Ici] at hu hv
  simp only [smul_eq_mul]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  clear hp
  induction k with
  | zero =>
    simp only [Nat.zero_add, pow_one, le_rfl]
  | succ k ih =>
    have hcombo_nonneg : 0 ≤ a * u + b * v :=
      add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)
    have hstep1 :
        (a * u + b * v) ^ (k + 1 + 1) ≤
          (a * u + b * v) * (a * u ^ (k + 1) + b * v ^ (k + 1)) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left ih hcombo_nonneg
    have hcheb : 0 ≤ (u - v) * (u ^ (k + 1) - v ^ (k + 1)) := by
      rcases le_total u v with huv | hvu
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr huv)
          (sub_nonpos.mpr (pow_le_pow_left₀ hu huv (k + 1)))
      · exact mul_nonneg (sub_nonneg.mpr hvu)
          (sub_nonneg.mpr (pow_le_pow_left₀ hv hvu (k + 1)))
    have hprod_nonneg : 0 ≤ a * b * ((u - v) * (u ^ (k + 1) - v ^ (k + 1))) :=
      mul_nonneg (mul_nonneg ha hb) hcheb
    have hstep2 :
        (a * u + b * v) * (a * u ^ (k + 1) + b * v ^ (k + 1)) ≤
          a * u ^ (k + 1 + 1) + b * v ^ (k + 1 + 1) := by
      have hid :
          a * u ^ (k + 1 + 1) + b * v ^ (k + 1 + 1) -
              (a * u + b * v) * (a * u ^ (k + 1) + b * v ^ (k + 1)) =
            (1 - (a + b)) * (a * u ^ (k + 1 + 1) + b * v ^ (k + 1 + 1)) +
              a * b * ((u - v) * (u ^ (k + 1) - v ^ (k + 1))) := by
        simp only [pow_succ]
        ring
      rw [hab, sub_self, zero_mul, zero_add] at hid
      linarith
    exact hstep1.trans hstep2

/-- If `g : (ι → ℝ) → E` is multiaffine into a real normed space, then `x ↦ ‖g x‖` is separately
convex on `Set.univ`. -/
theorem IsMultiAffine.isSeparatelyConvexOn_norm {g : (ι → ℝ) → E} (hg : IsMultiAffine g) :
    IsSeparatelyConvexOn Set.univ (fun x ↦ ‖g x‖) := by
  rw [isSeparatelyConvexOn_iff]
  rw [isMultiAffine_iff] at hg
  intro x _ i y _ hyx a b ha hb hab
  refine ⟨Set.mem_univ _, ?_⟩
  calc
    ‖g (a • x + b • y)‖ = ‖a • g x + b • g y‖ := by rw [hg x i y hyx a b hab]
    _ ≤ ‖a • g x‖ + ‖b • g y‖ := norm_add_le _ _
    _ = a * ‖g x‖ + b * ‖g y‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- If `g : (ι → ℝ) → E` is multiaffine into a real normed space and `1 ≤ p`, then
`x ↦ ‖g x‖ ^ p` is separately convex on `Set.univ`. -/
theorem IsMultiAffine.isSeparatelyConvexOn_norm_pow {g : (ι → ℝ) → E} (hg : IsMultiAffine g)
    {p : ℕ} (hp : 1 ≤ p) :
    IsSeparatelyConvexOn Set.univ (fun x ↦ ‖g x‖ ^ p) := by
  have hmaps : Set.MapsTo (fun x ↦ ‖g x‖) Set.univ (Set.Ici (0 : ℝ)) :=
    fun x _ ↦ norm_nonneg (g x)
  have hmono : MonotoneOn (fun t : ℝ ↦ t ^ p) (Set.Ici (0 : ℝ)) :=
    fun u hu _ _ huv ↦ pow_le_pow_left₀ hu huv p
  exact hg.isSeparatelyConvexOn_norm.comp_monotoneOn_convexOn hmaps hmono (convexOn_Ici_pow hp)

/-- If `g : (ι → ℝ) → E` is multiaffine, then `x ↦ ‖g x‖` is separately convex on every box
`boxSet a b`. -/
theorem IsMultiAffine.isSeparatelyConvexOn_boxSet_norm {g : (ι → ℝ) → E} (hg : IsMultiAffine g)
    (a b : ι → ℝ) :
    IsSeparatelyConvexOn (boxSet a b) (fun x ↦ ‖g x‖) :=
  hg.isSeparatelyConvexOn_norm.on_boxSet a b

/-- If `g : (ι → ℝ) → E` is multiaffine and `1 ≤ p`, then `x ↦ ‖g x‖ ^ p` is separately convex on
every box `boxSet a b`. -/
theorem IsMultiAffine.isSeparatelyConvexOn_boxSet_norm_pow {g : (ι → ℝ) → E}
    (hg : IsMultiAffine g) (a b : ι → ℝ) {p : ℕ} (hp : 1 ≤ p) :
    IsSeparatelyConvexOn (boxSet a b) (fun x ↦ ‖g x‖ ^ p) :=
  (hg.isSeparatelyConvexOn_norm_pow hp).on_boxSet a b

end MultiAffineNorm

/-! ### 4. Box-vertex maximum principle on finite-dimensional boxes and box unions -/

section BoxVertexExtrema

variable {ι : Type*} [Finite ι]

/-- Every point `x ∈ boxSet a b` is dominated in `f`-value by some vertex `v ∈ boxVertexSet a b`
whenever `f` is separately convex on `boxSet a b` (without any continuity hypothesis on `f`). -/
theorem IsSeparatelyConvexOn.exists_boxVertex_le {a b : ι → ℝ} {f : (ι → ℝ) → ℝ}
    (hf : IsSeparatelyConvexOn (boxSet a b) f) {x : ι → ℝ} (hx : x ∈ boxSet a b) :
    ∃ v ∈ boxVertexSet a b, f x ≤ f v := by
  classical
  cases nonempty_fintype ι
  rw [isSeparatelyConvexOn_iff] at hf
  suffices hind : ∀ (S : Finset ι) (z : ι → ℝ), z ∈ boxSet a b →
      (∀ j, j ∉ S → z j = a j ∨ z j = b j) → ∃ v ∈ boxVertexSet a b, f z ≤ f v by
    exact hind Finset.univ x hx fun j hj ↦ (hj (Finset.mem_univ j)).elim
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro z _ hz_vert
    exact ⟨z, mem_boxVertexSet_iff.mpr fun j ↦ hz_vert j (Finset.notMem_empty j), le_rfl⟩
  | insert i S hi ih =>
    intro z hz hz_vert
    have hz_bounds := mem_boxSet_iff.mp hz
    have hab_i : a i ≤ b i := (hz_bounds i).1.trans (hz_bounds i).2
    let z_a : ι → ℝ := Function.update z i (a i)
    let z_b : ι → ℝ := Function.update z i (b i)
    have hza_mem : z_a ∈ boxSet a b := by
      rw [mem_boxSet_iff]
      intro j
      by_cases hji : j = i
      · subst hji
        simpa only [z_a, Function.update_self] using And.intro le_rfl hab_i
      · simpa only [z_a, Function.update_of_ne hji] using hz_bounds j
    have hzb_mem : z_b ∈ boxSet a b := by
      rw [mem_boxSet_iff]
      intro j
      by_cases hji : j = i
      · subst hji
        simpa only [z_b, Function.update_self] using And.intro hab_i le_rfl
      · simpa only [z_b, Function.update_of_ne hji] using hz_bounds j
    have hza_vert : ∀ j, j ∉ S → z_a j = a j ∨ z_a j = b j := by
      intro j hjS
      by_cases hji : j = i
      · subst hji
        simp only [z_a, Function.update_self, true_or]
      · simpa only [z_a, Function.update_of_ne hji] using
          hz_vert j fun hmem ↦ (Finset.mem_insert.mp hmem).elim hji hjS
    have hzb_vert : ∀ j, j ∉ S → z_b j = a j ∨ z_b j = b j := by
      intro j hjS
      by_cases hji : j = i
      · subst hji
        simp only [z_b, Function.update_self, or_true]
      · simpa only [z_b, Function.update_of_ne hji] using
          hz_vert j fun hmem ↦ (Finset.mem_insert.mp hmem).elim hji hjS
    have hmax : f z ≤ max (f z_a) (f z_b) := by
      rcases hab_i.eq_or_lt with heq | hlt
      · have hzi : z i = a i := le_antisymm ((hz_bounds i).2.trans_eq heq.symm) (hz_bounds i).1
        have hzeq : z = z_a := by
          ext j
          by_cases hji : j = i
          · subst hji
            simp only [z_a, Function.update_self, hzi]
          · simp only [z_a, Function.update_of_ne hji]
        rw [hzeq]
        exact le_max_left _ _
      · have hpos : 0 < b i - a i := sub_pos.mpr hlt
        let α : ℝ := (b i - z i) / (b i - a i)
        let β : ℝ := (z i - a i) / (b i - a i)
        have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr (hz_bounds i).2) hpos.le
        have hβ : 0 ≤ β := div_nonneg (sub_nonneg.mpr (hz_bounds i).1) hpos.le
        have hαβ : α + β = 1 := by
          dsimp only [α, β]
          rw [← add_div, sub_add_sub_cancel, div_self hpos.ne']
        have hoff : ∀ j, j ≠ i → z_b j = z_a j := by
          intro j hji
          simp only [z_a, z_b, Function.update_of_ne hji]
        have hcombo : α • z_a + β • z_b = z := by
          ext j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hji : j = i
          · subst hji
            simp only [z_a, z_b, Function.update_self]
            dsimp only [α, β]
            have hne : b j - a j ≠ 0 := hpos.ne'
            field_simp
            ring
          · simp only [z_a, z_b, Function.update_of_ne hji]
            linear_combination z j * hαβ
        have hfle := (hf z_a hza_mem i z_b hzb_mem hoff α β hα hβ hαβ).2
        rw [hcombo] at hfle
        calc
          f z ≤ α * f z_a + β * f z_b := hfle
          _ ≤ α * max (f z_a) (f z_b) + β * max (f z_a) (f z_b) :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hα)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hβ)
          _ = max (f z_a) (f z_b) := by linear_combination max (f z_a) (f z_b) * hαβ
    rcases le_max_iff.mp hmax with hza_le | hzb_le
    · obtain ⟨v, hv, hfv⟩ := ih z_a hza_mem hza_vert
      exact ⟨v, hv, hza_le.trans hfv⟩
    · obtain ⟨v, hv, hfv⟩ := ih z_b hzb_mem hzb_vert
      exact ⟨v, hv, hzb_le.trans hfv⟩

/-- Any function `f` separately convex on `boxSet a b` is bounded above on `boxSet a b`. -/
theorem IsSeparatelyConvexOn.bddAbove_image_boxSet {a b : ι → ℝ} {f : (ι → ℝ) → ℝ}
    (hf : IsSeparatelyConvexOn (boxSet a b) f) :
    BddAbove (f '' boxSet a b) := by
  have hfin : (f '' boxVertexSet a b).Finite := (finite_boxVertexSet a b).image f
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨v, hv, hxv⟩ := hf.exists_boxVertex_le hx
  exact hxv.trans (hM ⟨v, hv, rfl⟩)

/-- Every separately convex function on `boxSet a b` admits a vertex `v ∈ boxVertexSet a b`
maximizing `f` over `boxSet a b` (and lying in `boxSet a b` whenever `∀ i, a i ≤ b i`). -/
theorem IsSeparatelyConvexOn.exists_isMaxOn_boxVertexSet {a b : ι → ℝ} {f : (ι → ℝ) → ℝ}
    (hf : IsSeparatelyConvexOn (boxSet a b) f) :
    ∃ v ∈ boxVertexSet a b, IsMaxOn f (boxSet a b) v := by
  have hfin : (boxVertexSet a b).Finite := finite_boxVertexSet a b
  have hne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr (nonempty_boxVertexSet a b)
  obtain ⟨v₀, hv₀_mem, hv₀_max⟩ := Finset.exists_max_image hfin.toFinset f hne
  have hv₀ : v₀ ∈ boxVertexSet a b := hfin.mem_toFinset.mp hv₀_mem
  refine ⟨v₀, hv₀, fun x hx ↦ ?_⟩
  obtain ⟨v, hv, hxv⟩ := hf.exists_boxVertex_le hx
  exact hxv.trans (hv₀_max v (hfin.mem_toFinset.mpr hv))

/-- When `∀ i, a i ≤ b i` and `f` is separately convex on `boxSet a b`, the supremum of `f` over
`boxSet a b` equals its supremum over `boxVertexSet a b`. -/
theorem IsSeparatelyConvexOn.sSup_boxSet_eq_sSup_boxVertexSet {a b : ι → ℝ} {f : (ι → ℝ) → ℝ}
    (hf : IsSeparatelyConvexOn (boxSet a b) f) (hab : ∀ i, a i ≤ b i) :
    sSup (f '' boxSet a b) = sSup (f '' boxVertexSet a b) := by
  obtain ⟨v₀, hv₀, hmax⟩ := hf.exists_isMaxOn_boxVertexSet
  have hsub := boxVertexSet_subset_boxSet hab
  have hgreat_box : IsGreatest (f '' boxSet a b) (f v₀) :=
    ⟨⟨v₀, hsub hv₀, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmax hx⟩
  have hgreat_vert : IsGreatest (f '' boxVertexSet a b) (f v₀) :=
    ⟨⟨v₀, hv₀, rfl⟩, by rintro _ ⟨v, hv, rfl⟩; exact hmax (hsub hv)⟩
  rw [hgreat_box.csSup_eq, hgreat_vert.csSup_eq]

/-- Over a nonempty finite family of coordinate boxes `boxSet (a k) (b k)` on each of which `f` is
separately convex, `f` admits a maximizer over `⋃ k, boxSet (a k) (b k)` in
`⋃ k, boxVertexSet (a k) (b k)`. -/
theorem IsSeparatelyConvexOn.exists_isMaxOn_iUnion_boxVertexSet {K : Type*}
    [Finite K] [Nonempty K] {a b : K → ι → ℝ} {f : (ι → ℝ) → ℝ}
    (hf : ∀ k, IsSeparatelyConvexOn (boxSet (a k) (b k)) f) :
    ∃ v ∈ ⋃ k, boxVertexSet (a k) (b k), IsMaxOn f (⋃ k, boxSet (a k) (b k)) v := by
  let V : Set (ι → ℝ) := ⋃ k, boxVertexSet (a k) (b k)
  have hV_fin : V.Finite := Set.finite_iUnion fun k ↦ finite_boxVertexSet (a k) (b k)
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have hV_ne : V.Nonempty :=
    ⟨a k₀, Set.mem_iUnion.mpr ⟨k₀, left_mem_boxVertexSet (a k₀) (b k₀)⟩⟩
  obtain ⟨v₀, hv₀_fin, hv₀_max⟩ :=
    Finset.exists_max_image hV_fin.toFinset f (hV_fin.toFinset_nonempty.mpr hV_ne)
  refine ⟨v₀, hV_fin.mem_toFinset.mp hv₀_fin, fun x hx ↦ ?_⟩
  obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
  obtain ⟨v, hvk, hxv⟩ := (hf k).exists_boxVertex_le hxk
  have hvV : v ∈ V := Set.mem_iUnion.mpr ⟨k, hvk⟩
  exact hxv.trans (hv₀_max v (hV_fin.mem_toFinset.mpr hvV))

/-- Over a nonempty finite family of nonempty coordinate boxes `boxSet (a k) (b k)` on each of
which `f` is separately convex, the supremum of `f` over `⋃ k, boxSet (a k) (b k)` equals its
supremum over `⋃ k, boxVertexSet (a k) (b k)`. -/
theorem IsSeparatelyConvexOn.sSup_iUnion_boxSet_eq {K : Type*}
    [Finite K] [Nonempty K] {a b : K → ι → ℝ} {f : (ι → ℝ) → ℝ}
    (hab : ∀ k i, a k i ≤ b k i)
    (hf : ∀ k, IsSeparatelyConvexOn (boxSet (a k) (b k)) f) :
    sSup (f '' (⋃ k, boxSet (a k) (b k))) = sSup (f '' (⋃ k, boxVertexSet (a k) (b k))) := by
  obtain ⟨v₀, hv₀, hmax⟩ := IsSeparatelyConvexOn.exists_isMaxOn_iUnion_boxVertexSet hf
  have hsub : (⋃ k, boxVertexSet (a k) (b k)) ⊆ ⋃ k, boxSet (a k) (b k) :=
    Set.iUnion_mono fun k ↦ boxVertexSet_subset_boxSet (hab k)
  have hgreat_union : IsGreatest (f '' (⋃ k, boxSet (a k) (b k))) (f v₀) :=
    ⟨⟨v₀, hsub hv₀, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmax hx⟩
  have hgreat_vert : IsGreatest (f '' (⋃ k, boxVertexSet (a k) (b k))) (f v₀) :=
    ⟨⟨v₀, hv₀, rfl⟩, by rintro _ ⟨v, hv, rfl⟩; exact hmax (hsub hv)⟩
  rw [hgreat_union.csSup_eq, hgreat_vert.csSup_eq]

end BoxVertexExtrema

/-! ### 5. Positive 3D complex multiaffine witness and 2D sharpness counterexample -/

section Witnesses

/-- The 3D complex polynomial `g(x) = 1 + x₀ + i x₁ + x₀ x₂` on `Fin 3 → ℝ` is multiaffine. -/
theorem isMultiAffine_complex_cube_witness :
    IsMultiAffine (fun x : Fin 3 → ℝ ↦
      (1 : ℂ) + (x 0 : ℂ) + Complex.I * (x 1 : ℂ) + ((x 0 * x 2 : ℝ) : ℂ)) := by
  have h0 : IsMultiAffine (fun x : Fin 3 → ℝ ↦ (x 0 : ℂ)) := by
    simpa only [Complex.real_smul, mul_one] using (IsMultiAffine.proj (0 : Fin 3)).smul_real (1 : ℂ)
  have h1 : IsMultiAffine (fun x : Fin 3 → ℝ ↦ Complex.I * (x 1 : ℂ)) := by
    simpa only [Complex.real_smul, mul_comm] using
      (IsMultiAffine.proj (1 : Fin 3)).smul_real Complex.I
  have h02 : IsMultiAffine (fun x : Fin 3 → ℝ ↦ ((x 0 * x 2 : ℝ) : ℂ)) := by
    simpa only [Complex.real_smul, mul_one] using
      (isMultiAffine_mul_proj (by decide : (0 : Fin 3) ≠ 2)).smul_real (1 : ℂ)
  exact (((IsMultiAffine.const (1 : ℂ)).add h0).add h1).add h02

private lemma norm_sq_complex_cube_le_ten_of_mem_boxVertexSet {v : Fin 3 → ℝ}
    (hv : v ∈ boxVertexSet (-1 : Fin 3 → ℝ) 1) :
    ‖(1 : ℂ) + (v 0 : ℂ) + Complex.I * (v 1 : ℂ) + ((v 0 * v 2 : ℝ) : ℂ)‖ ^ 2 ≤ 10 := by
  have hv0 := mem_boxVertexSet_iff.mp hv 0
  have hv1 := mem_boxVertexSet_iff.mp hv 1
  have hv2 := mem_boxVertexSet_iff.mp hv 2
  simp only [Pi.neg_apply, Pi.one_apply] at hv0 hv1 hv2
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.one_im, Complex.mul_im]
  rcases hv0 with h0 | h0 <;> rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2 <;>
    norm_num [h0, h1, h2]

private lemma norm_sq_complex_cube_at_one :
    ‖(1 : ℂ) + ((1 : Fin 3 → ℝ) 0 : ℂ) + Complex.I * ((1 : Fin 3 → ℝ) 1 : ℂ) +
        ((((1 : Fin 3 → ℝ) 0 * (1 : Fin 3 → ℝ) 2 : ℝ)) : ℂ)‖ ^ 2 = 10 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Pi.one_apply, Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.one_im, Complex.mul_im]
  norm_num

/-- On the 3D cube `[-1, 1]^3`, `x ↦ ‖1 + x₀ + i x₁ + x₀ x₂‖ ^ 2` attains its global maximum at
the vertex `1 = (1, 1, 1)`. -/
theorem isMaxOn_norm_sq_complex_cube_witness :
    IsMaxOn
      (fun x : Fin 3 → ℝ ↦
        ‖(1 : ℂ) + (x 0 : ℂ) + Complex.I * (x 1 : ℂ) + ((x 0 * x 2 : ℝ) : ℂ)‖ ^ 2)
      (boxSet (-1) 1) 1 := by
  have hsep :
      IsSeparatelyConvexOn (boxSet (-1 : Fin 3 → ℝ) 1)
        (fun x : Fin 3 → ℝ ↦
          ‖(1 : ℂ) + (x 0 : ℂ) + Complex.I * (x 1 : ℂ) + ((x 0 * x 2 : ℝ) : ℂ)‖ ^ 2) :=
    isMultiAffine_complex_cube_witness.isSeparatelyConvexOn_boxSet_norm_pow (-1) 1 (by decide)
  intro x hx
  obtain ⟨v, hv, hxv⟩ := hsep.exists_boxVertex_le hx
  exact hxv.trans ((norm_sq_complex_cube_le_ten_of_mem_boxVertexSet hv).trans_eq
    norm_sq_complex_cube_at_one.symm)

/-- On the 3D cube `[-1, 1]^3`, the global supremum of `‖1 + x₀ + i x₁ + x₀ x₂‖ ^ 2` is `10`. -/
theorem sSup_norm_sq_complex_cube_witness :
    sSup
      ((fun x : Fin 3 → ℝ ↦
        ‖(1 : ℂ) + (x 0 : ℂ) + Complex.I * (x 1 : ℂ) + ((x 0 * x 2 : ℝ) : ℂ)‖ ^ 2) ''
        boxSet (-1) 1) = 10 := by
  have h1_mem : (1 : Fin 3 → ℝ) ∈ boxSet (-1 : Fin 3 → ℝ) 1 :=
    boxVertexSet_subset_boxSet (fun _ ↦ by norm_num) (right_mem_boxVertexSet (-1) 1)
  have hgreat :
      IsGreatest
        ((fun x : Fin 3 → ℝ ↦
          ‖(1 : ℂ) + (x 0 : ℂ) + Complex.I * (x 1 : ℂ) + ((x 0 * x 2 : ℝ) : ℂ)‖ ^ 2) ''
          boxSet (-1) 1) 10 := by
    refine ⟨⟨1, h1_mem, norm_sq_complex_cube_at_one⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (isMaxOn_norm_sq_complex_cube_witness hx).trans_eq norm_sq_complex_cube_at_one
  exact hgreat.csSup_eq

/-- Sharpness witness on `[0, 1]^2`: `f(x) = -(x₀ - 1/2)^2` fails `IsSeparatelyConvexOn` on
`boxSet 0 1`. -/
theorem not_isSeparatelyConvexOn_unitSquare_neg_sq :
    ¬ IsSeparatelyConvexOn (boxSet (0 : Fin 2 → ℝ) 1) (fun x ↦ -(x 0 - 1 / 2) ^ 2) := by
  intro hf
  rw [isSeparatelyConvexOn_iff] at hf
  let y : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
  have hx : (0 : Fin 2 → ℝ) ∈ boxSet (0 : Fin 2 → ℝ) 1 :=
    boxVertexSet_subset_boxSet (fun _ ↦ by norm_num) (left_mem_boxVertexSet 0 1)
  have hy : y ∈ boxSet (0 : Fin 2 → ℝ) 1 := by
    rw [mem_boxSet_iff]
    intro i
    fin_cases i <;> simp only [y, Pi.zero_apply, Pi.one_apply] <;> norm_num
  have hyx : ∀ j : Fin 2, j ≠ 0 → y j = (0 : Fin 2 → ℝ) j := by
    intro j hj
    dsimp only [y]
    split_ifs with h
    · exact (hj h).elim
    · rfl
  have hmid :=
    (hf 0 hx 0 y hy hyx (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)).2
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, y, ↓reduceIte] at hmid
  norm_num at hmid

/-- Sharpness witness on `[0, 1]^2`: without separate convexity, `f(x) = -(x₀ - 1/2)^2` takes the
value `0` at `(1/2, 0) ∈ boxSet 0 1`, strictly exceeding `-1/4 = f(v)` for every vertex
`v ∈ boxVertexSet 0 1`, so `sSup` on `boxVertexSet 0 1` is strictly smaller than `sSup` on
`boxSet 0 1`. -/
theorem exists_gt_all_boxVertexSet_unitSquare_neg_sq :
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ -(x 0 - 1 / 2) ^ 2
    let x₀ : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 / 2 else 0
    x₀ ∈ boxSet (0 : Fin 2 → ℝ) 1 ∧
      (∀ v ∈ boxVertexSet (0 : Fin 2 → ℝ) 1, f v < f x₀) ∧
      sSup (f '' boxVertexSet 0 1) = -1 / 4 ∧
      sSup (f '' boxSet 0 1) = 0 := by
  intro f x₀
  have hx₀ : x₀ ∈ boxSet (0 : Fin 2 → ℝ) 1 := by
    rw [mem_boxSet_iff]
    intro i
    fin_cases i <;> simp only [x₀, Pi.zero_apply, Pi.one_apply] <;> norm_num
  have hfx₀ : f x₀ = 0 := by
    simp only [f, x₀, ↓reduceIte]
    norm_num
  have hvert_eq : ∀ v ∈ boxVertexSet (0 : Fin 2 → ℝ) 1, f v = -1 / 4 := by
    intro v hv
    have hv0 := mem_boxVertexSet_iff.mp hv 0
    simp only [Pi.zero_apply, Pi.one_apply] at hv0
    rcases hv0 with h0 | h0 <;> simp only [f, h0] <;> norm_num
  have hvert_lt : ∀ v ∈ boxVertexSet (0 : Fin 2 → ℝ) 1, f v < f x₀ := by
    intro v hv
    rw [hvert_eq v hv, hfx₀]
    norm_num
  have hgreat_vert : IsGreatest (f '' boxVertexSet (0 : Fin 2 → ℝ) 1) (-1 / 4) := by
    refine ⟨⟨0, left_mem_boxVertexSet 0 1, hvert_eq 0 (left_mem_boxVertexSet 0 1)⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact (hvert_eq v hv).le
  have hgreat_box : IsGreatest (f '' boxSet (0 : Fin 2 → ℝ) 1) 0 := by
    refine ⟨⟨x₀, hx₀, hfx₀⟩, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact neg_nonpos.mpr (sq_nonneg (x 0 - 1 / 2))
  exact ⟨hx₀, hvert_lt, hgreat_vert.csSup_eq, hgreat_box.csSup_eq⟩

end Witnesses

end Convex

end
