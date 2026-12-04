module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.BigonTopology
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.CurveSmoothing

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Cardinality
import TauCeti.Topology.JordanCurve.Path

/-!
# Rectangle Geometry and Carathéodory Smoothing for Torus Lifts

This module provides axis-aligned rectangle Jordan boundaries and periodic Carathéodory curve
smoothing for `ℤ²`-equivariant self-homeomorphisms `H : ℂ ≃ₜ ℂ`:

1. **Rectangle domains and boundary paths** (`rectSet`, `rectOpen`, `segPath`,
   `exists_rect_horiz_boundary`, `exists_rect_vert_boundary`, `isThetaTriad_of_crosscut`):
   piecewise-linear boundary paths of axis-aligned rectangles with `filledHull C \ C = rectOpen`.
2. **Transverse level selection** (`exists_Ioo_notMem_of_countable`, `countable_sub_int_image`,
   `hasLocalStrictCrossing_comp_sub_add`, `hasLocalStrictCrossing_of_analytic_affine`).
3. **Two-rectangle Carathéodory smoothing**:
   - `exists_z2Equiv_transverse_horiz_of_smooth`: smooths `H(ℝ)` and chooses a regular horizontal
     level `y₀` crossed only transversely.
   - `exists_z2Equiv_transverse_vert_in_strip_of_smooth`: strip-preserving smoothing of
     `H(ℝ) ⊆ ℝ × (-1/2, 1/2)` choosing a regular vertical level `x₀`.
-/

public section

open scoped unitInterval Topology
open Set Function Metric

namespace LowComplexityTorus

open PaperLib.LowComplexityTorus

/-! ### 1. Rectangle Domains, Segments, and Boundary Paths -/

/-- Closed axis-aligned rectangle `[a, b] × [c, d]` in `ℂ`. -/
@[expose] def rectSet (a b c d : ℝ) : Set ℂ :=
  {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d}

/-- Open axis-aligned rectangle `(a, b) × (c, d)` in `ℂ`. -/
@[expose] def rectOpen (a b c d : ℝ) : Set ℂ :=
  {z : ℂ | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d}

theorem rectOpen_subset_rectSet (a b c d : ℝ) : rectOpen a b c d ⊆ rectSet a b c d :=
  fun _ hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩

theorem isCompact_rectSet (a b c d : ℝ) : IsCompact (rectSet a b c d) := by
  let φ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hφ : Continuous φ :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have himg : φ '' (Icc a b ×ˢ Icc c d) = rectSet a b c d := by
    ext z
    constructor
    · rintro ⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, rfl⟩
      simpa [φ, rectSet] using And.intro hx1 (And.intro hx2 (And.intro hy1 hy2))
    · rintro ⟨hx1, hx2, hy1, hy2⟩
      exact ⟨(z.re, z.im), ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, Complex.re_add_im z⟩
  rw [← himg]
  exact (isCompact_Icc.prod isCompact_Icc).image hφ

theorem isBounded_rectOpen (a b c d : ℝ) : Bornology.IsBounded (rectOpen a b c d) :=
  (isCompact_rectSet a b c d).isBounded.subset (rectOpen_subset_rectSet a b c d)

theorem isConnected_rectOpen {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    IsConnected (rectOpen a b c d) := by
  let φ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hφ : Continuous φ :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have himg : φ '' (Ioo a b ×ˢ Ioo c d) = rectOpen a b c d := by
    ext z
    constructor
    · rintro ⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, rfl⟩
      simpa [φ, rectOpen] using And.intro hx1 (And.intro hx2 (And.intro hy1 hy2))
    · rintro ⟨hx1, hx2, hy1, hy2⟩
      exact ⟨(z.re, z.im), ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, Complex.re_add_im z⟩
  rw [← himg]
  exact ((isConnected_Ioo hab).prod (isConnected_Ioo hcd)).image φ hφ.continuousOn

theorem disjoint_translates_rectOpen {a b c d : ℝ} (hw : b - a ≤ 1) (hh : d - c ≤ 1) :
    ∀ m n : ℤ, (m, n) ≠ (0, 0) →
      Disjoint (rectOpen a b c d) ((fun z : ℂ => z + latticeVec m n) '' rectOpen a b c d) := by
  intro m n hmn
  rw [disjoint_left]
  rintro w hw ⟨z, hz, rfl⟩
  have hre : (z + latticeVec m n).re = z.re + (m : ℝ) := by simp [latticeVec_apply]
  have him : (z + latticeVec m n).im = z.im + (n : ℝ) := by simp [latticeVec_apply]
  rw [rectOpen, mem_ofPred_eq, hre, him] at hw
  have hm0 : m = 0 := by
    by_contra hm
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    rcases abs_cases (m : ℝ) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [hw.1, hw.2.1, hz.1, hz.2.1]
  have hn0 : n = 0 := by
    by_contra hn
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    rcases abs_cases (n : ℝ) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      linarith [hw.2.2.1, hw.2.2.2, hz.2.2.1, hz.2.2.2]
  exact hmn (Prod.ext hm0 hn0)

theorem disjoint_translates_image_of_z2Equiv {H : ℂ ≃ₜ ℂ} (hH : IsZ2Equiv H) {U : Set ℂ}
    (hdisj : ∀ m n : ℤ, (m, n) ≠ (0, 0) →
      Disjoint U ((fun z : ℂ => z + latticeVec m n) '' U)) :
    ∀ m n : ℤ, (m, n) ≠ (0, 0) →
      Disjoint (H '' U) ((fun z : ℂ => z + latticeVec m n) '' (H '' U)) := by
  intro m n hmn
  rw [disjoint_left]
  rintro w ⟨u₁, hu₁, rfl⟩ ⟨_, ⟨u₂, hu₂, rfl⟩, heq⟩
  dsimp only at heq
  have heq' : H (u₂ + latticeVec m n) = H u₁ := by rw [hH m n u₂, heq]
  have hu : u₁ = u₂ + latticeVec m n := (H.injective heq').symm
  exact disjoint_left.mp (hdisj m n hmn) hu₁ ⟨u₂, hu₂, hu.symm⟩

/-- Straight-line segment path from `p` to `q` in `ℂ`. -/
@[expose] def segPath (p q : ℂ) : Path p q where
  toFun s := p + ((s : ℝ) : ℂ) * (q - p)
  continuous_toFun :=
    continuous_const.add
      ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
  source' := by simp
  target' := by simp

@[simp]
theorem segPath_re (p q : ℂ) (s : I) :
    (segPath p q s).re = p.re + (s : ℝ) * (q.re - p.re) := by
  change (p + ((s : ℝ) : ℂ) * (q - p)).re = _
  simp

@[simp]
theorem segPath_im (p q : ℂ) (s : I) :
    (segPath p q s).im = p.im + (s : ℝ) * (q.im - p.im) := by
  change (p + ((s : ℝ) : ℂ) * (q - p)).im = _
  simp

theorem injective_segPath {p q : ℂ} (hpq : p ≠ q) : Injective (segPath p q) := by
  intro s₁ s₂ h
  have hsub : (((s₁ : ℝ) : ℂ) - ((s₂ : ℝ) : ℂ)) * (q - p) = 0 := by
    change p + ((s₁ : ℝ) : ℂ) * (q - p) = p + ((s₂ : ℝ) : ℂ) * (q - p) at h
    linear_combination h
  rcases mul_eq_zero.mp hsub with h0 | hqp
  · exact Subtype.ext (Complex.ofReal_injective (sub_eq_zero.mp h0))
  · exact absurd (sub_eq_zero.mp hqp).symm hpq

private lemma segPath_bounds {p q : ℂ} (s : I) :
    (0 : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 1 ∧
      (segPath p q s).re = p.re + (s : ℝ) * (q.re - p.re) ∧
      (segPath p q s).im = p.im + (s : ℝ) * (q.im - p.im) :=
  ⟨unitInterval.nonneg s, unitInterval.le_one s, segPath_re p q s, segPath_im p q s⟩

private lemma range_segPath_vert_up {x y₁ y₂ : ℝ} (hy : y₁ < y₂) :
    range (segPath ((x : ℂ) + (y₁ : ℂ) * Complex.I) ((x : ℂ) + (y₂ : ℂ) * Complex.I)) =
      {z : ℂ | z.re = x ∧ y₁ ≤ z.im ∧ z.im ≤ y₂} := by
  let p : ℂ := (x : ℂ) + (y₁ : ℂ) * Complex.I
  let q : ℂ := (x : ℂ) + (y₂ : ℂ) * Complex.I
  have hpr : p.re = x := by simp [p]
  have hpi : p.im = y₁ := by simp [p]
  have hqr : q.re = x := by simp [q]
  have hqi : q.im = y₂ := by simp [q]
  ext z
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨hs0, hs1, hre, him⟩ := segPath_bounds (p := p) (q := q) s
    rw [hpr, hqr] at hre; rw [hpi, hqi] at him
    exact ⟨by linarith, by nlinarith, by nlinarith⟩
  · rintro ⟨hre, hy1, hy2⟩
    have hpos : 0 < y₂ - y₁ := by linarith
    let s : I := ⟨(z.im - y₁) / (y₂ - y₁), div_nonneg (by linarith) hpos.le,
      (div_le_one hpos).mpr (by linarith)⟩
    refine ⟨s, Complex.ext ?_ ?_⟩
    · rw [segPath_re, hpr, hqr]; linarith
    · rw [segPath_im, hpi, hqi]
      change y₁ + (z.im - y₁) / (y₂ - y₁) * (y₂ - y₁) = z.im
      rw [div_mul_cancel₀ _ hpos.ne']; ring

private lemma range_segPath_vert_down {x y₁ y₂ : ℝ} (hy : y₂ < y₁) :
    range (segPath ((x : ℂ) + (y₁ : ℂ) * Complex.I) ((x : ℂ) + (y₂ : ℂ) * Complex.I)) =
      {z : ℂ | z.re = x ∧ y₂ ≤ z.im ∧ z.im ≤ y₁} := by
  let p : ℂ := (x : ℂ) + (y₁ : ℂ) * Complex.I
  let q : ℂ := (x : ℂ) + (y₂ : ℂ) * Complex.I
  have hpr : p.re = x := by simp [p]
  have hpi : p.im = y₁ := by simp [p]
  have hqr : q.re = x := by simp [q]
  have hqi : q.im = y₂ := by simp [q]
  ext z
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨hs0, hs1, hre, him⟩ := segPath_bounds (p := p) (q := q) s
    rw [hpr, hqr] at hre; rw [hpi, hqi] at him
    exact ⟨by linarith, by nlinarith, by nlinarith⟩
  · rintro ⟨hre, hy2, hy1⟩
    have hpos : 0 < y₁ - y₂ := by linarith
    let s : I := ⟨(y₁ - z.im) / (y₁ - y₂), div_nonneg (by linarith) hpos.le,
      (div_le_one hpos).mpr (by linarith)⟩
    refine ⟨s, Complex.ext ?_ ?_⟩
    · rw [segPath_re, hpr, hqr]; linarith
    · rw [segPath_im, hpi, hqi]
      change y₁ + (y₁ - z.im) / (y₁ - y₂) * (y₂ - y₁) = z.im
      have hmul : (y₁ - z.im) / (y₁ - y₂) * (y₂ - y₁) =
          -((y₁ - z.im) / (y₁ - y₂) * (y₁ - y₂)) := by ring
      rw [hmul, div_mul_cancel₀ _ hpos.ne']; ring

private lemma range_segPath_horiz {x₁ x₂ y : ℝ} (hx : x₁ < x₂) :
    range (segPath ((x₁ : ℂ) + (y : ℂ) * Complex.I) ((x₂ : ℂ) + (y : ℂ) * Complex.I)) =
      {z : ℂ | x₁ ≤ z.re ∧ z.re ≤ x₂ ∧ z.im = y} := by
  let p : ℂ := (x₁ : ℂ) + (y : ℂ) * Complex.I
  let q : ℂ := (x₂ : ℂ) + (y : ℂ) * Complex.I
  have hpr : p.re = x₁ := by simp [p]
  have hpi : p.im = y := by simp [p]
  have hqr : q.re = x₂ := by simp [q]
  have hqi : q.im = y := by simp [q]
  ext z
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨hs0, hs1, hre, him⟩ := segPath_bounds (p := p) (q := q) s
    rw [hpr, hqr] at hre; rw [hpi, hqi] at him
    exact ⟨by nlinarith, by nlinarith, by linarith⟩
  · rintro ⟨hx1, hx2, him⟩
    have hpos : 0 < x₂ - x₁ := by linarith
    let s : I := ⟨(z.re - x₁) / (x₂ - x₁), div_nonneg (by linarith) hpos.le,
      (div_le_one hpos).mpr (by linarith)⟩
    refine ⟨s, Complex.ext ?_ ?_⟩
    · rw [segPath_re, hpr, hqr]
      change x₁ + (z.re - x₁) / (x₂ - x₁) * (x₂ - x₁) = z.re
      rw [div_mul_cancel₀ _ hpos.ne']; ring
    · rw [segPath_im, hpi, hqi]; linarith

private lemma injective_path_trans {p q r : ℂ} {α : Path p q} {β : Path q r}
    (hα : Injective α) (hβ : Injective β) (hinter : range α ∩ range β = {q}) :
    Injective (α.trans β) := by
  intro t₁ t₂ h
  simp only [Path.trans_apply] at h
  split_ifs at h with h1 h2 h2
  · have heq := congrArg Subtype.val (hα h)
    exact Subtype.ext (by linarith)
  · let s₂ : I := ⟨2 * (t₂ : ℝ) - 1, by linarith [not_le.mp h2],
      by linarith [unitInterval.le_one t₂]⟩
    have hmem : β s₂ ∈ range α ∩ range β := ⟨⟨_, h⟩, ⟨s₂, rfl⟩⟩
    rw [hinter, mem_singleton_iff] at hmem
    have h0 : β s₂ = β 0 := by rw [hmem, β.source]
    have heq : (s₂ : ℝ) = 0 := congrArg Subtype.val (hβ h0)
    change 2 * (t₂ : ℝ) - 1 = 0 at heq
    exact absurd (by linarith : (t₂ : ℝ) ≤ 1 / 2) h2
  · let s₁ : I := ⟨2 * (t₁ : ℝ) - 1, by linarith [not_le.mp h1],
      by linarith [unitInterval.le_one t₁]⟩
    have hmem : β s₁ ∈ range α ∩ range β := ⟨⟨_, h.symm⟩, ⟨s₁, rfl⟩⟩
    rw [hinter, mem_singleton_iff] at hmem
    have h0 : β s₁ = β 0 := by rw [hmem, β.source]
    have heq : (s₁ : ℝ) = 0 := congrArg Subtype.val (hβ h0)
    change 2 * (t₁ : ℝ) - 1 = 0 at heq
    exact absurd (by linarith : (t₁ : ℝ) ≤ 1 / 2) h1
  · have heq := congrArg Subtype.val (hβ h)
    exact Subtype.ext (by linarith)

private lemma range_path_trans {p q r : ℂ} (α : Path p q) (β : Path q r) :
    range (α.trans β) = range α ∪ range β := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    simp only [Path.trans_apply]
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · have hs0 := unitInterval.nonneg s
      have hs1 := unitInterval.le_one s
      let t : I := ⟨(s : ℝ) / 2, by linarith, by linarith⟩
      refine ⟨t, ?_⟩
      rw [Path.trans_apply]
      have hle : (t : ℝ) ≤ 1 / 2 := by change (s : ℝ) / 2 ≤ 1 / 2; linarith
      simp only [hle, ↓reduceDIte]
      congr 1; apply Subtype.ext; change 2 * ((s : ℝ) / 2) = (s : ℝ); ring
    · have hs0 := unitInterval.nonneg s
      have hs1 := unitInterval.le_one s
      by_cases h0 : (s : ℝ) = 0
      · have hs : s = 0 := Subtype.ext h0
        subst hs
        let t : I := ⟨1 / 2, by norm_num, by norm_num⟩
        refine ⟨t, ?_⟩
        rw [Path.trans_apply]
        have hle : (t : ℝ) ≤ 1 / 2 := le_rfl
        simp only [hle, ↓reduceDIte]
        have h1 : (⟨2 * (t : ℝ),
            ⟨by linarith [unitInterval.nonneg t], by change 2 * (1 / 2 : ℝ) ≤ 1; norm_num⟩⟩ : I) =
              1 :=
          Subtype.ext (by change 2 * (1 / 2 : ℝ) = 1; norm_num)
        rw [h1, α.target, β.source]
      · let t : I := ⟨((s : ℝ) + 1) / 2, by linarith, by linarith⟩
        refine ⟨t, ?_⟩
        rw [Path.trans_apply]
        have hgt : ¬ (t : ℝ) ≤ 1 / 2 := by
          change ¬ ((s : ℝ) + 1) / 2 ≤ 1 / 2
          have hpos : (0 : ℝ) < (s : ℝ) := lt_of_le_of_ne hs0 (Ne.symm h0)
          linarith
        simp only [hgt, ↓reduceDIte]
        congr 1; apply Subtype.ext; change 2 * (((s : ℝ) + 1) / 2) - 1 = (s : ℝ); ring

/-- Horizontal boundary decomposition of `[a, b] × [c, d]` split at `a + y*I` and `b + y*I`. -/
theorem exists_rect_horiz_boundary {a b c y d : ℝ} (hab : a < b) (hcy : c < y) (hyd : y < d) :
    ∃ α₁ α₂ : Path ((a : ℂ) + (y : ℂ) * Complex.I) ((b : ℂ) + (y : ℂ) * Complex.I),
      Injective α₁ ∧ Injective α₂ ∧
      range α₁ ∩ range α₂ =
        {(a : ℂ) + (y : ℂ) * Complex.I, (b : ℂ) + (y : ℂ) * Complex.I} ∧
      range α₁ ∪ range α₂ = rectSet a b c d \ rectOpen a b c d ∧
      TauCeti.filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂) = rectOpen a b c d := by
  let p : ℂ := (a : ℂ) + (y : ℂ) * Complex.I
  let q : ℂ := (b : ℂ) + (y : ℂ) * Complex.I
  let tl : ℂ := (a : ℂ) + (d : ℂ) * Complex.I
  let tr : ℂ := (b : ℂ) + (d : ℂ) * Complex.I
  let bl : ℂ := (a : ℂ) + (c : ℂ) * Complex.I
  let br : ℂ := (b : ℂ) + (c : ℂ) * Complex.I
  have hpr : p.re = a := by simp [p]
  have hpi : p.im = y := by simp [p]
  have hqr : q.re = b := by simp [q]
  have hqi : q.im = y := by simp [q]
  have htlr : tl.re = a := by simp [tl]
  have htli : tl.im = d := by simp [tl]
  have htrr : tr.re = b := by simp [tr]
  have htri : tr.im = d := by simp [tr]
  have hblr : bl.re = a := by simp [bl]
  have hbli : bl.im = c := by simp [bl]
  have hbrr : br.re = b := by simp [br]
  have hbri : br.im = c := by simp [br]
  let u₁ : Path p tl := segPath p tl
  let u₂ : Path tl tr := segPath tl tr
  let u₃ : Path tr q := segPath tr q
  let l₁ : Path p bl := segPath p bl
  let l₂ : Path bl br := segPath bl br
  let l₃ : Path br q := segPath br q
  have hu₁_r : range u₁ = {z : ℂ | z.re = a ∧ y ≤ z.im ∧ z.im ≤ d} := range_segPath_vert_up hyd
  have hu₂_r : range u₂ = {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ z.im = d} := range_segPath_horiz hab
  have hu₃_r : range u₃ = {z : ℂ | z.re = b ∧ y ≤ z.im ∧ z.im ≤ d} := range_segPath_vert_down hyd
  have hl₁_r : range l₁ = {z : ℂ | z.re = a ∧ c ≤ z.im ∧ z.im ≤ y} := range_segPath_vert_down hcy
  have hl₂_r : range l₂ = {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ z.im = c} := range_segPath_horiz hab
  have hl₃_r : range l₃ = {z : ℂ | z.re = b ∧ c ≤ z.im ∧ z.im ≤ y} := range_segPath_vert_up hcy
  have hu₁_inj : Injective u₁ := injective_segPath fun h => by linarith [congrArg Complex.im h]
  have hu₂_inj : Injective u₂ := injective_segPath fun h => by linarith [congrArg Complex.re h]
  have hu₃_inj : Injective u₃ := injective_segPath fun h => by linarith [congrArg Complex.im h]
  have hl₁_inj : Injective l₁ := injective_segPath fun h => by linarith [congrArg Complex.im h]
  have hl₂_inj : Injective l₂ := injective_segPath fun h => by linarith [congrArg Complex.re h]
  have hl₃_inj : Injective l₃ := injective_segPath fun h => by linarith [congrArg Complex.im h]
  let α₁ : Path p q := (u₁.trans u₂).trans u₃
  let α₂ : Path p q := (l₁.trans l₂).trans l₃
  have hα₁_inj : Injective α₁ := by
    have hu12_inter : range u₁ ∩ range u₂ = {tl} := by
      rw [hu₁_r, hu₂_r]; ext z
      simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨⟨h1, -, -⟩, ⟨-, -, h2⟩⟩; exact Complex.ext (by linarith) (by linarith)
      · rintro rfl; exact ⟨⟨htlr, by linarith, by linarith⟩, ⟨by linarith, by linarith, htli⟩⟩
    have hu12_inj : Injective (u₁.trans u₂) := injective_path_trans hu₁_inj hu₂_inj hu12_inter
    have hu123_inter : range (u₁.trans u₂) ∩ range u₃ = {tr} := by
      rw [range_path_trans, hu₁_r, hu₂_r, hu₃_r]; ext z
      simp only [mem_inter_iff, mem_union, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨⟨hre, -, -⟩ | ⟨-, -, him⟩, ⟨hre', -, -⟩⟩
        · linarith
        · exact Complex.ext (by linarith) (by linarith)
      · rintro rfl
        exact ⟨Or.inr ⟨by linarith, by linarith, htri⟩, ⟨htrr, by linarith, by linarith⟩⟩
    exact injective_path_trans hu12_inj hu₃_inj hu123_inter
  have hα₂_inj : Injective α₂ := by
    have hl12_inter : range l₁ ∩ range l₂ = {bl} := by
      rw [hl₁_r, hl₂_r]; ext z
      simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨⟨h1, -, -⟩, ⟨-, -, h2⟩⟩; exact Complex.ext (by linarith) (by linarith)
      · rintro rfl; exact ⟨⟨hblr, by linarith, by linarith⟩, ⟨by linarith, by linarith, hbli⟩⟩
    have hl12_inj : Injective (l₁.trans l₂) := injective_path_trans hl₁_inj hl₂_inj hl12_inter
    have hl123_inter : range (l₁.trans l₂) ∩ range l₃ = {br} := by
      rw [range_path_trans, hl₁_r, hl₂_r, hl₃_r]; ext z
      simp only [mem_inter_iff, mem_union, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨⟨hre, -, -⟩ | ⟨-, -, him⟩, ⟨hre', -, -⟩⟩
        · linarith
        · exact Complex.ext (by linarith) (by linarith)
      · rintro rfl
        exact ⟨Or.inr ⟨by linarith, by linarith, hbri⟩, ⟨hbrr, by linarith, by linarith⟩⟩
    exact injective_path_trans hl12_inj hl₃_inj hl123_inter
  have hα₁_r : range α₁ =
      ({z : ℂ | z.re = a ∧ y ≤ z.im ∧ z.im ≤ d} ∪ {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ z.im = d}) ∪
      {z : ℂ | z.re = b ∧ y ≤ z.im ∧ z.im ≤ d} := by
    simp only [α₁, range_path_trans, hu₁_r, hu₂_r, hu₃_r]
  have hα₂_r : range α₂ =
      ({z : ℂ | z.re = a ∧ c ≤ z.im ∧ z.im ≤ y} ∪ {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ z.im = c}) ∪
      {z : ℂ | z.re = b ∧ c ≤ z.im ∧ z.im ≤ y} := by
    simp only [α₂, range_path_trans, hl₁_r, hl₂_r, hl₃_r]
  have hinter : range α₁ ∩ range α₂ = {p, q} := by
    rw [hα₁_r, hα₂_r]; ext z
    simp only [mem_inter_iff, mem_union, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have hge : y ≤ z.im := by rcases h1 with (⟨-, hy1, -⟩ | ⟨-, -, hd⟩) | ⟨-, hy1, -⟩ <;> linarith
      have hle : z.im ≤ y := by rcases h2 with (⟨-, -, hy1⟩ | ⟨-, -, hc⟩) | ⟨-, -, hy1⟩ <;> linarith
      rcases h1 with (⟨ha, -, -⟩ | ⟨-, -, hd⟩) | ⟨hb, -, -⟩
      · exact Or.inl (Complex.ext (by linarith) (by linarith))
      · linarith
      · exact Or.inr (Complex.ext (by linarith) (by linarith))
    · rintro (rfl | rfl)
      · exact ⟨Or.inl (Or.inl ⟨hpr, by linarith, by linarith⟩),
          Or.inl (Or.inl ⟨hpr, by linarith, by linarith⟩)⟩
      · exact ⟨Or.inr ⟨hqr, by linarith, by linarith⟩, Or.inr ⟨hqr, by linarith, by linarith⟩⟩
  have hunion : range α₁ ∪ range α₂ = rectSet a b c d \ rectOpen a b c d := by
    rw [hα₁_r, hα₂_r]; ext z
    simp only [mem_union, mem_sdiff, rectSet, rectOpen, mem_ofPred_eq, not_and, not_lt]
    constructor
    · rintro (((⟨ha, hy1, hy2⟩ | ⟨hx1, hx2, hd⟩) | ⟨hb, hy1, hy2⟩) |
        ((⟨ha, hc1, hy2⟩ | ⟨hx1, hx2, hc⟩) | ⟨hb, hc1, hy2⟩))
      · exact ⟨⟨ha.ge, ha.le.trans hab.le, hcy.le.trans hy1, hy2⟩, fun h => by linarith⟩
      · exact ⟨⟨hx1, hx2, (lt_trans hcy hyd).le.trans hd.ge, hd.le⟩, fun _ _ _ => hd.ge⟩
      · exact ⟨⟨hab.le.trans hb.ge, hb.le, hcy.le.trans hy1, hy2⟩, fun _ h => by linarith⟩
      · exact ⟨⟨ha.ge, ha.le.trans hab.le, hc1, hy2.trans hyd.le⟩, fun h => by linarith⟩
      · exact ⟨⟨hx1, hx2, hc.ge, hc.le.trans (lt_trans hcy hyd).le⟩, fun _ _ h => by linarith⟩
      · exact ⟨⟨hab.le.trans hb.ge, hb.le, hc1, hy2.trans hyd.le⟩, fun _ h => by linarith⟩
    · rintro ⟨⟨hx1, hx2, hy1, hy2⟩, hnot⟩
      by_cases ha : z.re = a
      · by_cases hy' : y ≤ z.im
        · exact Or.inl (Or.inl (Or.inl ⟨ha, hy', hy2⟩))
        · exact Or.inr (Or.inl (Or.inl ⟨ha, hy1, le_of_not_ge hy'⟩))
      · by_cases hb : z.re = b
        · by_cases hy' : y ≤ z.im
          · exact Or.inl (Or.inr ⟨hb, hy', hy2⟩)
          · exact Or.inr (Or.inr ⟨hb, hy1, le_of_not_ge hy'⟩)
        · have hx1' : a < z.re := lt_of_le_of_ne hx1 (Ne.symm ha)
          have hx2' : z.re < b := lt_of_le_of_ne hx2 hb
          by_cases hc : z.im = c
          · exact Or.inr (Or.inl (Or.inr ⟨hx1, hx2, hc⟩))
          · have hy1' : c < z.im := lt_of_le_of_ne hy1 (Ne.symm hc)
            have hd : z.im = d := le_antisymm hy2 (hnot hx1' hx2' hy1')
            exact Or.inl (Or.inl (Or.inr ⟨hx1, hx2, hd⟩))
  have hfilled : TauCeti.filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂) =
      rectOpen a b c d := by
    set C := range α₁ ∪ range α₂
    have hJC : TauCeti.IsJordanCurve C :=
      TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair hα₁_inj hα₂_inj hinter
    have hC_sub : C ⊆ rectSet a b c d := hunion ▸ sdiff_subset
    have hF_sub : TauCeti.filledHull C ⊆ rectSet a b c d := fun z hz =>
      ⟨filledHull_subset_ge_re (fun w hw => (hC_sub hw).1) z hz,
       filledHull_subset_le_re (fun w hw => (hC_sub hw).2.1) z hz,
       filledHull_subset_ge_im (fun w hw => (hC_sub hw).2.2.1) z hz,
       filledHull_subset_le_im (fun w hw => (hC_sub hw).2.2.2) z hz⟩
    have hsub₁ : TauCeti.filledHull C \ C ⊆ rectOpen a b c d := by
      intro z ⟨hzF, hzC⟩
      have hzs : z ∈ rectSet a b c d := hF_sub hzF
      by_contra hnot
      exact hzC (hunion.symm ▸ ⟨hzs, hnot⟩)
    have hsub₂ : rectOpen a b c d ⊆ TauCeti.filledHull C \ C := by
      have hconn : IsConnected (rectOpen a b c d) := isConnected_rectOpen hab (lt_trans hcy hyd)
      have hdisj : Disjoint (rectOpen a b c d) C := by
        rw [hunion, disjoint_left]
        exact fun z hz h => h.2 hz
      rcases hJC.subset_jordanInside_or_jordanOutside hconn.isPreconnected hdisj with hin | hout
      · exact fun z hz => TauCeti.mem_jordanInside_iff.mp (hin hz)
      · obtain ⟨w, hw⟩ := hJC.nonempty_filledHull_sdiff
        have hw_in : w ∈ TauCeti.jordanInside C := TauCeti.mem_jordanInside_iff.mpr hw
        have hw_out : w ∈ TauCeti.jordanOutside C := hout (hsub₁ hw)
        exact absurd hw_out (disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside C) hw_in)
    exact Subset.antisymm hsub₁ hsub₂
  exact ⟨α₁, α₂, hα₁_inj, hα₂_inj, hinter, hunion, hfilled⟩

/-- Vertical boundary decomposition of `[a, b] × [c, d]` split at `x + c*I` and `x + d*I`. -/
theorem exists_rect_vert_boundary {a x b c d : ℝ} (hax : a < x) (hxb : x < b) (hcd : c < d) :
    ∃ α₁ α₂ : Path ((x : ℂ) + (c : ℂ) * Complex.I) ((x : ℂ) + (d : ℂ) * Complex.I),
      Injective α₁ ∧ Injective α₂ ∧
      range α₁ ∩ range α₂ =
        {(x : ℂ) + (c : ℂ) * Complex.I, (x : ℂ) + (d : ℂ) * Complex.I} ∧
      range α₁ ∪ range α₂ = rectSet a b c d \ rectOpen a b c d ∧
      TauCeti.filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂) = rectOpen a b c d := by
  let R : ℂ ≃ₜ ℂ :=
    { toFun := fun z => z * Complex.I
      invFun := fun z => z * (-Complex.I)
      left_inv := fun z => by simp [mul_assoc]
      right_inv := fun z => by simp [mul_assoc]
      continuous_toFun := continuous_id.mul continuous_const
      continuous_invFun := continuous_id.mul continuous_const }
  have hR_re : ∀ z : ℂ, (R z).re = -z.im := fun z => by change (z * Complex.I).re = -z.im; simp
  have hR_im : ∀ z : ℂ, (R z).im = z.re := fun z => by change (z * Complex.I).im = z.re; simp
  have hRs_re : ∀ z : ℂ, (R.symm z).re = z.im := fun z => by
    change (z * (-Complex.I)).re = z.im; simp
  have hRs_im : ∀ z : ℂ, (R.symm z).im = -z.re := fun z => by
    change (z * (-Complex.I)).im = -z.re; simp
  obtain ⟨β₁, β₂, hβ₁_inj, hβ₂_inj, hβ_inter, hβ_union, hβ_filled⟩ :=
    exists_rect_horiz_boundary hcd (by linarith : -b < -x) (by linarith : -x < -a)
  have hRp : R ((c : ℂ) + ((-x : ℝ) : ℂ) * Complex.I) = (x : ℂ) + (c : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [hR_re]; simp
    · rw [hR_im]; simp
  have hRq : R ((d : ℂ) + ((-x : ℝ) : ℂ) * Complex.I) = (x : ℂ) + (d : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [hR_re]; simp
    · rw [hR_im]; simp
  let α₁ : Path ((x : ℂ) + (c : ℂ) * Complex.I) ((x : ℂ) + (d : ℂ) * Complex.I) :=
    (β₁.map R.continuous).cast hRp.symm hRq.symm
  let α₂ : Path ((x : ℂ) + (c : ℂ) * Complex.I) ((x : ℂ) + (d : ℂ) * Complex.I) :=
    (β₂.map R.continuous).cast hRp.symm hRq.symm
  have hα₁_r : range α₁ = R '' range β₁ := by
    ext z; simp [α₁, Path.cast_coe, Path.map_coe, range_comp]
  have hα₂_r : range α₂ = R '' range β₂ := by
    ext z; simp [α₂, Path.cast_coe, Path.map_coe, range_comp]
  have hR_rectSet : R '' rectSet c d (-b) (-a) = rectSet a b c d := by
    ext z
    constructor
    · rintro ⟨w, ⟨hw1, hw2, hw3, hw4⟩, rfl⟩
      exact ⟨by rw [hR_re]; linarith, by rw [hR_re]; linarith,
        by rw [hR_im]; exact hw1, by rw [hR_im]; exact hw2⟩
    · rintro ⟨hz1, hz2, hz3, hz4⟩
      refine ⟨R.symm z, ?_, R.apply_symm_apply z⟩
      exact ⟨by rw [hRs_re]; exact hz3, by rw [hRs_re]; exact hz4,
        by rw [hRs_im]; linarith, by rw [hRs_im]; linarith⟩
  have hR_rectOpen : R '' rectOpen c d (-b) (-a) = rectOpen a b c d := by
    ext z
    constructor
    · rintro ⟨w, ⟨hw1, hw2, hw3, hw4⟩, rfl⟩
      exact ⟨by rw [hR_re]; linarith, by rw [hR_re]; linarith,
        by rw [hR_im]; exact hw1, by rw [hR_im]; exact hw2⟩
    · rintro ⟨hz1, hz2, hz3, hz4⟩
      refine ⟨R.symm z, ?_, R.apply_symm_apply z⟩
      exact ⟨by rw [hRs_re]; exact hz3, by rw [hRs_re]; exact hz4,
        by rw [hRs_im]; linarith, by rw [hRs_im]; linarith⟩
  refine ⟨α₁, α₂, fun s₁ s₂ h => hβ₁_inj (R.injective h), fun s₁ s₂ h => hβ₂_inj (R.injective h),
    ?_, ?_, ?_⟩
  · rw [hα₁_r, hα₂_r, ← image_inter R.injective, hβ_inter, image_pair, hRp, hRq]
  · rw [hα₁_r, hα₂_r, ← image_union, hβ_union, image_sdiff R.injective, hR_rectSet, hR_rectOpen]
  · rw [hα₁_r, hα₂_r, ← image_union, ← TauCeti.image_filledHull_homeomorph,
      ← image_sdiff R.injective, hβ_filled, hR_rectOpen]

/-- Any injective path `γ` between `p` and `q` whose open interior lies in the Jordan interior of
`range α₁ ∪ range α₂` forms a theta triad with `α₁` and `α₂`. -/
theorem isThetaTriad_of_crosscut {p q : ℂ} {α₁ α₂ γ : Path p q}
    (hα₁ : Injective α₁) (hα₂ : Injective α₂) (hγ : Injective γ)
    (hinter : range α₁ ∩ range α₂ = {p, q})
    (hcross : γ '' Ioo (0 : I) 1 ⊆
      TauCeti.filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂)) :
    TauCeti.IsThetaTriad α₁ γ α₂ := by
  refine TauCeti.isThetaTriad_iff.mpr ⟨hα₁, hγ, hα₂, ?_, ?_, hinter⟩
  · refine Subset.antisymm ?_ ?_
    · rintro z ⟨hz₁, ⟨s, rfl⟩⟩
      by_cases h0 : s = 0
      · subst h0; exact Or.inl γ.source
      · by_cases h1 : s = 1
        · subst h1; exact Or.inr γ.target
        · have hoo : s ∈ Ioo (0 : I) 1 :=
            ⟨lt_of_le_of_ne (unitInterval.nonneg s) (Ne.symm h0),
             lt_of_le_of_ne (unitInterval.le_one s) h1⟩
          exact absurd (Or.inl hz₁) (hcross ⟨s, hoo, rfl⟩).2
    · rintro z (rfl | rfl)
      · exact ⟨α₁.source_mem_range, γ.source_mem_range⟩
      · exact ⟨α₁.target_mem_range, γ.target_mem_range⟩
  · refine Subset.antisymm ?_ ?_
    · rintro z ⟨⟨s, rfl⟩, hz₂⟩
      by_cases h0 : s = 0
      · subst h0; exact Or.inl γ.source
      · by_cases h1 : s = 1
        · subst h1; exact Or.inr γ.target
        · have hoo : s ∈ Ioo (0 : I) 1 :=
            ⟨lt_of_le_of_ne (unitInterval.nonneg s) (Ne.symm h0),
             lt_of_le_of_ne (unitInterval.le_one s) h1⟩
          exact absurd (Or.inr hz₂) (hcross ⟨s, hoo, rfl⟩).2
    · rintro z (rfl | rfl)
      · exact ⟨γ.source_mem_range, α₂.source_mem_range⟩
      · exact ⟨γ.target_mem_range, α₂.target_mem_range⟩

/-! ### 2. Uncountable Transverse Level Choice and Analytic Crossings -/

theorem exists_notMem_of_countable {B : Set ℝ} (hB : B.Countable) : ∃ x : ℝ, x ∉ B := by
  by_contra hall
  push Not at hall
  exact Cardinal.not_countable_real (hB.mono fun x _ => hall x)

theorem exists_Ioo_notMem_of_countable {B : Set ℝ} (hB : B.Countable) :
    ∃ x ∈ Ioo (0 : ℝ) 1, x ∉ B := by
  by_contra hall
  push Not at hall
  have hIoo : (Ioo (0 : ℝ) 1).Countable := hB.mono fun x hx => hall x hx
  have hcov : (univ : Set ℝ) ⊆
      (⋃ n : ℤ, (fun x : ℝ => x + (n : ℝ)) '' Ioo (0 : ℝ) 1) ∪ range ((↑) : ℤ → ℝ) := by
    intro x _
    let n : ℤ := ⌊x⌋
    by_cases hxn : x = (n : ℝ)
    · exact Or.inr ⟨n, hxn.symm⟩
    · refine Or.inl (mem_iUnion.mpr ⟨n, x - (n : ℝ), ?_, sub_add_cancel x (n : ℝ)⟩)
      exact ⟨lt_of_le_of_ne (by linarith [Int.floor_le x]) (fun h => hxn (by linarith)),
        by linarith [Int.lt_floor_add_one x]⟩
  have hcount : ((⋃ n : ℤ, (fun x : ℝ => x + (n : ℝ)) '' Ioo (0 : ℝ) 1) ∪
      range ((↑) : ℤ → ℝ)).Countable :=
    (Set.countable_iUnion fun n : ℤ => hIoo.image _).union (Set.countable_range _)
  exact Cardinal.not_countable_real (hcount.mono hcov)

theorem countable_sub_int_image {S : Set ℝ} (hS : S.Countable) :
    ({y : ℝ | ∃ v ∈ S, ∃ k : ℤ, y = v - (k : ℝ)}).Countable := by
  have heq : {y : ℝ | ∃ v ∈ S, ∃ k : ℤ, y = v - (k : ℝ)} =
      ⋃ k : ℤ, (fun v : ℝ => v - (k : ℝ)) '' S := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, mem_image]
    constructor
    · rintro ⟨v, hv, k, rfl⟩; exact ⟨k, v, hv, rfl⟩
    · rintro ⟨k, v, hv, rfl⟩; exact ⟨v, hv, k, rfl⟩
  rw [heq]
  exact Set.countable_iUnion fun k : ℤ => hS.image _

theorem hasLocalStrictCrossing_comp_sub_add {f : ℝ → ℝ} {t₀ c a b : ℝ}
    (h : HasLocalStrictCrossing f t₀ c) :
    HasLocalStrictCrossing (fun s : ℝ => f (s - a) + b) (t₀ + a) (c + b) := by
  obtain ⟨hf0, δ, hδ, hcases⟩ := h
  refine ⟨by simp [hf0], δ, hδ, ?_⟩
  rcases hcases with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · left
    exact ⟨fun t ht => by linarith [hl (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩],
      fun t ht => by linarith [hr (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩]⟩
  · right
    exact ⟨fun t ht => by linarith [hl (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩],
      fun t ht => by linarith [hr (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩]⟩

theorem hasLocalStrictCrossing_of_analytic_affine {f g : ℝ → ℝ} {u₀ c α β : ℝ}
    (hα : α ≠ 0) (hs₀ : α * u₀ + β ∈ Ioo (0 : ℝ) 1)
    (hg : AnalyticOnNhd ℝ g (Ioo (0 : ℝ) 1))
    (hcrit : c ∉ {y : ℝ | ∃ s ∈ Ioo (0 : ℝ) 1, g s = y ∧ deriv g s = 0})
    (heq : f =ᶠ[𝓝 u₀] fun u : ℝ => g (α * u + β)) (hval : f u₀ = c) :
    HasLocalStrictCrossing f u₀ c := by
  have hg_val : g (α * u₀ + β) = c := by rw [← heq.eq_of_nhds, hval]
  have hd_ne : deriv g (α * u₀ + β) ≠ 0 := fun h0 => hcrit ⟨α * u₀ + β, hs₀, hg_val, h0⟩
  have hgd : HasDerivAt g (deriv g (α * u₀ + β)) (α * u₀ + β) :=
    (hg (α * u₀ + β) hs₀).differentiableAt.hasDerivAt
  have hlin : HasDerivAt (fun u : ℝ => α * u + β) α u₀ := by
    simpa using (HasDerivAt.const_mul α (hasDerivAt_id u₀)).add_const β
  have hcomp : HasDerivAt (fun u : ℝ => g (α * u + β)) (deriv g (α * u₀ + β) * α) u₀ :=
    hgd.comp u₀ hlin
  have hfd : HasDerivAt f (deriv g (α * u₀ + β) * α) u₀ := hcomp.congr_of_eventuallyEq heq
  exact hasLocalStrictCrossing_of_hasDerivAt hval hfd (mul_ne_zero hd_ne hα)

/-! ### 3. Periodic Carathéodory Curve Smoothing -/

private lemma smooth_horiz_rect {H : ℂ ≃ₜ ℂ} (hH : IsZ2Equiv H) {a b ε : ℝ}
    (hab : a < b) (hw : b - a ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ (Ψ : TauCeti.AmbientIsotopy ℂ) (g : ℂ → ℂ),
      IsZ2EquivIsotopy Ψ ∧
      DifferentiableOn ℂ g (ball 0 1) ∧
      (∀ s : I, Ψ.finalHomeomorph (H ((a + (s : ℝ) * (b - a) : ℝ) : ℂ)) =
        g (((2 * (s : ℝ) - 1 : ℝ) : ℂ))) ∧
      (∀ (t : I) (z : ℂ), (∀ m n : ℤ, z - latticeVec m n ∉ rectOpen a b (-ε) ε) →
        Ψ.toContinuousMap (t, H z) = H z) ∧
      (∀ (t : I) (z : ℂ), z ∈ rectOpen a b (-ε) ε →
        Ψ.toContinuousMap (t, H z) ∈ H '' rectOpen a b (-ε) ε) := by
  obtain ⟨α₁₀, α₂₀, hα₁₀_inj, hα₂₀_inj, hα₀_inter, -, hα₀_filled⟩ :=
    exists_rect_horiz_boundary hab (by linarith : -ε < 0) hε0
  let p₀ : ℂ := (a : ℂ) + ((0 : ℝ) : ℂ) * Complex.I
  let q₀ : ℂ := (b : ℂ) + ((0 : ℝ) : ℂ) * Complex.I
  let α₁ : Path (H p₀) (H q₀) := α₁₀.map H.continuous
  let α₂ : Path (H p₀) (H q₀) := α₂₀.map H.continuous
  have hα₁_r : range α₁ = H '' range α₁₀ := by
    ext z; simp [α₁, Path.map_coe, range_comp]
  have hα₂_r : range α₂ = H '' range α₂₀ := by
    ext z; simp [α₂, Path.map_coe, range_comp]
  have hα₁_inj : Injective α₁ := fun s₁ s₂ h => hα₁₀_inj (H.injective h)
  have hα₂_inj : Injective α₂ := fun s₁ s₂ h => hα₂₀_inj (H.injective h)
  have hinter : range α₁ ∩ range α₂ = {H p₀, H q₀} := by
    rw [hα₁_r, hα₂_r, ← image_inter H.injective, hα₀_inter, image_pair]
  have hdom : TauCeti.filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂) =
      H '' rectOpen a b (-ε) ε := by
    rw [hα₁_r, hα₂_r, ← image_union, ← TauCeti.image_filledHull_homeomorph,
      ← image_sdiff H.injective, hα₀_filled]
  let γ₁₀ : Path p₀ q₀ := segPath p₀ q₀
  let γ₁ : Path (H p₀) (H q₀) := γ₁₀.map H.continuous
  have hpq : p₀ ≠ q₀ := fun h => by
    have := congrArg Complex.re h; simp [p₀, q₀] at this; linarith
  have hγ₁_inj : Injective γ₁ := fun s₁ s₂ h => injective_segPath hpq (H.injective h)
  have hγ₁_cross : γ₁ '' Ioo (0 : I) 1 ⊆
      TauCeti.filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂) := by
    rw [hdom]
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨γ₁₀ s, ?_, rfl⟩
    have hs0 : (0 : ℝ) < (s : ℝ) := hs.1
    have hs1 : (s : ℝ) < 1 := hs.2
    have hre : (γ₁₀ s).re = a + (s : ℝ) * (b - a) := by
      rw [segPath_re]; simp [p₀, q₀]
    have him : (γ₁₀ s).im = 0 := by
      rw [segPath_im]; simp [p₀, q₀]
    exact ⟨by rw [hre]; nlinarith, by rw [hre]; nlinarith, by rw [him]; linarith,
      by rw [him]; linarith⟩
  have htriad₁ : TauCeti.IsThetaTriad α₁ γ₁ α₂ :=
    isThetaTriad_of_crosscut hα₁_inj hα₂_inj hγ₁_inj hinter hγ₁_cross
  obtain ⟨γ₂, g, htriad₂, hγ₂_cross, hg_diff, hγ₂_eq⟩ :=
    exists_analytic_crosscut hα₁_inj hα₂_inj hinter
  obtain ⟨Φ₀, hΦ₀_fix, hΦ₀_map⟩ :=
    exists_ambientIsotopy_crosscut_replace htriad₁ htriad₂ hγ₁_cross hγ₂_cross
  rw [hdom] at hΦ₀_fix
  have hU_bdd : Bornology.IsBounded (H '' rectOpen a b (-ε) ε) :=
    ((isCompact_rectSet a b (-ε) ε).image H.continuous).isBounded.subset
      (image_mono (rectOpen_subset_rectSet a b (-ε) ε))
  have hU_disj := disjoint_translates_image_of_z2Equiv hH
    (disjoint_translates_rectOpen hw (by linarith : ε - (-ε) ≤ 1))
  obtain ⟨Ψ, hΨ_eq, hΨ_U, hΨ_out⟩ :=
    exists_z2Equiv_ambientIsotopy_of_disjoint_translates hU_bdd hU_disj Φ₀ hΦ₀_fix
  have hΦ₀_maps : ∀ (t : I) (w : ℂ), w ∈ H '' rectOpen a b (-ε) ε →
      Φ₀.toContinuousMap (t, w) ∈ H '' rectOpen a b (-ε) ε := by
    intro t w hw
    by_contra hnot
    have h1 := hΦ₀_fix t _ hnot
    have h2 : Φ₀.homeomorph t (Φ₀.homeomorph t w) = Φ₀.homeomorph t w := by
      simp only [TauCeti.AmbientIsotopy.homeomorph_apply]; exact h1
    have h3 := (Φ₀.homeomorph t).injective h2
    rw [TauCeti.AmbientIsotopy.homeomorph_apply] at h3
    exact hnot (h3.symm ▸ hw)
  have hHz_sub : ∀ (z : ℂ) (m n : ℤ), H z - latticeVec m n = H (z - latticeVec m n) := by
    intro z m n
    have h1 := hH m n (z - latticeVec m n)
    rw [sub_add_cancel] at h1
    rw [h1]; ring
  have hγ₁_val : ∀ s : I, γ₁ s = H ((a + (s : ℝ) * (b - a) : ℝ) : ℂ) := fun s => by
    change H (segPath p₀ q₀ s) = H ((a + (s : ℝ) * (b - a) : ℝ) : ℂ)
    congr 1
    apply Complex.ext
    · rw [segPath_re]; simp [p₀, q₀]
    · rw [segPath_im]; simp [p₀, q₀]
  refine ⟨Ψ, g, hΨ_eq, hg_diff, ?_, ?_, ?_⟩
  · intro s
    rw [← hγ₁_val s, ← hγ₂_eq s]
    by_cases h0 : s = 0
    · subst h0
      have hfix0 : ∀ m n : ℤ, H p₀ - latticeVec m n ∉ H '' rectOpen a b (-ε) ε := by
        intro m n hmem
        rw [hHz_sub] at hmem
        rcases hmem with ⟨w, hw, heq⟩
        have hwp : w = p₀ - latticeVec m n := H.injective heq
        rw [hwp] at hw
        have hre : (p₀ - latticeVec m n).re = a - (m : ℝ) := by simp [p₀, latticeVec_apply]
        have hm0 : m = 0 := by
          by_contra hm
          have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
          rcases abs_cases (m : ℝ) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [hw.1, hw.2.1]
        subst hm0; simp only [Int.cast_zero, sub_zero] at hre; linarith [hw.1]
      rw [γ₁.source, γ₂.source, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
        TauCeti.AmbientIsotopy.final_apply, hΨ_out 1 (H p₀) hfix0]
    · by_cases h1 : s = 1
      · subst h1
        have hfix1 : ∀ m n : ℤ, H q₀ - latticeVec m n ∉ H '' rectOpen a b (-ε) ε := by
          intro m n hmem
          rw [hHz_sub] at hmem
          rcases hmem with ⟨w, hw, heq⟩
          have hwq : w = q₀ - latticeVec m n := H.injective heq
          rw [hwq] at hw
          have hre : (q₀ - latticeVec m n).re = b - (m : ℝ) := by simp [q₀, latticeVec_apply]
          have hm0 : m = 0 := by
            by_contra hm
            have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
            rcases abs_cases (m : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith [hw.1, hw.2.1]
          subst hm0; simp only [Int.cast_zero, sub_zero] at hre; linarith [hw.2.1]
        rw [γ₁.target, γ₂.target, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
          TauCeti.AmbientIsotopy.final_apply, hΨ_out 1 (H q₀) hfix1]
      · have hoo : s ∈ Ioo (0 : I) 1 :=
          ⟨lt_of_le_of_ne (unitInterval.nonneg s) (Ne.symm h0),
           lt_of_le_of_ne (unitInterval.le_one s) h1⟩
        have hmem : γ₁ s ∈ H '' rectOpen a b (-ε) ε := hdom ▸ hγ₁_cross ⟨s, hoo, rfl⟩
        rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
          hΨ_U 1 (γ₁ s) hmem, ← TauCeti.AmbientIsotopy.final_apply,
          ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hΦ₀_map s]
  · intro t z hnot
    refine hΨ_out t (H z) fun m n hmem => ?_
    rw [hHz_sub] at hmem
    rcases hmem with ⟨w, hw, heq⟩
    exact hnot m n (H.injective heq ▸ hw)
  · intro t z hz
    rw [hΨ_U t (H z) ⟨z, hz, rfl⟩]
    exact hΦ₀_maps t (H z) ⟨z, hz, rfl⟩

private lemma smooth_horiz_twoRect {H : ℂ ≃ₜ ℂ} (hH : IsZ2Equiv H) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ (Ψ : TauCeti.AmbientIsotopy ℂ) (g₁ g₂ : ℂ → ℂ),
      IsZ2EquivIsotopy Ψ ∧
      DifferentiableOn ℂ g₁ (ball 0 1) ∧
      DifferentiableOn ℂ g₂ (ball 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 2),
        Ψ.finalHomeomorph (H (t : ℂ)) = g₁ (((2 * (2 * t) - 1 : ℝ) : ℂ))) ∧
      (∀ t ∈ Icc (1 / 2 : ℝ) 1,
        Ψ.finalHomeomorph (H (t : ℂ)) = g₂ (((2 * (2 * t - 1) - 1 : ℝ) : ℂ))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Ψ.finalHomeomorph (H (t : ℂ)) ∈ H '' rectSet 0 1 (-ε) ε) := by
  obtain ⟨Ψ₁, g₁, hΨ₁_eq, hg₁_diff, hΨ₁_arc, hΨ₁_fix, hΨ₁_maps⟩ :=
    smooth_horiz_rect hH (a := 0) (b := 1 / 2) (by norm_num) (by norm_num) hε0 hε1
  let H₁ : ℂ ≃ₜ ℂ := H.trans Ψ₁.finalHomeomorph
  have hH₁_eq : IsZ2Equiv H₁ := hH.trans hΨ₁_eq.finalHomeomorph
  have hnot_R1_of_R2 : ∀ z ∈ rectSet (1 / 2) 1 (-ε) ε,
      ∀ m n : ℤ, z - latticeVec m n ∉ rectOpen 0 (1 / 2) (-ε) ε := by
    intro z hz m n hmem
    have hre : (z - latticeVec m n).re = z.re - (m : ℝ) := by simp [latticeVec_apply]
    have h1 : (0 : ℝ) < z.re - (m : ℝ) := hre ▸ hmem.1
    have h2 : z.re - (m : ℝ) < 1 / 2 := hre ▸ hmem.2.1
    have hm_gt : (0 : ℤ) < m := Int.cast_lt (R := ℝ).mp (by push_cast; linarith [hz.1])
    have hm_lt : m < 1 := Int.cast_lt (R := ℝ).mp (by push_cast; linarith [hz.2.1])
    omega
  have hH₁_eq_R2 : ∀ z ∈ rectSet (1 / 2) 1 (-ε) ε, H₁ z = H z := fun z hz => by
    change Ψ₁.finalHomeomorph (H z) = H z
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    exact hΨ₁_fix 1 z (hnot_R1_of_R2 z hz)
  obtain ⟨Ψ₂, g₂, hΨ₂_eq, hg₂_diff, hΨ₂_arc, hΨ₂_fix, hΨ₂_maps⟩ :=
    smooth_horiz_rect hH₁_eq (a := 1 / 2) (b := 1) (by norm_num) (by norm_num) hε0 hε1
  have hnot_R2_of_R1 : ∀ z ∈ rectSet 0 (1 / 2) (-ε) ε,
      ∀ m n : ℤ, z - latticeVec m n ∉ rectOpen (1 / 2) 1 (-ε) ε := by
    intro z hz m n hmem
    have hre : (z - latticeVec m n).re = z.re - (m : ℝ) := by simp [latticeVec_apply]
    have h1 : (1 / 2 : ℝ) < z.re - (m : ℝ) := hre ▸ hmem.1
    have h2 : z.re - (m : ℝ) < 1 := hre ▸ hmem.2.1
    have hm_gt : (-1 : ℤ) < m := Int.cast_lt (R := ℝ).mp (by push_cast; linarith [hz.1])
    have hm_lt : m < 0 := Int.cast_lt (R := ℝ).mp (by push_cast; linarith [hz.2.1])
    omega
  refine ⟨Ψ₁.trans Ψ₂, g₁, g₂, isZ2EquivIsotopy_trans hΨ₁_eq hΨ₂_eq, hg₁_diff, hg₂_diff,
    ?_, ?_, ?_⟩
  · intro t ht
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      TauCeti.AmbientIsotopy.trans_apply]
    have h1 : Ψ₁.toContinuousMap (1, H (t : ℂ)) = H₁ (t : ℂ) := by
      change Ψ₁.toContinuousMap (1, H (t : ℂ)) = Ψ₁.finalHomeomorph (H (t : ℂ))
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    rw [h1, hΨ₂_fix 1 (t : ℂ) (hnot_R2_of_R1 (t : ℂ)
      ⟨by simpa using ht.1, by simpa using ht.2, by simp [hε0.le], by simp [hε0.le]⟩)]
    let s : I := ⟨2 * t, by linarith [ht.1], by linarith [ht.2]⟩
    have hval := hΨ₁_arc s
    have harg : (0 + (s : ℝ) * (1 / 2 - 0) : ℝ) = t := by dsimp only [s]; ring
    rw [harg] at hval
    exact hval
  · intro t ht
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      TauCeti.AmbientIsotopy.trans_apply]
    have h1 : Ψ₁.toContinuousMap (1, H (t : ℂ)) = H₁ (t : ℂ) := by
      change Ψ₁.toContinuousMap (1, H (t : ℂ)) = Ψ₁.finalHomeomorph (H (t : ℂ))
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    rw [h1, ← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply]
    let s : I := ⟨2 * t - 1, by linarith [ht.1], by linarith [ht.2]⟩
    have hval := hΨ₂_arc s
    have harg : (1 / 2 + (s : ℝ) * (1 - 1 / 2) : ℝ) = t := by dsimp only [s]; ring
    rw [harg] at hval
    exact hval
  · intro t ht
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      TauCeti.AmbientIsotopy.trans_apply]
    have h1 : Ψ₁.toContinuousMap (1, H (t : ℂ)) = H₁ (t : ℂ) := by
      change Ψ₁.toContinuousMap (1, H (t : ℂ)) = Ψ₁.finalHomeomorph (H (t : ℂ))
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    rw [h1]
    by_cases hle : t ≤ 1 / 2
    · rw [hΨ₂_fix 1 (t : ℂ) (hnot_R2_of_R1 (t : ℂ)
        ⟨by simpa using ht.1, by simpa using hle, by simp [hε0.le], by simp [hε0.le]⟩)]
      by_cases h0 : t = 0
      · subst h0
        have hfix0 : H₁ (0 : ℂ) = H (0 : ℂ) := by
          change Ψ₁.finalHomeomorph (H (0 : ℂ)) = H (0 : ℂ)
          rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
          refine hΨ₁_fix 1 (0 : ℂ) fun m n hm => ?_
          have hre : ((0 : ℂ) - latticeVec m n).re = -(m : ℝ) := by simp [latticeVec_apply]
          have hm1 : (0 : ℝ) < -(m : ℝ) := hre ▸ hm.1
          have hm2 : -(m : ℝ) < 1 / 2 := hre ▸ hm.2.1
          have hm_gt : (-1 : ℤ) < m := Int.cast_lt (R := ℝ).mp (by push_cast; linarith)
          have hm_lt : m < 0 := Int.cast_lt (R := ℝ).mp (by push_cast; linarith)
          omega
        rw [Complex.ofReal_zero, hfix0]
        exact ⟨0, ⟨by simp, by norm_num, by simp [hε0.le], by simp [hε0.le]⟩, rfl⟩
      · by_cases hhalf : t = 1 / 2
        · subst hhalf
          rw [hH₁_eq_R2 ((1 / 2 : ℝ) : ℂ)
            ⟨by simp, by norm_num, by simp [hε0.le], by simp [hε0.le]⟩]
          exact ⟨((1 / 2 : ℝ) : ℂ),
            ⟨by norm_num, by norm_num, by simp [hε0.le], by simp [hε0.le]⟩, rfl⟩
        · have hz_oo : (t : ℂ) ∈ rectOpen 0 (1 / 2) (-ε) ε :=
            ⟨by simpa using lt_of_le_of_ne ht.1 (Ne.symm h0),
             by simpa using lt_of_le_of_ne hle hhalf,
             by simp [hε0], by simp [hε0]⟩
          have hmem := hΨ₁_maps 1 (t : ℂ) hz_oo
          rw [h1] at hmem
          rcases hmem with ⟨w, hw, heq⟩
          exact ⟨w, ⟨hw.1.le, by linarith [hw.2.1], hw.2.2.1.le, hw.2.2.2.le⟩, heq⟩
    · have hgt : 1 / 2 < t := lt_of_not_ge hle
      by_cases h1t : t = 1
      · subst h1t
        have hfix1 : Ψ₂.toContinuousMap (1, H₁ (1 : ℂ)) = H₁ (1 : ℂ) := by
          refine hΨ₂_fix 1 (1 : ℂ) fun m n hm => ?_
          have hre : ((1 : ℂ) - latticeVec m n).re = 1 - (m : ℝ) := by simp [latticeVec_apply]
          have hm1 : (1 / 2 : ℝ) < 1 - (m : ℝ) := hre ▸ hm.1
          have hm2 : 1 - (m : ℝ) < 1 := hre ▸ hm.2.1
          have hm_gt : (0 : ℤ) < m := Int.cast_lt (R := ℝ).mp (by push_cast; linarith)
          have hm_lt : m < 1 := Int.cast_lt (R := ℝ).mp (by push_cast; linarith)
          omega
        rw [Complex.ofReal_one, hfix1, hH₁_eq_R2 (1 : ℂ)
          ⟨by norm_num, by simp, by simp [hε0.le], by simp [hε0.le]⟩]
        exact ⟨1, ⟨by norm_num, by simp, by simp [hε0.le], by simp [hε0.le]⟩, rfl⟩
      · have hz_oo : (t : ℂ) ∈ rectOpen (1 / 2) 1 (-ε) ε :=
          ⟨by simpa using hgt, by simpa using lt_of_le_of_ne ht.2 h1t,
           by simp [hε0], by simp [hε0]⟩
        rcases hΨ₂_maps 1 (t : ℂ) hz_oo with ⟨w, hw, heq⟩
        have hwR2 : w ∈ rectSet (1 / 2) 1 (-ε) ε := rectOpen_subset_rectSet _ _ _ _ hw
        rw [hH₁_eq_R2 w hwR2] at heq
        exact ⟨w, ⟨by linarith [hw.1], hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩, heq⟩

/-- Smooth a `ℤ²`-equivariant lift `H` on `ℝ` via two half-period rectangles and pick a horizontal
level `y₀` crossed only transversely by the smoothed image of `ℝ`. -/
theorem exists_z2Equiv_transverse_horiz_of_smooth {H : ℂ ≃ₜ ℂ} (hH : IsZ2Equiv H) :
    ∃ (Ψ : TauCeti.AmbientIsotopy ℂ) (y₀ : ℝ), IsZ2EquivIsotopy Ψ ∧
      ∀ (t : ℝ) (k : ℤ), (Ψ.finalHomeomorph (H (t : ℂ))).im = y₀ + (k : ℝ) →
        HasLocalStrictCrossing (fun s : ℝ => (Ψ.finalHomeomorph (H (s : ℂ))).im)
          t (y₀ + (k : ℝ)) := by
  obtain ⟨Ψ, g₁, g₂, hΨ_eq, hg₁_diff, hg₂_diff, hg₁_eq, hg₂_eq, -⟩ :=
    smooth_horiz_twoRect hH (ε := 1 / 4) (by norm_num) (by norm_num)
  let H' : ℂ ≃ₜ ℂ := H.trans Ψ.finalHomeomorph
  have hH'_eq : IsZ2Equiv H' := hH.trans hΨ_eq.finalHomeomorph
  let f₁ : ℝ → ℝ := fun u => (g₁ (((2 * u - 1 : ℝ) : ℂ))).im
  let f₂ : ℝ → ℝ := fun u => (g₂ (((2 * u - 1 : ℝ) : ℂ))).im
  have hf₁_an : AnalyticOnNhd ℝ f₁ (Ioo (0 : ℝ) 1) := analyticOnNhd_im_of_holomorphic hg₁_diff
  have hf₂_an : AnalyticOnNhd ℝ f₂ (Ioo (0 : ℝ) 1) := analyticOnNhd_im_of_holomorphic hg₂_diff
  let C₁ : Set ℝ := {y : ℝ | ∃ s ∈ Ioo (0 : ℝ) 1, f₁ s = y ∧ deriv f₁ s = 0}
  let C₂ : Set ℝ := {y : ℝ | ∃ s ∈ Ioo (0 : ℝ) 1, f₂ s = y ∧ deriv f₂ s = 0}
  let S : Set ℝ := ({(H' (0 : ℂ)).im, (H' ((1 / 2 : ℝ) : ℂ)).im} ∪ C₁) ∪ C₂
  have hS_count : S.Countable :=
    (((Set.countable_singleton _).union (Set.countable_singleton _)).union
      (countable_criticalValues_of_analytic hf₁_an)).union
      (countable_criticalValues_of_analytic hf₂_an)
  obtain ⟨y₀, hy₀⟩ := exists_notMem_of_countable (countable_sub_int_image hS_count)
  refine ⟨Ψ, y₀, hΨ_eq, fun t k htk => ?_⟩
  let m : ℤ := ⌊t⌋
  let u : ℝ := t - (m : ℝ)
  have hu_Ico : u ∈ Ico (0 : ℝ) 1 :=
    ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
  have hper : ∀ s : ℝ, (H' ((s + (m : ℝ) : ℝ) : ℂ)).im = (H' (s : ℂ)).im := fun s => by
    have h1 : (((s + (m : ℝ) : ℝ) : ℂ)) = (s : ℂ) + latticeVec m 0 := by
      simp [latticeVec_apply]
    rw [h1, hH'_eq m 0 (s : ℂ)]
    simp [latticeVec_apply]
  have hu_val : (H' (u : ℂ)).im = y₀ + (k : ℝ) := by
    have h1 := hper u
    have hsum : u + (m : ℝ) = t := sub_add_cancel t (m : ℝ)
    rw [hsum] at h1
    exact h1.symm.trans htk
  have hu_ne0 : u ≠ 0 := fun h0 => hy₀ ⟨(H' (0 : ℂ)).im,
    Or.inl (Or.inl (Or.inl rfl)), k, by rw [h0, Complex.ofReal_zero] at hu_val; linarith⟩
  have hu_nehalf : u ≠ 1 / 2 := fun hh => hy₀ ⟨(H' ((1 / 2 : ℝ) : ℂ)).im,
    Or.inl (Or.inl (Or.inr rfl)), k, by rw [hh] at hu_val; linarith⟩
  have hcross_u : HasLocalStrictCrossing (fun s : ℝ => (H' (s : ℂ)).im) u (y₀ + (k : ℝ)) := by
    rcases lt_or_gt_of_ne hu_nehalf with hlt | hgt
    · have hu_oo : u ∈ Ioo (0 : ℝ) (1 / 2) :=
        ⟨lt_of_le_of_ne hu_Ico.1 (Ne.symm hu_ne0), hlt⟩
      refine hasLocalStrictCrossing_of_analytic_affine (α := 2) (β := 0) (by norm_num)
        ⟨by linarith [hu_oo.1], by linarith [hu_oo.2]⟩ hf₁_an
        (fun hmem => hy₀ ⟨y₀ + (k : ℝ), Or.inl (Or.inr hmem), k, by ring⟩) ?_ hu_val
      exact Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hu_oo) fun s hs => by
        change (Ψ.finalHomeomorph (H (s : ℂ))).im = f₁ (2 * s + 0)
        rw [hg₁_eq s ⟨hs.1.le, hs.2.le⟩]; simp [f₁]
    · have hu_oo : u ∈ Ioo (1 / 2 : ℝ) 1 := ⟨hgt, hu_Ico.2⟩
      refine hasLocalStrictCrossing_of_analytic_affine (α := 2) (β := -1) (by norm_num)
        ⟨by linarith [hu_oo.1], by linarith [hu_oo.2]⟩ hf₂_an
        (fun hmem => hy₀ ⟨y₀ + (k : ℝ), Or.inr hmem, k, by ring⟩) ?_ hu_val
      exact Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hu_oo) fun s hs => by
        change (Ψ.finalHomeomorph (H (s : ℂ))).im = f₂ (2 * s + -1)
        rw [hg₂_eq s ⟨hs.1.le, hs.2.le⟩]; simp [f₂]; rfl
  have hshift := hasLocalStrictCrossing_comp_sub_add (a := (m : ℝ)) (b := 0) hcross_u
  have ht_eq : u + (m : ℝ) = t := sub_add_cancel t (m : ℝ)
  have hfun_eq : (fun s : ℝ => (H' ((s - (m : ℝ) : ℝ) : ℂ)).im + 0) =
      (fun s : ℝ => (Ψ.finalHomeomorph (H (s : ℂ))).im) := by
    funext s
    rw [add_zero]
    have h1 := hper (s - (m : ℝ))
    rw [sub_add_cancel] at h1
    exact h1.symm
  rw [ht_eq, add_zero, hfun_eq] at hshift
  exact hshift

/-- Strip-preserving two-rectangle smoothing of `H(ℝ) ⊆ ℝ × (-1/2, 1/2)` choosing a vertical level
`x₀` crossed only transversely by the smoothed image of `ℝ`. -/
theorem exists_z2Equiv_transverse_vert_in_strip_of_smooth {H : ℂ ≃ₜ ℂ} (hH : IsZ2Equiv H)
    (hstrip : ∀ t : ℝ, -(1 / 2 : ℝ) < (H (t : ℂ)).im ∧ (H (t : ℂ)).im < (1 / 2 : ℝ)) :
    ∃ (Ψ : TauCeti.AmbientIsotopy ℂ) (x₀ : ℝ), IsZ2EquivIsotopy Ψ ∧
      (∀ t : ℝ, -(1 / 2 : ℝ) < (Ψ.finalHomeomorph (H (t : ℂ))).im ∧
        (Ψ.finalHomeomorph (H (t : ℂ))).im < (1 / 2 : ℝ)) ∧
      ∀ (t : ℝ) (k : ℤ), (Ψ.finalHomeomorph (H (t : ℂ))).re = x₀ + (k : ℝ) →
        HasLocalStrictCrossing (fun s : ℝ => (Ψ.finalHomeomorph (H (s : ℂ))).re)
          t (x₀ + (k : ℝ)) := by
  let φ : ℝ × ℝ → ℂ := fun p => H ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
  have hφ_cont : Continuous φ := H.continuous.comp
    ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  let W : Set ℂ := {z : ℂ | -(1 / 2 : ℝ) < z.im ∧ z.im < (1 / 2 : ℝ)}
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hsub : Icc (0 : ℝ) 1 ×ˢ ({(0 : ℝ)} : Set ℝ) ⊆ φ ⁻¹' W := by
    rintro ⟨x, y⟩ ⟨-, hy⟩
    rw [mem_singleton_iff] at hy
    subst hy
    simpa [φ, W] using hstrip x
  obtain ⟨U, V, -, hV_open, hU_sub, hV_sub, hUV_sub⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton (hW_open.preimage hφ_cont) hsub
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.isOpen_iff.mp hV_open 0 (hV_sub (mem_singleton 0))
  let ε : ℝ := min (r / 2) (1 / 4)
  have hε0 : 0 < ε := lt_min (half_pos hr_pos) (by norm_num)
  have hε1 : ε < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hrect_W : ∀ z ∈ rectSet 0 1 (-ε) ε, -(1 / 2 : ℝ) < (H z).im ∧ (H z).im < (1 / 2 : ℝ) := by
    intro z hz
    have hmem : (z.re, z.im) ∈ U ×ˢ V := by
      refine ⟨hU_sub ⟨hz.1, hz.2.1⟩, hr_ball ?_⟩
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      have hεr : ε ≤ r / 2 := min_le_left _ _
      exact lt_of_le_of_lt (abs_le.mpr ⟨hz.2.2.1, hz.2.2.2⟩) (by linarith)
    have hW := hUV_sub hmem
    simpa [φ, W, Complex.re_add_im] using hW
  obtain ⟨Ψ, g₁, g₂, hΨ_eq, hg₁_diff, hg₂_diff, hg₁_eq, hg₂_eq, hΨ_in⟩ :=
    smooth_horiz_twoRect hH hε0 hε1
  let H' : ℂ ≃ₜ ℂ := H.trans Ψ.finalHomeomorph
  have hH'_eq : IsZ2Equiv H' := hH.trans hΨ_eq.finalHomeomorph
  have hH'_strip : ∀ t : ℝ, -(1 / 2 : ℝ) < (H' (t : ℂ)).im ∧ (H' (t : ℂ)).im < (1 / 2 : ℝ) := by
    intro t
    let m : ℤ := ⌊t⌋
    let u : ℝ := t - (m : ℝ)
    have hu_Icc : u ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
    have him : (H' (t : ℂ)).im = (H' (u : ℂ)).im := by
      have h1 : (t : ℂ) = (u : ℂ) + latticeVec m 0 := by
        simp only [latticeVec_apply, u, Int.cast_zero, zero_mul, add_zero]
        push_cast; ring
      rw [h1, hH'_eq m 0 (u : ℂ)]
      simp [latticeVec_apply]
    rw [him]
    rcases hΨ_in u hu_Icc with ⟨w, hw, heq⟩
    change -(1 / 2 : ℝ) < (Ψ.finalHomeomorph (H (u : ℂ))).im ∧
      (Ψ.finalHomeomorph (H (u : ℂ))).im < (1 / 2 : ℝ)
    rw [← heq]
    exact hrect_W w hw
  let f₁ : ℝ → ℝ := fun u => (g₁ (((2 * u - 1 : ℝ) : ℂ))).re
  let f₂ : ℝ → ℝ := fun u => (g₂ (((2 * u - 1 : ℝ) : ℂ))).re
  have hf₁_an : AnalyticOnNhd ℝ f₁ (Ioo (0 : ℝ) 1) := analyticOnNhd_re_of_holomorphic hg₁_diff
  have hf₂_an : AnalyticOnNhd ℝ f₂ (Ioo (0 : ℝ) 1) := analyticOnNhd_re_of_holomorphic hg₂_diff
  let C₁ : Set ℝ := {y : ℝ | ∃ s ∈ Ioo (0 : ℝ) 1, f₁ s = y ∧ deriv f₁ s = 0}
  let C₂ : Set ℝ := {y : ℝ | ∃ s ∈ Ioo (0 : ℝ) 1, f₂ s = y ∧ deriv f₂ s = 0}
  let S : Set ℝ := ({(H' (0 : ℂ)).re, (H' ((1 / 2 : ℝ) : ℂ)).re} ∪ C₁) ∪ C₂
  have hS_count : S.Countable :=
    (((Set.countable_singleton _).union (Set.countable_singleton _)).union
      (countable_criticalValues_of_analytic hf₁_an)).union
      (countable_criticalValues_of_analytic hf₂_an)
  obtain ⟨x₀, hx₀⟩ := exists_notMem_of_countable (countable_sub_int_image hS_count)
  refine ⟨Ψ, x₀, hΨ_eq, hH'_strip, fun t k htk => ?_⟩
  let m : ℤ := ⌊t⌋
  let u : ℝ := t - (m : ℝ)
  have hu_Ico : u ∈ Ico (0 : ℝ) 1 :=
    ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
  have hper : ∀ s : ℝ, (H' ((s + (m : ℝ) : ℝ) : ℂ)).re = (H' (s : ℂ)).re + (m : ℝ) := fun s => by
    have h1 : (((s + (m : ℝ) : ℝ) : ℂ)) = (s : ℂ) + latticeVec m 0 := by
      simp [latticeVec_apply]
    rw [h1, hH'_eq m 0 (s : ℂ)]
    simp [latticeVec_apply]
  have hu_val : (H' (u : ℂ)).re = x₀ + ((k - m : ℤ) : ℝ) := by
    have h1 := hper u
    have hsum : u + (m : ℝ) = t := sub_add_cancel t (m : ℝ)
    rw [hsum] at h1
    change (H' (t : ℂ)).re = x₀ + (k : ℝ) at htk
    push_cast; linarith
  have hu_ne0 : u ≠ 0 := fun h0 => hx₀ ⟨(H' (0 : ℂ)).re,
    Or.inl (Or.inl (Or.inl rfl)), k - m, by rw [h0, Complex.ofReal_zero] at hu_val; linarith⟩
  have hu_nehalf : u ≠ 1 / 2 := fun hh => hx₀ ⟨(H' ((1 / 2 : ℝ) : ℂ)).re,
    Or.inl (Or.inl (Or.inr rfl)), k - m, by rw [hh] at hu_val; linarith⟩
  have hcross_u : HasLocalStrictCrossing (fun s : ℝ => (H' (s : ℂ)).re) u
      (x₀ + ((k - m : ℤ) : ℝ)) := by
    rcases lt_or_gt_of_ne hu_nehalf with hlt | hgt
    · have hu_oo : u ∈ Ioo (0 : ℝ) (1 / 2) :=
        ⟨lt_of_le_of_ne hu_Ico.1 (Ne.symm hu_ne0), hlt⟩
      refine hasLocalStrictCrossing_of_analytic_affine (α := 2) (β := 0) (by norm_num)
        ⟨by linarith [hu_oo.1], by linarith [hu_oo.2]⟩ hf₁_an
        (fun hmem => hx₀ ⟨x₀ + ((k - m : ℤ) : ℝ), Or.inl (Or.inr hmem), k - m, by ring⟩) ?_ hu_val
      exact Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hu_oo) fun s hs => by
        change (Ψ.finalHomeomorph (H (s : ℂ))).re = f₁ (2 * s + 0)
        rw [hg₁_eq s ⟨hs.1.le, hs.2.le⟩]; simp [f₁]
    · have hu_oo : u ∈ Ioo (1 / 2 : ℝ) 1 := ⟨hgt, hu_Ico.2⟩
      refine hasLocalStrictCrossing_of_analytic_affine (α := 2) (β := -1) (by norm_num)
        ⟨by linarith [hu_oo.1], by linarith [hu_oo.2]⟩ hf₂_an
        (fun hmem => hx₀ ⟨x₀ + ((k - m : ℤ) : ℝ), Or.inr hmem, k - m, by ring⟩) ?_ hu_val
      exact Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hu_oo) fun s hs => by
        change (Ψ.finalHomeomorph (H (s : ℂ))).re = f₂ (2 * s + -1)
        rw [hg₂_eq s ⟨hs.1.le, hs.2.le⟩]; simp [f₂]; rfl
  have hshift := hasLocalStrictCrossing_comp_sub_add (a := (m : ℝ)) (b := (m : ℝ)) hcross_u
  have ht_eq : u + (m : ℝ) = t := sub_add_cancel t (m : ℝ)
  have hc_eq : (x₀ + ((k - m : ℤ) : ℝ)) + (m : ℝ) = x₀ + (k : ℝ) := by push_cast; ring
  have hfun_eq : (fun s : ℝ => (H' ((s - (m : ℝ) : ℝ) : ℂ)).re + (m : ℝ)) =
      (fun s : ℝ => (Ψ.finalHomeomorph (H (s : ℂ))).re) := by
    funext s
    have h1 := hper (s - (m : ℝ))
    rw [sub_add_cancel] at h1
    exact h1.symm
  rw [ht_eq, hc_eq, hfun_eq] at hshift
  exact hshift

end LowComplexityTorus

end
