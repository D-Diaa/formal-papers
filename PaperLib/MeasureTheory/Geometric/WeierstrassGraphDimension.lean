/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Real.WeierstrassFunction
public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.MetricSpace.BiLipschitz
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Hausdorff Dimension of Graphs of the Classical Weierstrass Cosine Function

This module develops general Hausdorff dimension invariance under bi-Lipschitz maps, countable
locally bi-Lipschitz covers, and lower bounds on graphs over nondegenerate intervals, proves the
smooth/Lipschitz base case `dimH = 1` when `|lam| * b < 1` together with a sharpness
counterexample at `(b, lam) = (2, 1/4)`, registers Shen's 2018 theorem for the Hausdorff
dimension of the Weierstrass cosine graph over `[0, 1]` for all `b ≥ 2` and `1/b < lam < 1` as a
canonical `PaperLib` megatheorem, and deduces arbitrary-interval, affinely rescaled, and
complex-plane graph dimension corollaries.

## Main declarations

* `MeasureTheory.BiLipschitzOnWith.dimH_image`, `MeasureTheory.BiLipschitzWith.dimH_image`,
  `MeasureTheory.dimH_image_of_countable_biLipschitzOn`,
  `MeasureTheory.dimH_locally_biLipschitzOn_image`,
  `MeasureTheory.dimH_locally_biLipschitz_image`: Hausdorff dimension invariance under bi-Lipschitz
  and locally bi-Lipschitz maps on second-countable extended metric spaces (standard Lean axioms).
* `MeasureTheory.dimH_graph_ge_one_of_Icc`: universal lower bound `1 ≤ dimH (graph f [a, c])`
  for `a < c` (standard Lean axioms).
* `Real.lipschitzWith_weierstrassCos_of_mul_lt_one`,
  `Real.dimH_graph_weierstrassCos_eq_one_of_mul_lt_one`,
  `Real.dimH_graph_weierstrassCos_ne_of_lt_inv`: global Lipschitz continuity and `dimH = 1`
  when `|lam| * b < 1`, plus sharpness counterexample at `b = 2`, `lam = 1/4`
  (standard Lean axioms).
* `Real.shen_dimH_graph_weierstrassCos`: Shen's 2018 theorem giving
  `dimH {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 1 ∧ p.2 = Real.weierstrassCos lam b p.1} =`
  `ENNReal.ofReal (2 + Real.log lam / Real.log b)` for `2 ≤ b` and `b⁻¹ < lam < 1`.
* `Real.dimH_graph_weierstrassCos_Icc`, `Real.dimH_graph_weierstrassCos_scaled_Icc`,
  `Real.dimH_graph_weierstrassCos_scaled_Icc_complex`: `@[megatheorem_corollary]` extensions
  to arbitrary nondegenerate compact intervals `[a, c]`, nonzero affine rescalings in `ℝ × ℝ`,
  and embedded curves in `ℂ`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped MeasureTheory NNReal ENNReal Topology

namespace MeasureTheory

section BiLipschitzDimension

variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]

/-- A `(K₁, K₂)`-bi-Lipschitz map on a subset `s` preserves the Hausdorff dimension of `s`. -/
theorem BiLipschitzOnWith.dimH_image {K₁ K₂ : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : BiLipschitzOnWith K₁ K₂ f s) : dimH (f '' s) = dimH s := by
  refine le_antisymm hf.lipschitzOnWith.dimH_image_le ?_
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · simp
  · have : Nonempty X := ⟨x₀⟩
    classical
    let g : Y → X := Function.invFunOn f s
    have hg_mem : ∀ y ∈ f '' s, g y ∈ s := fun _ hy ↦ Function.invFunOn_mem hy
    have hfg : ∀ y ∈ f '' s, f (g y) = y := fun _ hy ↦ Function.invFunOn_eq hy
    have hg_lip : LipschitzOnWith K₁ g (f '' s) := fun y₁ hy₁ y₂ hy₂ ↦ by
      calc
        edist (g y₁) (g y₂) ≤ K₁ * edist (f (g y₁)) (f (g y₂)) :=
          hf.antilipschitzOnWith (hg_mem y₁ hy₁) (hg_mem y₂ hy₂)
        _ = K₁ * edist y₁ y₂ := by rw [hfg y₁ hy₁, hfg y₂ hy₂]
    have hs_sub : s ⊆ g '' (f '' s) := fun x hx ↦ by
      have hfx : f x ∈ f '' s := ⟨x, hx, rfl⟩
      exact ⟨f x, hfx, hf.injOn (hg_mem (f x) hfx) hx (hfg (f x) hfx)⟩
    exact (dimH_mono hs_sub).trans hg_lip.dimH_image_le

/-- A globally `(K₁, K₂)`-bi-Lipschitz map preserves the Hausdorff dimension of every subset. -/
theorem BiLipschitzWith.dimH_image {K₁ K₂ : ℝ≥0} {f : X → Y}
    (hf : BiLipschitzWith K₁ K₂ f) (s : Set X) : dimH (f '' s) = dimH s :=
  hf.biLipschitzOnWith.dimH_image

/-- If `s` is covered by countably many sets `u i` on each of which `f` is bi-Lipschitz on
`s ∩ u i`, then `dimH (f '' s) = dimH s`. -/
theorem dimH_image_of_countable_biLipschitzOn {ι : Sort*} [Countable ι] {f : X → Y}
    {s : Set X} (u : ι → Set X) (K₁ K₂ : ι → ℝ≥0) (hs : s ⊆ ⋃ i, u i)
    (hf : ∀ i, BiLipschitzOnWith (K₁ i) (K₂ i) f (s ∩ u i)) :
    dimH (f '' s) = dimH s := by
  have hsu : s = ⋃ i, (s ∩ u i) := by
    rw [← Set.inter_iUnion, Set.inter_eq_self_of_subset_left hs]
  conv_lhs => rw [hsu, Set.image_iUnion, dimH_iUnion]
  conv_rhs => rw [hsu, dimH_iUnion]
  exact iSup_congr fun i ↦ (hf i).dimH_image

/-- In a second-countable extended metric space, if `f` is bi-Lipschitz on a neighborhood within
`s` of every point `x ∈ s`, then `dimH (f '' s) = dimH s`. -/
theorem dimH_locally_biLipschitzOn_image [SecondCountableTopology X] {f : X → Y} {s : Set X}
    (hf : ∀ x ∈ s,
      ∃ K₁ K₂ : ℝ≥0, ∃ t ∈ 𝓝[s] x, BiLipschitzOnWith K₁ K₂ f t) :
    dimH (f '' s) = dimH s := by
  choose! K₁ K₂ t htn hbi using hf
  rcases countable_cover_nhdsWithin htn with ⟨u, hus, huc, huU⟩
  have hsu : s = ⋃ x ∈ u, (s ∩ t x) := by
    rw [← Set.inter_iUnion₂, Set.inter_eq_self_of_subset_left huU]
  conv_lhs => rw [hsu, Set.image_iUnion₂, dimH_bUnion huc]
  conv_rhs => rw [hsu, dimH_bUnion huc]
  exact iSup_congr fun x ↦ iSup_congr fun hx ↦
    ((hbi x (hus hx)).mono Set.inter_subset_right).dimH_image

/-- In a second-countable extended metric space, if every `x ∈ s` has an ambient neighborhood
`u ∈ 𝓝 x` such that `f` is bi-Lipschitz on `s ∩ u`, then `dimH (f '' s) = dimH s`. -/
theorem dimH_locally_biLipschitz_image [SecondCountableTopology X] {f : X → Y} {s : Set X}
    (hf : ∀ x ∈ s,
      ∃ K₁ K₂ : ℝ≥0, ∃ u ∈ 𝓝 x, BiLipschitzOnWith K₁ K₂ f (s ∩ u)) :
    dimH (f '' s) = dimH s := by
  refine dimH_locally_biLipschitzOn_image fun x hx ↦ ?_
  rcases hf x hx with ⟨K₁, K₂, u, hu, hbi⟩
  exact ⟨K₁, K₂, s ∩ u, inter_mem_nhdsWithin s hu, hbi⟩

/-- The Hausdorff dimension of the graph of any function `f : ℝ → ℝ` over a nondegenerate
closed interval `[a, c]` (`a < c`) is at least `1`. -/
theorem dimH_graph_ge_one_of_Icc (f : ℝ → ℝ) {a c : ℝ} (hac : a < c) :
    1 ≤ dimH {p : ℝ × ℝ | p.1 ∈ Set.Icc a c ∧ p.2 = f p.1} := by
  let G : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Icc a c ∧ p.2 = f p.1}
  have himg : Prod.fst '' G = Set.Icc a c := by
    ext x
    exact ⟨fun ⟨p, hp, hpx⟩ ↦ hpx ▸ hp.1, fun hx ↦ ⟨(x, f x), ⟨hx, rfl⟩, rfl⟩⟩
  have hint : (interior (Set.Icc a c)).Nonempty := by
    rw [interior_Icc]
    exact ⟨(a + c) / 2, by linarith, by linarith⟩
  have hdim : dimH (Set.Icc a c) = 1 := by
    simpa using Real.dimH_of_nonempty_interior hint
  have hfst : LipschitzWith 1 (Prod.fst : ℝ × ℝ → ℝ) :=
    lipschitzWith_iff_dist_le_mul.mpr fun p q ↦ by
      rw [NNReal.coe_one, one_mul, Prod.dist_eq]
      exact le_max_left _ _
  calc
    (1 : ℝ≥0∞) = dimH (Set.Icc a c) := hdim.symm
    _ = dimH (Prod.fst '' G) := by rw [himg]
    _ ≤ dimH G := hfst.dimH_image_le G

end BiLipschitzDimension

end MeasureTheory

namespace Real

/-! ### Smooth/Lipschitz Base Case and Sharpness Counterexample -/

private lemma not_summable_weierstrassCos_zero_of_one_le {lam : ℝ} (hlam : 1 ≤ |lam|)
    (x : ℝ) :
    ¬ Summable fun k : ℕ ↦ lam ^ k * Real.cos (2 * Real.pi * ((0 : ℕ) : ℝ) ^ k * x) := by
  intro hsum
  have hlim := hsum.tendsto_atTop_zero.norm
  have hev : ∀ᶠ k : ℕ in atTop,
      (1 : ℝ) ≤ ‖lam ^ k * Real.cos (2 * Real.pi * ((0 : ℕ) : ℝ) ^ k * x)‖ := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hpow0 : ((0 : ℕ) : ℝ) ^ k = 0 := by simp [Nat.ne_zero_of_lt hk]
    rw [hpow0, mul_zero, zero_mul, Real.cos_zero, mul_one, Real.norm_eq_abs, abs_pow]
    exact one_le_pow₀ hlam
  exact absurd (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hev) (by norm_num)

/-- When `|lam| * b < 1`, the Weierstrass cosine function `weierstrassCos lam b` is globally
Lipschitz with constant `2 * π / (1 - |lam| * b)`. -/
theorem lipschitzWith_weierstrassCos_of_mul_lt_one {lam : ℝ} {b : ℕ}
    (hlb : |lam| * (b : ℝ) < 1) :
    LipschitzWith (Real.toNNReal (2 * Real.pi / (1 - |lam| * (b : ℝ))))
      (weierstrassCos lam b) := by
  have hden : 0 < 1 - |lam| * (b : ℝ) := sub_pos.mpr hlb
  have hC_nonneg : 0 ≤ 2 * Real.pi / (1 - |lam| * (b : ℝ)) := by positivity
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
  rw [Real.coe_toNNReal _ hC_nonneg, Real.dist_eq]
  rcases lt_or_ge |lam| 1 with hlam_lt | hlam_ge
  · let fx : ℕ → ℝ := fun k ↦ lam ^ k * Real.cos (2 * Real.pi * (b : ℝ) ^ k * x)
    let fy : ℕ → ℝ := fun k ↦ lam ^ k * Real.cos (2 * Real.pi * (b : ℝ) ^ k * y)
    have hfx : Summable fx := summable_weierstrassCos hlam_lt b x
    have hfy : Summable fy := summable_weierstrassCos hlam_lt b y
    have hdiff : weierstrassCos lam b x - weierstrassCos lam b y = ∑' k, (fx k - fy k) := by
      simp only [weierstrassCos_apply]
      exact (hfx.tsum_sub hfy).symm
    have hgeom : Summable fun k : ℕ ↦ 2 * Real.pi * |x - y| * (|lam| * (b : ℝ)) ^ k :=
      (summable_geometric_of_lt_one (by positivity) hlb).mul_left _
    have hterm :
        ∀ k : ℕ, |fx k - fy k| ≤ 2 * Real.pi * |x - y| * (|lam| * (b : ℝ)) ^ k := by
      intro k
      have harg : |2 * Real.pi * (b : ℝ) ^ k * x - 2 * Real.pi * (b : ℝ) ^ k * y| =
          2 * Real.pi * (b : ℝ) ^ k * |x - y| := by
        rw [show 2 * Real.pi * (b : ℝ) ^ k * x - 2 * Real.pi * (b : ℝ) ^ k * y =
          (2 * Real.pi * (b : ℝ) ^ k) * (x - y) by ring, abs_mul, abs_of_nonneg (by positivity)]
      calc
        |fx k - fy k| = |lam ^ k * (Real.cos (2 * Real.pi * (b : ℝ) ^ k * x) -
            Real.cos (2 * Real.pi * (b : ℝ) ^ k * y))| := by
          dsimp [fx, fy]; rw [mul_sub]
        _ = |lam| ^ k * |Real.cos (2 * Real.pi * (b : ℝ) ^ k * x) -
            Real.cos (2 * Real.pi * (b : ℝ) ^ k * y)| := by rw [abs_mul, abs_pow]
        _ ≤ |lam| ^ k * (2 * Real.pi * (b : ℝ) ^ k * |x - y|) := by
          gcongr
          exact harg ▸ Real.abs_cos_sub_cos_le _ _
        _ = 2 * Real.pi * |x - y| * (|lam| * (b : ℝ)) ^ k := by rw [mul_pow]; ring
    have hnorm : Summable fun k : ℕ ↦ ‖fx k - fy k‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ by simpa [Real.norm_eq_abs] using hterm k) hgeom
    calc
      |weierstrassCos lam b x - weierstrassCos lam b y|
          = ‖∑' k, (fx k - fy k)‖ := by rw [hdiff, Real.norm_eq_abs]
      _ ≤ ∑' k, ‖fx k - fy k‖ := norm_tsum_le_tsum_norm hnorm
      _ = ∑' k, |fx k - fy k| := by simp [Real.norm_eq_abs]
      _ ≤ ∑' k, 2 * Real.pi * |x - y| * (|lam| * (b : ℝ)) ^ k :=
        Summable.tsum_le_tsum hterm (by simpa [Real.norm_eq_abs] using hnorm) hgeom
      _ = (2 * Real.pi / (1 - |lam| * (b : ℝ))) * |x - y| := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hlb]
        ring
  · have hb_lt : (b : ℝ) < 1 := by
      by_contra hb_ge
      push Not at hb_ge
      have h1 : (1 : ℝ) ≤ |lam| * (b : ℝ) := one_le_mul_of_one_le_of_one_le hlam_ge hb_ge
      linarith
    have hb0 : b = 0 := by
      have : b < 1 := by exact_mod_cast hb_lt
      omega
    subst hb0
    have hx0 : weierstrassCos lam 0 x = 0 := by
      rw [weierstrassCos_apply]
      exact tsum_eq_zero_of_not_summable (not_summable_weierstrassCos_zero_of_one_le hlam_ge x)
    have hy0 : weierstrassCos lam 0 y = 0 := by
      rw [weierstrassCos_apply]
      exact tsum_eq_zero_of_not_summable (not_summable_weierstrassCos_zero_of_one_le hlam_ge y)
    rw [hx0, hy0, sub_self, abs_zero]
    positivity

/-- Base case (standard Lean axioms): when `|lam| * b < 1`, `weierstrassCos lam b` is globally
Lipschitz and its graph over any nondegenerate closed interval `[a, c]` (`a < c`) has Hausdorff
dimension `1`. -/
theorem dimH_graph_weierstrassCos_eq_one_of_mul_lt_one {lam : ℝ} {b : ℕ}
    (hlb : |lam| * (b : ℝ) < 1) {a c : ℝ} (hac : a < c) :
    dimH {p : ℝ × ℝ | p.1 ∈ Set.Icc a c ∧ p.2 = weierstrassCos lam b p.1} = 1 := by
  refine le_antisymm ?_ (MeasureTheory.dimH_graph_ge_one_of_Icc (weierstrassCos lam b) hac)
  have hgraph :
      {p : ℝ × ℝ | p.1 ∈ Set.Icc a c ∧ p.2 = weierstrassCos lam b p.1} =
        (fun x ↦ (x, weierstrassCos lam b x)) '' Set.Icc a c := by
    ext p
    refine ⟨fun ⟨hx, hy⟩ ↦ ⟨p.1, hx, Prod.ext rfl hy.symm⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩
  have hlip :
      LipschitzWith (max 1 (Real.toNNReal (2 * Real.pi / (1 - |lam| * (b : ℝ)))))
        (fun x ↦ (x, weierstrassCos lam b x)) :=
    LipschitzWith.id.prodMk (lipschitzWith_weierstrassCos_of_mul_lt_one hlb)
  rw [hgraph]
  calc
    dimH ((fun x ↦ (x, weierstrassCos lam b x)) '' Set.Icc a c)
        ≤ dimH (Set.Icc a c) := hlip.dimH_image_le _
    _ ≤ dimH (Set.univ : Set ℝ) := dimH_mono (Set.subset_univ _)
    _ = 1 := Real.dimH_univ

/-- Sharpness counterexample (standard Lean axioms): dropping the lower bound `(b : ℝ)⁻¹ < lam`
breaks the dimension formula `2 + log lam / log b`. At `b = 2` and `lam = 1 / 4`, the graph over
`[0, 1]` has Hausdorff dimension `1`, whereas `ENNReal.ofReal (2 + log (1 / 4) / log 2) = 0`. -/
theorem dimH_graph_weierstrassCos_ne_of_lt_inv :
    dimH {p : ℝ × ℝ |
        p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = weierstrassCos (1 / 4 : ℝ) 2 p.1} ≠
      ENNReal.ofReal (2 + Real.log (1 / 4 : ℝ) / Real.log (2 : ℕ)) := by
  have hdim :
      dimH {p : ℝ × ℝ |
          p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = weierstrassCos (1 / 4 : ℝ) 2 p.1} = 1 :=
    dimH_graph_weierstrassCos_eq_one_of_mul_lt_one (by norm_num) zero_lt_one
  have hlog : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    ring
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hrhs : 2 + Real.log (1 / 4 : ℝ) / Real.log ((2 : ℕ) : ℝ) = 0 := by
    rw [Nat.cast_ofNat, hlog]
    field_simp [hlog2]
    ring
  rw [hdim, hrhs, ENNReal.ofReal_zero]
  exact one_ne_zero

/-! ### Shen's 2018 Theorem on the Graph Dimension of the Weierstrass Cosine Function -/

/-- **Shen's Theorem on the Weierstrass Cosine Graph** (W. Shen, *Hausdorff dimension of the
graphs of the classical Weierstrass functions*, Math. Z. 289 (2018), no. 1–2, 223–266,
Theorem 1.1): for every integer `b ≥ 2` and every real `lam` satisfying `b⁻¹ < lam < 1`, the
graph of `weierstrassCos lam b` over `[0, 1]` has Hausdorff dimension
`2 + Real.log lam / Real.log b`. -/
megatheorem shen_dimH_graph_weierstrassCos
    {b : ℕ} (hb : 2 ≤ b) {lam : ℝ} (hlo : (b : ℝ)⁻¹ < lam) (hhi : lam < 1) :
    dimH {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = weierstrassCos lam b p.1} =
      ENNReal.ofReal (2 + Real.log lam / Real.log (b : ℝ))

/-! ### Interval, Affine Rescaling, and Complex-Plane Corollaries -/

private lemma weierstrassCos_add_int (lam : ℝ) (b : ℕ) (n : ℤ) (x : ℝ) :
    weierstrassCos lam b (x + (n : ℝ)) = weierstrassCos lam b x := by
  simp only [weierstrassCos_apply]
  refine tsum_congr fun k ↦ ?_
  have harg : 2 * Real.pi * (b : ℝ) ^ k * (x + (n : ℝ)) =
      2 * Real.pi * (b : ℝ) ^ k * x +
        ((((b ^ k : ℕ) : ℤ) * n : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [harg, Real.cos_add_int_mul_two_pi]

private lemma weierstrassCos_eq_partial_add_mul_scale {lam : ℝ} (hlam : |lam| < 1)
    (b k : ℕ) (x : ℝ) :
    weierstrassCos lam b x =
      weierstrassCosPartial lam b k x + lam ^ k * weierstrassCos lam b ((b : ℝ) ^ k * x) := by
  let f : ℕ → ℝ := fun j ↦ lam ^ j * Real.cos (2 * Real.pi * (b : ℝ) ^ j * x)
  have hf : Summable f := summable_weierstrassCos hlam b x
  have htail :
      ∑' j : ℕ, f (j + k) = lam ^ k * weierstrassCos lam b ((b : ℝ) ^ k * x) := by
    rw [weierstrassCos_apply, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    dsimp [f]
    rw [pow_add, pow_add]
    ring_nf
  rw [weierstrassCos_apply, weierstrassCosPartial_apply, ← hf.sum_add_tsum_nat_add k, htail]

private lemma lipschitzWith_weierstrassCosPartial (lam : ℝ) (b k : ℕ) :
    ∃ C : ℝ≥0, LipschitzWith C (weierstrassCosPartial lam b k) := by
  refine ⟨Real.toNNReal (∑ j ∈ Finset.range k, |lam| ^ j * (2 * Real.pi * (b : ℝ) ^ j)),
    lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range k, |lam| ^ j * (2 * Real.pi * (b : ℝ) ^ j) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Real.coe_toNNReal _ hsum_nonneg, Real.dist_eq, weierstrassCosPartial_apply,
    weierstrassCosPartial_apply, ← Finset.sum_sub_distrib]
  calc
    |∑ j ∈ Finset.range k, (lam ^ j * Real.cos (2 * Real.pi * (b : ℝ) ^ j * x) -
        lam ^ j * Real.cos (2 * Real.pi * (b : ℝ) ^ j * y))|
        ≤ ∑ j ∈ Finset.range k, |lam ^ j * Real.cos (2 * Real.pi * (b : ℝ) ^ j * x) -
            lam ^ j * Real.cos (2 * Real.pi * (b : ℝ) ^ j * y)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range k, |lam| ^ j * (2 * Real.pi * (b : ℝ) ^ j) * |x - y| := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have harg : |2 * Real.pi * (b : ℝ) ^ j * x - 2 * Real.pi * (b : ℝ) ^ j * y| =
          2 * Real.pi * (b : ℝ) ^ j * |x - y| := by
        rw [show 2 * Real.pi * (b : ℝ) ^ j * x - 2 * Real.pi * (b : ℝ) ^ j * y =
          (2 * Real.pi * (b : ℝ) ^ j) * (x - y) by ring, abs_mul, abs_of_nonneg (by positivity)]
      calc
        |lam ^ j * Real.cos (2 * Real.pi * (b : ℝ) ^ j * x) -
            lam ^ j * Real.cos (2 * Real.pi * (b : ℝ) ^ j * y)|
            = |lam| ^ j * |Real.cos (2 * Real.pi * (b : ℝ) ^ j * x) -
                Real.cos (2 * Real.pi * (b : ℝ) ^ j * y)| := by
              rw [← mul_sub, abs_mul, abs_pow]
        _ ≤ |lam| ^ j * (2 * Real.pi * (b : ℝ) ^ j * |x - y|) := by
              gcongr
              exact harg ▸ Real.abs_cos_sub_cos_le _ _
        _ = |lam| ^ j * (2 * Real.pi * (b : ℝ) ^ j) * |x - y| := by ring
    _ = (∑ j ∈ Finset.range k, |lam| ^ j * (2 * Real.pi * (b : ℝ) ^ j)) * |x - y| := by
      rw [Finset.sum_mul]

private lemma dimH_graph_weierstrassCos_Icc_int_unit (lam : ℝ) (b : ℕ) (n : ℤ) :
    dimH {p : ℝ × ℝ |
        p.1 ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1) ∧ p.2 = weierstrassCos lam b p.1} =
      dimH {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = weierstrassCos lam b p.1} := by
  let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 + (n : ℝ), p.2)
  have hiso : Isometry f := Isometry.of_dist_eq fun p q ↦ by
    simp [f, Prod.dist_eq, Real.dist_eq]
  have himg :
      f '' {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = weierstrassCos lam b p.1} =
        {p : ℝ × ℝ |
          p.1 ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1) ∧ p.2 = weierstrassCos lam b p.1} := by
    ext q
    constructor
    · rintro ⟨p, ⟨⟨hp0, hp1⟩, hpy⟩, rfl⟩
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      change p.2 = weierstrassCos lam b (p.1 + (n : ℝ))
      rw [weierstrassCos_add_int]
      exact hpy
    · rintro ⟨⟨hq0, hq1⟩, hqy⟩
      refine ⟨(q.1 - (n : ℝ), q.2), ⟨⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
      · have hper := weierstrassCos_add_int lam b n (q.1 - (n : ℝ))
        rw [sub_add_cancel] at hper
        exact hqy.trans hper
      · simp [f]
  rw [← himg, hiso.dimH_image]

/-- Hausdorff dimension of the graph of `weierstrassCos lam b` over any nondegenerate compact
interval `[a, c]` (`a < c`) when `2 ≤ b` and `b⁻¹ < lam < 1`. -/
@[megatheorem_corollary]
theorem dimH_graph_weierstrassCos_Icc {b : ℕ} (hb : 2 ≤ b) {lam : ℝ}
    (hlo : (b : ℝ)⁻¹ < lam) (hhi : lam < 1) {a c : ℝ} (hac : a < c) :
    dimH {p : ℝ × ℝ | p.1 ∈ Set.Icc a c ∧ p.2 = weierstrassCos lam b p.1} =
      ENNReal.ofReal (2 + Real.log lam / Real.log (b : ℝ)) := by
  have hb_gt : (1 : ℝ) < (b : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hb)
  have hb_pos : (0 : ℝ) < (b : ℝ) := lt_trans zero_lt_one hb_gt
  have hlam_pos : 0 < lam := lt_trans (inv_pos.mpr hb_pos) hlo
  have hlam_abs : |lam| < 1 := by rwa [abs_of_pos hlam_pos]
  let G : ℝ → ℝ → Set (ℝ × ℝ) := fun u v ↦
    {p : ℝ × ℝ | p.1 ∈ Set.Icc u v ∧ p.2 = weierstrassCos lam b p.1}
  have hupper : dimH (G a c) ≤ dimH (G 0 1) := by
    have hcov : G a c ⊆ ⋃ n : ℤ, G (n : ℝ) ((n : ℝ) + 1) := fun p hp ↦ by
      refine Set.mem_iUnion.mpr ⟨⌊p.1⌋, ?_⟩
      exact ⟨⟨Int.floor_le p.1, (Int.lt_floor_add_one p.1).le⟩, hp.2⟩
    calc
      dimH (G a c) ≤ dimH (⋃ n : ℤ, G (n : ℝ) ((n : ℝ) + 1)) := dimH_mono hcov
      _ = ⨆ n : ℤ, dimH (G (n : ℝ) ((n : ℝ) + 1)) := dimH_iUnion _
      _ = ⨆ _ : ℤ, dimH (G 0 1) := iSup_congr fun n ↦
        dimH_graph_weierstrassCos_Icc_int_unit lam b n
      _ = dimH (G 0 1) := iSup_const
  have hlower : dimH (G 0 1) ≤ dimH (G a c) := by
    have hca : 0 < c - a := sub_pos.mpr hac
    obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hb_gt).eventually_gt_atTop
      (2 / (c - a))).exists
    have hbk_pos : (0 : ℝ) < (b : ℝ) ^ k := pow_pos hb_pos k
    have hlen : (2 : ℝ) < (c - a) * (b : ℝ) ^ k := by
      have := mul_lt_mul_of_pos_right hk hca
      rwa [div_mul_cancel₀ _ hca.ne', mul_comm] at this
    let m : ℤ := ⌈a * (b : ℝ) ^ k⌉
    have hm_ge : a * (b : ℝ) ^ k ≤ (m : ℝ) := Int.le_ceil _
    have hm_lt : (m : ℝ) < a * (b : ℝ) ^ k + 1 := Int.ceil_lt_add_one _
    have hm1_le : (m : ℝ) + 1 ≤ c * (b : ℝ) ^ k := by linarith
    let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦
      (((b : ℝ) ^ k)⁻¹ * p.1,
        weierstrassCosPartial lam b k (((b : ℝ) ^ k)⁻¹ * p.1) + lam ^ k * p.2)
    let Ψ : ℝ × ℝ → ℝ × ℝ := fun q ↦
      ((b : ℝ) ^ k * q.1, (lam ^ k)⁻¹ * (q.2 - weierstrassCosPartial lam b k q.1))
    have hleft : ∀ p : ℝ × ℝ, Ψ (Φ p) = p := fun p ↦ by
      ext
      · dsimp [Φ, Ψ]
        rw [mul_inv_cancel_left₀ hbk_pos.ne']
      · dsimp [Φ, Ψ]
        rw [add_sub_cancel_left, inv_mul_cancel_left₀ (pow_ne_zero k hlam_pos.ne')]
    have himg_sub : Φ '' G (m : ℝ) ((m : ℝ) + 1) ⊆ G a c := by
      rintro q ⟨p, ⟨⟨hpm0, hpm1⟩, hpy⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · calc
          a = ((b : ℝ) ^ k)⁻¹ * (a * (b : ℝ) ^ k) := by field_simp [hbk_pos.ne']
          _ ≤ ((b : ℝ) ^ k)⁻¹ * p.1 := by gcongr; exact hm_ge.trans hpm0
      · calc
          ((b : ℝ) ^ k)⁻¹ * p.1 ≤ ((b : ℝ) ^ k)⁻¹ * (c * (b : ℝ) ^ k) := by
            gcongr; exact hpm1.trans hm1_le
          _ = c := by field_simp [hbk_pos.ne']
      · dsimp [Φ]
        have hfe :=
          weierstrassCos_eq_partial_add_mul_scale hlam_abs b k (((b : ℝ) ^ k)⁻¹ * p.1)
        rw [mul_inv_cancel_left₀ hbk_pos.ne'] at hfe
        rw [hpy, hfe]
    obtain ⟨C, hC⟩ := lipschitzWith_weierstrassCosPartial lam b k
    have hΨ_lip :
        LipschitzWith
          (max (Real.toNNReal ((b : ℝ) ^ k))
            (Real.toNNReal (|(lam ^ k)⁻¹| * (1 + (C : ℝ))))) Ψ := by
      refine LipschitzWith.prodMk ?_ ?_
      · refine lipschitzWith_iff_dist_le_mul.mpr fun q₁ q₂ ↦ ?_
        have hfst : dist q₁.1 q₂.1 ≤ dist q₁ q₂ := by
          rw [Prod.dist_eq]
          exact le_max_left _ _
        rw [Real.coe_toNNReal _ hbk_pos.le, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hbk_pos]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hfst) hbk_pos.le
      · refine lipschitzWith_iff_dist_le_mul.mpr fun q₁ q₂ ↦ ?_
        have hK_nonneg : 0 ≤ |(lam ^ k)⁻¹| * (1 + (C : ℝ)) := by positivity
        rw [Real.coe_toNNReal _ hK_nonneg, Real.dist_eq]
        have hfst : dist q₁.1 q₂.1 ≤ dist q₁ q₂ := by
          rw [Prod.dist_eq]
          exact le_max_left _ _
        have hsnd : |q₁.2 - q₂.2| ≤ dist q₁ q₂ := by
          rw [Prod.dist_eq, ← Real.dist_eq]
          exact le_max_right _ _
        have hpart :
            |weierstrassCosPartial lam b k q₁.1 - weierstrassCosPartial lam b k q₂.1| ≤
              (C : ℝ) * dist q₁ q₂ := by
          simpa [Real.dist_eq] using
            (hC.dist_le_mul q₁.1 q₂.1).trans (mul_le_mul_of_nonneg_left hfst C.2)
        calc
          |(lam ^ k)⁻¹ * (q₁.2 - weierstrassCosPartial lam b k q₁.1) -
              (lam ^ k)⁻¹ * (q₂.2 - weierstrassCosPartial lam b k q₂.1)|
              = |(lam ^ k)⁻¹| * |(q₁.2 - q₂.2) -
                  (weierstrassCosPartial lam b k q₁.1 -
                    weierstrassCosPartial lam b k q₂.1)| := by
                rw [show (lam ^ k)⁻¹ * (q₁.2 - weierstrassCosPartial lam b k q₁.1) -
                    (lam ^ k)⁻¹ * (q₂.2 - weierstrassCosPartial lam b k q₂.1) =
                  (lam ^ k)⁻¹ * ((q₁.2 - q₂.2) -
                    (weierstrassCosPartial lam b k q₁.1 -
                      weierstrassCosPartial lam b k q₂.1)) by ring, abs_mul]
          _ ≤ |(lam ^ k)⁻¹| * (|q₁.2 - q₂.2| +
                |weierstrassCosPartial lam b k q₁.1 - weierstrassCosPartial lam b k q₂.1|) := by
              gcongr; exact abs_sub _ _
          _ ≤ |(lam ^ k)⁻¹| * (dist q₁ q₂ + (C : ℝ) * dist q₁ q₂) := by gcongr
          _ = (|(lam ^ k)⁻¹| * (1 + (C : ℝ))) * dist q₁ q₂ := by ring
    have hpull : Ψ '' (Φ '' G (m : ℝ) ((m : ℝ) + 1)) = G (m : ℝ) ((m : ℝ) + 1) := by
      ext p
      refine ⟨?_, fun hp ↦ ⟨Φ p, ⟨p, hp, rfl⟩, hleft p⟩⟩
      rintro ⟨q, ⟨p', hp', rfl⟩, rfl⟩
      rwa [hleft p']
    calc
      dimH (G 0 1) = dimH (G (m : ℝ) ((m : ℝ) + 1)) :=
        (dimH_graph_weierstrassCos_Icc_int_unit lam b m).symm
      _ = dimH (Ψ '' (Φ '' G (m : ℝ) ((m : ℝ) + 1))) := by rw [hpull]
      _ ≤ dimH (Φ '' G (m : ℝ) ((m : ℝ) + 1)) := hΨ_lip.dimH_image_le _
      _ ≤ dimH (G a c) := dimH_mono himg_sub
  exact (le_antisymm hupper hlower).trans (shen_dimH_graph_weierstrassCos hb hlo hhi)

/-- Hausdorff dimension of any nonzero affinely rescaled graph
`{(x, d * weierstrassCos lam b (c * x)) | x ∈ [a, e]}` (`c ≠ 0`, `d ≠ 0`, `a < e`) when
`2 ≤ b` and `b⁻¹ < lam < 1`. -/
@[megatheorem_corollary]
theorem dimH_graph_weierstrassCos_scaled_Icc {b : ℕ} (hb : 2 ≤ b) {lam : ℝ}
    (hlo : (b : ℝ)⁻¹ < lam) (hhi : lam < 1) {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    {a e : ℝ} (hae : a < e) :
    dimH {p : ℝ × ℝ | p.1 ∈ Set.Icc a e ∧ p.2 = d * weierstrassCos lam b (c * p.1)} =
      ENNReal.ofReal (2 + Real.log lam / Real.log (b : ℝ)) := by
  let T : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun p ↦ (c * p.1, d⁻¹ * p.2)
      invFun := fun q ↦ (c⁻¹ * q.1, d * q.2)
      left_inv := fun p ↦ Prod.ext (inv_mul_cancel_left₀ hc p.1) (mul_inv_cancel_left₀ hd p.2)
      right_inv := fun q ↦
        Prod.ext (mul_inv_cancel_left₀ hc q.1) (inv_mul_cancel_left₀ hd q.2)
      map_add' := fun p q ↦ Prod.ext (mul_add c p.1 q.1) (mul_add d⁻¹ p.2 q.2)
      map_smul' := fun r p ↦ by ext <;> simp <;> ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let u₀ : ℝ := min (c * a) (c * e)
  let u₁ : ℝ := max (c * a) (c * e)
  have hu : u₀ < u₁ := by
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · have hca : c * e < c * a := mul_lt_mul_of_neg_left hae hc_neg
      simpa [u₀, u₁, min_eq_right hca.le, max_eq_left hca.le] using hca
    · have hca : c * a < c * e := mul_lt_mul_of_pos_left hae hc_pos
      simpa [u₀, u₁, min_eq_left hca.le, max_eq_right hca.le] using hca
  have hIcc_iff : ∀ x : ℝ, x ∈ Set.Icc a e ↔ c * x ∈ Set.Icc u₀ u₁ := fun x ↦ by
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · have hca : c * e ≤ c * a := (mul_lt_mul_of_neg_left hae hc_neg).le
      simp only [u₀, u₁, min_eq_right hca, max_eq_left hca, Set.mem_Icc]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨mul_le_mul_of_nonpos_left h2 hc_neg.le,
          mul_le_mul_of_nonpos_left h1 hc_neg.le⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
      · by_contra! hlt
        exact (mul_lt_mul_of_neg_left hlt hc_neg).not_ge h2
      · by_contra! hlt
        exact (mul_lt_mul_of_neg_left hlt hc_neg).not_ge h1
    · have hca : c * a ≤ c * e := (mul_lt_mul_of_pos_left hae hc_pos).le
      simp only [u₀, u₁, min_eq_left hca, max_eq_right hca, Set.mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨mul_le_mul_of_nonneg_left h1 hc_pos.le,
          mul_le_mul_of_nonneg_left h2 hc_pos.le⟩,
        fun ⟨h1, h2⟩ ↦ ⟨(mul_le_mul_iff_right₀ hc_pos).mp h1,
          (mul_le_mul_iff_right₀ hc_pos).mp h2⟩⟩
  have himg :
      T '' {p : ℝ × ℝ | p.1 ∈ Set.Icc a e ∧ p.2 = d * weierstrassCos lam b (c * p.1)} =
        {q : ℝ × ℝ | q.1 ∈ Set.Icc u₀ u₁ ∧ q.2 = weierstrassCos lam b q.1} := by
    ext q
    constructor
    · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
      refine ⟨(hIcc_iff p.1).mp hp1, ?_⟩
      change d⁻¹ * p.2 = weierstrassCos lam b (c * p.1)
      rw [hp2, inv_mul_cancel_left₀ hd]
    · rintro ⟨hq1, hq2⟩
      refine ⟨(c⁻¹ * q.1, d * q.2), ⟨(hIcc_iff (c⁻¹ * q.1)).mpr ?_, ?_⟩, ?_⟩
      · rwa [mul_inv_cancel_left₀ hc]
      · rw [mul_inv_cancel_left₀ hc, hq2]
      · exact T.apply_symm_apply q
  rw [← T.dimH_image, himg]
  exact dimH_graph_weierstrassCos_Icc hb hlo hhi hu

/-- Complex-plane form of `dimH_graph_weierstrassCos_scaled_Icc`: the embedded curve
`{z : ℂ | z.re ∈ [a, e] ∧ z.im = d * weierstrassCos lam b (c * z.re)}` (`c ≠ 0`, `d ≠ 0`,
`a < e`) has Hausdorff dimension `2 + Real.log lam / Real.log b` when `2 ≤ b` and
`b⁻¹ < lam < 1`. -/
@[megatheorem_corollary]
theorem dimH_graph_weierstrassCos_scaled_Icc_complex {b : ℕ} (hb : 2 ≤ b) {lam : ℝ}
    (hlo : (b : ℝ)⁻¹ < lam) (hhi : lam < 1) {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    {a e : ℝ} (hae : a < e) :
    dimH {z : ℂ | z.re ∈ Set.Icc a e ∧ z.im = d * weierstrassCos lam b (c * z.re)} =
      ENNReal.ofReal (2 + Real.log lam / Real.log (b : ℝ)) := by
  have himg :
      Complex.equivRealProdCLM ''
          {z : ℂ | z.re ∈ Set.Icc a e ∧ z.im = d * weierstrassCos lam b (c * z.re)} =
        {p : ℝ × ℝ | p.1 ∈ Set.Icc a e ∧ p.2 = d * weierstrassCos lam b (c * p.1)} := by
    ext p
    constructor
    · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
      exact ⟨hz1, hz2⟩
    · rintro ⟨hp1, hp2⟩
      refine ⟨Complex.equivRealProdCLM.symm p, ⟨?_, ?_⟩,
        Complex.equivRealProdCLM.apply_symm_apply p⟩
      · simpa using hp1
      · simpa using hp2
  rw [← Complex.equivRealProdCLM.dimH_image, himg]
  exact dimH_graph_weierstrassCos_scaled_Icc hb hlo hhi hc hd hae

end Real
