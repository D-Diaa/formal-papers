/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Geometry.Diffeomorphism.Group

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Holder.JetBounds
import TauCeti.Analysis.Normed.Operator.Holder

/-!
# Local Hölder Continuity and $C^{k,\alpha}$ Diffeomorphism Subgroups

This module develops local $\alpha$-Hölder continuity (`PaperLib.IsLocallyHolder`), local
$C^{k,\alpha}$ regularity (`PaperLib.ContDiffHolder`) for maps between real normed spaces,
the $C^{k,\alpha}$ self-diffeomorphism subgroup `PaperLib.Diffeomorph.holderSubgroup` of
`E ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E` for $k \ge 1$ and $0 \le \alpha \le 1$, and the strict
filtration of $\mathrm{Diff}^{1,\alpha}(\mathbb{R})$ witnessed by the explicit two-sided cusp
diffeomorphisms $x \mapsto x + x |x|^\alpha$. All results are proved under standard Lean
axioms.

## Main definitions

- `PaperLib.IsLocallyHolder`: local $\alpha$-Hölder continuity on metric balls.
- `PaperLib.ContDiffHolder`: local $C^{k,\alpha}$ maps between real normed spaces ($C^k$ maps
  whose $k$-th iterated Fréchet derivative is locally $\alpha$-Hölder).
- `PaperLib.Diffeomorph.holderSubgroup`: the $C^{k,\alpha}$ subgroup of the $C^k$
  self-diffeomorphism group `E ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E` for $1 \le k$ and $\alpha \le 1$.
- `PaperLib.Diffeomorph.castLeHom`: the injective forgetful homomorphism across
  differentiability orders $k \le m$ in $\mathbb{N}_{\infty,\omega}$.
- `PaperLib.Diffeomorph.realCuspDiffeomorph`: explicit two-sided cusp self-diffeomorphisms
  $x \mapsto x + x |x|^\alpha$ on $\mathbb{R}$ for $\alpha > 0$.

## Main results

- `PaperLib.isLocallyHolder_def`, `PaperLib.isLocallyHolder_iff`,
  `PaperLib.isLocallyHolder_iff_nhds`, `PaperLib.isLocallyHolder_iff_isOpen`,
  `PaperLib.HolderWith.isLocallyHolder`, `PaperLib.isLocallyHolder_const`,
  `PaperLib.Continuous.isLocallyHolder_zero`, `PaperLib.IsLocallyHolder.continuous`,
  `PaperLib.IsLocallyHolder.mono_exponent`, `PaperLib.LocallyLipschitz.isLocallyHolder`,
  `PaperLib.IsLocallyHolder.exists_holderWith_of_eq_const_compl_compact`,
  `PaperLib.IsLocallyHolder.add`, `PaperLib.IsLocallyHolder.neg`,
  `PaperLib.IsLocallyHolder.sub`, `PaperLib.IsLocallyHolder.comp_locallyLipschitz`,
  `PaperLib.LocallyLipschitz.comp_isLocallyHolder`,
  `PaperLib.ContinuousLinearMap.isLocallyHolder_bilinear`:
  metric-ball, neighborhood, and open-neighborhood characterizations, compact-support
  globalization, and algebraic, Lipschitz-composition, and bilinear closure.
- `PaperLib.contDiffHolder_def`, `PaperLib.contDiffHolder_iff`,
  `PaperLib.ContDiffHolder.contDiff`, `PaperLib.ContDiffHolder.isLocallyHolder_iteratedFDeriv`,
  `PaperLib.contDiffHolder_zero_iff`, `PaperLib.contDiffHolder_zero_iff_isLocallyHolder`,
  `PaperLib.contDiffHolder_zero_exponent_iff`, `PaperLib.contDiffHolder_succ_iff`,
  `PaperLib.ContDiff.contDiffHolder_zero`, `PaperLib.ContDiff.contDiffHolder_of_succ`,
  `PaperLib.ContDiffHolder.mono_exponent`, `PaperLib.ContDiffHolder.of_succ`,
  `PaperLib.ContDiffHolder.add`, `PaperLib.ContDiffHolder.neg`,
  `PaperLib.ContDiffHolder.sub`, `PaperLib.ContinuousLinearMap.comp_contDiffHolder`,
  `PaperLib.ContinuousLinearMap.contDiffHolder_bilinear`, `PaperLib.ContDiffHolder.comp`,
  `PaperLib.Diffeomorph.contDiffHolder_symm`:
  recursive `fderiv` characterization, linear/bilinear/composition closure, and
  completeness-free diffeomorphism inversion closure.
- `PaperLib.Diffeomorph.holderSubgroup_def`, `PaperLib.Diffeomorph.mem_holderSubgroup_iff`,
  `PaperLib.Diffeomorph.mem_holderSubgroup_iff_contDiffHolder`,
  `PaperLib.Diffeomorph.isLocallyHolder_iteratedFDeriv_symm_iff`,
  `PaperLib.Diffeomorph.holderSubgroup_zero`, `PaperLib.Diffeomorph.holderSubgroup_antitone`,
  `PaperLib.Diffeomorph.forall_mem_holderSubgroup_iff_closure`,
  `PaperLib.Diffeomorph.castLeHom_apply`, `PaperLib.Diffeomorph.castLeHom_injective`,
  `PaperLib.Diffeomorph.castLeHom_mem_holderSubgroup`:
  subgroup membership, exponent monotonicity, generating-set criterion, and forgetful
  inclusions for $k + 1 \le m$.
- `PaperLib.Diffeomorph.realCuspDiffeomorph_apply`,
  `PaperLib.Diffeomorph.deriv_realCuspDiffeomorph`,
  `PaperLib.Diffeomorph.realCuspDiffeomorph_mem_holderSubgroup`,
  `PaperLib.Diffeomorph.realCuspDiffeomorph_notMem_holderSubgroup`,
  `PaperLib.Diffeomorph.holderSubgroup_strictAnti_real`:
  strict separation $\mathrm{Diff}^{1,\beta}(\mathbb{R}) < \mathrm{Diff}^{1,\alpha}(\mathbb{R})$
  for $0 < \alpha < \beta \le 1$.

## References

- S. Kim and T. Koberda, *Structure and Regularity of Group Actions on One-Manifolds*,
  Springer International Publishing, 2021, doi:10.1007/978-3-030-89006-3,
  ISBN 978-3-030-89005-6.
- A. Navas, *Groups of Circle Diffeomorphisms*, Chicago Lectures in Mathematics, University of
  Chicago Press, Chicago, 2011, doi:10.7208/chicago/9780226569505.001.0001,
  ISBN 978-0-226-56951-2.

## Tags

local Holder continuity, ContDiffHolder, diffeomorphism group, Holder filtration
-/

public section

open Set Filter Topology
open scoped NNReal ENNReal Manifold ContDiff

namespace PaperLib

/-! ### Local Hölder Continuity -/

section PseudoMetricSpace

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A map `f : X → Y` between pseudometric spaces is locally `α`-Hölder continuous if every
point admits an open metric ball on which `f` is `α`-Hölder continuous with some constant. -/
def IsLocallyHolder (α : ℝ≥0) (f : X → Y) : Prop :=
  ∀ x : X, ∃ r > 0, ∃ C : ℝ≥0, HolderOnWith C α f (Metric.ball x r)

/-- Defining formula for `IsLocallyHolder`. -/
theorem isLocallyHolder_def (α : ℝ≥0) (f : X → Y) :
    IsLocallyHolder α f =
      ∀ x : X, ∃ r > 0, ∃ C : ℝ≥0, HolderOnWith C α f (Metric.ball x r) := by
  rfl

/-- Local `α`-Hölder continuity in terms of open metric balls. -/
@[grind =]
theorem isLocallyHolder_iff {α : ℝ≥0} {f : X → Y} :
    IsLocallyHolder α f ↔
      ∀ x : X, ∃ r > 0, ∃ C : ℝ≥0, HolderOnWith C α f (Metric.ball x r) := Iff.rfl

/-- Local `α`-Hölder continuity is equivalent to having an `α`-Hölder bound on some neighborhood
of every point. -/
theorem isLocallyHolder_iff_nhds {α : ℝ≥0} {f : X → Y} :
    IsLocallyHolder α f ↔ ∀ x : X, ∃ s ∈ 𝓝 x, ∃ C : ℝ≥0, HolderOnWith C α f s := by
  refine ⟨fun hf x ↦ ?_, fun hf x ↦ ?_⟩
  · obtain ⟨r, hr, C, hC⟩ := hf x
    exact ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, C, hC⟩
  · obtain ⟨s, hs, C, hC⟩ := hf x
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
    exact ⟨r, hr, C, hC.mono hrs⟩

/-- Local `α`-Hölder continuity is equivalent to having an `α`-Hölder bound on some open
neighborhood of every point. -/
theorem isLocallyHolder_iff_isOpen {α : ℝ≥0} {f : X → Y} :
    IsLocallyHolder α f ↔
      ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ C : ℝ≥0, HolderOnWith C α f U := by
  refine ⟨fun hf x ↦ ?_, fun hf ↦ isLocallyHolder_iff_nhds.mpr fun x ↦ ?_⟩
  · obtain ⟨r, hr, C, hC⟩ := hf x
    exact ⟨Metric.ball x r, Metric.isOpen_ball, Metric.mem_ball_self hr, C, hC⟩
  · obtain ⟨U, hU, hxU, C, hC⟩ := hf x
    exact ⟨U, hU.mem_nhds hxU, C, hC⟩

/-- Every globally `α`-Hölder map is locally `α`-Hölder. -/
theorem HolderWith.isLocallyHolder {C α : ℝ≥0} {f : X → Y} (hf : HolderWith C α f) :
    IsLocallyHolder α f :=
  fun x ↦ ⟨1, one_pos, C, hf.holderOnWith (Metric.ball x 1)⟩

/-- Constant maps are locally `α`-Hölder for every exponent `α`. -/
theorem isLocallyHolder_const (α : ℝ≥0) (c : Y) : IsLocallyHolder α (fun _ : X ↦ c) :=
  HolderWith.isLocallyHolder (HolderWith.const (C := 0))

/-- Every continuous map between pseudometric spaces is locally `0`-Hölder. -/
theorem Continuous.isLocallyHolder_zero {f : X → Y} (hf : Continuous f) :
    IsLocallyHolder 0 f := fun x ↦ by
  obtain ⟨r, hr, hrs⟩ :=
    Metric.mem_nhds_iff.mp (hf.continuousAt (Metric.ball_mem_nhds (f x) one_pos))
  refine ⟨r, hr, 2, HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
  simp only [NNReal.coe_zero, Real.rpow_zero, mul_one, NNReal.coe_ofNat]
  linarith [dist_triangle_right (f y) (f z) (f x), Metric.mem_ball.mp (hrs hy),
    Metric.mem_ball.mp (hrs hz)]

/-- A locally `α`-Hölder map with positive exponent `0 < α` is continuous. -/
theorem IsLocallyHolder.continuous {α : ℝ≥0} {f : X → Y} (hf : IsLocallyHolder α f)
    (hα : 0 < α) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x ↦ by
    obtain ⟨r, hr, C, hC⟩ := hf x
    exact (hC.continuousOn hα).continuousAt (Metric.ball_mem_nhds x hr)

/-- Local Hölder continuity is downward-closed in the Hölder exponent. -/
theorem IsLocallyHolder.mono_exponent {α β : ℝ≥0} {f : X → Y} (hf : IsLocallyHolder α f)
    (hβα : β ≤ α) : IsLocallyHolder β f := fun x ↦ by
  obtain ⟨r, hr, C, hC⟩ := hf x
  set D : ℝ≥0 := 2 * r.toNNReal
  refine ⟨r, hr, C * D ^ (α - β : ℝ), hC.of_le (fun y hy z hz ↦ ?_) hβα⟩
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  have hD : (D : ℝ) = 2 * r := by
    simp only [D, NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal r hr.le]
  linarith [dist_triangle_right y z x, Metric.mem_ball.mp hy, Metric.mem_ball.mp hz]

/-- Every locally Lipschitz map is locally `α`-Hölder for every `α ≤ 1`. -/
theorem LocallyLipschitz.isLocallyHolder {α : ℝ≥0} {f : X → Y} (hf : LocallyLipschitz f)
    (hα : α ≤ 1) : IsLocallyHolder α f := by
  refine IsLocallyHolder.mono_exponent (fun x ↦ ?_) hα
  obtain ⟨K, t, ht, hL⟩ := hf x
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.mp ht
  exact ⟨r, hr, K, (hL.mono hrt).holderOnWith⟩

/-- Precomposing a locally `α`-Hölder map with a locally Lipschitz map preserves local
`α`-Hölder continuity. -/
theorem IsLocallyHolder.comp_locallyLipschitz {Z : Type*} [PseudoMetricSpace Z] {α : ℝ≥0}
    {g : Y → Z} {f : X → Y} (hg : IsLocallyHolder α g) (hf : LocallyLipschitz f) :
    IsLocallyHolder α (g ∘ f) := by
  rw [isLocallyHolder_iff_nhds] at hg ⊢
  intro x
  obtain ⟨Kf, t, ht, hfL⟩ := hf x
  obtain ⟨u, hu, Cg, hgH⟩ := hg (f x)
  refine ⟨t ∩ f ⁻¹' u, inter_mem ht (hf.continuous.continuousAt hu), Cg * Kf ^ (α : ℝ), ?_⟩
  simpa only [mul_one] using hgH.comp (hfL.holderOnWith.mono inter_subset_left)
    ((mapsTo_preimage f u).mono_left inter_subset_right)

/-- Postcomposing a continuous locally `α`-Hölder map with a locally Lipschitz map preserves local
`α`-Hölder continuity. -/
theorem LocallyLipschitz.comp_isLocallyHolder {Z : Type*} [PseudoMetricSpace Z] {α : ℝ≥0}
    {g : Y → Z} {f : X → Y} (hg : LocallyLipschitz g) (hf_cont : Continuous f)
    (hf : IsLocallyHolder α f) : IsLocallyHolder α (g ∘ f) := by
  rw [isLocallyHolder_iff_nhds] at hf ⊢
  intro x
  obtain ⟨t, ht, Cf, hfH⟩ := hf x
  obtain ⟨Kg, u, hu, hgL⟩ := hg (f x)
  refine ⟨t ∩ f ⁻¹' u, inter_mem ht (hf_cont.continuousAt hu),
    Kg * Cf ^ ((1 : ℝ≥0) : ℝ), ?_⟩
  simpa only [one_mul] using hgL.holderOnWith.comp (hfH.mono inter_subset_left)
    ((mapsTo_preimage f u).mono_left inter_subset_right)

end PseudoMetricSpace

section SeminormedAddCommGroup

variable {X Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y]

/-- A locally `α`-Hölder map into a seminormed group that is constant outside a compact set is
globally `α`-Hölder. -/
theorem IsLocallyHolder.exists_holderWith_of_eq_const_compl_compact {α : ℝ≥0} {f : X → Y}
    {K : Set X} {c : Y} (hf : IsLocallyHolder α f) (hK : IsCompact K)
    (hc : ∀ x, x ∉ K → f x = c) : ∃ C : ℝ≥0, HolderWith C α f := by
  let g : X → Y := fun x ↦ f x - c
  have hdist : ∀ x y : X, dist (g x) (g y) = dist (f x) (f y) := fun x y ↦ by
    simp only [g, dist_eq_norm, sub_sub_sub_cancel_right]
  have hgK : ∀ x ∈ K, ∃ r > 0, ∃ L : ℝ≥0, HolderOnWith L α g (Metric.ball x r) := fun x _ ↦ by
    obtain ⟨r, hr, L, hL⟩ := hf x
    exact ⟨r, hr, L, HolderOnWith.of_dist_le fun y hy z hz ↦
      (hdist y z).trans_le (hL.dist_le hy hz)⟩
  obtain ⟨δ, hδ, L, M, hLg, hMg⟩ := hK.exists_holderOnWith_thickening_and_norm_le hgK
  have hg0 : ∀ x, x ∉ K → g x = 0 := fun x hx ↦ sub_eq_zero.mpr (hc x hx)
  have hKthick : K ⊆ Metric.thickening δ K := fun x hx ↦
    Metric.mem_thickening_iff.mpr ⟨x, hx, by simpa only [dist_self] using hδ⟩
  have hM_all : ∀ y : X, ‖g y‖ ≤ M := fun y ↦ by
    by_cases hy : y ∈ Metric.thickening δ K
    · exact hMg y hy
    · simp [hg0 y fun h ↦ hy (hKthick h)]
  set δ' : ℝ≥0 := δ.toNNReal
  have hg_univ : HolderOnWith (L + 2 * M * δ' ^ (-(α : ℝ))) α g univ := by
    refine HolderOnWith.of_dist_lt_of_dist_le (Real.toNNReal_pos.mpr hδ)
      (fun x _ y _ hxy ↦ ?_) fun x _ y _ ↦ ?_
    · rw [Real.coe_toNNReal δ hδ.le] at hxy
      by_cases hx : x ∈ K
      · exact hLg.dist_le (hKthick hx)
          (Metric.mem_thickening_iff.mpr ⟨x, hx, by simpa only [dist_comm] using hxy⟩)
      · by_cases hy : y ∈ K
        · exact hLg.dist_le (Metric.mem_thickening_iff.mpr ⟨y, hy, hxy⟩) (hKthick hy)
        · simp only [hg0 x hx, hg0 y hy, dist_self]; positivity
    · push_cast; linarith [dist_le_norm_add_norm (g x) (g y), hM_all x, hM_all y]
  exact ⟨L + 2 * M * δ' ^ (-(α : ℝ)), holderOnWith_univ.mp <|
    HolderOnWith.of_dist_le fun x hx y hy ↦ (hdist x y).symm.trans_le (hg_univ.dist_le hx hy)⟩

/-- The sum of two locally `α`-Hölder maps into a seminormed group is locally `α`-Hölder. -/
theorem IsLocallyHolder.add {α : ℝ≥0} {f g : X → Y} (hf : IsLocallyHolder α f)
    (hg : IsLocallyHolder α g) : IsLocallyHolder α (f + g) := fun x ↦ by
  obtain ⟨r₁, hr₁, C₁, h₁⟩ := hf x
  obtain ⟨r₂, hr₂, C₂, h₂⟩ := hg x
  exact ⟨min r₁ r₂, lt_min hr₁ hr₂, C₁ + C₂,
    (h₁.mono (Metric.ball_subset_ball (min_le_left r₁ r₂))).add
      (h₂.mono (Metric.ball_subset_ball (min_le_right r₁ r₂)))⟩

/-- The negation of a locally `α`-Hölder map into a seminormed group is locally `α`-Hölder. -/
theorem IsLocallyHolder.neg {α : ℝ≥0} {f : X → Y} (hf : IsLocallyHolder α f) :
    IsLocallyHolder α (-f) := fun x ↦ by
  obtain ⟨r, hr, C, hC⟩ := hf x
  refine ⟨r, hr, C, HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
  simpa only [Pi.neg_apply, dist_neg_neg] using hC.dist_le hy hz

/-- The difference of two locally `α`-Hölder maps into a seminormed group is locally
`α`-Hölder. -/
theorem IsLocallyHolder.sub {α : ℝ≥0} {f g : X → Y} (hf : IsLocallyHolder α f)
    (hg : IsLocallyHolder α g) : IsLocallyHolder α (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

end SeminormedAddCommGroup

private lemma norm_le_of_holderOnWith_ball {X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] {C α : ℝ≥0} {f : X → E} {x y : X} {r : ℝ} (hr : 0 < r)
    (hf : HolderOnWith C α f (Metric.ball x r)) (hy : y ∈ Metric.ball x r) :
    ‖f y‖ ≤ (‖f x‖₊ + C * r.toNNReal ^ (α : ℝ) : ℝ≥0) := by
  calc ‖f y‖ ≤ ‖f x‖ + dist (f y) (f x) := by
        linarith [norm_le_norm_add_norm_sub' (f y) (f x), dist_eq_norm (f y) (f x)]
    _ ≤ ‖f x‖ + C * r ^ (α : ℝ) := by gcongr; exact hf.dist_le_mul_rpow_of_mem_ball hy
    _ = _ := by
        simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_rpow,
          Real.coe_toNNReal r hr.le, coe_nnNorm]

/-- Pointwise pairing of two locally `α`-Hölder maps under a continuous bilinear map is locally
`α`-Hölder. -/
theorem ContinuousLinearMap.isLocallyHolder_bilinear {X E₁ E₂ F : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁] [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (B : E₁ →L[ℝ] E₂ →L[ℝ] F) {α : ℝ≥0}
    {f₁ : X → E₁} {f₂ : X → E₂} (hf₁ : IsLocallyHolder α f₁) (hf₂ : IsLocallyHolder α f₂) :
    IsLocallyHolder α (fun x ↦ B (f₁ x) (f₂ x)) := fun x ↦ by
  obtain ⟨r₁, hr₁, C₁, h₁⟩ := hf₁ x
  obtain ⟨r₂, hr₂, C₂, h₂⟩ := hf₂ x
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, _, B.holderOnWith_comp₂
    (h₁.mono (Metric.ball_subset_ball (min_le_left r₁ r₂)))
    (h₂.mono (Metric.ball_subset_ball (min_le_right r₁ r₂)))
    (fun y hy ↦ norm_le_of_holderOnWith_ball hr₁ h₁
      (Metric.ball_subset_ball (min_le_left r₁ r₂) hy))
    (fun y hy ↦ norm_le_of_holderOnWith_ball hr₂ h₂
      (Metric.ball_subset_ball (min_le_right r₁ r₂) hy))⟩

/-! ### Local $C^{k,\alpha}$ Maps Between Real Normed Spaces -/

section ContDiffHolder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map `f : E → F` between real normed spaces is locally `C^{k,α}` if it is `C^k` smooth and
its `k`-th iterated Fréchet derivative is locally `α`-Hölder continuous. -/
def ContDiffHolder (k : ℕ) (α : ℝ≥0) (f : E → F) : Prop :=
  ContDiff ℝ k f ∧ IsLocallyHolder α (iteratedFDeriv ℝ k f)

/-- Defining formula for `ContDiffHolder`. -/
theorem contDiffHolder_def (k : ℕ) (α : ℝ≥0) (f : E → F) :
    ContDiffHolder k α f =
      (ContDiff ℝ k f ∧ IsLocallyHolder α (iteratedFDeriv ℝ k f)) := by
  rfl

@[simp, grind =]
theorem contDiffHolder_iff {k : ℕ} {α : ℝ≥0} {f : E → F} :
    ContDiffHolder k α f ↔
      ContDiff ℝ k f ∧ IsLocallyHolder α (iteratedFDeriv ℝ k f) := Iff.rfl

/-- Underlying `C^k` smoothness of a `ContDiffHolder k α` map. -/
theorem ContDiffHolder.contDiff {k : ℕ} {α : ℝ≥0} {f : E → F}
    (hf : ContDiffHolder k α f) : ContDiff ℝ k f := hf.1

/-- Local `α`-Hölder continuity of the `k`-th iterated Fréchet derivative of a
`ContDiffHolder k α` map. -/
theorem ContDiffHolder.isLocallyHolder_iteratedFDeriv {k : ℕ} {α : ℝ≥0} {f : E → F}
    (hf : ContDiffHolder k α f) : IsLocallyHolder α (iteratedFDeriv ℝ k f) := hf.2

/-- At order zero, `ContDiffHolder 0 α f` is equivalent to continuity together with local
`α`-Hölder continuity of `f`. -/
theorem contDiffHolder_zero_iff {α : ℝ≥0} {f : E → F} :
    ContDiffHolder 0 α f ↔ Continuous f ∧ IsLocallyHolder α f := by
  rw [contDiffHolder_iff, show ContDiff ℝ (0 : ℕ) f ↔ Continuous f by simp]
  refine and_congr_right' ?_
  simp_rw [isLocallyHolder_iff, TauCeti.holderOnWith_iteratedFDeriv_zero_iff]

/-- Recursive characterization of `ContDiffHolder (j + 1) α f` via differentiability and
`ContDiffHolder j α (fderiv ℝ f)`. -/
theorem contDiffHolder_succ_iff {j : ℕ} {α : ℝ≥0} {f : E → F} :
    ContDiffHolder (j + 1) α f ↔
      Differentiable ℝ f ∧ ContDiffHolder j α (fderiv ℝ f) := by
  rw [contDiffHolder_iff, contDiffHolder_iff]
  have hcast : ((j + 1 : ℕ) : ℕ∞ω) = (j : ℕ∞ω) + 1 := by push_cast; rfl
  have hcd : ContDiff ℝ (j + 1 : ℕ) f ↔
      Differentiable ℝ f ∧ ContDiff ℝ j (fderiv ℝ f) := by
    rw [hcast, contDiff_succ_iff_fderiv]; simp
  have hhol : IsLocallyHolder α (iteratedFDeriv ℝ (j + 1) f) ↔
      IsLocallyHolder α (iteratedFDeriv ℝ j (fderiv ℝ f)) := by
    simp_rw [isLocallyHolder_iff, TauCeti.holderOnWith_iteratedFDeriv_succ_iff]
  rw [hcd, hhol, and_assoc]

/-- Every `C^k` map is locally `C^{k,0}`. -/
theorem ContDiff.contDiffHolder_zero {k : ℕ} {f : E → F} (hf : ContDiff ℝ k f) :
    ContDiffHolder k 0 f :=
  ⟨hf, Continuous.isLocallyHolder_zero (hf.continuous_iteratedFDeriv le_rfl)⟩

/-- At Hölder exponent `0`, `ContDiffHolder k 0 f` is equivalent to `ContDiff ℝ k f`. -/
theorem contDiffHolder_zero_exponent_iff {k : ℕ} {f : E → F} :
    ContDiffHolder k 0 f ↔ ContDiff ℝ k f :=
  ⟨ContDiffHolder.contDiff, ContDiff.contDiffHolder_zero⟩

/-- For positive exponent `0 < α`, `ContDiffHolder 0 α f` is equivalent to local `α`-Hölder
continuity of `f`. -/
theorem contDiffHolder_zero_iff_isLocallyHolder {α : ℝ≥0} {f : E → F} (hα : 0 < α) :
    ContDiffHolder 0 α f ↔ IsLocallyHolder α f :=
  contDiffHolder_zero_iff.trans ⟨And.right, fun hf ↦ ⟨hf.continuous hα, hf⟩⟩

/-- Every `C^{k+1}` map is locally `C^{k,α}` for all `α ≤ 1`. -/
theorem ContDiff.contDiffHolder_of_succ {k : ℕ} {α : ℝ≥0} {f : E → F}
    (hf : ContDiff ℝ (k + 1) f) (hα : α ≤ 1) : ContDiffHolder k α f :=
  ⟨hf.of_le (by exact_mod_cast Nat.le_succ k),
    LocallyLipschitz.isLocallyHolder
      (hf.iteratedFDeriv_right (by exact_mod_cast (Nat.add_comm 1 k).le) :
        ContDiff ℝ 1 _).locallyLipschitz hα⟩

/-- `ContDiffHolder` is downward-closed in the Hölder exponent. -/
theorem ContDiffHolder.mono_exponent {k : ℕ} {α β : ℝ≥0} {f : E → F}
    (hf : ContDiffHolder k α f) (hβα : β ≤ α) : ContDiffHolder k β f :=
  ⟨hf.contDiff, hf.isLocallyHolder_iteratedFDeriv.mono_exponent hβα⟩

/-- For `α ≤ 1`, a locally `C^{k+1,α}` map is locally `C^{k,α}`. -/
theorem ContDiffHolder.of_succ {k : ℕ} {α : ℝ≥0} {f : E → F}
    (hf : ContDiffHolder (k + 1) α f) (hα : α ≤ 1) : ContDiffHolder k α f :=
  ContDiff.contDiffHolder_of_succ hf.contDiff hα

/-- The sum of two locally `C^{k,α}` maps is locally `C^{k,α}`. -/
theorem ContDiffHolder.add {k : ℕ} {α : ℝ≥0} {f g : E → F} (hf : ContDiffHolder k α f)
    (hg : ContDiffHolder k α g) : ContDiffHolder k α (f + g) := by
  refine ⟨hf.contDiff.add hg.contDiff, ?_⟩
  rw [iteratedFDeriv_add hf.contDiff hg.contDiff]
  exact hf.isLocallyHolder_iteratedFDeriv.add hg.isLocallyHolder_iteratedFDeriv

/-- The negation of a locally `C^{k,α}` map is locally `C^{k,α}`. -/
theorem ContDiffHolder.neg {k : ℕ} {α : ℝ≥0} {f : E → F} (hf : ContDiffHolder k α f) :
    ContDiffHolder k α (-f) := by
  refine ⟨hf.contDiff.neg, ?_⟩
  rw [show iteratedFDeriv ℝ k (-f) = -iteratedFDeriv ℝ k f from
    funext fun _ ↦ iteratedFDeriv_neg_apply]
  exact hf.isLocallyHolder_iteratedFDeriv.neg

/-- The difference of two locally `C^{k,α}` maps is locally `C^{k,α}`. -/
theorem ContDiffHolder.sub {k : ℕ} {α : ℝ≥0} {f g : E → F} (hf : ContDiffHolder k α f)
    (hg : ContDiffHolder k α g) : ContDiffHolder k α (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

end ContDiffHolder

/-- Postcomposing a locally `C^{k,α}` map with a continuous linear map yields a locally `C^{k,α}`
map. -/
theorem ContinuousLinearMap.comp_contDiffHolder
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {k : ℕ} {α : ℝ≥0} {f : E → F} (hf : ContDiffHolder k α f) :
    ContDiffHolder k α (L ∘ f) := by
  refine ⟨L.contDiff.comp hf.contDiff, ?_⟩
  let M := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ E) F G L
  rw [show iteratedFDeriv ℝ k (L ∘ f) = M ∘ iteratedFDeriv ℝ k f from
    funext fun _ ↦ L.iteratedFDeriv_comp_left hf.contDiff.contDiffAt le_rfl]
  exact LocallyLipschitz.comp_isLocallyHolder M.lipschitzWith.locallyLipschitz
    (hf.contDiff.continuous_iteratedFDeriv le_rfl) hf.isLocallyHolder_iteratedFDeriv

private theorem contDiffHolder_comp_linearIsometryEquiv
    {E E' F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (e : E' ≃ₗᵢ[ℝ] E) (t : F ≃ₗᵢ[ℝ] F')
    {k : ℕ} {α : ℝ≥0} {f : E → F} (hf : ContDiffHolder k α f) :
    ContDiffHolder k α (t ∘ f ∘ e) := by
  refine ⟨t.contDiff.comp (hf.contDiff.comp e.contDiff), fun x ↦ ?_⟩
  obtain ⟨r, hr, C, hC⟩ := hf.2 (e x)
  have hpre : e ⁻¹' Metric.ball (e x) r = Metric.ball x r := by
    ext y; simp only [mem_preimage, Metric.mem_ball, e.dist_map]
  exact ⟨r, hr, C, hpre ▸ LinearIsometryEquiv.holderOnWith_iteratedFDeriv_comp e t f k hC⟩

private theorem contDiffHolder_bilinear_same_univ.{u}
    {E F₁ F₂ G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : F₁ →L[ℝ] F₂ →L[ℝ] G) {k : ℕ} {α : ℝ≥0}
    (hα : α ≤ 1) {f₁ : E → F₁} {f₂ : E → F₂} (hf₁ : ContDiffHolder k α f₁)
    (hf₂ : ContDiffHolder k α f₂) : ContDiffHolder k α (fun x ↦ B (f₁ x) (f₂ x)) := by
  induction k generalizing F₁ F₂ G with
  | zero =>
    rw [contDiffHolder_zero_iff] at hf₁ hf₂ ⊢
    exact ⟨(B.continuous.comp hf₁.1).clm_apply hf₂.1,
      ContinuousLinearMap.isLocallyHolder_bilinear B hf₁.2 hf₂.2⟩
  | succ j ih =>
    obtain ⟨hf₁_diff, hf₁'⟩ := contDiffHolder_succ_iff.mp hf₁
    obtain ⟨hf₂_diff, hf₂'⟩ := contDiffHolder_succ_iff.mp hf₂
    rw [contDiffHolder_succ_iff]
    refine ⟨fun x ↦ (B.hasFDerivAt_of_bilinear (hf₁_diff x).hasFDerivAt
      (hf₂_diff x).hasFDerivAt).differentiableAt, ?_⟩
    rw [show fderiv ℝ (fun x ↦ B (f₁ x) (f₂ x)) =
        (fun x ↦ B.precompR E (f₁ x) (fderiv ℝ f₂ x)) +
          (fun x ↦ B.precompL E (fderiv ℝ f₁ x) (f₂ x)) from
      funext fun x ↦ B.fderiv_of_bilinear (hf₁_diff x) (hf₂_diff x)]
    exact (ih (B.precompR E) (hf₁.of_succ hα) hf₂').add
      (ih (B.precompL E) hf₁' (hf₂.of_succ hα))

/-- Pointwise pairing of two locally `C^{k,α}` maps under a continuous bilinear map is locally
`C^{k,α}` whenever `α ≤ 1`. -/
theorem ContinuousLinearMap.contDiffHolder_bilinear.{u₁, u₂, u₃, u₄}
    {E : Type u₁} {F₁ : Type u₂} {F₂ : Type u₃} {G : Type u₄}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] G) {k : ℕ} {α : ℝ≥0} (hα : α ≤ 1)
    {f₁ : E → F₁} {f₂ : E → F₂} (hf₁ : ContDiffHolder k α f₁) (hf₂ : ContDiffHolder k α f₂) :
    ContDiffHolder k α (fun x ↦ B (f₁ x) (f₂ x)) := by
  let Eu := ULift.{max u₂ u₃ u₄, u₁} E
  let F₁u := ULift.{max u₁ u₃ u₄, u₂} F₁
  let F₂u := ULift.{max u₁ u₂ u₄, u₃} F₂
  let Gu := ULift.{max u₁ u₂ u₃, u₄} G
  let isoE : Eu ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.ulift ℝ E
  let isoF₁ : F₁u ≃ₗᵢ[ℝ] F₁ := LinearIsometryEquiv.ulift ℝ F₁
  let isoF₂ : F₂u ≃ₗᵢ[ℝ] F₂ := LinearIsometryEquiv.ulift ℝ F₂
  let isoG : Gu ≃ₗᵢ[ℝ] G := LinearIsometryEquiv.ulift ℝ G
  let Bu₀ : F₁u →L[ℝ] F₂u →L[ℝ] G :=
    ((B.comp (isoF₁ : F₁u →L[ℝ] F₁)).flip.comp (isoF₂ : F₂u →L[ℝ] F₂)).flip
  let Bu : F₁u →L[ℝ] F₂u →L[ℝ] Gu :=
    ContinuousLinearMap.compL ℝ F₁u (F₂u →L[ℝ] G) (F₂u →L[ℝ] Gu)
      (ContinuousLinearMap.compL ℝ F₂u G Gu (isoG.symm : G →L[ℝ] Gu)) Bu₀
  have hBu := contDiffHolder_bilinear_same_univ Bu hα
    (contDiffHolder_comp_linearIsometryEquiv isoE isoF₁.symm hf₁)
    (contDiffHolder_comp_linearIsometryEquiv isoE isoF₂.symm hf₂)
  have hback := contDiffHolder_comp_linearIsometryEquiv isoE.symm isoG hBu
  have heq : (isoG ∘ (fun y ↦ Bu ((isoF₁.symm ∘ f₁ ∘ isoE) y)
      ((isoF₂.symm ∘ f₂ ∘ isoE) y)) ∘ isoE.symm) = fun x ↦ B (f₁ x) (f₂ x) := by
    ext x; simp [Bu, Bu₀, isoE, isoF₁, isoF₂, isoG]
  rwa [heq] at hback

private theorem contDiffHolder_comp_succ_same_univ.{u}
    {E F G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (m : ℕ) {α : ℝ≥0} (hα : α ≤ 1) {g : F → G} {f : E → F}
    (hg : ContDiffHolder (m + 1) α g) (hf : ContDiffHolder (m + 1) α f) :
    ContDiffHolder (m + 1) α (g ∘ f) := by
  induction m generalizing E F G with
  | zero =>
    obtain ⟨hg_diff, hg'⟩ := contDiffHolder_succ_iff.mp hg
    obtain ⟨hf_diff, hf'⟩ := contDiffHolder_succ_iff.mp hf
    rw [contDiffHolder_zero_iff] at hg' hf'
    rw [contDiffHolder_succ_iff, contDiffHolder_zero_iff]
    have hfd : fderiv ℝ (g ∘ f) =
        fun x ↦ ContinuousLinearMap.compL ℝ E F G (fderiv ℝ g (f x)) (fderiv ℝ f x) :=
      funext fun x ↦ fderiv_comp x (hg_diff (f x)) (hf_diff x)
    refine ⟨hg_diff.comp hf_diff, ?_, ?_⟩
    · rw [hfd]
      exact ((ContinuousLinearMap.compL ℝ E F G).continuous.comp
        (hg'.1.comp hf_diff.continuous)).clm_apply hf'.1
    · rw [hfd]
      exact ContinuousLinearMap.isLocallyHolder_bilinear (ContinuousLinearMap.compL ℝ E F G)
        (hg'.2.comp_locallyLipschitz hf.contDiff.locallyLipschitz) hf'.2
  | succ j ih =>
    obtain ⟨hg_diff, hg'⟩ := contDiffHolder_succ_iff.mp hg
    obtain ⟨hf_diff, hf'⟩ := contDiffHolder_succ_iff.mp hf
    rw [contDiffHolder_succ_iff, show fderiv ℝ (g ∘ f) =
        fun x ↦ ContinuousLinearMap.compL ℝ E F G (fderiv ℝ g (f x)) (fderiv ℝ f x) from
      funext fun x ↦ fderiv_comp x (hg_diff (f x)) (hf_diff x)]
    exact ⟨hg_diff.comp hf_diff,
      ContinuousLinearMap.contDiffHolder_bilinear (ContinuousLinearMap.compL ℝ E F G) hα
        (ih hg' (hf.of_succ hα)) hf'⟩

/-- Composition of locally `C^{k,α}` maps between real normed spaces is locally `C^{k,α}` for
`1 ≤ k` and `α ≤ 1`. -/
theorem ContDiffHolder.comp.{u₁, u₂, u₃} {E : Type u₁} {F : Type u₂} {G : Type u₃}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {α : ℝ≥0} (hk : 1 ≤ k) (hα : α ≤ 1) {g : F → G} {f : E → F}
    (hg : ContDiffHolder k α g) (hf : ContDiffHolder k α f) :
    ContDiffHolder k α (g ∘ f) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let isoE : ULift.{max u₂ u₃, u₁} E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.ulift ℝ E
  let isoF : ULift.{max u₁ u₃, u₂} F ≃ₗᵢ[ℝ] F := LinearIsometryEquiv.ulift ℝ F
  let isoG : ULift.{max u₁ u₂, u₃} G ≃ₗᵢ[ℝ] G := LinearIsometryEquiv.ulift ℝ G
  have hcomp := contDiffHolder_comp_succ_same_univ m hα
    (contDiffHolder_comp_linearIsometryEquiv isoF isoG.symm hg)
    (contDiffHolder_comp_linearIsometryEquiv isoE isoF.symm hf)
  have hback := contDiffHolder_comp_linearIsometryEquiv isoE.symm isoG hcomp
  have heq : isoG ∘ ((isoG.symm ∘ g ∘ isoF) ∘ (isoF.symm ∘ f ∘ isoE)) ∘ isoE.symm = g ∘ f := by
    ext x; simp [isoE, isoF, isoG]
  rwa [heq] at hback

private theorem diffeomorph_fderiv_comp_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (f : E ≃ₘ^(m + 1 : ℕ)⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) (y : E) :
    (fderiv ℝ f (f.symm y)).comp (fderiv ℝ f.symm y) = ContinuousLinearMap.id ℝ E ∧
      (fderiv ℝ f.symm y).comp (fderiv ℝ f (f.symm y)) = ContinuousLinearMap.id ℝ E := by
  have h1 : (1 : ℕ∞ω) ≤ (↑(m + 1) : ℕ∞ω) := by exact_mod_cast Nat.succ_pos m
  have hf_diff : Differentiable ℝ f := (f.contDiff.of_le h1).differentiable one_ne_zero
  have hfs_diff : Differentiable ℝ f.symm := (f.symm.contDiff.of_le h1).differentiable one_ne_zero
  refine ⟨?_, ?_⟩
  · have hd := congrArg (fun u : E → E ↦ fderiv ℝ u y)
      (funext f.apply_symm_apply : (f ∘ f.symm : E → E) = fun z ↦ z)
    simpa only [fderiv_comp y (hf_diff (f.symm y)) (hfs_diff y), fderiv_fun_id] using hd
  · have hd := congrArg (fun u : E → E ↦ fderiv ℝ u (f.symm y))
      (funext f.symm_apply_apply : (f.symm ∘ f : E → E) = fun z ↦ z)
    simpa only [fderiv_comp (f.symm y) (hfs_diff (f (f.symm y))) (hf_diff (f.symm y)),
      f.apply_symm_apply, fderiv_fun_id] using hd

private theorem contDiffHolder_symm_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) {α : ℝ≥0} (hα : α ≤ 1) (f : E ≃ₘ^(m + 1 : ℕ)⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E)
    (hf : ContDiffHolder (m + 1) α f) : ContDiffHolder (m + 1) α f.symm := by
  induction m with
  | zero =>
    let B : E → (E →L[ℝ] E) := fderiv ℝ f.symm
    let A : E → (E →L[ℝ] E) := fderiv ℝ f ∘ f.symm
    have hfs1 : ContDiff ℝ 1 f.symm := by simpa using f.symm.contDiff
    have hB_cont : Continuous B := hfs1.continuous_fderiv one_ne_zero
    obtain ⟨_, hf'⟩ := contDiffHolder_succ_iff.mp hf
    rw [contDiffHolder_zero_iff] at hf'
    have hA_hol : IsLocallyHolder α A := hf'.2.comp_locallyLipschitz hfs1.locallyLipschitz
    rw [contDiffHolder_succ_iff, contDiffHolder_zero_iff]
    refine ⟨hfs1.differentiable one_ne_zero, hB_cont, fun y₀ ↦ ?_⟩
    obtain ⟨r₁, hr₁, hr₁_sub⟩ :=
      Metric.mem_nhds_iff.mp (hB_cont.continuousAt (Metric.ball_mem_nhds (B y₀) one_pos))
    obtain ⟨r₂, hr₂, C, hA_ball⟩ := hA_hol y₀
    set r := min r₁ r₂
    set M : ℝ≥0 := ‖B y₀‖₊ + 1
    have hM : ∀ y ∈ Metric.ball y₀ r, ‖B y‖ ≤ M := fun y hy ↦ by
      have hy₁ : dist (B y) (B y₀) < 1 :=
        Metric.mem_ball.mp (hr₁_sub (Metric.ball_subset_ball (min_le_left r₁ r₂) hy))
      have hM_eq : (M : ℝ) = ‖B y₀‖ + 1 := by simp [M]
      linarith [norm_le_norm_add_norm_sub' (B y) (B y₀), dist_eq_norm (B y) (B y₀)]
    refine ⟨r, lt_min hr₁ hr₂, M * M * C, HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
    have hres : B y - B z = (B y).comp ((A z - A y).comp (B z)) := by
      ext v
      have hy_v := DFunLike.congr_fun (diffeomorph_fderiv_comp_symm f y).2 (B z v)
      have hz_v := DFunLike.congr_fun (diffeomorph_fderiv_comp_symm f z).1 v
      simp only [B, A, Function.comp_apply, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, map_sub] at hy_v hz_v ⊢
      rw [hz_v, hy_v]
    calc dist (B y) (B z)
        = ‖(B y).comp ((A z - A y).comp (B z))‖ := by rw [dist_eq_norm, hres]
      _ ≤ ‖B y‖ * ‖(A z - A y).comp (B z)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖B y‖ * (‖A z - A y‖ * ‖B z‖) := by
          gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖B y‖ * ‖B z‖ * dist (A y) (A z) := by
          rw [dist_comm (A y) (A z), dist_eq_norm]; ring
      _ ≤ (M : ℝ) * M * (C * dist y z ^ (α : ℝ)) := by
          gcongr
          · exact hM y hy
          · exact hM z hz
          · exact hA_ball.dist_le (Metric.ball_subset_ball (min_le_right r₁ r₂) hy)
              (Metric.ball_subset_ball (min_le_right r₁ r₂) hz)
      _ = ((M * M * C : ℝ≥0) : ℝ) * dist y z ^ (α : ℝ) := by push_cast; ring
  | succ j ih =>
    have hle : (↑(j + 1) : ℕ∞ω) ≤ (↑(j + 1 + 1) : ℕ∞ω) := by
      exact_mod_cast Nat.le_succ (j + 1)
    let f' : E ≃ₘ^(j + 1 : ℕ)⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E :=
      ⟨f.toEquiv, f.contMDiff_toFun.of_le hle, f.contMDiff_invFun.of_le hle⟩
    have hsymm_j1 : ContDiffHolder (j + 1) α f.symm := ih f' (hf.of_succ hα)
    obtain ⟨hfs_diff, hB_j⟩ := contDiffHolder_succ_iff.mp hsymm_j1
    obtain ⟨_, hf'_j1⟩ := contDiffHolder_succ_iff.mp hf
    let B : E → (E →L[ℝ] E) := fderiv ℝ f.symm
    let A : E → (E →L[ℝ] E) := fderiv ℝ f ∘ f.symm
    obtain ⟨hA_diff, hA'_j⟩ :=
      contDiffHolder_succ_iff.mp (hf'_j1.comp (Nat.le_add_left 1 j) hα hsymm_j1)
    have hB_diff : Differentiable ℝ B :=
      ((f.symm.contDiff.fderiv_right (by exact_mod_cast le_rfl) : ContDiff ℝ (j + 1 : ℕ) B).of_le
        (by exact_mod_cast Nat.le_add_left 1 j)).differentiable one_ne_zero
    let P := ContinuousLinearMap.compL ℝ E E E
    have hfd_B : fderiv ℝ B =
        -(fun y ↦ P.flip.precompR E (B y) (P.precompR E (B y) (fderiv ℝ A y))) := by
      ext y v w
      have h0 : fderiv ℝ (fun z ↦ P (B z) (A z)) y = 0 := by
        rw [show (fun z ↦ P (B z) (A z)) = fun _ ↦ ContinuousLinearMap.id ℝ E from
          funext fun z ↦ (diffeomorph_fderiv_comp_symm f z).2, fderiv_const_apply]
      have hbil := P.fderiv_of_bilinear (hB_diff y) (hA_diff y)
      rw [h0] at hbil
      have hABw := DFunLike.congr_fun (diffeomorph_fderiv_comp_symm f y).1 w
      have hbw := DFunLike.congr_fun (DFunLike.congr_fun hbil.symm v) (B y w)
      simp only [P, B, A, Function.comp_apply, zero_apply, add_apply,
        ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
        ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Pi.neg_apply,
        neg_apply] at hABw hbw ⊢
      rw [hABw] at hbw
      exact eq_neg_of_add_eq_zero_right hbw
    rw [contDiffHolder_succ_iff, contDiffHolder_succ_iff]
    refine ⟨hfs_diff, hB_diff, ?_⟩
    rw [hfd_B]
    exact (ContinuousLinearMap.contDiffHolder_bilinear (P.flip.precompR E) hα hB_j
      (ContinuousLinearMap.contDiffHolder_bilinear (P.precompR E) hα hB_j hA'_j)).neg

/-- The inverse of a `C^k` self-diffeomorphism of a real normed space whose forward map is locally
`C^{k,α}` is also locally `C^{k,α}`, for `1 ≤ k` and `α ≤ 1` (without assuming
completeness). -/
theorem Diffeomorph.contDiffHolder_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {α : ℝ≥0} (hk : 1 ≤ k) (hα : α ≤ 1)
    (f : E ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) (hf : ContDiffHolder k α f) :
    ContDiffHolder k α f.symm := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact contDiffHolder_symm_succ m hα f hf

/-! ### The $C^{k,\alpha}$ Self-Diffeomorphism Subgroup -/

namespace Diffeomorph

open _root_.Diffeomorph

section HolderSubgroup

/-- For `1 ≤ k` and `α ≤ 1`, the `C^k` self-diffeomorphisms of `E` whose `k`-th iterated
Fréchet derivative is locally `α`-Hölder form a subgroup of `E ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E`. -/
def holderSubgroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (α : ℝ≥0)
    (hk : 1 ≤ k) (hα : α ≤ 1) : Subgroup (E ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) where
  carrier := {f : E ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E | IsLocallyHolder α (iteratedFDeriv ℝ k f)}
  one_mem' := by
    change IsLocallyHolder α (iteratedFDeriv ℝ k ⇑(1 : E ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E))
    rw [coe_one]
    exact (ContDiff.contDiffHolder_of_succ contDiff_id hα).isLocallyHolder_iteratedFDeriv
  mul_mem' {f g} hf hg := by
    change IsLocallyHolder α (iteratedFDeriv ℝ k ⇑(f * g))
    rw [coe_mul]
    exact (ContDiffHolder.comp hk hα ⟨f.contDiff, hf⟩ ⟨g.contDiff, hg⟩).2
  inv_mem' {f} hf := by
    change IsLocallyHolder α (iteratedFDeriv ℝ k ⇑(f⁻¹))
    rw [coe_inv]
    exact (contDiffHolder_symm hk hα f ⟨f.contDiff, hf⟩).isLocallyHolder_iteratedFDeriv

/-- The underlying set of `holderSubgroup E k α hk hα` consists of those `C^k`
self-diffeomorphisms whose `k`-th iterated Fréchet derivative is locally `α`-Hölder. -/
theorem holderSubgroup_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (α : ℝ≥0) (hk : 1 ≤ k) (hα : α ≤ 1) :
    (holderSubgroup E k α hk hα : Set (E ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E)) =
      {f : E ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E |
        IsLocallyHolder α (iteratedFDeriv ℝ k f)} := by
  rfl

/-- At exponent `α = 0`, `holderSubgroup E k 0` is the entire `C^k` self-diffeomorphism group. -/
@[simp]
theorem holderSubgroup_zero (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (hk : 1 ≤ k) : holderSubgroup E k 0 hk zero_le_one = ⊤ := by
  rw [Subgroup.eq_top_iff']
  exact fun f ↦ (ContDiff.contDiffHolder_zero f.contDiff).isLocallyHolder_iteratedFDeriv

/-- The forgetful group homomorphism from `C^m` self-diffeomorphisms of `E` to `C^k`
self-diffeomorphisms of `E` for `k ≤ m`. -/
def castLeHom (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {k m : ℕ∞ω} (hkm : k ≤ m) :
    (E ≃ₘ^m⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) →* (E ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) where
  toFun f := ⟨f.toEquiv, f.contMDiff_toFun.of_le hkm, f.contMDiff_invFun.of_le hkm⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The forgetful homomorphism across differentiability orders is injective. -/
theorem castLeHom_injective (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {k m : ℕ∞ω}
    (hkm : k ≤ m) : Function.Injective (castLeHom E hkm) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

section ImplicitSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[simp, grind =]
theorem mem_holderSubgroup_iff {k : ℕ} {α : ℝ≥0} {hk : 1 ≤ k} {hα : α ≤ 1}
    {f : E ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E} :
    f ∈ holderSubgroup E k α hk hα ↔ IsLocallyHolder α (iteratedFDeriv ℝ k f) := Iff.rfl

/-- Membership of a `C^k` self-diffeomorphism in `holderSubgroup E k α hk hα` is equivalent to
`ContDiffHolder k α f`. -/
theorem mem_holderSubgroup_iff_contDiffHolder {k : ℕ} {α : ℝ≥0} {hk : 1 ≤ k}
    {hα : α ≤ 1} {f : E ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E} :
    f ∈ holderSubgroup E k α hk hα ↔ ContDiffHolder k α f :=
  ⟨fun hf ↦ ⟨f.contDiff, hf⟩, ContDiffHolder.isLocallyHolder_iteratedFDeriv⟩

/-- For a `C^k` self-diffeomorphism with `1 ≤ k` and `α ≤ 1`, the `k`-th iterated Fréchet
derivative of `f.symm` is locally `α`-Hölder if and only if that of `f` is. -/
theorem isLocallyHolder_iteratedFDeriv_symm_iff {k : ℕ} {α : ℝ≥0} (hk : 1 ≤ k)
    (hα : α ≤ 1) (f : E ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) :
    IsLocallyHolder α (iteratedFDeriv ℝ k f.symm) ↔
      IsLocallyHolder α (iteratedFDeriv ℝ k f) :=
  (holderSubgroup E k α hk hα).inv_mem_iff (x := f)

/-- The filtration `α ↦ holderSubgroup E k α` is antitone in the Hölder exponent `α`. -/
theorem holderSubgroup_antitone {k : ℕ} {α β : ℝ≥0} (hk : 1 ≤ k) (hα : α ≤ 1)
    (hβα : β ≤ α) :
    holderSubgroup E k α hk hα ≤ holderSubgroup E k β hk (hβα.trans hα) :=
  fun _ hf ↦ IsLocallyHolder.mono_exponent hf hβα

/-- A group homomorphism `φ : G →* (E ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E)` lands in
`holderSubgroup E k α hk hα` on all of `G` if and only if every element of a generating set `S`
has locally `α`-Hölder `k`-th derivative under `φ`. -/
theorem forall_mem_holderSubgroup_iff_closure {G : Type*} [Group G] {S : Set G}
    (hS : Subgroup.closure S = ⊤) {k : ℕ} {α : ℝ≥0} (hk : 1 ≤ k) (hα : α ≤ 1)
    (φ : G →* (E ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E)) :
    (∀ g : G, φ g ∈ holderSubgroup E k α hk hα) ↔
      ∀ s ∈ S, IsLocallyHolder α (iteratedFDeriv ℝ k (φ s)) := by
  refine ⟨fun h s _ ↦ mem_holderSubgroup_iff.mp (h s), fun h g ↦ ?_⟩
  have hle : Subgroup.closure S ≤ (holderSubgroup E k α hk hα).comap φ :=
    (Subgroup.closure_le _).mpr fun s hs ↦ h s hs
  rw [hS] at hle
  exact hle (Subgroup.mem_top g)

@[simp]
theorem castLeHom_apply {k m : ℕ∞ω} (hkm : k ≤ m)
    (f : E ≃ₘ^m⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) (x : E) : castLeHom E hkm f x = f x := by
  rfl

/-- Every `C^m` self-diffeomorphism with `((k + 1 : ℕ) : ℕ∞ω) ≤ m` (including `m = ∞` and `m = ω`)
maps into `holderSubgroup E k α` for every `α ≤ 1`. -/
theorem castLeHom_mem_holderSubgroup {k : ℕ} {m : ℕ∞ω} {α : ℝ≥0} (hk : 1 ≤ k)
    (hkm : ((k + 1 : ℕ) : ℕ∞ω) ≤ m) (hα : α ≤ 1) (f : E ≃ₘ^m⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) :
    castLeHom E (k := (k : ℕ∞ω)) (m := m)
      ((Nat.cast_le.mpr (Nat.le_succ k)).trans hkm) f ∈ holderSubgroup E k α hk hα :=
  mem_holderSubgroup_iff_contDiffHolder.mpr
    (ContDiff.contDiffHolder_of_succ (f.contDiff.of_le hkm) hα)

end ImplicitSpace

end HolderSubgroup

/-! ### Explicit Strict Separation of $\mathrm{Diff}^{1,\alpha}(\mathbb{R})$ -/

section RealCusp

private theorem strictMono_realCusp (α : ℝ≥0) :
    StrictMono (fun x : ℝ ↦ x + x * |x| ^ (α : ℝ)) := by
  have hmono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a * |a| ^ (α : ℝ) ≤ b * |b| ^ (α : ℝ) :=
    fun ha hab ↦ by
      rw [abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)]
      exact mul_le_mul hab (Real.rpow_le_rpow ha hab α.coe_nonneg)
        (Real.rpow_nonneg ha _) (ha.trans hab)
  intro x y hxy
  refine add_lt_add_of_lt_of_le hxy ?_
  rcases le_total 0 x with hx | hx
  · exact hmono hx hxy.le
  · rcases le_total y 0 with hy | hy
    · simpa only [abs_neg, neg_mul, neg_le_neg_iff] using
        hmono (neg_nonneg.mpr hy) (neg_le_neg hxy.le)
    · exact (mul_nonpos_of_nonpos_of_nonneg hx (Real.rpow_nonneg (abs_nonneg x) _)).trans
        (mul_nonneg hy (Real.rpow_nonneg (abs_nonneg y) _))

private theorem bijective_realCusp (α : ℝ≥0) :
    Function.Bijective (fun x : ℝ ↦ x + x * |x| ^ (α : ℝ)) := by
  refine ⟨(strictMono_realCusp α).injective, fun y ↦ ?_⟩
  set R := |y|
  have hpow : 0 ≤ R * |R| ^ (α : ℝ) :=
    mul_nonneg (abs_nonneg y) (Real.rpow_nonneg (abs_nonneg R) _)
  have hcont : Continuous (fun x : ℝ ↦ x + x * |x| ^ (α : ℝ)) :=
    continuous_id.add (continuous_id.mul (continuous_abs.rpow_const fun _ ↦ Or.inr α.coe_nonneg))
  have hlo : (-R) + (-R) * |-R| ^ (α : ℝ) ≤ y := by rw [abs_neg]; linarith [neg_abs_le y]
  have hhi : y ≤ R + R * |R| ^ (α : ℝ) := by linarith [le_abs_self y]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (neg_le_self (abs_nonneg y))
    hcont.continuousOn ⟨hlo, hhi⟩
  exact ⟨x, hx⟩

private theorem hasDerivAt_realCusp {α : ℝ≥0} (hα0 : 0 < α) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t + t * |t| ^ (α : ℝ))
      (1 + (1 + (α : ℝ)) * |x| ^ (α : ℝ)) x := by
  refine (hasDerivAt_id x).add ?_
  have hα_pos : (0 : ℝ) < α := hα0
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h_ev : (fun t : ℝ ↦ t * |t| ^ (α : ℝ)) =ᶠ[𝓝 x]
        fun t : ℝ ↦ -((-t) ^ (1 + (α : ℝ))) := by
      filter_upwards [Iio_mem_nhds hx] with t ht
      rw [abs_of_neg ht, Real.rpow_add (neg_pos.mpr ht), Real.rpow_one]; ring
    refine (((Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hx).ne')).comp x
      (hasDerivAt_id x).neg).neg.congr_of_eventuallyEq h_ev).congr_deriv ?_
    rw [abs_of_neg hx, add_sub_cancel_left]; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hzero : (1 + (α : ℝ)) * |(0 : ℝ)| ^ (α : ℝ) = 0 := by
      rw [abs_zero, Real.zero_rpow hα_pos.ne', mul_zero]
    rw [hzero]
    have hcont : Continuous (fun t : ℝ ↦ |t| ^ (α : ℝ)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr α.coe_nonneg
    have h0 : |(0 : ℝ)| ^ (α : ℝ) = 0 := by rw [abs_zero, Real.zero_rpow hα_pos.ne']
    refine ((h0 ▸ hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [zero_add, inv_mul_cancel_left₀ (ht : t ≠ 0)]
  · have h_ev : (fun t : ℝ ↦ t * |t| ^ (α : ℝ)) =ᶠ[𝓝 x]
        fun t : ℝ ↦ t ^ (1 + (α : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      rw [abs_of_pos ht, Real.rpow_add ht, Real.rpow_one]
    refine ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).congr_of_eventuallyEq h_ev).congr_deriv ?_
    rw [abs_of_pos hx, add_sub_cancel_left]

private theorem contDiff_realCusp {α : ℝ≥0} (hα0 : 0 < α) :
    ContDiff ℝ 1 (fun x : ℝ ↦ x + x * |x| ^ (α : ℝ)) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_realCusp hα0 x).differentiableAt, ?_⟩
  rw [show deriv (fun x : ℝ ↦ x + x * |x| ^ (α : ℝ)) =
      fun x : ℝ ↦ 1 + (1 + (α : ℝ)) * |x| ^ (α : ℝ) from
    funext fun x ↦ (hasDerivAt_realCusp hα0 x).deriv]
  exact continuous_const.add
    (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr α.coe_nonneg))

private theorem contDiff_realCusp_symm {α : ℝ≥0} (hα0 : 0 < α) :
    ContDiff ℝ 1 (Equiv.ofBijective _ (bijective_realCusp α)).symm := by
  let h : ℝ ≃ₜ ℝ :=
    ((strictMono_realCusp α).orderIsoOfSurjective _ (bijective_realCusp α).2).toHomeomorph
  let e := Equiv.ofBijective (fun x : ℝ ↦ x + x * |x| ^ (α : ℝ)) (bijective_realCusp α)
  have hsymm_cont : Continuous e.symm :=
    (funext fun y ↦ h.injective ((e.apply_symm_apply y).trans (h.apply_symm_apply y).symm)) ▸
      h.symm.continuous
  have hpos : ∀ y : ℝ, 0 < 1 + (1 + (α : ℝ)) * |e.symm y| ^ (α : ℝ) := fun y ↦ by
    have : 0 ≤ (1 + (α : ℝ)) * |e.symm y| ^ (α : ℝ) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _)
    linarith
  have hderiv : ∀ y : ℝ, HasDerivAt e.symm
      (1 + (1 + (α : ℝ)) * |e.symm y| ^ (α : ℝ))⁻¹ y := fun y ↦
    HasDerivAt.of_local_left_inverse hsymm_cont.continuousAt
      (hasDerivAt_realCusp hα0 (e.symm y)) (hpos y).ne' (Eventually.of_forall e.apply_symm_apply)
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y ↦ (hderiv y).differentiableAt, ?_⟩
  rw [show deriv e.symm = fun y : ℝ ↦ (1 + (1 + (α : ℝ)) * |e.symm y| ^ (α : ℝ))⁻¹ from
    funext fun y ↦ (hderiv y).deriv]
  exact (continuous_const.add (continuous_const.mul
    ((continuous_abs.comp hsymm_cont).rpow_const fun _ ↦ Or.inr α.coe_nonneg))).inv₀
    fun y ↦ (hpos y).ne'

/-- For `0 < α`, the two-sided cusp map `x ↦ x + x * |x| ^ α` as a `C^1` self-diffeomorphism of
`ℝ`. -/
noncomputable def realCuspDiffeomorph (α : ℝ≥0) (hα0 : 0 < α) :
    ℝ ≃ₘ^(1 : ℕ)⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ where
  toEquiv := Equiv.ofBijective (fun x : ℝ ↦ x + x * |x| ^ (α : ℝ)) (by
    exact bijective_realCusp α)
  contMDiff_toFun := by exact (contDiff_realCusp hα0).contMDiff
  contMDiff_invFun := by exact (contDiff_realCusp_symm hα0).contMDiff

@[simp]
theorem realCuspDiffeomorph_apply (α : ℝ≥0) (hα0 : 0 < α) (x : ℝ) :
    realCuspDiffeomorph α hα0 x = x + x * |x| ^ (α : ℝ) := by
  rfl

/-- Pointwise derivative of `realCuspDiffeomorph α hα0` on `ℝ`. -/
@[simp]
theorem deriv_realCuspDiffeomorph (α : ℝ≥0) (hα0 : 0 < α) (x : ℝ) :
    deriv (realCuspDiffeomorph α hα0) x = 1 + (1 + (α : ℝ)) * |x| ^ (α : ℝ) :=
  (hasDerivAt_realCusp hα0 x).deriv

/-- For `0 < α ≤ 1`, `realCuspDiffeomorph α hα0` belongs to `holderSubgroup ℝ 1 α`. -/
theorem realCuspDiffeomorph_mem_holderSubgroup {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    realCuspDiffeomorph α hα0 ∈ holderSubgroup ℝ 1 α le_rfl hα1 := by
  rw [mem_holderSubgroup_iff_contDiffHolder]
  let φ : ℝ → ℝ := fun x ↦ x + x * |x| ^ (α : ℝ)
  have hcoe : ⇑(realCuspDiffeomorph α hα0) = φ := rfl
  rw [hcoe, show (1 : ℕ) = 0 + 1 from rfl, contDiffHolder_succ_iff, contDiffHolder_zero_iff]
  let L := ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ
  have hfderiv : fderiv ℝ φ =
      ⇑L ∘ fun x : ℝ ↦ 1 + (1 + (α : ℝ)) * ‖x‖ ^ (α : ℝ) := by
    ext x
    simpa only [φ, L, Function.comp_apply, ContinuousLinearMap.toSpanSingletonLIE_apply,
      Real.norm_eq_abs] using
      DFunLike.congr_fun (hasDerivAt_realCusp hα0 x).hasFDerivAt.fderiv 1
  have hcd : ContDiff ℝ 1 φ := contDiff_realCusp hα0
  refine ⟨hcd.differentiable one_ne_zero, hcd.continuous_fderiv one_ne_zero, ?_⟩
  rw [hfderiv]
  have hsum : HolderWith (0 + 1 * ‖1 + (α : ℝ)‖₊) α
      (fun x : ℝ ↦ 1 + (1 + (α : ℝ)) * ‖x‖ ^ (α : ℝ)) :=
    (HolderWith.const (C := 0)).add ((TauCeti.holderWith_norm_rpow hα1).smul (1 + (α : ℝ)))
  exact HolderWith.isLocallyHolder (L.isometry.comp_holderWith hsum)

/-- For `0 < α < β ≤ 1`, `realCuspDiffeomorph α hα0` does not belong to
`holderSubgroup ℝ 1 β`. -/
theorem realCuspDiffeomorph_notMem_holderSubgroup {α β : ℝ≥0} (hα0 : 0 < α)
    (hβ1 : β ≤ 1) (hαβ : α < β) :
    realCuspDiffeomorph α hα0 ∉ holderSubgroup ℝ 1 β le_rfl hβ1 := by
  intro hmem
  rw [mem_holderSubgroup_iff_contDiffHolder] at hmem
  let φ : ℝ → ℝ := fun x ↦ x + x * |x| ^ (α : ℝ)
  have hcoe : ⇑(realCuspDiffeomorph α hα0) = φ := rfl
  rw [hcoe, show (1 : ℕ) = 0 + 1 from rfl, contDiffHolder_succ_iff,
    contDiffHolder_zero_iff] at hmem
  obtain ⟨r, hr, C, hC⟩ := hmem.2.2 0
  have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) r := Metric.mem_ball_self hr
  have hα_pos : (0 : ℝ) < α := hα0
  have hsub_pos : (0 : ℝ) < (β : ℝ) - (α : ℝ) := sub_pos.mpr (by exact_mod_cast hαβ)
  have hfderiv_apply : ∀ x : ℝ,
      (fderiv ℝ φ x) 1 = 1 + (1 + (α : ℝ)) * |x| ^ (α : ℝ) := fun x ↦ by
    simpa only [φ, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul] using
      DFunLike.congr_fun (hasDerivAt_realCusp hα0 x).hasFDerivAt.fderiv 1
  have h0_val : (fderiv ℝ φ 0) 1 = 1 := by
    rw [hfderiv_apply 0, abs_zero, Real.zero_rpow hα_pos.ne', mul_zero, add_zero]
  have hbound : ∀ᶠ y in 𝓝[>] (0 : ℝ),
      1 + (α : ℝ) ≤ (C : ℝ) * y ^ ((β : ℝ) - (α : ℝ)) := by
    filter_upwards [Ioo_mem_nhdsGT hr] with y hy
    have hy_mem : y ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy.1]; exact hy.2
    have hdist_le : dist (fderiv ℝ φ y) (fderiv ℝ φ 0) ≤ (C : ℝ) * y ^ (β : ℝ) := by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos hy.1] using hC.dist_le hy_mem h0_mem
    have hyα_nonneg : 0 ≤ (1 + (α : ℝ)) * y ^ (α : ℝ) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hy.1.le _)
    have heval :
        (1 + (α : ℝ)) * y ^ (α : ℝ) ≤ dist (fderiv ℝ φ y) (fderiv ℝ φ 0) := by
      have hdiff : (fderiv ℝ φ y - fderiv ℝ φ 0) 1 = (1 + (α : ℝ)) * y ^ (α : ℝ) := by
        rw [sub_apply, hfderiv_apply y, h0_val, abs_of_pos hy.1, add_sub_cancel_left]
      have hop := (fderiv ℝ φ y - fderiv ℝ φ 0).le_opNorm 1
      rwa [hdiff, norm_one, mul_one, Real.norm_of_nonneg hyα_nonneg, ← dist_eq_norm] at hop
    have hmul : (1 + (α : ℝ)) * y ^ (α : ℝ) ≤ (C : ℝ) * y ^ (β : ℝ) :=
      heval.trans hdist_le
    calc 1 + (α : ℝ)
        = (1 + (α : ℝ)) * y ^ (α : ℝ) * y ^ (-(α : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hy.1, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ (C : ℝ) * y ^ (β : ℝ) * y ^ (-(α : ℝ)) :=
          mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hy.1.le _)
      _ = (C : ℝ) * y ^ ((β : ℝ) - (α : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hy.1, sub_eq_add_neg]
  have htend :
      Tendsto (fun y : ℝ ↦ (C : ℝ) * y ^ ((β : ℝ) - (α : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun y : ℝ ↦ (C : ℝ) * y ^ ((β : ℝ) - (α : ℝ))) :=
      continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hsub_pos.le)
    have h0 : (C : ℝ) * (0 : ℝ) ^ ((β : ℝ) - (α : ℝ)) = 0 := by
      rw [Real.zero_rpow hsub_pos.ne', mul_zero]
    exact (h0 ▸ hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  linarith [ge_of_tendsto htend hbound]

/-- On `ℝ`, the `C^{1,α}` diffeomorphism subgroups form a strictly decreasing filtration for
`0 < α < β ≤ 1`. -/
theorem holderSubgroup_strictAnti_real {α β : ℝ≥0} (hα0 : 0 < α) (hαβ : α < β)
    (hβ1 : β ≤ 1) :
    holderSubgroup ℝ 1 β le_rfl hβ1 < holderSubgroup ℝ 1 α le_rfl (hαβ.le.trans hβ1) :=
  lt_of_le_not_ge (holderSubgroup_antitone le_rfl hβ1 hαβ.le) fun hle ↦
    realCuspDiffeomorph_notMem_holderSubgroup hα0 hβ1 hαβ
      (hle (realCuspDiffeomorph_mem_holderSubgroup hα0 (hαβ.le.trans hβ1)))

end RealCusp

end Diffeomorph

end PaperLib
