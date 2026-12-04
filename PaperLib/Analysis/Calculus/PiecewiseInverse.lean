/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Two-Piece $C^1$ Inverse Function Theorem and Hypersurface Gluing

This module develops local differential calculus and topological gluing for continuous
two-piece $C^1$ ($PC^1$) maps whose pieces meet across a regular $C^1$ hypersurface $\{h = 0\}$.

## Main declarations

* `IsTwoPieceC1AcrossAt`, `HasTwoPieceC1AcrossAt`: two-piece $C^1$ regularity of a map $F$
  across a $C^1$ defining function $h$ at a boundary point $x_0$, with complete `_def`, `_iff`,
  continuity, zero-set agreement, and tangential derivative agreement APIs.
* `hasFDerivAt_of_continuousOn_twoSided_fderiv`, `contDiffOn_one_of_continuousOn_twoSided_fderiv`,
  `IsTwoPieceC1AcrossAt.contDiffAt_of_fderiv_eq`: $C^1$ gluing upgrade lemmas across a regular
  hypersurface $\{h = 0\}$ when derivatives match across the boundary.
* `LinearMap.det_eq_apply_of_eq_id_on_ker`, `coherentDetSign_iff_mul_det_pos`,
  `coherentDetSign_iff_matrix_det_mul_pos`, `coherentDetSign_iff_euclidean_det_mul_pos`:
  rank-one determinant formula on a hyperplane kernel and coherent determinant sign
  characterizations.
* `IsTwoPieceC1AcrossAt.exists_openPartialHomeomorph_twoPieceC1`,
  `HasTwoPieceC1AcrossAt.exists_openPartialHomeomorph_twoPieceC1`: the two-piece $PC^1$ inverse
  function theorem (Gowda 2004 / Scholtes) yielding an `OpenPartialHomeomorph` whose local inverse
  is continuous and two-piece $C^1$ across the image hypersurface $\{h \circ e_1^{-1} = 0\}$.
* `ContDiffAt.exists_openPartialHomeomorph_contDiffOn`: smooth $C^1$ inverse specialization
  packaged in matching form.
* `injOn_union_of_separating_fun`, `exists_homeomorph_image_of_separating_fun`,
  `exists_separating_at_of_hasDerivWithinAt_pos`, `exists_separating_of_oneSided_deriv_pos`:
  topological and transversal two-piece homeomorphism gluing across a switching-time graph
  $t = \tau(s)$.
* `isTwoPieceC1AcrossAt_witness`, `exists_openPartialHomeomorph_twoPieceC1_witness`,
  `isTwoPieceC1AcrossAt_abs_fst`, `abs_fst_branches_invertible_det_neg`,
  `not_exists_nhds_injOn_abs_fst`: `[Nontrivial]` domain-authentic witnesses and
  determinant-sign sharpness counterexample on $\mathbb{R} \times \mathbb{R}$.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff

/-! ### 0. Shared Private Helpers -/

section PrivateHelpers

/-- A nonzero continuous linear functional $\ell : E \to_L \mathbb{R}$ is surjective, has
complemented kernel, and admits a vector $w$ with $\ell(w) = 1$. -/
private lemma exists_unit_vec_range_top_closedComplemented {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) :
    ∃ w : E, ℓ w = 1 ∧ ℓ.range = ⊤ ∧ ℓ.ker.ClosedComplemented := by
  have hex : ∃ w₀ : E, ℓ w₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hℓ (ContinuousLinearMap.ext hall)
  obtain ⟨w₀, hw₀⟩ := hex
  let w : E := (ℓ w₀)⁻¹ • w₀
  have hdw : ℓ w = 1 := by simp [w, hw₀]
  have hrange : ℓ.range = ⊤ := LinearMap.range_eq_top.mpr fun r ↦ ⟨r • w, by simp [hdw]⟩
  have hmem : ∀ u : E, u - (ℓ u) • w ∈ ℓ.ker := fun u ↦ by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_smul, hdw,
      smul_eq_mul, mul_one, sub_self]
  let P : E →L[ℝ] ℓ.ker :=
    { toLinearMap :=
        { toFun := fun u ↦ ⟨u - (ℓ u) • w, hmem u⟩
          map_add' := fun u₁ u₂ ↦ Subtype.ext <| by
            simp only [map_add, add_smul, Submodule.coe_add]; abel
          map_smul' := fun c u ↦ Subtype.ext <| by
            simp only [map_smul, smul_eq_mul, mul_smul, RingHom.id_apply, Submodule.coe_smul,
              smul_sub] }
      cont := Continuous.subtype_mk (continuous_id.sub (ℓ.continuous.smul continuous_const)) hmem }
  exact ⟨w, hdw, hrange, ⟨P, fun u ↦ Subtype.ext <| by
    have hu : ℓ u = 0 := LinearMap.mem_ker.mp u.2; simp [P, hu]⟩⟩

/-- Gluing continuity of two functions across `{h ≤ 0}` and `{h ≥ 0}` on an open set `V`. -/
private lemma continuousOn_if_le_zero {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {V : Set X} {h : X → ℝ} {g₁ g₂ : X → Y} [∀ x, Decidable (h x ≤ 0)]
    (hV : IsOpen V) (hh : ContinuousOn h V) (hg₁ : ContinuousOn g₁ V) (hg₂ : ContinuousOn g₂ V)
    (heq : ∀ x ∈ V, h x = 0 → g₁ x = g₂ x) :
    ContinuousOn (fun x ↦ if h x ≤ 0 then g₁ x else g₂ x) V := by
  intro x hx
  rw [ContinuousWithinAt, hV.nhdsWithin_eq hx]
  rcases lt_trichotomy (h x) 0 with hlt | h0 | hgt
  · refine (hg₁.continuousAt (hV.mem_nhds hx)).congr ?_
    filter_upwards [(hh.isOpen_inter_preimage hV isOpen_Iio).mem_nhds ⟨hx, hlt⟩] with z hz
    exact (ite_eq_left hz.2.le).symm
  · rw [ite_eq_left h0.le, _root_.tendsto_nhds]
    intro s hs hgx
    filter_upwards [(hg₁.continuousAt (hV.mem_nhds hx)).preimage_mem_nhds (hs.mem_nhds hgx),
      (hg₂.continuousAt (hV.mem_nhds hx)).preimage_mem_nhds
        (hs.mem_nhds (heq x hx h0 ▸ hgx))] with z hz1 hz2
    by_cases hle' : h z ≤ 0 <;> simpa only [Set.mem_preimage, hle', ↓reduceIte]
  · refine (hg₂.continuousAt (hV.mem_nhds hx)).congr ?_
    filter_upwards [(hh.isOpen_inter_preimage hV isOpen_Ioi).mem_nhds ⟨hx, hgt⟩] with z hz
    exact (ite_eq_right (not_le.mpr hz.2)).symm

/-- Derivative of `u ↦ (u, k)` in `ℝ × K` at `s` is `(1, 0)`. -/
private lemma hasDerivAt_prod_left {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (s : ℝ) (k : K) : HasDerivAt (fun u : ℝ ↦ (u, k)) ((1 : ℝ), (0 : K)) s := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun u : ℝ ↦ u) (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) s :=
    (hasDerivAt_id s).hasFDerivAt
  convert h1.prodMk (hasDerivAt_const s k).hasFDerivAt using 1
  apply ContinuousLinearMap.ext; intro t; simp

/-- Convex segment in an open ball parameterized as `p + t • (q - p)`. -/
private lemma add_smul_sub_mem_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ p q : E} {r t : ℝ} (hp : p ∈ ball x₀ r) (hq : q ∈ ball x₀ r) (ht : t ∈ Icc (0 : ℝ) 1) :
    p + t • (q - p) ∈ ball x₀ r := by
  have hconv := (convex_ball x₀ r) hp hq (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hlin : (1 - t) • p + t • q = p + t • (q - p) := by
    simp only [sub_smul, one_smul, smul_sub]; abel
  rwa [hlin] at hconv

end PrivateHelpers

/-! ### 1. Two-Piece $C^1$ Maps Across a Regular Hypersurface -/

section TwoPieceC1Defs

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- A map $F : E \to E'$ is two-piece $C^1$ across the regular hypersurface $\{h = 0\}$ at $x_0$
with explicit $C^1$ branches $F_1, F_2$ if $h$ is $C^1$ at $x_0$ with $h(x_0) = 0$ and
$Dh(x_0) \ne 0$, and on some neighborhood $U$ of $x_0$ both $F_1$ and $F_2$ are $C^1$ on $U$,
with $F = F_1$ where $h \le 0$ and $F = F_2$ where $h \ge 0$. -/
def IsTwoPieceC1AcrossAt (h : E → ℝ) (F₁ F₂ F : E → E') (x₀ : E) : Prop :=
  ContDiffAt ℝ 1 h x₀ ∧ h x₀ = 0 ∧ fderiv ℝ h x₀ ≠ 0 ∧
    ∃ U ∈ 𝓝 x₀, ContDiffOn ℝ 1 F₁ U ∧ ContDiffOn ℝ 1 F₂ U ∧
      (∀ x ∈ U, h x ≤ 0 → F x = F₁ x) ∧ (∀ x ∈ U, 0 ≤ h x → F x = F₂ x)

/-- Existential form of `IsTwoPieceC1AcrossAt`: $F$ admits some pair of $C^1$ branches across
$\{h = 0\}$ near $x_0$. -/
def HasTwoPieceC1AcrossAt (h : E → ℝ) (F : E → E') (x₀ : E) : Prop :=
  ∃ F₁ F₂ : E → E', IsTwoPieceC1AcrossAt h F₁ F₂ F x₀

lemma isTwoPieceC1AcrossAt_def {h : E → ℝ} {F₁ F₂ F : E → E'} {x₀ : E} :
    IsTwoPieceC1AcrossAt h F₁ F₂ F x₀ ↔
      ContDiffAt ℝ 1 h x₀ ∧ h x₀ = 0 ∧ fderiv ℝ h x₀ ≠ 0 ∧
        ∃ U ∈ 𝓝 x₀, ContDiffOn ℝ 1 F₁ U ∧ ContDiffOn ℝ 1 F₂ U ∧
          (∀ x ∈ U, h x ≤ 0 → F x = F₁ x) ∧ (∀ x ∈ U, 0 ≤ h x → F x = F₂ x) :=
  Iff.rfl

@[simp, grind =]
lemma isTwoPieceC1AcrossAt_iff {h : E → ℝ} {F₁ F₂ F : E → E'} {x₀ : E} :
    IsTwoPieceC1AcrossAt h F₁ F₂ F x₀ ↔
      ContDiffAt ℝ 1 h x₀ ∧ h x₀ = 0 ∧ fderiv ℝ h x₀ ≠ 0 ∧
        ∃ U ∈ 𝓝 x₀, ContDiffOn ℝ 1 F₁ U ∧ ContDiffOn ℝ 1 F₂ U ∧
          (∀ x ∈ U, h x ≤ 0 → F x = F₁ x) ∧ (∀ x ∈ U, 0 ≤ h x → F x = F₂ x) :=
  Iff.rfl

lemma hasTwoPieceC1AcrossAt_def {h : E → ℝ} {F : E → E'} {x₀ : E} :
    HasTwoPieceC1AcrossAt h F x₀ ↔ ∃ F₁ F₂, IsTwoPieceC1AcrossAt h F₁ F₂ F x₀ :=
  Iff.rfl

@[simp, grind =]
lemma hasTwoPieceC1AcrossAt_iff {h : E → ℝ} {F : E → E'} {x₀ : E} :
    HasTwoPieceC1AcrossAt h F x₀ ↔ ∃ F₁ F₂, IsTwoPieceC1AcrossAt h F₁ F₂ F x₀ :=
  Iff.rfl

namespace IsTwoPieceC1AcrossAt

variable {h : E → ℝ} {F₁ F₂ F : E → E'} {x₀ : E}

lemma contDiffAt_h (H : IsTwoPieceC1AcrossAt h F₁ F₂ F x₀) : ContDiffAt ℝ 1 h x₀ := H.1

lemma h_eq_zero (H : IsTwoPieceC1AcrossAt h F₁ F₂ F x₀) : h x₀ = 0 := H.2.1

lemma fderiv_h_ne_zero (H : IsTwoPieceC1AcrossAt h F₁ F₂ F x₀) : fderiv ℝ h x₀ ≠ 0 := H.2.2.1

lemma hasTwoPieceC1AcrossAt (H : IsTwoPieceC1AcrossAt h F₁ F₂ F x₀) :
    HasTwoPieceC1AcrossAt h F x₀ := ⟨F₁, F₂, H⟩

/-- The first branch $F_1$ is $C^1$ at $x_0$. -/
lemma contDiffAt_fst (H : IsTwoPieceC1AcrossAt h F₁ F₂ F x₀) : ContDiffAt ℝ 1 F₁ x₀ :=
  let ⟨_, hU, hF₁, _⟩ := H.2.2.2; hF₁.contDiffAt hU

/-- The second branch $F_2$ is $C^1$ at $x_0$. -/
lemma contDiffAt_snd (H : IsTwoPieceC1AcrossAt h F₁ F₂ F x₀) : ContDiffAt ℝ 1 F₂ x₀ :=
  let ⟨_, hU, _, hF₂, _⟩ := H.2.2.2; hF₂.contDiffAt hU

/-- Both branches agree with $F$ at the base point $x_0$. -/
lemma apply_base_eq (H : IsTwoPieceC1AcrossAt h F₁ F₂ F x₀) :
    F x₀ = F₁ x₀ ∧ F x₀ = F₂ x₀ := by
  obtain ⟨U, hU, -, -, hle, hge⟩ := H.2.2.2
  exact ⟨hle x₀ (mem_of_mem_nhds hU) H.h_eq_zero.le,
    hge x₀ (mem_of_mem_nhds hU) H.h_eq_zero.ge⟩

/-- Both branches agree at every point of $\{h = 0\}$ inside a neighborhood of $x_0$. -/
theorem eq_on_zero (H : IsTwoPieceC1AcrossAt h F₁ F₂ F x₀) :
    ∀ᶠ x in 𝓝 x₀, h x = 0 → F₁ x = F₂ x := by
  obtain ⟨U, hU, -, -, hle, hge⟩ := H.2.2.2
  filter_upwards [hU] with x hx hhx
  rw [← hle x hx hhx.le, hge x hx hhx.ge]

/-- A two-piece $C^1$ map across $\{h = 0\}$ is continuous at $x_0$. -/
theorem continuousAt (H : IsTwoPieceC1AcrossAt h F₁ F₂ F x₀) : ContinuousAt F x₀ := by
  obtain ⟨U, hU, hF₁, hF₂, hle, hge⟩ := H.2.2.2
  have h1 := Metric.continuousAt_iff.mp (hF₁.contDiffAt hU).continuousAt
  have h2 := Metric.continuousAt_iff.mp (hF₂.contDiffAt hU).continuousAt
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hd₁⟩ := h1 ε hε
  obtain ⟨δ₂, hδ₂, hd₂⟩ := h2 ε hε
  obtain ⟨δ₃, hδ₃, hd₃⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun x hx ↦ ?_⟩
  have hxU : x ∈ U := hd₃ (lt_of_lt_of_le hx (le_trans (min_le_right _ _) (min_le_right _ _)))
  rcases le_total (h x) 0 with hle' | hge'
  · rw [hle x hxU hle', H.apply_base_eq.1]; exact hd₁ (lt_of_lt_of_le hx (min_le_left _ _))
  · rw [hge x hxU hge', H.apply_base_eq.2]
    exact hd₂ (lt_of_lt_of_le hx (le_trans (min_le_right _ _) (min_le_left _ _)))

/-- A $C^1$ map is trivially two-piece $C^1$ across any regular hypersurface through $x_0$. -/
lemma of_contDiffAt {f : E → E'} (hh : ContDiffAt ℝ 1 h x₀) (hh0 : h x₀ = 0)
    (hdh : fderiv ℝ h x₀ ≠ 0) (hf : ContDiffAt ℝ 1 f x₀) :
    IsTwoPieceC1AcrossAt h f f f x₀ := by
  obtain ⟨U, hU, hfU⟩ := hf.contDiffOn (m := 1) le_rfl (by simp)
  exact ⟨hh, hh0, hdh, U, hU, hfU, hfU, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- **Tangential derivative agreement across a regular hypersurface.**
If $F$ is two-piece $C^1$ across $\{h = 0\}$ at $x_0$ with branches $F_1, F_2$, then
$DF_1(x_0)(v) = DF_2(x_0)(v)$ for every tangent vector $v \in \ker Dh(x_0)$. -/
theorem fderiv_eq_on_ker [CompleteSpace E] (H : IsTwoPieceC1AcrossAt h F₁ F₂ F x₀)
    {v : E} (hv : v ∈ LinearMap.ker (fderiv ℝ h x₀ : E →ₗ[ℝ] ℝ)) :
    fderiv ℝ F₁ x₀ v = fderiv ℝ F₂ x₀ v := by
  let Dh := fderiv ℝ h x₀
  have hh_strict : HasStrictFDerivAt h Dh x₀ := H.contDiffAt_h.hasStrictFDerivAt_fderiv one_ne_zero
  obtain ⟨_, _, hrange, hker⟩ := exists_unit_vec_range_top_closedComplemented H.fderiv_h_ne_zero
  let Φ := hh_strict.implicitToOpenPartialHomeomorphOfComplemented h Dh hrange hker
  let p₀ : ℝ × Dh.ker := (0, 0)
  have hΦ0 : Φ.symm p₀ = x₀ := by
    simpa [H.h_eq_zero, Φ, p₀] using
      hh_strict.implicitToOpenPartialHomeomorphOfComplemented_symm_self hrange hker
  have htarget0 : p₀ ∈ Φ.target := by
    simpa [H.h_eq_zero, Φ, p₀] using
      hh_strict.mem_implicitToOpenPartialHomeomorphOfComplemented_target hrange hker
  have hΦsymm_c1 : ContDiffAt ℝ 1 Φ.symm p₀ := by
    simpa [H.h_eq_zero, Φ, p₀] using
      hh_strict.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm
        H.contDiffAt_h hrange hker
  let v_ker : Dh.ker := ⟨v, hv⟩
  let γ : ℝ → E := fun t ↦ Φ.symm (0, t • v_ker)
  have hγ0 : γ 0 = x₀ := by simp [γ, p₀, hΦ0]
  have hγ_diff : DifferentiableAt ℝ γ 0 :=
    DifferentiableAt.comp (f := fun t : ℝ ↦ ((0 : ℝ), t • v_ker)) (g := Φ.symm) 0
      (by simpa [p₀] using hΦsymm_c1.differentiableAt one_ne_zero)
      ((differentiableAt_const _).prodMk (differentiableAt_id.smul_const v_ker))
  have hγ_mem_target : ∀ᶠ t in 𝓝 (0 : ℝ), ((0 : ℝ), t • v_ker) ∈ Φ.target :=
    (continuousAt_const.prodMk (continuousAt_id.smul continuousAt_const)).preimage_mem_nhds
      (by simpa [p₀] using Φ.open_target.mem_nhds htarget0)
  have hγ_in_zero : ∀ᶠ t in 𝓝 (0 : ℝ), h (γ t) = 0 := by
    filter_upwards [hγ_mem_target] with t ht
    have hfst := congrArg Prod.fst (Φ.right_inv ht)
    simpa [γ, Φ, hh_strict.implicitToOpenPartialHomeomorphOfComplemented_fst hrange hker] using hfst
  have hΦ_comp : (fun t : ℝ ↦ Φ (γ t)) =ᶠ[𝓝 0] fun t ↦ ((0 : ℝ), t • v_ker) := by
    filter_upwards [hγ_mem_target] with t ht; exact Φ.right_inv ht
  have hΦ_hasFDeriv : HasFDerivAt Φ
      (Dh.implicitCoordEquiv hrange hker : E →L[ℝ] ℝ × Dh.ker) x₀ := by
    have hsub : HasFDerivAt (fun x : E ↦ x - x₀) (ContinuousLinearMap.id ℝ E) x₀ := by
      simpa using (hasFDerivAt_id (𝕜 := ℝ) x₀).fun_sub (hasFDerivAt_const (𝕜 := ℝ) x₀ x₀)
    have h2 : HasFDerivAt (fun x ↦ Classical.choose hker (x - x₀)) (Classical.choose hker) x₀ := by
      simpa [Function.comp_def] using (Classical.choose hker).hasFDerivAt.comp x₀ hsub
    have hprod := hh_strict.hasFDerivAt.prodMk h2
    have hfun : (fun x ↦ (h x, Classical.choose hker (x - x₀))) = Φ := funext fun x ↦
      (hh_strict.implicitToOpenPartialHomeomorphOfComplemented_apply hrange hker x).symm
    rw [hfun] at hprod
    convert hprod using 1; exact ContinuousLinearMap.coe_implicitCoordEquiv Dh hrange hker
  have hderiv_comp : HasDerivAt (fun t ↦ Φ (γ t))
      (Dh.implicitCoordEquiv hrange hker (deriv γ 0)) 0 :=
    (hγ0.symm ▸ hΦ_hasFDeriv).comp_hasDerivAt 0 hγ_diff.hasDerivAt
  have hderiv_rhs : HasDerivAt (fun t : ℝ ↦ ((0 : ℝ), t • v_ker)) ((0 : ℝ), v_ker) 0 := by
    rw [hasDerivAt_iff_hasFDerivAt]
    convert (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasFDerivAt.prodMk
      (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v_ker :
        HasDerivAt (fun t : ℝ ↦ t • v_ker) v_ker 0).hasFDerivAt using 1
    apply ContinuousLinearMap.ext; intro t; simp
  have hv_eq : deriv γ 0 = v := by
    have hsymm := congrArg (Dh.implicitCoordEquiv hrange hker).symm
      ((hderiv_comp.congr_of_eventuallyEq hΦ_comp.symm).unique hderiv_rhs)
    rwa [ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearMap.implicitCoordEquiv_symm_apply_zero_mk] at hsymm
  have hγ_deriv : HasDerivAt γ v 0 := hv_eq ▸ hγ_diff.hasDerivAt
  have hF_eq_γ : (fun t ↦ F₁ (γ t)) =ᶠ[𝓝 0] fun t ↦ F₂ (γ t) := by
    have hγ_tendsto : Tendsto γ (𝓝 0) (𝓝 x₀) := by simpa [hγ0] using hγ_diff.continuousAt.tendsto
    filter_upwards [hγ_tendsto.eventually H.eq_on_zero, hγ_in_zero] with t ht hh0; exact ht hh0
  have hd1 : HasDerivAt (fun t ↦ F₁ (γ t)) (fderiv ℝ F₁ x₀ v) 0 :=
    (by simpa [hγ0] using (H.contDiffAt_fst.differentiableAt one_ne_zero).hasFDerivAt :
      HasFDerivAt F₁ (fderiv ℝ F₁ x₀) (γ 0)).comp_hasDerivAt 0 hγ_deriv
  have hd2 : HasDerivAt (fun t ↦ F₂ (γ t)) (fderiv ℝ F₂ x₀ v) 0 :=
    (by simpa [hγ0] using (H.contDiffAt_snd.differentiableAt one_ne_zero).hasFDerivAt :
      HasFDerivAt F₂ (fderiv ℝ F₂ x₀) (γ 0)).comp_hasDerivAt 0 hγ_deriv
  exact (hd1.congr_of_eventuallyEq hF_eq_γ.symm).unique hd2

end IsTwoPieceC1AcrossAt

end TwoPieceC1Defs

/-! ### 2. $C^1$ Gluing Upgrade Across a Regular Hypersurface -/

section C1GluingUpgrade

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Along $[0, 1]$, if $g : \mathbb{R} \to E'$ is continuous on $[0, 1]$ and differentiable with
derivative $g'$ at all but at most one point of $(0, 1)$ with $\|g'(t)\| \le C$, then
$\|g(1) - g(0)\| \le C$. -/
private lemma norm_sub_le_of_at_most_one_bad_point {g g' : ℝ → E'} {C : ℝ}
    (hC : 0 ≤ C) (hg_cont : ContinuousOn g (Icc 0 1))
    (hbad : ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1,
      ¬ HasDerivAt g (g' t₁) t₁ → ¬ HasDerivAt g (g' t₂) t₂ → t₁ = t₂)
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t → ‖g' t‖ ≤ C) :
    ‖g 1 - g 0‖ ≤ C := by
  classical
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
      (∀ t ∈ Ioo a b, HasDerivAt g (g' t) t) → ‖g b - g a‖ ≤ C * (b - a) := by
    intro a b ha hab hb hdiff
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.continuousWithinAt_iff.mp
      ((hg_cont a ⟨ha, hab.trans hb⟩).mono (Icc_subset_Icc ha hb)) (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hd₂⟩ := Metric.continuousWithinAt_iff.mp
      ((hg_cont b ⟨ha.trans hab, hb⟩).mono (Icc_subset_Icc ha hb)) (ε / 2) (half_pos hε)
    let δ : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) ((b - a) / 3)
    have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) (by linarith)
    have hδ_ba : δ ≤ (b - a) / 3 := min_le_right _ _
    have hmv : ‖g (b - δ) - g (a + δ)‖ ≤ C * ((b - δ) - (a + δ)) :=
      norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (f' := g')
        (fun t ht ↦ (hdiff t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivWithinAt)
        (fun t ht ↦ hbound t ⟨by linarith [ht.1], by linarith [ht.2]⟩
          (hdiff t ⟨by linarith [ht.1], by linarith [ht.2]⟩))
        (b - δ) (right_mem_Icc.mpr (by linarith))
    have hga : ‖g (a + δ) - g a‖ < ε / 2 := by
      have h1 : δ ≤ δ₁ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      simpa [dist_eq_norm] using hd₁ ⟨by linarith, by linarith⟩
        (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]; linarith)
    have hgb : ‖g b - g (b - δ)‖ < ε / 2 := by
      have h2 : δ ≤ δ₂ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
      rw [norm_sub_rev]
      simpa [dist_eq_norm] using hd₂ ⟨by linarith, by linarith⟩
        (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]; linarith)
    have htri : ‖g b - g a‖ ≤
        ‖g b - g (b - δ)‖ + ‖g (b - δ) - g (a + δ)‖ + ‖g (a + δ) - g a‖ := by
      calc ‖g b - g a‖ = ‖(g b - g (b - δ)) + (g (b - δ) - g (a + δ)) + (g (a + δ) - g a)‖ := by
              congr 1; abel
        _ ≤ ‖(g b - g (b - δ)) + (g (b - δ) - g (a + δ))‖ + ‖g (a + δ) - g a‖ := norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    have hC_step : C * ((b - δ) - (a + δ)) ≤ C * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith) hC
    linarith
  by_cases hex : ∃ t₀ ∈ Ioo (0 : ℝ) 1, ¬ HasDerivAt g (g' t₀) t₀
  · obtain ⟨t₀, ht₀, hnd⟩ := hex
    have h1 := hsub le_rfl ht₀.1.le ht₀.2.le fun t ht ↦ by
      by_contra hnt; linarith [ht.2, hbad t ⟨ht.1, ht.2.trans ht₀.2⟩ t₀ ht₀ hnt hnd]
    have h2 := hsub ht₀.1.le ht₀.2.le le_rfl fun t ht ↦ by
      by_contra hnt; linarith [ht.1, hbad t ⟨ht₀.1.trans ht.1, ht.2⟩ t₀ ht₀ hnt hnd]
    have htri : ‖g 1 - g 0‖ ≤ ‖g 1 - g t₀‖ + ‖g t₀ - g 0‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (g 1 - g t₀) (g t₀ - g 0)
    linarith
  · push Not at hex; simpa using hsub le_rfl zero_le_one le_rfl hex

/-- Mean-value increment estimate along a segment `[p, q]` inside a ball where `Dh` is strictly
positive along `q - p`, so `[p, q]` intersects `{h = 0}` at most once. -/
private lemma norm_sub_fderiv_le_of_h_deriv_pos {U : Set E} {h : E → ℝ} {f : E → E'}
    {L : E → E →L[ℝ] E'} {x₀ p q : E} {r ε' : ℝ}
    (hU : IsOpen U) (hh : ContDiffOn ℝ 1 h U) (hf_cont : ContinuousOn f U)
    (hf_off : ∀ x ∈ U, h x ≠ 0 → HasFDerivAt f (L x) x)
    (hε' : 0 < ε') (hr : ∀ z ∈ ball x₀ r, z ∈ U ∧ ‖L z - L x₀‖ ≤ ε')
    (hp : p ∈ ball x₀ r) (hq : q ∈ ball x₀ r)
    (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < fderiv ℝ h (p + t • (q - p)) (q - p)) :
    ‖f q - f p - L x₀ (q - p)‖ ≤ ε' * ‖q - p‖ := by
  let γ : ℝ → E := fun t ↦ p + t • (q - p)
  have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball x₀ r := fun t ht ↦ add_smul_sub_mem_ball hp hq ht
  have hγ_deriv : ∀ t, HasDerivAt γ (q - p) t := fun t ↦ by
    simpa [γ] using (hasDerivAt_const t p).fun_add
      (by simpa using (hasDerivAt_id t).smul_const (q - p))
  let g : ℝ → E' := fun t ↦ f (γ t) - L x₀ (γ t)
  let g' : ℝ → E' := fun t ↦ L (γ t) (q - p) - L x₀ (q - p)
  have hγc : ContinuousOn γ (Icc 0 1) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    (hf_cont.comp hγc fun t ht ↦ (hr _ (hγ_ball t ht)).1).sub
      ((L x₀).continuous.continuousOn.comp hγc (mapsTo_univ _ _))
  have hdiff_off : ∀ t ∈ Ioo (0 : ℝ) 1, h (γ t) ≠ 0 → HasDerivAt g (g' t) t := fun t ht hne ↦
    ((hf_off (γ t) (hr _ (hγ_ball t ⟨ht.1.le, ht.2.le⟩)).1 hne).comp_hasDerivAt t (hγ_deriv t)).sub
      ((L x₀).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t))
  have h_strictMono : StrictMonoOn (fun t ↦ h (γ t)) (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (hh.continuousOn.comp hγc fun t ht ↦ (hr _ (hγ_ball t ht)).1) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hhd : HasDerivAt (fun s ↦ h (γ s)) (fderiv ℝ h (γ t) (q - p)) t :=
      ((hh.contDiffAt (hU.mem_nhds (hr _ (hγ_ball t ⟨ht.1.le, ht.2.le⟩)).1)).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    rw [hhd.deriv]; exact hpos t ht
  have hbad : ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1,
      ¬ HasDerivAt g (g' t₁) t₁ → ¬ HasDerivAt g (g' t₂) t₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ h1 h2
    have hz1 : h (γ t₁) = 0 := by_contra fun hne ↦ h1 (hdiff_off t₁ ht₁ hne)
    have hz2 : h (γ t₂) = 0 := by_contra fun hne ↦ h2 (hdiff_off t₂ ht₂ hne)
    exact h_strictMono.injOn ⟨ht₁.1.le, ht₁.2.le⟩ ⟨ht₂.1.le, ht₂.2.le⟩ (hz1.trans hz2.symm)
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t → ‖g' t‖ ≤ ε' * ‖q - p‖ := fun t ht _ ↦
    calc ‖g' t‖ = ‖(L (γ t) - L x₀) (q - p)‖ := by simp [g']
      _ ≤ ‖L (γ t) - L x₀‖ * ‖q - p‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε' * ‖q - p‖ :=
            mul_le_mul_of_nonneg_right (hr _ (hγ_ball t ⟨ht.1.le, ht.2.le⟩)).2 (norm_nonneg _)
  have hres := norm_sub_le_of_at_most_one_bad_point (mul_nonneg hε'.le (norm_nonneg _))
    hg_cont hbad hbound
  have hrewrite : g 1 - g 0 = f q - f p - L x₀ (q - p) := by
    simp only [g, γ, one_smul, zero_smul, add_zero, add_sub_cancel, map_sub]; abel
  rwa [hrewrite] at hres

/-- **$C^1$ Fréchet derivative gluing across a regular hypersurface.**
Let $U \subseteq E$ be open, let $h : E \to \mathbb{R}$ be $C^1$ on $U$, and let $f : E \to E'$ be
continuous on $U$. Suppose $L : E \to (E \to_L E')$ is continuous on $U$ and satisfies
`HasFDerivAt f (L x) x` at every $x \in U$ with $h(x) \ne 0$. Then at every point $x_0 \in U$
where either $h(x_0) \ne 0$ or $Dh(x_0) \ne 0$, $f$ is Fréchet differentiable at $x_0$ with
derivative $L(x_0)$. -/
theorem hasFDerivAt_of_continuousOn_twoSided_fderiv {U : Set E} {h : E → ℝ} {f : E → E'}
    {L : E → E →L[ℝ] E'} (hU : IsOpen U) (hh : ContDiffOn ℝ 1 h U)
    (hf_cont : ContinuousOn f U) (hL_cont : ContinuousOn L U)
    (hf_off : ∀ x ∈ U, h x ≠ 0 → HasFDerivAt f (L x) x)
    {x₀ : E} (hx₀ : x₀ ∈ U) (hreg : h x₀ ≠ 0 ∨ fderiv ℝ h x₀ ≠ 0) :
    HasFDerivAt f (L x₀) x₀ := by
  rcases hreg with hne | hdh
  · exact hf_off x₀ hx₀ hne
  obtain ⟨w, hdw, -, -⟩ := exists_unit_vec_range_top_closedComplemented hdh
  let M : ℝ := ‖fderiv ℝ h x₀‖ + 1
  let α : ℝ := 2 * M + 1
  let c : ℝ := 1 + 2 * α * ‖w‖
  have hM_pos : 0 < M := by positivity
  have hα_pos : 0 < α := by positivity
  have hc_pos : 0 < c := by positivity
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let ε' : ℝ := ε / c
  have hε'_pos : 0 < ε' := by positivity
  have hdh_cont : ContinuousAt (fderiv ℝ h) x₀ :=
    (hh.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hx₀)
  have hball_nhds : ∀ᶠ z in 𝓝 x₀,
      z ∈ U ∧ ‖L z - L x₀‖ ≤ ε' ∧ ‖fderiv ℝ h z‖ ≤ M ∧ (1 / 2 : ℝ) < fderiv ℝ h z w := by
    have hL_ev : ∀ᶠ z in 𝓝 x₀, ‖L z - L x₀‖ ≤ ε' := by
      filter_upwards [(hL_cont.continuousAt (hU.mem_nhds hx₀)).preimage_mem_nhds
        (ball_mem_nhds (L x₀) hε'_pos)] with z hz
      exact (by simpa [Metric.mem_ball, dist_eq_norm] using hz : ‖L z - L x₀‖ < ε').le
    have hM_ev : ∀ᶠ z in 𝓝 x₀, ‖fderiv ℝ h z‖ ≤ M := by
      filter_upwards [hdh_cont.preimage_mem_nhds (ball_mem_nhds (fderiv ℝ h x₀) one_pos)] with z hz
      have hlt : ‖fderiv ℝ h z - fderiv ℝ h x₀‖ < 1 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      have htri : ‖fderiv ℝ h z‖ ≤ ‖fderiv ℝ h z - fderiv ℝ h x₀‖ + ‖fderiv ℝ h x₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (fderiv ℝ h z - fderiv ℝ h x₀) (fderiv ℝ h x₀)
      linarith
    have hw_ev := (((ContinuousLinearMap.apply ℝ ℝ w).continuous.continuousAt).comp
      hdh_cont).eventually (Ioi_mem_nhds (by rw [hdw]; norm_num : (1 / 2 : ℝ) < fderiv ℝ h x₀ w))
    filter_upwards [hU.mem_nhds hx₀, hL_ev, hM_ev, hw_ev] with z h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hball_nhds
  filter_upwards [ball_mem_nhds (0 : E) (div_pos hr_pos hc_pos)] with v hv
  have hv_lt : ‖v‖ < r / c := by simpa [Metric.mem_ball, dist_eq_norm] using hv
  rcases eq_or_ne v 0 with rfl | hv_ne
  · simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let s : ℝ := α * ‖v‖
  have hs_pos : 0 < s := mul_pos hα_pos hv_pos
  let z : E := x₀ + v + s • w
  have hx₀_ball : x₀ ∈ ball x₀ r := mem_ball_self hr_pos
  have hxv_ball : x₀ + v ∈ ball x₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    have h1c : (1 : ℝ) ≤ c := by
      have : 0 ≤ 2 * α * ‖w‖ := by positivity
      linarith
    exact lt_of_lt_of_le hv_lt ((div_le_iff₀ hc_pos).mpr (by nlinarith))
  have hnorm1 : ‖z - x₀‖ ≤ (1 + α * ‖w‖) * ‖v‖ := by
    rw [show z - x₀ = v + s • w by simp [z, add_assoc]]
    calc ‖v + s • w‖ ≤ ‖v‖ + ‖s • w‖ := norm_add_le _ _
      _ = ‖v‖ + s * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
      _ = (1 + α * ‖w‖) * ‖v‖ := by simp only [s]; ring
  have hz_ball : z ∈ ball x₀ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hle_c : (1 + α * ‖w‖) * ‖v‖ ≤ c * ‖v‖ := by
      have : 0 ≤ α * ‖w‖ := by positivity
      nlinarith
    have hcv : c * ‖v‖ < r := by
      have hmul := mul_lt_mul_of_pos_left hv_lt hc_pos
      rwa [mul_div_cancel₀ r hc_pos.ne'] at hmul
    linarith
  have hr_pair : ∀ y ∈ ball x₀ r, y ∈ U ∧ ‖L y - L x₀‖ ≤ ε' := fun y hy ↦ ⟨(hr hy).1, (hr hy).2.1⟩
  have hseg1 : ‖f z - f x₀ - L x₀ (z - x₀)‖ ≤ ε' * ‖z - x₀‖ := by
    refine norm_sub_fderiv_le_of_h_deriv_pos hU hh hf_cont hf_off hε'_pos hr_pair hx₀_ball hz_ball
      fun t ht ↦ ?_
    have hmem := hr (add_smul_sub_mem_ball hx₀_ball hz_ball ⟨ht.1.le, ht.2.le⟩)
    have hsub : z - x₀ = v + s • w := by simp [z, add_assoc]
    rw [hsub, map_add, map_smul, smul_eq_mul]
    have hM_pt : ‖fderiv ℝ h (x₀ + t • (v + s • w))‖ ≤ M := by simpa [hsub] using hmem.2.2.1
    have hv_bd : |fderiv ℝ h (x₀ + t • (v + s • w)) v| ≤ M * ‖v‖ :=
      calc |fderiv ℝ h (x₀ + t • (v + s • w)) v|
          = ‖fderiv ℝ h (x₀ + t • (v + s • w)) v‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ h (x₀ + t • (v + s • w))‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * ‖v‖ := mul_le_mul_of_nonneg_right hM_pt (norm_nonneg _)
    have hv_lo := neg_le_of_abs_le hv_bd
    have hgt : (1 / 2 : ℝ) < fderiv ℝ h (x₀ + t • (v + s • w)) w := by simpa [hsub] using hmem.2.2.2
    have : M * ‖v‖ < (1 / 2 : ℝ) * s := by simp only [s, α]; linarith
    nlinarith
  have hseg2 : ‖f z - f (x₀ + v) - L x₀ (z - (x₀ + v))‖ ≤ ε' * ‖z - (x₀ + v)‖ := by
    refine norm_sub_fderiv_le_of_h_deriv_pos hU hh hf_cont hf_off hε'_pos hr_pair hxv_ball hz_ball
      fun t ht ↦ ?_
    have hmem := hr (add_smul_sub_mem_ball hxv_ball hz_ball ⟨ht.1.le, ht.2.le⟩)
    have hsub : z - (x₀ + v) = s • w := by simp [z]
    rw [hsub, map_smul, smul_eq_mul]
    have hgt : (1 / 2 : ℝ) < fderiv ℝ h ((x₀ + v) + t • (s • w)) w := by
      simpa [hsub] using hmem.2.2.2
    nlinarith
  have hcombine : f (x₀ + v) - f x₀ - L x₀ v =
      (f z - f x₀ - L x₀ (z - x₀)) - (f z - f (x₀ + v) - L x₀ (z - (x₀ + v))) := by
    have hv_eq : v = (z - x₀) - (z - (x₀ + v)) := by abel
    conv_lhs => rw [hv_eq, map_sub]
    abel_nf
  have hnorm2 : ‖z - (x₀ + v)‖ = α * ‖w‖ * ‖v‖ := by
    rw [show z - (x₀ + v) = s • w by simp [z], norm_smul, Real.norm_of_nonneg hs_pos.le]
    simp only [s]; ring
  calc ‖f (x₀ + v) - f x₀ - L x₀ v‖
      = ‖(f z - f x₀ - L x₀ (z - x₀)) - (f z - f (x₀ + v) - L x₀ (z - (x₀ + v)))‖ := by
          rw [hcombine]
    _ ≤ ‖f z - f x₀ - L x₀ (z - x₀)‖ + ‖f z - f (x₀ + v) - L x₀ (z - (x₀ + v))‖ := norm_sub_le _ _
    _ ≤ ε' * ‖z - x₀‖ + ε' * ‖z - (x₀ + v)‖ := add_le_add hseg1 hseg2
    _ ≤ ε' * ((1 + α * ‖w‖) * ‖v‖) + ε' * (α * ‖w‖ * ‖v‖) := by
          rw [hnorm2]; exact add_le_add (mul_le_mul_of_nonneg_left hnorm1 hε'_pos.le) le_rfl
    _ = ε' * c * ‖v‖ := by simp only [c]; ring
    _ = ε * ‖v‖ := by rw [div_mul_cancel₀ ε hc_pos.ne']

/-- **$C^1$ regularity upgrade across a regular hypersurface.**
If $U \subseteq E$ is open, $h : E \to \mathbb{R}$ is $C^1$ on $U$ with $Dh(x) \ne 0$ whenever
$x \in U$ and $h(x) = 0$, $f : E \to E'$ is continuous on $U$, and $L : E \to (E \to_L E')$ is
continuous on $U$ and matches the Fréchet derivative of $f$ off $\{h = 0\}$, then $f$ is $C^1$ on
all of $U$ with `fderiv ℝ f x = L x` for every $x \in U$. -/
theorem contDiffOn_one_of_continuousOn_twoSided_fderiv {U : Set E} {h : E → ℝ} {f : E → E'}
    {L : E → E →L[ℝ] E'} (hU : IsOpen U) (hh : ContDiffOn ℝ 1 h U)
    (hreg : ∀ x ∈ U, h x = 0 → fderiv ℝ h x ≠ 0)
    (hf_cont : ContinuousOn f U) (hL_cont : ContinuousOn L U)
    (hf_off : ∀ x ∈ U, h x ≠ 0 → HasFDerivAt f (L x) x) :
    ContDiffOn ℝ 1 f U ∧ ∀ x ∈ U, HasFDerivAt f (L x) x := by
  have hdiff : ∀ x ∈ U, HasFDerivAt f (L x) x := fun x hx ↦
    hasFDerivAt_of_continuousOn_twoSided_fderiv hU hh hf_cont hL_cont hf_off hx <|
      if h0 : h x = 0 then Or.inr (hreg x hx h0) else Or.inl h0
  refine ⟨?_, hdiff⟩
  rw [show (1 : ℕ∞ω) = (0 : ℕ) + 1 by rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun x hx ↦ (hdiff x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [Nat.cast_zero, contDiffOn_zero]
  exact hL_cont.congr fun x hx ↦ (hdiff x hx).fderiv

/-- **Two-piece $C^1$ upgrade to genuine $C^1$ at a boundary point.**
If $F$ is two-piece $C^1$ across $\{h = 0\}$ at $x_0$ with branches $F_1, F_2$, and the branch
derivatives agree along $\{h = 0\}$ near $x_0$, then $F$ is $C^1$ at $x_0$ with
$DF(x_0) = DF_1(x_0) = DF_2(x_0)$. -/
theorem IsTwoPieceC1AcrossAt.contDiffAt_of_fderiv_eq {h : E → ℝ} {F₁ F₂ F : E → E'} {x₀ : E}
    (H : IsTwoPieceC1AcrossAt h F₁ F₂ F x₀)
    (hmatch : ∀ᶠ x in 𝓝 x₀, h x = 0 → fderiv ℝ F₁ x = fderiv ℝ F₂ x) :
    ContDiffAt ℝ 1 F x₀ ∧ HasFDerivAt F (fderiv ℝ F₁ x₀) x₀ := by
  classical
  obtain ⟨U₀, hU₀, hF₁, hF₂, hle, hge⟩ := H.2.2.2
  obtain ⟨U_h, hU_h, hh_on⟩ := H.contDiffAt_h.contDiffOn (m := 1) le_rfl (by simp)
  have hdh_ne := (H.contDiffAt_h.continuousAt_fderiv one_ne_zero).eventually_ne H.fderiv_h_ne_zero
  have hgood : ∀ᶠ x in 𝓝 x₀, x ∈ U₀ ∧ x ∈ U_h ∧ fderiv ℝ h x ≠ 0 ∧
      (h x = 0 → fderiv ℝ F₁ x = fderiv ℝ F₂ x) := by
    filter_upwards [hU₀, hU_h, hdh_ne, hmatch] with x h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  obtain ⟨V, hVsub, hVopen, hx₀V⟩ := _root_.mem_nhds_iff.mp hgood
  let L : E → E →L[ℝ] E' := fun x ↦ if h x ≤ 0 then fderiv ℝ F₁ x else fderiv ℝ F₂ x
  have hhV : ContDiffOn ℝ 1 h V := hh_on.mono fun x hx ↦ (hVsub hx).2.1
  have hF₁V : ContDiffOn ℝ 1 F₁ V := hF₁.mono fun x hx ↦ (hVsub hx).1
  have hF₂V : ContDiffOn ℝ 1 F₂ V := hF₂.mono fun x hx ↦ (hVsub hx).1
  have hF_eq : EqOn F (fun x ↦ if h x ≤ 0 then F₁ x else F₂ x) V := fun x hx ↦ by
    by_cases hxle : h x ≤ 0
    · simp only [hxle, ↓reduceIte]; exact hle x (hVsub hx).1 hxle
    · simp only [hxle, ↓reduceIte]; exact hge x (hVsub hx).1 (le_of_not_ge hxle)
  have hF_cont : ContinuousOn F V :=
    (continuousOn_if_le_zero hVopen hhV.continuousOn hF₁V.continuousOn hF₂V.continuousOn
      fun x hx hhx ↦ by rw [← hle x (hVsub hx).1 hhx.le, hge x (hVsub hx).1 hhx.ge]).congr hF_eq
  have hL_cont : ContinuousOn L V :=
    continuousOn_if_le_zero hVopen hhV.continuousOn
      (hF₁V.continuousOn_fderiv_of_isOpen hVopen le_rfl)
      (hF₂V.continuousOn_fderiv_of_isOpen hVopen le_rfl)
      fun x hx hhx ↦ (hVsub hx).2.2.2 hhx
  have hF_off : ∀ x ∈ V, h x ≠ 0 → HasFDerivAt F (L x) x := fun x hx hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [show L x = fderiv ℝ F₁ x from ite_eq_left hlt.le]
      refine ((hF₁V.contDiffAt (hVopen.mem_nhds hx)).differentiableAt
        one_ne_zero).hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [(hhV.continuousOn.isOpen_inter_preimage hVopen isOpen_Iio).mem_nhds
        ⟨hx, hlt⟩] with z hz; exact hle z (hVsub hz.1).1 hz.2.le
    · rw [show L x = fderiv ℝ F₂ x from ite_eq_right (not_le.mpr hgt)]
      refine ((hF₂V.contDiffAt (hVopen.mem_nhds hx)).differentiableAt
        one_ne_zero).hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [(hhV.continuousOn.isOpen_inter_preimage hVopen isOpen_Ioi).mem_nhds
        ⟨hx, hgt⟩] with z hz; exact hge z (hVsub hz.1).1 hz.2.le
  obtain ⟨hFV, hdiffV⟩ := contDiffOn_one_of_continuousOn_twoSided_fderiv hVopen hhV
    (fun x hx _ ↦ (hVsub hx).2.2.1) hF_cont hL_cont hF_off
  have hLx₀ : L x₀ = fderiv ℝ F₁ x₀ := by simp [L, H.h_eq_zero]
  exact ⟨hFV.contDiffAt (hVopen.mem_nhds hx₀V), hLx₀ ▸ hdiffV x₀ hx₀V⟩

end C1GluingUpgrade

/-! ### 3. Rank-One Determinant Identity and Coherent Determinant Sign -/

section CoherentDeterminantSign

/-- **Determinant of an endomorphism fixing a hyperplane pointwise.**
Let $E$ be a finite-dimensional real vector space, $\ell \in E^*$ a nonzero linear functional,
$w \in E$ a vector with $\ell(w) = 1$, and $A \in \mathrm{End}_{\mathbb{R}}(E)$ an endomorphism
that equals the identity on $\ker \ell$. Then $\det A = \ell(A w)$. -/
theorem LinearMap.det_eq_apply_of_eq_id_on_ker {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {ℓ : E →ₗ[ℝ] ℝ} {w : E} (hw : ℓ w = 1)
    {A : E →ₗ[ℝ] E} (hker : ∀ v ∈ LinearMap.ker ℓ, A v = v) :
    LinearMap.det A = ℓ (A w) := by
  have hinv : LinearMap.ker ℓ ≤ (LinearMap.ker ℓ).comap A := fun v hv ↦ by
    change A v ∈ LinearMap.ker ℓ; rwa [hker v hv]
  have hsplit := LinearMap.det_eq_det_mul_det (LinearMap.ker ℓ) A hinv
  have hrest_eq : A.restrict hinv = LinearMap.id := by ext v; exact hker v.1 v.2
  let eQ : (E ⧸ LinearMap.ker ℓ) ≃ₗ[ℝ] ℝ :=
    ℓ.quotKerEquivOfSurjective fun r ↦ ⟨r • w, by simp [hw]⟩
  have hconj : (eQ : (E ⧸ LinearMap.ker ℓ) →ₗ[ℝ] ℝ) ∘ₗ
      ((LinearMap.ker ℓ).mapQ (LinearMap.ker ℓ) A hinv) ∘ₗ
      (eQ.symm : ℝ →ₗ[ℝ] (E ⧸ LinearMap.ker ℓ)) = ℓ (A w) • LinearMap.id := by
    ext
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply, LinearMap.id_apply,
      smul_eq_mul, mul_one]
    have hsymm1 : eQ.symm (1 : ℝ) = Submodule.Quotient.mk w :=
      eQ.injective (by rw [LinearEquiv.apply_symm_apply]; exact hw.symm)
    rw [hsymm1, Submodule.mapQ_apply]; rfl
  have hdet_quot : LinearMap.det ((LinearMap.ker ℓ).mapQ (LinearMap.ker ℓ) A hinv) = ℓ (A w) := by
    rw [← LinearMap.det_conj _ eQ, hconj, LinearMap.det_smul, LinearMap.det_id, mul_one,
      Module.finrank_self, pow_one]
  rw [hsplit, hrest_eq, LinearMap.det_id, hdet_quot, one_mul]

/-- Coherent orientation sign condition `0 < det(L₁⁻¹ ∘ L₂)` on an endomorphism space equals
`0 < det(L₁) * det(L₂)`. -/
theorem coherentDetSign_iff_mul_det_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L₁ L₂ : E ≃L[ℝ] E) :
    0 < LinearMap.det ((L₁.symm.toContinuousLinearMap.comp L₂.toContinuousLinearMap).toLinearMap) ↔
      0 < LinearMap.det (L₁ : E →ₗ[ℝ] E) * LinearMap.det (L₂ : E →ₗ[ℝ] E) := by
  change 0 < LinearMap.det ((L₁.toLinearEquiv.symm : E →ₗ[ℝ] E).comp (L₂ : E →ₗ[ℝ] E)) ↔ _
  rw [LinearMap.det_comp, LinearEquiv.det_coe_symm]
  have hne : LinearMap.det (L₁ : E →ₗ[ℝ] E) ≠ 0 :=
    (LinearEquiv.isUnit_det' L₁.toLinearEquiv).ne_zero
  have hsq : 0 < (LinearMap.det (L₁ : E →ₗ[ℝ] E)) ^ 2 := sq_pos_of_ne_zero hne
  constructor
  · intro h
    rw [show LinearMap.det (L₁ : E →ₗ[ℝ] E) * LinearMap.det (L₂ : E →ₗ[ℝ] E) =
        (LinearMap.det (L₁ : E →ₗ[ℝ] E)) ^ 2 *
          ((LinearMap.det (L₁ : E →ₗ[ℝ] E))⁻¹ * LinearMap.det (L₂ : E →ₗ[ℝ] E)) by
      field_simp [hne]]
    exact mul_pos hsq h
  · intro h
    rw [show (LinearMap.det (L₁ : E →ₗ[ℝ] E))⁻¹ * LinearMap.det (L₂ : E →ₗ[ℝ] E) =
        (LinearMap.det (L₁ : E →ₗ[ℝ] E) * LinearMap.det (L₂ : E →ₗ[ℝ] E)) /
          (LinearMap.det (L₁ : E →ₗ[ℝ] E)) ^ 2 by field_simp [hne]]
    exact div_pos h hsq

/-- Coherent determinant sign on `Fin n → ℝ` expressed via matrix determinants `J₁.det * J₂.det`. -/
theorem coherentDetSign_iff_matrix_det_mul_pos {n : ℕ}
    (L₁ L₂ : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) (J₁ J₂ : Matrix (Fin n) (Fin n) ℝ)
    (hJ₁ : (L₁ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = Matrix.toLin' J₁)
    (hJ₂ : (L₂ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = Matrix.toLin' J₂) :
    0 < LinearMap.det ((L₁.symm.toContinuousLinearMap.comp L₂.toContinuousLinearMap).toLinearMap) ↔
      0 < J₁.det * J₂.det := by
  rw [coherentDetSign_iff_mul_det_pos, hJ₁, hJ₂, LinearMap.det_toLin', LinearMap.det_toLin']

/-- Coherent determinant sign on `EuclideanSpace ℝ (Fin n)` expressed via matrix determinants
with respect to the standard orthonormal basis `EuclideanSpace.basisFun`. -/
theorem coherentDetSign_iff_euclidean_det_mul_pos {n : ℕ}
    (L₁ L₂ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (J₁ J₂ : Matrix (Fin n) (Fin n) ℝ)
    (hJ₁ : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (L₁ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = J₁)
    (hJ₂ : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (L₂ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = J₂) :
    0 < LinearMap.det ((L₁.symm.toContinuousLinearMap.comp L₂.toContinuousLinearMap).toLinearMap) ↔
      0 < J₁.det * J₂.det := by
  rw [coherentDetSign_iff_mul_det_pos,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis, hJ₁, hJ₂]

end CoherentDeterminantSign

/-! ### 4. Two-Piece $PC^1$ Inverse Function Theorem -/

section TwoPieceC1Inverse

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- **Local sign preservation across a regular hypersurface.**
If $G : E \to E$ is $C^1$ near $x_0$, fixes $\{h = 0\}$ pointwise near $x_0$, and satisfies
$D(h \circ G)(x_0) = \lambda \cdot Dh(x_0)$ with $\lambda > 0$, then $G$ strictly preserves the
sign of $h$ near $x_0$. -/
private lemma eventually_sign_preserve_of_fix_zero_set {h : E → ℝ} {G : E → E} {x₀ : E} {lam : ℝ}
    (hlam : 0 < lam) (hh : ContDiffAt ℝ 1 h x₀) (hh0 : h x₀ = 0) (hdh : fderiv ℝ h x₀ ≠ 0)
    (hG : ContDiffAt ℝ 1 G x₀) (hGfix : ∀ᶠ x in 𝓝 x₀, h x = 0 → G x = x)
    (hderiv : fderiv ℝ (h ∘ G) x₀ = lam • fderiv ℝ h x₀) :
    ∀ᶠ x in 𝓝 x₀, (0 < h x → 0 < h (G x)) ∧ (h x < 0 → h (G x) < 0) ∧
      (h x = 0 → h (G x) = 0) := by
  let Dh := fderiv ℝ h x₀
  have hh_strict := hh.hasStrictFDerivAt_fderiv one_ne_zero
  obtain ⟨_, _, hrange, hker⟩ := exists_unit_vec_range_top_closedComplemented hdh
  let Φ := hh_strict.implicitToOpenPartialHomeomorphOfComplemented h Dh hrange hker
  let p₀ : ℝ × Dh.ker := (0, 0)
  have hΦ0 : Φ.symm p₀ = x₀ := by
    simpa [hh0, Φ, p₀] using
      hh_strict.implicitToOpenPartialHomeomorphOfComplemented_symm_self hrange hker
  have hΦx₀ : Φ x₀ = p₀ := by simp [hh0, Φ, p₀]
  have hsrc0 : x₀ ∈ Φ.source :=
    hh_strict.mem_implicitToOpenPartialHomeomorphOfComplemented_source hrange hker
  have htgt0 : p₀ ∈ Φ.target := by
    simpa [hh0, Φ, p₀] using
      hh_strict.mem_implicitToOpenPartialHomeomorphOfComplemented_target hrange hker
  have hΦsymm_c1 : ContDiffAt ℝ 1 Φ.symm p₀ := by
    simpa [hh0, Φ, p₀] using
      hh_strict.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm hh hrange hker
  let q : ℝ × Dh.ker → ℝ := fun p ↦ (h ∘ G) (Φ.symm p)
  have hhG_c1 : ContDiffAt ℝ 1 (h ∘ G) x₀ := (((mem_of_mem_nhds hGfix) hh0).symm ▸ hh).comp x₀ hG
  have hq_c1 : ContDiffAt ℝ 1 q p₀ := (hΦ0.symm ▸ hhG_c1).comp p₀ hΦsymm_c1
  have hq_partial0 : fderiv ℝ q p₀ ((1 : ℝ), 0) = lam := by
    have hcomp_deriv : fderiv ℝ q p₀ = (fderiv ℝ (h ∘ G) x₀).comp (fderiv ℝ Φ.symm p₀) := by
      have h1 : HasFDerivAt (h ∘ G) (fderiv ℝ (h ∘ G) x₀) (Φ.symm p₀) := by
        simpa [hΦ0] using (hhG_c1.differentiableAt one_ne_zero).hasFDerivAt
      exact (h1.comp p₀ (hΦsymm_c1.differentiableAt one_ne_zero).hasFDerivAt).fderiv
    have hlin : (fun t : ℝ ↦ h (Φ.symm (t, (0 : Dh.ker)))) =ᶠ[𝓝 0] id := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds
        (by simpa [p₀] using Φ.open_target.mem_nhds htgt0)] with t ht
      have hfst := congrArg Prod.fst (Φ.right_inv ht)
      simpa [Φ, hh_strict.implicitToOpenPartialHomeomorphOfComplemented_fst hrange hker] using hfst
    have hdh_symm : Dh (fderiv ℝ Φ.symm p₀ ((1 : ℝ), 0)) = 1 := by
      have hh_d : HasFDerivAt h Dh (Φ.symm p₀) := by
        simpa [hΦ0, Dh] using (hh.differentiableAt one_ne_zero).hasFDerivAt
      have hcomp_d := (hh_d.comp p₀
        (hΦsymm_c1.differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt 0
        (hasDerivAt_prod_left 0 (0 : Dh.ker))
      exact (hcomp_d.congr_of_eventuallyEq hlin.symm).unique (hasDerivAt_id (0 : ℝ))
    rw [hcomp_deriv, ContinuousLinearMap.comp_apply, hderiv, smul_apply,
      hdh_symm, smul_eq_mul, mul_one]
  obtain ⟨U_q, hU_q, hq_on⟩ := hq_c1.contDiffOn (m := 1) le_rfl (by simp)
  have hΦsymm_tendsto : Tendsto Φ.symm (𝓝 p₀) (𝓝 x₀) := by
    simpa [hΦ0] using (Φ.continuousAt_symm htgt0).tendsto
  have hq_deriv_cont : ContinuousAt (fun p ↦ fderiv ℝ q p ((1 : ℝ), 0)) p₀ :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Dh.ker))).continuous.continuousAt).comp
      (hq_c1.continuousAt_fderiv one_ne_zero)
  have hgood_p : ∀ᶠ p in 𝓝 p₀,
      p ∈ U_q ∧ p ∈ Φ.target ∧ (h (Φ.symm p) = 0 → G (Φ.symm p) = Φ.symm p) ∧
      0 < fderiv ℝ q p ((1 : ℝ), 0) := by
    filter_upwards [hU_q, Φ.open_target.mem_nhds htgt0, hΦsymm_tendsto.eventually hGfix,
      hq_deriv_cont.eventually (Ioi_mem_nhds (by simpa only [hq_partial0] using hlam))]
      with p h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hgood_p
  have hslice_sign : ∀ p ∈ ball p₀ r,
      (0 < p.1 → 0 < q p) ∧ (p.1 < 0 → q p < 0) ∧ (p.1 = 0 → q p = 0) := by
    intro p hp
    have hpk_mem : ∀ s ∈ Ioo (-r) r, (s, p.2) ∈ ball p₀ r := fun s hs ↦ by
      rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def] at hp ⊢
      have hp2 : ‖p.2‖ < r := (le_max_right _ _).trans_lt (by simpa [p₀] using hp)
      have hs' : ‖s‖ < r := by rw [Real.norm_eq_abs, abs_lt]; exact hs
      simpa [p₀] using max_lt hs' hp2
    have hq0 : q (0, p.2) = 0 := by
      have hinfo := hr (hpk_mem 0 ⟨neg_lt_zero.mpr hr_pos, hr_pos⟩)
      have hh_zero : h (Φ.symm (0, p.2)) = 0 := by
        have hfst := congrArg Prod.fst (Φ.right_inv hinfo.2.1)
        simpa [Φ, hh_strict.implicitToOpenPartialHomeomorphOfComplemented_fst hrange hker]
          using hfst
      simp only [q, Function.comp_apply, hinfo.2.2.1 hh_zero, hh_zero]
    have hmono : StrictMonoOn (fun s ↦ q (s, p.2)) (Ioo (-r) r) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo (-r) r) ?_ ?_
      · intro s hs
        have hq_at := hq_on.contDiffAt
          (mem_of_superset (isOpen_ball.mem_nhds (hpk_mem s hs)) fun z hz ↦ (hr hz).1)
        exact (ContinuousAt.comp (g := q) (f := fun u : ℝ ↦ (u, p.2))
          hq_at.continuousAt (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
      · intro s hs
        rw [interior_Ioo] at hs
        have hsmem := hpk_mem s hs
        have hq_at := hq_on.contDiffAt
          (mem_of_superset (isOpen_ball.mem_nhds hsmem) fun z hz ↦ (hr hz).1)
        have hd : HasDerivAt (fun u : ℝ ↦ q (u, p.2)) (fderiv ℝ q (s, p.2) ((1 : ℝ), 0)) s :=
          (hq_at.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s
            (hasDerivAt_prod_left s p.2)
        rw [hd.deriv]; exact (hr hsmem).2.2.2
    have hp1_in : p.1 ∈ Ioo (-r) r := by
      rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def] at hp
      have h1 : ‖p.1‖ < r := (le_max_left _ _).trans_lt (by simpa [p₀] using hp)
      rwa [Real.norm_eq_abs, abs_lt] at h1
    have h0_in : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr_pos, hr_pos⟩
    refine ⟨fun hpos ↦ by simpa [hq0] using hmono h0_in hp1_in hpos,
      fun hneg ↦ by simpa [hq0] using hmono hp1_in h0_in hneg,
      fun h0 ↦ by have hp_eq : p = (0, p.2) := Prod.ext h0 rfl; rw [hp_eq, hq0]⟩
  have hΦ_tendsto : Tendsto Φ (𝓝 x₀) (𝓝 p₀) := by simpa [hΦx₀] using (Φ.continuousAt hsrc0).tendsto
  filter_upwards [Φ.open_source.mem_nhds hsrc0, hΦ_tendsto.eventually (ball_mem_nhds _ hr_pos)]
    with x hxsrc hxball
  have hΦfst : (Φ x).1 = h x :=
    hh_strict.implicitToOpenPartialHomeomorphOfComplemented_fst hrange hker x
  have hq_eq : q (Φ x) = h (G x) := by simp only [q, Function.comp_apply, Φ.left_inv hxsrc]
  simpa [hΦfst, hq_eq] using hslice_sign (Φ x) hxball

omit [FiniteDimensional ℝ E] in
/-- Glue two local $C^1$ partial homeomorphisms `e₁, e₂` across `{h = 0}` into a two-piece $C^1$
`OpenPartialHomeomorph` once `e₁⁻¹ ∘ F₂` preserves the sign of `h` on an open neighborhood `V₀`. -/
private lemma glue_twoPiece_openPartialHomeomorph {h : E → ℝ} {F₁ F₂ F : E → E'} {x₀ : E}
    {U_F U₀ V₀ : Set E} {e₁ e₂ : OpenPartialHomeomorph E E'}
    (hU₀_sub : U₀ ⊆ U_F) (hF₁_U₀ : ContDiffOn ℝ 1 F₁ U₀) (hF₂_U₀ : ContDiffOn ℝ 1 F₂ U₀)
    (hh_U₀ : ContDiffOn ℝ 1 h U₀)
    (hle_F : ∀ x ∈ U_F, h x ≤ 0 → F x = F₁ x) (hge_F : ∀ x ∈ U_F, 0 ≤ h x → F x = F₂ x)
    (he₁_coe : (e₁ : E → E') = F₁) (he₂_coe : (e₂ : E → E') = F₂)
    (he₁_symm_c1 : ContDiffOn ℝ 1 e₁.symm e₁.target)
    (he₂_symm_c1 : ContDiffOn ℝ 1 e₂.symm e₂.target)
    (hy₀_tgt₁ : F x₀ ∈ e₁.target) (hy₀_tgt₂ : F x₀ ∈ e₂.target)
    (he₁_symm_y₀ : e₁.symm (F x₀) = x₀) (he₂_symm_y₀ : e₂.symm (F x₀) = x₀)
    (hh'_c1 : ContDiffAt ℝ 1 (h ∘ e₁.symm) (F x₀)) (hh'_zero : (h ∘ e₁.symm) (F x₀) = 0)
    (hdh'_ne : fderiv ℝ (h ∘ e₁.symm) (F x₀) ≠ 0)
    (hV₀_open : IsOpen V₀) (hx₀_V₀ : x₀ ∈ V₀)
    (hV₀_sub : ∀ x ∈ V₀, x ∈ e₁.source ∧ x ∈ e₂.source ∧ x ∈ U₀ ∧
      (0 < h x → 0 < h (e₁.symm (F₂ x))) ∧ (h x < 0 → h (e₁.symm (F₂ x)) < 0) ∧
      (h x = 0 → h (e₁.symm (F₂ x)) = 0)) :
    ∃ (e : OpenPartialHomeomorph E E') (h' : E' → ℝ) (G₁ G₂ : E' → E),
      x₀ ∈ e.source ∧ EqOn e F e.source ∧
      IsTwoPieceC1AcrossAt h' G₁ G₂ e.symm (F x₀) ∧
      (∀ x ∈ e.source, h x ≤ 0 ↔ h' (e x) ≤ 0) ∧
      (∀ x ∈ e.source, 0 ≤ h x ↔ 0 ≤ h' (e x)) := by
  classical
  let h' : E' → ℝ := h ∘ e₁.symm
  let W : Set E' := (e₁.symm ⁻¹' V₀ ∩ e₁.target) ∩ (e₂.symm ⁻¹' V₀ ∩ e₂.target)
  have hW_open : IsOpen W :=
    ((inter_comm _ _ ▸ e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target hV₀_open).inter
      (inter_comm _ _ ▸ e₂.continuousOn_symm.isOpen_inter_preimage e₂.open_target hV₀_open))
  have hy₀_W : F x₀ ∈ W :=
    ⟨⟨by simpa [he₁_symm_y₀] using hx₀_V₀, hy₀_tgt₁⟩,
      ⟨by simpa [he₂_symm_y₀] using hx₀_V₀, hy₀_tgt₂⟩⟩
  have hsign_y : ∀ y ∈ W, (0 < h (e₂.symm y) ↔ 0 < h' y) ∧ (h (e₂.symm y) = 0 ↔ h' y = 0) := by
    intro y hy
    have hinfo := hV₀_sub _ hy.2.1
    have hGx₂ : h (e₁.symm (F₂ (e₂.symm y))) = h' y := by
      simp only [h', Function.comp_apply, ← he₂_coe, e₂.right_inv hy.2.2]
    have h1 : 0 < h (e₂.symm y) → 0 < h' y := fun hp ↦ hGx₂ ▸ hinfo.2.2.2.1 hp
    have h2 : h (e₂.symm y) < 0 → h' y < 0 := fun hn ↦ hGx₂ ▸ hinfo.2.2.2.2.1 hn
    have h3 : h (e₂.symm y) = 0 → h' y = 0 := fun hz ↦ hGx₂ ▸ hinfo.2.2.2.2.2 hz
    refine ⟨⟨h1, fun hp ↦ ?_⟩, ⟨h3, fun hz ↦ ?_⟩⟩
    · rcases lt_trichotomy (h (e₂.symm y)) 0 with hlt | heq | hgt
      · linarith [h2 hlt]
      · linarith [h3 heq]
      · exact hgt
    · rcases lt_trichotomy (h (e₂.symm y)) 0 with hlt | heq | hgt
      · linarith [h2 hlt]
      · exact heq
      · linarith [h1 hgt]
  have hF_V₀_eq : EqOn F (fun x ↦ if h x ≤ 0 then F₁ x else F₂ x) V₀ := fun x hx ↦ by
    have hxU := hU₀_sub (hV₀_sub x hx).2.2.1
    by_cases hle' : h x ≤ 0
    · simp only [hle', ↓reduceIte]; exact hle_F x hxU hle'
    · simp only [hle', ↓reduceIte]; exact hge_F x hxU (le_of_not_ge hle')
  have hF_V₀_cont : ContinuousOn F V₀ :=
    (continuousOn_if_le_zero hV₀_open (hh_U₀.continuousOn.mono fun x hx ↦ (hV₀_sub x hx).2.2.1)
      (hF₁_U₀.continuousOn.mono fun x hx ↦ (hV₀_sub x hx).2.2.1)
      (hF₂_U₀.continuousOn.mono fun x hx ↦ (hV₀_sub x hx).2.2.1) fun x hx hhx ↦ by
        have hxU := hU₀_sub (hV₀_sub x hx).2.2.1
        rw [← hle_F x hxU hhx.le, hge_F x hxU hhx.ge]).congr hF_V₀_eq
  let S : Set E := V₀ ∩ F ⁻¹' W
  let inv : E' → E := fun y ↦ if h' y ≤ 0 then e₁.symm y else e₂.symm y
  have hinv_eq_on_zero : ∀ y ∈ W, h' y = 0 → e₁.symm y = e₂.symm y := fun y hy hh'0 ↦ by
    have h2zero : h (e₂.symm y) = 0 := (hsign_y y hy).2.mpr hh'0
    have hx₂U := hU₀_sub (hV₀_sub _ hy.2.1).2.2.1
    have hF12 : F₁ (e₂.symm y) = F₂ (e₂.symm y) := by
      rw [← hle_F _ hx₂U h2zero.le, hge_F _ hx₂U h2zero.ge]
    have hval : e₁ (e₂.symm y) = y := by rw [he₁_coe, hF12, ← he₂_coe, e₂.right_inv hy.2.2]
    calc e₁.symm y = e₁.symm (e₁ (e₂.symm y)) := by rw [hval]
      _ = e₂.symm y := e₁.left_inv (hV₀_sub _ hy.2.1).1
  have hinv_cont : ContinuousOn inv W :=
    continuousOn_if_le_zero hW_open
      (hh_U₀.continuousOn.comp (e₁.continuousOn_symm.mono fun _ hy ↦ hy.1.2)
        fun _ hy ↦ (hV₀_sub _ hy.1.1).2.2.1)
      (e₁.continuousOn_symm.mono fun _ hy ↦ hy.1.2)
      (e₂.continuousOn_symm.mono fun _ hy ↦ hy.2.2) hinv_eq_on_zero
  have hsign_x : ∀ x ∈ V₀, (h x ≤ 0 ↔ h' (F x) ≤ 0) ∧ (0 ≤ h x ↔ 0 ≤ h' (F x)) := fun x hx ↦ by
    have hinfo := hV₀_sub x hx
    have hxU := hU₀_sub hinfo.2.2.1
    rcases le_or_gt (h x) 0 with hle' | hgt
    · have hh'F : h' (F x) = h x := by
        simp only [h', Function.comp_apply, hle_F x hxU hle', ← he₁_coe, e₁.left_inv hinfo.1]
      rw [hh'F]; exact ⟨Iff.rfl, Iff.rfl⟩
    · have hpos : 0 < h' (F x) := by
        simpa only [h', Function.comp_apply, hge_F x hxU hgt.le] using hinfo.2.2.2.1 hgt
      exact ⟨⟨fun hle' ↦ absurd hgt (not_lt.mpr hle'), fun hle' ↦ absurd hpos (not_lt.mpr hle')⟩,
        ⟨fun _ ↦ hpos.le, fun _ ↦ hgt.le⟩⟩
  have hleft_inv : ∀ x ∈ S, inv (F x) = x := fun x hx ↦ by
    have hinfo := hV₀_sub x hx.1
    have hxU := hU₀_sub hinfo.2.2.1
    by_cases hle' : h x ≤ 0
    · rw [show inv (F x) = e₁.symm (F x) from ite_eq_left ((hsign_x x hx.1).1.mp hle'),
        hle_F x hxU hle', ← he₁_coe, e₁.left_inv hinfo.1]
    · rw [show inv (F x) = e₂.symm (F x) from ite_eq_right (mt (hsign_x x hx.1).1.mpr hle'),
        hge_F x hxU (le_of_not_ge hle'), ← he₂_coe, e₂.left_inv hinfo.2.1]
  have hright_inv : ∀ y ∈ W, F (inv y) = y := fun y hy ↦ by
    by_cases hh'le : h' y ≤ 0
    · rw [show inv y = e₁.symm y from ite_eq_left hh'le,
        hle_F _ (hU₀_sub (hV₀_sub _ hy.1.1).2.2.1) hh'le, ← he₁_coe, e₁.right_inv hy.1.2]
    · rw [show inv y = e₂.symm y from ite_eq_right hh'le,
        hge_F _ (hU₀_sub (hV₀_sub _ hy.2.1).2.2.1) ((hsign_y y hy).1.mpr (lt_of_not_ge hh'le)).le,
        ← he₂_coe, e₂.right_inv hy.2.2]
  have hinv_maps : MapsTo inv W S := fun y hy ↦
    ⟨by by_cases hh'le : h' y ≤ 0
        · rw [show inv y = e₁.symm y from ite_eq_left hh'le]; exact hy.1.1
        · rw [show inv y = e₂.symm y from ite_eq_right hh'le]; exact hy.2.1,
      by change F (inv y) ∈ W; rwa [hright_inv y hy]⟩
  let e : OpenPartialHomeomorph E E' :=
    { toFun := F, invFun := inv, source := S, target := W,
      map_source' := fun _ hx ↦ hx.2, map_target' := hinv_maps,
      left_inv' := hleft_inv, right_inv' := hright_inv,
      open_source := hF_V₀_cont.isOpen_inter_preimage hV₀_open hW_open, open_target := hW_open,
      continuousOn_toFun := hF_V₀_cont.mono inter_subset_left, continuousOn_invFun := hinv_cont }
  refine ⟨e, h', e₁.symm, e₂.symm, ⟨hx₀_V₀, hy₀_W⟩, fun _ _ ↦ rfl, ?_,
    fun x hx ↦ (hsign_x x hx.1).1, fun x hx ↦ (hsign_x x hx.1).2⟩
  refine ⟨hh'_c1, hh'_zero, hdh'_ne, W, hW_open.mem_nhds hy₀_W,
    he₁_symm_c1.mono fun _ hy ↦ hy.1.2, he₂_symm_c1.mono fun _ hy ↦ hy.2.2,
    fun _ _ hh'le ↦ ite_eq_left hh'le, fun y hy hh'ge ↦ ?_⟩
  by_cases hh'le : h' y ≤ 0
  · exact (ite_eq_left hh'le).trans (hinv_eq_on_zero y hy (le_antisymm hh'le hh'ge))
  · exact ite_eq_right hh'le

/-- **Two-Piece $PC^1$ Inverse Function Theorem (Gowda 2004 / Scholtes).**
Let $E, E'$ be finite-dimensional real normed spaces and let $F : E \to E'$ be two-piece $C^1$
across $\{h = 0\}$ at $x_0$ with $C^1$ branches $F_1, F_2$. Suppose the branch derivatives at $x_0$
are continuous linear equivalences $L_1, L_2 : E \simeq_L E'$ satisfying the coherent orientation
condition $\det(L_1^{-1} \circ L_2) > 0$.
Then there exist an `OpenPartialHomeomorph` $e : E \to E'$ with $x_0 \in e.\mathrm{source}$
agreeing with $F$ on $e.\mathrm{source}$, a $C^1$ defining function $h' : E' \to \mathbb{R}$ near
$y_0 = F(x_0)$ with $h'(y_0) = 0$ and $Dh'(y_0) \ne 0$, and $C^1$ local inverse branches
$G_1, G_2 : E' \to E$ so $e^{-1}$ is two-piece $C^1$ across $\{h' = 0\}$ at $y_0 = F(x_0)$. -/
theorem IsTwoPieceC1AcrossAt.exists_openPartialHomeomorph_twoPieceC1
    {h : E → ℝ} {F₁ F₂ F : E → E'} {x₀ : E}
    (H : IsTwoPieceC1AcrossAt h F₁ F₂ F x₀)
    (L₁ L₂ : E ≃L[ℝ] E')
    (hL₁ : (L₁ : E →L[ℝ] E') = fderiv ℝ F₁ x₀)
    (hL₂ : (L₂ : E →L[ℝ] E') = fderiv ℝ F₂ x₀)
    (hdet : 0 < LinearMap.det
      ((L₁.symm.toContinuousLinearMap.comp L₂.toContinuousLinearMap).toLinearMap)) :
    ∃ (e : OpenPartialHomeomorph E E') (h' : E' → ℝ) (G₁ G₂ : E' → E),
      x₀ ∈ e.source ∧ EqOn e F e.source ∧
      IsTwoPieceC1AcrossAt h' G₁ G₂ e.symm (F x₀) ∧
      (∀ x ∈ e.source, h x ≤ 0 ↔ h' (e x) ≤ 0) ∧
      (∀ x ∈ e.source, 0 ≤ h x ↔ 0 ≤ h' (e x)) := by
  obtain ⟨U_F, hU_F, hF₁_on, hF₂_on, hle_F, hge_F⟩ := H.2.2.2
  obtain ⟨U_h, hU_h, hh_on⟩ := H.contDiffAt_h.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨U₀, hU₀_sub, hU₀_open, hx₀_U₀⟩ := _root_.mem_nhds_iff.mp (inter_mem hU_F hU_h)
  have hF₁_U₀ : ContDiffOn ℝ 1 F₁ U₀ := hF₁_on.mono (hU₀_sub.trans inter_subset_left)
  have hF₂_U₀ : ContDiffOn ℝ 1 F₂ U₀ := hF₂_on.mono (hU₀_sub.trans inter_subset_left)
  have hh_U₀ : ContDiffOn ℝ 1 h U₀ := hh_on.mono (hU₀_sub.trans inter_subset_right)
  obtain ⟨e₁, he₁_coe, hx₀_e₁, -, he₁_symm_c1⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hF₁_U₀ hU₀_open hx₀_U₀ le_rfl hL₁
  obtain ⟨e₂, he₂_coe, hx₀_e₂, -, he₂_symm_c1⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hF₂_U₀ hU₀_open hx₀_U₀ le_rfl hL₂
  have hy₀_eq₁ : e₁ x₀ = F x₀ := by rw [he₁_coe, H.apply_base_eq.1]
  have hy₀_eq₂ : e₂ x₀ = F x₀ := by rw [he₂_coe, H.apply_base_eq.2]
  have hy₀_tgt₁ : F x₀ ∈ e₁.target := hy₀_eq₁ ▸ e₁.map_source hx₀_e₁
  have hy₀_tgt₂ : F x₀ ∈ e₂.target := hy₀_eq₂ ▸ e₂.map_source hx₀_e₂
  have he₁_symm_y₀ : e₁.symm (F x₀) = x₀ := by rw [← hy₀_eq₁, e₁.left_inv hx₀_e₁]
  have he₂_symm_y₀ : e₂.symm (F x₀) = x₀ := by rw [← hy₀_eq₂, e₂.left_inv hx₀_e₂]
  let G : E → E := e₁.symm ∘ F₂
  have hG_c1 : ContDiffAt ℝ 1 G x₀ :=
    (H.apply_base_eq.2 ▸ he₁_symm_c1.contDiffAt (e₁.open_target.mem_nhds hy₀_tgt₁)).comp x₀
      H.contDiffAt_snd
  have hG_fix : ∀ᶠ x in 𝓝 x₀, h x = 0 → G x = x := by
    filter_upwards [e₁.open_source.mem_nhds hx₀_e₁, H.eq_on_zero] with x hxe₁ heq hh0
    simp only [G, Function.comp_apply, ← heq hh0, ← he₁_coe, e₁.left_inv hxe₁]
  let A : E →L[ℝ] E := L₁.symm.toContinuousLinearMap.comp L₂.toContinuousLinearMap
  have he₁_symm_fderiv : HasFDerivAt e₁.symm (L₁.symm : E' →L[ℝ] E) (F x₀) := by
    have hsymm_diff := ((he₁_symm_c1.contDiffAt (e₁.open_target.mem_nhds hy₀_tgt₁)).differentiableAt
      one_ne_zero).hasFDerivAt
    have hcomp_id : (e₁.symm ∘ F₁) =ᶠ[𝓝 x₀] id := by
      filter_upwards [e₁.open_source.mem_nhds hx₀_e₁] with x hx
      simp [Function.comp_apply, ← he₁_coe, e₁.left_inv hx]
    have hsymm_d' : HasFDerivAt e₁.symm (fderiv ℝ e₁.symm (F x₀)) (F₁ x₀) :=
      H.apply_base_eq.1 ▸ hsymm_diff
    have hF₁_d : HasFDerivAt F₁ (L₁ : E →L[ℝ] E') x₀ :=
      hL₁.symm ▸ (H.contDiffAt_fst.differentiableAt one_ne_zero).hasFDerivAt
    have hprod_id : (fderiv ℝ e₁.symm (F x₀)).comp (L₁ : E →L[ℝ] E') = ContinuousLinearMap.id ℝ E :=
      ((hsymm_d'.comp x₀ hF₁_d).congr_of_eventuallyEq hcomp_id.symm).unique (hasFDerivAt_id x₀)
    have hfderiv_eq : fderiv ℝ e₁.symm (F x₀) = (L₁.symm : E' →L[ℝ] E) := by
      ext y; simpa using DFunLike.congr_fun hprod_id (L₁.symm y)
    rwa [hfderiv_eq] at hsymm_diff
  have hG_hasFDeriv : HasFDerivAt G A x₀ :=
    (H.apply_base_eq.2 ▸ he₁_symm_fderiv).comp x₀
      (hL₂.symm ▸ (H.contDiffAt_snd.differentiableAt one_ne_zero).hasFDerivAt)
  have hA_ker : ∀ v ∈ LinearMap.ker (fderiv ℝ h x₀ : E →ₗ[ℝ] ℝ), A v = v := fun v hv ↦ by
    have heq : L₁ v = L₂ v := by
      rw [show L₁ v = fderiv ℝ F₁ x₀ v by simpa using DFunLike.congr_fun hL₁ v,
        show L₂ v = fderiv ℝ F₂ x₀ v by simpa using DFunLike.congr_fun hL₂ v, H.fderiv_eq_on_ker hv]
    simp only [A, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ← heq,
      ContinuousLinearEquiv.symm_apply_apply]
  obtain ⟨w, hdw, -, -⟩ := exists_unit_vec_range_top_closedComplemented H.fderiv_h_ne_zero
  let lam : ℝ := LinearMap.det A.toLinearMap
  have hlam_eq : lam = fderiv ℝ h x₀ (A w) :=
    LinearMap.det_eq_apply_of_eq_id_on_ker (ℓ := (fderiv ℝ h x₀).toLinearMap) hdw hA_ker
  have hhG_fderiv : fderiv ℝ (h ∘ G) x₀ = lam • fderiv ℝ h x₀ := by
    have hh_d : HasFDerivAt h (fderiv ℝ h x₀) (G x₀) := by
      rw [(mem_of_mem_nhds hG_fix) H.h_eq_zero]
      exact (H.contDiffAt_h.differentiableAt one_ne_zero).hasFDerivAt
    rw [(hh_d.comp x₀ hG_hasFDeriv).fderiv]
    ext v
    have hv_ker : v - (fderiv ℝ h x₀ v) • w ∈ LinearMap.ker (fderiv ℝ h x₀ : E →ₗ[ℝ] ℝ) := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_smul, hdw, smul_eq_mul,
        mul_one, sub_self]
    have hAv : A v = v + (fderiv ℝ h x₀ v) • (A w - w) := by
      have h1 := hA_ker _ hv_ker
      rw [map_sub, map_smul] at h1
      calc A v = (A v - (fderiv ℝ h x₀ v) • A w) + (fderiv ℝ h x₀ v) • A w := by abel
        _ = (v - (fderiv ℝ h x₀ v) • w) + (fderiv ℝ h x₀ v) • A w := by rw [h1]
        _ = v + (fderiv ℝ h x₀ v) • (A w - w) := by rw [smul_sub]; abel
    simp only [ContinuousLinearMap.comp_apply, smul_apply, hAv, map_add,
      map_smul, map_sub, hdw, smul_eq_mul, hlam_eq]
    ring
  have hG_sign := eventually_sign_preserve_of_fix_zero_set hdet H.contDiffAt_h H.h_eq_zero
    H.fderiv_h_ne_zero hG_c1 hG_fix hhG_fderiv
  have hh'_c1 : ContDiffAt ℝ 1 (h ∘ e₁.symm) (F x₀) :=
    (he₁_symm_y₀.symm ▸ H.contDiffAt_h).comp (F x₀)
      (he₁_symm_c1.contDiffAt (e₁.open_target.mem_nhds hy₀_tgt₁))
  have hh'_zero : (h ∘ e₁.symm) (F x₀) = 0 := by
    simp only [Function.comp_apply, he₁_symm_y₀, H.h_eq_zero]
  have hdh'_ne : fderiv ℝ (h ∘ e₁.symm) (F x₀) ≠ 0 := by
    have hh_d : HasFDerivAt h (fderiv ℝ h x₀) (e₁.symm (F x₀)) :=
      he₁_symm_y₀.symm ▸ (H.contDiffAt_h.differentiableAt one_ne_zero).hasFDerivAt
    have hd_h' : fderiv ℝ (h ∘ e₁.symm) (F x₀) = (fderiv ℝ h x₀).comp (L₁.symm : E' →L[ℝ] E) :=
      (hh_d.comp (F x₀) he₁_symm_fderiv).fderiv
    intro hzero; apply H.fderiv_h_ne_zero; ext v
    simpa using DFunLike.congr_fun (hd_h'.symm.trans hzero) (L₁ v)
  have hV₀_nhds : ∀ᶠ x in 𝓝 x₀, x ∈ e₁.source ∧ x ∈ e₂.source ∧ x ∈ U₀ ∧
      (0 < h x → 0 < h (G x)) ∧ (h x < 0 → h (G x) < 0) ∧ (h x = 0 → h (G x) = 0) := by
    filter_upwards [e₁.open_source.mem_nhds hx₀_e₁, e₂.open_source.mem_nhds hx₀_e₂,
      hU₀_open.mem_nhds hx₀_U₀, hG_sign] with x h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4.1, h4.2.1, h4.2.2⟩
  obtain ⟨V₀, hV₀_sub, hV₀_open, hx₀_V₀⟩ := _root_.mem_nhds_iff.mp hV₀_nhds
  exact glue_twoPiece_openPartialHomeomorph (hU₀_sub.trans inter_subset_left) hF₁_U₀ hF₂_U₀ hh_U₀
    hle_F hge_F he₁_coe he₂_coe he₁_symm_c1 he₂_symm_c1 hy₀_tgt₁ hy₀_tgt₂ he₁_symm_y₀ he₂_symm_y₀
    hh'_c1 hh'_zero hdh'_ne hV₀_open hx₀_V₀ hV₀_sub

/-- Existential branch version of the two-piece $PC^1$ inverse function theorem. -/
theorem HasTwoPieceC1AcrossAt.exists_openPartialHomeomorph_twoPieceC1
    {h : E → ℝ} {F : E → E'} {x₀ : E}
    (H : HasTwoPieceC1AcrossAt h F x₀)
    (hdet : ∀ F₁ F₂, IsTwoPieceC1AcrossAt h F₁ F₂ F x₀ →
      ∃ L₁ L₂ : E ≃L[ℝ] E', (L₁ : E →L[ℝ] E') = fderiv ℝ F₁ x₀ ∧
        (L₂ : E →L[ℝ] E') = fderiv ℝ F₂ x₀ ∧
        0 < LinearMap.det
          ((L₁.symm.toContinuousLinearMap.comp L₂.toContinuousLinearMap).toLinearMap)) :
    ∃ (e : OpenPartialHomeomorph E E') (h' : E' → ℝ),
      x₀ ∈ e.source ∧ EqOn e F e.source ∧ HasTwoPieceC1AcrossAt h' e.symm (F x₀) := by
  obtain ⟨F₁, F₂, h12⟩ := H
  obtain ⟨L₁, L₂, hL₁, hL₂, hd⟩ := hdet F₁ F₂ h12
  obtain ⟨e, h', _, _, hx₀, heF, hinv, -, -⟩ :=
    h12.exists_openPartialHomeomorph_twoPieceC1 L₁ L₂ hL₁ hL₂ hd
  exact ⟨e, h', hx₀, heF, hinv.hasTwoPieceC1AcrossAt⟩

/-- **Smooth ($C^1$) inverse function theorem specialization** matching the two-piece API:
if $F : E \to E'$ is $C^1$ at $x_0$ with invertible derivative $L : E \simeq_L E'$, then $F$
restricts to an `OpenPartialHomeomorph` around $x_0$ whose inverse is $C^1$ on its entire open
target. -/
theorem ContDiffAt.exists_openPartialHomeomorph_contDiffOn
    {F : E → E'} {x₀ : E} (hF : ContDiffAt ℝ 1 F x₀) (L : E ≃L[ℝ] E')
    (hL : (L : E →L[ℝ] E') = fderiv ℝ F x₀) :
    ∃ e : OpenPartialHomeomorph E E',
      x₀ ∈ e.source ∧ EqOn e F e.source ∧ ContDiffOn ℝ 1 e.symm e.target := by
  obtain ⟨U, hU, hFU⟩ := hF.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨V, hVU, hVopen, hx₀V⟩ := _root_.mem_nhds_iff.mp hU
  obtain ⟨e, he_coe, hx₀_e, -, he_symm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph (hFU.mono hVU) hVopen hx₀V le_rfl hL
  exact ⟨e, hx₀_e, fun _ _ ↦ by rw [he_coe], he_symm⟩

end TwoPieceC1Inverse

/-! ### 5. Two-Piece Topological and Transversal Homeomorphism Gluing -/

section TopologicalGluing

/-- **Two-piece injectivity gluing via a separating function.**
Given a switching-time function $\tau : S \to \mathbb{R}$ with $a \le \tau(s) \le b$, sub-regions
$S_1 = \{(t, s) \in \mathbb{R} \times S : a \le t \le \tau(s)\}$ and
$S_2 = \{(t, s) \in \mathbb{R} \times S : \tau(s) \le t \le b\}$, and a map
$\Phi : \mathbb{R} \times S \to Y$ that is injective on $S_1$ and injective on $S_2$: if a
separating function $\varphi : Y \to \mathbb{R}$ satisfies $\varphi(\Phi(t, s)) < 0$ for
$a \le t < \tau(s)$, $\varphi(\Phi(\tau(s), s)) = 0$ for all $s \in S$, and
$\varphi(\Phi(t, s)) > 0$ for $\tau(s) < t \le b$, then $\Phi$ is injective on $S_1 \cup S_2$. -/
theorem injOn_union_of_separating_fun {S Y : Type*} {τ : S → ℝ} {a b : ℝ}
    {Φ : ℝ × S → Y} {φ : Y → ℝ}
    (hτ : ∀ s, a ≤ τ s ∧ τ s ≤ b)
    (hS₁ : InjOn Φ {p : ℝ × S | a ≤ p.1 ∧ p.1 ≤ τ p.2})
    (hS₂ : InjOn Φ {p : ℝ × S | τ p.2 ≤ p.1 ∧ p.1 ≤ b})
    (hneg : ∀ p : ℝ × S, a ≤ p.1 → p.1 < τ p.2 → φ (Φ p) < 0)
    (hzero : ∀ s : S, φ (Φ (τ s, s)) = 0)
    (hpos : ∀ p : ℝ × S, τ p.2 < p.1 → p.1 ≤ b → 0 < φ (Φ p)) :
    InjOn Φ ({p : ℝ × S | a ≤ p.1 ∧ p.1 ≤ τ p.2} ∪
      {p : ℝ × S | τ p.2 ≤ p.1 ∧ p.1 ≤ b}) := by
  have hcross : ∀ p q : ℝ × S,
      (a ≤ p.1 ∧ p.1 ≤ τ p.2) → (τ q.2 ≤ q.1 ∧ q.1 ≤ b) → Φ p = Φ q → p = q := by
    intro p q hp₁ hq₂ hpq
    have hφeq : φ (Φ p) = φ (Φ q) := congrArg φ hpq
    rcases lt_or_eq_of_le hp₁.2 with hplt | hpeq
    · have hφp := hneg p hp₁.1 hplt
      rcases lt_or_eq_of_le hq₂.1 with hqgt | hqeq
      · linarith [hpos q hqgt hq₂.2]
      · have hq_pair : q = (τ q.2, q.2) := Prod.ext hqeq.symm rfl
        have hφq : φ (Φ q) = 0 := by rw [hq_pair]; exact hzero q.2
        linarith
    · rcases lt_or_eq_of_le hq₂.1 with hqgt | hqeq
      · have hp_pair : p = (τ p.2, p.2) := Prod.ext hpeq rfl
        have hφp : φ (Φ p) = 0 := by rw [hp_pair]; exact hzero p.2
        linarith [hpos q hqgt hq₂.2]
      · exact hS₂ ⟨hpeq.ge, hpeq ▸ (hτ p.2).2⟩ hq₂ hpq
  intro p hp q hq hpq
  rcases hp with hp₁ | hp₂ <;> rcases hq with hq₁ | hq₂
  · exact hS₁ hp₁ hq₁ hpq
  · exact hcross p q hp₁ hq₂ hpq
  · exact (hcross q p hq₁ hp₂ hpq.symm).symm
  · exact hS₂ hp₂ hq₂ hpq

/-- **Compact two-piece homeomorphism gluing.**
In the setting of `injOn_union_of_separating_fun`, if $\Phi$ is continuous on a compact subset
$K \subseteq S_1 \cup S_2$ into a Hausdorff space $Y$, then $\Phi$ restricts to a homeomorphism
$K \simeq_t \Phi(K)$. -/
theorem exists_homeomorph_image_of_separating_fun {S Y : Type*}
    [TopologicalSpace S] [TopologicalSpace Y] [T2Space Y]
    {τ : S → ℝ} {a b : ℝ} {Φ : ℝ × S → Y} {φ : Y → ℝ}
    (hτ : ∀ s, a ≤ τ s ∧ τ s ≤ b)
    (hS₁ : InjOn Φ {p : ℝ × S | a ≤ p.1 ∧ p.1 ≤ τ p.2})
    (hS₂ : InjOn Φ {p : ℝ × S | τ p.2 ≤ p.1 ∧ p.1 ≤ b})
    (hneg : ∀ p : ℝ × S, a ≤ p.1 → p.1 < τ p.2 → φ (Φ p) < 0)
    (hzero : ∀ s : S, φ (Φ (τ s, s)) = 0)
    (hpos : ∀ p : ℝ × S, τ p.2 < p.1 → p.1 ≤ b → 0 < φ (Φ p))
    {K : Set (ℝ × S)}
    (hK_sub : K ⊆ {p : ℝ × S | a ≤ p.1 ∧ p.1 ≤ τ p.2} ∪
      {p : ℝ × S | τ p.2 ≤ p.1 ∧ p.1 ≤ b})
    (hK_comp : IsCompact K) (hΦ_cont : ContinuousOn Φ K) :
    ∃ e : K ≃ₜ (Φ '' K), ∀ p : K, (e p : Y) = Φ p := by
  have hinj_K : InjOn Φ K :=
    (injOn_union_of_separating_fun hτ hS₁ hS₂ hneg hzero hpos).mono hK_sub
  let f : K → (Φ '' K) := fun p ↦ ⟨Φ p.1, mem_image_of_mem Φ p.2⟩
  have hf_bij : Bijective f :=
    ⟨fun p q hpq ↦ Subtype.ext (hinj_K p.2 q.2 (congrArg Subtype.val hpq)),
      fun y ↦ let ⟨x, hxK, hxy⟩ := y.2; ⟨⟨x, hxK⟩, Subtype.ext hxy⟩⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)
    (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hΦ_cont) _), fun _ ↦ rfl⟩

/-- **Pointwise sign separation from positive one-sided derivatives.**
If $g : \mathbb{R} \to \mathbb{R}$ satisfies $g(\tau) = 0$ and admits positive left derivative
$c_1 > 0$ on $(-\infty, \tau)$ and positive right derivative $c_2 > 0$ on $(\tau, \infty)$ at
$\tau$, then there exists $\delta > 0$ such that $g(t) < 0$ on $(\tau - \delta, \tau)$ and
$g(t) > 0$ on $(\tau, \tau + \delta)$. -/
theorem exists_separating_at_of_hasDerivWithinAt_pos {g : ℝ → ℝ} {τ c₁ c₂ : ℝ}
    (hg0 : g τ = 0) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hdL : HasDerivWithinAt g c₁ (Iio τ) τ) (hdR : HasDerivWithinAt g c₂ (Ioi τ) τ) :
    ∃ δ > 0, ∀ t ∈ Ioo (τ - δ) (τ + δ), (t < τ → g t < 0) ∧ (τ < t → 0 < g t) := by
  have hL : ∀ᶠ t in 𝓝[<] τ, 0 < slope g τ t := by
    have htd := (hasDerivWithinAt_iff_tendsto_slope.mp hdL).eventually (Ioi_mem_nhds hc₁)
    rwa [show Iio τ \ {τ} = Iio τ from
      sdiff_eq_left.mpr (disjoint_singleton_right.mpr (lt_irrefl τ))] at htd
  have hR : ∀ᶠ t in 𝓝[>] τ, 0 < slope g τ t := by
    have htd := (hasDerivWithinAt_iff_tendsto_slope.mp hdR).eventually (Ioi_mem_nhds hc₂)
    rwa [show Ioi τ \ {τ} = Ioi τ from
      sdiff_eq_left.mpr (disjoint_singleton_right.mpr (lt_irrefl τ))] at htd
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.mem_nhdsWithin_iff.mp hL
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.mem_nhdsWithin_iff.mp hR
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht ↦ ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩⟩
  · have hmem : t ∈ ball τ δ₁ ∩ Iio τ := by
      refine ⟨?_, hlt⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1, min_le_left δ₁ δ₂], by linarith [ht.2, min_le_left δ₁ δ₂]⟩
    have hsl : 0 < (t - τ)⁻¹ * g t := by simpa [slope_def_field, hg0, div_eq_inv_mul] using h1 hmem
    have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hsl
    rwa [mul_inv_cancel_left₀ (sub_ne_zero.mpr hlt.ne)] at hneg
  · have hmem : t ∈ ball τ δ₂ ∩ Ioi τ := by
      refine ⟨?_, hgt⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1, min_le_right δ₁ δ₂], by linarith [ht.2, min_le_right δ₁ δ₂]⟩
    have hsl : 0 < (t - τ)⁻¹ * g t := by simpa [slope_def_field, hg0, div_eq_inv_mul] using h2 hmem
    have hpos := mul_pos (sub_pos.mpr hgt) hsl
    rwa [mul_inv_cancel_left₀ (sub_ne_zero.mpr hgt.ne')] at hpos

/-- **Uniform sign separation from positive one-sided derivatives across a switching graph.**
Let $\tau : S \to \mathbb{R}$ be continuous at $s_0$, and let $g(t, s) = \varphi(\Phi(t, s))$
satisfy $g(\tau(s), s) = 0$ near $s_0$. Suppose that on a neighborhood of $(\tau(s_0), s_0)$,
$t \mapsto g(t, s)$ is continuous and admits continuous left derivative $d_L$ on
$\{t < \tau(s)\}$ and continuous right derivative $d_R$ on $\{t > \tau(s)\}$ with
$d_L(\tau(s_0), s_0) > 0$ and $d_R(\tau(s_0), s_0) > 0$. Then on a neighborhood
$(\tau(s_0) - \delta, \tau(s_0) + \delta) \times V$ of $(\tau(s_0), s_0)$, $g(t, s) < 0$ for
$t < \tau(s)$ and $g(t, s) > 0$ for $t > \tau(s)$. -/
theorem exists_separating_of_oneSided_deriv_pos {S Y : Type*} [TopologicalSpace S]
    {τ : S → ℝ} {s₀ : S} {Φ : ℝ × S → Y} {φ : Y → ℝ} {dL dR : ℝ × S → ℝ}
    (hτ_cont : ContinuousAt τ s₀)
    (hzero : ∀ᶠ s in 𝓝 s₀, φ (Φ (τ s, s)) = 0)
    (hg_cont : ∀ᶠ p in 𝓝 (τ s₀, s₀), ContinuousAt (fun t ↦ φ (Φ (t, p.2))) p.1)
    (hdL_cont : ContinuousAt dL (τ s₀, s₀)) (hdR_cont : ContinuousAt dR (τ s₀, s₀))
    (hdL_pos : 0 < dL (τ s₀, s₀)) (hdR_pos : 0 < dR (τ s₀, s₀))
    (hdL : ∀ᶠ p in 𝓝 (τ s₀, s₀), p.1 < τ p.2 → HasDerivAt (fun t ↦ φ (Φ (t, p.2))) (dL p) p.1)
    (hdR : ∀ᶠ p in 𝓝 (τ s₀, s₀), τ p.2 < p.1 → HasDerivAt (fun t ↦ φ (Φ (t, p.2))) (dR p) p.1) :
    ∃ (δ : ℝ) (V : Set S), 0 < δ ∧ IsOpen V ∧ s₀ ∈ V ∧
      (∀ s ∈ V, |τ s - τ s₀| < δ / 2) ∧
      (∀ s ∈ V, ∀ t ∈ Ioo (τ s₀ - δ) (τ s₀ + δ),
        (t < τ s → φ (Φ (t, s)) < 0) ∧
        (t = τ s → φ (Φ (t, s)) = 0) ∧
        (τ s < t → 0 < φ (Φ (t, s)))) := by
  have hprod : ∀ᶠ p in 𝓝 (τ s₀, s₀),
      ContinuousAt (fun t ↦ φ (Φ (t, p.2))) p.1 ∧ 0 < dL p ∧ 0 < dR p ∧
      (p.1 < τ p.2 → HasDerivAt (fun t ↦ φ (Φ (t, p.2))) (dL p) p.1) ∧
      (τ p.2 < p.1 → HasDerivAt (fun t ↦ φ (Φ (t, p.2))) (dR p) p.1) := by
    filter_upwards [hg_cont, hdL_cont.eventually (Ioi_mem_nhds hdL_pos),
      hdR_cont.eventually (Ioi_mem_nhds hdR_pos), hdL, hdR] with p h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hprod
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := hprod
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hP
  have hV_ev : ∀ᶠ s in 𝓝 s₀, Q s ∧ φ (Φ (τ s, s)) = 0 ∧ |τ s - τ s₀| < δ / 2 := by
    filter_upwards [hQ, hzero,
      hτ_cont.preimage_mem_nhds (ball_mem_nhds (τ s₀) (half_pos hδ_pos))] with s h1 h2 h3
    exact ⟨h1, h2, by simpa [Metric.mem_ball, Real.dist_eq] using h3⟩
  obtain ⟨V, hVsub, hVopen, hs₀V⟩ := _root_.mem_nhds_iff.mp hV_ev
  refine ⟨δ, V, hδ_pos, hVopen, hs₀V, fun s hs ↦ (hVsub hs).2.2, fun s hs t ht ↦ ?_⟩
  have hQ_s := (hVsub hs).1
  have hzero_s := (hVsub hs).2.1
  have hτ_in : τ s ∈ Ioo (τ s₀ - δ) (τ s₀ + δ) := by
    have hlt := abs_lt.mp (hVsub hs).2.2; exact ⟨by linarith, by linarith⟩
  have hmem_P : ∀ u ∈ Ioo (τ s₀ - δ) (τ s₀ + δ), P u := fun u hu ↦ by
    apply hδ; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine ⟨fun hlt ↦ ?_, fun heq ↦ by rw [heq, hzero_s], fun hgt ↦ ?_⟩
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u ↦ φ (Φ (u, s))) (fun u ↦ dL (u, s))
      hlt (fun u hu ↦ (hPQ (hmem_P u ⟨lt_of_lt_of_le ht.1 hu.1, lt_of_le_of_lt hu.2 hτ_in.2⟩)
        hQ_s).1.continuousWithinAt)
      (fun u hu ↦ (hPQ (hmem_P u ⟨ht.1.trans hu.1, hu.2.trans hτ_in.2⟩) hQ_s).2.2.2.1 hu.2)
    have hc_pos := (hPQ (hmem_P c ⟨ht.1.trans hc.1, hc.2.trans hτ_in.2⟩) hQ_s).2.1
    rw [hzero_s, zero_sub] at hslope
    linarith [(div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp (hslope ▸ hc_pos)]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u ↦ φ (Φ (u, s))) (fun u ↦ dR (u, s))
      hgt (fun u hu ↦ (hPQ (hmem_P u ⟨lt_of_lt_of_le hτ_in.1 hu.1, lt_of_le_of_lt hu.2 ht.2⟩)
        hQ_s).1.continuousWithinAt)
      (fun u hu ↦ (hPQ (hmem_P u ⟨hτ_in.1.trans hu.1, hu.2.trans ht.2⟩) hQ_s).2.2.2.2 hu.1)
    have hc_pos := (hPQ (hmem_P c ⟨hτ_in.1.trans hc.1, hc.2.trans ht.2⟩) hQ_s).2.2.1
    rw [hzero_s, sub_zero] at hslope
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hgt)).mp (hslope ▸ hc_pos)

end TopologicalGluing

/-! ### 6. Domain-Authentic Witnesses and Sharpness Counterexample -/

section Witnesses

private lemma fderiv_prod_fst_ne_zero : fderiv ℝ (Prod.fst : ℝ × ℝ → ℝ) (0, 0) ≠ 0 := by
  have hfst : fderiv ℝ (Prod.fst : ℝ × ℝ → ℝ) (0, 0) = ContinuousLinearMap.fst ℝ ℝ ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fderiv
  rw [hfst]; intro h0; have := DFunLike.congr_fun h0 ((1 : ℝ), (0 : ℝ)); simp at this

/-- Positive `[Nontrivial]` witness on $\mathbb{R} \times \mathbb{R}$:
$(x, y) \mapsto (\text{if } x \le 0 \text{ then } x \text{ else } 2x + x^2, y)$ is two-piece $C^1$
across $\{x = 0\}$ at $(0, 0)$ with branches $(x, y) \mapsto (x, y)$ and
$(x, y) \mapsto (2x + x^2, y)$. -/
theorem isTwoPieceC1AcrossAt_witness :
    IsTwoPieceC1AcrossAt (Prod.fst : ℝ × ℝ → ℝ)
      (fun p : ℝ × ℝ ↦ p) (fun p : ℝ × ℝ ↦ (2 * p.1 + p.1 ^ 2, p.2))
      (fun p : ℝ × ℝ ↦ (if p.1 ≤ 0 then p.1 else 2 * p.1 + p.1 ^ 2, p.2)) (0, 0) := by
  refine ⟨contDiff_fst.contDiffAt, rfl, fderiv_prod_fst_ne_zero, univ, univ_mem,
    contDiff_id.contDiffOn,
    (((contDiff_const.mul contDiff_fst).add (contDiff_fst.pow 2)).prodMk contDiff_snd).contDiffOn,
    fun _ _ hle ↦ by simp only [hle, ↓reduceIte], fun p _ hge ↦ ?_⟩
  by_cases hle : p.1 ≤ 0
  · simp [le_antisymm hle hge]
  · simp only [hle, ↓reduceIte]

/-- Active witness for `IsTwoPieceC1AcrossAt.exists_openPartialHomeomorph_twoPieceC1` on
$\mathbb{R} \times \mathbb{R}$: coherent determinant $\det(L_1^{-1} \circ L_2) = 2 > 0$ yields a
local two-piece $C^1$ `OpenPartialHomeomorph` inverse at $(0, 0)$. -/
theorem exists_openPartialHomeomorph_twoPieceC1_witness :
    ∃ (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (h' : ℝ × ℝ → ℝ) (G₁ G₂ : ℝ × ℝ → ℝ × ℝ),
      ((0 : ℝ), (0 : ℝ)) ∈ e.source ∧
      EqOn e (fun p : ℝ × ℝ ↦ (if p.1 ≤ 0 then p.1 else 2 * p.1 + p.1 ^ 2, p.2)) e.source ∧
      IsTwoPieceC1AcrossAt h' G₁ G₂ e.symm (0, 0) := by
  let L₁ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)
  let L₂ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toLinearEquiv :=
        { toFun := fun p ↦ (2 * p.1, p.2)
          invFun := fun p ↦ (p.1 / 2, p.2)
          left_inv := fun _ ↦ Prod.ext (by ring) rfl
          right_inv := fun _ ↦ Prod.ext (by ring) rfl
          map_add' := fun _ _ ↦ Prod.ext (by simp only [Prod.fst_add]; ring) rfl
          map_smul' := fun _ _ ↦ Prod.ext (by
            simp only [Prod.smul_fst, smul_eq_mul, RingHom.id_apply]; ring) rfl }
      continuous_toFun := (continuous_const.mul continuous_fst).prodMk continuous_snd
      continuous_invFun := (continuous_fst.div_const 2).prodMk continuous_snd }
  have hL₁ : (L₁ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = fderiv ℝ (fun p : ℝ × ℝ ↦ p) (0, 0) :=
    (hasFDerivAt_id ((0 : ℝ), (0 : ℝ))).fderiv.symm
  have hL₂ : (L₂ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) =
      fderiv ℝ (fun p : ℝ × ℝ ↦ (2 * p.1 + p.1 ^ 2, p.2)) (0, 0) := by
    have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ 2 * p.1 + p.1 ^ 2)
        ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
      simpa [pow_two] using (hfst.const_mul 2).fun_add (hfst.fun_mul hfst)
    rw [(h1.prodMk hsnd).fderiv]
    apply ContinuousLinearMap.ext; intro p; ext <;> simp [L₂]
  have hdet : 0 < LinearMap.det
      ((L₁.symm.toContinuousLinearMap.comp L₂.toContinuousLinearMap).toLinearMap) := by
    have hcomp : (L₁.symm.toContinuousLinearMap.comp L₂.toContinuousLinearMap).toLinearMap =
        L₂.toLinearMap := LinearMap.ext fun _ ↦ rfl
    rw [hcomp, LinearMap.det_eq_apply_of_eq_id_on_ker
      (ℓ := (ContinuousLinearMap.fst ℝ ℝ ℝ).toLinearMap) (w := ((1 : ℝ), (0 : ℝ))) rfl
      fun v hv ↦ by
        have hv1 : v.1 = 0 := by simpa [LinearMap.mem_ker] using hv
        ext <;> simp [L₂, hv1]]
    norm_num [L₂]
  obtain ⟨e, h', G₁, G₂, hx₀, heF, hinv, -, -⟩ :=
    isTwoPieceC1AcrossAt_witness.exists_openPartialHomeomorph_twoPieceC1 L₁ L₂ hL₁ hL₂ hdet
  exact ⟨e, h', G₁, G₂, hx₀, heF, by simpa using hinv⟩

/-- Sharpness counterexample setup on $\mathbb{R} \times \mathbb{R}$: $(x, y) \mapsto (|x|, y)$ is
two-piece $C^1$ across $\{x = 0\}$ at $(0, 0)$ with branches $(-x, y)$ and $(x, y)$. -/
theorem isTwoPieceC1AcrossAt_abs_fst :
    IsTwoPieceC1AcrossAt (Prod.fst : ℝ × ℝ → ℝ)
      (fun p : ℝ × ℝ ↦ (-p.1, p.2)) (fun p : ℝ × ℝ ↦ (p.1, p.2))
      (fun p : ℝ × ℝ ↦ (|p.1|, p.2)) (0, 0) :=
  ⟨contDiff_fst.contDiffAt, rfl, fderiv_prod_fst_ne_zero, univ, univ_mem,
    (contDiff_fst.neg.prodMk contDiff_snd).contDiffOn, contDiff_id.contDiffOn,
    fun _ _ hle ↦ Prod.ext (abs_of_nonpos hle) rfl, fun _ _ hge ↦ Prod.ext (abs_of_nonneg hge) rfl⟩

/-- Both branches of $(x, y) \mapsto (|x|, y)$ at $(0, 0)$ have invertible derivatives $L_1, L_2$
with opposite determinant signs: $\det(L_1^{-1} \circ L_2) = -1 < 0$. -/
theorem abs_fst_branches_invertible_det_neg :
    ∃ L₁ L₂ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
      (L₁ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = fderiv ℝ (fun p : ℝ × ℝ ↦ (-p.1, p.2)) (0, 0) ∧
      (L₂ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = fderiv ℝ (fun p : ℝ × ℝ ↦ (p.1, p.2)) (0, 0) ∧
      LinearMap.det ((L₁.symm.toContinuousLinearMap.comp L₂.toContinuousLinearMap).toLinearMap) =
        -1 := by
  let L₁ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toLinearEquiv :=
        { toFun := fun p ↦ (-p.1, p.2), invFun := fun p ↦ (-p.1, p.2)
          left_inv := fun _ ↦ Prod.ext (neg_neg _) rfl
          right_inv := fun _ ↦ Prod.ext (neg_neg _) rfl
          map_add' := fun _ _ ↦ Prod.ext (by simp only [Prod.fst_add]; ring) rfl
          map_smul' := fun _ _ ↦ Prod.ext (by
            simp only [Prod.smul_fst, smul_eq_mul, RingHom.id_apply]; ring) rfl }
      continuous_toFun := continuous_fst.neg.prodMk continuous_snd
      continuous_invFun := continuous_fst.neg.prodMk continuous_snd }
  let L₂ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)
  refine ⟨L₁, L₂, ?_, (hasFDerivAt_id ((0 : ℝ), (0 : ℝ))).fderiv.symm, ?_⟩
  · have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    rw [(hfst.fun_neg.prodMk hsnd).fderiv]
    apply ContinuousLinearMap.ext; intro p; ext <;> simp [L₁]
  · have hcomp : (L₁.symm.toContinuousLinearMap.comp L₂.toContinuousLinearMap).toLinearMap =
        L₁.toLinearMap := LinearMap.ext fun _ ↦ rfl
    rw [hcomp, LinearMap.det_eq_apply_of_eq_id_on_ker
      (ℓ := (ContinuousLinearMap.fst ℝ ℝ ℝ).toLinearMap) (w := ((1 : ℝ), (0 : ℝ))) rfl
      fun v hv ↦ by
        have hv1 : v.1 = 0 := by simpa [LinearMap.mem_ker] using hv
        ext <;> simp [L₁, hv1]]
    simp [L₁]

/-- **Sharpness counterexample for the coherent determinant sign condition.**
The two-piece $C^1$ folding map $F(x, y) = (|x|, y)$ on $\mathbb{R} \times \mathbb{R}$ fails to
be locally injective on any neighborhood of $(0, 0)$. -/
theorem not_exists_nhds_injOn_abs_fst :
    ¬ ∃ U ∈ 𝓝 ((0 : ℝ), (0 : ℝ)), InjOn (fun p : ℝ × ℝ ↦ (|p.1|, p.2)) U := by
  rintro ⟨U, hU, hinj⟩
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hU
  have hmem : ∀ s : ℝ, |s| < r → (s, (0 : ℝ)) ∈ U := fun s hs ↦ by
    apply hr; rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def]
    simpa [Real.norm_eq_abs] using max_lt hs hr_pos
  have hpos_mem : (r / 2, (0 : ℝ)) ∈ U :=
    hmem (r / 2) (by rw [abs_of_pos (half_pos hr_pos)]; exact half_lt_self hr_pos)
  have hneg_mem : (-(r / 2), (0 : ℝ)) ∈ U :=
    hmem (-(r / 2)) (by rw [abs_neg, abs_of_pos (half_pos hr_pos)]; exact half_lt_self hr_pos)
  have h1 := congrArg Prod.fst (hinj hpos_mem hneg_mem
    (by simp : (|(r / 2 : ℝ)|, (0 : ℝ)) = (|-(r / 2 : ℝ)|, (0 : ℝ))))
  linarith

end Witnesses

end
