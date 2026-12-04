/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.FenchelRockafellar
public import Mathlib.Analysis.Convex.Intrinsic

import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Relative-Interior Fenchel–Rockafellar Duality and Moreau–Rockafellar Calculus

On topological vector spaces, classical Fenchel–Rockafellar duality (`fenchel_rockafellar_duality`)
requires upper-boundedness on an ambient open neighborhood, failing whenever an effective domain
lies in a proper affine subspace and has empty topological interior. When the codomain `H₂` is a
finite-dimensional real inner product space, Rockafellar (*Convex Analysis*, Theorems 16.4, 23.8,
23.9, and 31.1) replaced ambient interiority by qualification in `intrinsicInterior ℝ`.

Choosing a finite basis of `V₀ = Submodule.span ℝ {W u - y | f u ≠ ⊤ ∧ g y ≠ ⊤} ≤ H₂` from
feasible differences, perturbing via `TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior`,
lifting an open `ℓ¹`-octahedron in `V₀`, and separating in `V₀ × ℝ` via
`geometric_hahn_banach_point_open` and `InnerProductSpace.toDual ℝ V₀`, we prove zero-gap dual
attainment for real Hilbert spaces `H₁` (including all finite-dimensional real inner product spaces)
mapped continuously into `H₂`, together with the relative-interior Moreau–Rockafellar chain rule,
sum rule, conjugate infimal convolution, smooth-plus-composite optimality, and 1D/2D witnesses.

## Main declarations

* `ConvexAnalysis.fenchel_rockafellar_duality_of_mem_intrinsicInterior`,
  `ConvexAnalysis.eq_bot_or_exists_fenchel_duality_of_mem_intrinsicInterior`,
  `ConvexAnalysis.fenchel_rockafellar_duality_coe_of_mem_intrinsicInterior`,
  `ConvexAnalysis.eq_bot_or_exists_fenchel_duality_coe_of_mem_intrinsicInterior`,
  `ConvexAnalysis.fenchel_rockafellar_duality_id_of_mem_intrinsicInterior`: relative-interior
  strong Fenchel–Rockafellar duality, dual attainment (`IsGreatest`), `-∞` dichotomy, real-valued
  primal specialization, and identity specialization.
* `ConvexAnalysis.subdifferential_add_comp_eq_of_mem_intrinsicInterior`,
  `ConvexAnalysis.subdifferential_comp_eq_of_mem_intrinsicInterior`,
  `ConvexAnalysis.forall_toReal_add_inner_le_comp_iff_of_mem_intrinsicInterior`,
  `ConvexAnalysis.nonempty_subdifferential_comp_of_mem_intrinsicInterior`,
  `ConvexAnalysis.subdifferential_add_eq_of_mem_intrinsicInterior`,
  `ConvexAnalysis.fenchelConjugate_add_eq_infimalConv_of_mem_intrinsicInterior`: relative-interior
  Moreau–Rockafellar sum-with-composition, chain, and sum rules, effective-domain subgradient
  characterization, relative-interior nonemptiness, and `(φ₁ + φ₂)⋆ = φ₁⋆ □ φ₂⋆`.
* `ConvexAnalysis.subdifferential_coe_add_comp_eq_of_mem_intrinsicInterior`,
  `ConvexAnalysis.subdifferential_coe_eq_singleton_of_hasGradientAt`,
  `ConvexAnalysis.isMinOn_coe_add_comp_iff_of_mem_intrinsicInterior`: gradient singleton identity
  and first-order optimality `grad_u + W† v = 0` (`v ∈ ∂g(W u)`) for smooth-plus-composite
  objectives.
* `ConvexAnalysis.horizSegment2D`, `ConvexAnalysis.vertSegment2D`,
  `ConvexAnalysis.not_exists_eventually_le_erealIndicator_horizSegment2D`,
  `ConvexAnalysis.subdifferential_erealIndicator_horizSegment2D_witness`,
  `ConvexAnalysis.intrinsicInterior_dom_negSqrtRay_inter_nonposIndicator_eq_empty`,
  `ConvexAnalysis.subdifferential_innerₗ_negSqrtRay_ssubset_add`: 2D line-segment witnesses with
  empty ambient interior and 1D boundary sharpness counterexample.
-/

public section
noncomputable section

open Filter Set TauCeti Topology
open scoped Pointwise RealInnerProductSpace

namespace ConvexAnalysis

section PrivateHelpers

private lemma hadj_innerₗ {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (W : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂) :
    innerₗ H₁ u ((ContinuousLinearMap.adjoint W).toLinearMap v) =
      innerₗ H₂ (W.toLinearMap u) v := by
  simp [innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right]

private lemma fenchelConjugate_innerₗ_sub_inner {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → EReal) (ξ η : H) :
    fenchelConjugate (innerₗ H) (fun z ↦ f z + ((innerₗ H z (-ξ) + (0 : ℝ) : ℝ) : EReal)) η =
      fenchelConjugate (innerₗ H) f (η + ξ) := by
  rw [fenchelConjugate_apply, fenchelConjugate_apply]; refine iSup_congr fun z ↦ ?_
  simp only [map_neg, map_add, add_zero]
  induction f z with
  | bot => simp
  | top => simp
  | coe r => simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring

private lemma subdifferential_innerₗ_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u : H) :
    subdifferential (innerₗ H) (fun _ : H ↦ (0 : EReal)) u = {0} := by
  ext ξ; simp only [mem_subdifferential_iff, ne_eq, EReal.zero_ne_bot, not_false_eq_true,
    EReal.zero_ne_top, zero_add, innerₗ_apply_apply, mem_singleton_iff, true_and]
  refine ⟨fun h ↦ ?_, fun h z ↦ by simp [h]⟩
  have h1 := h (u + ξ)
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h1
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm h1 (sq_nonneg ‖ξ‖)))

private lemma max_pos_add_max_neg (a : ℝ) : max a 0 + max (-a) 0 = |a| := by
  rcases le_total 0 a with ha | ha
  · rw [max_eq_left ha, max_eq_right (neg_nonpos.2 ha), abs_of_nonneg ha, add_zero]
  · rw [max_eq_right ha, max_eq_left (neg_nonneg.2 ha), abs_of_nonpos ha, zero_add]

private lemma max_pos_sub_max_neg (a : ℝ) : max a 0 - max (-a) 0 = a := by
  rcases le_total 0 a with ha | ha
  · rw [max_eq_left ha, max_eq_right (neg_nonpos.2 ha), sub_zero]
  · rw [max_eq_right ha, max_eq_left (neg_nonneg.2 ha), zero_sub, neg_neg]

private lemma exists_octahedron_lift {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [FiniteDimensional ℝ H₂] (W : H₁ →L[ℝ] H₂)
    {f : H₁ → EReal} {g : H₂ → EReal} (hf : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ p.2})
    (hg : Convex ℝ {q : H₂ × ℝ | g q.1 ≤ q.2}) (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥)
    {u₀ : H₁} (hu₀ : u₀ ∈ intrinsicInterior ℝ {u | f u ≠ ⊤})
    (hWu₀ : W u₀ ∈ intrinsicInterior ℝ {y | g y ≠ ⊤}) :
    let S : Set H₂ := {z : H₂ | ∃ u, f u ≠ ⊤ ∧ ∃ y, g y ≠ ⊤ ∧ W u - y = z}
    let V₀ : Submodule ℝ H₂ := Submodule.span ℝ S
    ∃ (U₀ : Set V₀) (M : ℝ), IsOpen U₀ ∧ (0 : V₀) ∈ U₀ ∧
      (f u₀).toReal + (g (W u₀)).toReal ≤ M ∧ ∀ v ∈ U₀, ∃ u, f u ≠ ⊤ ∧ ∃ y, g y ≠ ⊤ ∧
        W u - y = (v : H₂) ∧ (f u).toReal + (g y).toReal ≤ M := by
  classical
  intro S V₀; set D₁ : Set H₁ := {u | f u ≠ ⊤}; set D₂ : Set H₂ := {y | g y ≠ ⊤}
  have hu₀_D₁ : u₀ ∈ D₁ := intrinsicInterior_subset hu₀
  have hWu₀_D₂ : W u₀ ∈ D₂ := intrinsicInterior_subset hWu₀
  have hD₁_conv := convex_setOf_ne_top hf; have hD₂_conv := convex_setOf_ne_top hg
  have hf_real := convexOn_toReal hf hf_bot; have hg_real := convexOn_toReal hg hg_bot
  obtain ⟨I, hIS, hIspan, hIli⟩ := exists_linearIndependent ℝ S
  have : Finite I := hIli.finite; let _ : Fintype I := Fintype.ofFinite I
  let B : Module.Basis I ℝ V₀ := (Module.Basis.span hIli).map
    (LinearEquiv.ofEq _ _ (by rw [Subtype.range_coe, hIspan]))
  have hB_coe (i : I) : ((B i : V₀) : H₂) = (i : H₂) := by simp [B]
  choose uB huB yB hyB hWyB using fun i : I ↦ hIS i.2
  have hev_neg (i : I) : ∀ᶠ t : ℝ in 𝓝 0,
      u₀ + t • (u₀ - uB i) ∈ D₁ ∧ W u₀ + t • (W u₀ - yB i) ∈ D₂ :=
    (eventually_add_smul_mem_of_mem_intrinsicInterior hu₀
      (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ D₁ hu₀_D₁)
        (subset_affineSpan ℝ D₁ (huB i)))).and
    (eventually_add_smul_mem_of_mem_intrinsicInterior hWu₀
      (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ D₂ hWu₀_D₂)
        (subset_affineSpan ℝ D₂ (hyB i))))
  obtain ⟨ε, ⟨hε_lt1, hε_mem⟩, hε_pos⟩ :=
    (((eventually_nhdsWithin_of_eventually_nhds (isOpen_Iio.mem_nhds zero_lt_one)).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_all.2 hev_neg))).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  replace hε_pos : 0 < ε := mem_Ioi.1 hε_pos
  let uPos (i : I) := (1 - ε) • u₀ + ε • uB i; let yPos (i : I) := (1 - ε) • W u₀ + ε • yB i
  let uNeg (i : I) := u₀ + ε • (u₀ - uB i); let yNeg (i : I) := W u₀ + ε • (W u₀ - yB i)
  have huPos (i : I) : uPos i ∈ D₁ :=
    hD₁_conv hu₀_D₁ (huB i) (sub_nonneg.2 hε_lt1.le) hε_pos.le (sub_add_cancel 1 ε)
  have hyPos (i : I) : yPos i ∈ D₂ :=
    hD₂_conv hWu₀_D₂ (hyB i) (sub_nonneg.2 hε_lt1.le) hε_pos.le (sub_add_cancel 1 ε)
  set c₀ : ℝ := (f u₀).toReal + (g (W u₀)).toReal
  set M : ℝ := c₀ + ∑ i : I, (|(f (uPos i)).toReal + (g (yPos i)).toReal - c₀| +
    |(f (uNeg i)).toReal + (g (yNeg i)).toReal - c₀|)
  have hc₀_le_M : c₀ ≤ M :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
  let cMap : V₀ → (I → ℝ) := B.equivFun.toLinearMap
  have hcMap : Continuous cMap := B.equivFun.toLinearMap.continuous_of_finiteDimensional
  let U₀ : Set V₀ := {v : V₀ | ∑ i : I, |cMap v i| < ε}
  have hU₀_open : IsOpen U₀ :=
    isOpen_Iio.preimage (by fun_prop : Continuous fun v : V₀ ↦ ∑ i : I, |cMap v i|)
  refine ⟨U₀, M, hU₀_open, by simp [U₀, cMap, hε_pos], hc₀_le_M, fun v hv ↦ ?_⟩
  let α (i : I) : ℝ := cMap v i / ε
  have hsum_α : ∑ i : I, |α i| < 1 := by
    have hdiv : ∑ i : I, |α i| = (∑ i : I, |cMap v i|) / ε := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_div, abs_of_pos hε_pos]
    rwa [hdiv, div_lt_one hε_pos]
  let wt : Option (I ⊕ I) → ℝ :=
    Option.elim' (1 - ∑ i : I, |α i|) (Sum.elim (fun i ↦ max (α i) 0) (fun i ↦ max (-α i) 0))
  let uPt : Option (I ⊕ I) → H₁ := Option.elim' u₀ (Sum.elim uPos uNeg)
  let yPt : Option (I ⊕ I) → H₂ := Option.elim' (W u₀) (Sum.elim yPos yNeg)
  have hwt_nn (j : Option (I ⊕ I)) : 0 ≤ wt j := by
    rcases j with _ | (_ | _) <;> [exact sub_nonneg.2 hsum_α.le; exact le_max_right _ 0;
      exact le_max_right _ 0]
  have hwt_sum : ∑ j : Option (I ⊕ I), wt j = 1 := by
    rw [Fintype.sum_option, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    have hp : ∑ i : I, (max (α i) 0 + max (-α i) 0) = ∑ i : I, |α i| :=
      Finset.sum_congr rfl fun i _ ↦ max_pos_add_max_neg (α i)
    dsimp only [wt, Option.elim', Sum.elim]; linarith
  have huPt (j : Option (I ⊕ I)) : uPt j ∈ D₁ := by
    rcases j with _ | (i | i) <;> [exact hu₀_D₁; exact huPos i; exact (hε_mem i).1]
  have hyPt (j : Option (I ⊕ I)) : yPt j ∈ D₂ := by
    rcases j with _ | (i | i) <;> [exact hWu₀_D₂; exact hyPos i; exact (hε_mem i).2]
  have hobj_Pt (j : Option (I ⊕ I)) : (f (uPt j)).toReal + (g (yPt j)).toReal ≤ M := by
    rcases j with _ | (i | i)
    · exact hc₀_le_M
    · have hs := (le_add_of_nonneg_right (abs_nonneg _)).trans <| Finset.single_le_sum
        (fun k _ ↦ add_nonneg (abs_nonneg ((f (uPos k)).toReal + (g (yPos k)).toReal - c₀))
          (abs_nonneg ((f (uNeg k)).toReal + (g (yNeg k)).toReal - c₀))) (Finset.mem_univ i)
      dsimp only [uPt, yPt, Option.elim', Sum.elim]
      linarith [le_abs_self ((f (uPos i)).toReal + (g (yPos i)).toReal - c₀)]
    · have hs := (le_add_of_nonneg_left (abs_nonneg _)).trans <| Finset.single_le_sum
        (fun k _ ↦ add_nonneg (abs_nonneg ((f (uPos k)).toReal + (g (yPos k)).toReal - c₀))
          (abs_nonneg ((f (uNeg k)).toReal + (g (yNeg k)).toReal - c₀))) (Finset.mem_univ i)
      dsimp only [uPt, yPt, Option.elim', Sum.elim]
      linarith [le_abs_self ((f (uNeg i)).toReal + (g (yNeg i)).toReal - c₀)]
  set u := ∑ j : Option (I ⊕ I), wt j • uPt j; set y := ∑ j : Option (I ⊕ I), wt j • yPt j
  refine ⟨u, hD₁_conv.sum_mem (fun j _ ↦ hwt_nn j) hwt_sum (fun j _ ↦ huPt j),
    y, hD₂_conv.sum_mem (fun j _ ↦ hwt_nn j) hwt_sum (fun j _ ↦ hyPt j), ?_, ?_⟩
  · have hmap : W u - y = ∑ j : Option (I ⊕ I), wt j • (W (uPt j) - yPt j) := by
      simp only [u, y, map_sum, map_smul, ← Finset.sum_sub_distrib, smul_sub]
    rw [hmap, Fintype.sum_option, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    dsimp only [wt, uPt, yPt, Option.elim', Sum.elim]; rw [sub_self, smul_zero, zero_add]
    have hterm : ∑ i : I, (max (α i) 0 • (W (uPos i) - yPos i) +
        max (-α i) 0 • (W (uNeg i) - yNeg i)) = ∑ i : I, B.equivFun v i • ((B i : V₀) : H₂) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hp : W (uPos i) - yPos i = ε • ((B i : V₀) : H₂) := by
        simp only [uPos, yPos, map_add, map_smul, hB_coe, ← hWyB i, smul_sub]; abel
      have hn : W (uNeg i) - yNeg i = -(ε • ((B i : V₀) : H₂)) := by
        simp only [uNeg, yNeg, map_add, map_sub, map_smul, hB_coe, ← hWyB i, smul_sub]; abel
      rw [hp, hn, smul_neg, smul_smul, smul_smul, ← sub_eq_add_neg, ← sub_smul, ← sub_mul,
        max_pos_sub_max_neg (α i)]; simp only [α, cMap, div_mul_cancel₀ _ hε_pos.ne']; rfl
    have hcoe : ∑ i : I, B.equivFun v i • ((B i : V₀) : H₂) =
        ((∑ i : I, B.equivFun v i • B i : V₀) : H₂) := by
      rw [Submodule.coe_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (Submodule.coe_smul_of_tower _ _).symm
    rw [hterm, hcoe]; exact congrArg Subtype.val (B.sum_equivFun v)
  · have hf_le := hf_real.map_sum_le (fun j _ ↦ hwt_nn j) hwt_sum (fun j _ ↦ huPt j)
    have hg_le := hg_real.map_sum_le (fun j _ ↦ hwt_nn j) hwt_sum (fun j _ ↦ hyPt j)
    simp only [smul_eq_mul] at hf_le hg_le
    calc (f u).toReal + (g y).toReal
        ≤ ∑ j : Option (I ⊕ I), wt j * ((f (uPt j)).toReal + (g (yPt j)).toReal) := by
            rw [Finset.sum_congr rfl fun j _ ↦ mul_add (wt j) _ _, Finset.sum_add_distrib]
            exact add_le_add hf_le hg_le
      _ ≤ ∑ j : Option (I ⊕ I), wt j * M :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hobj_Pt j) (hwt_nn j)
      _ = M := by rw [← Finset.sum_mul, hwt_sum, one_mul]

private lemma exists_dual_separation_on_span {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [FiniteDimensional ℝ H₂] (W : H₁ →L[ℝ] H₂) {f : H₁ → EReal} {g : H₂ → EReal}
    (hf : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {q : H₂ × ℝ | g q.1 ≤ q.2})
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥)
    {u₀ : H₁} (hu₀ : u₀ ∈ intrinsicInterior ℝ {u | f u ≠ ⊤})
    (hWu₀ : W u₀ ∈ intrinsicInterior ℝ {y | g y ≠ ⊤})
    {μ : ℝ} (hμ_le : ∀ z : H₁, (μ : EReal) ≤ f z + g (W z)) :
    ∃ vStar : H₂, ∀ u, f u ≠ ⊤ → ∀ y, g y ≠ ⊤ →
      (⟪u, ContinuousLinearMap.adjoint W vStar⟫ - (f u).toReal) +
        (⟪y, -vStar⟫ - (g y).toReal) ≤ -μ := by
  set D₁ : Set H₁ := {u | f u ≠ ⊤}; set D₂ : Set H₂ := {y | g y ≠ ⊤}
  have hu₀_D₁ : u₀ ∈ D₁ := intrinsicInterior_subset hu₀
  have hWu₀_D₂ : W u₀ ∈ D₂ := intrinsicInterior_subset hWu₀
  have hD₁_conv := convex_setOf_ne_top hf; have hD₂_conv := convex_setOf_ne_top hg
  have hf_real := convexOn_toReal hf hf_bot; have hg_real := convexOn_toReal hg hg_bot
  set S : Set H₂ := {z : H₂ | ∃ u ∈ D₁, ∃ y ∈ D₂, W u - y = z}
  set V₀ : Submodule ℝ H₂ := Submodule.span ℝ S
  obtain ⟨U₀, M, hU₀_open, h0_U₀, hc₀_le_M, hlift_U₀⟩ :=
    exists_octahedron_lift W hf hg hf_bot hg_bot hu₀ hWu₀
  let E : Set (V₀ × ℝ) :=
    {p : V₀ × ℝ | ∃ u ∈ D₁, ∃ y ∈ D₂, W u - y = (p.1 : H₂) ∧ (f u).toReal + (g y).toReal < p.2}
  have hE_conv : Convex ℝ E := by
    rintro ⟨v₁, t₁⟩ ⟨u₁, hu₁, y₁, hy₁, hv₁, ht₁⟩ ⟨v₂, t₂⟩ ⟨u₂, hu₂, y₂, hy₂, hv₂, ht₂⟩
      a b ha hb hab
    dsimp only at hv₁ hv₂ ht₁ ht₂
    refine ⟨a • u₁ + b • u₂, hD₁_conv hu₁ hu₂ ha hb hab,
      a • y₁ + b • y₂, hD₂_conv hy₁ hy₂ ha hb hab, ?_, ?_⟩
    · rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, Submodule.coe_add,
        Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, map_add, map_smul, map_smul,
        ← hv₁, ← hv₂, smul_sub, smul_sub]; abel
    · have hf_c := hf_real.2 hu₁ hu₂ ha hb hab; have hg_c := hg_real.2 hy₁ hy₂ ha hb hab
      simp only [smul_eq_mul, Prod.smul_snd, Prod.snd_add] at hf_c hg_c ⊢
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_add] at hab; subst hab; nlinarith
      · nlinarith [mul_lt_mul_of_pos_left ht₁ ha_pos, mul_le_mul_of_nonneg_left ht₂.le hb]
  have hq₀_int : ((0 : V₀), M + 1) ∈ interior E := by
    refine interior_maximal (fun ⟨v, t⟩ ⟨hv, ht⟩ ↦ ?_) (hU₀_open.prod isOpen_Ioi)
      ⟨h0_U₀, mem_Ioi.2 (lt_add_one M)⟩
    obtain ⟨u, hu, y, hy, hWy, hle⟩ := hlift_U₀ v hv; exact ⟨u, hu, y, hy, hWy, hle.trans_lt ht⟩
  have h0μ_not_int : ((0 : V₀), μ) ∉ interior E := fun h ↦ by
    obtain ⟨u, hu, y, hy, hWy, hlt⟩ := interior_subset h
    dsimp only at hWy hlt; rw [Submodule.coe_zero] at hWy
    have hy_eq : y = W u := (sub_eq_zero.1 hWy).symm; subst hy_eq
    have hsum_lt : f u + g (W u) < (μ : EReal) := by
      rw [← EReal.coe_toReal hu (hf_bot u), ← EReal.coe_toReal hy (hg_bot (W u)),
        ← EReal.coe_add, EReal.coe_lt_coe_iff]; exact hlt
    exact (hsum_lt.trans_le (hμ_le u)).false
  obtain ⟨Φ, hΦ_int⟩ :=
    geometric_hahn_banach_point_open hE_conv.interior isOpen_interior h0μ_not_int
  have hΦ_E {p : V₀ × ℝ} (hp : p ∈ E) : Φ ((0 : V₀), μ) ≤ Φ p := by
    refine le_of_forall_pos_le_add fun ε' hε' ↦ ?_
    let q₀ : V₀ × ℝ := ((0 : V₀), M + 1)
    have hden_pos : 0 < |Φ q₀ - Φ p| + 1 := by positivity
    set δ : ℝ := min (1 / 2) (ε' / (|Φ q₀ - Φ p| + 1))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε' hden_pos)
    have hlt := hΦ_int _ (hE_conv.combo_self_interior_mem_interior hp hq₀_int
      (sub_nonneg.2 ((min_le_left _ _).trans (by norm_num))) hδ_pos (sub_add_cancel 1 δ))
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hlt
    have hprod_le : δ * (Φ q₀ - Φ p) ≤ ε' :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) hδ_pos.le).trans <|
        (mul_le_mul (min_le_right _ _) (by linarith) (abs_nonneg _)
          (div_pos hε' hden_pos).le).trans_eq (div_mul_cancel₀ ε' hden_pos.ne')
    linarith
  set η₀ : StrongDual ℝ V₀ := Φ.comp (ContinuousLinearMap.inl ℝ V₀ ℝ)
  set a : ℝ := Φ ((0 : V₀), 1)
  have hΦ_decomp (v : V₀) (t : ℝ) : Φ (v, t) = η₀ v + a * t := by
    conv_lhs => rw [show ((v, t) : V₀ × ℝ) = (v, 0) + t • ((0 : V₀), (1 : ℝ)) by simp]
    rw [map_add, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply]; ring
  have ha_pos : 0 < a := by
    have hlt := hΦ_int _ hq₀_int; rw [hΦ_decomp, hΦ_decomp, map_zero, zero_add] at hlt
    have hμ_c₀ : μ ≤ (f u₀).toReal + (g (W u₀)).toReal := EReal.coe_le_coe_iff.1 <| by
      rw [EReal.coe_add, EReal.coe_toReal hu₀_D₁ (hf_bot u₀),
        EReal.coe_toReal hWu₀_D₂ (hg_bot (W u₀))]; exact hμ_le u₀
    nlinarith [lt_add_one M]
  set ψ₀ : StrongDual ℝ V₀ := a⁻¹ • η₀
  set w : V₀ := (InnerProductSpace.toDual ℝ V₀).symm ψ₀
  refine ⟨-(w : H₂), fun u hu y hy ↦ ?_⟩
  let v_uy : V₀ := ⟨W u - y, Submodule.subset_span ⟨u, hu, y, hy, rfl⟩⟩
  have hμ_bound : μ ≤ ⟪(w : H₂), W u - y⟫ + (f u).toReal + (g y).toReal := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hle := hΦ_E (p := (v_uy, (f u).toReal + (g y).toReal + δ))
      ⟨u, hu, y, hy, rfl, lt_add_of_pos_right _ hδ⟩
    rw [hΦ_decomp, hΦ_decomp, map_zero, zero_add] at hle
    have hdiv := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 ha_pos.le)
    have hw : ψ₀ v_uy = ⟪(w : H₂), W u - y⟫ := by
      rw [← (InnerProductSpace.toDual ℝ V₀).apply_symm_apply ψ₀,
        InnerProductSpace.toDual_apply_apply, Submodule.coe_inner]
    have hsimp : a⁻¹ * (η₀ v_uy + a * ((f u).toReal + (g y).toReal + δ)) =
        ψ₀ v_uy + ((f u).toReal + (g y).toReal + δ) := by
      simp only [ψ₀, smul_apply, smul_eq_mul]; field_simp [ha_pos.ne']
    rw [inv_mul_cancel_left₀ ha_pos.ne' μ, hsimp, hw] at hdiv; linarith
  have hinner_id : ⟪u, ContinuousLinearMap.adjoint W (-(w : H₂))⟫ + ⟪y, -(-(w : H₂))⟫ =
      -⟪(w : H₂), W u - y⟫ := by
    rw [ContinuousLinearMap.adjoint_inner_right, neg_neg, inner_neg_right,
      real_inner_comm (w : H₂) (W u), real_inner_comm (w : H₂) y, inner_sub_right]; ring
  linarith

end PrivateHelpers

/-! ### Relative-interior Fenchel–Rockafellar strong duality -/
section RelativeStrongDuality

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]

/-- **Relative-interior Fenchel–Rockafellar strong duality theorem.** On a real Hilbert space `H₁`
and finite-dimensional real inner product space `H₂` linked by `W : H₁ →L[ℝ] H₂`, if `f` and `g`
have convex real epigraphs, never take `⊥`, satisfy `∃ u₀, u₀ ∈ intrinsicInterior ℝ {u | f u ≠ ⊤} ∧
W u₀ ∈ intrinsicInterior ℝ {y | g y ≠ ⊤}`, and have `⨅ u, (f u + g (W u)) ≠ ⊥`, then the primal
infimum is finite and attained with zero gap by a dual maximizer `vStar : H₂`. -/
theorem fenchel_rockafellar_duality_of_mem_intrinsicInterior (W : H₁ →L[ℝ] H₂)
    {f : H₁ → EReal} {g : H₂ → EReal}
    (hf : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {q : H₂ × ℝ | g q.1 ≤ q.2})
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥)
    (hqual : ∃ u₀ : H₁, u₀ ∈ intrinsicInterior ℝ {u | f u ≠ ⊤} ∧
      W u₀ ∈ intrinsicInterior ℝ {y | g y ≠ ⊤})
    (hμ_bot : (⨅ u : H₁, (f u + g (W u))) ≠ ⊥) :
    (⨅ u : H₁, (f u + g (W u))) ≠ ⊤ ∧
      (∃ vStar : H₂, fenchelConjugate (innerₗ H₁) f (ContinuousLinearMap.adjoint W vStar) ≠ ⊤ ∧
        fenchelConjugate (innerₗ H₂) g (-vStar) ≠ ⊤ ∧
        -fenchelConjugate (innerₗ H₁) f (ContinuousLinearMap.adjoint W vStar) -
          fenchelConjugate (innerₗ H₂) g (-vStar) = ⨅ u : H₁, (f u + g (W u))) ∧
      IsGreatest ((fun vStar : H₂ ↦
        -fenchelConjugate (innerₗ H₁) f (ContinuousLinearMap.adjoint W vStar) -
          fenchelConjugate (innerₗ H₂) g (-vStar)) ''
        {vStar : H₂ | fenchelConjugate (innerₗ H₁) f (ContinuousLinearMap.adjoint W vStar) ≠ ⊤ ∧
          fenchelConjugate (innerₗ H₂) g (-vStar) ≠ ⊤}) (⨅ u : H₁, (f u + g (W u))) := by
  obtain ⟨u₀, hu₀, hWu₀⟩ := hqual
  have hu₀_D₁ : f u₀ ≠ ⊤ := intrinsicInterior_subset hu₀
  have hWu₀_D₂ : g (W u₀) ≠ ⊤ := intrinsicInterior_subset hWu₀
  set μE : EReal := ⨅ u : H₁, (f u + g (W u))
  have hμ_top : μE ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.add_ne_top hu₀_D₁ hWu₀_D₂) (iInf_le (fun u ↦ f u + g (W u)) u₀)
  set μ : ℝ := μE.toReal; have hμ_coe : (μ : EReal) = μE := EReal.coe_toReal hμ_top hμ_bot
  obtain ⟨vStar, hsep_pair⟩ := exists_dual_separation_on_span W hf hg hf_bot hg_bot hu₀ hWu₀
    (μ := μ) (fun z ↦ hμ_coe ▸ iInf_le (fun u ↦ f u + g (W u)) z)
  have hg_conj_le_of_mem {u : H₁} (hu : f u ≠ ⊤) : fenchelConjugate (innerₗ H₂) g (-vStar) ≤
      ((-μ - (⟪u, ContinuousLinearMap.adjoint W vStar⟫ - (f u).toReal) : ℝ) : EReal) := by
    refine fenchelConjugate_le (innerₗ H₂) fun y ↦ ?_
    rcases eq_or_ne (g y) ⊤ with hgy | hgy
    · rw [hgy, EReal.sub_top]; exact bot_le
    · rw [innerₗ_apply_apply, ← EReal.coe_toReal hgy (hg_bot y), ← EReal.coe_sub,
        EReal.coe_le_coe_iff]; linarith [hsep_pair u hu y hgy]
  have hg_ne_top : fenchelConjugate (innerₗ H₂) g (-vStar) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (hg_conj_le_of_mem hu₀_D₁)
  have hg_ne_bot := fenchelConjugate_ne_bot (innerₗ H₂) hWu₀_D₂ (-vStar)
  set γ₂ : ℝ := (fenchelConjugate (innerₗ H₂) g (-vStar)).toReal
  have hγ₂_coe : (γ₂ : EReal) = fenchelConjugate (innerₗ H₂) g (-vStar) :=
    EReal.coe_toReal hg_ne_top hg_ne_bot
  have hf_conj_le : fenchelConjugate (innerₗ H₁) f (ContinuousLinearMap.adjoint W vStar) ≤
      ((-μ - γ₂ : ℝ) : EReal) := by
    refine fenchelConjugate_le (innerₗ H₁) fun u ↦ ?_
    rcases eq_or_ne (f u) ⊤ with hfu | hfu
    · rw [hfu, EReal.sub_top]; exact bot_le
    · have hgle := hg_conj_le_of_mem hfu; rw [← hγ₂_coe, EReal.coe_le_coe_iff] at hgle
      rw [innerₗ_apply_apply, ← EReal.coe_toReal hfu (hf_bot u), ← EReal.coe_sub,
        EReal.coe_le_coe_iff]; linarith
  have hf_ne_top := ne_top_of_le_ne_top (EReal.coe_ne_top _) hf_conj_le
  have hf_ne_bot := fenchelConjugate_ne_bot (innerₗ H₁) hu₀_D₁ (ContinuousLinearMap.adjoint W vStar)
  have hzero_gap : -fenchelConjugate (innerₗ H₁) f (ContinuousLinearMap.adjoint W vStar) -
      fenchelConjugate (innerₗ H₂) g (-vStar) = μE := by
    refine le_antisymm (weak_fenchel_duality_le_iInf (innerₗ H₁) (innerₗ H₂) W.toLinearMap
      (ContinuousLinearMap.adjoint W).toLinearMap (hadj_innerₗ W) hf_bot hg_bot
      hf_ne_top hg_ne_top) ?_
    have hfc := EReal.toReal_le_toReal hf_conj_le hf_ne_bot (EReal.coe_ne_top _)
    rw [EReal.toReal_coe] at hfc
    rw [← hμ_coe, ← hγ₂_coe, ← EReal.coe_toReal hf_ne_top hf_ne_bot, ← EReal.coe_neg,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
  refine ⟨hμ_top, ⟨vStar, hf_ne_top, hg_ne_top, hzero_gap⟩,
    ⟨vStar, ⟨hf_ne_top, hg_ne_top⟩, hzero_gap⟩, ?_⟩
  rintro _ ⟨v, ⟨hvf, hvg⟩, rfl⟩
  exact weak_fenchel_duality_le_iInf (innerₗ H₁) (innerₗ H₂) W.toLinearMap
    (ContinuousLinearMap.adjoint W).toLinearMap (hadj_innerₗ W) hf_bot hg_bot hvf hvg

/-- **Unconditional `-∞` dichotomy for relative-interior Fenchel–Rockafellar strong duality.** -/
theorem eq_bot_or_exists_fenchel_duality_of_mem_intrinsicInterior (W : H₁ →L[ℝ] H₂)
    {f : H₁ → EReal} {g : H₂ → EReal}
    (hf : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {q : H₂ × ℝ | g q.1 ≤ q.2})
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥)
    (hqual : ∃ u₀ : H₁, u₀ ∈ intrinsicInterior ℝ {u | f u ≠ ⊤} ∧
      W u₀ ∈ intrinsicInterior ℝ {y | g y ≠ ⊤}) :
    (⨅ u : H₁, (f u + g (W u))) = ⊥ ∨
      ∃ vStar : H₂, fenchelConjugate (innerₗ H₁) f (ContinuousLinearMap.adjoint W vStar) ≠ ⊤ ∧
        fenchelConjugate (innerₗ H₂) g (-vStar) ≠ ⊤ ∧
        -fenchelConjugate (innerₗ H₁) f (ContinuousLinearMap.adjoint W vStar) -
          fenchelConjugate (innerₗ H₂) g (-vStar) = ⨅ u : H₁, (f u + g (W u)) :=
  (eq_or_ne (⨅ u : H₁, (f u + g (W u))) ⊥).imp id fun hne_bot ↦
    (fenchel_rockafellar_duality_of_mem_intrinsicInterior W hf hg hf_bot hg_bot hqual hne_bot).2.1

/-- **Relative-interior Fenchel–Rockafellar strong duality for a real-valued convex summand.** -/
theorem fenchel_rockafellar_duality_coe_of_mem_intrinsicInterior (W : H₁ →L[ℝ] H₂)
    {f₀ : H₁ → ℝ} {g : H₂ → EReal}
    (hf₀ : ConvexOn ℝ univ f₀) (hg : Convex ℝ {q : H₂ × ℝ | g q.1 ≤ q.2})
    (hg_bot : ∀ y, g y ≠ ⊥) (hqual : ∃ u₀ : H₁, W u₀ ∈ intrinsicInterior ℝ {y | g y ≠ ⊤})
    (hμ_bot : (⨅ u : H₁, ((f₀ u : EReal) + g (W u))) ≠ ⊥) :
    (⨅ u : H₁, ((f₀ u : EReal) + g (W u))) ≠ ⊤ ∧
      (∃ vStar : H₂,
        fenchelConjugate (innerₗ H₁) (fun u ↦ (f₀ u : EReal))
          (ContinuousLinearMap.adjoint W vStar) ≠ ⊤ ∧
        fenchelConjugate (innerₗ H₂) g (-vStar) ≠ ⊤ ∧
        -fenchelConjugate (innerₗ H₁) (fun u ↦ (f₀ u : EReal))
            (ContinuousLinearMap.adjoint W vStar) -
          fenchelConjugate (innerₗ H₂) g (-vStar) = ⨅ u : H₁, ((f₀ u : EReal) + g (W u))) ∧
      IsGreatest ((fun vStar : H₂ ↦
        -fenchelConjugate (innerₗ H₁) (fun u ↦ (f₀ u : EReal))
            (ContinuousLinearMap.adjoint W vStar) -
          fenchelConjugate (innerₗ H₂) g (-vStar)) ''
        {vStar : H₂ |
          fenchelConjugate (innerₗ H₁) (fun u ↦ (f₀ u : EReal))
            (ContinuousLinearMap.adjoint W vStar) ≠ ⊤ ∧
          fenchelConjugate (innerₗ H₂) g (-vStar) ≠ ⊤})
        (⨅ u : H₁, ((f₀ u : EReal) + g (W u))) := by
  obtain ⟨u₀, hWu₀⟩ := hqual
  have hf_conv : Convex ℝ {p : H₁ × ℝ | (f₀ p.1 : EReal) ≤ p.2} := by
    simpa using convexOn_iff_convex_epigraph_ite.1 hf₀
  have hdom : {u : H₁ | (f₀ u : EReal) ≠ ⊤} = univ := by ext u; simp
  exact fenchel_rockafellar_duality_of_mem_intrinsicInterior W hf_conv hg
    (fun u ↦ EReal.coe_ne_bot (f₀ u)) hg_bot
    ⟨u₀, by rw [hdom, intrinsicInterior_univ]; exact mem_univ u₀, hWu₀⟩ hμ_bot

/-- **Unconditional `-∞` dichotomy for a real-valued convex summand `f₀ : H₁ → ℝ`.** -/
theorem eq_bot_or_exists_fenchel_duality_coe_of_mem_intrinsicInterior (W : H₁ →L[ℝ] H₂)
    {f₀ : H₁ → ℝ} {g : H₂ → EReal}
    (hf₀ : ConvexOn ℝ univ f₀) (hg : Convex ℝ {q : H₂ × ℝ | g q.1 ≤ q.2})
    (hg_bot : ∀ y, g y ≠ ⊥) (hqual : ∃ u₀ : H₁, W u₀ ∈ intrinsicInterior ℝ {y | g y ≠ ⊤}) :
    (⨅ u : H₁, ((f₀ u : EReal) + g (W u))) = ⊥ ∨
      ∃ vStar : H₂,
        fenchelConjugate (innerₗ H₁) (fun u ↦ (f₀ u : EReal))
          (ContinuousLinearMap.adjoint W vStar) ≠ ⊤ ∧
        fenchelConjugate (innerₗ H₂) g (-vStar) ≠ ⊤ ∧
        -fenchelConjugate (innerₗ H₁) (fun u ↦ (f₀ u : EReal))
            (ContinuousLinearMap.adjoint W vStar) -
          fenchelConjugate (innerₗ H₂) g (-vStar) = ⨅ u : H₁, ((f₀ u : EReal) + g (W u)) :=
  (eq_or_ne (⨅ u : H₁, ((f₀ u : EReal) + g (W u))) ⊥).imp id fun hne_bot ↦
    (fenchel_rockafellar_duality_coe_of_mem_intrinsicInterior W hf₀ hg hg_bot hqual hne_bot).2.1

/-- **Identity specialization of relative-interior Fenchel–Rockafellar strong duality** on `H₂`. -/
theorem fenchel_rockafellar_duality_id_of_mem_intrinsicInterior {φ₁ φ₂ : H₂ → EReal}
    (hφ₁ : Convex ℝ {p : H₂ × ℝ | φ₁ p.1 ≤ p.2}) (hφ₂ : Convex ℝ {q : H₂ × ℝ | φ₂ q.1 ≤ q.2})
    (hφ₁_bot : ∀ v, φ₁ v ≠ ⊥) (hφ₂_bot : ∀ v, φ₂ v ≠ ⊥)
    (hqual : ∃ v₀, v₀ ∈ intrinsicInterior ℝ {v | φ₁ v ≠ ⊤} ∩
      intrinsicInterior ℝ {v | φ₂ v ≠ ⊤})
    (hμ_bot : (⨅ v : H₂, (φ₁ v + φ₂ v)) ≠ ⊥) :
    (⨅ v : H₂, (φ₁ v + φ₂ v)) ≠ ⊤ ∧
      (∃ vStar : H₂, fenchelConjugate (innerₗ H₂) φ₁ vStar ≠ ⊤ ∧
        fenchelConjugate (innerₗ H₂) φ₂ (-vStar) ≠ ⊤ ∧
        -fenchelConjugate (innerₗ H₂) φ₁ vStar - fenchelConjugate (innerₗ H₂) φ₂ (-vStar) =
          ⨅ v : H₂, (φ₁ v + φ₂ v)) ∧
      IsGreatest ((fun vStar : H₂ ↦
        -fenchelConjugate (innerₗ H₂) φ₁ vStar - fenchelConjugate (innerₗ H₂) φ₂ (-vStar)) ''
        {vStar : H₂ | fenchelConjugate (innerₗ H₂) φ₁ vStar ≠ ⊤ ∧
          fenchelConjugate (innerₗ H₂) φ₂ (-vStar) ≠ ⊤}) (⨅ v : H₂, (φ₁ v + φ₂ v)) := by
  simpa only [ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id] using
    fenchel_rockafellar_duality_of_mem_intrinsicInterior (ContinuousLinearMap.id ℝ H₂)
      hφ₁ hφ₂ hφ₁_bot hφ₂_bot (by simpa [mem_inter_iff] using hqual) hμ_bot

end RelativeStrongDuality

/-! ### Relative-interior Moreau–Rockafellar calculus and composite optimality -/
section RelativeMoreauRockafellar

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]

/-- **Relative-interior Moreau–Rockafellar subdifferential sum-with-composition rule**
(Rockafellar, Theorems 23.8–23.9): under `∃ u₀, u₀ ∈ intrinsicInterior ℝ {u | f u ≠ ⊤} ∧
W u₀ ∈ intrinsicInterior ℝ {y | g y ≠ ⊤}`, `∂(z ↦ f z + g (W z))(u) = ∂f(u) + W†(∂g(W u))`. -/
theorem subdifferential_add_comp_eq_of_mem_intrinsicInterior (W : H₁ →L[ℝ] H₂)
    {f : H₁ → EReal} {g : H₂ → EReal}
    (hf : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {q : H₂ × ℝ | g q.1 ≤ q.2})
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥)
    (hqual : ∃ u₀ : H₁, u₀ ∈ intrinsicInterior ℝ {u | f u ≠ ⊤} ∧
      W u₀ ∈ intrinsicInterior ℝ {y | g y ≠ ⊤}) (u : H₁) :
    subdifferential (innerₗ H₁) (fun z ↦ f z + g (W z)) u =
      subdifferential (innerₗ H₁) f u +
        ContinuousLinearMap.adjoint W '' subdifferential (innerₗ H₂) g (W u) := by
  refine Subset.antisymm (fun ξ hξ ↦ ?_) <| Subset.trans
    (add_subset_add Subset.rfl <| image_subdifferential_comp_subset (innerₗ H₁) (innerₗ H₂)
      W.toLinearMap (ContinuousLinearMap.adjoint W).toLinearMap (hadj_innerₗ W) g u)
    (subdifferential_add_subset (innerₗ H₁) f (fun z ↦ g (W z)) u)
  have hsum_top := ne_top_of_mem_subdifferential (innerₗ H₁) (f := fun z ↦ f z + g (W z)) hξ
  have hfu_top : f u ≠ ⊤ := fun ht ↦ hsum_top (ht ▸ EReal.top_add_of_ne_bot (hg_bot (W u)))
  have hgWu_top : g (W u) ≠ ⊤ := fun ht ↦ hsum_top (ht ▸ EReal.add_top_of_ne_bot (hf_bot u))
  let ft : H₁ → EReal := fun z ↦ f z + ((innerₗ H₁ z (-ξ) + (0 : ℝ) : ℝ) : EReal)
  have hft_conv := (convex_epigraph_add_affine_iff (innerₗ H₁) (-ξ) 0).2 hf
  have hft_bot (z : H₁) : ft z ≠ ⊥ := EReal.add_ne_bot_iff.2 ⟨hf_bot z, EReal.coe_ne_bot _⟩
  have hft_dom : {z : H₁ | ft z ≠ ⊤} = {z : H₁ | f z ≠ ⊤} := by
    ext z; simp only [mem_ofPred_eq, ft, ne_eq]
    exact ⟨fun h hz ↦ h (hz ▸ EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)),
      fun hz ↦ EReal.add_ne_top hz (EReal.coe_ne_top _)⟩
  obtain ⟨u₀, hu₀, hWu₀⟩ := hqual
  have hmin (z : H₁) : ft u + g (W u) ≤ ft z + g (W z) := by
    rcases eq_or_ne (f z) ⊤ with hfz | hfz
    · have hftz : ft z = ⊤ := by simp [ft, hfz]
      rw [hftz, EReal.top_add_of_ne_bot (hg_bot (W z))]; exact le_top
    rcases eq_or_ne (g (W z)) ⊤ with hgWz | hgWz
    · rw [hgWz, EReal.add_top_of_ne_bot (hft_bot z)]; exact le_top
    have hsub := add_le_of_mem_subdifferential (innerₗ H₁) (f := fun w ↦ f w + g (W w)) hξ z
    dsimp only [ft]; simp only [map_sub, LinearMap.sub_apply, map_neg, add_zero] at hsub ⊢
    rw [← EReal.coe_toReal hfu_top (hf_bot u), ← EReal.coe_toReal hgWu_top (hg_bot (W u)),
      ← EReal.coe_toReal hfz (hf_bot z), ← EReal.coe_toReal hgWz (hg_bot (W z))] at hsub ⊢
    norm_cast at hsub ⊢; linarith
  have hinf_eq : (⨅ z : H₁, (ft z + g (W z))) = ft u + g (W u) :=
    le_antisymm (iInf_le (fun z ↦ ft z + g (W z)) u) (le_iInf hmin)
  have hμ_bot : (⨅ z : H₁, (ft z + g (W z))) ≠ ⊥ := by
    rw [hinf_eq, ne_eq, EReal.add_eq_bot_iff]; push Not; exact ⟨hft_bot u, hg_bot (W u)⟩
  obtain ⟨_, ⟨vStar, hv_ft, hv_g, hgap⟩, -⟩ :=
    fenchel_rockafellar_duality_of_mem_intrinsicInterior W hft_conv hg hft_bot hg_bot
      ⟨u₀, hft_dom.symm ▸ hu₀, hWu₀⟩ hμ_bot
  rw [hinf_eq] at hgap
  obtain ⟨hsub_ft, hsub_g⟩ :=
    (kuhn_tucker_fenchel_iff (innerₗ H₁) (innerₗ H₂) W.toLinearMap
      (ContinuousLinearMap.adjoint W).toLinearMap (hadj_innerₗ W) hft_bot hg_bot u vStar).1
      ⟨EReal.add_ne_top hfu_top (EReal.coe_ne_top _), hgWu_top, hv_ft, hv_g, hgap.symm⟩
  have hmem_f : ContinuousLinearMap.adjoint W vStar + ξ ∈ subdifferential (innerₗ H₁) f u := by
    have h := (mem_subdifferential_add_affine_iff (innerₗ H₁) (-ξ) 0).1 hsub_ft
    rwa [sub_neg_eq_add] at h
  exact ⟨ContinuousLinearMap.adjoint W vStar + ξ, hmem_f,
    ContinuousLinearMap.adjoint W (-vStar), ⟨-vStar, hsub_g, rfl⟩, by simp⟩

/-- **Relative-interior Moreau–Rockafellar chain rule** (Rockafellar, Theorem 23.9): under
`∃ u₀ : H₁, W u₀ ∈ intrinsicInterior ℝ {y | φ₁ y ≠ ⊤}`, `∂(φ₁ ∘ W)(u) = W†(∂φ₁(W u))`. -/
theorem subdifferential_comp_eq_of_mem_intrinsicInterior (W : H₁ →L[ℝ] H₂)
    {φ₁ : H₂ → EReal} (hφ₁ : Convex ℝ {q : H₂ × ℝ | φ₁ q.1 ≤ q.2}) (hφ₁_bot : ∀ y, φ₁ y ≠ ⊥)
    (hqual : ∃ u₀ : H₁, W u₀ ∈ intrinsicInterior ℝ {y | φ₁ y ≠ ⊤}) (u : H₁) :
    subdifferential (innerₗ H₁) (fun z ↦ φ₁ (W z)) u =
      ContinuousLinearMap.adjoint W '' subdifferential (innerₗ H₂) φ₁ (W u) := by
  obtain ⟨u₀, hWu₀⟩ := hqual
  have hf₀_conv : Convex ℝ {p : H₁ × ℝ | ((0 : ℝ) : EReal) ≤ p.2} := by
    simpa using convexOn_iff_convex_epigraph_ite.1 (convexOn_const (0 : ℝ) convex_univ)
  have hdom₀ : {z : H₁ | (0 : EReal) ≠ ⊤} = univ := by ext z; simp
  have h := subdifferential_add_comp_eq_of_mem_intrinsicInterior W
    (f := fun _ : H₁ ↦ (0 : EReal)) (g := φ₁) hf₀_conv hφ₁ (fun _ ↦ EReal.zero_ne_bot) hφ₁_bot
    ⟨u₀, by rw [hdom₀, intrinsicInterior_univ]; exact mem_univ u₀, hWu₀⟩ u
  rwa [subdifferential_innerₗ_zero, Set.singleton_zero, zero_add,
    show (fun z : H₁ ↦ (0 : EReal) + φ₁ (W z)) = fun z ↦ φ₁ (W z) by ext z; exact zero_add _] at h

/-- **Effective-domain subgradient characterization for `φ₁ ∘ W` under relative-interior
qualification**: at `u ∈ {z : H₁ | φ₁ (W z) ≠ ⊤}`, `(φ₁ (W u)).toReal + ⟪ξ, z - u⟫ ≤
(φ₁ (W z)).toReal` on `dom(φ₁ ∘ W)` holds iff `ξ ∈ W† '' ∂φ₁(W u)`. -/
theorem forall_toReal_add_inner_le_comp_iff_of_mem_intrinsicInterior (W : H₁ →L[ℝ] H₂)
    {φ₁ : H₂ → EReal} (hφ₁ : Convex ℝ {q : H₂ × ℝ | φ₁ q.1 ≤ q.2}) (hφ₁_bot : ∀ y, φ₁ y ≠ ⊥)
    (hqual : ∃ u₀ : H₁, W u₀ ∈ intrinsicInterior ℝ {y | φ₁ y ≠ ⊤})
    {u : H₁} (hu : u ∈ {z : H₁ | φ₁ (W z) ≠ ⊤}) (ξ : H₁) :
    (∀ z : H₁, φ₁ (W z) ≠ ⊤ → (φ₁ (W u)).toReal + ⟪ξ, z - u⟫ ≤ (φ₁ (W z)).toReal) ↔
      ξ ∈ ContinuousLinearMap.adjoint W '' subdifferential (innerₗ H₂) φ₁ (W u) := by
  rw [← subdifferential_comp_eq_of_mem_intrinsicInterior W hφ₁ hφ₁_bot hqual u,
    mem_subdifferential_iff_forall_toReal_add_le (innerₗ H₁) (fun z ↦ hφ₁_bot (W z)) hu]
  exact forall₂_congr fun _ _ ↦ by rw [innerₗ_apply_apply, real_inner_comm]

/-- **Nonemptiness and chain-rule representation at relative-interior points**: when
`W u ∈ intrinsicInterior ℝ {y | φ₁ y ≠ ⊤}`, `∂(φ₁ ∘ W)(u) = W† '' ∂φ₁(W u)` is nonempty. -/
theorem nonempty_subdifferential_comp_of_mem_intrinsicInterior (W : H₁ →L[ℝ] H₂)
    {φ₁ : H₂ → EReal} (hφ₁ : Convex ℝ {q : H₂ × ℝ | φ₁ q.1 ≤ q.2}) (hφ₁_bot : ∀ y, φ₁ y ≠ ⊥)
    {u : H₁} (hu : W u ∈ intrinsicInterior ℝ {y | φ₁ y ≠ ⊤}) :
    subdifferential (innerₗ H₁) (fun z ↦ φ₁ (W z)) u =
        ContinuousLinearMap.adjoint W '' subdifferential (innerₗ H₂) φ₁ (W u) ∧
      (subdifferential (innerₗ H₁) (fun z ↦ φ₁ (W z)) u).Nonempty := by
  have hchain := subdifferential_comp_eq_of_mem_intrinsicInterior W hφ₁ hφ₁_bot ⟨u, hu⟩ u
  refine ⟨hchain, hchain ▸ Nonempty.image _ ?_⟩
  set y₀ : H₂ := W u; have hy₀_top : φ₁ y₀ ≠ ⊤ := intrinsicInterior_subset hu
  have hdom_ind : {y : H₂ | erealIndicator {y₀} y ≠ ⊤} = {y₀} := by
    ext y; simp [ne_eq, erealIndicator_eq_top_iff]
  have hmin (y : H₂) : erealIndicator {y₀} y₀ + φ₁ y₀ ≤ erealIndicator {y₀} y + φ₁ y := by
    by_cases hy : y = y₀
    · subst hy; exact le_rfl
    · rw [erealIndicator_of_notMem (mem_singleton_iff.not.2 hy),
        EReal.top_add_of_ne_bot (hφ₁_bot y)]; exact le_top
  have hinf : (⨅ y : H₂, (erealIndicator {y₀} y + φ₁ y)) = erealIndicator {y₀} y₀ + φ₁ y₀ :=
    le_antisymm (iInf_le _ y₀) (le_iInf hmin)
  have hμ_bot : (⨅ y : H₂, (erealIndicator {y₀} y + φ₁ y)) ≠ ⊥ := by
    rw [hinf, erealIndicator_of_mem (mem_singleton y₀), zero_add]; exact hφ₁_bot y₀
  obtain ⟨_, ⟨vStar, hv₁, hv₂, hgap⟩, -⟩ :=
    fenchel_rockafellar_duality_id_of_mem_intrinsicInterior
      (convex_epigraph_erealIndicator_iff.2 (convex_singleton y₀)) hφ₁
      (erealIndicator_ne_bot {y₀}) hφ₁_bot
      ⟨y₀, by rw [hdom_ind, intrinsicInterior_singleton]; exact ⟨mem_singleton y₀, hu⟩⟩ hμ_bot
  rw [hinf] at hgap
  obtain ⟨-, hsub_φ₁⟩ :=
    (kuhn_tucker_fenchel_iff (innerₗ H₂) (innerₗ H₂) LinearMap.id LinearMap.id (fun _ _ ↦ rfl)
      (erealIndicator_ne_bot {y₀}) hφ₁_bot y₀ vStar).1
      ⟨by simp, hy₀_top, hv₁, hv₂, hgap.symm⟩
  exact ⟨-vStar, hsub_φ₁⟩

/-- **Relative-interior Moreau–Rockafellar subdifferential sum rule** on finite-dimensional `H₂`
(Rockafellar, Theorem 23.8): under `∃ v₀, v₀ ∈ intrinsicInterior ℝ {v | φ₁ v ≠ ⊤} ∩
intrinsicInterior ℝ {v | φ₂ v ≠ ⊤}`, `∂(φ₁ + φ₂)(v) = ∂φ₁(v) + ∂φ₂(v)` for all `v : H₂`. -/
theorem subdifferential_add_eq_of_mem_intrinsicInterior {φ₁ φ₂ : H₂ → EReal}
    (hφ₁ : Convex ℝ {p : H₂ × ℝ | φ₁ p.1 ≤ p.2}) (hφ₂ : Convex ℝ {q : H₂ × ℝ | φ₂ q.1 ≤ q.2})
    (hφ₁_bot : ∀ v, φ₁ v ≠ ⊥) (hφ₂_bot : ∀ v, φ₂ v ≠ ⊥)
    (hqual : ∃ v₀, v₀ ∈ intrinsicInterior ℝ {v | φ₁ v ≠ ⊤} ∩
      intrinsicInterior ℝ {v | φ₂ v ≠ ⊤}) (v : H₂) :
    subdifferential (innerₗ H₂) (φ₁ + φ₂) v =
      subdifferential (innerₗ H₂) φ₁ v + subdifferential (innerₗ H₂) φ₂ v := by
  change subdifferential (innerₗ H₂) (fun z ↦ φ₁ z + φ₂ z) v = _
  have h := subdifferential_add_comp_eq_of_mem_intrinsicInterior (ContinuousLinearMap.id ℝ H₂)
    hφ₁ hφ₂ hφ₁_bot hφ₂_bot (by simpa [mem_inter_iff] using hqual) v
  simpa only [ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.coe_id', Set.image_id] using h

/-- **Relative-interior conjugate infimal convolution theorem** (Rockafellar, Theorem 16.4): on
finite-dimensional `H₂` under intersecting effective-domain relative interiors,
`(φ₁ + φ₂)⋆ = φ₁⋆ □ φ₂⋆` everywhere and the infimal convolution is exact wherever `≠ ⊤`. -/
theorem fenchelConjugate_add_eq_infimalConv_of_mem_intrinsicInterior {φ₁ φ₂ : H₂ → EReal}
    (hφ₁ : Convex ℝ {p : H₂ × ℝ | φ₁ p.1 ≤ p.2}) (hφ₂ : Convex ℝ {q : H₂ × ℝ | φ₂ q.1 ≤ q.2})
    (hφ₁_bot : ∀ v, φ₁ v ≠ ⊥) (hφ₂_bot : ∀ v, φ₂ v ≠ ⊥)
    (hqual : ∃ v₀, v₀ ∈ intrinsicInterior ℝ {v | φ₁ v ≠ ⊤} ∩
      intrinsicInterior ℝ {v | φ₂ v ≠ ⊤}) :
    fenchelConjugate (innerₗ H₂) (φ₁ + φ₂) =
        infimalConv (fenchelConjugate (innerₗ H₂) φ₁) (fenchelConjugate (innerₗ H₂) φ₂) ∧
      ∀ y : H₂, fenchelConjugate (innerₗ H₂) (φ₁ + φ₂) y ≠ ⊤ →
        IsExactInfimalConv (fenchelConjugate (innerₗ H₂) φ₁)
          (fenchelConjugate (innerₗ H₂) φ₂) y := by
  obtain ⟨v₀, hv₀₁, hv₀₂⟩ := hqual
  have hv₀₁_D : φ₁ v₀ ≠ ⊤ := intrinsicInterior_subset hv₀₁
  have hv₀₂_D : φ₂ v₀ ≠ ⊤ := intrinsicInterior_subset hv₀₂
  have hle := fenchelConjugate_add_le_infimalConv (innerₗ H₂) hφ₁_bot hφ₂_bot ⟨v₀, hv₀₁_D, hv₀₂_D⟩
  have hexact {y : H₂} (hy : fenchelConjugate (innerₗ H₂) (φ₁ + φ₂) y ≠ ⊤) :
      ∃ η : H₂, fenchelConjugate (innerₗ H₂) (φ₁ + φ₂) y =
        fenchelConjugate (innerₗ H₂) φ₁ η + fenchelConjugate (innerₗ H₂) φ₂ (y - η) := by
    have hsum_v₀ : (φ₁ + φ₂) v₀ ≠ ⊤ := EReal.add_ne_top hv₀₁_D hv₀₂_D
    have hy_bot := fenchelConjugate_ne_bot (innerₗ H₂) hsum_v₀ y
    let φ₁t : H₂ → EReal := fun z ↦ φ₁ z + ((innerₗ H₂ z (-y) + (0 : ℝ) : ℝ) : EReal)
    have hφ₁t_conv := (convex_epigraph_add_affine_iff (innerₗ H₂) (-y) 0).2 hφ₁
    have hφ₁t_bot (z : H₂) : φ₁t z ≠ ⊥ := EReal.add_ne_bot_iff.2 ⟨hφ₁_bot z, EReal.coe_ne_bot _⟩
    have hφ₁t_dom : {z : H₂ | φ₁t z ≠ ⊤} = {z : H₂ | φ₁ z ≠ ⊤} := by
      ext z; simp only [mem_ofPred_eq, φ₁t, ne_eq]
      exact ⟨fun h hz ↦ h (hz ▸ EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)),
        fun hz ↦ EReal.add_ne_top hz (EReal.coe_ne_top _)⟩
    have hinf_eq : (⨅ z : H₂, (φ₁t z + φ₂ z)) = -fenchelConjugate (innerₗ H₂) (φ₁ + φ₂) y := by
      have hneg : -(⨆ z, (innerₗ H₂ z y : EReal) - (φ₁ + φ₂) z) =
          ⨅ z, -((innerₗ H₂ z y : EReal) - (φ₁ + φ₂) z) :=
        OrderIso.map_iSup EReal.negOrderIso _
      rw [fenchelConjugate_apply, hneg]; refine iInf_congr fun z ↦ ?_
      simp only [φ₁t, Pi.add_apply, map_neg, add_zero]
      rw [EReal.neg_coe_sub, EReal.coe_neg, sub_eq_add_neg, add_right_comm]
    have hμ_bot : (⨅ z : H₂, (φ₁t z + φ₂ z)) ≠ ⊥ := by
      rw [hinf_eq, ne_eq, EReal.neg_eq_bot_iff]; exact hy
    obtain ⟨_, ⟨vStar, hv₁, hv₂, hgap⟩, -⟩ :=
      fenchel_rockafellar_duality_id_of_mem_intrinsicInterior hφ₁t_conv hφ₂ hφ₁t_bot hφ₂_bot
        ⟨v₀, hφ₁t_dom.symm ▸ hv₀₁, hv₀₂⟩ hμ_bot
    rw [hinf_eq, fenchelConjugate_innerₗ_sub_inner φ₁ y vStar] at hgap
    rw [fenchelConjugate_innerₗ_sub_inner φ₁ y vStar] at hv₁
    have hfb := fenchelConjugate_ne_bot (innerₗ H₂) hv₀₁_D (vStar + y)
    have hgb := fenchelConjugate_ne_bot (innerₗ H₂) hv₀₂_D (-vStar)
    refine ⟨vStar + y, ?_⟩
    rw [show y - (vStar + y) = -vStar by abel]
    rw [← EReal.coe_toReal hy hy_bot, ← EReal.coe_toReal hv₁ hfb, ← EReal.coe_toReal hv₂ hgb]
      at hgap ⊢
    norm_cast at hgap ⊢; linarith
  have heq : fenchelConjugate (innerₗ H₂) (φ₁ + φ₂) =
      infimalConv (fenchelConjugate (innerₗ H₂) φ₁) (fenchelConjugate (innerₗ H₂) φ₂) := by
    ext y; rcases eq_or_ne (fenchelConjugate (innerₗ H₂) (φ₁ + φ₂) y) ⊤ with htop | hne_top
    · exact le_antisymm (hle y) (htop ▸ le_top)
    · obtain ⟨η, hsum⟩ := hexact hne_top
      exact le_antisymm (hle y) (hsum ▸ infimalConv_le _ _ y η)
  exact ⟨heq, fun y hy ↦ let ⟨η, hsum⟩ := hexact hy; isExactInfimalConv_iff.2 ⟨η, heq ▸ hsum⟩⟩

/-- **Subdifferential sum-with-composition rule for a real-valued convex summand `f₀ : H₁ → ℝ`.** -/
theorem subdifferential_coe_add_comp_eq_of_mem_intrinsicInterior (W : H₁ →L[ℝ] H₂)
    {f₀ : H₁ → ℝ} {g : H₂ → EReal}
    (hf₀ : ConvexOn ℝ univ f₀) (hg : Convex ℝ {q : H₂ × ℝ | g q.1 ≤ q.2})
    (hg_bot : ∀ y, g y ≠ ⊥) (hqual : ∃ u₀ : H₁, W u₀ ∈ intrinsicInterior ℝ {y | g y ≠ ⊤})
    (u : H₁) :
    subdifferential (innerₗ H₁) (fun z ↦ (f₀ z : EReal) + g (W z)) u =
      subdifferential (innerₗ H₁) (fun z ↦ (f₀ z : EReal)) u +
        ContinuousLinearMap.adjoint W '' subdifferential (innerₗ H₂) g (W u) := by
  obtain ⟨u₀, hWu₀⟩ := hqual
  have hf_conv : Convex ℝ {p : H₁ × ℝ | (f₀ p.1 : EReal) ≤ p.2} := by
    simpa using convexOn_iff_convex_epigraph_ite.1 hf₀
  have hdom : {u : H₁ | (f₀ u : EReal) ≠ ⊤} = univ := by ext z; simp
  exact subdifferential_add_comp_eq_of_mem_intrinsicInterior W hf_conv hg
    (fun z ↦ EReal.coe_ne_bot (f₀ z)) hg_bot
    ⟨u₀, by rw [hdom, intrinsicInterior_univ]; exact mem_univ u₀, hWu₀⟩ u

/-- For `f₀ : H₁ → ℝ` (`ConvexOn ℝ Set.univ f₀`) with `HasGradientAt f₀ grad_u u`,
`subdifferential (innerₗ H₁) (fun z ↦ (f₀ z : EReal)) u = {grad_u}`. -/
theorem subdifferential_coe_eq_singleton_of_hasGradientAt {f₀ : H₁ → ℝ} {u grad_u : H₁}
    (hf₀ : ConvexOn ℝ univ f₀) (hgrad : HasGradientAt f₀ grad_u u) :
    subdifferential (innerₗ H₁) (fun z ↦ (f₀ z : EReal)) u = {grad_u} := by
  have htoReal : (fun z : H₁ ↦ ((f₀ z : EReal)).toReal) = f₀ := funext fun _ ↦ EReal.toReal_coe _
  have hf_conv : Convex ℝ {p : H₁ × ℝ | (f₀ p.1 : EReal) ≤ p.2} := by
    simpa using convexOn_iff_convex_epigraph_ite.1 hf₀
  ext ξ; rw [mem_singleton_iff]; refine ⟨fun hξ ↦ ?_, ?_⟩
  · have hgrad_ξ := hasGradientAt_toReal_of_mem_subdifferential hξ
      (Eventually.of_forall fun z ↦ EReal.coe_ne_top (f₀ z))
      (htoReal.symm ▸ hgrad.differentiableAt)
    rw [htoReal] at hgrad_ξ; exact hgrad_ξ.unique hgrad
  · rintro rfl
    have hmem := gradient_toReal_mem_subdifferential hf_conv (fun z ↦ EReal.coe_ne_bot (f₀ z))
      (EReal.coe_ne_top (f₀ u)) (htoReal.symm ▸ hgrad.differentiableAt)
    rwa [htoReal, hgrad.gradient] at hmem

/-- **First-order optimality criterion for smooth-plus-composite convex minimization**
(Rockafellar, Theorem 31.1): when `f₀ : H₁ → ℝ` is convex on `Set.univ` with Fréchet gradient
`grad_u` at `u`, `g : H₂ → EReal` has convex real epigraph and never takes `⊥`, and
`∃ u₀ : H₁, W u₀ ∈ intrinsicInterior ℝ {y | g y ≠ ⊤}`, `u` globally minimizes
`z ↦ (f₀ z : EReal) + g (W z)` iff `∃ v ∈ ∂g(W u), grad_u + W† v = 0`. -/
theorem isMinOn_coe_add_comp_iff_of_mem_intrinsicInterior (W : H₁ →L[ℝ] H₂)
    {f₀ : H₁ → ℝ} {g : H₂ → EReal} {u grad_u : H₁}
    (hf₀ : ConvexOn ℝ univ f₀) (hgrad : HasGradientAt f₀ grad_u u)
    (hg : Convex ℝ {q : H₂ × ℝ | g q.1 ≤ q.2}) (hg_bot : ∀ y, g y ≠ ⊥)
    (hqual : ∃ u₀ : H₁, W u₀ ∈ intrinsicInterior ℝ {y | g y ≠ ⊤}) :
    IsMinOn (fun z ↦ (f₀ z : EReal) + g (W z)) univ u ↔
      ∃ v ∈ subdifferential (innerₗ H₂) g (W u),
        grad_u + ContinuousLinearMap.adjoint W v = 0 := by
  obtain ⟨u₀, hWu₀⟩ := hqual
  have hprop : IsProper (fun z ↦ (f₀ z : EReal) + g (W z)) := isProper_iff.2
    ⟨fun z ↦ EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot (f₀ z), hg_bot (W z)⟩,
      u₀, EReal.add_ne_top (EReal.coe_ne_top (f₀ u₀)) (intrinsicInterior_subset hWu₀)⟩
  rw [← zero_mem_subdifferential_iff_isMinOn (innerₗ H₁) hprop u,
    subdifferential_coe_add_comp_eq_of_mem_intrinsicInterior W hf₀ hg hg_bot ⟨u₀, hWu₀⟩ u,
    subdifferential_coe_eq_singleton_of_hasGradientAt hf₀ hgrad, Set.singleton_add]
  simp only [mem_image]
  exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, heq⟩ ↦ ⟨v, hv, heq⟩,
    fun ⟨v, hv, heq⟩ ↦ ⟨ContinuousLinearMap.adjoint W v, ⟨v, hv, rfl⟩, heq⟩⟩

end RelativeMoreauRockafellar

/-! ### Domain-authentic 2D line-segment witnesses and 1D hypothesis sharpness -/
section WitnessesAndSharpness

/-- The horizontal 1D line segment `[-1, 1] × {0}` inside `EuclideanSpace ℝ (Fin 2)`. -/
def horizSegment2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y : EuclideanSpace ℝ (Fin 2) | y.ofLp 0 ∈ Icc (-1 : ℝ) 1 ∧ y.ofLp 1 = 0}

/-- Explicit defining formula for `ConvexAnalysis.horizSegment2D`. -/
theorem horizSegment2D_def :
    horizSegment2D = {y : EuclideanSpace ℝ (Fin 2) | y.ofLp 0 ∈ Icc (-1 : ℝ) 1 ∧ y.ofLp 1 = 0} :=
  (rfl)

/-- Coordinate characterization of membership in `ConvexAnalysis.horizSegment2D`. -/
@[simp, grind =] theorem mem_horizSegment2D_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ horizSegment2D ↔ y.ofLp 0 ∈ Icc (-1 : ℝ) 1 ∧ y.ofLp 1 = 0 := (Iff.rfl)

/-- The vertical 1D line segment `{0} × [-1, 1]` inside `EuclideanSpace ℝ (Fin 2)`. -/
def vertSegment2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y : EuclideanSpace ℝ (Fin 2) | y.ofLp 0 = 0 ∧ y.ofLp 1 ∈ Icc (-1 : ℝ) 1}

/-- Explicit defining formula for `ConvexAnalysis.vertSegment2D`. -/
theorem vertSegment2D_def :
    vertSegment2D = {y : EuclideanSpace ℝ (Fin 2) | y.ofLp 0 = 0 ∧ y.ofLp 1 ∈ Icc (-1 : ℝ) 1} :=
  (rfl)

/-- Coordinate characterization of membership in `ConvexAnalysis.vertSegment2D`. -/
@[simp, grind =] theorem mem_vertSegment2D_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ vertSegment2D ↔ y.ofLp 0 = 0 ∧ y.ofLp 1 ∈ Icc (-1 : ℝ) 1 := (Iff.rfl)

/-- `horizSegment2D` is convex in `EuclideanSpace ℝ (Fin 2)`. -/
theorem convex_horizSegment2D : Convex ℝ horizSegment2D :=
  fun _ ⟨hx0, hx1⟩ _ ⟨hy0, hy1⟩ _ _ ha hb hab ↦
    ⟨(convex_Icc (-1 : ℝ) 1) hx0 hy0 ha hb hab, by simp [hx1, hy1]⟩

/-- `vertSegment2D` is convex in `EuclideanSpace ℝ (Fin 2)`. -/
theorem convex_vertSegment2D : Convex ℝ vertSegment2D :=
  fun _ ⟨hx0, hx1⟩ _ ⟨hy0, hy1⟩ _ _ ha hb hab ↦
    ⟨by simp [hx0, hy0], (convex_Icc (-1 : ℝ) 1) hx1 hy1 ha hb hab⟩

/-- `horizSegment2D` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_horizSegment2D : IsClosed horizSegment2D :=
  (isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    (isClosed_eq (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)

/-- `vertSegment2D` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_vertSegment2D : IsClosed vertSegment2D :=
  (isClosed_eq (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).inter
    (isClosed_Icc.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)

/-- The 1D segment `horizSegment2D` has empty ambient topological interior in `ℝ²`. -/
theorem interior_horizSegment2D_eq_empty : interior horizSegment2D = ∅ := by
  refine eq_empty_of_forall_notMem fun y hy ↦ ?_
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy)
  let e₁ : EuclideanSpace ℝ (Fin 2) := (r / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he₁_norm : ‖e₁‖ = r / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (half_pos hr_pos).le,
      EuclideanSpace.orthonormal_single.1 (1 : Fin 2), mul_one]
  have hcoord := (hball (by rw [Metric.mem_ball, dist_self_add_left, he₁_norm]; linarith)).2
  simp only [e₁, PiLp.add_apply, (interior_subset hy).2, zero_add, PiLp.smul_apply,
    PiLp.ofLp_single, Pi.single_eq_same, smul_eq_mul, mul_one] at hcoord; linarith

/-- The 1D segment `vertSegment2D` has empty ambient topological interior in `ℝ²`. -/
theorem interior_vertSegment2D_eq_empty : interior vertSegment2D = ∅ := by
  refine eq_empty_of_forall_notMem fun y hy ↦ ?_
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy)
  let e₀ : EuclideanSpace ℝ (Fin 2) := (r / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = r / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (half_pos hr_pos).le,
      EuclideanSpace.orthonormal_single.1 (0 : Fin 2), mul_one]
  have hcoord := (hball (by rw [Metric.mem_ball, dist_self_add_left, he₀_norm]; linarith)).1
  simp only [e₀, PiLp.add_apply, (interior_subset hy).1, zero_add, PiLp.smul_apply,
    PiLp.ofLp_single, Pi.single_eq_same, smul_eq_mul, mul_one] at hcoord; linarith

/-- The origin `0` belongs to the relative (intrinsic) interior of `horizSegment2D`. -/
theorem zero_mem_intrinsicInterior_horizSegment2D :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ intrinsicInterior ℝ horizSegment2D := by
  rw [mem_intrinsicInterior_iff_eventually]
  refine ⟨subset_affineSpan ℝ horizSegment2D (by simp), ?_⟩
  have hspan_le : affineSpan ℝ horizSegment2D ≤
      (LinearMap.ker (EuclideanSpace.proj (1 : Fin 2)).toLinearMap).toAffineSubspace :=
    affineSpan_le.2 fun _ hy ↦ hy.2
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one] with y hy_b hy_a
  rw [Metric.mem_ball, dist_zero_right] at hy_b
  have hle : |y.ofLp 0| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le y 0).trans hy_b.le
  exact ⟨abs_le.1 hle, hspan_le hy_a⟩

/-- The origin `0` belongs to the relative (intrinsic) interior of `vertSegment2D`. -/
theorem zero_mem_intrinsicInterior_vertSegment2D :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ intrinsicInterior ℝ vertSegment2D := by
  rw [mem_intrinsicInterior_iff_eventually]
  refine ⟨subset_affineSpan ℝ vertSegment2D (by simp), ?_⟩
  have hspan_le : affineSpan ℝ vertSegment2D ≤
      (LinearMap.ker (EuclideanSpace.proj (0 : Fin 2)).toLinearMap).toAffineSubspace :=
    affineSpan_le.2 fun _ hy ↦ hy.1
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one] with y hy_b hy_a
  rw [Metric.mem_ball, dist_zero_right] at hy_b
  have hle : |y.ofLp 1| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le y 1).trans hy_b.le
  exact ⟨hspan_le hy_a, abs_le.1 hle⟩

/-- Classical topological-interior upper-boundedness qualification fails everywhere on `ℝ²` for
`erealIndicator horizSegment2D`. -/
theorem not_exists_eventually_le_erealIndicator_horizSegment2D :
    ¬ ∃ (y₀ : EuclideanSpace ℝ (Fin 2)) (M : ℝ),
      ∀ᶠ w in 𝓝 y₀, erealIndicator horizSegment2D w ≤ (M : EReal) := by
  rintro ⟨y₀, M, hM⟩
  have hy₀_int : y₀ ∈ interior horizSegment2D := mem_interior_iff_mem_nhds.2 <| hM.mono fun w hw ↦
    by_contra fun (hnot : w ∉ horizSegment2D) ↦
      EReal.coe_ne_top M (top_le_iff.1 (erealIndicator_of_notMem hnot ▸ hw))
  rw [interior_horizSegment2D_eq_empty] at hy₀_int; exact hy₀_int

/-- **2D line-segment positive witness for relative-interior Moreau–Rockafellar calculus**:
`erealIndicator horizSegment2D` and `erealIndicator vertSegment2D` are proper, lower semicontinuous,
and convex on `EuclideanSpace ℝ (Fin 2)` with empty ambient effective-domain interiors, yet `0` lies
in both relative interiors so the relative-interior chain rule and sum rule hold everywhere. -/
theorem subdifferential_erealIndicator_horizSegment2D_witness :
    let gh := erealIndicator horizSegment2D
    let gv := erealIndicator vertSegment2D
    IsProper gh ∧ IsProper gv ∧ LowerSemicontinuous gh ∧ LowerSemicontinuous gv ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | gh p.1 ≤ p.2} ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | gv p.1 ≤ p.2} ∧
      interior {y : EuclideanSpace ℝ (Fin 2) | gh y ≠ ⊤} = ∅ ∧
      interior {y : EuclideanSpace ℝ (Fin 2) | gv y ≠ ⊤} = ∅ ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ intrinsicInterior ℝ {y | gh y ≠ ⊤} ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ intrinsicInterior ℝ {y | gv y ≠ ⊤} ∧
      (∀ (H₁ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
        (W : H₁ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (u : H₁),
        subdifferential (innerₗ H₁) (fun z ↦ gh (W z)) u =
          ContinuousLinearMap.adjoint W '' subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
            gh (W u)) ∧
      (∀ v : EuclideanSpace ℝ (Fin 2),
        subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) (gh + gv) v =
          subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) gh v +
            subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) gv v) := by
  dsimp only
  have hdom_h : {y : EuclideanSpace ℝ (Fin 2) | erealIndicator horizSegment2D y ≠ ⊤} =
      horizSegment2D := by ext y; rw [mem_ofPred_eq, ne_eq, erealIndicator_eq_top_iff, not_not]
  have hdom_v : {y : EuclideanSpace ℝ (Fin 2) | erealIndicator vertSegment2D y ≠ ⊤} =
      vertSegment2D := by ext y; rw [mem_ofPred_eq, ne_eq, erealIndicator_eq_top_iff, not_not]
  have hgh_conv := convex_epigraph_erealIndicator_iff.2 convex_horizSegment2D
  have hgv_conv := convex_epigraph_erealIndicator_iff.2 convex_vertSegment2D
  have h0_ri_h : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      intrinsicInterior ℝ {y | erealIndicator horizSegment2D y ≠ ⊤} :=
    hdom_h.symm ▸ zero_mem_intrinsicInterior_horizSegment2D
  have h0_ri_v : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      intrinsicInterior ℝ {y | erealIndicator vertSegment2D y ≠ ⊤} :=
    hdom_v.symm ▸ zero_mem_intrinsicInterior_vertSegment2D
  exact ⟨isProper_erealIndicator_iff.2 ⟨0, by simp⟩, isProper_erealIndicator_iff.2 ⟨0, by simp⟩,
    lowerSemicontinuous_erealIndicator_iff.2 isClosed_horizSegment2D,
    lowerSemicontinuous_erealIndicator_iff.2 isClosed_vertSegment2D, hgh_conv, hgv_conv,
    hdom_h.symm ▸ interior_horizSegment2D_eq_empty, hdom_v.symm ▸ interior_vertSegment2D_eq_empty,
    h0_ri_h, h0_ri_v,
    fun H₁ _ _ _ W u ↦ subdifferential_comp_eq_of_mem_intrinsicInterior W hgh_conv
      (erealIndicator_ne_bot horizSegment2D) ⟨0, by simpa only [map_zero] using h0_ri_h⟩ u,
    subdifferential_add_eq_of_mem_intrinsicInterior hgh_conv hgv_conv
      (erealIndicator_ne_bot horizSegment2D) (erealIndicator_ne_bot vertSegment2D)
      ⟨0, h0_ri_h, h0_ri_v⟩⟩

/-- Although `0 ∈ dom(negSqrtRay) ∩ dom(nonposIndicator)`, the relative interiors of their
effective domains in `ℝ` are disjoint (`= ∅`). -/
theorem intrinsicInterior_dom_negSqrtRay_inter_nonposIndicator_eq_empty :
    intrinsicInterior ℝ {x : ℝ | negSqrtRay x ≠ ⊤} ∩
      intrinsicInterior ℝ {x : ℝ | nonposIndicator x ≠ ⊤} = ∅ := by
  refine eq_empty_of_forall_notMem fun x ⟨hx₁, hx₂⟩ ↦ ?_
  have hx0 : x = 0 := le_antisymm
    (by_contra fun h ↦ (intrinsicInterior_subset hx₂) (nonposIndicator_of_pos (not_le.1 h)))
    (by_contra fun h ↦ (intrinsicInterior_subset hx₁) (negSqrtRay_of_neg (not_le.1 h)))
  subst hx0
  have h1_mem : (1 : ℝ) ∈ {z : ℝ | negSqrtRay z ≠ ⊤} := by
    rw [mem_ofPred_eq, negSqrtRay_of_nonneg zero_le_one]; exact EReal.coe_ne_top _
  have hv_dir : (0 : ℝ) - 1 ∈ (affineSpan ℝ {z : ℝ | negSqrtRay z ≠ ⊤}).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (intrinsicInterior_subset hx₁))
      (subset_affineSpan ℝ _ h1_mem)
  obtain ⟨ε, hε_mem, hε_pos⟩ :=
    (((eventually_add_smul_mem_of_mem_intrinsicInterior hx₁ hv_dir).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  replace hε_pos : 0 < ε := mem_Ioi.1 hε_pos
  exact hε_mem (negSqrtRay_of_neg (by simp only [smul_eq_mul]; linarith))

/-- **Hypothesis-sharpness witness for intersecting relative interiors**: `negSqrtRay` and
`nonposIndicator` are proper, lower semicontinuous, and convex on `ℝ` with
`(0 : ℝ) ∈ {x | negSqrtRay x ≠ ⊤} ∩ {x | nonposIndicator x ≠ ⊤}`, yet their effective-domain
relative interiors are disjoint and `∂f(0) + ∂g(0) = ∅ ⊂ ∂(f + g)(0) = Set.univ`. -/
theorem subdifferential_innerₗ_negSqrtRay_ssubset_add :
    IsProper negSqrtRay ∧ IsProper nonposIndicator ∧ LowerSemicontinuous negSqrtRay ∧
      LowerSemicontinuous nonposIndicator ∧ Convex ℝ {p : ℝ × ℝ | negSqrtRay p.1 ≤ p.2} ∧
      Convex ℝ {p : ℝ × ℝ | nonposIndicator p.1 ≤ p.2} ∧
      (0 : ℝ) ∈ {x : ℝ | negSqrtRay x ≠ ⊤} ∩ {x : ℝ | nonposIndicator x ≠ ⊤} ∧
      intrinsicInterior ℝ {x : ℝ | negSqrtRay x ≠ ⊤} ∩
        intrinsicInterior ℝ {x : ℝ | nonposIndicator x ≠ ⊤} = ∅ ∧
      subdifferential (innerₗ ℝ) negSqrtRay 0 +
          subdifferential (innerₗ ℝ) nonposIndicator 0 = ∅ ∧
      subdifferential (innerₗ ℝ) negSqrtRay 0 +
          subdifferential (innerₗ ℝ) nonposIndicator 0 ⊂
        subdifferential (innerₗ ℝ) (negSqrtRay + nonposIndicator) 0 := by
  have hsub_f : subdifferential (innerₗ ℝ) negSqrtRay 0 = ∅ :=
    eq_empty_of_forall_notMem fun _ hy ↦ by
      have h := mem_subdifferential_topDualPairing_toDual_iff.2 hy
      rw [subdifferential_negSqrtRay_zero] at h; exact h
  have hsub_fg : subdifferential (innerₗ ℝ) (negSqrtRay + nonposIndicator) 0 = univ := by
    ext y; rw [← mem_subdifferential_topDualPairing_toDual_iff,
      subdifferential_negSqrtRay_add_nonposIndicator_zero]
    exact ⟨fun _ ↦ mem_univ y, fun _ ↦ mem_univ _⟩
  have hsum_empty :
      subdifferential (innerₗ ℝ) negSqrtRay 0 +
        subdifferential (innerₗ ℝ) nonposIndicator 0 = ∅ := by rw [hsub_f, empty_add]
  refine ⟨isProper_negSqrtRay, isProper_nonposIndicator, lowerSemicontinuous_negSqrtRay,
    lowerSemicontinuous_nonposIndicator, convex_epigraph_negSqrtRay,
    convex_epigraph_nonposIndicator,
    by rw [dom_negSqrtRay_inter_dom_nonposIndicator]; exact mem_singleton 0,
    intrinsicInterior_dom_negSqrtRay_inter_nonposIndicator_eq_empty, hsum_empty, ?_⟩
  rw [hsum_empty, hsub_fg]; exact empty_ssubset.2 ⟨0, mem_univ 0⟩

end WitnessesAndSharpness

end ConvexAnalysis

end
end
