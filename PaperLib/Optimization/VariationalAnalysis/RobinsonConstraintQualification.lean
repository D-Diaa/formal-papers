/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Surjective Implicit Function Theorem, Robinson's CQ, and Metric Regularity

This module proves the finite-dimensional surjective-partial-derivative $C^1$ implicit function
theorem, defines Robinson's constraint qualification (`VariationalAnalysis.SatisfiesRobinsonCQ`),
and establishes its tangent-cone characterization, uniform openness modulus, metric regularity
estimate, and preimage tangent inclusion:

1. **Surjective-partial-derivative $C^1$ implicit function theorem**:
   `VariationalAnalysis.exists_contDiff_implicit_of_surjective_snd`.
2. **Robinson's constraint qualification and tangent characterization**:
   `VariationalAnalysis.SatisfiesRobinsonCQ`, `VariationalAnalysis.satisfiesRobinsonCQ_def`,
   `VariationalAnalysis.satisfiesRobinsonCQ_iff`,
   `VariationalAnalysis.satisfiesRobinsonCQ_iff_range_sub_tangentCone`,
   `VariationalAnalysis.exists_robinson_modulus_of_satisfiesRobinsonCQ`.
3. **Metric regularity and preimage tangent inclusion**:
   `VariationalAnalysis.exists_infDist_le_mul_infDist_of_satisfiesRobinsonCQ`,
   `VariationalAnalysis.mem_posTangentConeAt_preimage_of_satisfiesRobinsonCQ`.
-/

public section

open Filter Metric Set
open scoped Topology ContDiff Pointwise

namespace VariationalAnalysis

/-! ### 1. Surjective-Partial-Derivative C¹ Implicit Function Theorem -/

section SurjectiveIFT

/-- **Surjective-partial-derivative $C^1$ implicit function theorem**: if
`F_map : E₁ × E₂ → F` is $C^1$ at `(x₀, y₀)` with `F_map (x₀, y₀) = 0` and surjective partial
derivative `fderiv ℝ (fun y ↦ F_map (x₀, y)) y₀`, where `E₁` is complete and `F` is
finite-dimensional, then near `x₀` there exists a $C^1$ local solution branch `y` with
`y x₀ = y₀` and `F_map (x, y x) = 0`. -/
theorem exists_contDiff_implicit_of_surjective_snd
    {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {F_map : E₁ × E₂ → F} {x₀ : E₁} {y₀ : E₂}
    (hF : ContDiffAt ℝ 1 F_map (x₀, y₀)) (hF0 : F_map (x₀, y₀) = 0)
    (hsurj : Function.Surjective (fderiv ℝ (fun y ↦ F_map (x₀, y)) y₀)) :
    ∃ δ > (0 : ℝ), ∃ y : E₁ → E₂, ContDiffOn ℝ 1 y (Metric.ball x₀ δ) ∧ y x₀ = y₀ ∧
      ∀ x ∈ Metric.ball x₀ δ, F_map (x, y x) = 0 := by
  have hdiff : DifferentiableAt ℝ F_map (x₀, y₀) := hF.differentiableAt one_ne_zero
  have hf2 : fderiv ℝ (fun y ↦ F_map (x₀, y)) y₀ =
      fderiv ℝ F_map (x₀, y₀) ∘L ContinuousLinearMap.inr ℝ E₁ E₂ :=
    (hdiff.hasFDerivAt.comp y₀ ((hasFDerivAt_const x₀ y₀).prodMk (hasFDerivAt_id y₀))).fderiv
  rw [hf2] at hsurj
  obtain ⟨L₀, hL₀⟩ := LinearMap.exists_rightInverse_of_surjective
    (fderiv ℝ F_map (x₀, y₀) ∘L ContinuousLinearMap.inr ℝ E₁ E₂).toLinearMap
    (LinearMap.range_eq_top.2 hsurj)
  let L : F →L[ℝ] E₂ := L₀.toContinuousLinearMap
  have hL : (fderiv ℝ F_map (x₀, y₀) ∘L ContinuousLinearMap.inr ℝ E₁ E₂) ∘L L =
      ContinuousLinearMap.id ℝ F := by ext v; exact DFunLike.congr_fun hL₀ v
  let Φ : E₁ × F → E₁ × E₂ := fun p ↦ (p.1, y₀ + L p.2)
  let G : E₁ × F → F := fun p ↦ F_map (Φ p)
  have hΦ0 : Φ (x₀, 0) = (x₀, y₀) := by simp [Φ]
  have hΦ_cd : ContDiff ℝ 1 Φ :=
    contDiff_fst.prodMk (contDiff_const.add (L.contDiff.comp contDiff_snd))
  have hG_cd : ContDiffAt ℝ 1 G (x₀, 0) :=
    (hΦ0.symm ▸ hF : ContDiffAt ℝ 1 F_map (Φ (x₀, 0))).comp (x₀, (0 : F)) hΦ_cd.contDiffAt
  obtain ⟨W, hW_open, hW_mem, hW_cd⟩ := hG_cd.contDiffOn' le_rfl (by simp)
  rw [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hW_cd
  have hΦ_der : HasFDerivAt Φ
      (ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ E₁ F)
        (L ∘L ContinuousLinearMap.snd ℝ E₁ F)) (x₀, 0) := by
    have hsnd : HasFDerivAt (fun p : E₁ × F ↦ y₀ + L p.2)
        (L ∘L ContinuousLinearMap.snd ℝ E₁ F) (x₀, 0) := by
      simpa using (hasFDerivAt_const y₀ (x₀, (0 : F))).fun_add
        (L.hasFDerivAt.comp (x₀, 0) hasFDerivAt_snd)
    exact hasFDerivAt_fst.prodMk hsnd
  have hG_der : HasFDerivAt G ((fderiv ℝ F_map (x₀, y₀)).comp
      (ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ E₁ F)
        (L ∘L ContinuousLinearMap.snd ℝ E₁ F))) (x₀, 0) :=
    (hΦ0.symm ▸ hdiff.hasFDerivAt : HasFDerivAt F_map _ (Φ (x₀, 0))).comp (x₀, 0) hΦ_der
  have hinv_snd : (fderiv ℝ G (x₀, 0) ∘L ContinuousLinearMap.inr ℝ E₁ F).IsInvertible := by
    rw [hG_der.fderiv]
    rw [show ((fderiv ℝ F_map (x₀, y₀)).comp (ContinuousLinearMap.prod
          (ContinuousLinearMap.fst ℝ E₁ F) (L ∘L ContinuousLinearMap.snd ℝ E₁ F))) ∘L
        ContinuousLinearMap.inr ℝ E₁ F = ContinuousLinearMap.id ℝ F from
      ContinuousLinearMap.ext fun v ↦ DFunLike.congr_fun hL v]
    exact ⟨ContinuousLinearEquiv.refl ℝ F, rfl⟩
  obtain ⟨U, hU_open, hx₀U, hz_cd⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hW_cd hW_open hW_mem one_ne_zero hinv_snd
  let z := (hW_cd.contDiffAt (hW_open.mem_nhds hW_mem)).implicitFunction one_ne_zero hinv_snd
  have hz_self : z x₀ = 0 :=
    (hW_cd.contDiffAt (hW_open.mem_nhds hW_mem)).implicitFunction_apply_self one_ne_zero hinv_snd
  have hz_evt : ∀ᶠ x in 𝓝 x₀, G (x, z x) = G (x₀, 0) :=
    (hW_cd.contDiffAt (hW_open.mem_nhds hW_mem)).eventually_apply_implicitFunction
      one_ne_zero hinv_snd
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hz_evt.and (hU_open.mem_nhds hx₀U))
  refine ⟨δ, hδ, fun x ↦ y₀ + L (z x),
    contDiffOn_const.add (L.contDiff.comp_contDiffOn (hz_cd.mono fun x hx ↦ (hball x hx).2)),
    by simp [hz_self], fun x hx ↦ (hball x hx).1.trans (by simp [G, hΦ0, hF0])⟩

end SurjectiveIFT

/-! ### 2. Robinson's CQ, Tangent Characterization, and Metric Regularity -/

section RobinsonDef

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Robinson's Constraint Qualification** for `G : E → F` and `K : Set F` at `x₀ : E`:
`0 ∈ interior {G x₀ + fderiv ℝ G x₀ d - k | d ∈ E, k ∈ K}`. -/
def SatisfiesRobinsonCQ (G : E → F) (K : Set F) (x₀ : E) : Prop :=
  (0 : F) ∈ interior ((fun p : E × F ↦ G x₀ + fderiv ℝ G x₀ p.1 - p.2) '' (Set.univ ×ˢ K))

theorem satisfiesRobinsonCQ_def (G : E → F) (K : Set F) (x₀ : E) :
    SatisfiesRobinsonCQ G K x₀ ↔
      (0 : F) ∈ interior ((fun p : E × F ↦ G x₀ + fderiv ℝ G x₀ p.1 - p.2) '' (Set.univ ×ˢ K)) :=
  Iff.rfl

@[simp, grind =]
theorem satisfiesRobinsonCQ_iff {G : E → F} {K : Set F} {x₀ : E} :
    SatisfiesRobinsonCQ G K x₀ ↔
      (0 : F) ∈ interior ((fun p : E × F ↦ G x₀ + fderiv ℝ G x₀ p.1 - p.2) '' (Set.univ ×ˢ K)) :=
  Iff.rfl

end RobinsonDef

section RobinsonFiniteDim

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
private lemma convex_robinsonImage {G : E → F} {K : Set F} (hK : Convex ℝ K) (x₀ : E) :
    Convex ℝ ((fun p : E × F ↦ G x₀ + fderiv ℝ G x₀ p.1 - p.2) '' (Set.univ ×ˢ K)) :=
  (convex_univ.prod hK).affine_image
    { toFun := fun p ↦ G x₀ + fderiv ℝ G x₀ p.1 - p.2
      linear := (fderiv ℝ G x₀).toLinearMap.comp (LinearMap.fst ℝ E F) - LinearMap.snd ℝ E F
      map_vadd' := fun p v ↦ by
        simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, map_add, LinearMap.sub_apply,
          LinearMap.comp_apply, LinearMap.fst_apply, ContinuousLinearMap.coe_coe,
          LinearMap.snd_apply]
        abel }

private lemma exists_strongDual_nonpos_of_notMem_interior_convex
    {M : Set F} (hM : Convex ℝ M) (h0M : (0 : F) ∈ M) (h0not : (0 : F) ∉ interior M) :
    ∃ φ : StrongDual ℝ F, φ ≠ 0 ∧ ∀ m ∈ M, φ m ≤ 0 := by
  by_cases hMint : (interior M).Nonempty
  · obtain ⟨φ, hφne, hφ⟩ := geometric_hahn_banach_of_nonempty_interior_point hM h0not hMint
    exact ⟨φ, hφne, fun m hm ↦ by simpa using hφ m hm⟩
  · have haff : affineSpan ℝ M ≠ ⊤ := fun htop ↦
      hMint ((hM.interior_nonempty_iff_affineSpan_eq_top).mpr htop)
    have hspan : Submodule.span ℝ M ≠ ⊤ := by
      intro htop
      apply haff
      have hsub : Submodule.span ℝ M ≤ vectorSpan ℝ M :=
        Submodule.span_le.mpr fun (m : F) hm ↦ by
          simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hm h0M
      have hvec : vectorSpan ℝ M = ⊤ := top_unique (htop ▸ hsub)
      rw [eq_top_iff]
      intro x _
      have hx_mem : x -ᵥ (0 : F) ∈ (affineSpan ℝ M).direction := by
        rw [direction_affineSpan, hvec]
        trivial
      simpa [vsub_eq_sub] using AffineSubspace.vadd_mem_of_mem_direction hx_mem
        (subset_affineSpan ℝ M h0M)
    obtain ⟨φ₀, hφ₀ne, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hspan)
    refine ⟨φ₀.toContinuousLinearMap, fun h0 ↦ hφ₀ne (LinearMap.ext fun x ↦
      DFunLike.congr_fun h0 x), fun m hm ↦ ?_⟩
    change φ₀ m ≤ 0
    rw [LinearMap.mem_ker.mp (hker (Submodule.subset_span hm))]

/-- **Tangent-cone characterization of Robinson's CQ** for finite-dimensional `F`, convex `K`,
and `G x₀ ∈ K`: `SatisfiesRobinsonCQ G K x₀` iff
`Set.range (fderiv ℝ G x₀) - posTangentConeAt K (G x₀) = Set.univ`. -/
theorem satisfiesRobinsonCQ_iff_range_sub_tangentCone
    {G : E → F} {K : Set F} (hK : Convex ℝ K) {x₀ : E} (hx₀ : G x₀ ∈ K) :
    SatisfiesRobinsonCQ G K x₀ ↔
      Set.range (fderiv ℝ G x₀) - posTangentConeAt K (G x₀) = Set.univ := by
  let A := fderiv ℝ G x₀
  let R : Set F := {u : F | ∃ t : ℝ, 0 ≤ t ∧ ∃ k ∈ K, u = t • (k - G x₀)}
  have hT_eq : posTangentConeAt K (G x₀) = closure R :=
    posTangentConeAt_eq_closure_cone_of_convex hK hx₀
  constructor
  · intro hRCQ
    obtain ⟨r, hr, hball⟩ :=
      Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds (satisfiesRobinsonCQ_iff.mp hRCQ))
    rw [eq_univ_iff_forall]
    intro v
    by_cases hv : v = 0
    · exact ⟨A 0, mem_range_self 0, 0, zero_mem_posTangentConeAt_of_mem hx₀, by simp [hv]⟩
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let t : ℝ := r / (2 * ‖v‖)
      have ht : 0 < t := div_pos hr (by positivity)
      have htv : t • v ∈ Metric.ball (0 : F) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
        calc
          t * ‖v‖ = r / 2 := by dsimp [t]; field_simp [hvpos.ne']
          _ < r := half_lt_self hr
      obtain ⟨⟨d, k⟩, ⟨-, hkK⟩, hdk⟩ := interior_subset (hball htv)
      refine ⟨A (t⁻¹ • d), mem_range_self _, t⁻¹ • (k - G x₀),
        hT_eq ▸ subset_closure ⟨t⁻¹, inv_nonneg.mpr ht.le, k, hkK, rfl⟩, ?_⟩
      dsimp only
      have h1 : t • v = A d - (k - G x₀) := by
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hdk.symm
      rw [A.map_smul, ← smul_sub, ← h1, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  · intro huniv
    rw [satisfiesRobinsonCQ_iff]
    by_contra h0not
    obtain ⟨φ, hφne, hφ⟩ := exists_strongDual_nonpos_of_notMem_interior_convex
      (convex_robinsonImage hK x₀) ⟨(0, G x₀), ⟨mem_univ 0, hx₀⟩, by simp⟩ h0not
    have hR_nonpos : ∀ w ∈ Set.range A - R, φ w ≤ 0 := by
      rintro w ⟨_, ⟨d, rfl⟩, _, ⟨t, ht, k, hkK, rfl⟩, rfl⟩
      dsimp only
      rcases eq_or_lt_of_le ht with rfl | htpos
      · simpa using hφ _ ⟨(d, G x₀), ⟨mem_univ d, hx₀⟩, rfl⟩
      · have heq : A d - t • (k - G x₀) = t • (G x₀ + A (t⁻¹ • d) - k) := by
          simp only [smul_sub, smul_add, A.map_smul, smul_smul, mul_inv_cancel₀ htpos.ne',
            one_smul]
          abel
        rw [heq, map_smul]
        exact mul_nonpos_of_nonneg_of_nonpos ht (hφ _ ⟨(t⁻¹ • d, k), ⟨mem_univ _, hkK⟩, rfl⟩)
    have hcl_nonpos : ∀ w ∈ Set.range A - closure R, φ w ≤ 0 := by
      rintro w ⟨_, ⟨d, rfl⟩, u, hu, rfl⟩
      have hsub : A d - u ∈ closure (Set.range A - R) :=
        closure_mono (by rintro _ ⟨y, hy, rfl⟩; exact ⟨A d, mem_range_self d, y, hy, rfl⟩)
          (image_closure_subset_closure_image (continuous_const.sub continuous_id) ⟨u, hu, rfl⟩)
      exact (isClosed_Iic.preimage φ.continuous).closure_subset_iff.mpr hR_nonpos hsub
    obtain ⟨v, hv⟩ : ∃ v : F, φ v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hφne (ContinuousLinearMap.ext hall)
    let v₀ : F := if 0 < φ v then v else -v
    have hv₀ : 0 < φ v₀ := by
      dsimp only [v₀]
      split_ifs with h
      · exact h
      · rw [map_neg]
        exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hv)
    linarith [hcl_nonpos v₀ (by rw [← hT_eq, huniv]; exact mem_univ v₀)]

/-- **Robinson openness modulus**: under `SatisfiesRobinsonCQ G K x₀` with convex `K`, `G x₀ ∈ K`,
and finite-dimensional `F`, there exists `c > 0` such that every `v` with `‖v‖ ≤ c` satisfies
`v = G x₀ + fderiv ℝ G x₀ d - k` for some `‖d‖ ≤ 1` and `k ∈ K`. -/
theorem exists_robinson_modulus_of_satisfiesRobinsonCQ
    {G : E → F} {K : Set F} (hK : Convex ℝ K) {x₀ : E} (hx₀ : G x₀ ∈ K)
    (hRCQ : SatisfiesRobinsonCQ G K x₀) :
    ∃ c > (0 : ℝ), ∀ v : F, ‖v‖ ≤ c →
      ∃ d : E, ‖d‖ ≤ 1 ∧ ∃ k ∈ K, G x₀ + fderiv ℝ G x₀ d - k = v := by
  let A := fderiv ℝ G x₀
  obtain ⟨r₀, hr₀, hball⟩ :=
    Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds (satisfiesRobinsonCQ_iff.mp hRCQ))
  rcases subsingleton_or_nontrivial F with _ | _
  · exact ⟨1, one_pos, fun _ _ ↦ ⟨0, by simp, G x₀, hx₀, Subsingleton.elim _ _⟩⟩
  · let b := Module.Basis.ofVectorSpace ℝ F
    let ι := Module.Basis.ofVectorSpaceIndex ℝ F
    have : Fintype ι := Fintype.ofFinite ι
    let ε : ι → ℝ := fun i ↦ r₀ / (2 * ‖b i‖)
    have hεpos : ∀ i : ι, 0 < ε i := fun i ↦
      div_pos hr₀ (mul_pos two_pos (norm_pos_iff.mpr (b.ne_zero i)))
    have hsign_mem : ∀ (i : ι) (sg : Bool), ∃ p : E × F, p.2 ∈ K ∧
        G x₀ + A p.1 - p.2 = (if sg then (1 : ℝ) else -1) • (ε i • b i) := by
      intro i sg
      have hbi : (if sg then (1 : ℝ) else -1) • (ε i • b i) ∈ Metric.ball (0 : F) r₀ := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_smul,
          Real.norm_of_nonneg (hεpos i).le]
        have h1 : ‖if sg then (1 : ℝ) else -1‖ = 1 := by cases sg <;> simp
        have hbn : 0 < ‖b i‖ := norm_pos_iff.mpr (b.ne_zero i)
        rw [h1, one_mul]
        calc
          ε i * ‖b i‖ = r₀ / 2 := by dsimp [ε]; field_simp [hbn.ne']
          _ < r₀ := half_lt_self hr₀
      obtain ⟨p, ⟨-, hk⟩, hp⟩ := interior_subset (hball hbi)
      exact ⟨p, hk, hp⟩
    choose pSign hkSign hpSign using hsign_mem
    let R : ℝ := 1 + ∑ i : ι, (‖(pSign i true).1‖ + ‖(pSign i false).1‖)
    have hR_ge : 1 ≤ R := le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge
    let e : F →L[ℝ] (ι → ℝ) := (b.equivFun).toLinearMap.toContinuousLinearMap
    let Csum : ℝ := 1 + ∑ i : ι, ‖e‖ / ε i
    have hCsum_pos : 0 < Csum := add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun i _ ↦ div_nonneg (norm_nonneg _) (hεpos i).le)
    refine ⟨1 / (R * Csum), by positivity, fun v hv ↦ ?_⟩
    let y : F := R • v
    let s : ι → ℝ := fun i ↦ b.equivFun y i / ε i
    let a : ι → ℝ := fun i ↦ |s i|
    let sg : ι → Bool := fun i ↦ decide (0 ≤ s i)
    have hsum_le : ∑ i : ι, a i ≤ 1 := by
      have hy_norm : ‖y‖ ≤ 1 / Csum := by
        rw [norm_smul, Real.norm_of_nonneg hR_pos.le]
        calc
          R * ‖v‖ ≤ R * (1 / (R * Csum)) := mul_le_mul_of_nonneg_left hv hR_pos.le
          _ = 1 / Csum := by field_simp [hR_pos.ne']
      calc
        ∑ i : ι, a i ≤ ∑ i : ι, (‖e‖ / ε i) * ‖y‖ := Finset.sum_le_sum fun i _ ↦ by
            have h1 : |b.equivFun y i| ≤ ‖e y‖ := by simpa [e] using norm_le_pi_norm (e y) i
            calc
              a i = |b.equivFun y i| / ε i := by dsimp [a, s]; rw [abs_div, abs_of_pos (hεpos i)]
              _ ≤ (‖e‖ * ‖y‖) / ε i :=
                  div_le_div_of_nonneg_right (h1.trans (e.le_opNorm y)) (hεpos i).le
              _ = (‖e‖ / ε i) * ‖y‖ := by ring
        _ = (∑ i : ι, ‖e‖ / ε i) * ‖y‖ := by rw [← Finset.sum_mul]
        _ ≤ Csum * (1 / Csum) :=
            mul_le_mul (by dsimp [Csum]; linarith) hy_norm (norm_nonneg y) hCsum_pos.le
        _ = 1 := mul_one_div_cancel hCsum_pos.ne'
    let w₀ : ℝ := 1 - ∑ i : ι, a i
    let u : ι → E := fun i ↦ (pSign i (sg i)).1
    let q : ι → F := fun i ↦ (pSign i (sg i)).2
    let d : E := R⁻¹ • ∑ i : ι, a i • u i
    let k₀ : F := w₀ • G x₀ + ∑ i : ι, a i • q i
    let k : F := (1 - R⁻¹) • G x₀ + R⁻¹ • k₀
    have hk₀K : k₀ ∈ K := by
      let pts : Option ι → F := fun | none => G x₀ | some i => q i
      let wt : Option ι → ℝ := fun | none => w₀ | some i => a i
      rw [show k₀ = ∑ j : Option ι, wt j • pts j from
        (Fintype.sum_option fun j ↦ wt j • pts j).symm]
      refine hK.sum_mem (fun j _ ↦ by
          cases j with | none => exact sub_nonneg.mpr hsum_le | some _ => exact abs_nonneg _)
        (by rw [Fintype.sum_option]; dsimp [wt, w₀]; ring) fun j _ ↦ ?_
      cases j with | none => exact hx₀ | some i => exact hkSign i (sg i)
    have hkK : k ∈ K :=
      hK hx₀ hk₀K (sub_nonneg.mpr (inv_le_one_of_one_le₀ hR_ge))
        (inv_nonneg.mpr hR_pos.le) (by ring)
    have hd_norm : ‖d‖ ≤ 1 := by
      have hu_le : ∀ i : ι, ‖u i‖ ≤ R := fun i ↦ by
        have hpair : ‖u i‖ ≤ ‖(pSign i true).1‖ + ‖(pSign i false).1‖ := by
          dsimp [u]
          cases sg i <;> simp [norm_nonneg]
        have hle := hpair.trans (Finset.single_le_sum (f := fun j : ι ↦
          ‖(pSign j true).1‖ + ‖(pSign j false).1‖)
          (fun j _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ i))
        dsimp [R]
        linarith
      calc
        ‖d‖ = R⁻¹ * ‖∑ i : ι, a i • u i‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
        _ ≤ R⁻¹ * ∑ i : ι, a i * R := mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun i _ ↦ by
              rw [norm_smul, Real.norm_of_nonneg (abs_nonneg _)]
              exact mul_le_mul_of_nonneg_left (hu_le i) (abs_nonneg _))) (inv_nonneg.mpr hR_pos.le)
        _ = ∑ i : ι, a i := by
            rw [← Finset.sum_mul, mul_comm (∑ i, a i) R, ← mul_assoc, inv_mul_cancel₀ hR_pos.ne',
              one_mul]
        _ ≤ 1 := hsum_le
    refine ⟨d, hd_norm, k, hkK, ?_⟩
    have hcalc : ∑ i : ι, a i • (G x₀ + A (u i) - q i) = y := by
      have hterm : ∀ i : ι, a i • (G x₀ + A (u i) - q i) = b.equivFun y i • b i := fun i ↦ by
        rw [hpSign i (sg i), smul_smul, smul_smul]
        congr 1
        dsimp only [a, sg]
        by_cases hs : 0 ≤ s i
        · simp only [decide_eq_true hs, ↓reduceIte, mul_one, abs_of_nonneg hs, s,
            div_mul_cancel₀ _ (hεpos i).ne']
        · simp only [decide_eq_false hs, Bool.false_eq_true, ↓reduceIte, mul_neg_one,
            abs_of_neg (not_le.mp hs), neg_neg, s, div_mul_cancel₀ _ (hεpos i).ne']
      simp_rw [hterm]
      exact b.sum_equivFun y
    have hGx : G x₀ - k = R⁻¹ • (G x₀ - k₀) := by
      dsimp only [k]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hGx0 : G x₀ = w₀ • G x₀ + ∑ i : ι, a i • G x₀ := by
      rw [← Finset.sum_smul, ← add_smul, show w₀ + ∑ i : ι, a i = 1 by dsimp [w₀]; ring, one_smul]
    have hAd : A d = R⁻¹ • ∑ i : ι, a i • A (u i) := by
      dsimp only [d]
      rw [A.map_smul, map_sum]
      simp_rw [A.map_smul]
    rw [show G x₀ + A d - k = (G x₀ - k) + A d by abel, hGx, hAd, ← smul_add,
      show G x₀ - k₀ + ∑ i : ι, a i • A (u i) = ∑ i : ι, a i • (G x₀ + A (u i) - q i) by
        conv_lhs => rw [hGx0]
        dsimp only [k₀]
        simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        abel,
      hcalc]
    dsimp only [y]
    rw [smul_smul, inv_mul_cancel₀ hR_pos.ne', one_smul]

end RobinsonFiniteDim

section RobinsonRegularity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Robinson's Metric Regularity Theorem** under Robinson's CQ: for closed convex `K`, `G` $C^1$
at `x₀` with `G x₀ ∈ K`, and `SatisfiesRobinsonCQ G K x₀`, there exist `κ > 0` and `r > 0` such
that `Metric.infDist x (G ⁻¹' K) ≤ κ * Metric.infDist (G x) K` for all `x ∈ Metric.ball x₀ r`. -/
theorem exists_infDist_le_mul_infDist_of_satisfiesRobinsonCQ
    {G : E → F} {K : Set F} (hK_closed : IsClosed K) (hK : Convex ℝ K)
    {x₀ : E} (hG : ContDiffAt ℝ 1 G x₀) (hx₀K : G x₀ ∈ K)
    (hRCQ : SatisfiesRobinsonCQ G K x₀) :
    ∃ κ > (0 : ℝ), ∃ r > (0 : ℝ), (G ⁻¹' K).Nonempty ∧
      ∀ x ∈ Metric.ball x₀ r, Metric.infDist x (G ⁻¹' K) ≤ κ * Metric.infDist (G x) K := by
  let A := fderiv ℝ G x₀
  obtain ⟨c, hc, hmod⟩ := exists_robinson_modulus_of_satisfiesRobinsonCQ hK hx₀K hRCQ
  obtain ⟨δ₁, hδ₁, hstr_bd⟩ := Metric.mem_nhds_iff.mp
    ((hG.hasStrictFDerivAt_fderiv one_ne_zero).isLittleO.bound (by positivity : 0 < c / 4))
  obtain ⟨δ₂, hδ₂, hcont_bd⟩ := Metric.mem_nhds_iff.mp
    (hG.continuousAt.tendsto.eventually (Metric.ball_mem_nhds (G x₀) (by positivity : 0 < c / 8)))
  obtain ⟨W, hW_open, hx₀W, hW_cd⟩ := hG.contDiffOn' le_rfl (by simp)
  rw [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hW_cd
  obtain ⟨δ₃, hδ₃, hW_ball⟩ := Metric.isOpen_iff.mp hW_open x₀ hx₀W
  let δ : ℝ := min (δ₁ / 2) (min δ₂ (δ₃ / 2))
  have hδ : 0 < δ := lt_min (half_pos hδ₁) (lt_min hδ₂ (half_pos hδ₃))
  have hG_contOn : ContinuousOn G (Metric.closedBall x₀ δ) :=
    hW_cd.continuousOn.mono fun z hz ↦ hW_ball <| (Metric.mem_closedBall.mp hz).trans_lt
      ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₃)))
  obtain ⟨δ₄, hδ₄, hr_bd⟩ := Metric.mem_nhds_iff.mp (hG.continuousAt.tendsto.eventually
    (Metric.ball_mem_nhds (G x₀) (by positivity : 0 < (c / 2) * (δ / 2))))
  refine ⟨2 / c, by positivity, min (δ / 2) δ₄, lt_min (half_pos hδ) hδ₄, ⟨x₀, hx₀K⟩,
    fun x hx ↦ ?_⟩
  by_cases hxK : G x ∈ K
  · rw [Metric.infDist_zero_of_mem hxK, Metric.infDist_zero_of_mem (show x ∈ G ⁻¹' K from hxK),
      mul_zero]
  · let X := ↥(Metric.closedBall x₀ δ)
    have : CompleteSpace X := Metric.isClosed_closedBall.completeSpace_coe
    let φ : X → ℝ := fun z ↦ Metric.infDist (G z.1) K
    have hφ_lsc : LowerSemicontinuous φ :=
      ((Metric.continuous_infDist_pt K).comp_continuousOn hG_contOn).domRestrict.lowerSemicontinuous
    let xX : X := ⟨x, Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hx).le.trans
      ((min_le_left _ _).trans (half_lt_self hδ).le))⟩
    obtain ⟨y, hy_le, hy_min⟩ := hφ_lsc.exists_add_mul_dist_le_and_lt_add_mul_dist
      ⟨0, by rintro _ ⟨z, rfl⟩; exact Metric.infDist_nonneg⟩ (half_pos hc) xX
    have hφx_lt : φ xX < (c / 2) * (δ / 2) := (Metric.infDist_le_dist_of_mem hx₀K).trans_lt
      (hr_bd (Metric.ball_subset_ball (min_le_right _ _) hx))
    have hyx_lt : dist y.1 x < δ / 2 := by
      have hnn : 0 ≤ φ y := Metric.infDist_nonneg
      change φ y + (c / 2) * dist y.1 x ≤ φ xX at hy_le
      nlinarith [hφx_lt, half_pos hc]
    have hyx₀_lt : dist y.1 x₀ < δ := (dist_triangle y.1 x x₀).trans_lt
      (by linarith [hyx_lt, (Metric.mem_ball.mp hx).trans_le (min_le_left _ _)])
    have hφy0 : φ y = 0 := by
      by_contra hne
      have hφy_pos : 0 < φ y := lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hne)
      obtain ⟨k₀, hk₀K, hk₀_dist⟩ := hK_closed.exists_infDist_eq_dist ⟨G x₀, hx₀K⟩ (G y.1)
      have hk₀_norm : ‖G y.1 - k₀‖ = φ y := by rw [← dist_eq_norm]; exact hk₀_dist.symm
      let v : F := (c / φ y) • (k₀ - G y.1)
      obtain ⟨d, hd_norm, k₁, hk₁K, hdk₁⟩ := hmod v (by
        rw [norm_smul, Real.norm_of_nonneg (div_pos hc hφy_pos).le, norm_sub_rev, hk₀_norm,
          div_mul_cancel₀ _ hφy_pos.ne'])
      let t : ℝ := (1 / 2 : ℝ) * min 1 (min (1 / (1 + c / φ y)) (δ - dist y.1 x₀))
      have ht_pos : 0 < t := by have := sub_pos.mpr hyx₀_lt; positivity
      have ht_lt1 : t < 1 := by
        have h1 : t ≤ 1 / 2 :=
          mul_le_of_le_one_right (by norm_num) (min_le_left _ _)
        linarith
      have ht_comb : t * (1 + c / φ y) < 1 := by
        have h1 : t ≤ (1 / 2 : ℝ) * (1 / (1 + c / φ y)) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
        have h2 : 0 < 1 + c / φ y := by positivity
        calc
          t * (1 + c / φ y) ≤ ((1 / 2 : ℝ) * (1 / (1 + c / φ y))) * (1 + c / φ y) := by gcongr
          _ = 1 / 2 := by field_simp [h2.ne']
          _ < 1 := by norm_num
      have ht_ball : dist y.1 x₀ + t < δ := by
        have h1 : t ≤ (1 / 2 : ℝ) * (δ - dist y.1 x₀) := mul_le_mul_of_nonneg_left
          ((min_le_right (1 : ℝ) _).trans (min_le_right (1 / (1 + c / φ y)) _)) (by norm_num)
        linarith [sub_pos.mpr hyx₀_lt]
      let z₁ : E := y.1 + t • d
      have hz₁_mem : z₁ ∈ Metric.closedBall x₀ δ := by
        rw [Metric.mem_closedBall]
        calc
          dist z₁ x₀ ≤ dist z₁ y.1 + dist y.1 x₀ := dist_triangle _ _ _
          _ = t * ‖d‖ + dist y.1 x₀ := by
              rw [dist_eq_norm, show z₁ - y.1 = t • d by simp [z₁], norm_smul,
                Real.norm_of_nonneg ht_pos.le]
          _ ≤ t * 1 + dist y.1 x₀ := by gcongr
          _ ≤ δ := by linarith
      let z : X := ⟨z₁, hz₁_mem⟩
      let k_t : F := (1 - t) • k₀ + t • k₁
      have hk_tK : k_t ∈ K := hK hk₀K hk₁K (sub_nonneg.mpr ht_lt1.le) ht_pos.le (by ring)
      have hstr : ‖G z₁ - G y.1 - A (t • d)‖ ≤ (c / 4) * t := by
        have hpair : (z₁, y.1) ∈ Metric.ball (x₀, x₀) δ₁ := by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          exact ⟨(Metric.mem_closedBall.mp hz₁_mem).trans_lt
              ((min_le_left _ _).trans_lt (half_lt_self hδ₁)),
            hyx₀_lt.trans_le ((min_le_left _ _).trans (half_lt_self hδ₁).le)⟩
        have hb : ‖G z₁ - G y.1 - A (z₁ - y.1)‖ ≤ (c / 4) * ‖z₁ - y.1‖ := hstr_bd hpair
        rw [show z₁ - y.1 = t • d by simp [z₁]] at hb
        calc
          ‖G z₁ - G y.1 - A (t • d)‖ ≤ (c / 4) * ‖t • d‖ := hb
          _ = (c / 4) * (t * ‖d‖) := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
          _ ≤ (c / 4) * (t * 1) := by gcongr
          _ = (c / 4) * t := by ring
      have hy_G : ‖G y.1 - G x₀‖ ≤ c / 8 := by
        rw [← dist_eq_norm]
        exact (hcont_bd (hyx₀_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le
      have hlin_err : G y.1 + A (t • d) - k_t =
          (1 - t - t * (c / φ y)) • (G y.1 - k₀) + t • (G y.1 - G x₀) := by
        have hAd : A d = v + k₁ - G x₀ := by
          have := hdk₁
          rw [sub_eq_iff_eq_add] at this
          calc
            A d = (G x₀ + A d) - G x₀ := by abel
            _ = (v + k₁) - G x₀ := by rw [← this]
        rw [A.map_smul, hAd, smul_sub, smul_add,
          show t • v = (t * (c / φ y)) • (k₀ - G y.1) by dsimp [v]; rw [smul_smul]]
        dsimp only [k_t]
        rw [sub_smul, one_smul, smul_sub, sub_smul]
        module
      have hcoef : 0 < 1 - t - t * (c / φ y) := by
        have hsum : t + t * (c / φ y) = t * (1 + c / φ y) := by ring
        linarith [ht_comb]
      have hrem : ‖G y.1 + A (t • d) - k_t‖ ≤ (1 - t - t * (c / φ y)) * φ y + t * (c / 8) := by
        rw [hlin_err]
        calc
          ‖(1 - t - t * (c / φ y)) • (G y.1 - k₀) + t • (G y.1 - G x₀)‖
            ≤ ‖(1 - t - t * (c / φ y)) • (G y.1 - k₀)‖ + ‖t • (G y.1 - G x₀)‖ := norm_add_le _ _
          _ = (1 - t - t * (c / φ y)) * ‖G y.1 - k₀‖ + t * ‖G y.1 - G x₀‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hcoef.le, Real.norm_of_nonneg ht_pos.le]
          _ ≤ (1 - t - t * (c / φ y)) * φ y + t * (c / 8) := by rw [hk₀_norm]; gcongr
      have hdist_lt : φ z < φ y - (c / 2) * t := by
        have h1 : φ z ≤ ‖G z₁ - k_t‖ := by
          simpa [φ, z, dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := G z₁) hk_tK
        have h2 : ‖G z₁ - k_t‖ ≤ (c / 4) * t + ((1 - t - t * (c / φ y)) * φ y + t * (c / 8)) := by
          rw [show G z₁ - k_t = (G z₁ - G y.1 - A (t • d)) + (G y.1 + A (t • d) - k_t) by abel]
          exact (norm_add_le _ _).trans (add_le_add hstr hrem)
        have h3 : (1 - t - t * (c / φ y)) * φ y = φ y - t * φ y - c * t := by
          field_simp [hφy_pos.ne']
        have h4 : (c / 4) * t + (φ y - t * φ y - c * t + t * (c / 8)) < φ y - (c / 2) * t := by
          nlinarith [mul_pos ht_pos hc, mul_pos ht_pos hφy_pos]
        linarith
      by_cases hd0 : d = 0
      · have hzy : z = y := Subtype.ext (by simp [z, z₁, hd0])
        rw [hzy] at hdist_lt
        linarith [mul_pos (half_pos hc) ht_pos]
      · have hzy : z ≠ y := fun heq ↦ hd0 (by
          have hval : z₁ = y.1 := congrArg Subtype.val heq
          have htd : t • d = 0 := by simpa [z₁] using hval
          exact (smul_eq_zero.mp htd).resolve_left ht_pos.ne')
        have hdz : dist z y ≤ t := by
          change dist z₁ y.1 ≤ t
          rw [dist_eq_norm, show z₁ - y.1 = t • d by simp [z₁], norm_smul,
            Real.norm_of_nonneg ht_pos.le]
          exact mul_le_of_le_one_right ht_pos.le hd_norm
        linarith [hy_min z hzy, mul_le_mul_of_nonneg_left hdz (half_pos hc).le]
    have hyK : y.1 ∈ G ⁻¹' K :=
      hK_closed.closure_eq ▸ (Metric.mem_closure_iff_infDist_zero ⟨G x₀, hx₀K⟩).mpr hφy0
    have hinf_le : Metric.infDist x (G ⁻¹' K) ≤ dist y.1 x :=
      dist_comm x y.1 ▸ Metric.infDist_le_dist_of_mem hyK
    have h2 : dist y.1 x ≤ (2 / c) * Metric.infDist (G x) K := by
      change φ y + (c / 2) * dist y.1 x ≤ φ xX at hy_le
      rw [hφy0, zero_add] at hy_le
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      dsimp [φ, xX] at hy_le
      linarith
    exact hinf_le.trans h2

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma tendsto_fderiv_err_div_of_tendsto {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {g : E → W} {x₀ d : E} (hg : DifferentiableAt ℝ g x₀)
    {t : ℕ → ℝ} {w : ℕ → E} (htpos : ∀ k, 0 < t k)
    (hcurve : Tendsto (fun k ↦ x₀ + t k • w k) atTop (𝓝 x₀)) (hw : Tendsto w atTop (𝓝 d)) :
    Tendsto (fun k ↦ ‖g (x₀ + t k • w k) - (g x₀ + t k • fderiv ℝ g x₀ (w k))‖ / t k)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := ‖d‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hcurve.eventually (Asymptotics.isLittleO_iff.mp
    hg.hasFDerivAt.isLittleO (div_pos hε (by positivity : 0 < 2 * M))))
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hw.norm 1 zero_lt_one
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have hk1 := hN₁ k ((le_max_left N₁ N₂).trans hk)
  have hk2 := hN₂ k ((le_max_right N₁ N₂).trans hk)
  have hwk : ‖w k‖ ≤ M := by
    rw [Real.dist_eq] at hk2
    linarith [abs_sub_le_iff.mp hk2.le]
  simp only [add_sub_cancel_left] at hk1
  rw [dist_zero_right, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (htpos k).le),
    div_lt_iff₀ (htpos k), sub_add_eq_sub_sub, ← map_smul]
  calc
    ‖g (x₀ + t k • w k) - g x₀ - fderiv ℝ g x₀ (t k • w k)‖
      ≤ ε / (2 * M) * ‖t k • w k‖ := hk1
    _ = ε / (2 * M) * (t k * ‖w k‖) := by rw [norm_smul, Real.norm_of_nonneg (htpos k).le]
    _ ≤ ε / (2 * M) * (t k * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwk (htpos k).le) (by positivity)
    _ = (ε / 2) * t k := by field_simp [hM.ne']
    _ < ε * t k := mul_lt_mul_of_pos_right (half_lt_self hε) (htpos k)

/-- Under Robinson's CQ, every preimage tangent vector `fderiv ℝ G x₀ d ∈ posTangentConeAt K (G x₀)`
lies in the feasible tangent cone `posTangentConeAt (G ⁻¹' K) x₀`. -/
theorem mem_posTangentConeAt_preimage_of_satisfiesRobinsonCQ
    {G : E → F} {K : Set F} (hK_closed : IsClosed K) (hK : Convex ℝ K)
    {x₀ : E} (hG : ContDiffAt ℝ 1 G x₀) (hx₀K : G x₀ ∈ K)
    (hRCQ : SatisfiesRobinsonCQ G K x₀) {d : E}
    (hd : fderiv ℝ G x₀ d ∈ posTangentConeAt K (G x₀)) :
    d ∈ posTangentConeAt (G ⁻¹' K) x₀ := by
  obtain ⟨κ, _, r, hr, hne, hreg⟩ :=
    exists_infDist_le_mul_infDist_of_satisfiesRobinsonCQ hK_closed hK hG hx₀K hRCQ
  obtain ⟨t, w, htpos, ht0, hw, hmem⟩ := mem_posTangentConeAt_iff_exists_seq_pos.mp hd
  have hlim : Tendsto (fun k ↦ Metric.infDist (G x₀ + t k • fderiv ℝ G x₀ d) K / t k)
      atTop (𝓝 0) := by
    have hnorm : Tendsto (fun k ↦ ‖fderiv ℝ G x₀ d - w k‖) atTop (𝓝 0) := by
      simpa [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp hw
    refine squeeze_zero (fun k ↦ div_nonneg Metric.infDist_nonneg (htpos k).le) (fun k ↦ ?_) hnorm
    calc
      Metric.infDist (G x₀ + t k • fderiv ℝ G x₀ d) K / t k
        ≤ dist (G x₀ + t k • fderiv ℝ G x₀ d) (G x₀ + t k • w k) / t k :=
          div_le_div_of_nonneg_right (Metric.infDist_le_dist_of_mem (hmem k)) (htpos k).le
      _ = ‖fderiv ℝ G x₀ d - w k‖ := by
          rw [dist_eq_norm,
            show G x₀ + t k • fderiv ℝ G x₀ d - (G x₀ + t k • w k) =
              t k • (fderiv ℝ G x₀ d - w k) by module,
            norm_smul, Real.norm_of_nonneg (htpos k).le, mul_comm,
            mul_div_cancel_right₀ _ (htpos k).ne']
  have hcurve : Tendsto (fun k ↦ x₀ + t k • d) atTop (𝓝 x₀) := by
    simpa using tendsto_const_nhds.add (ht0.smul_const d)
  have hGd := tendsto_fderiv_err_div_of_tendsto (hG.differentiableAt one_ne_zero) htpos hcurve
    (tendsto_const_nhds (x := d))
  have hGK : Tendsto (fun k ↦ Metric.infDist (G (x₀ + t k • d)) K / t k) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ div_nonneg Metric.infDist_nonneg (htpos k).le) (fun k ↦ ?_)
      (by simpa using hlim.add hGd)
    have hlip := (Metric.lipschitz_infDist_pt K).dist_le_mul (G (x₀ + t k • d))
      (G x₀ + t k • fderiv ℝ G x₀ d)
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm] at hlip
    have h1 : Metric.infDist (G (x₀ + t k • d)) K ≤
        Metric.infDist (G x₀ + t k • fderiv ℝ G x₀ d) K +
          ‖G (x₀ + t k • d) - (G x₀ + t k • fderiv ℝ G x₀ d)‖ := by
      linarith [le_abs_self (Metric.infDist (G (x₀ + t k • d)) K -
        Metric.infDist (G x₀ + t k • fderiv ℝ G x₀ d) K)]
    calc
      Metric.infDist (G (x₀ + t k • d)) K / t k
        ≤ (Metric.infDist (G x₀ + t k • fderiv ℝ G x₀ d) K +
            ‖G (x₀ + t k • d) - (G x₀ + t k • fderiv ℝ G x₀ d)‖) / t k :=
          div_le_div_of_nonneg_right h1 (htpos k).le
      _ = _ := add_div _ _ _
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcurve.eventually (Metric.ball_mem_nhds x₀ hr))
  let t' : ℕ → ℝ := fun k ↦ t (k + N)
  have ht'_pos : ∀ k, 0 < t' k := fun k ↦ htpos (k + N)
  have ht'_lim : Tendsto t' atTop (𝓝 0) := ht0.comp (tendsto_add_atTop_nat N)
  have hinf_lim : Tendsto (fun k ↦ Metric.infDist (x₀ + t' k • d) (G ⁻¹' K) / t' k)
      atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ div_nonneg Metric.infDist_nonneg (ht'_pos k).le) (fun k ↦ by
      calc
        Metric.infDist (x₀ + t' k • d) (G ⁻¹' K) / t' k
          ≤ (κ * Metric.infDist (G (x₀ + t' k • d)) K) / t' k :=
            div_le_div_of_nonneg_right (hreg _ (hN (k + N) (Nat.le_add_left N k))) (ht'_pos k).le
        _ = κ * (Metric.infDist (G (x₀ + t' k • d)) K / t' k) := mul_div_assoc _ _ _)
      (by simpa using (tendsto_const_nhds (x := κ)).mul (hGK.comp (tendsto_add_atTop_nat N)))
  choose y hy_mem hy_d using fun k ↦ (Metric.infDist_lt_iff hne).mp
    (lt_add_of_pos_right (Metric.infDist (x₀ + t' k • d) (G ⁻¹' K))
      (div_pos (ht'_pos k) (Nat.cast_add_one_pos k)))
  let w' : ℕ → E := fun k ↦ (t' k)⁻¹ • (y k - x₀)
  refine mem_posTangentConeAt_iff_exists_seq_pos.mpr ⟨t', w', ht'_pos, ht'_lim,
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using hinf_lim.add tendsto_one_div_add_atTop_nhds_zero_nat)), fun k ↦ ?_⟩
  · have hsub : w' k - d = (t' k)⁻¹ • (y k - (x₀ + t' k • d)) := by
      dsimp only [w']
      rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ (ht'_pos k).ne', one_smul]
      abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht'_pos k).le),
      inv_mul_eq_div, norm_sub_rev, ← dist_eq_norm]
    have htk : t' k ≠ 0 := (ht'_pos k).ne'
    calc
      dist (x₀ + t' k • d) (y k) / t' k
        ≤ (Metric.infDist (x₀ + t' k • d) (G ⁻¹' K) + t' k / ((k : ℝ) + 1)) / t' k :=
          div_le_div_of_nonneg_right (hy_d k).le (ht'_pos k).le
      _ = Metric.infDist (x₀ + t' k • d) (G ⁻¹' K) / t' k + ((k : ℝ) + 1)⁻¹ := by field_simp [htk]
  · change x₀ + t' k • w' k ∈ G ⁻¹' K
    dsimp only [w']
    rw [smul_smul, mul_inv_cancel₀ (ht'_pos k).ne', one_smul, add_sub_cancel]
    exact hy_mem k

end RobinsonRegularity

end VariationalAnalysis
