module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.ModularFree
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.PunctureExtend

import PaperLib.Topology.SurfaceMappingClass.AlexanderSeam
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Jordan.Complement
import TauCeti.Analysis.Normed.Module.Ball.Exterior
import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.Topology.Compactification.OnePoint.CrossRatio
import TauCeti.Topology.Homeomorph.Piecewise
import TauCeti.Topology.Homotopy.Isotopy.Alexander
import TauCeti.Topology.Homotopy.Isotopy.Restrict

/-!
# Kneser's Theorem, Cross-Ratio Normalization, and Low-Complexity Sphere Mapping Class Groups

This module proves Kneser's isotopy theorem for self-homeomorphisms of `ℂ` fixing `0` and joint
continuity / normalization of the cross ratio on `OnePoint ℂ`, and deduces finiteness (hence
finite generation and virtual freeness) of the mapping class groups for the four spherical
low-complexity surfaces with at most three punctures:

1. **Kneser's theorem for `ℂ` fixing `0`**: combining Carathéodory's theorem on the inside of
   `f '' sphere 0 1`, circle isotopy extended radially via `TauCeti.sphereCone`, Alexander's
   trick on the unit disc, and holomorphic linearization via `dslope` shows that every
   `f : ℂ ≃ₜ ℂ` with `f 0 = 0` is isotopic fixing `0` either to `id` or to conjugation.
2. **Spherical cases `(0, 0, 1)`, `(0, 0, 0)`, and `(0, 0, 2)`**: deduces finiteness of
   `MappingClassGroup ℂ`, `MappingClassGroup (OnePoint ℂ)`, and
   `MappingClassGroup ↥({(0 : ℂ)}ᶜ)`.
3. **Cross-ratio normalization and `(0, 0, 3)`**: proves joint continuity of `OnePoint.crossRatio`
   on quadruples with pairwise distinct first three entries, normalizes any ambient isotopy of
   `OnePoint ℂ` fixing `{0, 1, ∞}` at time `1` to fix `{0, 1, ∞}` at all times, and deduces
   triviality of the pure oriented mapping class group of `OnePoint ℂ \ {0, 1, ∞}` and
   finiteness of `MappingClassGroup ↥({(0 : ℂ), 1}ᶜ)`.

## Main declarations

- `Homeomorph.exists_ambientIsotopy_complex_fixing_zero`
- `Homeomorph.exists_ambientIsotopy_onePoint_fixing_zero_one_infty`
- `Homeomorph.MappingClassGroup.eq_one_of_punctureExtend_compl_three`
- `Group.finite_mappingClassGroup_onePointComplex`
- `Group.fg_and_isVirtuallyFree_mappingClassGroup_onePointComplex`
- `Group.fg_and_isVirtuallyFree_mappingClassGroup_complex`
- `Group.fg_and_isVirtuallyFree_mappingClassGroup_complex_compl_zero`
- `Group.fg_and_isVirtuallyFree_mappingClassGroup_complex_compl_zero_one`
-/

public section

open Metric Set Filter Topology Complex Matrix
open scoped unitInterval MatrixGroups

namespace Homeomorph

/-! ### 1. Filled Hull of the Image of the Unit Circle -/

private lemma rank_real_complex_gt_one : (1 : Cardinal) < Module.rank ℝ ℂ := by
  have hfin : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  rw [← Module.finrank_eq_rank, hfin]
  norm_num

private lemma not_isBounded_univ_complex : ¬ Bornology.IsBounded (_root_.Set.univ : Set ℂ) := by
  intro hbd
  rw [Metric.isBounded_iff_subset_closedBall 0] at hbd
  obtain ⟨R, hR⟩ := hbd
  have hmem : ((max R 0 + 1 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) R := hR (mem_univ _)
  rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hmem
  linarith [le_max_left R 0]

private lemma filledHull_image_sphere_eq_image_closedBall (f : ℂ ≃ₜ ℂ) :
    TauCeti.filledHull (f '' sphere (0 : ℂ) 1) = f '' closedBall (0 : ℂ) 1 := by
  set C : Set ℂ := f '' sphere (0 : ℂ) 1
  set B : Set ℂ := f '' closedBall (0 : ℂ) 1
  have hB_bd : Bornology.IsBounded B :=
    ((isCompact_closedBall (0 : ℂ) 1).image f.continuous).isBounded
  have hExt_eq : f '' (closedBall (0 : ℂ) 1)ᶜ = Bᶜ := by
    ext y
    simp only [B, Set.mem_image, Set.mem_compl_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨x', hx', hEq⟩
      exact hx (f.injective hEq ▸ hx')
    · intro hy
      refine ⟨f.symm y, fun hmem => hy ⟨f.symm y, hmem, f.apply_symm_apply y⟩,
        f.apply_symm_apply y⟩
  have hExt_conn : IsConnected (f '' (closedBall (0 : ℂ) 1)ᶜ) :=
    (TauCeti.isPathConnected_compl_closedBall rank_real_complex_gt_one 0 1).isConnected.image
      f f.continuous.continuousOn
  have hExt_unbd : ¬ Bornology.IsBounded (f '' (closedBall (0 : ℂ) 1)ᶜ) := by
    rw [hExt_eq]
    intro hbd
    apply not_isBounded_univ_complex
    rw [← Set.union_compl_self B]
    exact hB_bd.union hbd
  have hExt_sub : f '' (closedBall (0 : ℂ) 1)ᶜ ⊆ Cᶜ := by
    rw [hExt_eq]
    exact Set.compl_subset_compl.mpr (Set.image_mono sphere_subset_closedBall)
  apply Subset.antisymm
  · intro y hy
    by_contra hyB
    have hyExt : y ∈ f '' (closedBall (0 : ℂ) 1)ᶜ := hExt_eq.symm ▸ hyB
    have hsub : f '' (closedBall (0 : ℂ) 1)ᶜ ⊆ connectedComponentIn Cᶜ y :=
      hExt_conn.isPreconnected.subset_connectedComponentIn hyExt hExt_sub
    exact hExt_unbd ((TauCeti.mem_filledHull_iff.mp hy).subset hsub)
  · rintro y ⟨x, hx, rfl⟩
    by_cases hxs : x ∈ sphere (0 : ℂ) 1
    · exact TauCeti.subset_filledHull ⟨x, hxs, rfl⟩
    · have hxball : x ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]
        rw [mem_closedBall_zero_iff] at hx
        rw [mem_sphere_zero_iff_norm] at hxs
        exact lt_of_le_of_ne hx hxs
      have hU_open : IsOpen (f '' ball (0 : ℂ) 1) := f.isOpenMap _ isOpen_ball
      have hV_open : IsOpen (f '' (closedBall (0 : ℂ) 1)ᶜ) :=
        f.isOpenMap _ isClosed_closedBall.isOpen_compl
      have hCcompl : Cᶜ ⊆ f '' ball (0 : ℂ) 1 ∪ f '' (closedBall (0 : ℂ) 1)ᶜ := by
        intro z hz
        by_cases hzB : z ∈ B
        · rcases hzB with ⟨w, hw, rfl⟩
          left
          refine ⟨w, ?_, rfl⟩
          rw [mem_ball_zero_iff]
          rw [mem_closedBall_zero_iff] at hw
          refine lt_of_le_of_ne hw fun hnorm => hz ⟨w, mem_sphere_zero_iff_norm.mpr hnorm, rfl⟩
        · right
          exact hExt_eq.symm ▸ hzB
      have hdisj : Disjoint (f '' ball (0 : ℂ) 1) (f '' (closedBall (0 : ℂ) 1)ᶜ) := by
        rw [Set.disjoint_left]
        rintro z ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hEq⟩
        exact hw₂ (f.injective hEq ▸ ball_subset_closedBall hw₁)
      have hcomp_sub : connectedComponentIn Cᶜ (f x) ⊆ f '' ball (0 : ℂ) 1 := by
        have hpc : IsPreconnected (connectedComponentIn Cᶜ (f x)) :=
          isPreconnected_connectedComponentIn
        have hsubUV : connectedComponentIn Cᶜ (f x) ⊆
            f '' ball (0 : ℂ) 1 ∪ f '' (closedBall (0 : ℂ) 1)ᶜ :=
          (connectedComponentIn_subset Cᶜ (f x)).trans hCcompl
        have hfxC : f x ∈ Cᶜ := by
          rintro ⟨w, hw, hEq⟩
          exact hxs (f.injective hEq ▸ hw)
        have hfx_mem : f x ∈ connectedComponentIn Cᶜ (f x) := mem_connectedComponentIn hfxC
        exact hpc.subset_left_of_subset_union hU_open hV_open hdisj hsubUV
          ⟨f x, hfx_mem, ⟨x, hxball, rfl⟩⟩
      rw [TauCeti.mem_filledHull_iff]
      exact hB_bd.subset (hcomp_sub.trans (Set.image_mono ball_subset_closedBall))

private lemma filledHull_image_sphere_sdiff (f : ℂ ≃ₜ ℂ) :
    TauCeti.filledHull (f '' sphere (0 : ℂ) 1) \ (f '' sphere (0 : ℂ) 1) =
      f '' ball (0 : ℂ) 1 := by
  rw [filledHull_image_sphere_eq_image_closedBall, ← Set.image_sdiff f.injective,
    closedBall_sdiff_sphere]

/-! ### 2. Building-Block Ambient Isotopies Fixing `0` on `ℂ` -/

private noncomputable def coneSlice (Ψ : TauCeti.AmbientIsotopy Circle) (t : I) : ℂ ≃ₜ ℂ :=
  ((Circle.homeomorphSphere.symm.trans (Ψ.homeomorph t)).trans
    Circle.homeomorphSphere).sphereCone

private lemma continuous_coneSlice (Ψ : TauCeti.AmbientIsotopy Circle) :
    Continuous (fun p : I × ℂ => coneSlice Ψ p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, z₀⟩
  by_cases hz₀ : z₀ = 0
  · subst hz₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hF0 : coneSlice Ψ t₀ 0 = 0 := Homeomorph.sphereCone_apply_zero _
    rw [hF0]
    have hmem : (_root_.Set.univ : Set I) ×ˢ ball (0 : ℂ) ε ∈ 𝓝 (t₀, (0 : ℂ)) :=
      prod_mem_nhds Filter.univ_mem (isOpen_ball.mem_nhds (mem_ball_self hε))
    refine Filter.mem_of_superset hmem ?_
    rintro ⟨t, z⟩ ⟨-, hz⟩
    change dist (coneSlice Ψ t z) 0 < ε
    rw [dist_zero_right, coneSlice, Homeomorph.norm_sphereCone_apply]
    simpa [mem_ball_zero_iff] using hz
  · have hopen : IsOpen (({(0 : ℂ)}ᶜ : Set ℂ)) := isClosed_singleton.isOpen_compl
    let e : I × ↥({(0 : ℂ)}ᶜ : Set ℂ) → I × ℂ := fun p => (p.1, p.2.1)
    have he_open : IsOpenEmbedding e := IsOpenEmbedding.id.prodMap hopen.isOpenEmbedding_subtypeVal
    let p₀ : I × ↥({(0 : ℂ)}ᶜ : Set ℂ) := (t₀, ⟨z₀, hz₀⟩)
    have hmap : Filter.map e (𝓝 p₀) = 𝓝 (t₀, z₀) := he_open.map_nhds_eq p₀
    rw [ContinuousAt, ← hmap, Filter.tendsto_map'_iff]
    let unitDir : ↥({(0 : ℂ)}ᶜ : Set ℂ) → sphere (0 : ℂ) 1 :=
      fun z => (homeomorphUnitSphereProd ℂ z).1
    have hunitDir : Continuous unitDir :=
      continuous_fst.comp (homeomorphUnitSphereProd ℂ).continuous
    have hcont : Continuous (fun q : I × ↥({(0 : ℂ)}ᶜ : Set ℂ) =>
        ‖q.2.1‖ • ((Circle.homeomorphSphere
          (Ψ.toContinuousMap (q.1, Circle.homeomorphSphere.symm (unitDir q.2))) :
            sphere (0 : ℂ) 1) : ℂ)) := by
      refine (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).smul ?_
      refine continuous_subtype_val.comp (Circle.homeomorphSphere.continuous.comp ?_)
      exact Ψ.continuous.comp
        (continuous_fst.prodMk (Circle.homeomorphSphere.symm.continuous.comp
          (hunitDir.comp continuous_snd)))
    have hEq : ((fun p : I × ℂ => coneSlice Ψ p.1 p.2) ∘ e) =
        (fun q : I × ↥({(0 : ℂ)}ᶜ : Set ℂ) =>
          ‖q.2.1‖ • ((Circle.homeomorphSphere
            (Ψ.toContinuousMap (q.1, Circle.homeomorphSphere.symm (unitDir q.2))) :
              sphere (0 : ℂ) 1) : ℂ)) := by
      funext ⟨t, z⟩
      simp only [Function.comp_apply, e, coneSlice, Homeomorph.coe_sphereCone]
      rw [TauCeti.sphereCone_of_ne_zero z.2]
      simp only [Function.comp_apply, Homeomorph.trans_apply,
        TauCeti.AmbientIsotopy.homeomorph_apply]
      rfl
    have hval : coneSlice Ψ t₀ z₀ =
        ‖p₀.2.1‖ • ((Circle.homeomorphSphere
          (Ψ.toContinuousMap (p₀.1, Circle.homeomorphSphere.symm (unitDir p₀.2))) :
            sphere (0 : ℂ) 1) : ℂ) := congrFun hEq p₀
    rw [hEq, hval]
    exact hcont.continuousAt (x := p₀)

private noncomputable def coneAmbientIsotopy (Ψ : TauCeti.AmbientIsotopy Circle) :
    TauCeti.AmbientIsotopy ℂ where
  toFun p := coneSlice Ψ p.1 p.2
  continuous_toFun := continuous_coneSlice Ψ
  map_zero_left' z := by
    have h0 : Ψ.homeomorph 0 = Homeomorph.refl Circle := by
      ext u
      simp [TauCeti.AmbientIsotopy.homeomorph_apply]
    have h1 : (Circle.homeomorphSphere.symm.trans (Ψ.homeomorph 0)).trans
        Circle.homeomorphSphere = Homeomorph.refl (sphere (0 : ℂ) 1) := by
      ext u
      simp [h0]
    simp [coneSlice, h1, Homeomorph.sphereCone_refl]
  isHomeomorph_total' := by
    let H : I × ℂ ≃ₜ I × ℂ :=
      { toFun := fun p => (p.1, coneSlice Ψ p.1 p.2)
        invFun := fun p => (p.1, coneSlice Ψ.symm p.1 p.2)
        left_inv := fun ⟨t, z⟩ => by
          refine Prod.ext rfl ?_
          dsimp only
          have hsymm : coneSlice Ψ.symm t = (coneSlice Ψ t).symm := by
            simp only [coneSlice, TauCeti.AmbientIsotopy.homeomorph_symm,
              Homeomorph.sphereCone_symm]
            congr 1
          rw [hsymm, Homeomorph.symm_apply_apply]
        right_inv := fun ⟨t, z⟩ => by
          refine Prod.ext rfl ?_
          dsimp only
          have hsymm : coneSlice Ψ.symm t = (coneSlice Ψ t).symm := by
            simp only [coneSlice, TauCeti.AmbientIsotopy.homeomorph_symm,
              Homeomorph.sphereCone_symm]
            congr 1
          rw [hsymm, Homeomorph.apply_symm_apply]
        continuous_toFun := continuous_fst.prodMk (continuous_coneSlice Ψ)
        continuous_invFun := continuous_fst.prodMk (continuous_coneSlice Ψ.symm) }
    exact H.isHomeomorph

private lemma coneAmbientIsotopy_fixes_zero (Ψ : TauCeti.AmbientIsotopy Circle) (t : I) :
    (coneAmbientIsotopy Ψ).toContinuousMap (t, (0 : ℂ)) = 0 :=
  Homeomorph.sphereCone_apply_zero _

private lemma coneAmbientIsotopy_finalHomeomorph (Ψ : TauCeti.AmbientIsotopy Circle) :
    (coneAmbientIsotopy Ψ).finalHomeomorph =
      ((Circle.homeomorphSphere.symm.trans Ψ.finalHomeomorph).trans
        Circle.homeomorphSphere).sphereCone := by
  ext z
  rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
  change coneSlice Ψ 1 z = _
  have h1 : Ψ.homeomorph 1 = Ψ.finalHomeomorph := by
    ext u
    rw [TauCeti.AmbientIsotopy.homeomorph_apply, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
      TauCeti.AmbientIsotopy.final_apply]
  rw [coneSlice, h1]

private lemma exists_alexanderIsotopy_fixing_zero (k : ℂ ≃ₜ ℂ) (hk0 : k 0 = 0)
    (hkext : ∀ z : ℂ, 1 ≤ ‖z‖ → k z = z) :
    ∃ Φ : TauCeti.AmbientIsotopy ℂ, Φ.finalHomeomorph = k ∧
      ∀ t : I, Φ.toContinuousMap (t, 0) = 0 := by
  have hbd : ∀ z : ℂ, ‖k z - z‖ ≤ 2 := by
    intro z
    by_cases hz : 1 ≤ ‖z‖
    · rw [hkext z hz, sub_self, norm_zero]
      norm_num
    · push Not at hz
      have hkz : ‖k z‖ ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hfix : k (k z) = k z := hkext (k z) hgt.le
        have hEq : k z = z := k.injective hfix
        linarith [hEq ▸ hgt]
      calc ‖k z - z‖ ≤ ‖k z‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add hkz hz.le
        _ = 2 := by norm_num
  refine ⟨k.alexanderIsotopy 2 hbd, ?_, ?_⟩
  · ext z
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply]
    exact Homeomorph.alexanderIsotopy_final k 2 hbd z
  · intro t
    by_cases ht : t = 0
    · subst ht
      exact TauCeti.AmbientIsotopy.map_zero_left _ 0
    · rw [Homeomorph.alexanderIsotopy_apply_of_ne_zero k 2 hbd ht 0, smul_zero, hk0, smul_zero]

private lemma exists_linearization_ambientIsotopy (h : ℂ ≃ₜ ℂ) (hh0 : h 0 = 0)
    (hholo : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) :
    ∃ Φ : TauCeti.AmbientIsotopy ℂ, Φ.finalHomeomorph = h ∧
      ∀ t : I, Φ.toContinuousMap (t, 0) = 0 := by
  have h0ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hdiff0 : DifferentiableAt ℂ h 0 := hholo.differentiableAt (isOpen_ball.mem_nhds h0ball)
  set a : ℂ := deriv h 0
  have ha : a ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hholo isOpen_ball h.injective.injOn h0ball
  have hinv_deriv : HasDerivAt h.symm a⁻¹ 0 := by
    have h1 := TauCeti.hasDerivAt_invFunOn hholo isOpen_ball h.injective.injOn h0ball
    rw [hh0] at h1
    have hopen : IsOpen (h '' ball (0 : ℂ) 1) := h.isOpenMap _ isOpen_ball
    have h0img : (0 : ℂ) ∈ h '' ball (0 : ℂ) 1 := ⟨0, h0ball, hh0⟩
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds h0img] with w hw
    rcases hw with ⟨z, hz, rfl⟩
    rw [h.symm_apply_apply]
    exact (h.injective.injOn.leftInvOn_invFunOn hz).symm
  have hdiff_symm0 : DifferentiableAt ℂ h.symm 0 := hinv_deriv.differentiableAt
  have hderiv_symm0 : deriv h.symm 0 = a⁻¹ := hinv_deriv.deriv
  have hdslope_h : Continuous (dslope h 0) :=
    continuousOn_univ.mp
      ((continuousOn_dslope Filter.univ_mem).mpr ⟨h.continuous.continuousOn, hdiff0⟩)
  have hdslope_hs : Continuous (dslope h.symm 0) :=
    continuousOn_univ.mp
      ((continuousOn_dslope Filter.univ_mem).mpr ⟨h.symm.continuous.continuousOn, hdiff_symm0⟩)
  set c : ℂ := Complex.log a
  have hexp_c : Complex.exp c = a := Complex.exp_log ha
  let α : I → ℂ := fun t => Complex.exp (((t : ℝ) - 1 : ℂ) * c)
  let β : I → ℂ := fun t => Complex.exp ((1 - (t : ℝ) : ℂ) * c)
  have hαβ : ∀ t : I, α t * β t = 1 := fun t => by
    simp only [α, β, ← Complex.exp_add]
    have hzero : (((t : ℝ) - 1 : ℂ) * c) + ((1 - (t : ℝ) : ℂ) * c) = 0 := by ring
    rw [hzero, Complex.exp_zero]
  have hβα : ∀ t : I, β t * α t = 1 := fun t => by rw [mul_comm, hαβ]
  let F : I × ℂ → ℂ := fun p => α p.1 * (p.2 * dslope h 0 (((p.1 : ℝ) : ℂ) * p.2))
  let G : I × ℂ → ℂ := fun p =>
    (β p.1 * p.2) * dslope h.symm 0 (((p.1 : ℝ) : ℂ) * (β p.1 * p.2))
  have hα_cont : Continuous α := by
    refine Complex.continuous_exp.comp ?_
    exact ((Complex.continuous_ofReal.comp continuous_subtype_val).sub continuous_const).mul
      continuous_const
  have hβ_cont : Continuous β := by
    refine Complex.continuous_exp.comp ?_
    exact (continuous_const.sub (Complex.continuous_ofReal.comp continuous_subtype_val)).mul
      continuous_const
  have hF_cont : Continuous F := by
    refine (hα_cont.comp continuous_fst).mul (continuous_snd.mul ?_)
    exact hdslope_h.comp
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
        continuous_snd)
  have hG_cont : Continuous G := by
    have hbw : Continuous (fun p : I × ℂ => β p.1 * p.2) :=
      (hβ_cont.comp continuous_fst).mul continuous_snd
    refine hbw.mul ?_
    exact hdslope_hs.comp
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul hbw)
  have hF_scale : ∀ (t : I) (z : ℂ),
      ((t : ℝ) : ℂ) * (z * dslope h 0 (((t : ℝ) : ℂ) * z)) = h (((t : ℝ) : ℂ) * z) := by
    intro t z
    have hsub := sub_smul_dslope h 0 (((t : ℝ) : ℂ) * z)
    simp only [sub_zero, smul_eq_mul, hh0] at hsub
    rw [← mul_assoc]
    exact hsub
  have hG_scale : ∀ (t : I) (w : ℂ),
      ((t : ℝ) : ℂ) * (w * dslope h.symm 0 (((t : ℝ) : ℂ) * w)) =
        h.symm (((t : ℝ) : ℂ) * w) := by
    intro t w
    have hhs0 : h.symm 0 = 0 := h.symm_apply_eq.mpr hh0.symm
    have hsub := sub_smul_dslope h.symm 0 (((t : ℝ) : ℂ) * w)
    simp only [sub_zero, smul_eq_mul, hhs0] at hsub
    rw [← mul_assoc]
    exact hsub
  have hGF : ∀ t z, G (t, F (t, z)) = z := by
    intro t z
    have hcancel : β t * F (t, z) = z * dslope h 0 (((t : ℝ) : ℂ) * z) := by
      simp only [F, ← mul_assoc, hβα, one_mul]
    simp only [G, hcancel]
    by_cases ht : (t : ℝ) = 0
    · simp only [ht, Complex.ofReal_zero, zero_mul, dslope_same, hderiv_symm0]
      change (z * a) * a⁻¹ = z
      rw [mul_assoc, mul_inv_cancel₀ ha, mul_one]
    · have htC : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
      apply mul_left_cancel₀ htC
      rw [hG_scale, hF_scale, h.symm_apply_apply]
  have hFG : ∀ t w, F (t, G (t, w)) = w := by
    intro t w
    by_cases ht : (t : ℝ) = 0
    · simp only [F, G, ht, Complex.ofReal_zero, zero_mul, dslope_same, hderiv_symm0]
      change α t * (((β t * w) * a⁻¹) * a) = w
      rw [mul_assoc (β t * w), inv_mul_cancel₀ ha, mul_one, ← mul_assoc, hαβ, one_mul]
    · have htC : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
      have hmid : G (t, w) * dslope h 0 (((t : ℝ) : ℂ) * G (t, w)) = β t * w := by
        apply mul_left_cancel₀ htC
        have hGt : ((t : ℝ) : ℂ) * G (t, w) = h.symm (((t : ℝ) : ℂ) * (β t * w)) :=
          hG_scale t (β t * w)
        rw [hF_scale, hGt, h.apply_symm_apply]
      dsimp only [F]
      rw [hmid, ← mul_assoc, hαβ, one_mul]
  let Φ : TauCeti.AmbientIsotopy ℂ :=
    { toFun := F
      continuous_toFun := hF_cont
      map_zero_left' := fun z => by
        simp only [F, α, Set.Icc.coe_zero, Complex.ofReal_zero, zero_sub, neg_one_mul, zero_mul,
          dslope_same, Complex.exp_neg, hexp_c]
        change a⁻¹ * (z * a) = z
        rw [mul_comm z a, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      isHomeomorph_total' := by
        let H : I × ℂ ≃ₜ I × ℂ :=
          { toFun := fun p => (p.1, F p)
            invFun := fun p => (p.1, G p)
            left_inv := fun ⟨t, z⟩ => Prod.ext rfl (hGF t z)
            right_inv := fun ⟨t, w⟩ => Prod.ext rfl (hFG t w)
            continuous_toFun := continuous_fst.prodMk hF_cont
            continuous_invFun := continuous_fst.prodMk hG_cont }
        exact H.isHomeomorph }
  refine ⟨Φ, ?_, ?_⟩
  · ext z
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    change α 1 * (z * dslope h 0 (((1 : I) : ℝ) * z)) = h z
    have hα1 : α 1 = 1 := by simp [α]
    rw [hα1, one_mul, Set.Icc.coe_one, Complex.ofReal_one, one_mul]
    have hsub := sub_smul_dslope h 0 z
    simpa [hh0] using hsub
  · intro t
    change α t * (0 * dslope h 0 (((t : ℝ) : ℂ) * 0)) = 0
    simp

/-! ### 3. Kneser's Theorem for `ℂ` Fixing `0` -/

private noncomputable def complexConjHomeomorph : ℂ ≃ₜ ℂ :=
  Complex.conjCLE.toHomeomorph

private lemma complexConjHomeomorph_apply (z : ℂ) :
    complexConjHomeomorph z = starRingEnd ℂ z := rfl

private lemma complexConjHomeomorph_zero : complexConjHomeomorph 0 = 0 :=
  map_zero (starRingEnd ℂ)

private lemma complexConjHomeomorph_symm : complexConjHomeomorph.symm = complexConjHomeomorph := by
  ext z
  apply complexConjHomeomorph.injective
  rw [complexConjHomeomorph.apply_symm_apply]
  exact (Complex.conj_conj z).symm

private lemma complexConjHomeomorph_image_sphere :
    complexConjHomeomorph '' sphere (0 : ℂ) 1 = sphere (0 : ℂ) 1 := by
  ext z
  simp only [Set.mem_image, mem_sphere_zero_iff_norm, complexConjHomeomorph_apply]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa [Complex.norm_conj] using hw
  · intro hz
    exact ⟨starRingEnd ℂ z, by simpa [Complex.norm_conj] using hz, Complex.conj_conj z⟩

private lemma exists_ambientIsotopy_complex_fixing_zero_of_orient (f : ℂ ≃ₜ ℂ)
    (hf0 : f 0 = 0) (g : ℂ → ℂ) (hgc : ContinuousOn g (closedBall 0 1))
    (hgd : DifferentiableOn ℂ g (ball 0 1))
    (hg0 : g 0 = 0) (e : closedBall (0 : ℂ) 1 ≃ₜ TauCeti.filledHull (f '' sphere (0 : ℂ) 1))
    (he : ∀ z : closedBall (0 : ℂ) 1, (e z : ℂ) = g z)
    (bdr : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1)
    (hbdr : ∀ u : sphere (0 : ℂ) 1, (bdr u : ℂ) = f.symm (g u))
    (horient : circleOrientationHom
      ((Circle.homeomorphSphere.trans bdr).trans Circle.homeomorphSphere.symm) = 1) :
    ∃ Φ : TauCeti.AmbientIsotopy ℂ, Φ.finalHomeomorph = f ∧
      ∀ t : I, Φ.toContinuousMap (t, 0) = 0 := by
  have hB_eq : TauCeti.filledHull (f '' sphere (0 : ℂ) 1) = f '' closedBall 0 1 :=
    filledHull_image_sphere_eq_image_closedBall f
  have hgbij_cb : BijOn g (closedBall 0 1) (f '' closedBall 0 1) := by
    refine ⟨fun z hz => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
    · rw [← hB_eq, ← he ⟨z, hz⟩]
      exact (e ⟨z, hz⟩).2
    · exact congrArg Subtype.val
        (e.injective (Subtype.ext ((he ⟨x, hx⟩).trans (hxy.trans (he ⟨y, hy⟩).symm))))
    · refine ⟨(e.symm ⟨y, hB_eq.symm ▸ hy⟩).1, (e.symm ⟨y, hB_eq.symm ▸ hy⟩).2, ?_⟩
      rw [← he, e.apply_symm_apply]
  have hfσ_bij :
      BijOn (f ∘ bdr.sphereCone) (closedBall (0 : ℂ) 1)ᶜ (f '' closedBall 0 1)ᶜ := by
    have hcone_cb : bdr.sphereCone '' closedBall (0 : ℂ) 1 = closedBall (0 : ℂ) 1 :=
      (bdr.bijOn_sphereCone_closedBall 1).image_eq
    have hcone_compl :
        BijOn bdr.sphereCone (closedBall (0 : ℂ) 1)ᶜ (closedBall (0 : ℂ) 1)ᶜ := by
      refine ⟨fun z hz hmem => hz ?_, bdr.sphereCone.injective.injOn, fun w hw => ?_⟩
      · have hmem' : bdr.sphereCone z ∈ bdr.sphereCone '' closedBall (0 : ℂ) 1 :=
          hcone_cb.symm ▸ hmem
        rcases hmem' with ⟨u, hu, hEq⟩
        exact bdr.sphereCone.injective hEq ▸ hu
      · refine ⟨bdr.sphereCone.symm w, fun hmem => hw ?_, bdr.sphereCone.apply_symm_apply w⟩
        rw [← hcone_cb]
        exact ⟨bdr.sphereCone.symm w, hmem, bdr.sphereCone.apply_symm_apply w⟩
    have hf_compl : BijOn f (closedBall (0 : ℂ) 1)ᶜ (f '' closedBall 0 1)ᶜ := by
      refine ⟨fun z hz ⟨w, hw, hEq⟩ => hz (f.injective hEq ▸ hw), f.injective.injOn,
        fun y hy => ?_⟩
      exact ⟨f.symm y, fun hmem => hy ⟨f.symm y, hmem, f.apply_symm_apply y⟩,
        f.apply_symm_apply y⟩
    exact hf_compl.comp hcone_compl
  have hagree : EqOn g (f ∘ bdr.sphereCone) (sphere (0 : ℂ) 1) := by
    intro u hu
    change g u = f (bdr.sphereCone u)
    have h1 : bdr.sphereCone u = (bdr ⟨u, hu⟩ : ℂ) := bdr.sphereCone_apply_coe ⟨u, hu⟩
    rw [h1, hbdr ⟨u, hu⟩, f.apply_symm_apply]
  have hf_cob : Tendsto f (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    rw [Metric.cobounded_eq_cocompact]
    have h : Tendsto f (Filter.comap f (cocompact ℂ)) (cocompact ℂ) := Filter.tendsto_comap
    rwa [f.comap_cocompact] at h
  have hfσ_cob :
      Tendsto (f ∘ bdr.sphereCone) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) :=
    hf_cob.comp bdr.tendsto_sphereCone_cobounded
  obtain ⟨h, hhg, hhσ⟩ := TauCeti.exists_homeomorph_of_bijOn_closedBall_compl hgc hgbij_cb
    (f.continuous.comp bdr.sphereCone.continuous).continuousOn hfσ_bij hagree hfσ_cob
  have hh0 : h 0 = 0 := by
    rw [hhg (mem_closedBall_self zero_le_one), hg0]
  have hhholo : DifferentiableOn ℂ h (ball (0 : ℂ) 1) :=
    hgd.congr (fun z hz => hhg (ball_subset_closedBall hz))
  obtain ⟨Φh, hΦh_fin, hΦh_zero⟩ := exists_linearization_ambientIsotopy h hh0 hhholo
  let k : ℂ ≃ₜ ℂ := h.trans (bdr.sphereCone.trans f).symm
  have hk0 : k 0 = 0 := by
    change bdr.sphereCone.symm (f.symm (h 0)) = 0
    rw [hh0, show f.symm 0 = 0 from f.symm_apply_eq.mpr hf0.symm,
      Homeomorph.sphereCone_symm, Homeomorph.sphereCone_apply_zero]
  have hkext : ∀ z : ℂ, 1 ≤ ‖z‖ → k z = z := by
    intro z hz
    change bdr.sphereCone.symm (f.symm (h z)) = z
    have hhz : h z = f (bdr.sphereCone z) := by
      rcases eq_or_lt_of_le hz with hEq | hlt
      · have hzs : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr hEq.symm
        rw [hhg (sphere_subset_closedBall hzs), hagree hzs]
        rfl
      · exact hhσ (by simpa [mem_closedBall_zero_iff] using hlt)
    rw [hhz, f.symm_apply_apply, bdr.sphereCone.symm_apply_apply]
  obtain ⟨Φk, hΦk_fin, hΦk_zero⟩ := exists_alexanderIsotopy_fixing_zero k hk0 hkext
  let τ : Circle ≃ₜ Circle :=
    (Circle.homeomorphSphere.trans bdr).trans Circle.homeomorphSphere.symm
  obtain ⟨Ψτ, hΨτ_fin⟩ :=
    exists_ambientIsotopy_circle_of_circleOrientationHom_eq_one τ horient
  let Φb : TauCeti.AmbientIsotopy ℂ := coneAmbientIsotopy Ψτ
  have hΦb_fin : Φb.finalHomeomorph = bdr.sphereCone := by
    rw [coneAmbientIsotopy_finalHomeomorph, hΨτ_fin]
    congr 1
    ext u
    simp [τ]
  have hΦb_zero : ∀ t : I, Φb.toContinuousMap (t, 0) = 0 := coneAmbientIsotopy_fixes_zero Ψτ
  have hΦk_symm_zero : ∀ t : I, Φk.symm.toContinuousMap (t, 0) = 0 := fun t => by
    have h1 := Φk.symm_apply_apply_slice t 0
    rwa [hΦk_zero t] at h1
  have hΦb_symm_zero : ∀ t : I, Φb.symm.toContinuousMap (t, 0) = 0 := fun t => by
    have h1 := Φb.symm_apply_apply_slice t 0
    rwa [hΦb_zero t] at h1
  refine ⟨(Φb.symm.trans Φk.symm).trans Φh, ?_, ?_⟩
  · rw [TauCeti.AmbientIsotopy.finalHomeomorph_trans, TauCeti.AmbientIsotopy.finalHomeomorph_trans,
      TauCeti.AmbientIsotopy.finalHomeomorph_symm, TauCeti.AmbientIsotopy.finalHomeomorph_symm,
      hΦb_fin, hΦk_fin, hΦh_fin]
    ext z
    change h (k.symm (bdr.sphereCone.symm z)) = f z
    change h (h.symm (f (bdr.sphereCone (bdr.sphereCone.symm z)))) = f z
    rw [bdr.sphereCone.apply_symm_apply, h.apply_symm_apply]
  · intro t
    simp only [TauCeti.AmbientIsotopy.trans_apply, hΦb_symm_zero, hΦk_symm_zero, hΦh_zero]

/-- **Kneser's theorem for `ℂ` fixing `0`**: every self-homeomorphism `f : ℂ ≃ₜ ℂ` with
`f 0 = 0` is ambiently isotopic fixing `0` either to the identity or to complex conjugation. -/
theorem exists_ambientIsotopy_complex_fixing_zero (f : ℂ ≃ₜ ℂ) (hf0 : f 0 = 0) :
    (∃ Φ : TauCeti.AmbientIsotopy ℂ, Φ.finalHomeomorph = f ∧
      ∀ t : I, Φ.toContinuousMap (t, 0) = 0) ∨
    (∃ Φ : TauCeti.AmbientIsotopy ℂ,
      Φ.finalHomeomorph = Complex.conjCLE.toHomeomorph.trans f ∧
      ∀ t : I, Φ.toContinuousMap (t, 0) = 0) := by
  have hC : TauCeti.IsJordanCurve (f '' sphere (0 : ℂ) 1) :=
    (TauCeti.isJordanCurve_sphere (0 : ℂ) one_pos).image_homeomorph f
  have h0in :
      (0 : ℂ) ∈ TauCeti.filledHull (f '' sphere (0 : ℂ) 1) \ (f '' sphere (0 : ℂ) 1) := by
    rw [filledHull_image_sphere_sdiff]
    exact ⟨0, by simp, hf0⟩
  obtain ⟨g, hgc, hgd, -, hgbij_sphere, hg0, e, he⟩ :=
    hC.exists_homeomorph_closedBall_filledHull h0in
  have hmap_sp : ∀ u : sphere (0 : ℂ) 1, f.symm (g u) ∈ sphere (0 : ℂ) 1 := fun u => by
    rcases hgbij_sphere.mapsTo u.2 with ⟨w, hw, hEq⟩
    rw [← hEq, f.symm_apply_apply]
    exact hw
  let bdrFun : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1 := fun u => ⟨f.symm (g u), hmap_sp u⟩
  have hbdr_cont : Continuous bdrFun := by
    refine Continuous.subtype_mk ?_ _
    exact f.symm.continuous.comp
      ((hgc.mono sphere_subset_closedBall).comp_continuous continuous_subtype_val (fun u => u.2))
  have hbdr_bij : Function.Bijective bdrFun := by
    constructor
    · intro u v hEq
      have h1 : f.symm (g u) = f.symm (g v) := congrArg Subtype.val hEq
      exact Subtype.ext (hgbij_sphere.injOn u.2 v.2 (f.symm.injective h1))
    · intro v
      rcases hgbij_sphere.surjOn ⟨v.1, v.2, rfl⟩ with ⟨u, hu, hEq⟩
      refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
      change f.symm (g u) = v.1
      rw [hEq, f.symm_apply_apply]
  let bdr : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 :=
    hbdr_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective bdrFun hbdr_bij)
  have hbdr : ∀ u : sphere (0 : ℂ) 1, (bdr u : ℂ) = f.symm (g u) := fun _ => rfl
  let τ : Circle ≃ₜ Circle :=
    (Circle.homeomorphSphere.trans bdr).trans Circle.homeomorphSphere.symm
  rcases Int.units_eq_one_or (circleOrientationHom τ) with horient | horient
  · left
    exact exists_ambientIsotopy_complex_fixing_zero_of_orient f hf0 g hgc hgd hg0 e he bdr hbdr
      horient
  · right
    let f₁ : ℂ ≃ₜ ℂ := complexConjHomeomorph.trans f
    have hf₁0 : f₁ 0 = 0 := by simp [f₁, complexConjHomeomorph_zero, hf0]
    have hsp_eq : f₁ '' sphere (0 : ℂ) 1 = f '' sphere (0 : ℂ) 1 := by
      change (f ∘ complexConjHomeomorph) '' sphere (0 : ℂ) 1 = f '' sphere (0 : ℂ) 1
      rw [Set.image_comp, complexConjHomeomorph_image_sphere]
    let conjSp : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 :=
      (Circle.homeomorphSphere.symm.trans Circle.conjHomeomorph).trans Circle.homeomorphSphere
    have hconjSp : ∀ u : sphere (0 : ℂ) 1,
        (conjSp u : ℂ) = starRingEnd ℂ (u : ℂ) := fun u => by
      change (Circle.homeomorphSphere
        (Circle.conjHomeomorph (Circle.homeomorphSphere.symm u)) : ℂ) = starRingEnd ℂ (u : ℂ)
      rw [Circle.coe_homeomorphSphere_apply, Circle.coe_conjHomeomorph_apply,
        Circle.coe_homeomorphSphere_symm_apply]
    let bdr₁ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 := bdr.trans conjSp
    have hbdr₁ : ∀ u : sphere (0 : ℂ) 1, (bdr₁ u : ℂ) = f₁.symm (g u) := fun u => by
      change (conjSp (bdr u) : ℂ) = complexConjHomeomorph.symm (f.symm (g u))
      rw [hconjSp, hbdr u, complexConjHomeomorph_symm, complexConjHomeomorph_apply]
    have horient₁ : circleOrientationHom
        ((Circle.homeomorphSphere.trans bdr₁).trans Circle.homeomorphSphere.symm) = 1 := by
      have hτ₁ : ((Circle.homeomorphSphere.trans bdr₁).trans Circle.homeomorphSphere.symm) =
          Circle.conjHomeomorph * τ := by
        ext u
        simp [bdr₁, conjSp, τ, Homeomorph.mul_apply]
      rw [hτ₁, map_mul, circleOrientationHom_conjHomeomorph, horient]
      norm_num
    exact exists_ambientIsotopy_complex_fixing_zero_of_orient f₁ hf₁0 g hgc hgd hg0
      (e.trans (Homeomorph.setCongr (congrArg TauCeti.filledHull hsp_eq.symm)))
      (fun z => he z) bdr₁ hbdr₁ horient₁

/-! ### 4. Finiteness of `MappingClassGroup` for `(0, 0, 1)`, `(0, 0, 0)`, and `(0, 0, 2)` -/

private noncomputable def conjAmbientIsotopy {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (Φ : TauCeti.AmbientIsotopy X) : TauCeti.AmbientIsotopy Y where
  toFun p := e (Φ.toContinuousMap (p.1, e.symm p.2))
  continuous_toFun := e.continuous.comp
    (Φ.continuous.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  map_zero_left' y := by simp
  isHomeomorph_total' := by
    let H : I × Y ≃ₜ I × Y :=
      ((Homeomorph.refl I).prodCongr e.symm).trans
        (Φ.totalHomeomorph.trans ((Homeomorph.refl I).prodCongr e))
    have hEq : (fun p : I × Y => (p.1, e (Φ.toContinuousMap (p.1, e.symm p.2)))) = H := by
      funext ⟨t, y⟩
      simp [H]
    exact hEq ▸ H.isHomeomorph

private lemma conjAmbientIsotopy_finalHomeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (Φ : TauCeti.AmbientIsotopy X) :
    (conjAmbientIsotopy e Φ).finalHomeomorph = (e.symm.trans Φ.finalHomeomorph).trans e := by
  ext y
  rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
  change e (Φ.toContinuousMap (1, e.symm y)) = e (Φ.finalHomeomorph (e.symm y))
  rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]

private noncomputable def translationIsotopy (c : ℂ) : TauCeti.AmbientIsotopy ℂ where
  toFun p := p.2 + (p.1 : ℝ) • c
  continuous_toFun :=
    continuous_snd.add ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  map_zero_left' z := by simp
  isHomeomorph_total' := by
    let H : I × ℂ ≃ₜ I × ℂ :=
      { toFun := fun p => (p.1, p.2 + (p.1 : ℝ) • c)
        invFun := fun p => (p.1, p.2 - (p.1 : ℝ) • c)
        left_inv := fun ⟨t, z⟩ => Prod.ext rfl (add_sub_cancel_right _ _)
        right_inv := fun ⟨t, z⟩ => Prod.ext rfl (sub_add_cancel _ _)
        continuous_toFun := continuous_fst.prodMk
          (continuous_snd.add
            ((continuous_subtype_val.comp continuous_fst).smul continuous_const))
        continuous_invFun := continuous_fst.prodMk
          (continuous_snd.sub
            ((continuous_subtype_val.comp continuous_fst).smul continuous_const)) }
    exact H.isHomeomorph

private lemma translationIsotopy_finalHomeomorph (c : ℂ) :
    (translationIsotopy c).finalHomeomorph = Homeomorph.addRight c := by
  ext z
  rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
  change z + ((1 : I) : ℝ) • c = z + c
  simp

private lemma finite_mappingClassGroup_complex : Finite (MappingClassGroup ℂ) := by
  refine Finite.of_surjective
    (fun b : Bool => if b then (1 : MappingClassGroup ℂ) else
      MappingClassGroup.mk complexConjHomeomorph) ?_
  intro x
  obtain ⟨f, rfl⟩ := MappingClassGroup.mk_surjective ℂ x
  let f₀ : ℂ ≃ₜ ℂ := f.trans (Homeomorph.addRight (-f 0))
  have hf₀ : f₀ 0 = 0 := by simp [f₀]
  have hadd_one : MappingClassGroup.mk (Homeomorph.addRight (-f 0)) = 1 :=
    MappingClassGroup.mk_eq_one_iff.mpr
      ⟨translationIsotopy (-f 0), translationIsotopy_finalHomeomorph (-f 0)⟩
  have hmk_eq : MappingClassGroup.mk f₀ = MappingClassGroup.mk f := by
    have hmul : f₀ = Homeomorph.addRight (-f 0) * f := by
      ext z
      rfl
    rw [hmul, map_mul, hadd_one, one_mul]
  rcases exists_ambientIsotopy_complex_fixing_zero f₀ hf₀ with
    ⟨Φ, hΦ, -⟩ | ⟨Φ, hΦ, -⟩
  · refine ⟨true, ?_⟩
    simp only [↓reduceIte, ← hmk_eq]
    exact (MappingClassGroup.mk_eq_one_iff.mpr ⟨Φ, hΦ⟩).symm
  · refine ⟨false, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hmul : Complex.conjCLE.toHomeomorph.trans f₀ = f₀ * complexConjHomeomorph := rfl
    have h1 : MappingClassGroup.mk (f₀ * complexConjHomeomorph) = 1 :=
      MappingClassGroup.mk_eq_one_iff.mpr ⟨Φ, hmul ▸ hΦ⟩
    rw [map_mul, hmk_eq] at h1
    have hsq : complexConjHomeomorph * complexConjHomeomorph = 1 := by
      ext z
      exact Complex.conj_conj z
    have hmk_sq : MappingClassGroup.mk complexConjHomeomorph *
        MappingClassGroup.mk complexConjHomeomorph = 1 := by
      rw [← map_mul, hsq, map_one]
    calc MappingClassGroup.mk complexConjHomeomorph
        = (MappingClassGroup.mk f * MappingClassGroup.mk complexConjHomeomorph) *
            MappingClassGroup.mk complexConjHomeomorph := by rw [h1, one_mul]
      _ = MappingClassGroup.mk f := by rw [mul_assoc, hmk_sq, mul_one]

private noncomputable def complexHomeomorphComplInfty :
    ℂ ≃ₜ ↥(({OnePoint.infty}ᶜ : Set (OnePoint ℂ))) :=
  let eImg := OnePoint.isOpenEmbedding_coe.homeomorphImage _root_.Set.univ
  have hrange : ((fun z : ℂ => (z : OnePoint ℂ)) '' _root_.Set.univ : Set (OnePoint ℂ)) =
      ({OnePoint.infty}ᶜ : Set (OnePoint ℂ)) := by
    ext x
    induction x using OnePoint.rec with
    | infty => simp
    | coe z => simp
  { toFun := fun z => ⟨(z : OnePoint ℂ), OnePoint.coe_ne_infty z⟩
    invFun := fun x => (eImg.symm ⟨x.1, hrange.symm ▸ x.2⟩).1
    left_inv := fun z => by
      have hEq := eImg.apply_symm_apply ⟨(z : OnePoint ℂ), ⟨z, trivial, rfl⟩⟩
      exact OnePoint.coe_eq_coe.mp (congrArg Subtype.val hEq)
    right_inv := fun x => Subtype.ext (by
      have hEq := eImg.apply_symm_apply ⟨x.1, hrange.symm ▸ x.2⟩
      exact congrArg (fun u : ↥(((fun z : ℂ => (z : OnePoint ℂ)) '' _root_.Set.univ)) =>
        (u : OnePoint ℂ)) hEq)
    continuous_toFun := OnePoint.continuous_coe.subtype_mk _
    continuous_invFun := continuous_subtype_val.comp
      (eImg.symm.continuous.comp (continuous_induced_rng.mpr continuous_subtype_val)) }

private lemma complexHomeomorphComplInfty_apply (z : ℂ) :
    (complexHomeomorphComplInfty z : OnePoint ℂ) = (z : OnePoint ℂ) := rfl

private lemma complexHomeomorphComplInfty_symm_coe (z : ℂ) :
    complexHomeomorphComplInfty.symm ⟨(z : OnePoint ℂ), OnePoint.coe_ne_infty z⟩ = z := by
  apply complexHomeomorphComplInfty.injective
  rw [complexHomeomorphComplInfty.apply_symm_apply]
  rfl

private noncomputable def inversionGL : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero !![(0 : ℂ), 1; 1, 0] (by simp [det_fin_two_of])

private lemma inversionGL_mul_self : inversionGL * inversionGL = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [inversionGL, Matrix.mul_apply, Fin.sum_univ_two]

private lemma inversionGL_smul_zero :
    inversionGL • ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty := by
  rw [OnePoint.smul_some_eq_infty_iff]
  simp [inversionGL]

private lemma inversionGL_smul_one :
    inversionGL • ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite]
  simp [inversionGL]

private lemma inversionGL_smul_infty :
    inversionGL • (OnePoint.infty : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_infty_eq_ite]
  simp [inversionGL]

private noncomputable def onePointTranslationIsotopy (c : ℂ) :
    TauCeti.AmbientIsotopy (OnePoint ℂ) :=
  punctureExtendIsotopy TopologicalSpace.hasPuncturedConnectedBasis_onePointComplex
    (Set.finite_singleton OnePoint.infty)
    (conjAmbientIsotopy complexHomeomorphComplInfty (translationIsotopy c))

private lemma onePointTranslationIsotopy_final_coe (c z : ℂ) :
    (onePointTranslationIsotopy c).finalHomeomorph (z : OnePoint ℂ) =
      ((z + c : ℂ) : OnePoint ℂ) := by
  rw [onePointTranslationIsotopy, punctureExtendIsotopy_finalHomeomorph]
  have h1 := punctureExtend_coe TopologicalSpace.hasPuncturedConnectedBasis_onePointComplex
    (Set.finite_singleton OnePoint.infty)
    (conjAmbientIsotopy complexHomeomorphComplInfty (translationIsotopy c)).finalHomeomorph
    ⟨(z : OnePoint ℂ), OnePoint.coe_ne_infty z⟩
  rw [h1, conjAmbientIsotopy_finalHomeomorph, translationIsotopy_finalHomeomorph]
  change (complexHomeomorphComplInfty
    ((Homeomorph.addRight c)
      (complexHomeomorphComplInfty.symm ⟨(z : OnePoint ℂ), OnePoint.coe_ne_infty z⟩)) :
      OnePoint ℂ) = ((z + c : ℂ) : OnePoint ℂ)
  rw [complexHomeomorphComplInfty_symm_coe, complexHomeomorphComplInfty_apply]
  rfl

private lemma exists_ambientIsotopy_onePoint_move_to_infty (p : OnePoint ℂ) :
    ∃ Φ : TauCeti.AmbientIsotopy (OnePoint ℂ), Φ.finalHomeomorph p = OnePoint.infty := by
  induction p using OnePoint.rec with
  | infty =>
    exact ⟨TauCeti.AmbientIsotopy.refl (OnePoint ℂ), by simp⟩
  | coe w =>
    let Φ₁ : TauCeti.AmbientIsotopy (OnePoint ℂ) := onePointTranslationIsotopy (1 - w)
    let J : OnePoint ℂ ≃ₜ OnePoint ℂ := Homeomorph.smul inversionGL
    let Φ₂ : TauCeti.AmbientIsotopy (OnePoint ℂ) :=
      conjAmbientIsotopy J (onePointTranslationIsotopy (-1))
    refine ⟨Φ₁.trans Φ₂, ?_⟩
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_trans, Homeomorph.trans_apply,
      onePointTranslationIsotopy_final_coe, add_sub_cancel]
    rw [conjAmbientIsotopy_finalHomeomorph]
    change inversionGL • (onePointTranslationIsotopy (-1)).finalHomeomorph
      (inversionGL⁻¹ • ((1 : ℂ) : OnePoint ℂ)) = OnePoint.infty
    have hinv : inversionGL⁻¹ = inversionGL := by
      rw [inv_eq_iff_mul_eq_one, inversionGL_mul_self]
    rw [hinv, inversionGL_smul_one, onePointTranslationIsotopy_final_coe, add_neg_cancel,
      inversionGL_smul_zero]

private lemma finite_mappingClassGroup_onePointComplex_aux :
    Finite (MappingClassGroup (OnePoint ℂ)) := by
  have hB := TopologicalSpace.hasPuncturedConnectedBasis_onePointComplex
  have hS : ({OnePoint.infty} : Set (OnePoint ℂ)).Finite := Set.finite_singleton OnePoint.infty
  have hfin_compl : Finite (MappingClassGroup ↥(({OnePoint.infty}ᶜ : Set (OnePoint ℂ)))) :=
    @Finite.of_equiv _ _ finite_mappingClassGroup_complex
      (MappingClassGroup.congr complexHomeomorphComplInfty).toEquiv
  refine @Finite.of_surjective _ _ hfin_compl (MappingClassGroup.punctureExtendHom hB hS) ?_
  intro x
  obtain ⟨F, rfl⟩ := MappingClassGroup.mk_surjective (OnePoint ℂ) x
  obtain ⟨Φ, hΦ⟩ := exists_ambientIsotopy_onePoint_move_to_infty (F OnePoint.infty)
  let F₁ : OnePoint ℂ ≃ₜ OnePoint ℂ := F.trans Φ.finalHomeomorph
  have hF₁_inf : F₁ OnePoint.infty = OnePoint.infty := hΦ
  have hF₁_eq : MappingClassGroup.mk F₁ = MappingClassGroup.mk F := by
    have hmul : F₁ = Φ.finalHomeomorph * F := rfl
    have hmk : MappingClassGroup.mk Φ.finalHomeomorph = 1 :=
      MappingClassGroup.mk_eq_one_iff.mpr ⟨Φ, rfl⟩
    rw [hmul, map_mul, hmk, one_mul]
  let f : ↥(({OnePoint.infty}ᶜ : Set (OnePoint ℂ))) ≃ₜ
      ↥(({OnePoint.infty}ᶜ : Set (OnePoint ℂ))) :=
    { toFun := fun y => ⟨F₁ y.1, fun h => y.2 (F₁.injective (h.trans hF₁_inf.symm))⟩
      invFun := fun y =>
        ⟨F₁.symm y.1, fun h => y.2 (by
          have hEq : F₁ (F₁.symm y.1) = F₁ OnePoint.infty := congrArg F₁ h
          rwa [F₁.apply_symm_apply, hF₁_inf] at hEq)⟩
      left_inv := fun y => Subtype.ext (F₁.symm_apply_apply y.1)
      right_inv := fun y => Subtype.ext (F₁.apply_symm_apply y.1)
      continuous_toFun := continuous_induced_rng.mpr (F₁.continuous.comp continuous_subtype_val)
      continuous_invFun :=
        continuous_induced_rng.mpr (F₁.symm.continuous.comp continuous_subtype_val) }
  refine ⟨MappingClassGroup.mk f, ?_⟩
  rw [MappingClassGroup.punctureExtendHom_mk, ← hF₁_eq]
  congr 1
  exact Homeomorph.ext fun y =>
    (congrFun (punctureExtend_eq_of_continuous hB hS f F₁.continuous (fun _ => rfl)) y).symm

private lemma finite_mappingClassGroup_complex_compl_zero_pure :
    Finite (MappingClassGroup.pureSubgroup
      TopologicalSpace.hasPuncturedConnectedBasis_onePointComplex
      (by simp : ({((0 : ℂ) : OnePoint ℂ), OnePoint.infty} : Set (OnePoint ℂ)).Finite)) := by
  set S₂ : Set (OnePoint ℂ) := {((0 : ℂ) : OnePoint ℂ), OnePoint.infty}
  have hB := TopologicalSpace.hasPuncturedConnectedBasis_onePointComplex
  have hS₂ : S₂.Finite := by simp [S₂]
  let e₂ : ↥(S₂ᶜ : Set (OnePoint ℂ)) ≃ₜ ↥(({(0 : ℂ)}ᶜ : Set ℂ)) :=
    { toFun := fun x =>
        ⟨complexHomeomorphComplInfty.symm ⟨x.1, fun h => x.2 (Or.inr h)⟩, by
          intro h0
          apply x.2
          left
          have h1 := congrArg
            (fun u : ↥(({OnePoint.infty}ᶜ : Set (OnePoint ℂ))) => (u : OnePoint ℂ))
            (complexHomeomorphComplInfty.apply_symm_apply ⟨x.1, fun h => x.2 (Or.inr h)⟩)
          rw [h0] at h1
          exact h1.symm⟩
      invFun := fun z =>
        ⟨(z.1 : OnePoint ℂ), by
          rintro (h0 | hinf)
          · exact z.2 (OnePoint.coe_eq_coe.mp h0)
          · exact OnePoint.coe_ne_infty z.1 hinf⟩
      left_inv := fun x => Subtype.ext (by
        have h1 := congrArg
          (fun u : ↥(({OnePoint.infty}ᶜ : Set (OnePoint ℂ))) => (u : OnePoint ℂ))
          (complexHomeomorphComplInfty.apply_symm_apply ⟨x.1, fun h => x.2 (Or.inr h)⟩)
        exact h1)
      right_inv := fun z => Subtype.ext (complexHomeomorphComplInfty_symm_coe z.1)
      continuous_toFun := continuous_induced_rng.mpr
        (complexHomeomorphComplInfty.symm.continuous.comp
          (continuous_induced_rng.mpr continuous_subtype_val))
      continuous_invFun := continuous_induced_rng.mpr
        (OnePoint.continuous_coe.comp continuous_subtype_val) }
  let conjComplZero : ↥(({(0 : ℂ)}ᶜ : Set ℂ)) ≃ₜ ↥(({(0 : ℂ)}ᶜ : Set ℂ)) :=
    { toFun := fun z => ⟨starRingEnd ℂ z.1, fun h => z.2 (by simpa using h)⟩
      invFun := fun z => ⟨starRingEnd ℂ z.1, fun h => z.2 (by simpa using h)⟩
      left_inv := fun z => Subtype.ext (Complex.conj_conj z.1)
      right_inv := fun z => Subtype.ext (Complex.conj_conj z.1)
      continuous_toFun :=
        continuous_induced_rng.mpr (Complex.conjCLE.continuous.comp continuous_subtype_val)
      continuous_invFun :=
        continuous_induced_rng.mpr (Complex.conjCLE.continuous.comp continuous_subtype_val) }
  let c₀ : MappingClassGroup ↥(S₂ᶜ : Set (OnePoint ℂ)) :=
    (MappingClassGroup.congr e₂).symm (MappingClassGroup.mk conjComplZero)
  have hsub : ∀ x ∈ MappingClassGroup.pureSubgroup hB hS₂, x = 1 ∨ x = c₀ := by
    intro x hx
    obtain ⟨f, rfl⟩ := MappingClassGroup.mk_surjective _ x
    have hF_fix : ∀ p ∈ S₂, punctureExtend hB hS₂ f p = p :=
      (MappingClassGroup.mem_pureSubgroup_mk hB hS₂ f).mp hx
    let F : OnePoint ℂ ≃ₜ OnePoint ℂ := punctureExtend hB hS₂ f
    have hF_inf : F OnePoint.infty = OnePoint.infty := hF_fix OnePoint.infty (Or.inr rfl)
    have hF_zero : F ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) :=
      hF_fix ((0 : ℂ) : OnePoint ℂ) (Or.inl rfl)
    let fComplInf : ↥(({OnePoint.infty}ᶜ : Set (OnePoint ℂ))) ≃ₜ
        ↥(({OnePoint.infty}ᶜ : Set (OnePoint ℂ))) :=
      { toFun := fun y => ⟨F y.1, fun h => y.2 (F.injective (h.trans hF_inf.symm))⟩
        invFun := fun y =>
          ⟨F.symm y.1, fun h => y.2 (by
            have hEq : F (F.symm y.1) = F OnePoint.infty := congrArg F h
            rwa [F.apply_symm_apply, hF_inf] at hEq)⟩
        left_inv := fun y => Subtype.ext (F.symm_apply_apply y.1)
        right_inv := fun y => Subtype.ext (F.apply_symm_apply y.1)
        continuous_toFun := continuous_induced_rng.mpr (F.continuous.comp continuous_subtype_val)
        continuous_invFun :=
          continuous_induced_rng.mpr (F.symm.continuous.comp continuous_subtype_val) }
    let fC : ℂ ≃ₜ ℂ := (complexHomeomorphComplInfty.trans fComplInf).trans
      complexHomeomorphComplInfty.symm
    have hfC_apply : ∀ z : ℂ, (fC z : OnePoint ℂ) = F (z : OnePoint ℂ) := fun z => by
      have h1 := congrArg
        (fun u : ↥(({OnePoint.infty}ᶜ : Set (OnePoint ℂ))) => (u : OnePoint ℂ))
        (complexHomeomorphComplInfty.apply_symm_apply
          (fComplInf (complexHomeomorphComplInfty z)))
      exact h1
    have hfC0 : fC 0 = 0 := OnePoint.coe_eq_coe.mp ((hfC_apply 0).trans hF_zero)
    have hfC_eq_congr : ∀ z : ↥(({(0 : ℂ)}ᶜ : Set ℂ)),
        (homeoCongr e₂ f z : ℂ) = fC z.1 := fun z => by
      apply OnePoint.coe_eq_coe.mp
      rw [hfC_apply]
      have h1 : ((homeoCongr e₂ f z : ↥(({(0 : ℂ)}ᶜ : Set ℂ))) : OnePoint ℂ) =
          (f (e₂.symm z) : OnePoint ℂ) := by
        rw [Homeomorph.homeoCongr_apply_apply]
        exact congrArg
          (fun u : ↥(({OnePoint.infty}ᶜ : Set (OnePoint ℂ))) => (u : OnePoint ℂ))
          (complexHomeomorphComplInfty.apply_symm_apply
            ⟨(f (e₂.symm z)).1, fun h => (f (e₂.symm z)).2 (Or.inr h)⟩)
      rw [h1, ← punctureExtend_coe hB hS₂ f (e₂.symm z)]
      rfl
    have hrestrict : ∀ (Φ : TauCeti.AmbientIsotopy ℂ)
        (_ : ∀ t, Φ.toContinuousMap (t, 0) = 0),
        ∀ (t : I) (z : ℂ), Φ.toContinuousMap (t, z) ∈ ({(0 : ℂ)}ᶜ : Set ℂ) ↔
          z ∈ ({(0 : ℂ)}ᶜ : Set ℂ) := fun Φ h0 t z => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      constructor
      · intro hne hz
        exact hne (hz ▸ h0 t)
      · intro hne hzero
        have hEq : Φ.homeomorph t z = Φ.homeomorph t 0 := by
          rw [TauCeti.AmbientIsotopy.homeomorph_apply, TauCeti.AmbientIsotopy.homeomorph_apply,
            hzero, h0 t]
        exact hne ((Φ.homeomorph t).injective hEq)
    rcases exists_ambientIsotopy_complex_fixing_zero fC hfC0 with
      ⟨Φ, hΦ, h0⟩ | ⟨Φ, hΦ, h0⟩
    · left
      apply (MappingClassGroup.congr e₂).injective
      rw [MappingClassGroup.congr_mk, map_one, MappingClassGroup.mk_eq_one_iff]
      refine ⟨Φ.restrict _ (hrestrict Φ h0), ?_⟩
      ext z
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
        TauCeti.AmbientIsotopy.coe_restrict_apply, hfC_eq_congr z, ← hΦ,
        TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    · right
      apply (MappingClassGroup.congr e₂).injective
      rw [MappingClassGroup.congr_mk, show MappingClassGroup.congr e₂ c₀ =
        MappingClassGroup.mk conjComplZero from MulEquiv.apply_symm_apply _ _]
      have hmul : MappingClassGroup.mk (homeoCongr e₂ f * conjComplZero) = 1 := by
        rw [MappingClassGroup.mk_eq_one_iff]
        refine ⟨Φ.restrict _ (hrestrict Φ h0), ?_⟩
        ext z
        rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
          TauCeti.AmbientIsotopy.coe_restrict_apply, Homeomorph.mul_apply,
          hfC_eq_congr (conjComplZero z), ← TauCeti.AmbientIsotopy.final_apply,
          ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hΦ]
        rfl
      rw [map_mul] at hmul
      have hsq : conjComplZero * conjComplZero = 1 := by
        ext z
        exact Complex.conj_conj z.1
      have hmk_sq : MappingClassGroup.mk conjComplZero *
          MappingClassGroup.mk conjComplZero = 1 := by
        rw [← map_mul, hsq, map_one]
      calc MappingClassGroup.mk (homeoCongr e₂ f)
          = MappingClassGroup.mk (homeoCongr e₂ f) *
              (MappingClassGroup.mk conjComplZero * MappingClassGroup.mk conjComplZero) := by
            rw [hmk_sq, mul_one]
        _ = (MappingClassGroup.mk (homeoCongr e₂ f) * MappingClassGroup.mk conjComplZero) *
              MappingClassGroup.mk conjComplZero := by rw [mul_assoc]
        _ = MappingClassGroup.mk conjComplZero := by rw [hmul, one_mul]
  have hfin_set : (MappingClassGroup.pureSubgroup hB hS₂ : Set _).Finite :=
    ((Set.finite_singleton
        (1 : MappingClassGroup ↥(S₂ᶜ : Set (OnePoint ℂ)))).insert c₀).subset
      fun x hx => by
        rcases hsub x hx with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
  exact hfin_set.to_subtype

/-! ### 5. Joint Continuity of Cross Ratio, Normalization, and `(0, 0, 3)` -/

private lemma crossRatio_eq_inversionGL_smul_swap {a b c d : OnePoint ℂ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    OnePoint.crossRatio a b c d = inversionGL • OnePoint.crossRatio c b a d := by
  obtain ⟨g, ha, hb, hc⟩ := OnePoint.exists_pgl_smul_eq_zero_one_infty hab hac hbc
  let jPGL : PGL(2, ℂ) := Matrix.ProjGenLinGroup.mk inversionGL
  have hj_smul : ∀ x : OnePoint ℂ, jPGL • x = inversionGL • x := fun _ => rfl
  have h1 : (jPGL * g) • c = ((0 : ℂ) : OnePoint ℂ) := by
    rw [mul_smul, hc, hj_smul, inversionGL_smul_infty]
  have h2 : (jPGL * g) • b = ((1 : ℂ) : OnePoint ℂ) := by
    rw [mul_smul, hb, hj_smul, inversionGL_smul_one]
  have h3 : (jPGL * g) • a = OnePoint.infty := by
    rw [mul_smul, ha, hj_smul, inversionGL_smul_zero]
  rw [OnePoint.crossRatio_eq_smul d ha hb hc, OnePoint.crossRatio_eq_smul d h1 h2 h3,
    mul_smul, hj_smul, ← mul_smul, inversionGL_mul_self, one_smul]

private lemma continuousAt_crossRatio_coe {a₀ b₀ c₀ d₀ : ℂ}
    (hab : a₀ ≠ b₀) (hac : a₀ ≠ c₀) (hbc : b₀ ≠ c₀) (hdc : d₀ ≠ c₀) :
    ContinuousAt
      (fun q : OnePoint ℂ × OnePoint ℂ × OnePoint ℂ × OnePoint ℂ =>
        OnePoint.crossRatio q.1 q.2.1 q.2.2.1 q.2.2.2)
      ((a₀ : OnePoint ℂ), (b₀ : OnePoint ℂ),
        (c₀ : OnePoint ℂ), (d₀ : OnePoint ℂ)) := by
  let e : ℂ × ℂ × ℂ × ℂ →
      OnePoint ℂ × OnePoint ℂ × OnePoint ℂ × OnePoint ℂ :=
    fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2)
  have he : IsOpenEmbedding e :=
    OnePoint.isOpenEmbedding_coe.prodMap
      (OnePoint.isOpenEmbedding_coe.prodMap
        (OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe))
  let q₀ : ℂ × ℂ × ℂ × ℂ := (a₀, b₀, c₀, d₀)
  have hmap : Filter.map e (𝓝 q₀) = 𝓝 (e q₀) := he.map_nhds_eq q₀
  rw [ContinuousAt, ← hmap, Filter.tendsto_map'_iff]
  let U : Set (ℂ × ℂ × ℂ × ℂ) :=
    {q | q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.1 ∧ q.2.2.2 ≠ q.2.2.1}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {q : ℂ × ℂ × ℂ × ℂ | q.1 ≠ q.2.1} :=
      isOpen_ne_fun continuous_fst (continuous_fst.comp continuous_snd)
    have h2 : IsOpen {q : ℂ × ℂ × ℂ × ℂ | q.1 ≠ q.2.2.1} :=
      isOpen_ne_fun continuous_fst (continuous_fst.comp (continuous_snd.comp continuous_snd))
    have h3 : IsOpen {q : ℂ × ℂ × ℂ × ℂ | q.2.1 ≠ q.2.2.1} :=
      isOpen_ne_fun (continuous_fst.comp continuous_snd)
        (continuous_fst.comp (continuous_snd.comp continuous_snd))
    have h4 : IsOpen {q : ℂ × ℂ × ℂ × ℂ | q.2.2.2 ≠ q.2.2.1} :=
      isOpen_ne_fun (continuous_snd.comp (continuous_snd.comp continuous_snd))
        (continuous_fst.comp (continuous_snd.comp continuous_snd))
    exact h1.inter (h2.inter (h3.inter h4))
  have hq₀U : q₀ ∈ U := ⟨hab, hac, hbc, hdc⟩
  let rat : ℂ × ℂ × ℂ × ℂ → ℂ := fun q =>
    (q.2.2.2 - q.1) * (q.2.1 - q.2.2.1) / ((q.2.2.2 - q.2.2.1) * (q.2.1 - q.1))
  have hden : (d₀ - c₀) * (b₀ - a₀) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hdc) (sub_ne_zero.mpr hab.symm)
  have hrat_cont : ContinuousAt rat q₀ := by
    have hnum : Continuous
        (fun q : ℂ × ℂ × ℂ × ℂ => (q.2.2.2 - q.1) * (q.2.1 - q.2.2.1)) := by
      fun_prop
    have hden_cont : Continuous
        (fun q : ℂ × ℂ × ℂ × ℂ => (q.2.2.2 - q.2.2.1) * (q.2.1 - q.1)) := by
      fun_prop
    exact hnum.continuousAt.div hden_cont.continuousAt hden
  have hcomp : ContinuousAt (fun q : ℂ × ℂ × ℂ × ℂ => (rat q : OnePoint ℂ)) q₀ :=
    OnePoint.continuous_coe.continuousAt.comp hrat_cont
  refine hcomp.congr ?_
  filter_upwards [hU_open.mem_nhds hq₀U] with q hq
  exact (OnePoint.crossRatio_coe hq.1 hq.2.1 hq.2.2.1 hq.2.2.2).symm

private lemma exists_gl_avoiding_four (a b c d : OnePoint ℂ) :
    ∃ g : GL (Fin 2) ℂ, g • a ≠ OnePoint.infty ∧ g • b ≠ OnePoint.infty ∧
      g • c ≠ OnePoint.infty ∧ g • d ≠ OnePoint.infty := by
  have hfin : ({a, b, c, d} : Set (OnePoint ℂ)).Finite := by simp
  have huniv : (_root_.Set.univ : Set (OnePoint ℂ)).Infinite := Set.infinite_univ
  obtain ⟨p, -, hp⟩ := (huniv.sdiff hfin).nonempty
  have hpa : p ≠ a := fun h => hp (by simp [h])
  have hpb : p ≠ b := fun h => hp (by simp [h])
  have hpc : p ≠ c := fun h => hp (by simp [h])
  have hpd : p ≠ d := fun h => hp (by simp [h])
  induction p using OnePoint.rec with
  | infty =>
    exact ⟨1, by simpa using hpa.symm, by simpa using hpb.symm,
      by simpa using hpc.symm, by simpa using hpd.symm⟩
  | coe z =>
    let g : GL (Fin 2) ℂ :=
      GeneralLinearGroup.mkOfDetNeZero !![(0 : ℂ), 1; 1, -z] (by simp [det_fin_two_of])
    have hgz : g • (z : OnePoint ℂ) = OnePoint.infty := by
      rw [OnePoint.smul_some_eq_infty_iff]
      simp [g]
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · intro h; exact hpa (MulAction.injective g (hgz.trans h.symm))
    · intro h; exact hpb (MulAction.injective g (hgz.trans h.symm))
    · intro h; exact hpc (MulAction.injective g (hgz.trans h.symm))
    · intro h; exact hpd (MulAction.injective g (hgz.trans h.symm))

private lemma continuousAt_crossRatio {a₀ b₀ c₀ d₀ : OnePoint ℂ}
    (hab : a₀ ≠ b₀) (hac : a₀ ≠ c₀) (hbc : b₀ ≠ c₀) :
    ContinuousAt
      (fun q : OnePoint ℂ × OnePoint ℂ × OnePoint ℂ × OnePoint ℂ =>
        OnePoint.crossRatio q.1 q.2.1 q.2.2.1 q.2.2.2)
      (a₀, b₀, c₀, d₀) := by
  obtain ⟨g, hga, hgb, hgc, hgd⟩ := exists_gl_avoiding_four a₀ b₀ c₀ d₀
  have hinv_eq : ∀ q : OnePoint ℂ × OnePoint ℂ × OnePoint ℂ × OnePoint ℂ,
      OnePoint.crossRatio q.1 q.2.1 q.2.2.1 q.2.2.2 =
        OnePoint.crossRatio (g • q.1) (g • q.2.1) (g • q.2.2.1) (g • q.2.2.2) :=
    fun q => (OnePoint.crossRatio_gl_smul g q.1 q.2.1 q.2.2.1 q.2.2.2).symm
  let act : OnePoint ℂ × OnePoint ℂ × OnePoint ℂ × OnePoint ℂ →
      OnePoint ℂ × OnePoint ℂ × OnePoint ℂ × OnePoint ℂ :=
    fun q => (g • q.1, g • q.2.1, g • q.2.2.1, g • q.2.2.2)
  have hact_cont : Continuous act :=
    (continuous_const_smul g |>.comp continuous_fst).prodMk
      ((continuous_const_smul g |>.comp (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_const_smul g |>.comp
            (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
          (continuous_const_smul g |>.comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
  have hfun_eq :
      (fun q : OnePoint ℂ × OnePoint ℂ × OnePoint ℂ × OnePoint ℂ =>
        OnePoint.crossRatio q.1 q.2.1 q.2.2.1 q.2.2.2) =
      (fun q : OnePoint ℂ × OnePoint ℂ × OnePoint ℂ × OnePoint ℂ =>
        OnePoint.crossRatio q.1 q.2.1 q.2.2.1 q.2.2.2) ∘ act := funext hinv_eq
  rw [hfun_eq]
  refine ContinuousAt.comp ?_ hact_cont.continuousAt
  obtain ⟨α, hα⟩ : ∃ α : ℂ, g • a₀ = (α : OnePoint ℂ) := by
    cases hx : g • a₀ with
    | infty => exact absurd hx hga
    | coe z => exact ⟨z, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℂ, g • b₀ = (β : OnePoint ℂ) := by
    cases hx : g • b₀ with
    | infty => exact absurd hx hgb
    | coe z => exact ⟨z, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℂ, g • c₀ = (γ : OnePoint ℂ) := by
    cases hx : g • c₀ with
    | infty => exact absurd hx hgc
    | coe z => exact ⟨z, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, g • d₀ = (δ : OnePoint ℂ) := by
    cases hx : g • d₀ with
    | infty => exact absurd hx hgd
    | coe z => exact ⟨z, rfl⟩
  have hαβ : α ≠ β := fun h =>
    hab (MulAction.injective g (show g • a₀ = g • b₀ by rw [hα, hβ, h]))
  have hαγ : α ≠ γ := fun h =>
    hac (MulAction.injective g (show g • a₀ = g • c₀ by rw [hα, hγ, h]))
  have hβγ : β ≠ γ := fun h =>
    hbc (MulAction.injective g (show g • b₀ = g • c₀ by rw [hβ, hγ, h]))
  change ContinuousAt
    (fun q : OnePoint ℂ × OnePoint ℂ × OnePoint ℂ × OnePoint ℂ =>
      OnePoint.crossRatio q.1 q.2.1 q.2.2.1 q.2.2.2)
    (g • a₀, g • b₀, g • c₀, g • d₀)
  rw [hα, hβ, hγ, hδ]
  by_cases hδγ : δ ≠ γ
  · exact continuousAt_crossRatio_coe hαβ hαγ hβγ hδγ
  · push Not at hδγ
    have hδα : δ ≠ α := by rw [hδγ]; exact hαγ.symm
    let swap : OnePoint ℂ × OnePoint ℂ × OnePoint ℂ × OnePoint ℂ →
        OnePoint ℂ × OnePoint ℂ × OnePoint ℂ × OnePoint ℂ :=
      fun q => (q.2.2.1, q.2.1, q.1, q.2.2.2)
    have hswap_cont : Continuous swap := by fun_prop
    have hcont_swap : ContinuousAt
        (fun q : OnePoint ℂ × OnePoint ℂ × OnePoint ℂ × OnePoint ℂ =>
          inversionGL • OnePoint.crossRatio q.2.2.1 q.2.1 q.1 q.2.2.2)
        ((α : OnePoint ℂ), (β : OnePoint ℂ), (γ : OnePoint ℂ), (δ : OnePoint ℂ)) := by
      let q₀ : OnePoint ℂ × OnePoint ℂ × OnePoint ℂ × OnePoint ℂ :=
        ((α : OnePoint ℂ), (β : OnePoint ℂ), (γ : OnePoint ℂ), (δ : OnePoint ℂ))
      have hcr : ContinuousAt
          (fun q : OnePoint ℂ × OnePoint ℂ × OnePoint ℂ × OnePoint ℂ =>
            OnePoint.crossRatio q.1 q.2.1 q.2.2.1 q.2.2.2) (swap q₀) :=
        continuousAt_crossRatio_coe hβγ.symm hαγ.symm hαβ.symm hδα
      have hinner : ContinuousAt
          ((fun q : OnePoint ℂ × OnePoint ℂ × OnePoint ℂ × OnePoint ℂ =>
            OnePoint.crossRatio q.1 q.2.1 q.2.2.1 q.2.2.2) ∘ swap) q₀ :=
        ContinuousAt.comp hcr (hswap_cont.continuousAt (x := q₀))
      exact (continuous_const_smul inversionGL).continuousAt.comp hinner
    refine hcont_swap.congr ?_
    let V : Set (OnePoint ℂ × OnePoint ℂ × OnePoint ℂ × OnePoint ℂ) :=
      {q | q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.1}
    have hV_open : IsOpen V := by
      have h1 : IsOpen
          {q : OnePoint ℂ × OnePoint ℂ × OnePoint ℂ × OnePoint ℂ | q.1 ≠ q.2.1} :=
        isOpen_ne_fun continuous_fst (continuous_fst.comp continuous_snd)
      have h2 : IsOpen
          {q : OnePoint ℂ × OnePoint ℂ × OnePoint ℂ × OnePoint ℂ | q.1 ≠ q.2.2.1} :=
        isOpen_ne_fun continuous_fst (continuous_fst.comp (continuous_snd.comp continuous_snd))
      have h3 : IsOpen
          {q : OnePoint ℂ × OnePoint ℂ × OnePoint ℂ × OnePoint ℂ | q.2.1 ≠ q.2.2.1} :=
        isOpen_ne_fun (continuous_fst.comp continuous_snd)
          (continuous_fst.comp (continuous_snd.comp continuous_snd))
      exact h1.inter (h2.inter h3)
    have hmemV :
        ((α : OnePoint ℂ), (β : OnePoint ℂ),
          (γ : OnePoint ℂ), (δ : OnePoint ℂ)) ∈ V :=
      ⟨fun h => hαβ (OnePoint.coe_eq_coe.mp h),
       fun h => hαγ (OnePoint.coe_eq_coe.mp h),
       fun h => hβγ (OnePoint.coe_eq_coe.mp h)⟩
    filter_upwards [hV_open.mem_nhds hmemV] with q hq
    exact (crossRatio_eq_inversionGL_smul_swap hq.1 hq.2.1 hq.2.2).symm

/-- **Cross-ratio normalization of ambient isotopies on `OnePoint ℂ`**: every ambient isotopy of
the Riemann sphere whose final homeomorphism fixes `0`, `1`, and `∞` can be normalized by
time-dependent Möbius transformations to fix `0`, `1`, and `∞` at every time `t ∈ I`, without
changing the final homeomorphism. -/
theorem exists_ambientIsotopy_onePoint_fixing_zero_one_infty
    (Φ : TauCeti.AmbientIsotopy (OnePoint ℂ))
    (h0 : Φ.finalHomeomorph (0 : ℂ) = (0 : ℂ))
    (h1 : Φ.finalHomeomorph (1 : ℂ) = (1 : ℂ))
    (hinf : Φ.finalHomeomorph OnePoint.infty = OnePoint.infty) :
    ∃ Ψ : TauCeti.AmbientIsotopy (OnePoint ℂ),
      Ψ.finalHomeomorph = Φ.finalHomeomorph ∧
      (∀ t : I, Ψ.toContinuousMap (t, (0 : ℂ)) = (0 : ℂ)) ∧
      (∀ t : I, Ψ.toContinuousMap (t, (1 : ℂ)) = (1 : ℂ)) ∧
      (∀ t : I, Ψ.toContinuousMap (t, OnePoint.infty) = OnePoint.infty) := by
  have hdist : ∀ t : I,
      Φ.toContinuousMap (t, (0 : ℂ)) ≠ Φ.toContinuousMap (t, (1 : ℂ)) ∧
      Φ.toContinuousMap (t, (0 : ℂ)) ≠ Φ.toContinuousMap (t, OnePoint.infty) ∧
      Φ.toContinuousMap (t, (1 : ℂ)) ≠ Φ.toContinuousMap (t, OnePoint.infty) := fun t => by
    have hinj := (Φ.homeomorph t).injective
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact zero_ne_one (OnePoint.coe_eq_coe.mp
        (hinj (by simpa [TauCeti.AmbientIsotopy.homeomorph_apply] using h)))
    · exact OnePoint.coe_ne_infty (0 : ℂ)
        (hinj (by simpa [TauCeti.AmbientIsotopy.homeomorph_apply] using h))
    · exact OnePoint.coe_ne_infty (1 : ℂ)
        (hinj (by simpa [TauCeti.AmbientIsotopy.homeomorph_apply] using h))
  let F : I × OnePoint ℂ → OnePoint ℂ := fun p =>
    OnePoint.crossRatio (Φ.toContinuousMap (p.1, (0 : ℂ)))
      (Φ.toContinuousMap (p.1, (1 : ℂ)))
      (Φ.toContinuousMap (p.1, OnePoint.infty))
      (Φ.toContinuousMap p)
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, x₀⟩
    let φ : I × OnePoint ℂ → OnePoint ℂ × OnePoint ℂ × OnePoint ℂ × OnePoint ℂ :=
      fun p => (Φ.toContinuousMap (p.1, (0 : ℂ)), Φ.toContinuousMap (p.1, (1 : ℂ)),
        Φ.toContinuousMap (p.1, OnePoint.infty), Φ.toContinuousMap p)
    have hφ_cont : Continuous φ :=
      (Φ.continuous.comp (continuous_fst.prodMk continuous_const)).prodMk
        ((Φ.continuous.comp (continuous_fst.prodMk continuous_const)).prodMk
          ((Φ.continuous.comp (continuous_fst.prodMk continuous_const)).prodMk Φ.continuous))
    have hd := hdist t₀
    have hcr : ContinuousAt
        (fun q : OnePoint ℂ × OnePoint ℂ × OnePoint ℂ × OnePoint ℂ =>
          OnePoint.crossRatio q.1 q.2.1 q.2.2.1 q.2.2.2) (φ (t₀, x₀)) :=
      continuousAt_crossRatio hd.1 hd.2.1 hd.2.2
    exact ContinuousAt.comp hcr (hφ_cont.continuousAt (x := (t₀, x₀)))
  have htot_bij : Function.Bijective (fun p : I × OnePoint ℂ => (p.1, F p)) := by
    constructor
    · rintro ⟨t₁, x₁⟩ ⟨t₂, x₂⟩ hEq
      rcases Prod.mk.inj hEq with ⟨rfl, hF⟩
      have hcr_inj := (OnePoint.crossRatio_bijective (hdist t₁)).1
      have hΦx : Φ.toContinuousMap (t₁, x₁) = Φ.toContinuousMap (t₁, x₂) := hcr_inj hF
      exact Prod.ext rfl ((Φ.homeomorph t₁).injective
        (by simpa [TauCeti.AmbientIsotopy.homeomorph_apply] using hΦx))
    · rintro ⟨t, y⟩
      obtain ⟨z, hz⟩ := (OnePoint.crossRatio_bijective (hdist t)).2 y
      obtain ⟨x, hx⟩ := (Φ.homeomorph t).surjective z
      rw [TauCeti.AmbientIsotopy.homeomorph_apply] at hx
      refine ⟨(t, x), Prod.ext rfl ?_⟩
      dsimp only [F]
      rw [hx, hz]
  let Ψ : TauCeti.AmbientIsotopy (OnePoint ℂ) :=
    { toFun := F
      continuous_toFun := hF_cont
      map_zero_left' := fun x => by
        simp only [F, TauCeti.AmbientIsotopy.map_zero_left, OnePoint.crossRatio_zero_one_infty]
      isHomeomorph_total' := by
        let H : I × OnePoint ℂ ≃ₜ I × OnePoint ℂ :=
          (continuous_fst.prodMk hF_cont).homeoOfEquivCompactToT2
            (f := Equiv.ofBijective _ htot_bij)
        exact H.isHomeomorph }
  refine ⟨Ψ, ?_, ?_, ?_, ?_⟩
  · ext x
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    change OnePoint.crossRatio (Φ.toContinuousMap (1, (0 : ℂ)))
      (Φ.toContinuousMap (1, (1 : ℂ))) (Φ.toContinuousMap (1, OnePoint.infty))
      (Φ.toContinuousMap (1, x)) = Φ.finalHomeomorph x
    have hf0 : Φ.toContinuousMap (1, (0 : ℂ)) = (0 : ℂ) := by
      simpa [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
        using h0
    have hf1 : Φ.toContinuousMap (1, (1 : ℂ)) = (1 : ℂ) := by
      simpa [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
        using h1
    have hfinf : Φ.toContinuousMap (1, OnePoint.infty) = OnePoint.infty := by
      simpa [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
        using hinf
    rw [hf0, hf1, hfinf, OnePoint.crossRatio_zero_one_infty,
      TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
  · intro t
    have hd := hdist t
    exact OnePoint.crossRatio_fourth_eq_first hd.1 hd.2.1 hd.2.2
  · intro t
    have hd := hdist t
    exact OnePoint.crossRatio_fourth_eq_second hd.1 hd.2.1 hd.2.2
  · intro t
    exact OnePoint.crossRatio_fourth_eq_third _ _ _

/-- Any self-homeomorphism of `OnePoint ℂ \ {0, 1, ∞}` whose unique extension to `OnePoint ℂ`
fixes `{0, 1, ∞}` pointwise and is isotopic to the identity on `OnePoint ℂ` represents the
identity mapping class in `MappingClassGroup ↥({0, 1, ∞}ᶜ)`. -/
theorem MappingClassGroup.eq_one_of_punctureExtend_compl_three
    (f : ↥(({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty}ᶜ :
        Set (OnePoint ℂ))) ≃ₜ
      ↥(({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty}ᶜ :
        Set (OnePoint ℂ))))
    (hperm : Homeomorph.puncturePermHom
      TopologicalSpace.hasPuncturedConnectedBasis_onePointComplex
      (by simp : ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty} :
        Set (OnePoint ℂ)).Finite) f = 1)
    (hext : Homeomorph.punctureExtend
      TopologicalSpace.hasPuncturedConnectedBasis_onePointComplex
      (by simp : ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty} :
        Set (OnePoint ℂ)).Finite) f ∈ isotopyIdentitySubgroup (OnePoint ℂ)) :
    MappingClassGroup.mk f = 1 := by
  set S₃ : Set (OnePoint ℂ) :=
    {((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty}
  have hB := TopologicalSpace.hasPuncturedConnectedBasis_onePointComplex
  have hS₃ : S₃.Finite := by simp [S₃]
  obtain ⟨Φ, hΦ⟩ := mem_isotopyIdentitySubgroup_iff.mp hext
  have hfix : ∀ p ∈ S₃, Φ.finalHomeomorph p = p := fun p hp => by
    rw [hΦ]
    have h1 := congrArg (fun g : Equiv.Perm S₃ => (g ⟨p, hp⟩ : OnePoint ℂ)) hperm
    simpa [Homeomorph.coe_puncturePermHom_apply] using h1
  obtain ⟨Ψ, hΨ_fin, hΨ0, hΨ1, hΨinf⟩ :=
    exists_ambientIsotopy_onePoint_fixing_zero_one_infty Φ
      (hfix ((0 : ℂ) : OnePoint ℂ) (by simp [S₃]))
      (hfix ((1 : ℂ) : OnePoint ℂ) (by simp [S₃]))
      (hfix OnePoint.infty (by simp [S₃]))
  refine MappingClassGroup.mk_eq_one_of_ambientIsotopy_fixing hB hS₃ Ψ ?_ (hΨ_fin.trans hΦ)
  intro t x hx
  rcases hx with rfl | rfl | rfl
  · exact hΨ0 t
  · exact hΨ1 t
  · exact hΨinf t

end Homeomorph

/-! ### 6. Exported Virtual-Freeness Theorems for `(0, 0, 0)` through `(0, 0, 3)` -/

namespace Group

/-- Finiteness of `MappingClassGroup (OnePoint ℂ)` (the mapping class group of the closed
2-sphere `S²`). -/
theorem finite_mappingClassGroup_onePointComplex :
    Finite (Homeomorph.MappingClassGroup (OnePoint ℂ)) :=
  Homeomorph.finite_mappingClassGroup_onePointComplex_aux

/-- Case `(0, 0, 0)`: `MappingClassGroup (OnePoint ℂ)` is finitely generated and virtually
free. -/
theorem fg_and_isVirtuallyFree_mappingClassGroup_onePointComplex :
    Group.FG (Homeomorph.MappingClassGroup (OnePoint ℂ)) ∧
      Group.IsVirtuallyFree (Homeomorph.MappingClassGroup (OnePoint ℂ)) :=
  @Group.fg_and_isVirtuallyFree_of_finite _ _ finite_mappingClassGroup_onePointComplex

/-- Case `(0, 0, 1)`: `MappingClassGroup ℂ` is finitely generated and virtually free. -/
theorem fg_and_isVirtuallyFree_mappingClassGroup_complex :
    Group.FG (Homeomorph.MappingClassGroup ℂ) ∧
      Group.IsVirtuallyFree (Homeomorph.MappingClassGroup ℂ) :=
  @Group.fg_and_isVirtuallyFree_of_finite _ _ Homeomorph.finite_mappingClassGroup_complex

/-- Case `(0, 0, 2)`: `MappingClassGroup ↥({(0 : ℂ)}ᶜ)` is finitely generated and virtually
free. -/
theorem fg_and_isVirtuallyFree_mappingClassGroup_complex_compl_zero :
    Group.FG (Homeomorph.MappingClassGroup ↥(({(0 : ℂ)}ᶜ : Set ℂ))) ∧
      Group.IsVirtuallyFree (Homeomorph.MappingClassGroup ↥(({(0 : ℂ)}ᶜ : Set ℂ))) := by
  set S₂ : Set (OnePoint ℂ) := {((0 : ℂ) : OnePoint ℂ), OnePoint.infty}
  have hB := TopologicalSpace.hasPuncturedConnectedBasis_onePointComplex
  have hS₂ : S₂.Finite := by simp [S₂]
  have _ : Finite (Homeomorph.MappingClassGroup.pureSubgroup hB hS₂) :=
    Homeomorph.finite_mappingClassGroup_complex_compl_zero_pure
  have _ : (Homeomorph.MappingClassGroup.pureSubgroup hB hS₂).FiniteIndex :=
    Homeomorph.MappingClassGroup.finiteIndex_pureSubgroup hB hS₂
  have hS₂_res := Group.fg_and_isVirtuallyFree_of_finiteIndex_subgroup
    (Homeomorph.MappingClassGroup.pureSubgroup hB hS₂) Group.fg_and_isVirtuallyFree_of_finite
  let e : ↥(S₂ᶜ : Set (OnePoint ℂ)) ≃ₜ ↥(({(0 : ℂ)}ᶜ : Set ℂ)) :=
    { toFun := fun x =>
        ⟨Homeomorph.complexHomeomorphComplInfty.symm ⟨x.1, fun h => x.2 (Or.inr h)⟩, by
          intro h0
          apply x.2
          left
          have h1 := congrArg
            (fun u : ↥(({OnePoint.infty}ᶜ : Set (OnePoint ℂ))) => (u : OnePoint ℂ))
            (Homeomorph.complexHomeomorphComplInfty.apply_symm_apply
              ⟨x.1, fun h => x.2 (Or.inr h)⟩)
          rw [h0] at h1
          exact h1.symm⟩
      invFun := fun z =>
        ⟨(z.1 : OnePoint ℂ), by
          rintro (h0 | hinf)
          · exact z.2 (OnePoint.coe_eq_coe.mp h0)
          · exact OnePoint.coe_ne_infty z.1 hinf⟩
      left_inv := fun x => Subtype.ext
        (congrArg (fun u : ↥(({OnePoint.infty}ᶜ : Set (OnePoint ℂ))) => (u : OnePoint ℂ))
          (Homeomorph.complexHomeomorphComplInfty.apply_symm_apply
            ⟨x.1, fun h => x.2 (Or.inr h)⟩))
      right_inv := fun z => Subtype.ext (Homeomorph.complexHomeomorphComplInfty_symm_coe z.1)
      continuous_toFun := continuous_induced_rng.mpr
        (Homeomorph.complexHomeomorphComplInfty.symm.continuous.comp
          (continuous_induced_rng.mpr continuous_subtype_val))
      continuous_invFun := continuous_induced_rng.mpr
        (OnePoint.continuous_coe.comp continuous_subtype_val) }
  exact Group.fg_and_isVirtuallyFree_of_mulEquiv (Homeomorph.MappingClassGroup.congr e) hS₂_res

/-- Case `(0, 0, 3)`: `MappingClassGroup ↥({(0 : ℂ), 1}ᶜ)` is finitely generated and virtually
free. -/
theorem fg_and_isVirtuallyFree_mappingClassGroup_complex_compl_zero_one :
    Group.FG (Homeomorph.MappingClassGroup ↥(({(0 : ℂ), 1}ᶜ : Set ℂ))) ∧
      Group.IsVirtuallyFree (Homeomorph.MappingClassGroup ↥(({(0 : ℂ), 1}ᶜ : Set ℂ))) := by
  set S₃ : Set (OnePoint ℂ) :=
    {((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty}
  have hB := TopologicalSpace.hasPuncturedConnectedBasis_onePointComplex
  have hS₃ : S₃.Finite := by simp [S₃]
  let φ := (Homeomorph.MappingClassGroup.puncturePermHom hB hS₃).prod
    (Homeomorph.MappingClassGroup.punctureExtendHom hB hS₃)
  have _ : Finite S₃ := hS₃.to_subtype
  have _ : Finite (Homeomorph.MappingClassGroup (OnePoint ℂ)) :=
    finite_mappingClassGroup_onePointComplex
  have _ : φ.ker.FiniteIndex := Subgroup.finiteIndex_ker φ
  have hH_sub : Subsingleton φ.ker := by
    refine ⟨fun x y => Subtype.ext ?_⟩
    have htriv : ∀ z ∈ φ.ker, z = 1 := by
      intro z hz
      obtain ⟨f, rfl⟩ := Homeomorph.MappingClassGroup.mk_surjective _ z
      have hpair : φ (Homeomorph.MappingClassGroup.mk f) = 1 := MonoidHom.mem_ker.mp hz
      have hz1 : Homeomorph.puncturePermHom hB hS₃ f = 1 := by
        simpa [φ, Homeomorph.MappingClassGroup.puncturePermHom_mk] using congrArg Prod.fst hpair
      have hz2 : Homeomorph.punctureExtend hB hS₃ f ∈
          Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) := by
        have hmk : Homeomorph.MappingClassGroup.mk (Homeomorph.punctureExtend hB hS₃ f) = 1 := by
          simpa [φ, Homeomorph.MappingClassGroup.punctureExtendHom_mk] using
            congrArg Prod.snd hpair
        exact Homeomorph.mem_isotopyIdentitySubgroup_iff.mpr
          (Homeomorph.MappingClassGroup.mk_eq_one_iff.mp hmk)
      exact Homeomorph.MappingClassGroup.eq_one_of_punctureExtend_compl_three f hz1 hz2
    rw [htriv x.1 x.2, htriv y.1 y.2]
  have _ : Finite φ.ker := @Finite.of_subsingleton φ.ker hH_sub
  have hS₃_res := Group.fg_and_isVirtuallyFree_of_finiteIndex_subgroup
    φ.ker Group.fg_and_isVirtuallyFree_of_finite
  let e : ↥(S₃ᶜ : Set (OnePoint ℂ)) ≃ₜ ↥(({(0 : ℂ), 1}ᶜ : Set ℂ)) :=
    { toFun := fun x =>
        ⟨Homeomorph.complexHomeomorphComplInfty.symm
            ⟨x.1, fun h => x.2 (Or.inr (Or.inr h))⟩, by
          rintro (h0 | h1)
          · apply x.2
            left
            have hEq := congrArg
              (fun u : ↥(({OnePoint.infty}ᶜ : Set (OnePoint ℂ))) => (u : OnePoint ℂ))
              (Homeomorph.complexHomeomorphComplInfty.apply_symm_apply
                ⟨x.1, fun h => x.2 (Or.inr (Or.inr h))⟩)
            rw [h0] at hEq
            exact hEq.symm
          · apply x.2
            right; left
            have hEq := congrArg
              (fun u : ↥(({OnePoint.infty}ᶜ : Set (OnePoint ℂ))) => (u : OnePoint ℂ))
              (Homeomorph.complexHomeomorphComplInfty.apply_symm_apply
                ⟨x.1, fun h => x.2 (Or.inr (Or.inr h))⟩)
            rw [h1] at hEq
            exact hEq.symm⟩
      invFun := fun z =>
        ⟨(z.1 : OnePoint ℂ), by
          rintro (h0 | h1 | hinf)
          · exact z.2 (Or.inl (OnePoint.coe_eq_coe.mp h0))
          · exact z.2 (Or.inr (OnePoint.coe_eq_coe.mp h1))
          · exact OnePoint.coe_ne_infty z.1 hinf⟩
      left_inv := fun x => Subtype.ext
        (congrArg (fun u : ↥(({OnePoint.infty}ᶜ : Set (OnePoint ℂ))) => (u : OnePoint ℂ))
          (Homeomorph.complexHomeomorphComplInfty.apply_symm_apply
            ⟨x.1, fun h => x.2 (Or.inr (Or.inr h))⟩))
      right_inv := fun z => Subtype.ext (Homeomorph.complexHomeomorphComplInfty_symm_coe z.1)
      continuous_toFun := continuous_induced_rng.mpr
        (Homeomorph.complexHomeomorphComplInfty.symm.continuous.comp
          (continuous_induced_rng.mpr continuous_subtype_val))
      continuous_invFun := continuous_induced_rng.mpr
        (OnePoint.continuous_coe.comp continuous_subtype_val) }
  exact Group.fg_and_isVirtuallyFree_of_mulEquiv (Homeomorph.MappingClassGroup.congr e) hS₃_res

end Group


