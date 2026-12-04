module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HalfCylinder.StripCutoffs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Lateral and Right-Cap Reflected Weak Divergence-Form PDEs on Balls

Establishes reflected weak divergence-form PDE identities on Euclidean balls across a lateral
Neumann hyperplane in Fermi coordinates and across a right-cap Dirichlet hyperplane.

## Main declarations

* `TauCeti.PDE.CrossFermiChart.weakDiv_evenReflect_lateral`: even reflection across
  `{y (Fin.last (d + 1)) = 0}` in a lateral cylindrical Fermi chart.
* `TauCeti.PDE.weakDiv_oddReflect_rightCap`: odd reflection across `{x 0 = a}` on a right-cap
  interior ball.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Matrix NNReal

namespace TauCeti.PDE

open PaperLib.Analysis.PDE PaperLib.Analysis.PDE.CrossFermiChart

/-! ### Section 3: Reflected weak divergence-form PDE theorems on balls -/

section ReflectedWeakPDE

/-- **Lateral Fermi reflected weak PDE**: on a ball `ball y₀ R ⊆ C.cylTubeBig` (`R > 0`) centered
on `{y (Fin.last (d + 1)) = 0}`, suppose `u ∘ C.cylΦ` is `C¹` at every point of
`ball y₀ R ∩ {0 ≤ y (Fin.last (d + 1))}` with vanishing normal derivative on
`{y (Fin.last (d + 1)) = 0}`, `u` is `C²` and solves `stationaryDriftOp k u = g` on
`C.cylΦ '' (ball y₀ R ∩ {0 < y (Fin.last (d + 1))})`, and `k`, `g` are continuous on
`C.cylΦ '' (ball y₀ R ∩ {0 ≤ y (Fin.last (d + 1))})`. Then for every `C¹` compactly supported test
function `φ` with `tsupport φ ⊆ ball y₀ R`, the even reflection
`v = evenReflect (Fin.last (d + 1)) 0 (u ∘ C.cylΦ)` satisfies the weak divergence-form identity on
`ball y₀ R` with principal matrix `C.cylAEven`, reflected pullback drift `b_even`, and evenly
reflected pullback density `g_even`. -/
theorem CrossFermiChart.weakDiv_evenReflect_lateral {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))} {y₀_cross : EuclideanSpace ℝ (Fin (d + 1))}
    (C : CrossFermiChart Ω y₀_cross) {y₀ : EuclideanSpace ℝ (Fin (d + 2))} {R : ℝ} (hR : 0 < R)
    (hy₀_last : y₀ (Fin.last (d + 1)) = 0) (hB_sub : ball y₀ R ⊆ cylTubeBig C)
    {u g : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    {k : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2))}
    (hu_cd1 : ∀ y ∈ ball y₀ R, 0 ≤ y (Fin.last (d + 1)) → ContDiffAt ℝ 1 (u ∘ cylΦ C) y)
    (hu_cd2 : ContDiffOn ℝ 2 u
      (cylΦ C '' (ball y₀ R ∩ {y : EuclideanSpace ℝ (Fin (d + 2)) | 0 < y (Fin.last (d + 1))})))
    (hk_cont : ContinuousOn k
      (cylΦ C '' (ball y₀ R ∩ {y : EuclideanSpace ℝ (Fin (d + 2)) | 0 ≤ y (Fin.last (d + 1))})))
    (hg_cont : ContinuousOn g
      (cylΦ C '' (ball y₀ R ∩ {y : EuclideanSpace ℝ (Fin (d + 2)) | 0 ≤ y (Fin.last (d + 1))})))
    (hpde : ∀ x ∈ cylΦ C ''
      (ball y₀ R ∩ {y : EuclideanSpace ℝ (Fin (d + 2)) | 0 < y (Fin.last (d + 1))}),
      stationaryDriftOp k u x = g x)
    (hneu : ∀ y ∈ ball y₀ R, y (Fin.last (d + 1)) = 0 →
      (∇ (u ∘ cylΦ C) y) (Fin.last (d + 1)) = 0)
    {φ : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ ball y₀ R) :
    let il : Fin (d + 2) := Fin.last (d + 1)
    let v := evenReflect il 0 (u ∘ cylΦ C)
    let b_even := fun y : EuclideanSpace ℝ (Fin (d + 2)) ↦
      if 0 ≤ y il then pullbackDrift (cylΦ C) k y
      else reflectCoordLinear il (pullbackDrift (cylΦ C) k (reflectCoordLinear il y))
    let g_even := fun y : EuclideanSpace ℝ (Fin (d + 2)) ↦
      if 0 ≤ y il then pullbackDensity (cylΦ C) g y
      else pullbackDensity (cylΦ C) g (reflectCoordLinear il y)
    ∫ y in ball y₀ R,
        (matrixBilinearForm (cylAEven C y) (∇ φ y) (∇ v y) + ⟪b_even y, ∇ v y⟫_ℝ * φ y) =
      ∫ y in ball y₀ R, g_even y * φ y := by
  intro il v b_even g_even
  let B := ball y₀ R
  let B_pos := B ∩ {y : EuclideanSpace ℝ (Fin (d + 2)) | 0 < y il}
  let B_neg := B ∩ {y : EuclideanSpace ℝ (Fin (d + 2)) | y il < 0}
  let B_ge := B ∩ {y : EuclideanSpace ℝ (Fin (d + 2)) | 0 ≤ y il}
  let v₀ := u ∘ cylΦ C
  let b₀ := pullbackDrift (cylΦ C) k
  let g₀ := pullbackDensity (cylΦ C) g
  let Rl := reflectCoordLinear il
  have hB_sym : ∀ y ∈ B, reflectCoordAt il 0 y ∈ B := fun y hy ↦
    (reflectCoordAt_mem_ball_iff hy₀_last).2 hy
  obtain ⟨hv_cd, hv_ge, hv_lt⟩ := contDiffOn_evenReflect isOpen_ball hB_sym hu_cd1 hneu
  have hB_pos_open : IsOpen B_pos :=
    isOpen_ball.inter (isOpen_lt continuous_const
      (EuclideanSpace.proj il : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous)
  have hB_pos_sub : B_pos ⊆ cylTubeBig C := inter_subset_left.trans hB_sub
  have hB_ge_sub : B_ge ⊆ cylTubeBig C := inter_subset_left.trans hB_sub
  have hcl_B_pos : closure B_pos ∩ B = B_ge := by
    ext y
    constructor
    · rintro ⟨hycl, hyB⟩
      refine ⟨hyB, ?_⟩
      have hsub : B_pos ⊆ {z : EuclideanSpace ℝ (Fin (d + 2)) | 0 ≤ z il} :=
        fun z hz ↦ (show 0 < z il from hz.2).le
      have hclosed : IsClosed {z : EuclideanSpace ℝ (Fin (d + 2)) | 0 ≤ z il} :=
        isClosed_le continuous_const (EuclideanSpace.proj il :
          EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous
      exact closure_minimal hsub hclosed hycl
    · rintro ⟨hyB, hyge⟩
      have hyge' : 0 ≤ y il := hyge
      refine ⟨?_, hyB⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hdist : dist y y₀ < R := mem_ball.1 hyB
      let δ : ℝ := min (ε / 2) ((R - dist y y₀) / 2)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      let z := y + δ • EuclideanSpace.single il (1 : ℝ)
      refine ⟨z, ⟨?_, ?_⟩, ?_⟩
      · rw [mem_ball]
        calc dist z y₀ ≤ dist z y + dist y y₀ := dist_triangle _ _ _
          _ = δ + dist y y₀ := by
              rw [dist_eq_norm]; simp [z, norm_smul, abs_of_pos hδ]
          _ < R := by have := min_le_right (ε / 2) ((R - dist y y₀) / 2); linarith
      · change 0 < z il
        simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single,
          Pi.single_eq_same, mul_one]
        linarith
      · have hsub' : y - z = (-δ) • EuclideanSpace.single il (1 : ℝ) := by dsimp [z]; module
        rw [dist_eq_norm, hsub']
        simp only [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ, PiLp.norm_single,
          norm_one, mul_one]
        exact (min_le_left _ _).trans_lt (by linarith)
  have hgv₀_cont : ContinuousOn (∇ v₀) B_ge := fun y hy ↦ by
    have h := (hu_cd1 y hy.1 hy.2).continuousAt_fderiv one_ne_zero
    exact ((InnerProductSpace.toDual ℝ _).symm.continuous.continuousAt.comp h).continuousWithinAt
  have hA_cont : ContinuousOn (fun y ↦ matrixBilinearForm (cylA C y)) B_ge :=
    (continuousOn_matrixBilinearForm_cylA C).mono hB_ge_sub
  have hb₀_cont : ContinuousOn b₀ B_ge := continuousOn_pullbackDrift C hB_ge_sub hk_cont
  have hg₀_cont : ContinuousOn g₀ B_ge := continuousOn_pullbackDensity C hB_ge_sub hg_cont
  -- Symmetrized test function `ψ y = φ y + φ (Rl y)` supported in `B`.
  let ψ : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun y ↦ φ y + φ (Rl y)
  have hψ_cd : ContDiff ℝ 1 ψ := hφ.add (hφ.comp Rl.contDiff)
  have hψc : HasCompactSupport ψ := hφc.add (hφc.comp_homeomorph Rl.toHomeomorph)
  have hts_R : tsupport (φ ∘ Rl) ⊆ B := by
    have heq : φ ∘ Rl = φ ∘ reflectCoordAtHomeomorph il 0 := by
      ext y; simp [Rl, reflectCoordAt_zero]
    rw [heq, tsupport_comp_eq_preimage _ (reflectCoordAtHomeomorph il 0)]
    intro y hy
    exact (reflectCoordAt_mem_ball_iff hy₀_last).1 (hφs hy)
  have hψs : tsupport ψ ⊆ B := (tsupport_add (f := φ) (g := φ ∘ Rl)).trans (union_subset hφs hts_R)
  have hgrad_ψ : ∀ y, ∇ ψ y = ∇ φ y + Rl (∇ φ (Rl y)) := fun y ↦ by
    have h1 : HasFDerivAt ψ (fderiv ℝ φ y + fderiv ℝ (φ ∘ Rl) y) y :=
      (hφ.differentiable one_ne_zero y).hasFDerivAt.add
        ((hφ.comp Rl.contDiff).differentiable one_ne_zero y).hasFDerivAt
    have h2 : ∇ (φ ∘ Rl) y = Rl (∇ φ (Rl y)) := by
      have heq : φ ∘ Rl = φ ∘ reflectCoordAt il 0 := by
        ext z; simp [Rl, reflectCoordAt_zero]
      rw [heq, gradient_comp_reflectCoordAt il 0 (hφ.differentiable one_ne_zero) y,
        reflectCoordAt_zero]
    simp only [gradient, h1.fderiv, map_add]
    exact congrArg (∇ φ y + ·) h2
  -- Show integrability on `B_pos` for the symmetrized integrands.
  let F_lhs : EuclideanSpace ℝ (Fin (d + 2)) → ℝ :=
    fun y ↦ matrixBilinearForm (cylA C y) (∇ ψ y) (∇ v₀ y) + ⟪b₀ y, ∇ v₀ y⟫_ℝ * ψ y
  let F_rhs : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun y ↦ g₀ y * ψ y
  have hgψ_cont : Continuous (∇ ψ) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hψ_cd.continuous_fderiv one_ne_zero)
  have hF_lhs_cont : ContinuousOn F_lhs B_ge :=
    ((hA_cont.clm_apply hgψ_cont.continuousOn).clm_apply hgv₀_cont).add
      ((hb₀_cont.inner hgv₀_cont).mul hψ_cd.continuous.continuousOn)
  have hF_rhs_cont : ContinuousOn F_rhs B_ge := hg₀_cont.mul hψ_cd.continuous.continuousOn
  have hsub_cl : tsupport ψ ∩ closure B_pos ⊆ B_ge := fun y ⟨hyψ, hycl⟩ ↦
    hcl_B_pos ▸ ⟨hycl, hψs hyψ⟩
  have hF_lhs_int : IntegrableOn F_lhs B_pos volume :=
    integrableOn_of_continuousOn_inter_compact hB_pos_open.measurableSet hψc.isCompact
      (hF_lhs_cont.mono hsub_cl) fun y _ hy ↦ by
        simp [F_lhs, gradient, fderiv_of_notMem_tsupport ℝ hy, image_eq_zero_of_notMem_tsupport hy]
  have hF_rhs_int : IntegrableOn F_rhs B_pos volume :=
    integrableOn_of_continuousOn_inter_compact hB_pos_open.measurableSet hψc.isCompact
      (hF_rhs_cont.mono hsub_cl) fun y _ hy ↦ by
        simp [F_rhs, image_eq_zero_of_notMem_tsupport hy]
  -- Reduce the integral over `B` to `B_pos` using `setIntegral_split_hyperplane` and `Rl`.
  have hB_pos_pre : reflectCoordAt il 0 ⁻¹' B_pos = B_neg := by
    ext y
    simp only [mem_preimage, B_pos, B_neg, B, il, mem_inter_iff,
      reflectCoordAt_mem_ball_iff hy₀_last]
    change (y ∈ B ∧ 0 < reflectCoordAt il 0 y il) ↔ (y ∈ B ∧ y il < 0)
    rw [reflectCoordAt_apply_self]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  have hL_split : ∫ y in B,
      (matrixBilinearForm (cylAEven C y) (∇ φ y) (∇ v y) + ⟪b_even y, ∇ v y⟫_ℝ * φ y) =
      ∫ y in B_pos, F_lhs y := by
    let I := fun y ↦
      matrixBilinearForm (cylAEven C y) (∇ φ y) (∇ v y) + ⟪b_even y, ∇ v y⟫_ℝ * φ y
    have hI_pos_eq : EqOn I
        (fun y ↦ matrixBilinearForm (cylA C y) (∇ φ y) (∇ v₀ y) + ⟪b₀ y, ∇ v₀ y⟫_ℝ * φ y)
        B_pos := fun y hy ↦ by
      have hypos : 0 < y il := hy.2
      dsimp only [I, b_even]
      rw [cylAEven_eq_cylA C hypos.le, hv_ge y hy.1 hypos.le]
      simp only [hypos.le, ↓reduceIte]
      rfl
    have hI_neg_eq : EqOn (fun y ↦ I (reflectCoordAt il 0 y))
        (fun y ↦ matrixBilinearForm (cylA C y) (Rl (∇ φ (Rl y))) (∇ v₀ y) +
          ⟪b₀ y, ∇ v₀ y⟫_ℝ * φ (Rl y)) B_pos := fun y hy ↦ by
      have hypos : 0 < y il := hy.2
      dsimp only [I, b_even]
      have hyR_B : Rl y ∈ B := by
        simpa [Rl, reflectCoordAt_zero] using hB_sym y hy.1
      have hyR_lt : (Rl y) il < 0 := by
        dsimp only [Rl]; rw [reflectCoordLinear_apply_self]; linarith
      have hR_zero : reflectCoordAt il 0 y = Rl y := reflectCoordAt_zero il y
      rw [hR_zero, cylAEven_reflectCoordLinear_last C, cylAEven_eq_cylA C hypos.le,
        hv_lt _ hyR_B hyR_lt, reflectCoordAt_zero, reflectCoordLinear_involutive]
      simp only [not_le.2 hyR_lt, ↓reduceIte]
      have h1 : matrixBilinearForm (cylA C y) (∇ φ (Rl y)) (Rl (∇ v₀ y)) =
          matrixBilinearForm (cylA C y) (Rl (∇ φ (Rl y))) (∇ v₀ y) := by
        have h := matrixBilinearForm_cylA_reflect_last C (hB_sub hy.1) (∇ φ (Rl y)) (Rl (∇ v₀ y))
        dsimp only [Rl] at h ⊢
        rw [← h, reflectCoordLinear_involutive]
      have h2 : ⟪Rl (b₀ y), Rl (∇ v₀ y)⟫_ℝ = ⟪b₀ y, ∇ v₀ y⟫_ℝ :=
        Rl.inner_map_map (b₀ y) (∇ v₀ y)
      dsimp only [v₀, b₀, Rl] at h1 h2 ⊢
      rw [h1, h2]
    have hI_pos_int : IntegrableOn I B_pos volume := by
      refine (integrableOn_congr_fun hI_pos_eq hB_pos_open.measurableSet).2 ?_
      have hgφ : Continuous (∇ φ) :=
        (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)
      refine integrableOn_of_continuousOn_inter_compact hB_pos_open.measurableSet hφc.isCompact
        (((hA_cont.clm_apply hgφ.continuousOn).clm_apply hgv₀_cont).add
          ((hb₀_cont.inner hgv₀_cont).mul hφ.continuous.continuousOn) |>.mono
          fun y ⟨hyφ, hycl⟩ ↦ hcl_B_pos ▸ ⟨hycl, hφs hyφ⟩)
        fun y _ hy ↦ by
          simp [gradient, fderiv_of_notMem_tsupport ℝ hy, image_eq_zero_of_notMem_tsupport hy]
    have hI_neg_comp_int : IntegrableOn (fun y ↦ I (reflectCoordAt il 0 y)) B_pos volume := by
      refine (integrableOn_congr_fun hI_neg_eq hB_pos_open.measurableSet).2 ?_
      have hgφR : Continuous (fun y ↦ Rl (∇ φ (Rl y))) :=
        Rl.continuous.comp (((InnerProductSpace.toDual ℝ _).symm.continuous.comp
          (hφ.continuous_fderiv one_ne_zero)).comp Rl.continuous)
      have hφRc : HasCompactSupport (φ ∘ Rl) := hφc.comp_homeomorph Rl.toHomeomorph
      refine integrableOn_of_continuousOn_inter_compact hB_pos_open.measurableSet hφRc.isCompact
        (((hA_cont.clm_apply hgφR.continuousOn).clm_apply hgv₀_cont).add
          ((hb₀_cont.inner hgv₀_cont).mul (hφ.continuous.comp Rl.continuous).continuousOn) |>.mono
          fun y ⟨hyφ, hycl⟩ ↦ hcl_B_pos ▸ ⟨hycl, hts_R hyφ⟩)
        fun y _ hy ↦ by
          have hnt : Rl y ∉ tsupport φ := by
            intro hmem
            apply hy
            have heq : φ ∘ Rl = φ ∘ reflectCoordAtHomeomorph il 0 := by
              ext z; simp [Rl, reflectCoordAt_zero]
            rw [heq, tsupport_comp_eq_preimage _ (reflectCoordAtHomeomorph il 0)]
            simpa [reflectCoordAt_zero] using hmem
          simp [gradient, fderiv_of_notMem_tsupport ℝ hnt, image_eq_zero_of_notMem_tsupport hnt]
    have hI_neg_int : IntegrableOn I B_neg volume := by
      have hmp := (measurePreserving_reflectCoordAt il 0).restrict_preimage
        (s := B_neg) (isOpen_ball.inter (isOpen_lt
          (EuclideanSpace.proj il : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous
          continuous_const)).measurableSet
      have hpre' : reflectCoordAt il 0 ⁻¹' B_neg = B_pos := by
        rw [← hB_pos_pre, preimage_preimage]
        simp
      rw [hpre'] at hmp
      exact (hmp.integrable_comp_emb (reflectCoordAtHomeomorph il 0).measurableEmbedding).1
        hI_neg_comp_int
    have hI_int : IntegrableOn I B volume := by
      have hae : (B : Set _) =ᵐ[volume] (B_neg ∪ B_pos : Set _) := by
        rw [ae_eq_set]
        refine ⟨measure_mono_null (fun y hy ↦ ?_) (volume_coord_hyperplane_eq_zero il 0),
          measure_mono_null (fun y hy ↦ by rcases hy.1 with h | h <;> exact absurd h.1 hy.2)
            measure_empty⟩
        rcases lt_trichotomy (y il) 0 with h | h | h
        · exact absurd (Or.inl ⟨hy.1, h⟩) hy.2
        · exact h
        · exact absurd (Or.inr ⟨hy.1, h⟩) hy.2
      exact (integrableOn_congr_set_ae hae).2 (hI_neg_int.union hI_pos_int)
    rw [setIntegral_split_hyperplane isOpen_ball.measurableSet il 0 hI_int]
    change (∫ y in B_neg, I y) + (∫ y in B_pos, I y) = ∫ y in B_pos, F_lhs y
    rw [← hB_pos_pre]
    have hneg_eq : ∫ y in reflectCoordAt il 0 ⁻¹' B_pos, I y =
        ∫ z in B_pos, I (reflectCoordAt il 0 z) := by
      have := setIntegral_comp_reflectCoordAt il 0 hB_pos_open.measurableSet
        (fun z ↦ I (reflectCoordAt il 0 z))
      simpa [reflectCoordAt_involutive] using this
    rw [hneg_eq, add_comm, ← integral_add hI_pos_int hI_neg_comp_int]
    refine setIntegral_congr_fun hB_pos_open.measurableSet fun y hy ↦ ?_
    have e1 := hI_pos_eq hy; have e2 := hI_neg_eq hy; dsimp only at e1 e2
    rw [e1, e2]
    dsimp only [F_lhs, ψ]
    rw [hgrad_ψ y, map_add, add_apply]
    ring
  have hR_split : ∫ y in B, g_even y * φ y = ∫ y in B_pos, F_rhs y := by
    let J := fun y ↦ g_even y * φ y
    have hJ_pos_eq : EqOn J (fun y ↦ g₀ y * φ y) B_pos := fun y hy ↦ by
      have hypos : 0 < y il := hy.2
      dsimp only [J, g_even, g₀]
      simp only [hypos.le, ↓reduceIte]
    have hJ_neg_eq : EqOn (fun y ↦ J (reflectCoordAt il 0 y)) (fun y ↦ g₀ y * φ (Rl y)) B_pos := by
      intro y hy
      have hypos : 0 < y il := hy.2
      have hyR_lt : (Rl y) il < 0 := by
        dsimp only [Rl]; rw [reflectCoordLinear_apply_self]; linarith
      dsimp only [Rl] at hyR_lt
      dsimp only [J, g_even, g₀, Rl]
      rw [reflectCoordAt_zero]
      simp only [not_le.2 hyR_lt, ↓reduceIte, reflectCoordLinear_involutive]
    have hJ_pos_int : IntegrableOn J B_pos volume :=
      (integrableOn_congr_fun hJ_pos_eq hB_pos_open.measurableSet).2 <|
        integrableOn_of_continuousOn_inter_compact hB_pos_open.measurableSet hφc.isCompact
          ((hg₀_cont.mul hφ.continuous.continuousOn).mono
            fun y ⟨hyφ, hycl⟩ ↦ hcl_B_pos ▸ ⟨hycl, hφs hyφ⟩)
          fun y _ hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy]
    have hJ_neg_comp_int : IntegrableOn (fun y ↦ J (reflectCoordAt il 0 y)) B_pos volume := by
      have hφRc : HasCompactSupport (φ ∘ Rl) := hφc.comp_homeomorph Rl.toHomeomorph
      refine (integrableOn_congr_fun hJ_neg_eq hB_pos_open.measurableSet).2 ?_
      refine integrableOn_of_continuousOn_inter_compact hB_pos_open.measurableSet hφRc.isCompact
        ((hg₀_cont.mul (hφ.continuous.comp Rl.continuous).continuousOn).mono
          fun y ⟨hyφ, hycl⟩ ↦ hcl_B_pos ▸ ⟨hycl, hts_R hyφ⟩)
        fun y _ hy ↦ by
          have hnt : Rl y ∉ tsupport φ := fun hmem ↦ hy <| by
            have heq : φ ∘ Rl = φ ∘ reflectCoordAtHomeomorph il 0 := by
              ext z; simp [Rl, reflectCoordAt_zero]
            rw [heq, tsupport_comp_eq_preimage _ (reflectCoordAtHomeomorph il 0)]
            simpa [reflectCoordAt_zero] using hmem
          simp [image_eq_zero_of_notMem_tsupport hnt]
    have hJ_neg_int : IntegrableOn J B_neg volume := by
      have hmp := (measurePreserving_reflectCoordAt il 0).restrict_preimage
        (s := B_neg) (isOpen_ball.inter (isOpen_lt
          (EuclideanSpace.proj il : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous
          continuous_const)).measurableSet
      have hpre' : reflectCoordAt il 0 ⁻¹' B_neg = B_pos := by
        rw [← hB_pos_pre, preimage_preimage]; simp
      rw [hpre'] at hmp
      exact (hmp.integrable_comp_emb (reflectCoordAtHomeomorph il 0).measurableEmbedding).1
        hJ_neg_comp_int
    have hJ_int : IntegrableOn J B volume := by
      have hae : (B : Set _) =ᵐ[volume] (B_neg ∪ B_pos : Set _) := by
        rw [ae_eq_set]
        refine ⟨measure_mono_null (fun y hy ↦ ?_) (volume_coord_hyperplane_eq_zero il 0),
          measure_mono_null (fun y hy ↦ by rcases hy.1 with h | h <;> exact absurd h.1 hy.2)
            measure_empty⟩
        rcases lt_trichotomy (y il) 0 with h | h | h
        · exact absurd (Or.inl ⟨hy.1, h⟩) hy.2
        · exact h
        · exact absurd (Or.inr ⟨hy.1, h⟩) hy.2
      exact (integrableOn_congr_set_ae hae).2 (hJ_neg_int.union hJ_pos_int)
    rw [setIntegral_split_hyperplane isOpen_ball.measurableSet il 0 hJ_int]
    change (∫ y in B_neg, J y) + (∫ y in B_pos, J y) = ∫ y in B_pos, F_rhs y
    rw [← hB_pos_pre]
    have hneg_eq : ∫ y in reflectCoordAt il 0 ⁻¹' B_pos, J y =
        ∫ z in B_pos, J (reflectCoordAt il 0 z) := by
      have := setIntegral_comp_reflectCoordAt il 0 hB_pos_open.measurableSet
        (fun z ↦ J (reflectCoordAt il 0 z))
      simpa [reflectCoordAt_involutive] using this
    rw [hneg_eq, add_comm, ← integral_add hJ_pos_int hJ_neg_comp_int]
    refine setIntegral_congr_fun hB_pos_open.measurableSet fun y hy ↦ ?_
    have e1 := hJ_pos_eq hy; have e2 := hJ_neg_eq hy; dsimp only at e1 e2
    rw [e1, e2]; dsimp only [F_rhs, ψ]; ring
  rw [hL_split, hR_split]
  -- Apply `setIntegral_cylΦ_pullback_weak` on `B_pos` to `ψ_ε(y) = ψ y * cut1D (y il / ε)` and pass
  -- to the limit `ε → 0⁺` via DCT + `tendsto_neumannStrip_zero`.
  let G : EuclideanSpace ℝ (Fin (d + 2)) → ℝ :=
    fun y ↦ |(fderiv ℝ (cylΦ C) y).det| * (∇ v₀ y) il
  have hL_eps : ∀ ε > 0,
      (∫ y in B_pos, F_lhs y * cut1D (y il / ε)) +
        (∫ y in B_pos, ψ y * (ε⁻¹ * deriv cut1D (y il / ε)) * G y * (1 : ℝ)) =
      ∫ y in B_pos, F_rhs y * cut1D (y il / ε) := by
    intro ε hε
    let η : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun y ↦ cut1D (y il / ε)
    have hη_cd : ContDiff ℝ 1 η := contDiff_cut1D_pos il
    let ψ_ε : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun y ↦ ψ y * η y
    have hψ_ε_cd : ContDiff ℝ 1 ψ_ε := hψ_cd.mul hη_cd
    have hψ_ε_c : HasCompactSupport ψ_ε := hψc.mul_right
    have hψ_ε_s : tsupport ψ_ε ⊆ B_pos := by
      intro y hy
      have hyB : y ∈ B := hψs (tsupport_mul_subset_left hy)
      have hyη : y ∈ tsupport η := tsupport_mul_subset_right hy
      have hge : ε / 2 ≤ y il := by
        by_contra hlt
        push Not at hlt
        have hopen : IsOpen {z : EuclideanSpace ℝ (Fin (d + 2)) | z il < ε / 2} :=
          isOpen_lt (EuclideanSpace.proj il :
            EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous continuous_const
        have hdisj : Disjoint (Function.support η) {z | z il < ε / 2} :=
          disjoint_left.2 fun z hz1 hz2 ↦ by
            have hz2' : z il < ε / 2 := hz2
            exact hz1 (cut1D_zero_of_le ((div_le_iff₀ hε).2 (by linarith)))
        exact (hdisj.closure_left hopen).notMem_of_mem_right hlt hyη
      exact ⟨hyB, show 0 < y il by linarith⟩
    have hweak := C.setIntegral_cylΦ_pullback_weak hB_pos_open hB_pos_sub hu_cd2
      (hk_cont.mono (image_mono fun y hy ↦ ⟨hy.1, (show 0 < y il from hy.2).le⟩))
      hpde hψ_ε_cd hψ_ε_c hψ_ε_s
    have h1_int : IntegrableOn (fun y ↦ F_lhs y * η y) B_pos volume := by
      have hmul : IntegrableOn (fun y ↦ η y * F_lhs y) B_pos volume :=
        hF_lhs_int.bdd_mul hη_cd.continuous.aestronglyMeasurable
          (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using abs_cut1D_le_one (y il / ε))
      exact hmul.congr_fun (fun y _ ↦ mul_comm _ _) hB_pos_open.measurableSet
    have h2_int : IntegrableOn
        (fun y ↦ ψ y * (ε⁻¹ * deriv cut1D (y il / ε)) * G y * (1 : ℝ)) B_pos volume := by
      have hG_c : ContinuousOn G B_ge :=
        (continuous_abs.comp_continuousOn
          ((ContinuousLinearMap.contDiff_det (r := 0)).continuous.comp_continuousOn
            (((contDiffOn_cylΦ C).of_le one_le_two).continuousOn_fderiv_of_isOpen
              (isOpen_cylTubeBig C) le_rfl |>.mono hB_ge_sub))).mul
          ((EuclideanSpace.proj il :
            EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous.comp_continuousOn hgv₀_cont)
      have hd_c : Continuous (fun y : EuclideanSpace ℝ (Fin (d + 2)) ↦
          ε⁻¹ * deriv cut1D (y il / ε)) :=
        continuous_const.mul
          (((contDiff_cut1D.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv
            le_rfl).comp ((EuclideanSpace.proj il :
            EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous.div_const ε))
      refine integrableOn_of_continuousOn_inter_compact hB_pos_open.measurableSet hψc.isCompact
        ((((hψ_cd.continuous.mul hd_c).continuousOn.mul hG_c).mul continuousOn_const).mono hsub_cl)
        fun y _ hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy]
    rw [← integral_add h1_int h2_int]
    calc ∫ y in B_pos,
            (F_lhs y * η y + ψ y * (ε⁻¹ * deriv cut1D (y il / ε)) * G y * 1)
        = ∫ y in B_pos,
            (matrixBilinearForm (cylA C y) (∇ ψ_ε y) (∇ v₀ y) +
              ⟪b₀ y, ∇ v₀ y⟫_ℝ * ψ_ε y) := by
          refine setIntegral_congr_fun hB_pos_open.measurableSet fun y hy ↦ ?_
          have hgrad_ε : ∇ ψ_ε y =
              η y • ∇ ψ y + (ψ y * (ε⁻¹ * deriv cut1D (y il / ε))) •
                EuclideanSpace.single il (1 : ℝ) := by
            rw [gradient_mul_eq (hψ_cd.differentiable one_ne_zero y)
              (hη_cd.differentiable one_ne_zero y), gradient_cut1D_pos il ε y, smul_smul]
          rw [hgrad_ε, map_add, add_apply, map_smul, map_smul, smul_apply, smul_apply,
            matrixBilinearForm_cylA_single_last_left C (hB_pos_sub hy)]
          dsimp only [F_lhs, G, ψ_ε, smul_eq_mul]
          ring
      _ = ∫ y in B_pos, g₀ y * ψ_ε y := hweak
      _ = ∫ y in B_pos, F_rhs y * η y := by
          refine setIntegral_congr_fun hB_pos_open.measurableSet fun y _ ↦ ?_
          dsimp only [F_rhs, ψ_ε]; ring
  have hlim_L1 : Tendsto (fun ε : ℝ ↦ ∫ y in B_pos, F_lhs y * cut1D (y il / ε))
      (𝓝[>] 0) (𝓝 (∫ y in B_pos, F_lhs y)) :=
    tendsto_setIntegral_mul_cutoff hB_pos_open.measurableSet hF_lhs_int
      (fun _ _ ↦ (contDiff_cut1D_pos il).continuous)
      (fun _ _ y _ ↦ abs_cut1D_le_one _)
      (fun y hy ↦ tendsto_cut1D_div_one hy.2)
  have hlim_R : Tendsto (fun ε : ℝ ↦ ∫ y in B_pos, F_rhs y * cut1D (y il / ε))
      (𝓝[>] 0) (𝓝 (∫ y in B_pos, F_rhs y)) :=
    tendsto_setIntegral_mul_cutoff hB_pos_open.measurableSet hF_rhs_int
      (fun _ _ ↦ (contDiff_cut1D_pos il).continuous)
      (fun _ _ y _ ↦ abs_cut1D_le_one _)
      (fun y hy ↦ tendsto_cut1D_div_one hy.2)
  have hG_cont_cl : ContinuousOn G (closure B_pos ∩ B) := by
    rw [hcl_B_pos]
    exact (continuous_abs.comp_continuousOn
      ((ContinuousLinearMap.contDiff_det (r := 0)).continuous.comp_continuousOn
        (((contDiffOn_cylΦ C).of_le one_le_two).continuousOn_fderiv_of_isOpen
          (isOpen_cylTubeBig C) le_rfl |>.mono hB_ge_sub))).mul
      ((EuclideanSpace.proj il :
        EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous.comp_continuousOn hgv₀_cont)
  have hlim_strip : Tendsto (fun ε : ℝ ↦
      ∫ y in B_pos, ψ y * (ε⁻¹ * deriv cut1D (y il / ε)) * G y * (1 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_neumannStrip_zero hR il hy₀_last hB_pos_open.measurableSet inter_subset_left
      (fun y hy ↦ by
        have hprojB : WithLp.toLp 2 (fun j ↦ if j = il then (0 : ℝ) else y j) ∈ B := by
          rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
          calc Real.sqrt (∑ j : Fin (d + 2), ‖((WithLp.toLp 2 fun j ↦
                  if j = il then (0 : ℝ) else y j) - y₀) j‖ ^ 2)
              ≤ Real.sqrt (∑ j : Fin (d + 2), ‖(y - y₀) j‖ ^ 2) := by
                refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
                by_cases hji : j = il
                · subst hji
                  dsimp only [il]
                  simp only [PiLp.sub_apply, ↓reduceIte, hy₀_last, sub_zero, norm_zero,
                    zero_pow two_ne_zero]
                  positivity
                · simp [hji]
            _ = dist y y₀ := by rw [dist_eq_norm, EuclideanSpace.norm_eq]
            _ < R := mem_ball.1 hy.1
        have hmem : WithLp.toLp 2 (fun j ↦ if j = il then (0 : ℝ) else y j) ∈ B_ge :=
          ⟨hprojB, by simp⟩
        rw [← hcl_B_pos] at hmem
        exact hmem.1)
      hψ_cd hψc hψs hG_cont_cl
      (fun y hy hyil ↦ by
        rw [hcl_B_pos] at hy
        have h0 : (∇ v₀ y) il = 0 := hneu y hy.1 hyil
        simp [G, h0])
      zero_le_one (fun _ _ _ _ ↦ by simp)
  have hlim_sum : Tendsto (fun ε : ℝ ↦
      (∫ y in B_pos, F_lhs y * cut1D (y il / ε)) +
        (∫ y in B_pos, ψ y * (ε⁻¹ * deriv cut1D (y il / ε)) * G y * (1 : ℝ)))
      (𝓝[>] 0) (𝓝 (∫ y in B_pos, F_lhs y)) := by
    simpa [add_zero] using hlim_L1.add hlim_strip
  have hlim_sum_eq : Tendsto (fun ε : ℝ ↦ ∫ y in B_pos, F_rhs y * cut1D (y il / ε))
      (𝓝[>] 0) (𝓝 (∫ y in B_pos, F_lhs y)) :=
    hlim_sum.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ hL_eps ε hε)
  exact tendsto_nhds_unique hlim_sum_eq hlim_R

/-- **Right-cap odd reflection weak PDE**: on a ball `ball x₀ R` (`R > 0`) centered on
`{x 0 = a}`, suppose `u` is `C¹` at every point of `ball x₀ R ∩ {x 0 ≤ a}`, vanishes on
`ball x₀ R ∩ {x 0 = a}`, is `C²` and solves `stationaryDriftOp k u = g` on
`ball x₀ R ∩ {x 0 < a}`, and `k`, `g` are continuous on `ball x₀ R ∩ {x 0 ≤ a}`. Then for every
`C¹` compactly supported test function `φ` with `tsupport φ ⊆ ball x₀ R`, the odd reflection
`v = oddReflect 0 a u` satisfies the weak divergence-form identity on `ball x₀ R` with principal
matrix `1`, reflected drift `b_odd`, and oddly reflected right-hand side `g_odd`. -/
theorem weakDiv_oddReflect_rightCap {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin (d + 2))} {R a : ℝ}
    (hR : 0 < R) (hx₀_zero : x₀ 0 = a)
    {u g : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    {k : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2))}
    (hu_cd1 : ∀ x ∈ ball x₀ R, x 0 ≤ a → ContDiffAt ℝ 1 u x)
    (hu_cd2 : ContDiffOn ℝ 2 u (ball x₀ R ∩ {x : EuclideanSpace ℝ (Fin (d + 2)) | x 0 < a}))
    (hk_cont : ContinuousOn k (ball x₀ R ∩ {x : EuclideanSpace ℝ (Fin (d + 2)) | x 0 ≤ a}))
    (hg_cont : ContinuousOn g (ball x₀ R ∩ {x : EuclideanSpace ℝ (Fin (d + 2)) | x 0 ≤ a}))
    (hpde : ∀ x ∈ ball x₀ R ∩ {x : EuclideanSpace ℝ (Fin (d + 2)) | x 0 < a},
      stationaryDriftOp k u x = g x)
    (hdir : ∀ x ∈ ball x₀ R, x 0 = a → u x = 0)
    {φ : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ ball x₀ R) :
    let i0 : Fin (d + 2) := 0
    let v := oddReflect i0 a u
    let b_odd := fun x : EuclideanSpace ℝ (Fin (d + 2)) ↦
      if x i0 ≤ a then k x
      else reflectCoordLinear i0 (k (reflectCoordAt i0 a x))
    let g_odd := fun x : EuclideanSpace ℝ (Fin (d + 2)) ↦
      if x i0 ≤ a then g x else -g (reflectCoordAt i0 a x)
    ∫ x in ball x₀ R,
        (matrixBilinearForm (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ) (∇ φ x) (∇ v x) +
          ⟪b_odd x, ∇ v x⟫_ℝ * φ x) =
      ∫ x in ball x₀ R, g_odd x * φ x := by
  intro i0 v b_odd g_odd
  let B := ball x₀ R
  let B_lt := B ∩ {x : EuclideanSpace ℝ (Fin (d + 2)) | x i0 < a}
  let B_gt := B ∩ {x : EuclideanSpace ℝ (Fin (d + 2)) | a < x i0}
  let B_le := B ∩ {x : EuclideanSpace ℝ (Fin (d + 2)) | x i0 ≤ a}
  let R0 := reflectCoordAt i0 a
  let L0 := reflectCoordLinear i0
  have hB_sym : ∀ x ∈ B, R0 x ∈ B := fun x hx ↦ (reflectCoordAt_mem_ball_iff hx₀_zero).2 hx
  obtain ⟨hv_cd, hv_le, hv_gt⟩ := contDiffOn_oddReflect isOpen_ball hB_sym hu_cd1 hdir
  have hB_lt_open : IsOpen B_lt :=
    isOpen_ball.inter (isOpen_lt
      (EuclideanSpace.proj i0 : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous continuous_const)
  have hcl_B_lt : closure B_lt ∩ B = B_le := by
    ext x
    constructor
    · rintro ⟨hxcl, hxB⟩
      refine ⟨hxB, ?_⟩
      have hsub : B_lt ⊆ {z : EuclideanSpace ℝ (Fin (d + 2)) | z i0 ≤ a} :=
        fun z hz ↦ (show z i0 < a from hz.2).le
      have hclosed : IsClosed {z : EuclideanSpace ℝ (Fin (d + 2)) | z i0 ≤ a} :=
        isClosed_le (EuclideanSpace.proj i0 : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous
          continuous_const
      exact closure_minimal hsub hclosed hxcl
    · rintro ⟨hxB, hxle⟩
      have hxle' : x i0 ≤ a := hxle
      refine ⟨?_, hxB⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hdist : dist x x₀ < R := mem_ball.1 hxB
      let δ : ℝ := min (ε / 2) ((R - dist x x₀) / 2)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      let z := x - δ • EuclideanSpace.single i0 (1 : ℝ)
      refine ⟨z, ⟨?_, ?_⟩, ?_⟩
      · rw [mem_ball]
        calc dist z x₀ ≤ dist z x + dist x x₀ := dist_triangle _ _ _
          _ = δ + dist x x₀ := by
              have hsub' : z - x = (-δ) • EuclideanSpace.single i0 (1 : ℝ) := by
                dsimp [z]; module
              rw [dist_eq_norm, hsub']
              simp [norm_smul, abs_of_pos hδ]
          _ < R := by have := min_le_right (ε / 2) ((R - dist x x₀) / 2); linarith
      · change z i0 < a
        simp only [z, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single,
          Pi.single_eq_same, mul_one]
        linarith
      · have hsub' : x - z = δ • EuclideanSpace.single i0 (1 : ℝ) := by dsimp [z]; module
        rw [dist_eq_norm, hsub']
        simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hδ, PiLp.norm_single, norm_one, mul_one]
        exact (min_le_left _ _).trans_lt (by linarith)
  have hgu_cont : ContinuousOn (∇ u) B_le := fun x hx ↦ by
    have h := (hu_cd1 x hx.1 hx.2).continuousAt_fderiv one_ne_zero
    exact ((InnerProductSpace.toDual ℝ _).symm.continuous.continuousAt.comp h).continuousWithinAt
  -- Antisymmetrized test function `ψ x = φ x - φ (R0 x)` vanishing on `{x i0 = a}`.
  let ψ : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun x ↦ φ x - φ (R0 x)
  have hψ_cd : ContDiff ℝ 1 ψ := hφ.sub (hφ.comp ((contDiff_reflectCoordAt i0 a).of_le (by simp)))
  have hψc : HasCompactSupport ψ :=
    hφc.sub (hφc.comp_homeomorph (reflectCoordAtHomeomorph i0 a))
  have hts_R : tsupport (φ ∘ R0) ⊆ B := by
    have heq : φ ∘ R0 = φ ∘ reflectCoordAtHomeomorph i0 a := rfl
    rw [heq, tsupport_comp_eq_preimage _ (reflectCoordAtHomeomorph i0 a)]
    intro x hx; exact (reflectCoordAt_mem_ball_iff hx₀_zero).1 (hφs hx)
  have hψs : tsupport ψ ⊆ B := (tsupport_sub (f := φ) (g := φ ∘ R0)).trans (union_subset hφs hts_R)
  have hψ0 : ∀ x ∈ B, x i0 = a → ψ x = 0 := fun x _ hx0 ↦ by
    dsimp only [ψ, R0]; rw [reflectCoordAt_eq_self hx0, sub_self]
  have hgrad_ψ : ∀ x, ∇ ψ x = ∇ φ x - L0 (∇ φ (R0 x)) := fun x ↦ by
    have h1 : HasFDerivAt ψ (fderiv ℝ φ x - fderiv ℝ (φ ∘ R0) x) x :=
      (hφ.differentiable one_ne_zero x).hasFDerivAt.sub
        ((hφ.comp ((contDiff_reflectCoordAt i0 a).of_le (by simp))).differentiable
          one_ne_zero x).hasFDerivAt
    have h2 : ∇ (φ ∘ R0) x = L0 (∇ φ (R0 x)) :=
      gradient_comp_reflectCoordAt i0 a (hφ.differentiable one_ne_zero) x
    simp only [gradient, h1.fderiv, map_sub]
    exact congrArg (∇ φ x - ·) h2
  let F_lhs : EuclideanSpace ℝ (Fin (d + 2)) → ℝ :=
    fun x ↦ ⟪∇ ψ x, ∇ u x⟫_ℝ + ⟪k x, ∇ u x⟫_ℝ * ψ x
  let F_rhs : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun x ↦ g x * ψ x
  have hgψ_cont : Continuous (∇ ψ) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hψ_cd.continuous_fderiv one_ne_zero)
  have hsub_cl : tsupport ψ ∩ closure B_lt ⊆ B_le := fun x ⟨hxψ, hxcl⟩ ↦
    hcl_B_lt ▸ ⟨hxcl, hψs hxψ⟩
  have hF_lhs_int : IntegrableOn F_lhs B_lt volume :=
    integrableOn_of_continuousOn_inter_compact hB_lt_open.measurableSet hψc.isCompact
      (((hgψ_cont.continuousOn.inner hgu_cont).add
        ((hk_cont.inner hgu_cont).mul hψ_cd.continuous.continuousOn)).mono hsub_cl)
      fun x _ hx ↦ by
        simp [F_lhs, gradient, fderiv_of_notMem_tsupport ℝ hx, image_eq_zero_of_notMem_tsupport hx]
  have hF_rhs_int : IntegrableOn F_rhs B_lt volume :=
    integrableOn_of_continuousOn_inter_compact hB_lt_open.measurableSet hψc.isCompact
      ((hg_cont.mul hψ_cd.continuous.continuousOn).mono hsub_cl)
      fun x _ hx ↦ by simp [F_rhs, image_eq_zero_of_notMem_tsupport hx]
  have hB_lt_pre : R0 ⁻¹' B_lt = B_gt := by
    ext x
    simp only [mem_preimage, B_lt, B_gt, B, i0, mem_inter_iff, R0,
      reflectCoordAt_mem_ball_iff hx₀_zero]
    change (x ∈ B ∧ reflectCoordAt i0 a x i0 < a) ↔ (x ∈ B ∧ a < x i0)
    rw [reflectCoordAt_apply_self]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  have hL_split : ∫ x in B,
      (matrixBilinearForm (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ) (∇ φ x) (∇ v x) +
        ⟪b_odd x, ∇ v x⟫_ℝ * φ x) = ∫ x in B_lt, F_lhs x := by
    let I := fun x ↦ ⟪∇ φ x, ∇ v x⟫_ℝ + ⟪b_odd x, ∇ v x⟫_ℝ * φ x
    have hI_eq_mat : ∀ x,
        matrixBilinearForm (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ) (∇ φ x) (∇ v x) +
          ⟪b_odd x, ∇ v x⟫_ℝ * φ x = I x := fun x ↦ by
      dsimp only [I]; rw [matrixBilinearForm_one_eq_inner]
    simp_rw [hI_eq_mat]
    have hI_lt_eq : EqOn I (fun x ↦ ⟪∇ φ x, ∇ u x⟫_ℝ + ⟪k x, ∇ u x⟫_ℝ * φ x) B_lt :=
      fun x hx ↦ by
        have hxlt : x i0 < a := hx.2
        dsimp only [I, b_odd]; rw [hv_le x hx.1 hxlt.le]; simp [hxlt.le]
    have hI_gt_eq : EqOn (fun x ↦ I (R0 x))
        (fun x ↦ -(⟪L0 (∇ φ (R0 x)), ∇ u x⟫_ℝ + ⟪k x, ∇ u x⟫_ℝ * φ (R0 x))) B_lt := by
      intro x hx
      have hxlt : x i0 < a := hx.2
      dsimp only [I, b_odd]
      have hxR_B : R0 x ∈ B := hB_sym x hx.1
      have hxR_gt : a < (R0 x) i0 := by
        dsimp only [R0]; rw [reflectCoordAt_apply_self]; linarith
      rw [hv_gt _ hxR_B hxR_gt, reflectCoordAt_involutive]
      simp only [not_le.2 hxR_gt, ↓reduceIte]
      rw [inner_neg_right, inner_neg_right, ← inner_reflectCoordLinear_left,
        LinearIsometryEquiv.inner_map_map]
      ring
    have hI_lt_int : IntegrableOn I B_lt volume := by
      refine (integrableOn_congr_fun hI_lt_eq hB_lt_open.measurableSet).2 ?_
      have hgφ : Continuous (∇ φ) :=
        (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)
      refine integrableOn_of_continuousOn_inter_compact hB_lt_open.measurableSet hφc.isCompact
        (((hgφ.continuousOn.inner hgu_cont).add
          ((hk_cont.inner hgu_cont).mul hφ.continuous.continuousOn)).mono
          fun x ⟨hxφ, hxcl⟩ ↦ hcl_B_lt ▸ ⟨hxcl, hφs hxφ⟩)
        fun x _ hx ↦ by
          simp [gradient, fderiv_of_notMem_tsupport ℝ hx, image_eq_zero_of_notMem_tsupport hx]
    have hI_gt_comp_int : IntegrableOn (fun x ↦ I (R0 x)) B_lt volume := by
      refine (integrableOn_congr_fun hI_gt_eq hB_lt_open.measurableSet).2 ?_
      have hgφR : Continuous (fun x ↦ L0 (∇ φ (R0 x))) :=
        L0.continuous.comp (((InnerProductSpace.toDual ℝ _).symm.continuous.comp
          (hφ.continuous_fderiv one_ne_zero)).comp (contDiff_reflectCoordAt i0 a).continuous)
      have hφRc : HasCompactSupport (φ ∘ R0) :=
        hφc.comp_homeomorph (reflectCoordAtHomeomorph i0 a)
      refine integrableOn_of_continuousOn_inter_compact hB_lt_open.measurableSet hφRc.isCompact
        ((((hgφR.continuousOn.inner hgu_cont).add
          ((hk_cont.inner hgu_cont).mul
            (hφ.continuous.comp (contDiff_reflectCoordAt i0 a).continuous).continuousOn)).neg).mono
          fun x ⟨hxφ, hxcl⟩ ↦ hcl_B_lt ▸ ⟨hxcl, hts_R hxφ⟩)
        fun x _ hx ↦ by
          have hnt : R0 x ∉ tsupport φ := fun hmem ↦ hx <| by
            have heq : φ ∘ R0 = φ ∘ reflectCoordAtHomeomorph i0 a := rfl
            rw [heq, tsupport_comp_eq_preimage _ (reflectCoordAtHomeomorph i0 a)]
            exact hmem
          simp [gradient, fderiv_of_notMem_tsupport ℝ hnt, image_eq_zero_of_notMem_tsupport hnt]
    have hI_gt_int : IntegrableOn I B_gt volume := by
      have hmp := (measurePreserving_reflectCoordAt i0 a).restrict_preimage
        (s := B_gt) (isOpen_ball.inter (isOpen_lt continuous_const
          (EuclideanSpace.proj i0 :
            EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous)).measurableSet
      have hpre' : R0 ⁻¹' B_gt = B_lt := by
        rw [← hB_lt_pre, preimage_preimage]; simp [R0, reflectCoordAt_involutive]
      rw [hpre'] at hmp
      exact (hmp.integrable_comp_emb (reflectCoordAtHomeomorph i0 a).measurableEmbedding).1
        hI_gt_comp_int
    have hI_int : IntegrableOn I B volume := by
      have hae : (B : Set _) =ᵐ[volume] (B_lt ∪ B_gt : Set _) := by
        rw [ae_eq_set]
        refine ⟨measure_mono_null (fun x hx ↦ ?_) (volume_coord_hyperplane_eq_zero i0 a),
          measure_mono_null (fun x hx ↦ by rcases hx.1 with h | h <;> exact absurd h.1 hx.2)
            measure_empty⟩
        rcases lt_trichotomy (x i0) a with h | h | h
        · exact absurd (Or.inl ⟨hx.1, h⟩) hx.2
        · exact h
        · exact absurd (Or.inr ⟨hx.1, h⟩) hx.2
      exact (integrableOn_congr_set_ae hae).2 (hI_lt_int.union hI_gt_int)
    rw [setIntegral_split_hyperplane isOpen_ball.measurableSet i0 a hI_int]
    change (∫ x in B_lt, I x) + (∫ x in B_gt, I x) = ∫ x in B_lt, F_lhs x
    rw [← hB_lt_pre]
    have hgt_eq : ∫ x in R0 ⁻¹' B_lt, I x = ∫ z in B_lt, I (R0 z) := by
      have := setIntegral_comp_reflectCoordAt i0 a hB_lt_open.measurableSet (fun z ↦ I (R0 z))
      simpa [R0, reflectCoordAt_involutive] using this
    rw [hgt_eq, ← integral_add hI_lt_int hI_gt_comp_int]
    refine setIntegral_congr_fun hB_lt_open.measurableSet fun x hx ↦ ?_
    have e1 := hI_lt_eq hx; have e2 := hI_gt_eq hx; dsimp only at e1 e2
    rw [e1, e2]
    dsimp only [F_lhs, ψ]
    rw [hgrad_ψ x, inner_sub_left]
    ring
  have hR_split : ∫ x in B, g_odd x * φ x = ∫ x in B_lt, F_rhs x := by
    let J := fun x ↦ g_odd x * φ x
    have hJ_lt_eq : EqOn J (fun x ↦ g x * φ x) B_lt := fun x hx ↦ by
      have hxlt : x i0 < a := hx.2
      dsimp only [J, g_odd]; simp only [hxlt.le, ↓reduceIte]
    have hJ_gt_eq : EqOn (fun x ↦ J (R0 x)) (fun x ↦ -(g x * φ (R0 x))) B_lt := by
      intro x hx
      have hxlt : x i0 < a := hx.2
      have hxR_gt : a < (R0 x) i0 := by
        dsimp only [R0]; rw [reflectCoordAt_apply_self]; linarith
      dsimp only [J, g_odd]
      simp only [not_le.2 hxR_gt, ↓reduceIte, R0, reflectCoordAt_involutive]
      ring
    have hJ_lt_int : IntegrableOn J B_lt volume :=
      (integrableOn_congr_fun hJ_lt_eq hB_lt_open.measurableSet).2 <|
        integrableOn_of_continuousOn_inter_compact hB_lt_open.measurableSet hφc.isCompact
          ((hg_cont.mul hφ.continuous.continuousOn).mono
            fun x ⟨hxφ, hxcl⟩ ↦ show x ∈ B_le from hcl_B_lt ▸ ⟨hxcl, hφs hxφ⟩)
          fun x _ hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
    have hJ_gt_comp_int : IntegrableOn (fun x ↦ J (R0 x)) B_lt volume := by
      have hφRc : HasCompactSupport (φ ∘ R0) :=
        hφc.comp_homeomorph (reflectCoordAtHomeomorph i0 a)
      refine (integrableOn_congr_fun hJ_gt_eq hB_lt_open.measurableSet).2 ?_
      refine integrableOn_of_continuousOn_inter_compact hB_lt_open.measurableSet hφRc.isCompact
        (((hg_cont.mul (hφ.continuous.comp
            (contDiff_reflectCoordAt i0 a).continuous).continuousOn).neg).mono
          fun x ⟨hxφ, hxcl⟩ ↦ show x ∈ B_le from hcl_B_lt ▸ ⟨hxcl, hts_R hxφ⟩)
        fun x _ hx ↦ by
          have hnt : R0 x ∉ tsupport φ := fun hmem ↦ hx <| by
            have heq : φ ∘ R0 = φ ∘ reflectCoordAtHomeomorph i0 a := rfl
            rw [heq, tsupport_comp_eq_preimage _ (reflectCoordAtHomeomorph i0 a)]
            exact hmem
          simp [image_eq_zero_of_notMem_tsupport hnt]
    have hJ_gt_int : IntegrableOn J B_gt volume := by
      have hmp := (measurePreserving_reflectCoordAt i0 a).restrict_preimage
        (s := B_gt) (isOpen_ball.inter (isOpen_lt continuous_const
          (EuclideanSpace.proj i0 :
            EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous)).measurableSet
      have hpre' : R0 ⁻¹' B_gt = B_lt := by
        rw [← hB_lt_pre, preimage_preimage]; simp [R0, reflectCoordAt_involutive]
      rw [hpre'] at hmp
      exact (hmp.integrable_comp_emb (reflectCoordAtHomeomorph i0 a).measurableEmbedding).1
        hJ_gt_comp_int
    have hJ_int : IntegrableOn J B volume := by
      have hae : (B : Set _) =ᵐ[volume] (B_lt ∪ B_gt : Set _) := by
        rw [ae_eq_set]
        refine ⟨measure_mono_null (fun x hx ↦ ?_) (volume_coord_hyperplane_eq_zero i0 a),
          measure_mono_null (fun x hx ↦ by rcases hx.1 with h | h <;> exact absurd h.1 hx.2)
            measure_empty⟩
        rcases lt_trichotomy (x i0) a with h | h | h
        · exact absurd (Or.inl ⟨hx.1, h⟩) hx.2
        · exact h
        · exact absurd (Or.inr ⟨hx.1, h⟩) hx.2
      exact (integrableOn_congr_set_ae hae).2 (hJ_lt_int.union hJ_gt_int)
    rw [setIntegral_split_hyperplane isOpen_ball.measurableSet i0 a hJ_int]
    change (∫ x in B_lt, J x) + (∫ x in B_gt, J x) = ∫ x in B_lt, F_rhs x
    rw [← hB_lt_pre]
    have hgt_eq : ∫ x in R0 ⁻¹' B_lt, J x = ∫ z in B_lt, J (R0 z) := by
      have := setIntegral_comp_reflectCoordAt i0 a hB_lt_open.measurableSet (fun z ↦ J (R0 z))
      simpa [R0, reflectCoordAt_involutive] using this
    rw [hgt_eq, ← integral_add hJ_lt_int hJ_gt_comp_int]
    refine setIntegral_congr_fun hB_lt_open.measurableSet fun x hx ↦ ?_
    have e1 := hJ_lt_eq hx; have e2 := hJ_gt_eq hx; dsimp only at e1 e2
    rw [e1, e2]; dsimp only [F_rhs, ψ]; ring
  rw [hL_split, hR_split]
  -- Apply `setIntegral_stationaryDriftOp_weak` to `ψ_ε(x) = ψ x * cut1D ((a - x 0) / ε)` on `B_lt`
  -- and pass to the limit `ε → 0⁺` via DCT + `tendsto_dirichletStrip_zero`.
  let H : ℝ → EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun _ x ↦ -((∇ u x) i0)
  have hL_eps : ∀ ε > 0,
      (∫ x in B_lt, F_lhs x * cut1D ((a - x i0) / ε)) +
        (∫ x in B_lt, ψ x * (ε⁻¹ * deriv cut1D ((a - x i0) / ε)) * H ε x) =
      ∫ x in B_lt, F_rhs x * cut1D ((a - x i0) / ε) := by
    intro ε hε
    let η : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun x ↦ cut1D ((a - x i0) / ε)
    have hη_cd : ContDiff ℝ 1 η := contDiff_cut1D_neg i0 a
    let ψ_ε : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun x ↦ ψ x * η x
    have hψ_ε_cd : ContDiff ℝ 1 ψ_ε := hψ_cd.mul hη_cd
    have hψ_ε_c : HasCompactSupport ψ_ε := hψc.mul_right
    have hψ_ε_s : tsupport ψ_ε ⊆ B_lt := by
      intro x hx
      have hxB : x ∈ B := hψs (tsupport_mul_subset_left hx)
      have hxη : x ∈ tsupport η := tsupport_mul_subset_right hx
      have hle : x i0 ≤ a - ε / 2 := by
        by_contra hgt
        push Not at hgt
        have hopen : IsOpen {z : EuclideanSpace ℝ (Fin (d + 2)) | a - ε / 2 < z i0} :=
          isOpen_lt continuous_const
            (EuclideanSpace.proj i0 : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous
        have hdisj : Disjoint (Function.support η) {z | a - ε / 2 < z i0} :=
          disjoint_left.2 fun z hz1 hz2 ↦ by
            have hz2' : a - ε / 2 < z i0 := hz2
            exact hz1 (cut1D_zero_of_le ((div_le_iff₀ hε).2 (by linarith)))
        exact (hdisj.closure_left hopen).notMem_of_mem_right hgt hxη
      exact ⟨hxB, show x i0 < a by linarith⟩
    have hweak := setIntegral_stationaryDriftOp_weak hB_lt_open hu_cd2
      (hk_cont.mono fun x hx ↦ ⟨hx.1, (show x i0 < a from hx.2).le⟩) hpde hψ_ε_cd hψ_ε_c hψ_ε_s
    have h1_int : IntegrableOn (fun x ↦ F_lhs x * η x) B_lt volume := by
      have hmul : IntegrableOn (fun x ↦ η x * F_lhs x) B_lt volume :=
        hF_lhs_int.bdd_mul hη_cd.continuous.aestronglyMeasurable
          (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using abs_cut1D_le_one ((a - x i0) / ε))
      exact hmul.congr_fun (fun x _ ↦ mul_comm _ _) hB_lt_open.measurableSet
    have h2_int : IntegrableOn
        (fun x ↦ ψ x * (ε⁻¹ * deriv cut1D ((a - x i0) / ε)) * H ε x) B_lt volume := by
      have hd_c : Continuous (fun x : EuclideanSpace ℝ (Fin (d + 2)) ↦
          ε⁻¹ * deriv cut1D ((a - x i0) / ε)) :=
        continuous_const.mul
          (((contDiff_cut1D.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv
            le_rfl).comp ((continuous_const.sub
            (EuclideanSpace.proj i0 : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous).div_const
            ε))
      have hH_c : ContinuousOn (H ε) B_le :=
        ((EuclideanSpace.proj i0 :
          EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous.comp_continuousOn hgu_cont).neg
      refine integrableOn_of_continuousOn_inter_compact hB_lt_open.measurableSet hψc.isCompact
        (((hψ_cd.continuous.mul hd_c).continuousOn.mul hH_c).mono hsub_cl)
        fun x _ hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
    rw [← integral_add h1_int h2_int]
    calc ∫ x in B_lt,
            (F_lhs x * η x + ψ x * (ε⁻¹ * deriv cut1D ((a - x i0) / ε)) * H ε x)
        = ∫ x in B_lt, (⟪∇ ψ_ε x, ∇ u x⟫_ℝ + ⟪k x, ∇ u x⟫_ℝ * ψ_ε x) := by
          refine setIntegral_congr_fun hB_lt_open.measurableSet fun x _ ↦ ?_
          have hgrad_ε : ∇ ψ_ε x =
              η x • ∇ ψ x + (ψ x * (-(ε⁻¹ * deriv cut1D ((a - x i0) / ε)))) •
                EuclideanSpace.single i0 (1 : ℝ) := by
            rw [gradient_mul_eq (hψ_cd.differentiable one_ne_zero x)
              (hη_cd.differentiable one_ne_zero x), gradient_cut1D_neg i0 a ε x, smul_smul]
          rw [hgrad_ε, inner_add_left, inner_smul_left, inner_smul_left,
            EuclideanSpace.inner_single_left]
          simp only [F_lhs, H, ψ_ε, starRingEnd_apply, star_trivial, one_mul]
          ring
      _ = ∫ x in B_lt, g x * ψ_ε x := hweak
      _ = ∫ x in B_lt, F_rhs x * η x := by
          refine setIntegral_congr_fun hB_lt_open.measurableSet fun x _ ↦ ?_
          dsimp only [F_rhs, ψ_ε]; ring
  have hlim_L1 : Tendsto (fun ε : ℝ ↦ ∫ x in B_lt, F_lhs x * cut1D ((a - x i0) / ε))
      (𝓝[>] 0) (𝓝 (∫ x in B_lt, F_lhs x)) :=
    tendsto_setIntegral_mul_cutoff hB_lt_open.measurableSet hF_lhs_int
      (fun _ _ ↦ (contDiff_cut1D_neg i0 a).continuous)
      (fun _ _ x _ ↦ abs_cut1D_le_one _)
      (fun x hx ↦ tendsto_cut1D_div_one (sub_pos.2 hx.2))
  have hlim_R : Tendsto (fun ε : ℝ ↦ ∫ x in B_lt, F_rhs x * cut1D ((a - x i0) / ε))
      (𝓝[>] 0) (𝓝 (∫ x in B_lt, F_rhs x)) :=
    tendsto_setIntegral_mul_cutoff hB_lt_open.measurableSet hF_rhs_int
      (fun _ _ ↦ (contDiff_cut1D_neg i0 a).continuous)
      (fun _ _ x _ ↦ abs_cut1D_le_one _)
      (fun x hx ↦ tendsto_cut1D_div_one (sub_pos.2 hx.2))
  obtain ⟨M_H0, hM_H0⟩ := (hψc.isCompact.inter_right isClosed_closure).exists_bound_of_continuousOn
    (((EuclideanSpace.proj i0 : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous.comp_continuousOn
      hgu_cont).neg.mono hsub_cl)
  have hlim_strip : Tendsto (fun ε : ℝ ↦
      ∫ x in B_lt, ψ x * (ε⁻¹ * deriv cut1D ((a - x i0) / ε)) * H ε x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_dirichletStrip_zero hR i0 a hB_lt_open.measurableSet inter_subset_left
      hψ_cd hψc hψs hψ0 (le_max_right M_H0 0) fun _ _ x ⟨hxlt, hxψ⟩ ↦ by
        have h := hM_H0 x ⟨hxψ, subset_closure hxlt⟩
        have hle : |H 0 x| ≤ M_H0 := by simpa [H, Real.norm_eq_abs] using h
        exact hle.trans (le_max_left M_H0 0)
  have hlim_sum : Tendsto (fun ε : ℝ ↦
      (∫ x in B_lt, F_lhs x * cut1D ((a - x i0) / ε)) +
        (∫ x in B_lt, ψ x * (ε⁻¹ * deriv cut1D ((a - x i0) / ε)) * H ε x))
      (𝓝[>] 0) (𝓝 (∫ x in B_lt, F_lhs x)) := by
    simpa [add_zero] using hlim_L1.add hlim_strip
  have hlim_sum_eq : Tendsto (fun ε : ℝ ↦ ∫ x in B_lt, F_rhs x * cut1D ((a - x i0) / ε))
      (𝓝[>] 0) (𝓝 (∫ x in B_lt, F_lhs x)) :=
    hlim_sum.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ hL_eps ε hε)
  exact tendsto_nhds_unique hlim_sum_eq hlim_R

end ReflectedWeakPDE

end TauCeti.PDE
