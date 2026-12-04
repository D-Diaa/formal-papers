module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HalfCylinder.BoundaryReflection

import PaperLib.Analysis.NonlinearParabolicRegularity.HalfCylinder.StripCutoffs
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Corner Reflected Weak Divergence-Form PDE on Balls

Establishes `PDE.CornerWeak.CrossFermiChart.weakDiv_cornerReflect`: on a ball centered on the
corner `{y_0 = a, y_{last} = 0}` inside a cylindrical Fermi chart, the double even-odd reflection
`cornerReflect a (u ∘ C.cylΦ)` solves a weak divergence-form PDE with principal matrix `C.cylAEven`
and quadrant-reflected drift and right-hand side.

## Main declarations

* `PDE.CornerWeak.CrossFermiChart.weakDiv_cornerReflect`: weak divergence-form PDE for the corner
  even-odd reflection `cornerReflect a (u ∘ C.cylΦ)` on a ball `ball y₀ R ⊆ C.cylTubeBig`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Matrix NNReal

namespace PDE.CornerWeak

open TauCeti TauCeti.PDE PaperLib.Analysis.PDE PaperLib.Analysis.PDE.CrossFermiChart

section CornerWeakPDE

/-- **Corner Fermi reflected weak PDE**: on a ball `B = ball y₀ R ⊆ C.cylTubeBig` centered on the
corner `{y_0 = a, y_{last} = 0}`, if `u` solves `stationaryDriftOp k u = g` classically on the
image of the open quadrant `{y_0 < a, y_{last} > 0}` with `u ∘ C.cylΦ` of class `C¹` on the closed
quadrant, `k` and `g` continuous on its image, Dirichlet data `u ∘ C.cylΦ = 0` on
`{y_0 = a, y_{last} ≥ 0}`, and Neumann data `(∇ (u ∘ C.cylΦ))_{last} = 0` on
`{y_0 ≤ a, y_{last} = 0}`, then `v = cornerReflect a (u ∘ C.cylΦ)` solves the weak divergence-form
PDE on `B` with principal matrix `C.cylAEven` and quadrant-reflected drift `b_cor` and forcing
`g_cor` against every compactly supported `C¹` test function `φ` with `tsupport φ ⊆ B`. -/
theorem CrossFermiChart.weakDiv_cornerReflect {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))} {y₀_cross : EuclideanSpace ℝ (Fin (d + 1))}
    (C : CrossFermiChart Ω y₀_cross) {y₀ : EuclideanSpace ℝ (Fin (d + 2))} {R a : ℝ} (hR : 0 < R)
    (hy₀_zero : y₀ 0 = a) (hy₀_last : y₀ (Fin.last (d + 1)) = 0)
    (hB_sub : ball y₀ R ⊆ cylTubeBig C)
    {u g : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    {k : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2))}
    (hu_cd1 : ∀ y ∈ ball y₀ R, y 0 ≤ a → 0 ≤ y (Fin.last (d + 1)) →
      ContDiffAt ℝ 1 (u ∘ cylΦ C) y)
    (hu_cd2 : ContDiffOn ℝ 2 u (cylΦ C '' (ball y₀ R ∩
      {y : EuclideanSpace ℝ (Fin (d + 2)) | y 0 < a ∧ 0 < y (Fin.last (d + 1))})))
    (hk_cont : ContinuousOn k (cylΦ C '' (ball y₀ R ∩
      {y : EuclideanSpace ℝ (Fin (d + 2)) | y 0 ≤ a ∧ 0 ≤ y (Fin.last (d + 1))})))
    (hg_cont : ContinuousOn g (cylΦ C '' (ball y₀ R ∩
      {y : EuclideanSpace ℝ (Fin (d + 2)) | y 0 ≤ a ∧ 0 ≤ y (Fin.last (d + 1))})))
    (hpde : ∀ x ∈ cylΦ C '' (ball y₀ R ∩
      {y : EuclideanSpace ℝ (Fin (d + 2)) | y 0 < a ∧ 0 < y (Fin.last (d + 1))}),
      stationaryDriftOp k u x = g x)
    (hdir : ∀ y ∈ ball y₀ R, y 0 = a → 0 ≤ y (Fin.last (d + 1)) → (u ∘ cylΦ C) y = 0)
    (hneu : ∀ y ∈ ball y₀ R, y 0 ≤ a → y (Fin.last (d + 1)) = 0 →
      (∇ (u ∘ cylΦ C) y) (Fin.last (d + 1)) = 0)
    {φ : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ ball y₀ R) :
    let i0 : Fin (d + 2) := 0
    let il : Fin (d + 2) := Fin.last (d + 1)
    let v := cornerReflect a (u ∘ cylΦ C)
    let b0 := pullbackDrift (cylΦ C) k
    let g0 := pullbackDensity (cylΦ C) g
    let b_cor := fun y : EuclideanSpace ℝ (Fin (d + 2)) ↦
      if y i0 ≤ a then
        if 0 ≤ y il then b0 y else reflectCoordLinear il (b0 (reflectCoordLinear il y))
      else
        if 0 ≤ y il then reflectCoordLinear i0 (b0 (reflectCoordAt i0 a y))
        else reflectCoordLinear i0 (reflectCoordLinear il
          (b0 (reflectCoordLinear il (reflectCoordAt i0 a y))))
    let g_cor := fun y : EuclideanSpace ℝ (Fin (d + 2)) ↦
      if y i0 ≤ a then
        if 0 ≤ y il then g0 y else g0 (reflectCoordLinear il y)
      else
        if 0 ≤ y il then -g0 (reflectCoordAt i0 a y)
        else -g0 (reflectCoordLinear il (reflectCoordAt i0 a y))
    ∫ y in ball y₀ R,
        (matrixBilinearForm (cylAEven C y) (∇ φ y) (∇ v y) + ⟪b_cor y, ∇ v y⟫_ℝ * φ y) =
      ∫ y in ball y₀ R, g_cor y * φ y := by
  intro i0 il v b0 g0 b_cor g_cor
  have hne : i0 ≠ il := by intro h; have := congrArg Fin.val h; simp [i0, il, Fin.val_last] at this
  let B := ball y₀ R
  let R0 := reflectCoordAt i0 a
  let Rl := reflectCoordLinear il
  let L0 := reflectCoordLinear i0
  let v₀ := u ∘ cylΦ C
  let Q1 := B ∩ {y : EuclideanSpace ℝ (Fin (d + 2)) | y i0 < a ∧ 0 < y il}
  let Q1_cl := B ∩ {y : EuclideanSpace ℝ (Fin (d + 2)) | y i0 ≤ a ∧ 0 ≤ y il}
  let B_lt := B ∩ {y : EuclideanSpace ℝ (Fin (d + 2)) | y i0 < a}
  let B_gt := B ∩ {y : EuclideanSpace ℝ (Fin (d + 2)) | a < y i0}
  have hB_R0 : ∀ y ∈ B, R0 y ∈ B := fun y hy ↦ (reflectCoordAt_mem_ball_iff hy₀_zero).2 hy
  have hB_Rl : ∀ y ∈ B, Rl y ∈ B := fun y hy ↦ by
    have h := (reflectCoordAt_mem_ball_iff hy₀_last).2 hy
    rwa [reflectCoordAt_zero] at h
  obtain ⟨hv_cd, hv_q1, hv_q2, hv_q3, hv_q4⟩ :=
    contDiffOn_cornerReflect isOpen_ball hB_Rl hB_R0 hu_cd1 hdir hneu
  have hQ1_open : IsOpen Q1 :=
    isOpen_ball.inter ((isOpen_lt
      (EuclideanSpace.proj i0 : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous
      continuous_const).inter
      (isOpen_lt continuous_const
        (EuclideanSpace.proj il : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous))
  have hQ1_sub : Q1 ⊆ cylTubeBig C := inter_subset_left.trans hB_sub
  have hQ1_cl_sub : Q1_cl ⊆ cylTubeBig C := inter_subset_left.trans hB_sub
  have hcl_Q1 : closure Q1 ∩ B = Q1_cl := by
    ext y
    constructor
    · rintro ⟨hycl, hyB⟩
      refine ⟨hyB, ?_, ?_⟩
      · have hsub : Q1 ⊆ {z : EuclideanSpace ℝ (Fin (d + 2)) | z i0 ≤ a} :=
          fun z hz ↦ (show z i0 < a from hz.2.1).le
        exact closure_minimal hsub (isClosed_le
          (EuclideanSpace.proj i0 : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous
          continuous_const) hycl
      · have hsub : Q1 ⊆ {z : EuclideanSpace ℝ (Fin (d + 2)) | 0 ≤ z il} :=
          fun z hz ↦ (show 0 < z il from hz.2.2).le
        exact closure_minimal hsub (isClosed_le continuous_const
          (EuclideanSpace.proj il : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous) hycl
    · rintro ⟨hyB, hy0, hyl⟩
      have hy0' : y i0 ≤ a := hy0
      have hyl' : 0 ≤ y il := hyl
      refine ⟨?_, hyB⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hdist : dist y y₀ < R := mem_ball.1 hyB
      let δ : ℝ := min (ε / 4) ((R - dist y y₀) / 4)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      let z := y - δ • EuclideanSpace.single i0 (1 : ℝ) + δ • EuclideanSpace.single il (1 : ℝ)
      have hzy_norm : ‖z - y‖ ≤ 2 * δ := by
        have heq : z - y = (-δ) • EuclideanSpace.single i0 (1 : ℝ) +
            δ • EuclideanSpace.single il (1 : ℝ) := by dsimp [z]; module
        rw [heq]
        calc ‖(-δ) • EuclideanSpace.single i0 (1 : ℝ) + δ • EuclideanSpace.single il (1 : ℝ)‖
            ≤ ‖(-δ) • EuclideanSpace.single i0 (1 : ℝ)‖ +
                ‖δ • EuclideanSpace.single il (1 : ℝ)‖ := norm_add_le _ _
          _ = 2 * δ := by
              simp [norm_smul, abs_of_pos hδ]; ring
      refine ⟨z, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [mem_ball]
        calc dist z y₀ ≤ dist z y + dist y y₀ := dist_triangle _ _ _
          _ ≤ 2 * δ + dist y y₀ := by rw [dist_eq_norm]; linarith
          _ < R := by have := min_le_right (ε / 4) ((R - dist y y₀) / 4); linarith
      · simp only [z, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.ofLp_single, Pi.single_eq_same, Pi.single_eq_of_ne hne, mul_one, mul_zero]; linarith
      · simp only [z, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.ofLp_single, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm, mul_one, mul_zero]
        linarith
      · rw [dist_comm, dist_eq_norm]
        exact hzy_norm.trans_lt (by have := min_le_left (ε / 4) ((R - dist y y₀) / 4); linarith)
  have hR0_Rl_comm : ∀ y : EuclideanSpace ℝ (Fin (d + 2)), Rl (R0 y) = R0 (Rl y) := fun y ↦ by
    ext j
    by_cases hj0 : j = i0
    · subst hj0
      dsimp only [Rl, R0]
      rw [reflectCoordLinear_apply_of_ne hne, reflectCoordAt_apply_self, reflectCoordAt_apply_self,
        reflectCoordLinear_apply_of_ne hne]
    · by_cases hjl : j = il
      · subst hjl
        dsimp only [Rl, R0]
        rw [reflectCoordLinear_apply_self, reflectCoordAt_apply_of_ne hne.symm,
          reflectCoordAt_apply_of_ne hne.symm, reflectCoordLinear_apply_self]
      · dsimp only [Rl, R0]
        rw [reflectCoordLinear_apply_of_ne hjl, reflectCoordAt_apply_of_ne hj0,
          reflectCoordAt_apply_of_ne hj0, reflectCoordLinear_apply_of_ne hjl]
  have hgv₀_cont : ContinuousOn (∇ v₀) Q1_cl := fun y hy ↦ by
    have h := (hu_cd1 y hy.1 hy.2.1 hy.2.2).continuousAt_fderiv one_ne_zero
    exact ((InnerProductSpace.toDual ℝ _).symm.continuous.continuousAt.comp h).continuousWithinAt
  have hA_cont : ContinuousOn (fun y ↦ matrixBilinearForm (cylA C y)) Q1_cl :=
    (continuousOn_matrixBilinearForm_cylA C).mono hQ1_cl_sub
  have hb₀_cont : ContinuousOn b0 Q1_cl := continuousOn_pullbackDrift C hQ1_cl_sub hk_cont
  have hg₀_cont : ContinuousOn g0 Q1_cl := continuousOn_pullbackDensity C hQ1_cl_sub hg_cont
  -- 4-quadrant symmetrized/antisymmetrized test function `ψ`.
  let φ1 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := φ
  let φ2 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun y ↦ φ (Rl y)
  let φ3 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun y ↦ φ (R0 y)
  let φ4 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun y ↦ φ (Rl (R0 y))
  let ψ : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun y ↦ φ1 y + φ2 y - φ3 y - φ4 y
  have hφ2_cd : ContDiff ℝ 1 φ2 := hφ.comp Rl.contDiff
  have hφ3_cd : ContDiff ℝ 1 φ3 := hφ.comp ((contDiff_reflectCoordAt i0 a).of_le (by simp))
  have hφ4_cd : ContDiff ℝ 1 φ4 := hφ2_cd.comp ((contDiff_reflectCoordAt i0 a).of_le (by simp))
  have hψ_cd : ContDiff ℝ 1 ψ := ((hφ.add hφ2_cd).sub hφ3_cd).sub hφ4_cd
  have hφ2c : HasCompactSupport φ2 := hφc.comp_homeomorph Rl.toHomeomorph
  have hφ3c : HasCompactSupport φ3 := hφc.comp_homeomorph (reflectCoordAtHomeomorph i0 a)
  have hφ4c : HasCompactSupport φ4 := hφ2c.comp_homeomorph (reflectCoordAtHomeomorph i0 a)
  have hψc : HasCompactSupport ψ := ((hφc.add hφ2c).sub hφ3c).sub hφ4c
  have hts2 : tsupport φ2 ⊆ B := by
    have heq : φ2 = φ ∘ reflectCoordAtHomeomorph il 0 := by
      ext y; simp [φ2, Rl, reflectCoordAt_zero]
    rw [heq, tsupport_comp_eq_preimage _ (reflectCoordAtHomeomorph il 0)]
    intro y hy; exact (reflectCoordAt_mem_ball_iff hy₀_last).1 (hφs hy)
  have hts3 : tsupport φ3 ⊆ B := by
    have heq : φ3 = φ ∘ reflectCoordAtHomeomorph i0 a := rfl
    rw [heq, tsupport_comp_eq_preimage _ (reflectCoordAtHomeomorph i0 a)]
    intro y hy; exact (reflectCoordAt_mem_ball_iff hy₀_zero).1 (hφs hy)
  have hts4 : tsupport φ4 ⊆ B := by
    have heq : φ4 = φ2 ∘ reflectCoordAtHomeomorph i0 a := rfl
    rw [heq, tsupport_comp_eq_preimage _ (reflectCoordAtHomeomorph i0 a)]
    intro y hy; exact (reflectCoordAt_mem_ball_iff hy₀_zero).1 (hts2 hy)
  have hψs : tsupport ψ ⊆ B :=
    (tsupport_sub (f := fun y ↦ φ1 y + φ2 y - φ3 y) (g := φ4)).trans <|
      union_subset ((tsupport_sub (f := fun y ↦ φ1 y + φ2 y) (g := φ3)).trans <|
        union_subset ((tsupport_add (f := φ1) (g := φ2)).trans (union_subset hφs hts2)) hts3) hts4
  have hψ0 : ∀ y ∈ B, y i0 = a → ψ y = 0 := fun y _ hy0 ↦ by
    dsimp only [ψ, φ1, φ2, φ3, φ4, R0]; rw [reflectCoordAt_eq_self hy0]; ring
  have hgrad_φ2 : ∀ y, ∇ φ2 y = Rl (∇ φ (Rl y)) := fun y ↦ by
    have heq : φ2 = φ ∘ reflectCoordAt il 0 := by ext z; simp [φ2, Rl, reflectCoordAt_zero]
    rw [heq, gradient_comp_reflectCoordAt il 0 (hφ.differentiable one_ne_zero) y,
      reflectCoordAt_zero]
  have hgrad_φ3 : ∀ y, ∇ φ3 y = L0 (∇ φ (R0 y)) := fun y ↦
    gradient_comp_reflectCoordAt i0 a (hφ.differentiable one_ne_zero) y
  have hgrad_φ4 : ∀ y, ∇ φ4 y = L0 (Rl (∇ φ (Rl (R0 y)))) := fun y ↦ by
    have heq : φ4 = φ2 ∘ reflectCoordAt i0 a := rfl
    rw [heq, gradient_comp_reflectCoordAt i0 a (hφ2_cd.differentiable one_ne_zero) y, hgrad_φ2]
  have hgrad_ψ : ∀ y, ∇ ψ y = ∇ φ y + Rl (∇ φ (Rl y)) - L0 (∇ φ (R0 y)) -
      L0 (Rl (∇ φ (Rl (R0 y)))) := fun y ↦ by
    have hfd : HasFDerivAt ψ
        (((fderiv ℝ φ1 y + fderiv ℝ φ2 y) - fderiv ℝ φ3 y) - fderiv ℝ φ4 y) y :=
      (((hφ.differentiable one_ne_zero y).hasFDerivAt.add
        (hφ2_cd.differentiable one_ne_zero y).hasFDerivAt).sub
        (hφ3_cd.differentiable one_ne_zero y).hasFDerivAt).sub
        (hφ4_cd.differentiable one_ne_zero y).hasFDerivAt
    simp only [gradient, hfd.fderiv, map_sub, map_add]
    change ∇ φ1 y + ∇ φ2 y - ∇ φ3 y - ∇ φ4 y = _
    dsimp only [φ1]
    rw [hgrad_φ2, hgrad_φ3, hgrad_φ4]
    rfl
  let F_lhs : EuclideanSpace ℝ (Fin (d + 2)) → ℝ :=
    fun y ↦ matrixBilinearForm (cylA C y) (∇ ψ y) (∇ v₀ y) + ⟪b0 y, ∇ v₀ y⟫_ℝ * ψ y
  let F_rhs : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun y ↦ g0 y * ψ y
  have hgψ_cont : Continuous (∇ ψ) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hψ_cd.continuous_fderiv one_ne_zero)
  have hsub_cl : tsupport ψ ∩ closure Q1 ⊆ Q1_cl := fun y ⟨hyψ, hycl⟩ ↦
    hcl_Q1 ▸ ⟨hycl, hψs hyψ⟩
  have hF_lhs_int : IntegrableOn F_lhs Q1 volume :=
    integrableOn_of_continuousOn_inter_compact hQ1_open.measurableSet hψc.isCompact
      ((((hA_cont.clm_apply hgψ_cont.continuousOn).clm_apply hgv₀_cont).add
        ((hb₀_cont.inner hgv₀_cont).mul hψ_cd.continuous.continuousOn)).mono hsub_cl)
      fun y _ hy ↦ by
        simp [F_lhs, gradient, fderiv_of_notMem_tsupport ℝ hy, image_eq_zero_of_notMem_tsupport hy]
  have hF_rhs_int : IntegrableOn F_rhs Q1 volume :=
    integrableOn_of_continuousOn_inter_compact hQ1_open.measurableSet hψc.isCompact
      ((hg₀_cont.mul hψ_cd.continuous.continuousOn).mono hsub_cl)
      fun y _ hy ↦ by simp [F_rhs, image_eq_zero_of_notMem_tsupport hy]
  -- Helper for splitting any `I` across the 4 quadrants of `B` into `Q1`.
  have hB_split4 : ∀ {I : EuclideanSpace ℝ (Fin (d + 2)) → ℝ},
      IntegrableOn I Q1 volume → IntegrableOn (fun y ↦ I (Rl y)) Q1 volume →
      IntegrableOn (fun y ↦ I (R0 y)) Q1 volume →
      IntegrableOn (fun y ↦ I (Rl (R0 y))) Q1 volume →
      ∫ y in B, I y = ∫ y in Q1, (I y + I (Rl y) + I (R0 y) + I (Rl (R0 y))) := by
    intro I h1 h2 h3 h4
    let Q2 := B ∩ {y : EuclideanSpace ℝ (Fin (d + 2)) | y i0 < a ∧ y il < 0}
    let Q3 := B ∩ {y : EuclideanSpace ℝ (Fin (d + 2)) | a < y i0 ∧ 0 < y il}
    let Q4 := B ∩ {y : EuclideanSpace ℝ (Fin (d + 2)) | a < y i0 ∧ y il < 0}
    have hQ2_open : IsOpen Q2 := isOpen_ball.inter ((isOpen_lt
      (EuclideanSpace.proj i0 : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous
      continuous_const).inter (isOpen_lt
      (EuclideanSpace.proj il :
        EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous continuous_const))
    have hQ3_open : IsOpen Q3 := isOpen_ball.inter ((isOpen_lt continuous_const
      (EuclideanSpace.proj i0 : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous).inter
      (isOpen_lt continuous_const
        (EuclideanSpace.proj il : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous))
    have hQ4_open : IsOpen Q4 := isOpen_ball.inter ((isOpen_lt continuous_const
      (EuclideanSpace.proj i0 : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous).inter
      (isOpen_lt (EuclideanSpace.proj il : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous
        continuous_const))
    have hQ2_pre : reflectCoordAt il 0 ⁻¹' Q1 = Q2 := by
      ext y
      simp only [mem_preimage, Q1, Q2, B, il, mem_inter_iff, reflectCoordAt_mem_ball_iff hy₀_last]
      change (y ∈ B ∧ reflectCoordAt il 0 y i0 < a ∧ 0 < reflectCoordAt il 0 y il) ↔
        (y ∈ B ∧ y i0 < a ∧ y il < 0)
      rw [reflectCoordAt_apply_of_ne hne, reflectCoordAt_apply_self]
      constructor <;> rintro ⟨hB', h0, hl⟩ <;> exact ⟨hB', h0, by linarith⟩
    have hQ3_pre : R0 ⁻¹' Q1 = Q3 := by
      ext y
      simp only [mem_preimage, Q1, Q3, B, i0, mem_inter_iff, R0,
        reflectCoordAt_mem_ball_iff hy₀_zero]
      change (y ∈ B ∧ reflectCoordAt i0 a y i0 < a ∧ 0 < reflectCoordAt i0 a y il) ↔
        (y ∈ B ∧ a < y i0 ∧ 0 < y il)
      rw [reflectCoordAt_apply_self, reflectCoordAt_apply_of_ne hne.symm]
      constructor <;> rintro ⟨hB', h0, hl⟩ <;> exact ⟨hB', by linarith, hl⟩
    have hQ4_pre : R0 ⁻¹' Q2 = Q4 := by
      ext y
      simp only [mem_preimage, Q2, Q4, B, i0, mem_inter_iff, R0,
        reflectCoordAt_mem_ball_iff hy₀_zero]
      change (y ∈ B ∧ reflectCoordAt i0 a y i0 < a ∧ reflectCoordAt i0 a y il < 0) ↔
        (y ∈ B ∧ a < y i0 ∧ y il < 0)
      rw [reflectCoordAt_apply_self, reflectCoordAt_apply_of_ne hne.symm]
      constructor <;> rintro ⟨hB', h0, hl⟩ <;> exact ⟨hB', by linarith, hl⟩
    have hmp_l : ∀ {s : Set _}, MeasurableSet s →
        MeasurePreserving (reflectCoordAt il 0) (volume.restrict (reflectCoordAt il 0 ⁻¹' s))
          (volume.restrict s) := fun hs ↦
      (measurePreserving_reflectCoordAt il 0).restrict_preimage hs
    have hmp_0 : ∀ {s : Set _}, MeasurableSet s →
        MeasurePreserving R0 (volume.restrict (R0 ⁻¹' s)) (volume.restrict s) := fun hs ↦
      (measurePreserving_reflectCoordAt i0 a).restrict_preimage hs
    have hQ2_int : IntegrableOn I Q2 volume := by
      have hmp := hmp_l hQ2_open.measurableSet
      have hpre : reflectCoordAt il 0 ⁻¹' Q2 = Q1 := by
        rw [← hQ2_pre, preimage_preimage]; simp
      rw [hpre] at hmp
      have h2' : IntegrableOn (I ∘ reflectCoordAt il 0) Q1 volume := by
        have heq : I ∘ reflectCoordAt il 0 = fun y ↦ I (Rl y) := by
          ext y; simp [Rl, reflectCoordAt_zero]
        rwa [heq]
      exact (hmp.integrable_comp_emb (reflectCoordAtHomeomorph il 0).measurableEmbedding).1 h2'
    have hQ3_int : IntegrableOn I Q3 volume := by
      have hmp := hmp_0 hQ3_open.measurableSet
      have hpre : R0 ⁻¹' Q3 = Q1 := by
        rw [← hQ3_pre, preimage_preimage]; simp [R0, reflectCoordAt_involutive]
      rw [hpre] at hmp
      exact (hmp.integrable_comp_emb (reflectCoordAtHomeomorph i0 a).measurableEmbedding).1 h3
    have hQ4_int : IntegrableOn I Q4 volume := by
      have hmp2 := hmp_l hQ4_open.measurableSet
      have hpre2 : reflectCoordAt il 0 ⁻¹' Q4 = Q3 := by
        ext y
        simp only [mem_preimage, Q4, Q3, B, il, mem_inter_iff,
          reflectCoordAt_mem_ball_iff hy₀_last]
        change (y ∈ B ∧ a < reflectCoordAt il 0 y i0 ∧ reflectCoordAt il 0 y il < 0) ↔
          (y ∈ B ∧ a < y i0 ∧ 0 < y il)
        rw [reflectCoordAt_apply_of_ne hne, reflectCoordAt_apply_self]
        constructor <;> rintro ⟨hB', h0, hl⟩ <;> exact ⟨hB', h0, by linarith⟩
      rw [hpre2] at hmp2
      have hQ3_Rl : IntegrableOn (fun y ↦ I (Rl y)) Q3 volume := by
        have hmp0 := hmp_0 hQ3_open.measurableSet
        have hpre0 : R0 ⁻¹' Q3 = Q1 := by
          rw [← hQ3_pre, preimage_preimage]; simp [R0, reflectCoordAt_involutive]
        rw [hpre0] at hmp0
        exact (hmp0.integrable_comp_emb (reflectCoordAtHomeomorph i0 a).measurableEmbedding).1 h4
      have hQ3_Rl' : IntegrableOn (I ∘ reflectCoordAt il 0) Q3 volume := by
        have heq : I ∘ reflectCoordAt il 0 = fun y ↦ I (Rl y) := by
          ext y; simp [Rl, reflectCoordAt_zero]
        rwa [heq]
      exact (hmp2.integrable_comp_emb (reflectCoordAtHomeomorph il 0).measurableEmbedding).1
        hQ3_Rl'
    have hB_lt_eq : B_lt ∩ {y | y il < 0} = Q2 ∧ B_lt ∩ {y | 0 < y il} = Q1 := by
      constructor <;> (ext y; simp [B_lt, Q1, Q2, and_assoc])
    have hB_gt_eq : B_gt ∩ {y | y il < 0} = Q4 ∧ B_gt ∩ {y | 0 < y il} = Q3 := by
      constructor <;> (ext y; simp [B_gt, Q3, Q4, and_assoc])
    have hB_lt_open' : IsOpen B_lt := isOpen_ball.inter (isOpen_lt
      (EuclideanSpace.proj i0 : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous continuous_const)
    have hB_gt_open' : IsOpen B_gt := isOpen_ball.inter (isOpen_lt continuous_const
      (EuclideanSpace.proj i0 : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous)
    have hB_lt_int : IntegrableOn I B_lt volume := by
      have hae : (B_lt : Set _) =ᵐ[volume] (Q2 ∪ Q1 : Set _) := by
        rw [ae_eq_set]
        refine ⟨measure_mono_null (fun y hy ↦ ?_) (volume_coord_hyperplane_eq_zero il 0),
          measure_mono_null (fun y hy ↦ by
            rcases hy.1 with h | h <;> exact absurd ⟨h.1, h.2.1⟩ hy.2) measure_empty⟩
        rcases lt_trichotomy (y il) 0 with h | h | h
        · exact absurd (Or.inl ⟨hy.1.1, hy.1.2, h⟩) hy.2
        · exact h
        · exact absurd (Or.inr ⟨hy.1.1, hy.1.2, h⟩) hy.2
      exact (integrableOn_congr_set_ae hae).2 (hQ2_int.union h1)
    have hB_gt_int : IntegrableOn I B_gt volume := by
      have hae : (B_gt : Set _) =ᵐ[volume] (Q4 ∪ Q3 : Set _) := by
        rw [ae_eq_set]
        refine ⟨measure_mono_null (fun y hy ↦ ?_) (volume_coord_hyperplane_eq_zero il 0),
          measure_mono_null (fun y hy ↦ by
            rcases hy.1 with h | h <;> exact absurd ⟨h.1, h.2.1⟩ hy.2) measure_empty⟩
        rcases lt_trichotomy (y il) 0 with h | h | h
        · exact absurd (Or.inl ⟨hy.1.1, hy.1.2, h⟩) hy.2
        · exact h
        · exact absurd (Or.inr ⟨hy.1.1, hy.1.2, h⟩) hy.2
      exact (integrableOn_congr_set_ae hae).2 (hQ4_int.union hQ3_int)
    have hB_int : IntegrableOn I B volume := by
      have hae : (B : Set _) =ᵐ[volume] (B_lt ∪ B_gt : Set _) := by
        rw [ae_eq_set]
        refine ⟨measure_mono_null (fun y hy ↦ ?_) (volume_coord_hyperplane_eq_zero i0 a),
          measure_mono_null (fun y hy ↦ by rcases hy.1 with h | h <;> exact absurd h.1 hy.2)
            measure_empty⟩
        rcases lt_trichotomy (y i0) a with h | h | h
        · exact absurd (Or.inl ⟨hy.1, h⟩) hy.2
        · exact h
        · exact absurd (Or.inr ⟨hy.1, h⟩) hy.2
      exact (integrableOn_congr_set_ae hae).2 (hB_lt_int.union hB_gt_int)
    have hQ2_cov : ∫ y in Q2, I y = ∫ y in Q1, I (Rl y) := by
      rw [← hQ2_pre]
      have := setIntegral_comp_reflectCoordAt il 0 hQ1_open.measurableSet
        (fun z ↦ I (reflectCoordAt il 0 z))
      simpa [Rl, reflectCoordAt_zero, reflectCoordAt_involutive] using this
    have hQ3_cov : ∫ y in Q3, I y = ∫ y in Q1, I (R0 y) := by
      rw [← hQ3_pre]
      have := setIntegral_comp_reflectCoordAt i0 a hQ1_open.measurableSet (fun z ↦ I (R0 z))
      simpa [R0, reflectCoordAt_involutive] using this
    have hQ4_cov : ∫ y in Q4, I y = ∫ y in Q1, I (Rl (R0 y)) := by
      rw [← hQ4_pre]
      have hstep1 : ∫ y in R0 ⁻¹' Q2, I y = ∫ z in Q2, I (R0 z) := by
        have := setIntegral_comp_reflectCoordAt i0 a hQ2_open.measurableSet (fun z ↦ I (R0 z))
        simpa [R0, reflectCoordAt_involutive] using this
      rw [hstep1, ← hQ2_pre]
      have hstep2 := setIntegral_comp_reflectCoordAt il 0 hQ1_open.measurableSet
        (fun z ↦ I (R0 (reflectCoordAt il 0 z)))
      have hstep2' : ∫ y in reflectCoordAt il 0 ⁻¹' Q1, I (R0 y) =
          ∫ z in Q1, I (R0 (Rl z)) := by
        simpa [Rl, reflectCoordAt_zero, reflectCoordAt_involutive] using hstep2
      rw [hstep2']
      exact setIntegral_congr_fun hQ1_open.measurableSet fun z _ ↦ by rw [hR0_Rl_comm z]
    have h21 : IntegrableOn (fun y ↦ I (Rl y) + I y) Q1 volume := h2.add h1
    have h43 : IntegrableOn (fun y ↦ I (Rl (R0 y)) + I (R0 y)) Q1 volume := h4.add h3
    rw [setIntegral_split_hyperplane isOpen_ball.measurableSet i0 a hB_int,
      setIntegral_split_hyperplane hB_lt_open'.measurableSet il 0 hB_lt_int,
      setIntegral_split_hyperplane hB_gt_open'.measurableSet il 0 hB_gt_int,
      hB_lt_eq.1, hB_lt_eq.2, hB_gt_eq.1, hB_gt_eq.2, hQ2_cov, hQ3_cov, hQ4_cov,
      ← integral_add h2 h1, ← integral_add h4 h3, ← integral_add h21 h43]
    refine setIntegral_congr_fun hQ1_open.measurableSet fun y _ ↦ by ring
  -- Apply `hB_split4` to LHS and RHS.
  have hL_split : ∫ y in B,
      (matrixBilinearForm (cylAEven C y) (∇ φ y) (∇ v y) + ⟪b_cor y, ∇ v y⟫_ℝ * φ y) =
      ∫ y in Q1, F_lhs y := by
    let I := fun y ↦
      matrixBilinearForm (cylAEven C y) (∇ φ y) (∇ v y) + ⟪b_cor y, ∇ v y⟫_ℝ * φ y
    have hI1 : EqOn I
        (fun y ↦ matrixBilinearForm (cylA C y) (∇ φ1 y) (∇ v₀ y) + ⟪b0 y, ∇ v₀ y⟫_ℝ * φ1 y) Q1 :=
      fun y hy ↦ by
        have hy0 : y i0 < a := hy.2.1
        have hyl : 0 < y il := hy.2.2
        dsimp only [I, b_cor, φ1]
        rw [cylAEven_eq_cylA C hyl.le, hv_q1 y hy.1 hy0.le hyl.le]
        simp only [hy0.le, hyl.le, ↓reduceIte]
        rfl
    have hI2 : EqOn (fun y ↦ I (Rl y))
        (fun y ↦ matrixBilinearForm (cylA C y) (∇ φ2 y) (∇ v₀ y) + ⟪b0 y, ∇ v₀ y⟫_ℝ * φ2 y) Q1 :=
      fun y hy ↦ by
        have hy0 : y i0 < a := hy.2.1
        have hyl : 0 < y il := hy.2.2
        dsimp only [I, b_cor, φ2]
        have hy2B : Rl y ∈ B := hB_Rl y hy.1
        have hy20 : (Rl y) i0 ≤ a := by rw [reflectCoordLinear_apply_of_ne hne]; exact hy0.le
        have hy2l : (Rl y) il < 0 := by
          dsimp only [Rl]; rw [reflectCoordLinear_apply_self]; linarith
        rw [cylAEven_reflectCoordLinear_last C, cylAEven_eq_cylA C hyl.le,
          hv_q2 _ hy2B hy20 hy2l, reflectCoordLinear_involutive]
        simp only [hy20, not_le.2 hy2l, ↓reduceIte]
        have h1 : matrixBilinearForm (cylA C y) (∇ φ (Rl y)) (Rl (∇ v₀ y)) =
            matrixBilinearForm (cylA C y) (∇ φ2 y) (∇ v₀ y) := by
          rw [hgrad_φ2 y]
          have h := matrixBilinearForm_cylA_reflect_last C (hB_sub hy.1) (∇ φ (Rl y)) (Rl (∇ v₀ y))
          dsimp only [Rl] at h ⊢
          rw [← h, reflectCoordLinear_involutive]
        rw [h1, LinearIsometryEquiv.inner_map_map]
    have hI3 : EqOn (fun y ↦ I (R0 y))
        (fun y ↦ -(matrixBilinearForm (cylA C y) (∇ φ3 y) (∇ v₀ y) + ⟪b0 y, ∇ v₀ y⟫_ℝ * φ3 y))
        Q1 := fun y hy ↦ by
      have hy0 : y i0 < a := hy.2.1
      have hyl : 0 < y il := hy.2.2
      dsimp only [I, b_cor, φ3]
      have hy3B : R0 y ∈ B := hB_R0 y hy.1
      have hy30 : a < (R0 y) i0 := by
        dsimp only [R0]; rw [reflectCoordAt_apply_self]; linarith
      have hy3l : 0 ≤ (R0 y) il := by rw [reflectCoordAt_apply_of_ne hne.symm]; exact hyl.le
      rw [cylAEven_reflectCoordAt_zero C a (hB_sub hy.1), cylAEven_eq_cylA C hyl.le,
        hv_q3 _ hy3B hy30 hy3l, reflectCoordAt_involutive]
      simp only [not_le.2 hy30, hy3l, ↓reduceIte]
      have h1 : matrixBilinearForm (cylA C y) (∇ φ (R0 y)) (-(L0 (∇ v₀ y))) =
          -(matrixBilinearForm (cylA C y) (∇ φ3 y) (∇ v₀ y)) := by
        rw [map_neg, hgrad_φ3 y]
        have h := matrixBilinearForm_cylA_reflect_zero C (hB_sub hy.1) (∇ φ (R0 y)) (L0 (∇ v₀ y))
        dsimp only [L0] at h ⊢
        rw [← h, reflectCoordLinear_involutive]
      rw [h1, inner_neg_right, LinearIsometryEquiv.inner_map_map]; ring
    have hI4 : EqOn (fun y ↦ I (Rl (R0 y)))
        (fun y ↦ -(matrixBilinearForm (cylA C y) (∇ φ4 y) (∇ v₀ y) + ⟪b0 y, ∇ v₀ y⟫_ℝ * φ4 y))
        Q1 := fun y hy ↦ by
      have hy0 : y i0 < a := hy.2.1
      have hyl : 0 < y il := hy.2.2
      dsimp only [I, b_cor, φ4]
      have hy4B : Rl (R0 y) ∈ B := hB_Rl _ (hB_R0 y hy.1)
      have hy40 : a < (Rl (R0 y)) i0 := by
        rw [reflectCoordLinear_apply_of_ne hne]; dsimp only [R0]; rw [reflectCoordAt_apply_self]
        linarith
      have hy4l : (Rl (R0 y)) il < 0 := by
        dsimp only [Rl, R0]
        rw [reflectCoordLinear_apply_self, reflectCoordAt_apply_of_ne hne.symm]
        linarith
      have hinv4 : Rl (R0 (Rl (R0 y))) = y := by
        rw [← hR0_Rl_comm (R0 y)]
        dsimp only [R0, Rl]
        rw [reflectCoordAt_involutive, reflectCoordLinear_involutive]
      rw [cylAEven_reflectCoordLinear_last C, cylAEven_reflectCoordAt_zero C a (hB_sub hy.1),
        cylAEven_eq_cylA C hyl.le, hv_q4 _ hy4B hy40 hy4l, hinv4]
      simp only [not_le.2 hy40, not_le.2 hy4l, ↓reduceIte]
      have h1 : matrixBilinearForm (cylA C y) (∇ φ (Rl (R0 y))) (-(L0 (Rl (∇ v₀ y)))) =
          -(matrixBilinearForm (cylA C y) (∇ φ4 y) (∇ v₀ y)) := by
        rw [map_neg, hgrad_φ4 y]
        have hA1 := matrixBilinearForm_cylA_reflect_zero C (hB_sub hy.1)
          (∇ φ (Rl (R0 y))) (L0 (Rl (∇ v₀ y)))
        have hA2 := matrixBilinearForm_cylA_reflect_last C (hB_sub hy.1)
          (L0 (∇ φ (Rl (R0 y)))) (Rl (∇ v₀ y))
        have hcomm : Rl (L0 (∇ φ (Rl (R0 y)))) = L0 (Rl (∇ φ (Rl (R0 y)))) :=
          reflectCoordLinear_comm il i0 _
        have hEq : matrixBilinearForm (cylA C y) (∇ φ (Rl (R0 y))) (L0 (Rl (∇ v₀ y))) =
            matrixBilinearForm (cylA C y) (L0 (Rl (∇ φ (Rl (R0 y))))) (∇ v₀ y) := by
          calc matrixBilinearForm (cylA C y) (∇ φ (Rl (R0 y))) (L0 (Rl (∇ v₀ y)))
              = matrixBilinearForm (cylA C y) (L0 (∇ φ (Rl (R0 y)))) (Rl (∇ v₀ y)) := by
                dsimp only [L0] at hA1 ⊢
                rw [← hA1, reflectCoordLinear_involutive]
            _ = matrixBilinearForm (cylA C y) (Rl (L0 (∇ φ (Rl (R0 y))))) (∇ v₀ y) := by
                dsimp only [Rl] at hA2 ⊢
                rw [← hA2, reflectCoordLinear_involutive]
            _ = matrixBilinearForm (cylA C y) (L0 (Rl (∇ φ (Rl (R0 y))))) (∇ v₀ y) := by
                rw [hcomm]
        rw [hEq]
      rw [h1, inner_neg_right, LinearIsometryEquiv.inner_map_map,
        LinearIsometryEquiv.inner_map_map]; ring
    have hint_term : ∀ {χ : EuclideanSpace ℝ (Fin (d + 2)) → ℝ},
        ContDiff ℝ 1 χ → HasCompactSupport χ → tsupport χ ⊆ B →
        IntegrableOn (fun y ↦ matrixBilinearForm (cylA C y) (∇ χ y) (∇ v₀ y) +
          ⟪b0 y, ∇ v₀ y⟫_ℝ * χ y) Q1 volume := by
      intro χ hχ hχc hχs
      have hgχ : Continuous (∇ χ) :=
        (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hχ.continuous_fderiv one_ne_zero)
      refine integrableOn_of_continuousOn_inter_compact hQ1_open.measurableSet hχc.isCompact
        ((((hA_cont.clm_apply hgχ.continuousOn).clm_apply hgv₀_cont).add
          ((hb₀_cont.inner hgv₀_cont).mul hχ.continuous.continuousOn)).mono
          fun y ⟨hyχ, hycl⟩ ↦ hcl_Q1 ▸ ⟨hycl, hχs hyχ⟩)
        fun y _ hy ↦ by
          simp [gradient, fderiv_of_notMem_tsupport ℝ hy, image_eq_zero_of_notMem_tsupport hy]
    have h1 : IntegrableOn I Q1 volume :=
      (integrableOn_congr_fun hI1 hQ1_open.measurableSet).2 (hint_term hφ hφc hφs)
    have h2 : IntegrableOn (fun y ↦ I (Rl y)) Q1 volume :=
      (integrableOn_congr_fun hI2 hQ1_open.measurableSet).2 (hint_term hφ2_cd hφ2c hts2)
    have h3 : IntegrableOn (fun y ↦ I (R0 y)) Q1 volume :=
      (integrableOn_congr_fun hI3 hQ1_open.measurableSet).2 (hint_term hφ3_cd hφ3c hts3).neg
    have h4 : IntegrableOn (fun y ↦ I (Rl (R0 y))) Q1 volume :=
      (integrableOn_congr_fun hI4 hQ1_open.measurableSet).2 (hint_term hφ4_cd hφ4c hts4).neg
    rw [hB_split4 h1 h2 h3 h4]
    refine setIntegral_congr_fun hQ1_open.measurableSet fun y hy ↦ ?_
    have e1 := hI1 hy; have e2 := hI2 hy; have e3 := hI3 hy; have e4 := hI4 hy
    dsimp only at e1 e2 e3 e4
    rw [e1, e2, e3, e4]
    dsimp only [F_lhs, ψ]
    rw [hgrad_ψ y, map_sub, sub_apply, map_sub, sub_apply, map_add, add_apply,
      hgrad_φ2, hgrad_φ3, hgrad_φ4]
    ring
  have hR_split : ∫ y in B, g_cor y * φ y = ∫ y in Q1, F_rhs y := by
    let J := fun y ↦ g_cor y * φ y
    have hJ1 : EqOn J (fun y ↦ g0 y * φ1 y) Q1 := fun y hy ↦ by
      have hy0 : y i0 < a := hy.2.1
      have hyl : 0 < y il := hy.2.2
      dsimp only [J, g_cor, φ1]; simp only [hy0.le, hyl.le, ↓reduceIte]
    have hJ2 : EqOn (fun y ↦ J (Rl y)) (fun y ↦ g0 y * φ2 y) Q1 := fun y hy ↦ by
      have hy0 : y i0 < a := hy.2.1
      have hyl : 0 < y il := hy.2.2
      have hy20 : (Rl y) i0 ≤ a := by rw [reflectCoordLinear_apply_of_ne hne]; exact hy0.le
      have hy2l : (Rl y) il < 0 := by
        dsimp only [Rl]; rw [reflectCoordLinear_apply_self]; linarith
      dsimp only [Rl] at hy20 hy2l
      dsimp only [J, g_cor, φ2, Rl]
      simp only [hy20, not_le.2 hy2l, ↓reduceIte, reflectCoordLinear_involutive]
    have hJ3 : EqOn (fun y ↦ J (R0 y)) (fun y ↦ -(g0 y * φ3 y)) Q1 := fun y hy ↦ by
      have hy0 : y i0 < a := hy.2.1
      have hyl : 0 < y il := hy.2.2
      have hy30 : a < (R0 y) i0 := by
        dsimp only [R0]; rw [reflectCoordAt_apply_self]; linarith
      have hy3l : 0 ≤ (R0 y) il := by rw [reflectCoordAt_apply_of_ne hne.symm]; exact hyl.le
      dsimp only [R0] at hy30 hy3l
      dsimp only [J, g_cor, φ3, R0]
      simp only [not_le.2 hy30, hy3l, ↓reduceIte, reflectCoordAt_involutive]
      ring
    have hJ4 : EqOn (fun y ↦ J (Rl (R0 y))) (fun y ↦ -(g0 y * φ4 y)) Q1 := fun y hy ↦ by
      have hy0 : y i0 < a := hy.2.1
      have hyl : 0 < y il := hy.2.2
      have hy40 : a < (Rl (R0 y)) i0 := by
        rw [reflectCoordLinear_apply_of_ne hne]; dsimp only [R0]; rw [reflectCoordAt_apply_self]
        linarith
      have hy4l : (Rl (R0 y)) il < 0 := by
        dsimp only [Rl, R0]
        rw [reflectCoordLinear_apply_self, reflectCoordAt_apply_of_ne hne.symm]
        linarith
      have hinv4 : Rl (R0 (Rl (R0 y))) = y := by
        rw [← hR0_Rl_comm (R0 y)]
        dsimp only [R0, Rl]
        rw [reflectCoordAt_involutive, reflectCoordLinear_involutive]
      dsimp only [J, g_cor, φ4]
      simp only [not_le.2 hy40, not_le.2 hy4l, ↓reduceIte]
      rw [hinv4]; ring
    have hint_r : ∀ {χ : EuclideanSpace ℝ (Fin (d + 2)) → ℝ},
        ContDiff ℝ 1 χ → HasCompactSupport χ → tsupport χ ⊆ B →
        IntegrableOn (fun y ↦ g0 y * χ y) Q1 volume := fun hχ hχc hχs ↦
      integrableOn_of_continuousOn_inter_compact hQ1_open.measurableSet hχc.isCompact
        ((hg₀_cont.mul hχ.continuous.continuousOn).mono
          fun y ⟨hyχ, hycl⟩ ↦ hcl_Q1 ▸ ⟨hycl, hχs hyχ⟩)
        fun y _ hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy]
    have h1 : IntegrableOn J Q1 volume :=
      (integrableOn_congr_fun hJ1 hQ1_open.measurableSet).2 (hint_r hφ hφc hφs)
    have h2 : IntegrableOn (fun y ↦ J (Rl y)) Q1 volume :=
      (integrableOn_congr_fun hJ2 hQ1_open.measurableSet).2 (hint_r hφ2_cd hφ2c hts2)
    have h3 : IntegrableOn (fun y ↦ J (R0 y)) Q1 volume :=
      (integrableOn_congr_fun hJ3 hQ1_open.measurableSet).2 (hint_r hφ3_cd hφ3c hts3).neg
    have h4 : IntegrableOn (fun y ↦ J (Rl (R0 y))) Q1 volume :=
      (integrableOn_congr_fun hJ4 hQ1_open.measurableSet).2 (hint_r hφ4_cd hφ4c hts4).neg
    rw [hB_split4 h1 h2 h3 h4]
    refine setIntegral_congr_fun hQ1_open.measurableSet fun y hy ↦ ?_
    have e1 := hJ1 hy; have e2 := hJ2 hy; have e3 := hJ3 hy; have e4 := hJ4 hy
    dsimp only at e1 e2 e3 e4
    rw [e1, e2, e3, e4]; dsimp only [F_rhs, ψ]; ring
  rw [hL_split, hR_split]
  -- Apply `C.setIntegral_cylΦ_pullback_weak` on `Q1` to
  -- `ψ_ε(y) = ψ y * (cut1D ((a - y 0) / ε) * cut1D (y il / ε))` and pass to `ε → 0⁺`.
  let η0 : ℝ → EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun ε y ↦ cut1D ((a - y i0) / ε)
  let ηl : ℝ → EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun ε y ↦ cut1D (y il / ε)
  let G_neu : EuclideanSpace ℝ (Fin (d + 2)) → ℝ :=
    fun y ↦ |(fderiv ℝ (cylΦ C) y).det| * (∇ v₀ y) il
  let H_dir : ℝ → EuclideanSpace ℝ (Fin (d + 2)) → ℝ :=
    fun ε y ↦ ηl ε y * (-(|(fderiv ℝ (cylΦ C) y).det| * (∇ v₀ y) i0))
  have hL_eps : ∀ ε > 0,
      (∫ y in Q1, F_lhs y * (η0 ε y * ηl ε y)) +
        (∫ y in Q1, ψ y * (ε⁻¹ * deriv cut1D ((a - y i0) / ε)) * H_dir ε y) +
        (∫ y in Q1, ψ y * (ε⁻¹ * deriv cut1D (y il / ε)) * G_neu y * η0 ε y) =
      ∫ y in Q1, F_rhs y * (η0 ε y * ηl ε y) := by
    intro ε hε
    have hη0_cd : ContDiff ℝ 1 (η0 ε) := contDiff_cut1D_neg i0 a
    have hηl_cd : ContDiff ℝ 1 (ηl ε) := contDiff_cut1D_pos il
    let ψ_ε : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun y ↦ ψ y * (η0 ε y * ηl ε y)
    have hψ_ε_cd : ContDiff ℝ 1 ψ_ε := hψ_cd.mul (hη0_cd.mul hηl_cd)
    have hψ_ε_c : HasCompactSupport ψ_ε := hψc.mul_right
    have hψ_ε_s : tsupport ψ_ε ⊆ Q1 := by
      intro y hy
      have hyB : y ∈ B := hψs (tsupport_mul_subset_left hy)
      have hyη : y ∈ tsupport (fun z ↦ η0 ε z * ηl ε z) := tsupport_mul_subset_right hy
      have hy0 : y i0 ≤ a - ε / 2 := by
        by_contra hgt; push Not at hgt
        have hopen : IsOpen {z : EuclideanSpace ℝ (Fin (d + 2)) | a - ε / 2 < z i0} :=
          isOpen_lt continuous_const
            (EuclideanSpace.proj i0 : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous
        have hdisj : Disjoint (Function.support (η0 ε)) {z | a - ε / 2 < z i0} :=
          disjoint_left.2 fun z hz1 hz2 ↦ by
            have hz2' : a - ε / 2 < z i0 := hz2
            exact hz1 (cut1D_zero_of_le ((div_le_iff₀ hε).2 (by linarith)))
        exact (hdisj.closure_left hopen).notMem_of_mem_right hgt
          (tsupport_mul_subset_left hyη)
      have hyl : ε / 2 ≤ y il := by
        by_contra hlt; push Not at hlt
        have hopen : IsOpen {z : EuclideanSpace ℝ (Fin (d + 2)) | z il < ε / 2} :=
          isOpen_lt (EuclideanSpace.proj il :
            EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous continuous_const
        have hdisj : Disjoint (Function.support (ηl ε)) {z | z il < ε / 2} :=
          disjoint_left.2 fun z hz1 hz2 ↦ by
            have hz2' : z il < ε / 2 := hz2
            exact hz1 (cut1D_zero_of_le ((div_le_iff₀ hε).2 (by linarith)))
        exact (hdisj.closure_left hopen).notMem_of_mem_right hlt
          (tsupport_mul_subset_right hyη)
      exact ⟨hyB, show y i0 < a by linarith, show 0 < y il by linarith⟩
    have hweak := C.setIntegral_cylΦ_pullback_weak hQ1_open hQ1_sub hu_cd2
      (hk_cont.mono (image_mono fun y hy ↦
        ⟨hy.1, (show y i0 < a from hy.2.1).le, (show 0 < y il from hy.2.2).le⟩))
      hpde hψ_ε_cd hψ_ε_c hψ_ε_s
    have hJ_c : ContinuousOn (fun y ↦ |(fderiv ℝ (cylΦ C) y).det|) Q1_cl :=
      continuous_abs.comp_continuousOn
        ((ContinuousLinearMap.contDiff_det (r := 0)).continuous.comp_continuousOn
          (((contDiffOn_cylΦ C).of_le one_le_two).continuousOn_fderiv_of_isOpen
            (isOpen_cylTubeBig C) le_rfl |>.mono hQ1_cl_sub))
    have h1_int : IntegrableOn (fun y ↦ F_lhs y * (η0 ε y * ηl ε y)) Q1 volume := by
      have hmul : IntegrableOn (fun y ↦ (η0 ε y * ηl ε y) * F_lhs y) Q1 volume :=
        hF_lhs_int.bdd_mul (hη0_cd.continuous.mul hηl_cd.continuous).aestronglyMeasurable
          (.of_forall fun y ↦ by
            change ‖η0 ε y * ηl ε y‖ ≤ 1
            rw [Real.norm_eq_abs, abs_mul]
            calc |η0 ε y| * |ηl ε y| ≤ 1 * 1 :=
                  mul_le_mul (abs_cut1D_le_one _) (abs_cut1D_le_one _) (abs_nonneg _) zero_le_one
              _ = 1 := mul_one 1)
      exact hmul.congr_fun (fun y _ ↦ mul_comm _ _) hQ1_open.measurableSet
    have h2_int : IntegrableOn
        (fun y ↦ ψ y * (ε⁻¹ * deriv cut1D ((a - y i0) / ε)) * H_dir ε y) Q1 volume := by
      have hd0_c : Continuous (fun y : EuclideanSpace ℝ (Fin (d + 2)) ↦
          ε⁻¹ * deriv cut1D ((a - y i0) / ε)) :=
        continuous_const.mul
          (((contDiff_cut1D.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv
            le_rfl).comp ((continuous_const.sub
            (EuclideanSpace.proj i0 : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous).div_const
            ε))
      have hH_c : ContinuousOn (H_dir ε) Q1_cl :=
        hηl_cd.continuous.continuousOn.mul
          ((hJ_c.mul ((EuclideanSpace.proj i0 :
            EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous.comp_continuousOn hgv₀_cont)).neg)
      refine integrableOn_of_continuousOn_inter_compact hQ1_open.measurableSet hψc.isCompact
        (((hψ_cd.continuous.mul hd0_c).continuousOn.mul hH_c).mono hsub_cl)
        fun y _ hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy]
    have h3_int : IntegrableOn
        (fun y ↦ ψ y * (ε⁻¹ * deriv cut1D (y il / ε)) * G_neu y * η0 ε y) Q1 volume := by
      have hdl_c : Continuous (fun y : EuclideanSpace ℝ (Fin (d + 2)) ↦
          ε⁻¹ * deriv cut1D (y il / ε)) :=
        continuous_const.mul
          (((contDiff_cut1D.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv
            le_rfl).comp ((EuclideanSpace.proj il :
            EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous.div_const ε))
      have hG_c : ContinuousOn G_neu Q1_cl :=
        hJ_c.mul ((EuclideanSpace.proj il :
          EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous.comp_continuousOn hgv₀_cont)
      refine integrableOn_of_continuousOn_inter_compact hQ1_open.measurableSet hψc.isCompact
        ((((hψ_cd.continuous.mul hdl_c).continuousOn.mul hG_c).mul
          hη0_cd.continuous.continuousOn).mono hsub_cl)
        fun y _ hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy]
    have h12_int : IntegrableOn (fun y ↦
        F_lhs y * (η0 ε y * ηl ε y) +
          ψ y * (ε⁻¹ * deriv cut1D ((a - y i0) / ε)) * H_dir ε y) Q1 volume := h1_int.add h2_int
    rw [← integral_add h1_int h2_int, ← integral_add h12_int h3_int]
    calc ∫ y in Q1,
            (F_lhs y * (η0 ε y * ηl ε y) +
              ψ y * (ε⁻¹ * deriv cut1D ((a - y i0) / ε)) * H_dir ε y +
              ψ y * (ε⁻¹ * deriv cut1D (y il / ε)) * G_neu y * η0 ε y)
        = ∫ y in Q1,
            (matrixBilinearForm (cylA C y) (∇ ψ_ε y) (∇ v₀ y) +
              ⟪b0 y, ∇ v₀ y⟫_ℝ * ψ_ε y) := by
          refine setIntegral_congr_fun hQ1_open.measurableSet fun y hy ↦ ?_
          have hgrad_η : ∇ (fun z ↦ η0 ε z * ηl ε z) y =
              (ηl ε y * (-(ε⁻¹ * deriv cut1D ((a - y i0) / ε)))) •
                EuclideanSpace.single i0 (1 : ℝ) +
              (η0 ε y * (ε⁻¹ * deriv cut1D (y il / ε))) •
                EuclideanSpace.single il (1 : ℝ) := by
            rw [gradient_mul_eq (hη0_cd.differentiable one_ne_zero y)
              (hηl_cd.differentiable one_ne_zero y), gradient_cut1D_neg i0 a ε y,
              gradient_cut1D_pos il ε y, smul_smul, smul_smul]
          have hgrad_ε : ∇ ψ_ε y =
              (η0 ε y * ηl ε y) • ∇ ψ y +
              (ψ y * (ηl ε y * (-(ε⁻¹ * deriv cut1D ((a - y i0) / ε))))) •
                EuclideanSpace.single i0 (1 : ℝ) +
              (ψ y * (η0 ε y * (ε⁻¹ * deriv cut1D (y il / ε)))) •
                EuclideanSpace.single il (1 : ℝ) := by
            rw [gradient_mul_eq (hψ_cd.differentiable one_ne_zero y)
              ((hη0_cd.mul hηl_cd).differentiable one_ne_zero y), hgrad_η,
              smul_add, smul_smul, smul_smul, add_assoc]
          rw [hgrad_ε, map_add, add_apply, map_add, add_apply, map_smul, map_smul, map_smul,
            smul_apply, smul_apply, smul_apply,
            matrixBilinearForm_cylA_single_zero_left C (hQ1_sub hy),
            matrixBilinearForm_cylA_single_last_left C (hQ1_sub hy)]
          dsimp only [F_lhs, H_dir, G_neu, ψ_ε, smul_eq_mul]
          ring
      _ = ∫ y in Q1, g0 y * ψ_ε y := hweak
      _ = ∫ y in Q1, F_rhs y * (η0 ε y * ηl ε y) := by
          refine setIntegral_congr_fun hQ1_open.measurableSet fun y _ ↦ ?_
          dsimp only [F_rhs, ψ_ε]; ring
  have hlim_L1 : Tendsto (fun ε : ℝ ↦ ∫ y in Q1, F_lhs y * (η0 ε y * ηl ε y))
      (𝓝[>] 0) (𝓝 (∫ y in Q1, F_lhs y)) :=
    tendsto_setIntegral_mul_cutoff hQ1_open.measurableSet hF_lhs_int
      (fun _ _ ↦ (contDiff_cut1D_neg i0 a).continuous.mul (contDiff_cut1D_pos il).continuous)
      (fun _ _ y _ ↦ by
        rw [abs_mul]
        calc |η0 _ y| * |ηl _ y| ≤ 1 * 1 :=
              mul_le_mul (abs_cut1D_le_one _) (abs_cut1D_le_one _) (abs_nonneg _) zero_le_one
          _ = 1 := mul_one 1)
      (fun y hy ↦ by
        simpa [mul_one] using (tendsto_cut1D_div_one (sub_pos.2 hy.2.1)).mul
          (tendsto_cut1D_div_one hy.2.2))
  have hlim_R : Tendsto (fun ε : ℝ ↦ ∫ y in Q1, F_rhs y * (η0 ε y * ηl ε y))
      (𝓝[>] 0) (𝓝 (∫ y in Q1, F_rhs y)) :=
    tendsto_setIntegral_mul_cutoff hQ1_open.measurableSet hF_rhs_int
      (fun _ _ ↦ (contDiff_cut1D_neg i0 a).continuous.mul (contDiff_cut1D_pos il).continuous)
      (fun _ _ y _ ↦ by
        rw [abs_mul]
        calc |η0 _ y| * |ηl _ y| ≤ 1 * 1 :=
              mul_le_mul (abs_cut1D_le_one _) (abs_cut1D_le_one _) (abs_nonneg _) zero_le_one
          _ = 1 := mul_one 1)
      (fun y hy ↦ by
        simpa [mul_one] using (tendsto_cut1D_div_one (sub_pos.2 hy.2.1)).mul
          (tendsto_cut1D_div_one hy.2.2))
  have hJ_c : ContinuousOn (fun y ↦ |(fderiv ℝ (cylΦ C) y).det|) Q1_cl :=
    continuous_abs.comp_continuousOn
      ((ContinuousLinearMap.contDiff_det (r := 0)).continuous.comp_continuousOn
        (((contDiffOn_cylΦ C).of_le one_le_two).continuousOn_fderiv_of_isOpen
          (isOpen_cylTubeBig C) le_rfl |>.mono hQ1_cl_sub))
  obtain ⟨M_dir0, hM_dir0⟩ :=
    (hψc.isCompact.inter_right isClosed_closure).exists_bound_of_continuousOn
    (((hJ_c.mul ((EuclideanSpace.proj i0 :
      EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous.comp_continuousOn hgv₀_cont)).neg).mono
      hsub_cl)
  have hlim_dir : Tendsto (fun ε : ℝ ↦
      ∫ y in Q1, ψ y * (ε⁻¹ * deriv cut1D ((a - y i0) / ε)) * H_dir ε y) (𝓝[>] 0) (𝓝 0) :=
    tendsto_dirichletStrip_zero hR i0 a hQ1_open.measurableSet inter_subset_left
      hψ_cd hψc hψs hψ0 (le_max_right M_dir0 0) fun ε _ y ⟨hyQ, hyψ⟩ ↦ by
        dsimp only [H_dir]
        rw [abs_mul]
        have h1 : |ηl ε y| ≤ 1 := abs_cut1D_le_one _
        have h2 : |-(|(fderiv ℝ (cylΦ C) y).det| * (∇ v₀ y) i0)| ≤ max M_dir0 0 := by
          have hle : |-(|(fderiv ℝ (cylΦ C) y).det| * (∇ v₀ y) i0)| ≤ M_dir0 := by
            simpa [Real.norm_eq_abs] using hM_dir0 y ⟨hyψ, subset_closure hyQ⟩
          exact hle.trans (le_max_left M_dir0 0)
        calc |ηl ε y| * |-(|(fderiv ℝ (cylΦ C) y).det| * (∇ v₀ y) i0)|
            ≤ 1 * max M_dir0 0 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = max M_dir0 0 := one_mul _
  have hG_neu_cont : ContinuousOn G_neu (closure Q1 ∩ B) := by
    rw [hcl_Q1]
    exact hJ_c.mul ((EuclideanSpace.proj il :
      EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous.comp_continuousOn hgv₀_cont)
  have hlim_neu : Tendsto (fun ε : ℝ ↦
      ∫ y in Q1, ψ y * (ε⁻¹ * deriv cut1D (y il / ε)) * G_neu y * η0 ε y) (𝓝[>] 0) (𝓝 0) :=
    tendsto_neumannStrip_zero hR il hy₀_last hQ1_open.measurableSet inter_subset_left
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
        have hmem : WithLp.toLp 2 (fun j ↦ if j = il then (0 : ℝ) else y j) ∈ Q1_cl :=
          ⟨hprojB, by simp [hne, (show y i0 < a from hy.2.1).le], by simp⟩
        rw [← hcl_Q1] at hmem
        exact hmem.1)
      hψ_cd hψc hψs hG_neu_cont
      (fun y hy hyil ↦ by
        rw [hcl_Q1] at hy
        have h0 : (∇ v₀ y) il = 0 := hneu y hy.1 hy.2.1 hyil
        simp [G_neu, h0])
      zero_le_one (fun ε _ y _ ↦ abs_cut1D_le_one _)
  have hlim_sum : Tendsto (fun ε : ℝ ↦
      (∫ y in Q1, F_lhs y * (η0 ε y * ηl ε y)) +
        (∫ y in Q1, ψ y * (ε⁻¹ * deriv cut1D ((a - y i0) / ε)) * H_dir ε y) +
        (∫ y in Q1, ψ y * (ε⁻¹ * deriv cut1D (y il / ε)) * G_neu y * η0 ε y))
      (𝓝[>] 0) (𝓝 (∫ y in Q1, F_lhs y)) := by
    simpa [add_zero] using (hlim_L1.add hlim_dir).add hlim_neu
  have hlim_sum_eq : Tendsto (fun ε : ℝ ↦ ∫ y in Q1, F_rhs y * (η0 ε y * ηl ε y))
      (𝓝[>] 0) (𝓝 (∫ y in Q1, F_lhs y)) :=
    hlim_sum.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ hL_eps ε hε)
  exact tendsto_nhds_unique hlim_sum_eq hlim_R

end CornerWeakPDE

end PDE.CornerWeak
