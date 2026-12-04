module

public import PaperLib.Dynamics.Complex.ClassK
public import TauCeti.Analysis.Complex.RiemannSurface.Degree

import PaperLib.Dynamics.Complex.ClassK.Surrounding
import PaperLib.Dynamics.Complex.Multiplier.Basin
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Complex.Conformal.Montel.Basic
import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values
import TauCeti.Analysis.Complex.RiemannSurface.LocalNormalForm
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

/-!
# Immediate Attracting and Superattracting Basins for Rational Sphere Maps

Topological and holomorphic theory of immediate attracting and superattracting basins for bundled
finite holomorphic self-maps of the Riemann sphere `OnePoint ℂ` under standard Lean axioms
(building on `PaperLib.Dynamics.Complex.ClassK` and
`PaperLib.Dynamics.Complex.ClassK.Surrounding`):

1. **Class $\mathbb{K}$ bridge and empty Julia interior**: every finite holomorphic sphere map lies
   in `Dynamics.IsClassK ∅`, and whenever its Fatou set is nonempty the spherical Julia set has
   empty interior.
2. **Immediate attracting and superattracting basins**: definition of `Dynamics.immediateBasin`,
   vanishing manifold derivative at points of local multiplicity at least $2$, local contracting
   coordinate discs, complete forward invariance, full-basin orbit convergence
   (`IsAttractingBasin`), and disjointness of the basin frontier from basin preimages.
3. **Boundary pole of an unbounded immediate superattracting basin**: when $\infty$ is a simple
   fixed point in the spherical Julia set and a finite superattracting fixed point has planarly
   unbounded immediate basin, the frontier of that immediate basin contains a finite pole.

## Main declarations

* `Dynamics.IsClassK.of_finiteHolomorphicMap`,
  `Dynamics.IsClassK.interior_sphereJuliaSet_eq_empty_of_nonempty_sphereFatouSet`
* `Dynamics.immediateBasin`, `Dynamics.immediateBasin_def`, `Dynamics.mem_immediateBasin_iff`,
  `Dynamics.immediateBasin_subset_sphereFatouSet`, `Dynamics.isOpen_immediateBasin`,
  `Dynamics.mfderiv_eq_zero_of_two_le_localMultiplicity`,
  `Dynamics.exists_ball_subset_immediateBasin`,
  `Dynamics.mem_sphereFatouSet_of_fixedPt_norm_mfderiv_lt_one`,
  `Dynamics.image_immediateBasin_eq`, `Dynamics.isInvariantFatouComponent_immediateBasin`,
  `Dynamics.isAttractingBasin_immediateBasin`,
  `Dynamics.frontier_immediateBasin_disjoint_preimage_immediateBasin`,
  `Dynamics.mem_sphereFatouSet_of_fixedPt_two_le_localMultiplicity`,
  `Dynamics.exists_ball_subset_immediateBasin_of_two_le_localMultiplicity`,
  `Dynamics.isInvariantFatouComponent_immediateBasin_of_two_le_localMultiplicity`,
  `Dynamics.image_immediateBasin_eq_of_two_le_localMultiplicity`,
  `Dynamics.isAttractingBasin_immediateBasin_of_two_le_localMultiplicity`
* `Dynamics.exists_pole_mem_frontier_immediateBasin_of_unbounded`
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric OnePoint Set Topology
open scoped Manifold OnePoint

/-! ### Section 1: Class $\mathbb{K}$ Bridge and Empty Interior of the Julia Set -/

section EmptyJuliaInterior

/-- Every bundled finite holomorphic self-map of `OnePoint ℂ` belongs to class $\mathbb{K}$ with
empty singularity set. -/
theorem IsClassK.of_finiteHolomorphicMap
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) :
    IsClassK ∅ f := by
  obtain ⟨x₁, x₂, hne⟩ := f.nonconstant
  exact isClassK_empty_of_mdifferentiable_of_ne f.holomorphic hne

private lemma exists_coe_mem_of_isOpen_nonempty {W : Set (OnePoint ℂ)} (hW : IsOpen W)
    (hne : W.Nonempty) : ∃ z : ℂ, (z : OnePoint ℂ) ∈ W := by
  obtain ⟨x, hx⟩ := hne
  induction x using OnePoint.rec with
  | coe z => exact ⟨z, hx⟩
  | infty =>
    obtain ⟨K, ⟨_, hK_cpt⟩, hK_sub⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp (hW.mem_nhds hx)
    obtain ⟨R, hR⟩ := hK_cpt.isBounded.subset_ball (0 : ℂ)
    let z : ℂ := ((max R 0 + 1 : ℝ) : ℂ)
    refine ⟨z, hK_sub (Or.inl ⟨z, fun hzK ↦ ?_, rfl⟩)⟩
    have hlt : ‖z‖ < R := by simpa [mem_ball_zero_iff] using hR hzK
    have hnorm : ‖z‖ = max R 0 + 1 := by
      dsimp only [z]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < max R 0 + 1)]
    linarith [le_max_left R 0]

private lemma mdifferentiable_iterate_of_isClassK_empty {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK ∅ f) (n : ℕ) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f^[n]) := by
  have hf_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := fun x ↦ hf.mdifferentiableAt (by simp)
  induction n with
  | zero => exact mdifferentiable_id
  | succ n ih => simpa only [Function.iterate_succ'] using hf_md.comp ih

private lemma mapsTo_iterate_sphereJuliaSet_of_empty {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK ∅ f) (n : ℕ) : MapsTo (f^[n]) (sphereJuliaSet ∅ f) (sphereJuliaSet ∅ f) := by
  induction n with
  | zero => exact mapsTo_id _
  | succ n ih =>
    intro x hx; rw [Function.iterate_succ_apply']
    exact hf.mapsTo_sphereJuliaSet_inter_compl ⟨ih hx, by simp⟩

private lemma isNormalIterateOn_image_coe_of_bounded {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK ∅ f) (M : GL (Fin 2) ℂ) {B : Set ℂ} (hB : IsOpen B) {C : ℝ}
    {g : ℕ → ℂ → ℂ}
    (hg_eq : ∀ n, ∀ z ∈ B, M • f^[n] (z : OnePoint ℂ) = ((g n z : ℂ) : OnePoint ℂ))
    (hg_le : ∀ n, ∀ z ∈ B, ‖g n z‖ ≤ C) :
    IsNormalIterateOn ∅ f (OnePoint.some '' B) := by
  have hg_diff : ∀ n : ℕ, DifferentiableOn ℂ (g n) B := fun n z hz ↦ by
    have hne_inf : M • f^[n] (z : OnePoint ℂ) ≠ ∞ := (hg_eq n z hz) ▸ OnePoint.coe_ne_infty _
    have hM_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : OnePoint ℂ ↦ M • x) :=
      (contMDiff_const_smul (I := 𝓘(ℂ)) (n := 1) M).mdifferentiable one_ne_zero
    have hcomp_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ ↦ M • f^[n] (w : OnePoint ℂ)) z :=
      (hM_md _).comp z ((mdifferentiable_iterate_of_isClassK_empty hf n _).comp z
        (OnePoint.mdifferentiableAt_coe_comp_iff.mpr mdifferentiableAt_id))
    have haff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.affineChart ∘
        fun w : ℂ ↦ M • f^[n] (w : OnePoint ℂ)) z :=
      ((OnePoint.mdifferentiableAt_iff_of_ne_infty
        (f := fun w : ℂ ↦ M • f^[n] (w : OnePoint ℂ)) hne_inf).mp hcomp_md).2
    have hev : (OnePoint.affineChart ∘ fun w : ℂ ↦ M • f^[n] (w : OnePoint ℂ)) =ᶠ[𝓝 z] g n := by
      filter_upwards [hB.mem_nhds hz] with w hw; simp [hg_eq n w hw]
    exact (mdifferentiableAt_iff_differentiableAt.mp
      (haff.congr_of_eventuallyEq hev.symm)).differentiableWithinAt
  have hg_bdd : TauCeti.IsLocallyBoundedOn g B :=
    TauCeti.isLocallyBoundedOn_of_forall_norm_le hg_le
  refine isNormalIterateOn_of_subseq_tendstoLocallyUniformlyOn (by simp) (fun _ ↦ by simp)
    (fun n ↦ (mdifferentiable_iterate_of_isClassK_empty hf n).continuous.continuousOn) fun ψ _ ↦ ?_
  obtain ⟨φ, h₀, hφ, hh₀_diff, hh₀_conv⟩ :=
    TauCeti.montel hB (fun k ↦ hg_diff (ψ k)) (hg_bdd.comp ψ)
  let Φ := fun w : ℂ ↦ riemannSphereEquiv (M⁻¹ • (w : OnePoint ℂ))
  have hΦ_uc : UniformContinuousOn Φ (Metric.closedBall (0 : ℂ) C) :=
    (isCompact_closedBall (0 : ℂ) C).uniformContinuousOn_of_continuous <|
      (riemannSphereEquiv.continuous.comp
        ((continuous_const_smul M⁻¹).comp OnePoint.continuous_coe)).continuousOn
  have hh₀_le : ∀ z ∈ B, ‖h₀ z‖ ≤ C := fun z hz ↦
    le_of_tendsto (hh₀_conv.tendsto_at hz).norm
      (Eventually.of_forall fun k ↦ hg_le (ψ (φ k)) z hz)
  let h : OnePoint ℂ → OnePoint ℂ := fun x ↦ M⁻¹ • (h₀ (OnePoint.affineChart x) : OnePoint ℂ)
  have hh_cont : ContinuousOn h (OnePoint.some '' B) := by
    refine (continuous_const_smul M⁻¹).comp_continuousOn
      (OnePoint.continuous_coe.comp_continuousOn (hh₀_diff.continuousOn.comp
        (OnePoint.affineChart.continuousOn.mono ?_) ?_))
    · rintro _ ⟨z, _, rfl⟩; simp [OnePoint.affineChart_source]
    · rintro _ ⟨z, hz, rfl⟩; rw [OnePoint.affineChart_coe]; exact hz
  refine ⟨φ, h, hφ, hh_cont, ?_⟩
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (OnePoint.isOpenEmbedding_coe.isOpenMap _ hB)]
  intro K hKUB hK
  have hK_src : K ⊆ OnePoint.affineChart.source := fun x hx ↦ by
    obtain ⟨z, _, rfl⟩ := hKUB hx; simp [OnePoint.affineChart_source]
  let K' : Set ℂ := OnePoint.affineChart '' K
  have hK'_cpt : IsCompact K' :=
    hK.image_of_continuousOn (OnePoint.affineChart.continuousOn.mono hK_src)
  have hK'_sub : K' ⊆ B := by
    rintro _ ⟨x, hx, rfl⟩; obtain ⟨z, hz, rfl⟩ := hKUB hx; rw [OnePoint.affineChart_coe]; exact hz
  have hunif_g := (tendstoLocallyUniformlyOn_iff_forall_isCompact hB).mp hh₀_conv K' hK'_sub hK'_cpt
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp hΦ_uc ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_g η hη] with k hk x hxK
  obtain ⟨z, hzB, rfl⟩ := hKUB hxK
  have h1 : Φ (g (ψ (φ k)) z) = riemannSphereEquiv (f^[ψ (φ k)] (z : OnePoint ℂ)) := by
    dsimp only [Φ]; rw [← hg_eq (ψ (φ k)) z hzB, inv_smul_smul]
  have h2 : Φ (h₀ z) = riemannSphereEquiv (h (z : OnePoint ℂ)) := by simp [Φ, h]
  simpa [Function.comp_apply, h1, h2] using hη_uc (h₀ z)
    (mem_closedBall_zero_iff.mpr (hh₀_le z hzB)) (g (ψ (φ k)) z)
    (mem_closedBall_zero_iff.mpr (hg_le (ψ (φ k)) z hzB))
    (hk z ⟨(z : OnePoint ℂ), hxK, OnePoint.affineChart_coe z⟩)

/-- For any globally holomorphic class-$\mathbb{K}$ map (`IsClassK ∅ f`) whose spherical Fatou set
is nonempty, the spherical Julia set has empty interior. -/
theorem IsClassK.interior_sphereJuliaSet_eq_empty_of_nonempty_sphereFatouSet
    {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK ∅ f) (hF : (sphereFatouSet ∅ f).Nonempty) :
    interior (sphereJuliaSet ∅ f) = ∅ := by
  by_contra hne
  obtain ⟨c₀, hc₀F⟩ := exists_coe_mem_of_isOpen_nonempty (isOpen_sphereFatouSet ∅ f) hF
  obtain ⟨δ₀, hδ₀, hball_F⟩ := Metric.isOpen_iff.mp
    ((isOpen_sphereFatouSet ∅ f).preimage OnePoint.continuous_coe) c₀ hc₀F
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  have hclosed_F : OnePoint.some '' Metric.closedBall c₀ δ ⊆ sphereFatouSet ∅ f := by
    rintro _ ⟨w, hw, rfl⟩; exact hball_F (closedBall_subset_ball (half_lt_self hδ₀) hw)
  obtain ⟨z₁, hz₁J⟩ := exists_coe_mem_of_isOpen_nonempty isOpen_interior
    (nonempty_iff_ne_empty.mpr hne)
  obtain ⟨r, hr, hball_J⟩ := Metric.isOpen_iff.mp
    (isOpen_interior.preimage OnePoint.continuous_coe) z₁ hz₁J
  let M_mat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => -c₀
  let M : GL (Fin 2) ℂ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero M_mat (by simp [M_mat, Matrix.det_fin_two])
  have hM_bound : ∀ y : OnePoint ℂ, y ∉ OnePoint.some '' Metric.closedBall c₀ δ →
      ∃ u ∈ Metric.ball (0 : ℂ) δ⁻¹, M • y = (u : OnePoint ℂ) := fun y hy ↦ by
    induction y using OnePoint.rec with
    | infty =>
      refine ⟨0, mem_ball_self (inv_pos.mpr hδ), ?_⟩
      rw [OnePoint.smul_infty_eq_ite]; simp [M, M_mat, Matrix.GeneralLinearGroup.mkOfDetNeZero]
    | coe w =>
      have hw_dist : δ < ‖w - c₀‖ := by
        rw [← dist_eq_norm]; exact lt_of_not_ge fun hle ↦ hy ⟨w, mem_closedBall.mpr hle, rfl⟩
      have hw_ne : w + -c₀ ≠ 0 := by
        rw [← sub_eq_add_neg]; exact norm_ne_zero_iff.mp (hδ.trans hw_dist).ne'
      refine ⟨(w - c₀)⁻¹, by rw [mem_ball_zero_iff, norm_inv]; exact inv_strictAnti₀ hδ hw_dist,
        ?_⟩
      rw [OnePoint.smul_some_eq_ite]
      simp [M, M_mat, Matrix.GeneralLinearGroup.mkOfDetNeZero, hw_ne, sub_eq_add_neg]
  let g : ℕ → ℂ → ℂ := fun n z ↦ OnePoint.affineChart (M • f^[n] (z : OnePoint ℂ))
  have hg_spec : ∀ n : ℕ, ∀ z ∈ Metric.ball z₁ r,
      M • f^[n] (z : OnePoint ℂ) = ((g n z : ℂ) : OnePoint ℂ) ∧ ‖g n z‖ ≤ δ⁻¹ := fun n z hz ↦ by
    have hfnJ := mapsTo_iterate_sphereJuliaSet_of_empty hf n (interior_subset (hball_J hz))
    obtain ⟨u, hu_ball, hu_eq⟩ := hM_bound _ (fun hmem ↦ hfnJ (hclosed_F hmem))
    have hgu : g n z = u := by simp [g, hu_eq]
    exact ⟨by rw [hgu, hu_eq], (by simpa [hgu, mem_ball_zero_iff] using hu_ball : ‖g n z‖ < δ⁻¹).le⟩
  have hUB_norm := isNormalIterateOn_image_coe_of_bounded hf M isOpen_ball
    (fun n z hz ↦ (hg_spec n z hz).1) (fun n z hz ↦ (hg_spec n z hz).2)
  exact interior_subset hz₁J (subset_sphereFatouSet_of_isNormalIterateOn
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball) hUB_norm ⟨z₁, mem_ball_self hr, rfl⟩)

end EmptyJuliaInterior

/-! ### Section 2: Immediate Basin of an Attracting or Superattracting Fixed Point -/

section ImmediateBasin

/-- The **immediate basin** of `x₀ : OnePoint ℂ` under `f : OnePoint ℂ → OnePoint ℂ` is the
connected component of `x₀` in `sphereFatouSet ∅ f` (empty when `x₀ ∉ sphereFatouSet ∅ f`). -/
noncomputable def immediateBasin (f : OnePoint ℂ → OnePoint ℂ)
    (x₀ : OnePoint ℂ) : Set (OnePoint ℂ) :=
  connectedComponentIn (sphereFatouSet ∅ f) x₀

/-- Definitional unfolding of `Dynamics.immediateBasin`. -/
theorem immediateBasin_def (f : OnePoint ℂ → OnePoint ℂ) (x₀ : OnePoint ℂ) :
    immediateBasin f x₀ = connectedComponentIn (sphereFatouSet ∅ f) x₀ := rfl

@[simp, grind =]
theorem mem_immediateBasin_iff {f : OnePoint ℂ → OnePoint ℂ} {x₀ x : OnePoint ℂ} :
    x ∈ immediateBasin f x₀ ↔ x ∈ connectedComponentIn (sphereFatouSet ∅ f) x₀ := Iff.rfl

/-- Every immediate basin is contained in `sphereFatouSet ∅ f`. -/
theorem immediateBasin_subset_sphereFatouSet (f : OnePoint ℂ → OnePoint ℂ) (x₀ : OnePoint ℂ) :
    immediateBasin f x₀ ⊆ sphereFatouSet ∅ f := connectedComponentIn_subset _ _

/-- Every immediate basin is an open subset of `OnePoint ℂ`. -/
theorem isOpen_immediateBasin (f : OnePoint ℂ → OnePoint ℂ) (x₀ : OnePoint ℂ) :
    IsOpen (immediateBasin f x₀) := by
  by_cases hx₀ : x₀ ∈ sphereFatouSet ∅ f
  · exact IsFatouComponent.isOpen ⟨x₀, hx₀, rfl⟩
  · rw [immediateBasin_def, connectedComponentIn_eq_empty hx₀]; exact isOpen_empty

/-- At any point where a finite holomorphic sphere map has local multiplicity at least $2$, its
manifold derivative vanishes. -/
theorem mfderiv_eq_zero_of_two_le_localMultiplicity
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ))
    {x : OnePoint ℂ} (hx : 2 ≤ TauCeti.RiemannSurface.localMultiplicity f x) :
    mfderiv 𝓘(ℂ) 𝓘(ℂ) f x (1 : ℂ) = 0 := by
  set c := chartAt ℂ x; set c' := chartAt ℂ (f x)
  have hcx : x ∈ c.source := mem_chart_source ℂ x
  let F : ℂ → ℂ := fun z ↦ c' (f (c.symm z))
  have hFa : AnalyticAt ℂ F (c x) :=
    TauCeti.analyticAt_chartAt_comp_comp_chartAt_symm (.of_forall f.holomorphic)
  have hd0 : deriv F (c x) = 0 := by_contra fun hd_ne ↦ by
    have h1 := hFa.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hd_ne
    simp only [F, c.left_inv hcx] at h1
    have hmult : TauCeti.RiemannSurface.localMultiplicity f x = 1 := by
      rw [TauCeti.RiemannSurface.localMultiplicity_def, analyticOrderNatAt, h1, ENat.toNat_one]
    omega
  have hmfd := OnePoint.mfderiv_apply_eq_of_hasDerivAt (f.holomorphic x) .rfl
    (hd0 ▸ hFa.differentiableAt.hasDerivAt) (1 : ℂ)
  rwa [zero_mul] at hmfd

private lemma exists_local_contraction_ball
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) {ζ : ℂ}
    (hζ_fix : f (ζ : OnePoint ℂ) = (ζ : OnePoint ℂ))
    (hζ_attr : @norm ℂ _ (mfderiv 𝓘(ℂ) 𝓘(ℂ) f (ζ : OnePoint ℂ) (1 : ℂ)) < 1) :
    ∃ (ε ρ : ℝ), 0 < ε ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      (∀ z ∈ Metric.ball ζ ε, ‖(OnePoint.affineChart ∘ f ∘ OnePoint.some) z - ζ‖ ≤ ρ * ‖z - ζ‖) ∧
      MapsTo (OnePoint.affineChart ∘ f ∘ OnePoint.some) (Metric.ball ζ ε) (Metric.ball ζ ε) ∧
      (∀ z ∈ Metric.ball ζ ε, ∀ n : ℕ,
        f^[n] (z : OnePoint ℂ) =
          (((OnePoint.affineChart ∘ f ∘ OnePoint.some)^[n] z : ℂ) : OnePoint ℂ) ∧
        ‖(OnePoint.affineChart ∘ f ∘ OnePoint.some)^[n] z - ζ‖ ≤ ρ ^ n * ε) ∧
      IsNormalIterateOn ∅ f (OnePoint.some '' Metric.ball ζ ε) := by
  let g : ℂ → ℂ := OnePoint.affineChart ∘ f ∘ OnePoint.some
  have hf_ζ_ne : f (ζ : OnePoint ℂ) ≠ ∞ := hζ_fix.symm ▸ OnePoint.coe_ne_infty ζ
  obtain ⟨r₁, hr₁, hball_r₁⟩ := Metric.nhds_basis_ball.mem_iff.mp
    ((f.holomorphic.continuous.comp OnePoint.continuous_coe).continuousAt.tendsto.eventually
      (OnePoint.isClosed_infty.isOpen_compl.mem_nhds hf_ζ_ne))
  have hg_diff_ζ : DifferentiableAt ℂ g ζ := by
    have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ ↦ f (z : OnePoint ℂ)) ζ :=
      (f.holomorphic _).comp ζ (OnePoint.mdifferentiableAt_coe_comp_iff.mpr mdifferentiableAt_id)
    exact mdifferentiableAt_iff_differentiableAt.mp
      (((OnePoint.mdifferentiableAt_iff_of_ne_infty
        (f := fun z : ℂ ↦ f (z : OnePoint ℂ)) hf_ζ_ne).mp hcomp).2)
  have hg_fix : IsFixedPt g ζ := by simp [IsFixedPt, g, hζ_fix]
  have hderiv_eq : deriv g ζ = (mfderiv 𝓘(ℂ) 𝓘(ℂ) f (ζ : OnePoint ℂ) (1 : ℂ) : ℂ) := by
    have hφ : chartAt ℂ (f (ζ : OnePoint ℂ)) ∘ f ∘ (chartAt ℂ (ζ : OnePoint ℂ)).symm =ᶠ[𝓝
        (chartAt ℂ (ζ : OnePoint ℂ) (ζ : OnePoint ℂ))] g := by
      rw [hζ_fix, OnePoint.chartAt_coe]; exact Filter.Eventually.of_forall fun w ↦ by simp [g]
    have hc : HasDerivAt g (deriv g ζ) (chartAt ℂ (ζ : OnePoint ℂ) (ζ : OnePoint ℂ)) := by
      rw [OnePoint.chartAt_coe, OnePoint.affineChart_coe]; exact hg_diff_ζ.hasDerivAt
    have hmfd := OnePoint.mfderiv_apply_eq_of_hasDerivAt (f.holomorphic _) hφ hc (1 : ℂ)
    rw [mul_one] at hmfd; exact hmfd.symm
  have hnorm_lt : ‖deriv g ζ‖ < 1 := by rw [hderiv_eq]; exact hζ_attr
  have hattr : IsAttractingFixedPt g ζ := ⟨hg_fix, hg_diff_ζ, by simpa [fixedPtMultiplier_def]⟩
  let ρ : ℝ := (‖deriv g ζ‖ + 1) / 2
  have hρ_lo : ‖deriv g ζ‖ < ρ := by dsimp [ρ]; linarith
  have hρ_hi : ρ < 1 := by dsimp [ρ]; linarith
  have hρ_nn : 0 ≤ ρ := (norm_nonneg _).trans hρ_lo.le
  obtain ⟨r₂, hr₂, -, hstep, -, -⟩ := hattr.exists_ball_mapsTo_and_norm_iterate_le hρ_lo hρ_hi
  let ε : ℝ := min r₁ r₂
  have hε : 0 < ε := lt_min hr₁ hr₂
  have hmaps : MapsTo g (Metric.ball ζ ε) (Metric.ball ζ ε) := fun z hz ↦ by
    have hz₂ : z ∈ Metric.ball ζ r₂ := ball_subset_ball (min_le_right _ _) hz
    rw [mem_ball, dist_eq_norm] at hz ⊢
    calc ‖g z - ζ‖ ≤ ρ * ‖z - ζ‖ := hstep z hz₂
      _ ≤ 1 * ‖z - ζ‖ := mul_le_mul_of_nonneg_right hρ_hi.le (norm_nonneg _)
      _ < ε := by simpa using hz
  have hiter : ∀ z ∈ Metric.ball ζ ε, ∀ n : ℕ,
      f^[n] (z : OnePoint ℂ) = ((g^[n] z : ℂ) : OnePoint ℂ) ∧ ‖g^[n] z - ζ‖ ≤ ρ ^ n * ε := by
    intro z hz n
    induction n with
    | zero => exact ⟨rfl, by rw [pow_zero, one_mul, ← dist_eq_norm]; exact (mem_ball.mp hz).le⟩
    | succ n ih =>
      have hgn_mem : g^[n] z ∈ Metric.ball ζ ε := hmaps.iterate n hz
      have hfn_src : f (g^[n] z : OnePoint ℂ) ∈ OnePoint.affineChart.source := by
        simpa [OnePoint.affineChart_source] using hball_r₁ (ball_subset_ball (min_le_left _ _)
          hgn_mem)
      have hstep_coe : f (g^[n] z : OnePoint ℂ) = ((g (g^[n] z) : ℂ) : OnePoint ℂ) := by
        simpa [g] using (OnePoint.affineChart.left_inv hfn_src).symm
      refine ⟨by rw [Function.iterate_succ_apply' f n, ih.1, hstep_coe,
        ← Function.iterate_succ_apply' g n], ?_⟩
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hstep (g^[n] z) (ball_subset_ball (min_le_right _ _) hgn_mem)).trans
        (mul_le_mul_of_nonneg_left ih.2 hρ_nn)
  have hnorm : IsNormalIterateOn ∅ f (OnePoint.some '' Metric.ball ζ ε) :=
    isNormalIterateOn_image_coe_of_bounded (IsClassK.of_finiteHolomorphicMap f) 1 isOpen_ball
      (g := fun n z ↦ g^[n] z) (fun n z hz ↦ by simpa using (hiter z hz n).1)
      fun n z hz ↦ by
        have h1 : ‖g^[n] z - ζ‖ < ε := by
          simpa [mem_ball, dist_eq_norm] using hmaps.iterate n hz
        calc ‖g^[n] z‖ = ‖(g^[n] z - ζ) + ζ‖ := by ring_nf
          _ ≤ ‖g^[n] z - ζ‖ + ‖ζ‖ := norm_add_le _ _
          _ ≤ ε + ‖ζ‖ := by linarith
  exact ⟨ε, ρ, hε, hρ_nn, hρ_hi, fun z hz ↦ hstep z (ball_subset_ball (min_le_right _ _) hz),
    hmaps, hiter, hnorm⟩

/-- Around any finite attracting fixed point $\zeta \in \mathbb{C}$ of a finite holomorphic sphere
map, an open Euclidean ball lies inside `immediateBasin f (ζ : OnePoint ℂ)`. -/
theorem exists_ball_subset_immediateBasin
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) {ζ : ℂ}
    (hζ_fix : f (ζ : OnePoint ℂ) = (ζ : OnePoint ℂ))
    (hζ_attr : @norm ℂ _ (mfderiv 𝓘(ℂ) 𝓘(ℂ) f (ζ : OnePoint ℂ) (1 : ℂ)) < 1) :
    ∃ ε > 0, OnePoint.some '' Metric.ball ζ ε ⊆ immediateBasin f (ζ : OnePoint ℂ) := by
  obtain ⟨ε, _, hε, _, _, _, _, _, hnorm⟩ := exists_local_contraction_ball f hζ_fix hζ_attr
  have hsubF := subset_sphereFatouSet_of_isNormalIterateOn
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball) hnorm
  exact ⟨ε, hε, ((convex_ball ζ ε).isPreconnected.image OnePoint.some
    OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn ⟨ζ, mem_ball_self hε, rfl⟩
    hsubF⟩

/-- Every finite attracting fixed point of a finite holomorphic sphere map lies in its spherical
Fatou set. -/
theorem mem_sphereFatouSet_of_fixedPt_norm_mfderiv_lt_one
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) {ζ : ℂ}
    (hζ_fix : f (ζ : OnePoint ℂ) = (ζ : OnePoint ℂ))
    (hζ_attr : @norm ℂ _ (mfderiv 𝓘(ℂ) 𝓘(ℂ) f (ζ : OnePoint ℂ) (1 : ℂ)) < 1) :
    (ζ : OnePoint ℂ) ∈ sphereFatouSet ∅ f := by
  obtain ⟨ε, hε, hsub⟩ := exists_ball_subset_immediateBasin f hζ_fix hζ_attr
  exact immediateBasin_subset_sphereFatouSet f _ (hsub ⟨ζ, mem_ball_self hε, rfl⟩)

/-- A finite holomorphic sphere map sends the immediate basin of a finite attracting fixed point
surjectively onto itself. -/
theorem image_immediateBasin_eq
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) {ζ : ℂ}
    (hζ_fix : f (ζ : OnePoint ℂ) = (ζ : OnePoint ℂ))
    (hζ_attr : @norm ℂ _ (mfderiv 𝓘(ℂ) 𝓘(ℂ) f (ζ : OnePoint ℂ) (1 : ℂ)) < 1) :
    f '' immediateBasin f (ζ : OnePoint ℂ) = immediateBasin f (ζ : OnePoint ℂ) := by
  have hζF := mem_sphereFatouSet_of_fixedPt_norm_mfderiv_lt_one f hζ_fix hζ_attr
  obtain ⟨w, _, hw_eq⟩ := (IsClassK.of_finiteHolomorphicMap f).isFatouComponent_image
    ⟨(ζ : OnePoint ℂ), hζF, rfl⟩
  have hζ_img : (ζ : OnePoint ℂ) ∈ f '' immediateBasin f (ζ : OnePoint ℂ) :=
    ⟨(ζ : OnePoint ℂ), mem_connectedComponentIn hζF, hζ_fix⟩
  rw [immediateBasin_def] at hζ_img ⊢
  rw [hw_eq] at hζ_img ⊢
  exact connectedComponentIn_eq hζ_img

/-- The immediate basin of a finite attracting fixed point of a finite holomorphic sphere map is an
invariant Fatou component. -/
theorem isInvariantFatouComponent_immediateBasin
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) {ζ : ℂ}
    (hζ_fix : f (ζ : OnePoint ℂ) = (ζ : OnePoint ℂ))
    (hζ_attr : @norm ℂ _ (mfderiv 𝓘(ℂ) 𝓘(ℂ) f (ζ : OnePoint ℂ) (1 : ℂ)) < 1) :
    IsInvariantFatouComponent ∅ f (immediateBasin f (ζ : OnePoint ℂ)) :=
  ⟨⟨(ζ : OnePoint ℂ), mem_sphereFatouSet_of_fixedPt_norm_mfderiv_lt_one f hζ_fix hζ_attr, rfl⟩,
    mapsTo_iff_image_subset.mpr (image_immediateBasin_eq f hζ_fix hζ_attr).le⟩

private lemma eventuallyEq_const_of_mem_closure_sphereLimit
    {F : ℕ → OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)} {h : OnePoint ℂ → OnePoint ℂ}
    {ζ : ℂ} (hU : IsOpen U) (hF_md : ∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (F k))
    (hh_cont : ContinuousOn h U)
    (hh_conv : TendstoLocallyUniformlyOn (fun k ↦ riemannSphereEquiv ∘ F k)
      (riemannSphereEquiv ∘ h) atTop U)
    {x : OnePoint ℂ} (hxU : x ∈ U)
    (hx_cl : x ∈ closure {y ∈ U | h =ᶠ[𝓝 y] Function.const _ (ζ : OnePoint ℂ)}) :
    h =ᶠ[𝓝 x] Function.const _ (ζ : OnePoint ℂ) := by
  have hh_at : ContinuousAt h x := hh_cont.continuousAt (hU.mem_nhds hxU)
  have hhx : h x = (ζ : OnePoint ℂ) := by_contra fun hne ↦ by
    obtain ⟨O₁, O₂, hO₁, hO₂, hhxO₁, hζO₂, hdisj⟩ := t2_separation hne
    obtain ⟨y, hyO, hyS⟩ := mem_closure_iff_nhds.mp hx_cl _
      (Filter.inter_mem (hU.mem_nhds hxU) (hh_at.tendsto.eventually (hO₁.mem_nhds hhxO₁)))
    exact hdisj.notMem_of_mem_left hyO.2 (hyS.2.self_of_nhds.symm ▸ hζO₂)
  set c := chartAt ℂ x
  have hcx : x ∈ c.source := mem_chart_source ℂ x
  have hball1_open : IsOpen (OnePoint.some '' Metric.ball ζ 1) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp <|
    Filter.inter_mem (c.open_target.mem_nhds (c.map_source hcx))
      ((c.continuousAt_symm (c.map_source hcx)).preimage_mem_nhds <| by
        rw [c.left_inv hcx]; exact Filter.inter_mem (hU.mem_nhds hxU)
          (hh_at.tendsto.eventually
            (hball1_open.mem_nhds (hhx ▸ ⟨ζ, mem_ball_self zero_lt_one, rfl⟩))))
  let r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hcb_sub : Metric.closedBall (c x) r ⊆ Metric.ball (c x) r₀ :=
    closedBall_subset_ball (half_lt_self hr₀)
  let K : Set (OnePoint ℂ) := c.symm '' Metric.closedBall (c x) r
  have hK_cpt : IsCompact K := (isCompact_closedBall (c x) r).image_of_continuousOn
    (c.continuousOn_symm.mono fun w hw ↦ (hr₀_sub (hcb_sub hw)).1)
  have hK_sub : K ⊆ U := by rintro _ ⟨w, hw, rfl⟩; exact (hr₀_sub (hcb_sub hw)).2.1
  let C₁ := riemannSphereEquiv '' (OnePoint.some '' Metric.closedBall ζ 1)
  have hC₁_cl : IsClosed C₁ :=
    (((isCompact_closedBall ζ 1).image OnePoint.continuous_coe).image
      riemannSphereEquiv.continuous).isClosed
  obtain ⟨η, hη, hη_ball⟩ := Metric.isOpen_iff.mp hC₁_cl.isOpen_compl (riemannSphereEquiv ∞)
    fun ⟨_, ⟨u, _, rfl⟩, heq⟩ ↦ OnePoint.coe_ne_infty u (riemannSphereEquiv.injective heq)
  let C₂ := {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
    η / 2 ≤ dist p (riemannSphereEquiv ∞)}
  have hΨ_uc : UniformContinuousOn (OnePoint.affineChart ∘ riemannSphereEquiv.symm) C₂ :=
    ((isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
      ).uniformContinuousOn_of_continuous <|
      OnePoint.affineChart.continuousOn.comp riemannSphereEquiv.symm.continuous.continuousOn
        fun p hp ↦ by
          rw [OnePoint.affineChart_source, mem_compl_singleton_iff]; intro h_eq
          have h0 : dist p (riemannSphereEquiv ∞) = 0 := by
            simpa using congrArg riemannSphereEquiv h_eq
          have hp' : η / 2 ≤ dist p (riemannSphereEquiv ∞) := hp; linarith
  have hunif_K := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hh_conv K hK_sub hK_cpt
  obtain ⟨K_idx, hK_idx⟩ := Filter.eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hunif_K (η / 2) (half_pos hη))
  have hh_dist : ∀ w ∈ Metric.ball (c x) r,
      η ≤ dist (riemannSphereEquiv (h (c.symm w))) (riemannSphereEquiv ∞) ∧ h (c.symm w) ≠ ∞ :=
    fun w hw ↦ by
      obtain ⟨u, hu_b, hu_eq⟩ := (hr₀_sub (hcb_sub (ball_subset_closedBall hw))).2.2
      exact ⟨le_of_not_gt fun hlt ↦ hη_ball (by simpa [mem_ball, dist_comm] using hlt)
        ⟨h (c.symm w), ⟨u, ball_subset_closedBall hu_b, hu_eq⟩, rfl⟩,
        hu_eq ▸ OnePoint.coe_ne_infty u⟩
  have hf_C₂ : ∀ k ≥ K_idx, ∀ w ∈ Metric.ball (c x) r,
      riemannSphereEquiv (F k (c.symm w)) ∈ C₂ ∧ F k (c.symm w) ≠ ∞ := fun k hk w hw ↦ by
    have hge := (hh_dist w hw).1
    have hclose := hK_idx k hk (c.symm w) ⟨w, ball_subset_closedBall hw, rfl⟩
    dsimp only [Function.comp_apply] at hclose
    have htri := dist_triangle (riemannSphereEquiv (h (c.symm w)))
      (riemannSphereEquiv (F k (c.symm w))) (riemannSphereEquiv ∞)
    have hge2 : η / 2 ≤ dist (riemannSphereEquiv (F k (c.symm w))) (riemannSphereEquiv ∞) := by
      linarith
    exact ⟨hge2, fun h_inf ↦ by rw [h_inf, dist_self] at hge2; linarith⟩
  let D : Set ℂ := Metric.ball (c x) r
  let H_seq : ℕ → ℂ → ℂ := fun k w ↦ OnePoint.affineChart (F k (c.symm w))
  let H_lim : ℂ → ℂ := fun w ↦ OnePoint.affineChart (h (c.symm w))
  have hH_unif : TendstoUniformlyOn H_seq H_lim atTop D := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε' hε'
    obtain ⟨δ', hδ', hδ'_uc⟩ := Metric.uniformContinuousOn_iff.mp hΨ_uc ε' hε'
    filter_upwards [Filter.eventually_ge_atTop K_idx,
      Metric.tendstoUniformlyOn_iff.mp hunif_K δ' hδ'] with k hk_idx hk_d w hwD
    have hhC₂ : riemannSphereEquiv (h (c.symm w)) ∈ C₂ := by
      change η / 2 ≤ _; linarith [(hh_dist w hwD).1]
    simpa [H_seq, H_lim, Function.comp_apply] using hδ'_uc _ hhC₂ _
      (hf_C₂ k hk_idx w hwD).1 (hk_d (c.symm w) ⟨w, ball_subset_closedBall hwD, rfl⟩)
  have hH_diff_ev : ∀ᶠ k in atTop, DifferentiableOn ℂ (H_seq k) D := by
    filter_upwards [Filter.eventually_ge_atTop K_idx] with k hk w hwD
    have hfk : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ ↦ F k (c.symm z)) w :=
      (hF_md k _).comp w (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x)
        (hr₀_sub (hcb_sub (ball_subset_closedBall hwD))).1)
    exact (mdifferentiableAt_iff_differentiableAt.mp
      (((OnePoint.mdifferentiableAt_iff_of_ne_infty
        (f := fun z : ℂ ↦ F k (c.symm z)) (hf_C₂ k hk w hwD).2).mp hfk).2)).differentiableWithinAt
  have hH_lim_an : AnalyticOnNhd ℂ H_lim D :=
    (hH_unif.tendstoLocallyUniformlyOn.differentiableOn hH_diff_ev isOpen_ball).analyticOnNhd
      isOpen_ball
  have hcD_open : IsOpen (c.source ∩ c ⁻¹' D) := c.isOpen_inter_preimage isOpen_ball
  obtain ⟨y, ⟨hyc, hyD⟩, hyS⟩ :=
    mem_closure_iff.mp hx_cl (c.source ∩ c ⁻¹' D) hcD_open ⟨hcx, mem_ball_self hr⟩
  have hH_ev : H_lim =ᶠ[𝓝 (c y)] Function.const _ ζ := by
    filter_upwards [(c.continuousAt_symm (c.map_source hyc)).tendsto.eventually
      (by rw [c.left_inv hyc]; exact hyS.2)] with w hw; simp [H_lim, hw]
  have hH_eq := hH_lim_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball (c x) r).isPreconnected hyD hH_ev
  filter_upwards [hcD_open.mem_nhds ⟨hcx, mem_ball_self hr⟩] with u ⟨huc, huD⟩
  have hHu : OnePoint.affineChart (h (c.symm (c u))) = ζ := hH_eq huD
  have hsrc_u : h (c.symm (c u)) ∈ OnePoint.affineChart.source := by
    simpa [OnePoint.affineChart_source] using (hh_dist (c u) huD).2
  have hleft := OnePoint.affineChart.left_inv hsrc_u
  rw [OnePoint.affineChart_symm_apply] at hleft
  change h u = (ζ : OnePoint ℂ)
  rw [← c.left_inv huc, ← hleft, hHu]

/-- The immediate basin of a finite attracting fixed point $\zeta \in \mathbb{C}$ of a finite
holomorphic sphere map is an attracting basin (`IsAttractingBasin ∅ f`) in which every orbit
converges to $\zeta$. -/
theorem isAttractingBasin_immediateBasin
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) {ζ : ℂ}
    (hζ_fix : f (ζ : OnePoint ℂ) = (ζ : OnePoint ℂ))
    (hζ_attr : @norm ℂ _ (mfderiv 𝓘(ℂ) 𝓘(ℂ) f (ζ : OnePoint ℂ) (1 : ℂ)) < 1) :
    IsAttractingBasin ∅ f (immediateBasin f (ζ : OnePoint ℂ)) := by
  let U := immediateBasin f (ζ : OnePoint ℂ)
  have hinv := isInvariantFatouComponent_immediateBasin f hζ_fix hζ_attr
  have hζU : (ζ : OnePoint ℂ) ∈ U :=
    mem_connectedComponentIn (mem_sphereFatouSet_of_fixedPt_norm_mfderiv_lt_one f hζ_fix hζ_attr)
  refine ⟨hinv, (ζ : OnePoint ℂ), hζU, hζ_fix, hζ_attr, fun z₀ hz₀U ↦ ?_⟩
  by_contra hnot
  obtain ⟨W_nhds, hW_nhds, hfreq⟩ := Filter.not_tendsto_iff_exists_frequently_notMem.mp hnot
  obtain ⟨W₀, hW₀_sub, hW₀_open, hζW₀⟩ := _root_.mem_nhds_iff.mp hW_nhds
  obtain ⟨ψ, hψ, hψ_miss⟩ := Filter.extraction_of_frequently_atTop
    (hfreq.mono fun n hn hmem ↦ hn (hW₀_sub hmem))
  obtain ⟨φ, h, hφ, hh_cont, hh_conv⟩ :=
    ((isNormalIterateOn_sphereFatouSet ∅ f).mono
      hinv.1.subset_sphereFatouSet).exists_tendstoLocallyUniformlyOn hinv.1.isOpen ψ
  have hh_pt : ∀ x ∈ U, Tendsto (fun k ↦ f^[ψ (φ k)] x) atTop (𝓝 (h x)) := fun x hx ↦ by
    simpa [Function.comp_def] using
      riemannSphereEquiv.symm.continuous.continuousAt.tendsto.comp (hh_conv.tendsto_at hx)
  let S : Set (OnePoint ℂ) := {x ∈ U | h =ᶠ[𝓝 x] Function.const _ (ζ : OnePoint ℂ)}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]; rintro x ⟨hxU, hx_ev⟩
    obtain ⟨O, hO_sub, hO_open, hxO⟩ := _root_.mem_nhds_iff.mp
      (Filter.inter_mem (hinv.1.isOpen.mem_nhds hxU) hx_ev)
    exact _root_.mem_nhds_iff.mpr ⟨O, fun y hy ↦ ⟨(hO_sub hy).1,
      Filter.eventually_of_mem (hO_open.mem_nhds hy) fun u hu ↦ (hO_sub hu).2⟩, hO_open, hxO⟩
  have hζS : (ζ : OnePoint ℂ) ∈ S := by
    obtain ⟨ε, ρ, hε, hρ_nn, hρ_hi, _, _, hiter, hnorm_ε⟩ :=
      exists_local_contraction_ball f hζ_fix hζ_attr
    have hB_open : IsOpen (OnePoint.some '' Metric.ball ζ ε) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
    have hB_sub : OnePoint.some '' Metric.ball ζ ε ⊆ U :=
      ((convex_ball ζ ε).isPreconnected.image OnePoint.some
        OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
        ⟨ζ, mem_ball_self hε, rfl⟩
        (subset_sphereFatouSet_of_isNormalIterateOn hB_open hnorm_ε)
    refine ⟨hζU, Filter.eventually_of_mem (hB_open.mem_nhds ⟨ζ, mem_ball_self hε, rfl⟩) ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hlim_g : Tendsto (fun n ↦ (OnePoint.affineChart ∘ f ∘ OnePoint.some)^[n] w) atTop (𝓝 ζ) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ (hiter w hw n).2)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_hi).mul_const ε))
    have hw_lim : Tendsto (fun n ↦ f^[n] (w : OnePoint ℂ)) atTop (𝓝 (ζ : OnePoint ℂ)) :=
      (OnePoint.continuous_coe.continuousAt.tendsto.comp hlim_g).congr fun n ↦
        ((hiter w hw n).1).symm
    exact tendsto_nhds_unique (hh_pt _ (hB_sub ⟨w, hw, rfl⟩))
      (hw_lim.comp (hψ.comp hφ).tendsto_atTop)
  have hcl_S : ∀ x ∈ U ∩ closure S, x ∈ S := fun x ⟨hxU, hx_cl⟩ ↦
    ⟨hxU, eventuallyEq_const_of_mem_closure_sphereLimit hinv.1.isOpen
      (fun k ↦ mdifferentiable_iterate_of_isClassK_empty
        (IsClassK.of_finiteHolomorphicMap f) (ψ (φ k))) hh_cont hh_conv hxU hx_cl⟩
  have hUS_open : IsOpen (U \ S) := by
    rw [show U \ S = U ∩ (closure S)ᶜ from Subset.antisymm
      (fun x ⟨hxU, hxS⟩ ↦ ⟨hxU, fun hxcl ↦ hxS (hcl_S x ⟨hxU, hxcl⟩)⟩)
      (fun x ⟨hxU, hxcl⟩ ↦ ⟨hxU, fun hxS ↦ hxcl (subset_closure hxS)⟩)]
    exact hinv.1.isOpen.inter isClosed_closure.isOpen_compl
  have hU_sub_S : U ⊆ S :=
    hinv.1.isConnected.isPreconnected.subset_left_of_subset_union hS_open hUS_open
      disjoint_sdiff_self_right (fun x hx ↦ by
        by_cases hxS : x ∈ S; exacts [Or.inl hxS, Or.inr ⟨hx, hxS⟩]) ⟨(ζ : OnePoint ℂ), hζU, hζS⟩
  have h_eq_z₀ : h z₀ = (ζ : OnePoint ℂ) := (hU_sub_S hz₀U).2.self_of_nhds
  have hz₀_lim : Tendsto (fun k ↦ f^[ψ (φ k)] z₀) atTop (𝓝 (ζ : OnePoint ℂ)) := by
    rw [← h_eq_z₀]; exact hh_pt z₀ hz₀U
  obtain ⟨k, hk⟩ := (hz₀_lim.eventually (hW₀_open.mem_nhds hζW₀)).exists
  exact hψ_miss (φ k) hk

/-- No point in the frontier of `immediateBasin f (ζ : OnePoint ℂ)` maps into
`immediateBasin f (ζ : OnePoint ℂ)`: if `x` lies in the closure of the immediate basin and `f x`
lies in the immediate basin, then `x` itself lies in the immediate basin. -/
theorem frontier_immediateBasin_disjoint_preimage_immediateBasin
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) {ζ : ℂ}
    (hζ_fix : f (ζ : OnePoint ℂ) = (ζ : OnePoint ℂ))
    (hζ_attr : @norm ℂ _ (mfderiv 𝓘(ℂ) 𝓘(ℂ) f (ζ : OnePoint ℂ) (1 : ℂ)) < 1)
    {x : OnePoint ℂ} (hx_cl : x ∈ closure (immediateBasin f (ζ : OnePoint ℂ)))
    (hfx : f x ∈ immediateBasin f (ζ : OnePoint ℂ)) :
    x ∈ immediateBasin f (ζ : OnePoint ℂ) := by
  have hinv := isInvariantFatouComponent_immediateBasin f hζ_fix hζ_attr
  by_contra hx_not
  have hx_fr : x ∈ frontier (immediateBasin f (ζ : OnePoint ℂ)) :=
    ⟨hx_cl, by rwa [hinv.1.isOpen.interior_eq]⟩
  exact (IsClassK.of_finiteHolomorphicMap f).mapsTo_sphereJuliaSet_inter_compl
    ⟨hinv.1.frontier_subset_sphereJuliaSet hx_fr, by simp⟩ (hinv.1.subset_sphereFatouSet hfx)

private lemma norm_mfderiv_lt_one_of_two_le_localMultiplicity
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) {x : OnePoint ℂ}
    (hx : 2 ≤ TauCeti.RiemannSurface.localMultiplicity f x) :
    @norm ℂ _ (mfderiv 𝓘(ℂ) 𝓘(ℂ) f x (1 : ℂ)) < 1 := by
  rw [mfderiv_eq_zero_of_two_le_localMultiplicity f hx]
  exact zero_lt_one.trans_eq' (norm_zero (E := ℂ)).symm

/-- Every finite superattracting fixed point (local multiplicity $\ge 2$) of a finite holomorphic
sphere map lies in its spherical Fatou set. -/
theorem mem_sphereFatouSet_of_fixedPt_two_le_localMultiplicity
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) {ζ : ℂ}
    (hζ_fix : f (ζ : OnePoint ℂ) = (ζ : OnePoint ℂ))
    (hζ_mult : 2 ≤ TauCeti.RiemannSurface.localMultiplicity f (ζ : OnePoint ℂ)) :
    (ζ : OnePoint ℂ) ∈ sphereFatouSet ∅ f :=
  mem_sphereFatouSet_of_fixedPt_norm_mfderiv_lt_one f hζ_fix
    (norm_mfderiv_lt_one_of_two_le_localMultiplicity f hζ_mult)

/-- Around any finite superattracting fixed point $\zeta \in \mathbb{C}$ of a finite holomorphic
sphere map, an open Euclidean ball lies inside `immediateBasin f (ζ : OnePoint ℂ)`. -/
theorem exists_ball_subset_immediateBasin_of_two_le_localMultiplicity
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) {ζ : ℂ}
    (hζ_fix : f (ζ : OnePoint ℂ) = (ζ : OnePoint ℂ))
    (hζ_mult : 2 ≤ TauCeti.RiemannSurface.localMultiplicity f (ζ : OnePoint ℂ)) :
    ∃ ε > 0, OnePoint.some '' Metric.ball ζ ε ⊆ immediateBasin f (ζ : OnePoint ℂ) :=
  exists_ball_subset_immediateBasin f hζ_fix
    (norm_mfderiv_lt_one_of_two_le_localMultiplicity f hζ_mult)

/-- The immediate basin of a finite superattracting fixed point of a finite holomorphic sphere map
is an invariant Fatou component. -/
theorem isInvariantFatouComponent_immediateBasin_of_two_le_localMultiplicity
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) {ζ : ℂ}
    (hζ_fix : f (ζ : OnePoint ℂ) = (ζ : OnePoint ℂ))
    (hζ_mult : 2 ≤ TauCeti.RiemannSurface.localMultiplicity f (ζ : OnePoint ℂ)) :
    IsInvariantFatouComponent ∅ f (immediateBasin f (ζ : OnePoint ℂ)) :=
  isInvariantFatouComponent_immediateBasin f hζ_fix
    (norm_mfderiv_lt_one_of_two_le_localMultiplicity f hζ_mult)

/-- A finite holomorphic sphere map sends the immediate basin of a finite superattracting fixed
point surjectively onto itself. -/
theorem image_immediateBasin_eq_of_two_le_localMultiplicity
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) {ζ : ℂ}
    (hζ_fix : f (ζ : OnePoint ℂ) = (ζ : OnePoint ℂ))
    (hζ_mult : 2 ≤ TauCeti.RiemannSurface.localMultiplicity f (ζ : OnePoint ℂ)) :
    f '' immediateBasin f (ζ : OnePoint ℂ) = immediateBasin f (ζ : OnePoint ℂ) :=
  image_immediateBasin_eq f hζ_fix (norm_mfderiv_lt_one_of_two_le_localMultiplicity f hζ_mult)

/-- The immediate basin of a finite superattracting fixed point of a finite holomorphic sphere map
is an attracting basin (`IsAttractingBasin ∅ f`). -/
theorem isAttractingBasin_immediateBasin_of_two_le_localMultiplicity
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) {ζ : ℂ}
    (hζ_fix : f (ζ : OnePoint ℂ) = (ζ : OnePoint ℂ))
    (hζ_mult : 2 ≤ TauCeti.RiemannSurface.localMultiplicity f (ζ : OnePoint ℂ)) :
    IsAttractingBasin ∅ f (immediateBasin f (ζ : OnePoint ℂ)) :=
  isAttractingBasin_immediateBasin f hζ_fix
    (norm_mfderiv_lt_one_of_two_le_localMultiplicity f hζ_mult)

end ImmediateBasin

/-! ### Section 3: Boundary Pole of an Unbounded Immediate Superattracting Basin -/

section BoundaryPole

private lemma eventually_basin_fiberMultiplicitySum_eq
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) {ζ : ℂ}
    (hζ_fix : f (ζ : OnePoint ℂ) = (ζ : OnePoint ℂ))
    (hζ_attr : @norm ℂ _ (mfderiv 𝓘(ℂ) 𝓘(ℂ) f (ζ : OnePoint ℂ) (1 : ℂ)) < 1)
    {y : OnePoint ℂ} (hyU : y ∈ immediateBasin f (ζ : OnePoint ℂ)) :
    ∀ᶠ y' in 𝓝 y,
      (∑ᶠ x ∈ immediateBasin f (ζ : OnePoint ℂ) ∩ f ⁻¹' {y'},
        TauCeti.RiemannSurface.localMultiplicity f x) =
      ∑ᶠ x ∈ immediateBasin f (ζ : OnePoint ℂ) ∩ f ⁻¹' {y},
        TauCeti.RiemannSurface.localMultiplicity f x := by
  classical
  let U := immediateBasin f (ζ : OnePoint ℂ)
  have hU_open : IsOpen U := isOpen_immediateBasin f (ζ : OnePoint ℂ)
  have hS : (f ⁻¹' {y}).Finite := f.finite_fiber y
  obtain ⟨O, hO, hOdisj⟩ := hS.t2_separation
  let W : OnePoint ℂ → Set (OnePoint ℂ) := fun x ↦ if x ∈ U then U else (closure U)ᶜ
  have hW_nhds : ∀ x ∈ f ⁻¹' {y}, O x ∩ W x ∈ 𝓝 x := fun x hx ↦ by
    refine Filter.inter_mem ((hO x).2.mem_nhds (hO x).1) ?_
    dsimp only [W]; split_ifs with hxU
    · exact hU_open.mem_nhds hxU
    · refine isClosed_closure.isOpen_compl.mem_nhds fun hx_cl ↦ hxU ?_
      exact frontier_immediateBasin_disjoint_preimage_immediateBasin f hζ_fix hζ_attr hx_cl
        ((mem_singleton_iff.mp hx).symm ▸ hyU)
  have hloc : ∀ x ∈ f ⁻¹' {y}, ∃ Ux ∈ 𝓝 x, Ux ⊆ O x ∩ W x ∧ ∃ Vx ∈ 𝓝 y, ∀ y' ∈ Vx,
      (f ⁻¹' {y'} ∩ Ux).Finite ∧
      (∑ᶠ x' ∈ f ⁻¹' {y'} ∩ Ux, TauCeti.RiemannSurface.localMultiplicity f x') =
        TauCeti.RiemannSurface.localMultiplicity f x := fun x hx ↦ by
    have hfx : f x = y := hx
    obtain ⟨Ux, hUx, hUxO, Vx, hVx, -, hcount⟩ :=
      TauCeti.RiemannSurface.exists_nhds_localMultiplicity_fiber_sum
        (.of_forall f.holomorphic) (f.not_eventuallyConst x) (hW_nhds x hx)
    exact ⟨Ux, hUx, hUxO, Vx, hfx ▸ hVx, fun y' hy' ↦ ⟨(hcount y' hy').2.1, (hcount y' hy').2.2⟩⟩
  choose! Ux hUx hUxO Vx hVx hcount using hloc
  have hK : IsCompact (⋃ x ∈ f ⁻¹' {y}, interior (Ux x))ᶜ :=
    (isOpen_biUnion fun _ _ ↦ isOpen_interior).isClosed_compl.isCompact
  have hyK : y ∉ f '' (⋃ x ∈ f ⁻¹' {y}, interior (Ux x))ᶜ := fun ⟨x, hxK, hfx⟩ ↦
    hxK (mem_iUnion₂.mpr ⟨x, hfx, mem_interior_iff_mem_nhds.mpr (hUx x hfx)⟩)
  have hV₀ : (f '' (⋃ x ∈ f ⁻¹' {y}, interior (Ux x))ᶜ)ᶜ ∈ 𝓝 y :=
    (hK.image f.holomorphic.continuous).isClosed.isOpen_compl.mem_nhds hyK
  filter_upwards [hV₀, (biInter_mem hS).mpr hVx] with y' hy'₀ hy'V
  have hy'V' : ∀ x ∈ f ⁻¹' {y}, y' ∈ Vx x := mem_iInter₂.mp hy'V
  have hSU : (U ∩ f ⁻¹' {y}).Finite := hS.inter_of_right U
  have hfib : U ∩ f ⁻¹' {y'} = ⋃ x ∈ U ∩ f ⁻¹' {y}, (f ⁻¹' {y'} ∩ Ux x) := by
    ext x'
    refine ⟨fun ⟨hx'U, hx'f⟩ ↦ ?_, fun hx' ↦ ?_⟩
    · have hx'_in : x' ∈ ⋃ x ∈ f ⁻¹' {y}, interior (Ux x) :=
        by_contra fun hmiss ↦ hy'₀ ⟨x', hmiss, hx'f⟩
      obtain ⟨x, hxf, hx'_int⟩ := mem_iUnion₂.mp hx'_in
      have hx'_Ux : x' ∈ Ux x := interior_subset hx'_int
      have hx'_W : x' ∈ W x := (hUxO x hxf hx'_Ux).2
      have hxU : x ∈ U := by_contra fun hx_notU ↦
        (by simpa [W, hx_notU] using hx'_W : x' ∈ (closure U)ᶜ) (subset_closure hx'U)
      exact mem_iUnion₂.mpr ⟨x, ⟨hxU, hxf⟩, hx'f, hx'_Ux⟩
    · obtain ⟨x, ⟨hxU, hxf⟩, hx'f, hx'_Ux⟩ := mem_iUnion₂.mp hx'
      exact ⟨by simpa [W, hxU] using (hUxO x hxf hx'_Ux).2, hx'f⟩
  have hdisj : (U ∩ f ⁻¹' {y}).PairwiseDisjoint fun x ↦ f ⁻¹' {y'} ∩ Ux x :=
    (hOdisj.subset inter_subset_right).mono_on fun x hx ↦
      inter_subset_right.trans ((hUxO x hx.2).trans inter_subset_left)
  rw [hfib, finsum_mem_biUnion hdisj hSU fun x hx ↦ (hcount x hx.2 y' (hy'V' x hx.2)).1]
  exact finsum_mem_congr rfl fun x hx ↦ (hcount x hx.2 y' (hy'V' x hx.2)).2

private lemma exists_two_preimages_in_immediateBasin
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) {ζ : ℂ}
    (hζ_fix : f (ζ : OnePoint ℂ) = (ζ : OnePoint ℂ))
    (hζ_mult : 2 ≤ TauCeti.RiemannSurface.localMultiplicity f (ζ : OnePoint ℂ))
    {y : OnePoint ℂ} (hyU : y ∈ immediateBasin f (ζ : OnePoint ℂ))
    (hy_unbr : y ∉ f.branchValues) :
    ∃ x₁ x₂ : OnePoint ℂ, x₁ ∈ immediateBasin f (ζ : OnePoint ℂ) ∧
      x₂ ∈ immediateBasin f (ζ : OnePoint ℂ) ∧ x₁ ≠ x₂ ∧ f x₁ = y ∧ f x₂ = y := by
  classical
  let U := immediateBasin f (ζ : OnePoint ℂ)
  have hζ_attr := norm_mfderiv_lt_one_of_two_le_localMultiplicity f hζ_mult
  have hinv := isInvariantFatouComponent_immediateBasin f hζ_fix hζ_attr
  have hζU : (ζ : OnePoint ℂ) ∈ U :=
    mem_connectedComponentIn (mem_sphereFatouSet_of_fixedPt_two_le_localMultiplicity f
      hζ_fix hζ_mult)
  let d : ↥U → ℕ := fun u ↦ ∑ᶠ x ∈ U ∩ f ⁻¹' {u.1}, TauCeti.RiemannSurface.localMultiplicity f x
  have hd_loc : IsLocallyConstant d :=
    (IsLocallyConstant.iff_eventually_eq d).mpr fun u ↦
      continuous_subtype_val.continuousAt.eventually
        (eventually_basin_fiberMultiplicitySum_eq f hζ_fix hζ_attr u.2)
  have : PreconnectedSpace ↥U := (Subtype.connectedSpace hinv.1.isConnected).toPreconnectedSpace
  have hd_eq : d ⟨y, hyU⟩ = d ⟨(ζ : OnePoint ℂ), hζU⟩ :=
    hd_loc.apply_eq_of_preconnectedSpace ⟨y, hyU⟩ ⟨(ζ : OnePoint ℂ), hζU⟩
  have hζ_le : 2 ≤ d ⟨(ζ : OnePoint ℂ), hζU⟩ := by
    have hfin_ζ : (U ∩ f ⁻¹' {(ζ : OnePoint ℂ)}).Finite :=
      (f.finite_fiber (ζ : OnePoint ℂ)).inter_of_right U
    have hle := Finset.single_le_sum (f := fun x ↦ TauCeti.RiemannSurface.localMultiplicity f x)
      (fun _ _ ↦ Nat.zero_le _) (hfin_ζ.mem_toFinset.mpr ⟨hζU, hζ_fix⟩)
    dsimp only [d]; rw [finsum_mem_eq_finite_toFinset_sum _ hfin_ζ]; exact hζ_mult.trans hle
  have hfin_y : (U ∩ f ⁻¹' {y}).Finite := (f.finite_fiber y).inter_of_right U
  have hcard_eq : d ⟨y, hyU⟩ = hfin_y.toFinset.card := by
    dsimp only [d]; rw [finsum_mem_eq_finite_toFinset_sum _ hfin_y]
    have h1 : ∀ x ∈ hfin_y.toFinset, TauCeti.RiemannSurface.localMultiplicity f x = 1 :=
      fun x hx ↦ (f.notMem_branchValues_iff y).mp hy_unbr x (hfin_y.mem_toFinset.mp hx).2
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < hfin_y.toFinset.card)
  obtain ⟨hx₁U, hfx₁⟩ := hfin_y.mem_toFinset.mp hx₁
  obtain ⟨hx₂U, hfx₂⟩ := hfin_y.mem_toFinset.mp hx₂
  exact ⟨x₁, x₂, hx₁U, hx₂U, hne, hfx₁, hfx₂⟩

/-- **Boundary pole of an unbounded immediate superattracting basin**: if $\infty$ is a fixed point
of local multiplicity $1$ in `sphereJuliaSet ∅ f` and $\zeta \in \mathbb{C}$ is a superattracting
fixed point whose immediate basin has unbounded planar preimage, then the frontier of
`immediateBasin f (ζ : OnePoint ℂ)` contains a finite pole $p \in \mathbb{C}$ ($f(p) = \infty$). -/
theorem exists_pole_mem_frontier_immediateBasin_of_unbounded
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ))
    (hinf_fix : f (∞ : OnePoint ℂ) = ∞)
    (hinf_J : (∞ : OnePoint ℂ) ∈ sphereJuliaSet ∅ f)
    (hinf_mult : TauCeti.RiemannSurface.localMultiplicity f (∞ : OnePoint ℂ) = 1)
    {ζ : ℂ} (hζ_fix : f (ζ : OnePoint ℂ) = (ζ : OnePoint ℂ))
    (hζ_mult : 2 ≤ TauCeti.RiemannSurface.localMultiplicity f (ζ : OnePoint ℂ))
    (hunb : ¬ Bornology.IsBounded (OnePoint.some ⁻¹' immediateBasin f (ζ : OnePoint ℂ))) :
    ∃ p : ℂ, (p : OnePoint ℂ) ∈ frontier (immediateBasin f (ζ : OnePoint ℂ)) ∧
      f (p : OnePoint ℂ) = ∞ := by
  let U := immediateBasin f (ζ : OnePoint ℂ)
  have hinv := isInvariantFatouComponent_immediateBasin_of_two_le_localMultiplicity f
    hζ_fix hζ_mult
  obtain ⟨e_inf, -, hinf_src, -, -, hpow_inf⟩ :=
    TauCeti.RiemannSurface.exists_chart_eq_pow_localMultiplicity
      (.of_forall f.holomorphic) (f.not_eventuallyConst ∞)
      (IsManifold.subset_maximalAtlas (Or.inr rfl))
      (by simp [hinf_fix] : f (∞ : OnePoint ℂ) ∈ OnePoint.invChart.source) univ_mem
  have hinj_inf : InjOn f e_inf.source := fun z₁ hz₁ z₂ hz₂ hfz ↦ by
    have h1 := (hpow_inf z₁ hz₁).2; have h2 := (hpow_inf z₂ hz₂).2
    simp only [hinf_fix, hinf_mult, pow_one] at h1 h2
    exact e_inf.injOn hz₁ hz₂ (h1.symm.trans (by rw [hfz, h2]))
  have hfin_br : (OnePoint.some ⁻¹' f.branchValues).Finite :=
    f.finite_branchValues.preimage OnePoint.coe_injective.injOn
  have hunb_sdiff : ¬ Bornology.IsBounded
      ((OnePoint.some ⁻¹' U) \ (OnePoint.some ⁻¹' f.branchValues)) := fun hbdd ↦
    hunb ((hbdd.union hfin_br.isBounded).subset (sdiff_union_self.symm ▸ subset_union_left))
  have hex_w : ∀ n : ℕ, ∃ w : ℂ,
      (w : OnePoint ℂ) ∈ U ∧ (w : OnePoint ℂ) ∉ f.branchValues ∧ (n : ℝ) < ‖w‖ := fun n ↦ by
    by_contra hno; push Not at hno
    refine hunb_sdiff ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := n)).subset ?_)
    rintro w ⟨hwU, hw_br⟩; exact mem_closedBall_zero_iff.mpr (hno w hwU hw_br)
  choose w hwU hw_br hwnorm using hex_w
  have hex_x : ∀ n : ℕ, ∃ x : OnePoint ℂ, x ∈ U ∧ x ∉ e_inf.source ∧ f x = (w n : OnePoint ℂ) := by
    intro n
    obtain ⟨x₁, x₂, hx₁U, hx₂U, hne, hfx₁, hfx₂⟩ :=
      exists_two_preimages_in_immediateBasin f hζ_fix hζ_mult (hwU n) (hw_br n)
    by_cases hx₁_src : x₁ ∈ e_inf.source
    · exact ⟨x₂, hx₂U, fun hx₂_src ↦ hne (hinj_inf hx₁_src hx₂_src (hfx₁.trans hfx₂.symm)), hfx₂⟩
    · exact ⟨x₁, hx₁U, hx₁_src, hfx₁⟩
  choose x hxU hx_compl hfx using hex_x
  have : SecondCountableTopology (OnePoint ℂ) :=
    riemannSphereEquiv.isInducing.secondCountableTopology
  obtain ⟨x_star, hx_star_K, φ, hφ, hx_tend⟩ :=
    e_inf.open_source.isClosed_compl.isCompact.isSeqCompact hx_compl
  have hx_ne_inf : x_star ≠ ∞ := fun h_eq ↦ hx_star_K (h_eq ▸ hinf_src)
  obtain ⟨p, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hx_ne_inf
  have hp_cl : (p : OnePoint ℂ) ∈ closure U :=
    mem_closure_of_tendsto hx_tend (Eventually.of_forall fun k ↦ hxU (φ k))
  have hw_tend_inf : Tendsto (fun k ↦ (w (φ k) : OnePoint ℂ)) atTop (𝓝 ∞) := by
    have hcob : Tendsto (fun k ↦ w (φ k)) atTop (coclosedCompact ℂ) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_norm_atTop_iff_cobounded.mp (tendsto_atTop_mono (fun k ↦ (hwnorm (φ k)).le)
        (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop))
    exact OnePoint.tendsto_coe_infty.comp hcob
  have hfp_inf : f (p : OnePoint ℂ) = ∞ :=
    tendsto_nhds_unique (f.holomorphic.continuous.continuousAt.tendsto.comp hx_tend)
      (hw_tend_inf.congr fun k ↦ (hfx (φ k)).symm)
  refine ⟨p, ⟨hp_cl, fun hp_int ↦ ?_⟩, hfp_inf⟩
  exact hinf_J (hinv.1.subset_sphereFatouSet (hfp_inf ▸ hinv.2 (interior_subset hp_int)))

end BoundaryPole

end Dynamics
