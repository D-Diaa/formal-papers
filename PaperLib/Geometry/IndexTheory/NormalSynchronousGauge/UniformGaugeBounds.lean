/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.NormalSynchronousGauge.SynchronousGauge
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Compact-Manifold Uniform `C^L` Synchronous-Gauge Bounds

Establishes local joint `(x₀, y)` `C^∞` smoothness of the synchronous connection 1-form
`Γ_i(x₀, e; y)` in orthonormal local bundle frames, and uses compact finite subcovers together with
`O(n)` equivariance to prove basis-independent uniform `C^L` bounds on
`iteratedFDeriv ℝ l (synchronousConnForm cov hcov x₀ r e i) y` across compact boundaryless smooth
Riemannian manifolds `(M, g)` with smooth finite-rank Riemannian vector bundles `(F, V)` and
metric-compatible connections `cov`. Combines these with `exists_uniform_bundleRadial_bounds` and
the origin 1-jet Taylor theorem into the bundled `exists_uniform_synchronousConnForm_bounds` theorem
and a non-vacuity witness on the round 2-sphere.

## Main declarations

- `TauCeti.exists_uniform_synchronousConnForm_iteratedFDeriv_bound`: basis-independent uniform
  `C^L` derivative bounds on `synchronousConnForm` over `Metric.closedBall 0 (r / 2)`.
- `TauCeti.exists_uniform_synchronousConnForm_bounds`: master bundled uniform radius, normal
  domain, radial frame cover, metric/volume/connection 0- and 1-jet identities, radial gauge,
  volume lower bound, and uniform `C^L` bounds on `g`, `g⁻¹`, `√(det g)`, and `Γ_i`.
- `TauCeti.uniformGaugeBounds_sphere_fin2_witness`: non-vacuity witness on the round 2-sphere
  `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`.
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative Filter Finset Module Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

namespace TauCeti

/-! ### 1. Compact-slice and operator-norm helpers -/

section Helpers

private lemma opNorm_innerSL_smulRight_le {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] {u v : G} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖(innerSL ℝ u).smulRight v‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul, Real.norm_eq_abs,
    hv, mul_one, one_mul]
  exact (abs_real_inner_le_norm u w).trans (by rw [hu, one_mul])

private lemma norm_iteratedFDeriv_smul_const_le {P G : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : P → ℝ} {y : P} {l : ℕ} (hf : ContDiffAt ℝ l f y) {v : G} (hv : ‖v‖ ≤ 1) :
    ‖iteratedFDeriv ℝ l (fun z ↦ f z • v) y‖ ≤ ‖iteratedFDeriv ℝ l f y‖ := by
  rw [iteratedFDeriv_smul_const_apply hf]
  have hT : ‖(ContinuousLinearMap.id ℝ ℝ).smulRight v‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by
      rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_eq_abs, one_mul]
      exact (mul_le_of_le_one_right (abs_nonneg r) hv).trans (le_of_eq (Real.norm_eq_abs r).symm)
  exact (((ContinuousLinearMap.id ℝ ℝ).smulRight v).norm_compContinuousMultilinearMap_le
    _).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hT (norm_nonneg _))

end Helpers

/-! ### 2. Local joint `(x₀, y)` smoothness and precompact patches for `Γ_i` -/

section LocalGaugePatch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]

private lemma contMDiffOn_gaugePatchExp {y₀ : M} {W_M W_V W₀ : Set M}
    (hW₀_M : W₀ ⊆ W_M) (hW₀_src : W₀ ⊆ (extChartAt I y₀).source)
    {toV : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    {e_fr : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x}
    (he_frame : IsLocalFrameOn I E ∞ e_fr W_M)
    (he_orth : ∀ x ∈ W_M, Orthonormal ℝ (fun i ↦ e_fr i x))
    {r₀ : ℝ}
    (hW₀_norm : ∀ q ∈ W₀, IsNormalDomain I M q (Metric.ball 0 r₀) ∧
      riemannianExp I M q '' Metric.ball 0 r₀ ⊆ W_M ∧
      riemannianExp I M q '' Metric.ball 0 r₀ ⊆ W_V) :
    let n := Module.finrank ℝ E
    let Vn := EuclideanSpace ℝ (Fin n)
    let U_coord : Set Vn := toV '' (extChartAt I y₀ '' W₀)
    let U_par : Set (Vn × Vn) := U_coord ×ˢ Metric.ball (0 : Vn) r₀
    let cFromV : Vn → M := fun u ↦ (extChartAt I y₀).symm (toV.symm u)
    let Φ : Vn × Vn → M := fun p ↦
      riemannianExp I M (cFromV p.1) (∑ j : Fin n, p.2 j • e_fr j (cFromV p.1))
    ContMDiffOn 𝓘(ℝ, Vn × Vn) I ∞ Φ U_par ∧ Set.MapsTo Φ U_par W_V := by
  let n := Module.finrank ℝ E
  let Vn := EuclideanSpace ℝ (Fin n)
  let c := extChartAt I y₀
  let U_coord : Set Vn := toV '' (c '' W₀)
  let U_par : Set (Vn × Vn) := U_coord ×ˢ Metric.ball (0 : Vn) r₀
  let cFromV : Vn → M := fun u ↦ c.symm (toV.symm u)
  have hcFromV_mem : ∀ u ∈ U_coord, cFromV u ∈ W₀ := by
    rintro u ⟨z, ⟨q, hq, rfl⟩, rfl⟩
    simpa only [cFromV, ContinuousLinearEquiv.symm_apply_apply, c.left_inv (hW₀_src hq)] using hq
  have hcFromV_cd : ContMDiffOn 𝓘(ℝ, Vn) I ∞ cFromV U_coord := by
    refine (contMDiffOn_extChartAt_symm (I := I) y₀).comp
      toV.symm.contDiff.contMDiff.contMDiffOn ?_
    rintro u ⟨z, ⟨q, hq, rfl⟩, rfl⟩
    simp only [Set.mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
    exact c.map_source (hW₀_src hq)
  have hsum_eq_repr : ∀ {q : M} (hq : q ∈ W₀) (y : Vn),
      ∑ j : Fin n, y j • e_fr j q =
        (localFrameBasis he_frame he_orth (hW₀_M hq)).repr.symm y := by
    intro q hq y
    let e_q := localFrameBasis he_frame he_orth (hW₀_M hq)
    rw [← e_q.sum_repr_symm y]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [localFrameBasis_apply he_frame he_orth (hW₀_M hq) j]
  have hb : ContMDiffOn 𝓘(ℝ, Vn × Vn) I ∞ (fun p : Vn × Vn ↦ cFromV p.1) U_par :=
    hcFromV_cd.comp contDiff_fst.contMDiff.contMDiffOn fun _ hp ↦ hp.1
  have hlift : ContMDiffOn 𝓘(ℝ, Vn × Vn) I.tangent ∞
      (fun p : Vn × Vn ↦ TotalSpace.mk' E (cFromV p.1)
        (∑ j : Fin n, p.2 j • e_fr j (cFromV p.1))) U_par := by
    refine ContMDiffOn.sum_sectionAlong (F := E) (V := fun x : M ↦ TangentSpace I x)
      Finset.univ (fun j p ↦ p.2 j • e_fr j (cFromV p.1)) hb fun j _ ↦ ?_
    have hsc : ContMDiffOn 𝓘(ℝ, Vn × Vn) 𝓘(ℝ) ∞ (fun p : Vn × Vn ↦ p.2 j) U_par :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j).contDiff.comp
        contDiff_snd).contMDiff.contMDiffOn
    exact hsc.smul_totalSpace ((he_frame.contMDiffOn j).comp hb fun _ hp ↦
      hW₀_M (hcFromV_mem _ hp.1))
  refine ⟨contMDiffOn_riemannianExp_tangentBundle.comp hlift fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hq : cFromV p.1 ∈ W₀ := hcFromV_mem p.1 hp.1
    change (∑ j : Fin n, p.2 j • e_fr j (cFromV p.1)) ∈ expDomain I M (cFromV p.1)
    rw [hsum_eq_repr hq p.2]
    exact (hW₀_norm _ hq).1.subset_expDomain (by
      simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hp.2)
  · have hq : cFromV p.1 ∈ W₀ := hcFromV_mem p.1 hp.1
    change riemannianExp I M (cFromV p.1) (∑ j : Fin n, p.2 j • e_fr j (cFromV p.1)) ∈ W_V
    rw [hsum_eq_repr hq p.2]
    exact (hW₀_norm _ hq).2.2 (Set.mem_image_of_mem _ (by
      simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hp.2))

omit [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
private lemma contDiffOn_gaugePatchGamma (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {W_V : Set M} (hW_V_open : IsOpen W_V)
    {u_fr : Fin (Module.finrank ℝ F) → (x : M) → V x} (hu_frame : IsLocalFrameOn I F ∞ u_fr W_V)
    {U_par : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ×
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hU_par_open : IsOpen U_par)
    {Φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ×
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → M}
    (hΦ_cd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ×
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I ∞ Φ U_par)
    (hΦ_WV : Set.MapsTo Φ U_par W_V)
    {U_mat : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ×
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
        Matrix (Fin (Module.finrank ℝ F)) (Fin (Module.finrank ℝ F)) ℝ}
    (hU_mat_cd : ∀ b a : Fin (Module.finrank ℝ F), ContDiffOn ℝ ∞ (fun p ↦ U_mat p b a) U_par)
    (i : Fin (Module.finrank ℝ E)) (m a : Fin (Module.finrank ℝ F)) :
    ContDiffOn ℝ ∞ (fun p ↦
      ∑ k, U_mat p k m *
          (fderiv ℝ (fun p' ↦ U_mat p' k a) p (0, EuclideanSpace.single i (1 : ℝ))) +
        ∑ k, ∑ b, U_mat p b m * U_mat p k a *
          bundleFrameConnCoeff cov u_fr b k (Φ p)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ×
              EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I Φ p
              (0, EuclideanSpace.single i (1 : ℝ)))) U_par := by
  let n := Module.finrank ℝ E
  let d := Module.finrank ℝ F
  let Vn := EuclideanSpace ℝ (Fin n)
  have hcovOn := CovariantDerivative.contMDiffCovariantDerivativeOn_of_isOpen (F := F)
    (n := (⊤ : ℕ∞)) cov hW_V_open
  have hcoeff : ∀ b k : Fin d, ContDiffOn ℝ ∞
      (fun p : Vn × Vn ↦ bundleFrameConnCoeff cov u_fr b k (Φ p)
        (mfderiv 𝓘(ℝ, Vn × Vn) I Φ p (0, EuclideanSpace.single i (1 : ℝ)))) U_par := fun b k ↦ by
    simp_rw [bundleFrameConnCoeff_def]; rw [← contMDiffOn_iff_contDiffOn]
    have hcov_uk : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
        (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] F)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] V x) x (cov (u_fr k) x)) W_V := by
      have huk : CMDiff[W_V] ((⊤ : ℕ∞) + 1) (T% (u_fr k)) := by simpa using hu_frame.contMDiffOn k
      simpa using hcovOn.contMDiff huk
    have htan : ContMDiffOn 𝓘(ℝ, Vn × Vn) I.tangent ∞
        (fun p : Vn × Vn ↦ TotalSpace.mk' E (Φ p)
          (mfderiv 𝓘(ℝ, Vn × Vn) I Φ p (0, EuclideanSpace.single i (1 : ℝ)))) U_par :=
      hΦ_cd.contMDiffOn_totalSpaceMk_mfderiv_apply (by simp) hU_par_open
        (0, EuclideanSpace.single i (1 : ℝ))
    exact ContMDiffOn.inner_bundle ((hcov_uk.comp hΦ_cd hΦ_WV).clm_bundle_apply htan)
      ((hu_frame.contMDiffOn b).comp hΦ_cd hΦ_WV)
  refine (ContDiffOn.sum fun k _ ↦ (hU_mat_cd k m).mul
    (((hU_mat_cd k a).fderiv_of_isOpen hU_par_open (by simp)).clm_apply
      contDiffOn_const)).add (ContDiffOn.sum fun k _ ↦ ContDiffOn.sum fun b _ ↦
    (((hU_mat_cd b m).mul (hU_mat_cd k a)).mul (hcoeff b k)))

omit [I.Boundaryless] [T2Space M] in
private lemma gaugePatchGamma_mfderiv_eq {y₀ : M} {W₀ : Set M}
    (hW₀_src : W₀ ⊆ (extChartAt I y₀).source)
    {toV : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    {e_fr : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x} {r₀ : ℝ}
    (hU_open : IsOpen (toV '' (extChartAt I y₀ '' W₀)))
    (hΦ_cd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ×
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I ∞
      (fun p ↦ riemannianExp I M ((extChartAt I y₀).symm (toV.symm p.1))
        (∑ j, p.2 j • e_fr j ((extChartAt I y₀).symm (toV.symm p.1))))
      ((toV '' (extChartAt I y₀ '' W₀)) ×ˢ
        Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r₀))
    {q : M} (hq : q ∈ W₀)
    (e_q : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I q))
    (he_q : ∀ j, e_q j = e_fr j q)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hy : y ∈ Metric.ball 0 r₀)
    (i : Fin (Module.finrank ℝ E)) :
    let n := Module.finrank ℝ E
    let Vn := EuclideanSpace ℝ (Fin n)
    let cFromV : Vn → M := fun u ↦ (extChartAt I y₀).symm (toV.symm u)
    let Φ : Vn × Vn → M := fun p ↦
      riemannianExp I M (cFromV p.1) (∑ j : Fin n, p.2 j • e_fr j (cFromV p.1))
    Φ (toV (extChartAt I y₀ q), y) = normalMap I M q e_q y ∧
    mfderiv 𝓘(ℝ, Vn × Vn) I Φ (toV (extChartAt I y₀ q), y) (0, EuclideanSpace.single i (1 : ℝ)) =
      mfderiv 𝓘(ℝ, Vn) I (normalMap I M q e_q) y (EuclideanSpace.single i (1 : ℝ)) := by
  let n := Module.finrank ℝ E
  let Vn := EuclideanSpace ℝ (Fin n)
  let c := extChartAt I y₀
  let cFromV : Vn → M := fun u ↦ c.symm (toV.symm u)
  let Φ : Vn × Vn → M := fun p ↦
    riemannianExp I M (cFromV p.1) (∑ j : Fin n, p.2 j • e_fr j (cFromV p.1))
  have hcFrom : cFromV (toV (c q)) = q := by
    simp only [cFromV, ContinuousLinearEquiv.symm_apply_apply]; exact c.left_inv (hW₀_src hq)
  have hslice : (Φ ∘ fun z : Vn ↦ (toV (c q), z)) = normalMap I M q e_q := by
    funext z
    change riemannianExp I M (cFromV (toV (c q))) (∑ j : Fin n, z j • e_fr j (cFromV (toV (c q)))) =
      riemannianExp I M q (∑ j : Fin n, z j • e_q j)
    rw [hcFrom]; exact congrArg (riemannianExp I M q)
      (Finset.sum_congr rfl fun j _ ↦ by rw [he_q j])
  have hpt_nhds : (toV (c q), y) ∈ (toV '' (c '' W₀)) ×ˢ Metric.ball (0 : Vn) r₀ :=
    ⟨⟨c q, ⟨q, hq, rfl⟩, rfl⟩, hy⟩
  have hΦ_md : MDifferentiableAt 𝓘(ℝ, Vn × Vn) I Φ (toV (c q), y) :=
    ((hΦ_cd _ hpt_nhds).contMDiffAt
      ((hU_open.prod Metric.isOpen_ball).mem_nhds hpt_nhds)).mdifferentiableAt (by simp)
  have hι_fderiv := (hasFDerivAt_const (𝕜 := ℝ) (toV (c q)) y).prodMk (hasFDerivAt_id y)
  refine ⟨congrFun hslice y, ?_⟩
  have hcomp := mfderiv_comp_apply y hΦ_md hι_fderiv.differentiableAt.mdifferentiableAt
    (EuclideanSpace.single i (1 : ℝ))
  rw [hslice] at hcomp
  have hι_mf : mfderiv 𝓘(ℝ, Vn) 𝓘(ℝ, Vn × Vn) (fun z : Vn ↦ (toV (c q), z)) y
      (EuclideanSpace.single i (1 : ℝ)) = (0, EuclideanSpace.single i (1 : ℝ)) := by
    change (mfderiv 𝓘(ℝ, Vn) 𝓘(ℝ, Vn × Vn) (fun z : Vn ↦ (toV (c q), id z)) y)
      (EuclideanSpace.single i (1 : ℝ)) = (0, EuclideanSpace.single i (1 : ℝ))
    rw [hι_fderiv.hasMFDerivAt.mfderiv]; rfl
  rw [hι_mf] at hcomp; exact hcomp.symm

private lemma gaugePatchGamma_eq_inner (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    {y₀ : M} {W_V W₀ : Set M} (hW_V_open : IsOpen W_V) (hW₀_src : W₀ ⊆ (extChartAt I y₀).source)
    {toV : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    {e_fr : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x}
    {u_fr : Fin (Module.finrank ℝ F) → (x : M) → V x}
    (hu_frame : IsLocalFrameOn I F ∞ u_fr W_V)
    (hu_orth : ∀ x ∈ W_V, Orthonormal ℝ (fun a ↦ u_fr a x))
    {r₀ : ℝ}
    (hW₀_norm : ∀ q ∈ W₀, IsNormalDomain I M q (Metric.ball 0 r₀) ∧
      riemannianExp I M q '' Metric.ball 0 r₀ ⊆ W_V)
    (hU_open : IsOpen (toV '' (extChartAt I y₀ '' W₀)))
    {U_mat : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ×
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
        Matrix (Fin (Module.finrank ℝ F)) (Fin (Module.finrank ℝ F)) ℝ}
    (hU_mat_cd : ∀ b a, ContDiffOn ℝ ∞ (fun p ↦ U_mat p b a)
      ((toV '' (extChartAt I y₀ '' W₀)) ×ˢ
        Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r₀))
    (hU_eq : ∀ (q : M), q ∈ W₀ →
      ∀ (e_q : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I q)),
        (∀ i, e_q i = e_fr i q) →
        ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r₀, ∀ b a,
          U_mat (toV (extChartAt I y₀ q), y) b a =
            ⟪u_fr b (normalMap I M q e_q y),
              radialParallelBundle cov hcov q (∑ i, y i • e_q i) (u_fr a q)⟫_ℝ)
    (hΦ_cd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ×
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I ∞
      (fun p ↦ riemannianExp I M ((extChartAt I y₀).symm (toV.symm p.1))
        (∑ j, p.2 j • e_fr j ((extChartAt I y₀).symm (toV.symm p.1))))
      ((toV '' (extChartAt I y₀ '' W₀)) ×ˢ
        Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r₀))
    {q : M} (hq : q ∈ W₀)
    (e_q : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I q))
    (he_q : ∀ j, e_q j = e_fr j q)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hy : y ∈ Metric.ball 0 r₀)
    (i : Fin (Module.finrank ℝ E)) (m a : Fin (Module.finrank ℝ F)) :
    let n := Module.finrank ℝ E
    let d := Module.finrank ℝ F
    let Vn := EuclideanSpace ℝ (Fin n)
    let cFromV : Vn → M := fun u ↦ (extChartAt I y₀).symm (toV.symm u)
    let Φ : Vn × Vn → M := fun p ↦
      riemannianExp I M (cFromV p.1) (∑ j : Fin n, p.2 j • e_fr j (cFromV p.1))
    let p := (toV (extChartAt I y₀ q), y)
    (∑ k : Fin d, U_mat p k m *
        (fderiv ℝ (fun p' ↦ U_mat p' k a) p (0, EuclideanSpace.single i (1 : ℝ))) +
      ∑ k : Fin d, ∑ b : Fin d, U_mat p b m * U_mat p k a *
        bundleFrameConnCoeff cov u_fr b k (Φ p)
          (mfderiv 𝓘(ℝ, Vn × Vn) I Φ p (0, EuclideanSpace.single i (1 : ℝ)))) =
      ⟪u_fr m q, synchronousConnForm cov hcov q r₀ e_q i y (u_fr a q)⟫_ℝ := by
  let n := Module.finrank ℝ E
  let d := Module.finrank ℝ F
  let Vn := EuclideanSpace ℝ (Fin n)
  let c := extChartAt I y₀
  let U_par : Set (Vn × Vn) := (toV '' (c '' W₀)) ×ˢ Metric.ball (0 : Vn) r₀
  let cFromV : Vn → M := fun u ↦ c.symm (toV.symm u)
  let Φ : Vn × Vn → M := fun p ↦
    riemannianExp I M (cFromV p.1) (∑ j : Fin n, p.2 j • e_fr j (cFromV p.1))
  have hnorm_q : IsNormalDomain I M q (Metric.ball 0 r₀) := (hW₀_norm q hq).1
  have hcov_q : ∀ v ∈ Metric.ball (0 : TangentSpace I q) r₀, HasRadialFrameCover I F V q v :=
    fun v hv ↦ hasRadialFrameCover_of_subset hW_V_open hu_frame hu_orth
      hnorm_q.subset_expDomain (hW₀_norm q hq).2 hv
  have hpt_nhds : (toV (c q), y) ∈ U_par := ⟨⟨c q, ⟨q, hq, rfl⟩, rfl⟩, hy⟩
  have hι_fderiv := (hasFDerivAt_const (𝕜 := ℝ) (toV (c q)) y).prodMk (hasFDerivAt_id y)
  obtain ⟨hΦ_pt, hmf_eq⟩ :=
    gaugePatchGamma_mfderiv_eq hW₀_src hU_open hΦ_cd hq e_q he_q hy i
  let q_y := normalMap I M q e_q y
  let W := riemannianExp I M q '' Metric.ball 0 r₀
  have hq_y_W : q_y ∈ W := ⟨∑ j, y j • e_q j, by
    rw [e_q.sum_repr_symm]
    simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hy,
    (normalMap_def I M q e_q y).symm⟩
  have hq_y_nhds : W ∈ 𝓝 q_y := hnorm_q.isOpen_image.mem_nhds hq_y_W
  have hq_y_WV : q_y ∈ W_V := (hW₀_norm q hq).2 hq_y_W
  let X_i := normalCoordinateField I M q (Metric.ball 0 r₀) (e_q i) q_y
  have hX_eq : X_i = mfderiv 𝓘(ℝ, Vn) I (normalMap I M q e_q) y
      (EuclideanSpace.single i (1 : ℝ)) := normalCoordinateField_normalMap hnorm_q e_q hy i
  have hcoeff_eq : ∀ b k : Fin d,
      bundleFrameConnCoeff cov u_fr b k (Φ (toV (c q), y))
          (mfderiv 𝓘(ℝ, Vn × Vn) I Φ (toV (c q), y) (0, EuclideanSpace.single i (1 : ℝ))) =
        bundleFrameConnCoeff cov u_fr b k q_y X_i := fun b k ↦ by
    have hgen : ∀ (p₁ p₂ : M) (_ : p₁ = p₂) (Z₁ : TangentSpace I p₁) (Z₂ : TangentSpace I p₂),
        HEq Z₁ Z₂ →
        bundleFrameConnCoeff cov u_fr b k p₁ Z₁ = bundleFrameConnCoeff cov u_fr b k p₂ Z₂ := by
      intro p₁ p₂ hp Z₁ Z₂ hZ; subst hp; cases eq_of_heq hZ; rfl
    exact hgen _ _ hΦ_pt _ _ (heq_of_eq (hmf_eq.trans hX_eq.symm))
  let σ : (x : M) → V x := radialParallelSection cov hcov r₀ (u_fr a q)
  let logE : M → Vn := fun x ↦ e_q.repr (riemannianLog I M q (Metric.ball 0 r₀) x)
  let f : Fin d → M → ℝ := fun k x ↦ U_mat (toV (c q), logE x) k a
  have hlogE_md : MDifferentiableAt I 𝓘(ℝ, Vn) logE q_y :=
    ((e_q.repr.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn
      hnorm_q.contMDiffOn_riemannianLog).contMDiffAt hq_y_nhds).mdifferentiableAt (by simp)
  have hlog_qy : logE q_y = y := by
    simp only [logE, q_y, normalMap_eq_riemannianExp_repr_symm, riemannianLog_def]
    rw [hnorm_q.injOn.leftInvOn_invFunOn (by
      simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hy),
      LinearIsometryEquiv.apply_symm_apply]
  have hU_diff : ∀ k : Fin d,
      DifferentiableAt ℝ (fun p : Vn × Vn ↦ U_mat p k a) (toV (c q), y) := fun k ↦
    ((hU_mat_cd k a).differentiableOn (by simp) _ hpt_nhds).differentiableAt
      ((hU_open.prod Metric.isOpen_ball).mem_nhds hpt_nhds)
  have hf_md : ∀ k : Fin d, MDiffAt (f k) q_y := fun k ↦
    (by rw [hlog_qy]; exact ((hU_diff k).comp y ((differentiableAt_const _).prodMk
      differentiableAt_id)).mdifferentiableAt :
      MDifferentiableAt 𝓘(ℝ, Vn) 𝓘(ℝ) (fun z : Vn ↦ U_mat (toV (c q), z) k a)
        (logE q_y)).comp q_y hlogE_md
  have hu_md : ∀ k : Fin d, MDiffAt (T% (u_fr k)) q_y := fun k ↦
    ((hu_frame.contMDiffOn k).contMDiffAt (hW_V_open.mem_nhds hq_y_WV)).mdifferentiableAt (by simp)
  have hterm_md : ∀ k : Fin d, MDiffAt (T% (f k • u_fr k)) q_y :=
    fun k ↦ (hf_md k).smul_section (hu_md k)
  have hsum_md : MDiffAt (T% (∑ k : Fin d, f k • u_fr k)) q_y := by
    simpa [Finset.sum_apply] using MDifferentiableAt.sum_section
      (s := Finset.univ) (t := fun k ↦ f k • u_fr k) fun k _ ↦ hterm_md k
  have hsum_eq : ∀ x ∈ W, σ x = (∑ k : Fin d, f k • u_fr k) x := fun x hx ↦ by
    simp only [Finset.sum_apply]
    have hlogx : logE x ∈ Metric.ball 0 r₀ := by
      simpa only [logE, Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using
        riemannianLog_mem hx
    have hnm_x : normalMap I M q e_q (logE x) = x := by
      rw [normalMap_eq_riemannianExp_repr_symm, LinearIsometryEquiv.symm_apply_apply,
        riemannianLog_def, Function.invFunOn_eq hx]
    refine eq_sum_frame_of_inner_eq hu_frame hu_orth ((hW₀_norm q hq).2 hx) _ _ fun k ↦ ?_
    rw [← hnm_x]; dsimp only [σ]
    rw [radialParallelSection_normalMap cov hcov hnorm_q e_q (u_fr a q) hlogx]
    simpa only [f, hnm_x] using (hU_eq q hq e_q he_q (logE x) hlogx k a).symm
  have hcov_eq := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hsum_md.congr_of_eventuallyEq (Filter.eventually_of_mem hq_y_nhds
      fun x hx ↦ congrArg (TotalSpace.mk' F x) (hsum_eq x hx)))
    hsum_md Filter.univ_mem (Filter.eventually_of_mem hq_y_nhds hsum_eq)
  have hcov_sum := TauCeti.Manifold.covariantDerivative_sum
    (s := (Finset.univ : Finset (Fin d))) cov.isCovariantDerivativeOnUniv
    (Set.mem_univ q_y) (fun k _ ↦ hterm_md k)
  have hdf_eq : ∀ k : Fin d, mvfderiv I (f k) q_y X_i =
      fderiv ℝ (fun p' ↦ U_mat p' k a) (toV (c q), y) (0, EuclideanSpace.single i (1 : ℝ)) :=
    fun k ↦ by
      have hev_k : (f k ∘ normalMap I M q e_q) =ᶠ[𝓝 y] fun z ↦ U_mat (toV (c q), z) k a :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz ↦ by
          have hz_tan : e_q.repr.symm z ∈ Metric.ball (0 : TangentSpace I q) r₀ := by
            simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hz
          simp only [Function.comp_apply, f, logE, normalMap_eq_riemannianExp_repr_symm,
            riemannianLog_def, hnorm_q.injOn.leftInvOn_invFunOn hz_tan,
            LinearIsometryEquiv.apply_symm_apply]
      rw [show X_i = normalCoordinateField I M q (Metric.ball 0 r₀) (e_q i)
          (normalMap I M q e_q y) from rfl,
        mvfderiv_normalCoordinateField_normalMap_real hnorm_q e_q hy
          (by simpa only [q_y] using hf_md k) i]
      have hfd : fderiv ℝ (f k ∘ normalMap I M q e_q) y =
          fderiv ℝ ((fun p' ↦ U_mat p' k a) ∘ fun z : Vn ↦ (toV (c q), z)) y :=
        hev_k.fderiv_eq
      rw [hfd, ((hU_diff k).hasFDerivAt.comp y hι_fderiv).fderiv]; rfl
  have hinner_rhs :
      ⟪u_fr m q, synchronousConnForm cov hcov q r₀ e_q i y (u_fr a q)⟫_ℝ =
        ⟪cov σ q_y X_i, radialParallelBundle cov hcov q (∑ j, y j • e_q j) (u_fr m q)⟫_ℝ := by
    rw [synchronousConnForm_apply cov hcov hnorm_q hcov_q e_q i hy (u_fr a q), real_inner_comm]
    exact inner_radialParallelBundle_symm_frame cov hcov q (∑ j, y j • e_q j) _ (u_fr m q)
  let v_m : Fin d → ℝ := fun b ↦ U_mat (toV (c q), y) b m
  have hτ_vec : radialParallelBundle cov hcov q (∑ j, y j • e_q j) (u_fr m q) =
      ∑ b : Fin d, v_m b • u_fr b q_y :=
    eq_sum_frame_of_inner_eq hu_frame hu_orth hq_y_WV _ _ fun b ↦
      (hU_eq q hq e_q he_q y hy b m).symm
  have hcov_exp : cov σ q_y X_i = ∑ k : Fin d,
      (U_mat (toV (c q), y) k a • cov (u_fr k) q_y X_i +
        fderiv ℝ (fun p' ↦ U_mat p' k a) (toV (c q), y) (0, EuclideanSpace.single i (1 : ℝ)) •
          u_fr k q_y) := by
    rw [hcov_eq, hcov_sum, sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [cov.isCovariantDerivativeOnUniv.leibniz (hu_md k) (hf_md k), add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, show f k q_y = U_mat (toV (c q), y) k a from by
        simp only [f, hlog_qy], hdf_eq k]
  rw [hinner_rhs, hcov_exp, hτ_vec, sum_inner]
  have hsplit : (∑ k : Fin d, ⟪U_mat (toV (c q), y) k a • cov (u_fr k) q_y X_i +
        fderiv ℝ (fun p' ↦ U_mat p' k a) (toV (c q), y) (0, EuclideanSpace.single i (1 : ℝ)) •
          u_fr k q_y, ∑ b : Fin d, v_m b • u_fr b q_y⟫_ℝ) =
      (∑ k : Fin d, fderiv ℝ (fun p' ↦ U_mat p' k a) (toV (c q), y)
          (0, EuclideanSpace.single i (1 : ℝ)) *
        (∑ b : Fin d, v_m b * ⟪u_fr k q_y, u_fr b q_y⟫_ℝ)) +
      ∑ k : Fin d, ∑ b : Fin d, v_m b * U_mat (toV (c q), y) k a *
        ⟪cov (u_fr k) q_y X_i, u_fr b q_y⟫_ℝ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_add_left, add_comm, inner_sum, inner_sum, Finset.mul_sum]; congr 1
    · exact Finset.sum_congr rfl fun b _ ↦ by
        rw [real_inner_smul_left, real_inner_smul_right]
    · exact Finset.sum_congr rfl fun b _ ↦ by
        rw [real_inner_smul_left, real_inner_smul_right]; ring
  rw [hsplit]; congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have horth_qy : ∀ b : Fin d, ⟪u_fr k q_y, u_fr b q_y⟫_ℝ = if k = b then 1 else 0 :=
      orthonormal_iff_ite.mp (hu_orth q_y hq_y_WV) k
    have hsum_orth : (∑ b : Fin d, v_m b * ⟪u_fr k q_y, u_fr b q_y⟫_ℝ) = v_m k := by
      simp only [horth_qy, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
    rw [hsum_orth, mul_comm]
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hcoeff_eq b k, bundleFrameConnCoeff_def]

private lemma norm_iteratedFDeriv_synchronousConnForm_of_coord_bound
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) {y₀ : M} {W_M W_V W₀ : Set M}
    (hW_V_open : IsOpen W_V) (hW₀_M : W₀ ⊆ W_M) (hW₀_V : W₀ ⊆ W_V)
    {toV : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    {e_fr : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x}
    {u_fr : Fin (Module.finrank ℝ F) → (x : M) → V x}
    (he_frame : IsLocalFrameOn I E ∞ e_fr W_M)
    (he_orth : ∀ x ∈ W_M, Orthonormal ℝ (fun i ↦ e_fr i x))
    (hu_frame : IsLocalFrameOn I F ∞ u_fr W_V)
    (hu_orth : ∀ x ∈ W_V, Orthonormal ℝ (fun a ↦ u_fr a x))
    {r₀ r' : ℝ} (hr'_lt : r' < r₀)
    (hW₀_norm : ∀ q ∈ W₀, IsNormalDomain I M q (Metric.ball 0 r₀) ∧
      riemannianExp I M q '' Metric.ball 0 r₀ ⊆ W_V)
    {K_coord : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hK_coord_sub : K_coord ⊆ toV '' (extChartAt I y₀ '' W₀))
    {Γ_coord : Fin (Module.finrank ℝ E) → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ×
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
        Matrix (Fin (Module.finrank ℝ F)) (Fin (Module.finrank ℝ F)) ℝ}
    (hΓ_coord_cd : ∀ i m a, ContDiffOn ℝ ∞ (fun p ↦ Γ_coord i p m a)
      ((toV '' (extChartAt I y₀ '' W₀)) ×ˢ
        Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r₀))
    (hΓ_eq : ∀ q ∈ W₀, ∀ (e_q : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I q)),
      (∀ j, e_q j = e_fr j q) →
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r₀, ∀ i m a,
        Γ_coord i (toV (extChartAt I y₀ q), y) m a =
          ⟪u_fr m q, synchronousConnForm cov hcov q r₀ e_q i y (u_fr a q)⟫_ℝ)
    (CΓ : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ F) → Fin (Module.finrank ℝ F) →
      ℕ → ℝ)
    (hCΓ_nn : ∀ i m a k, 0 ≤ CΓ i m a k)
    (hCΓ : ∀ i m a l, ∀ u ∈ K_coord,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r',
      ‖iteratedFDeriv ℝ l (fun z ↦ Γ_coord i (u, z) m a) y‖ ≤ CΓ i m a l)
    {q : M} (hqW₀ : q ∈ W₀) (hqK : toV (extChartAt I y₀ q) ∈ K_coord)
    (e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I q))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hy : y ∈ Metric.closedBall 0 r')
    {l L : ℕ} (hl : l ≤ L) (i : Fin (Module.finrank ℝ E)) :
    ‖iteratedFDeriv ℝ l (fun z ↦ synchronousConnForm cov hcov q r₀ e i z) y‖ ≤
      1 + (Module.finrank ℝ E : ℝ) * ∑ k ∈ Finset.range (L + 1),
        ∑ j, ∑ a, ∑ m, CΓ j m a k := by
  let n := Module.finrank ℝ E
  let d := Module.finrank ℝ F
  let Vn := EuclideanSpace ℝ (Fin n)
  let c := extChartAt I y₀
  have hB_sub : Metric.closedBall (0 : Vn) r' ⊆ Metric.ball (0 : Vn) r₀ :=
    Metric.closedBall_subset_ball hr'_lt
  have hq_norm : IsNormalDomain I M q (Metric.ball 0 r₀) := (hW₀_norm q hqW₀).1
  have hq_cov : ∀ v ∈ Metric.ball (0 : TangentSpace I q) r₀, HasRadialFrameCover I F V q v :=
    fun v hv ↦ hasRadialFrameCover_of_subset hW_V_open hu_frame hu_orth
      hq_norm.subset_expDomain (hW₀_norm q hqW₀).2 hv
  let e_ref := localFrameBasis he_frame he_orth (hW₀_M hqW₀)
  let y' : Vn := e_ref.repr (e.repr.symm y)
  have hy' : y' ∈ Metric.closedBall (0 : Vn) r' := by
    simpa only [Metric.mem_closedBall, dist_zero_right, y', LinearIsometryEquiv.norm_map] using hy
  have hy'_ball : y' ∈ Metric.ball (0 : Vn) r₀ := hB_sub hy'
  let u_q := bundleFrameOrthonormalBasis hu_frame hu_orth (hW₀_V hqW₀)
  have href_bound : ∀ j : Fin n,
      ‖iteratedFDeriv ℝ l (fun z ↦ synchronousConnForm cov hcov q r₀ e_ref j z) y'‖ ≤
        ∑ a : Fin d, ∑ m : Fin d, CΓ j m a l := fun j ↦ by
    have hev : (fun z ↦ synchronousConnForm cov hcov q r₀ e_ref j z) =ᶠ[𝓝 y']
        fun z ↦ ∑ a : Fin d, ∑ m : Fin d,
          Γ_coord j (toV (c q), z) m a •
            ((innerSL ℝ (u_fr a q)).smulRight (u_fr m q) : V q →L[ℝ] V q) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy'_ball] with z hz
      ext w
      simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      have hΓz : ∀ m a, Γ_coord j (toV (c q), z) m a =
          ⟪u_fr m q, synchronousConnForm cov hcov q r₀ e_ref j z (u_fr a q)⟫_ℝ :=
        hΓ_eq q hqW₀ e_ref (localFrameBasis_apply he_frame he_orth (hW₀_M hqW₀)) z hz j
      have hw : w = ∑ a : Fin d, ⟪u_fr a q, w⟫_ℝ • u_fr a q := by
        simpa only [u_q, OrthonormalBasis.repr_apply_apply,
          bundleFrameOrthonormalBasis_apply] using (u_q.sum_repr w).symm
      nth_rw 1 [hw]; rw [map_sum]; simp_rw [map_smul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [show (∑ m : Fin d, Γ_coord j (toV (c q), z) m a • (⟪u_fr a q, w⟫_ℝ • u_fr m q)) =
          ⟪u_fr a q, w⟫_ℝ • ∑ m : Fin d, Γ_coord j (toV (c q), z) m a • u_fr m q by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun m _ ↦ smul_comm _ _ _]
      congr 1
      exact eq_sum_frame_of_inner_eq hu_frame hu_orth (hW₀_V hqW₀) _ _ fun m ↦ (hΓz m a).symm
    have hscalar_cd : ∀ m a : Fin d,
        ContDiffAt ℝ l (fun z ↦ Γ_coord j (toV (c q), z) m a) y' := fun m a ↦
      (((hΓ_coord_cd j m a).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun z hz ↦ ⟨hK_coord_sub hqK, hz⟩).contDiffAt (Metric.isOpen_ball.mem_nhds hy'_ball)).of_le
        (by simp)
    have hterm_cd : ∀ a m : Fin d, ContDiffAt ℝ l
        (fun z ↦ Γ_coord j (toV (c q), z) m a •
          ((innerSL ℝ (u_fr a q)).smulRight (u_fr m q) : V q →L[ℝ] V q)) y' :=
      fun a m ↦ (hscalar_cd m a).smul contDiffAt_const
    rw [(hev.iteratedFDeriv ℝ l).eq_of_nhds,
      iteratedFDeriv_fun_sum_apply (n := l) fun a _ ↦ ContDiffAt.sum fun m _ ↦ hterm_cd a m]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [iteratedFDeriv_fun_sum_apply (n := l) fun m _ ↦ hterm_cd a m]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    have hbasis_norm : ‖((innerSL ℝ (u_fr a q)).smulRight (u_fr m q) : V q →L[ℝ] V q)‖ ≤ 1 :=
      opNorm_innerSL_smulRight_le
        ((hu_orth q (hW₀_V hqW₀)).1 a) ((hu_orth q (hW₀_V hqW₀)).1 m)
    exact (norm_iteratedFDeriv_smul_const_le (hscalar_cd m a) hbasis_norm).trans
      (hCΓ j m a l (toV (c q)) hqK y' hy')
  refine (norm_iteratedFDeriv_synchronousConnForm_changeBasis_le cov hcov hq_norm hq_cov
    e e_ref i (hB_sub hy) l).trans ?_
  have hsum_bd : ∑ j : Fin n,
        ‖iteratedFDeriv ℝ l (fun z ↦ synchronousConnForm cov hcov q r₀ e_ref j z) y'‖ ≤
      ∑ j : Fin n, ∑ a : Fin d, ∑ m : Fin d, CΓ j m a l :=
    Finset.sum_le_sum fun j _ ↦ href_bound j
  have hlt := Finset.single_le_sum
    (f := fun k ↦ ∑ j : Fin n, ∑ a : Fin d, ∑ m : Fin d, CΓ j m a k)
    (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun a _ ↦
      Finset.sum_nonneg fun m _ ↦ hCΓ_nn j m a k)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
  have hterm_nn : 0 ≤ ∑ j : Fin n, ∑ a : Fin d, ∑ m : Fin d, CΓ j m a l :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun a _ ↦
      Finset.sum_nonneg fun m _ ↦ hCΓ_nn j m a l
  have h1n : 1 * (∑ j : Fin n, ∑ a : Fin d, ∑ m : Fin d, CΓ j m a l) ≤
      (n : ℝ) * ∑ k ∈ Finset.range (L + 1),
        ∑ j : Fin n, ∑ a : Fin d, ∑ m : Fin d, CΓ j m a k := by
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · have hsum0 : (∑ j : Fin n, ∑ a : Fin d, ∑ m : Fin d, CΓ j m a l) = 0 := by simp [hn0]
      rw [hsum0, mul_zero]; simp [hn0]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
      exact mul_le_mul hn1 hlt hterm_nn (by positivity)
  linarith

private lemma exists_precompact_synchronousGauge_patch
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (y₀ : M) :
    let n := Module.finrank ℝ E
    let Vn := EuclideanSpace ℝ (Fin n)
    ∃ (W_cov : Set M) (r₀ : ℝ),
      IsOpen W_cov ∧ y₀ ∈ W_cov ∧ 0 < r₀ ∧
      (∀ q ∈ W_cov, IsNormalDomain I M q (Metric.ball 0 r₀) ∧
        ∀ v ∈ Metric.ball (0 : TangentSpace I q) r₀, HasRadialFrameCover I F V q v) ∧
      ∀ r' : ℝ, 0 < r' → r' < r₀ → ∀ L : ℕ, ∃ C > 0, ∀ q ∈ W_cov,
        ∀ (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I q))
          (y : Vn), y ∈ Metric.closedBall (0 : Vn) r' → ∀ l ≤ L, ∀ i : Fin n,
          ‖iteratedFDeriv ℝ l (fun z ↦ synchronousConnForm cov hcov q r₀ e i z) y‖ ≤ C := by
  let n := Module.finrank ℝ E
  let d := Module.finrank ℝ F
  let Vn := EuclideanSpace ℝ (Fin n)
  obtain ⟨toV, W_M, W_V, W₀, e_fr, u_fr, r₀, U_mat, hW_M_open, hW_V_open, hW₀_open, hy₀_W₀,
    hW₀_M, hW₀_V, hW₀_src, he_frame, he_orth, hu_frame, hu_orth, hr₀, hW₀_norm, hU_open,
    hU_mat_cd, hU_eq⟩ :=
    exists_local_bundleFrame_radialParallel_contDiffOn (I := I) (M := M) (F := F) (V := V)
      cov hcov y₀
  let c := extChartAt I y₀
  let U_coord : Set Vn := toV '' (c '' W₀)
  let u₀ : Vn := toV (c y₀)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.1 hU_open u₀ ⟨c y₀, ⟨y₀, hy₀_W₀, rfl⟩, rfl⟩
  let K_coord : Set Vn := Metric.closedBall u₀ (δ / 2)
  have hK_coord_comp : IsCompact K_coord := isCompact_closedBall u₀ (δ / 2)
  have hK_coord_sub : K_coord ⊆ U_coord :=
    (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub
  let cFromV : Vn → M := fun u ↦ c.symm (toV.symm u)
  let U_par : Set (Vn × Vn) := U_coord ×ˢ Metric.ball (0 : Vn) r₀
  have hU_par_open : IsOpen U_par := hU_open.prod Metric.isOpen_ball
  let Φ : Vn × Vn → M := fun p ↦
    riemannianExp I M (cFromV p.1) (∑ j : Fin n, p.2 j • e_fr j (cFromV p.1))
  obtain ⟨hΦ_cd, hΦ_WV⟩ := contMDiffOn_gaugePatchExp (I := I) (y₀ := y₀) hW₀_M hW₀_src
    (toV := toV) he_frame he_orth hW₀_norm
  let Γ_coord : Fin n → Vn × Vn → Matrix (Fin d) (Fin d) ℝ := fun i p ↦ Matrix.of fun m a ↦
    ∑ k : Fin d, U_mat p k m *
        (fderiv ℝ (fun p' ↦ U_mat p' k a) p (0, EuclideanSpace.single i (1 : ℝ))) +
      ∑ k : Fin d, ∑ b : Fin d, U_mat p b m * U_mat p k a *
        bundleFrameConnCoeff cov u_fr b k (Φ p)
          (mfderiv 𝓘(ℝ, Vn × Vn) I Φ p (0, EuclideanSpace.single i (1 : ℝ)))
  have hΓ_coord_cd : ∀ i : Fin n, ∀ m a : Fin d,
      ContDiffOn ℝ ∞ (fun p ↦ Γ_coord i p m a) U_par := fun i m a ↦
    contDiffOn_gaugePatchGamma cov hW_V_open hu_frame hU_par_open hΦ_cd hΦ_WV hU_mat_cd i m a
  have hΓ_eq : ∀ (q : M) (hq : q ∈ W₀) (e_q : OrthonormalBasis (Fin n) ℝ (TangentSpace I q)),
      (∀ j : Fin n, e_q j = e_fr j q) → ∀ y ∈ Metric.ball (0 : Vn) r₀, ∀ i : Fin n,
      ∀ m a : Fin d,
        Γ_coord i (toV (c q), y) m a =
          ⟪u_fr m q, synchronousConnForm cov hcov q r₀ e_q i y (u_fr a q)⟫_ℝ :=
    fun q hq e_q he_q y hy i m a ↦ gaugePatchGamma_eq_inner cov hcov hW_V_open hW₀_src hu_frame
      hu_orth (fun q hq ↦ ⟨(hW₀_norm q hq).1, (hW₀_norm q hq).2.2⟩) hU_open hU_mat_cd hU_eq hΦ_cd
      hq e_q he_q hy i m a
  let W_cov : Set M := W₀ ∩ (fun q ↦ toV (c q)) ⁻¹' Metric.ball u₀ (δ / 2)
  refine ⟨W_cov, r₀,
    (toV.continuous.comp_continuousOn
      ((continuousOn_extChartAt y₀).mono hW₀_src)).isOpen_inter_preimage hW₀_open
      Metric.isOpen_ball,
    ⟨hy₀_W₀, Metric.mem_ball_self (half_pos hδ_pos)⟩, hr₀, fun q hq ↦ ?_,
    fun r' hr'_pos hr'_lt L ↦ ?_⟩
  · have hnorm_q := (hW₀_norm q hq.1).1
    exact ⟨hnorm_q, fun v hv ↦ hasRadialFrameCover_of_subset hW_V_open hu_frame hu_orth
      hnorm_q.subset_expDomain (hW₀_norm q hq.1).2.2 hv⟩
  · have hB_sub : Metric.closedBall (0 : Vn) r' ⊆ Metric.ball (0 : Vn) r₀ :=
      Metric.closedBall_subset_ball hr'_lt
    choose CΓ hCΓ_nn hCΓ using fun (i : Fin n) (m a : Fin d) (l : ℕ) ↦
      exists_compact_slice_iteratedFDeriv_bound hU_open Metric.isOpen_ball (hΓ_coord_cd i m a)
        hK_coord_comp hK_coord_sub (isCompact_closedBall 0 r') hB_sub l
    let C : ℝ := 1 + (n : ℝ) *
      ∑ l ∈ Finset.range (L + 1), ∑ j : Fin n, ∑ a : Fin d, ∑ m : Fin d, CΓ j m a l
    have hC_pos : 0 < C := by
      have hnn : 0 ≤ ∑ l ∈ Finset.range (L + 1),
          ∑ j : Fin n, ∑ a : Fin d, ∑ m : Fin d, CΓ j m a l :=
        Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j _ ↦
          Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun m _ ↦ hCΓ_nn j m a l
      positivity
    refine ⟨C, hC_pos, fun q hq e y hy l hl i ↦ ?_⟩
    exact norm_iteratedFDeriv_synchronousConnForm_of_coord_bound cov hcov hW_V_open hW₀_M hW₀_V
      he_frame he_orth hu_frame hu_orth hr'_lt (fun q hq ↦ ⟨(hW₀_norm q hq).1, (hW₀_norm q hq).2.2⟩)
      hK_coord_sub hΓ_coord_cd hΓ_eq CΓ hCΓ_nn hCΓ hq.1 (Metric.ball_subset_closedBall hq.2) e hy
      hl i

end LocalGaugePatch

/-! ### 3. Compact-manifold uniform `C^L` synchronous-gauge bounds -/

section CompactGaugeBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]
  [CompactSpace M]

/-- **Uniform `C^L` bounds on the synchronous connection 1-form**: on a compact boundaryless
smooth Riemannian manifold `(M, g)` with a smooth finite-rank Riemannian vector bundle `(F, V)` and
smooth metric-compatible connection `cov`, there exists a uniform normal radius `r > 0` such that
every `Metric.ball 0 r` is a normal domain with uniform radial frame covers and for every `L : ℕ`
there is `C > 0` independent of `x₀ : M`, orthonormal basis `e`, `i`, and `y ∈ closedBall 0 (r / 2)`
bounding `‖iteratedFDeriv ℝ l (synchronousConnForm cov hcov x₀ r e i) y‖ ≤ C` for all `l ≤ L`. -/
theorem exists_uniform_synchronousConnForm_iteratedFDeriv_bound
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) :
    let n := Module.finrank ℝ E
    let Vn := EuclideanSpace ℝ (Fin n)
    ∃ r > 0, (∀ x₀ : M, IsNormalDomain I M x₀ (Metric.ball 0 r)) ∧
      (∀ x₀ : M, ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
        HasRadialFrameCover I E (fun x : M ↦ TangentSpace I x) x₀ v ∧
        HasRadialFrameCover I F V x₀ v) ∧
      ∀ L : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ (x₀ : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
          (y : Vn), y ∈ Metric.closedBall (0 : Vn) (r / 2) → ∀ l ≤ L, ∀ i : Fin n,
          ‖iteratedFDeriv ℝ l (fun z ↦ synchronousConnForm cov hcov x₀ r e i z) y‖ ≤ C := by
  let n := Module.finrank ℝ E
  let Vn := EuclideanSpace ℝ (Fin n)
  obtain ⟨r_tm, hr_tm, hnorm_tm, hcov_all⟩ := exists_uniform_radialFrameCover (I := I) M
    F V
  choose W_cov r₀ hW_open hy₀_W hr₀ hW_norm hW_bnds using
    exists_precompact_synchronousGauge_patch (I := I) (M := M) (F := F) (V := V) cov hcov
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover W_cov hW_open fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, hy₀_W x⟩
  rcases t.eq_empty_or_nonempty with rfl | ht
  · refine ⟨1, one_pos, fun x₀ ↦ by simpa using ht_cov (Set.mem_univ x₀),
      fun x₀ ↦ by simpa using ht_cov (Set.mem_univ x₀),
      fun _ ↦ ⟨1, one_pos, fun x₀ ↦ by simpa using ht_cov (Set.mem_univ x₀)⟩⟩
  let r_bdl : ℝ := t.inf' ht r₀
  have hr_bdl : 0 < r_bdl := (Finset.lt_inf'_iff ht).2 fun p _ ↦ hr₀ p
  let r : ℝ := min r_tm r_bdl
  have hr_pos : 0 < r := lt_min hr_tm hr_bdl
  have hr_le : ∀ p ∈ t, r ≤ r₀ p := fun p hp ↦ (min_le_right _ _).trans (Finset.inf'_le r₀ hp)
  have hnorm_all : ∀ x₀ : M, IsNormalDomain I M x₀ (Metric.ball 0 r) := fun x₀ ↦
    (hnorm_tm x₀).ball (Metric.ball_subset_ball (min_le_left _ _)) hr_pos
  have hcov_r : ∀ x₀ : M, ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
      HasRadialFrameCover I E (fun x : M ↦ TangentSpace I x) x₀ v ∧
      HasRadialFrameCover I F V x₀ v := fun x₀ v hv ↦
    hcov_all x₀ v (Metric.ball_subset_ball (min_le_left _ _) hv)
  refine ⟨r, hr_pos, hnorm_all, hcov_r, fun L ↦ ?_⟩
  choose C_loc hC_pos hC_le using fun (p : t) ↦
    hW_bnds p.1 (r / 2) (half_pos hr_pos) ((half_lt_self hr_pos).trans_le (hr_le p.1 p.2)) L
  let C : ℝ := t.attach.sup' (Finset.attach_nonempty_iff.mpr ht) C_loc
  have hC : 0 < C := by
    obtain ⟨p, hp⟩ := ht
    exact (hC_pos ⟨p, hp⟩).trans_le (Finset.le_sup' C_loc (Finset.mem_attach t ⟨p, hp⟩))
  refine ⟨C, hC, fun x₀ e y hy l hl i ↦ ?_⟩
  obtain ⟨p, hp, hx₀p⟩ := Set.mem_iUnion₂.1 (ht_cov (Set.mem_univ x₀))
  have hle_r₀ : r ≤ r₀ p := hr_le p hp
  have hnorm_p := (hW_norm p x₀ hx₀p).1
  have hcov_p := (hW_norm p x₀ hx₀p).2
  have hev : (fun z ↦ synchronousConnForm cov hcov x₀ r e i z) =ᶠ[𝓝 y]
      fun z ↦ synchronousConnForm cov hcov x₀ (r₀ p) e i z := by
    have hy_ball : y ∈ Metric.ball (0 : Vn) r :=
      Metric.closedBall_subset_ball (half_lt_self hr_pos) hy
    filter_upwards [Metric.isOpen_ball.mem_nhds hy_ball] with z hz
    exact synchronousConnForm_congr_radius cov hcov hle_r₀ (hnorm_all x₀) hnorm_p hcov_p e i hz
  rw [(hev.iteratedFDeriv ℝ l).eq_of_nhds]
  exact (hC_le ⟨p, hp⟩ x₀ hx₀p e y hy l hl i).trans
    (Finset.le_sup' C_loc (Finset.mem_attach t ⟨p, hp⟩))

/-- **Master bundled uniform normal-coordinate and synchronous-gauge theorem**: on a compact
boundaryless smooth Riemannian manifold `(M, g)` with a smooth finite-rank Riemannian vector bundle
`(F, V)` and smooth metric-compatible connection `cov`, there exists a single uniform normal radius
`r > 0` carrying uniform normal balls, uniform radial frame covers for `T M` and `V`, canonical 0-
and 1-jets for `g⁻¹`, `√(det g)`, and `Γ_i`, the exact radial gauge `∑ i, y i • Γ_i(y) = 0`, a
uniform positive lower bound on `√(det g)`, and basis-independent uniform `C^L` derivative bounds on
`Metric.closedBall 0 (r / 2)` for `g`, `g⁻¹`, `√(det g)`, and `Γ_i`. -/
theorem exists_uniform_synchronousConnForm_bounds
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) :
    let n := Module.finrank ℝ E
    let Vn := EuclideanSpace ℝ (Fin n)
    ∃ r > 0,
      (∀ x₀ : M, IsNormalDomain I M x₀ (Metric.ball 0 r) ∧
        (∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
          HasRadialFrameCover I E (fun x : M ↦ TangentSpace I x) x₀ v ∧
          HasRadialFrameCover I F V x₀ v) ∧
        ∀ (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)),
          normalInvMetricMatrix I M x₀ e 0 = 1 ∧
          fderiv ℝ (normalInvMetricMatrix I M x₀ e) 0 = 0 ∧
          normalCoordVolDensity I M x₀ e 0 = 1 ∧
          fderiv ℝ (normalCoordVolDensity I M x₀ e) 0 = 0 ∧
          (∀ i : Fin n, synchronousConnForm cov hcov x₀ r e i 0 = 0) ∧
          (∀ i p : Fin n,
            fderiv ℝ (fun z ↦ synchronousConnForm cov hcov x₀ r e i z) 0
                (EuclideanSpace.single p (1 : ℝ)) =
              (1 / 2 : ℝ) • cov.curvatureTensorCLM x₀ (e p) (e i)) ∧
          ∀ y ∈ Metric.ball (0 : Vn) r,
            ∑ i : Fin n, y i • synchronousConnForm cov hcov x₀ r e i y = 0) ∧
      (∃ c > 0, ∀ (x₀ : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
        (y : Vn), y ∈ Metric.closedBall (0 : Vn) (r / 2) →
        c ≤ normalCoordVolDensity I M x₀ e y) ∧
      ∀ L : ℕ, ∃ C > 0, ∀ (x₀ : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
        (y : Vn), y ∈ Metric.closedBall (0 : Vn) (r / 2) → ∀ l ≤ L,
        (∀ i j : Fin n,
          ‖iteratedFDeriv ℝ l (fun z ↦ normalMetricMatrix I M x₀ e z i j) y‖ ≤ C) ∧
        (∀ i j : Fin n,
          ‖iteratedFDeriv ℝ l (fun z ↦ normalInvMetricMatrix I M x₀ e z i j) y‖ ≤ C) ∧
        ‖iteratedFDeriv ℝ l (normalCoordVolDensity I M x₀ e) y‖ ≤ C ∧
        ∀ i : Fin n,
          ‖iteratedFDeriv ℝ l (fun z ↦ synchronousConnForm cov hcov x₀ r e i z) y‖ ≤ C := by
  let n := Module.finrank ℝ E
  let Vn := EuclideanSpace ℝ (Fin n)
  obtain ⟨r_geom, hr_geom, hnorm_geom, ⟨c_vol, hc_vol, hvol_low⟩, hgeom_deriv⟩ :=
    exists_uniform_normalGeometry_bounds I M
  obtain ⟨r_conn, hr_conn, hnorm_conn, hcov_conn, hconn_deriv⟩ :=
    exists_uniform_synchronousConnForm_iteratedFDeriv_bound cov hcov
  let r : ℝ := min r_geom r_conn
  have hr_pos : 0 < r := lt_min hr_geom hr_conn
  have hnorm_all : ∀ x₀ : M, IsNormalDomain I M x₀ (Metric.ball 0 r) := fun x₀ ↦
    (hnorm_geom x₀).ball (Metric.ball_subset_ball (min_le_left _ _)) hr_pos
  have hcov_r : ∀ x₀ : M, ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
      HasRadialFrameCover I E (fun x : M ↦ TangentSpace I x) x₀ v ∧
      HasRadialFrameCover I F V x₀ v := fun x₀ v hv ↦
    hcov_conn x₀ v (Metric.ball_subset_ball (min_le_right _ _) hv)
  have hhalf_geom : Metric.closedBall (0 : Vn) (r / 2) ⊆ Metric.closedBall (0 : Vn) (r_geom / 2) :=
    Metric.closedBall_subset_closedBall (by linarith [min_le_left r_geom r_conn])
  have hhalf_conn : Metric.closedBall (0 : Vn) (r / 2) ⊆ Metric.closedBall (0 : Vn) (r_conn / 2) :=
    Metric.closedBall_subset_closedBall (by linarith [min_le_right r_geom r_conn])
  refine ⟨r, hr_pos, fun x₀ ↦ ⟨hnorm_all x₀, hcov_r x₀, fun e ↦ ?_⟩,
    ⟨c_vol, hc_vol, fun x₀ e y hy ↦ hvol_low x₀ e y (hhalf_geom hy)⟩, fun L ↦ ?_⟩
  · have hcov_V : ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r, HasRadialFrameCover I F V x₀ v :=
      fun v hv ↦ (hcov_r x₀ v hv).2
    refine ⟨normalInvMetricMatrix_zero x₀ e, fderiv_normalInvMetricMatrix_zero x₀ e,
      normalCoordVolDensity_zero x₀ e, fderiv_normalCoordVolDensity_zero x₀ e,
      fun i ↦ (synchronous_connection_taylor cov hcov (hnorm_all x₀) hcov_V e i).1,
      fun i p ↦ (synchronous_connection_taylor cov hcov (hnorm_all x₀) hcov_V e i).2 p,
      fun y hy ↦ sum_smul_synchronousConnForm_eq_zero cov hcov (hnorm_all x₀) hcov_V e hy⟩
  · obtain ⟨C_g, hC_g_pos, hC_g⟩ := hgeom_deriv L
    obtain ⟨C_c, hC_c_pos, hC_c⟩ := hconn_deriv L
    refine ⟨max C_g C_c, hC_g_pos.trans_le (le_max_left _ _), fun x₀ e y hy l hl ↦ ?_⟩
    obtain ⟨hM, hI, hV⟩ := hC_g x₀ e y (hhalf_geom hy) l hl
    refine ⟨fun i j ↦ (hM i j).trans (le_max_left _ _),
      fun i j ↦ (hI i j).trans (le_max_left _ _), hV.trans (le_max_left _ _), fun i ↦ ?_⟩
    have hev : (fun z ↦ synchronousConnForm cov hcov x₀ r e i z) =ᶠ[𝓝 y]
        fun z ↦ synchronousConnForm cov hcov x₀ r_conn e i z := by
      have hy_ball : y ∈ Metric.ball (0 : Vn) r :=
        Metric.closedBall_subset_ball (half_lt_self hr_pos) hy
      filter_upwards [Metric.isOpen_ball.mem_nhds hy_ball] with z hz
      exact synchronousConnForm_congr_radius cov hcov (min_le_right _ _) (hnorm_all x₀)
        (hnorm_conn x₀) (fun v hv ↦ (hcov_conn x₀ v hv).2) e i hz
    rw [(hev.iteratedFDeriv ℝ l).eq_of_nhds]
    exact (hC_c x₀ e y (hhalf_conn hy) l hl i).trans (le_max_right _ _)

end CompactGaugeBounds

/-! ### 4. Non-vacuity witness on the round 2-sphere -/

section SphereWitness

private lemma sphere_fin2_nontrivial :
    Nontrivial (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  refine ⟨⟨⟨EuclideanSpace.single 0 (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩,
    ⟨EuclideanSpace.single 1 (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun x : S ↦ x.1.ofLp 0) h; norm_num at h0

private lemma sphere_fin2_half_curvature_ne_zero
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (e : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) x₀)) :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]⟩
    let _ : IsManifold (𝓡 2) ∞ S := IsManifold.of_le (n := ω) (by simp)
    let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun x : S ↦ TangentSpace (𝓡 2) x) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    (1 / 2 : ℝ) • (leviCivitaConnection (𝓡 2) S).curvatureTensorCLM x₀ (e 0) (e 1) ≠ 0 := by
  intro S _ _ _ heq
  have happly := congrArg (fun L : TangentSpace (𝓡 2) x₀ →L[ℝ] TangentSpace (𝓡 2) x₀ ↦ L (e 0)) heq
  rw [zero_apply, smul_apply, CovariantDerivative.curvatureTensorCLM_apply] at happly
  have hsphere := curvatureTensor_sphere (p := x₀) (e 0) (e 1) (e 0)
  have hcurv : ((leviCivitaConnection (𝓡 2) S).curvatureTensor x₀ (e 0) (e 1)) (e 0) = -e 1 := by
    simpa only [e.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0), zero_smul, zero_sub,
      real_inner_self_eq_norm_sq, e.orthonormal.1 0, one_pow, one_smul] using hsphere
  have hcurv' := congrArg ((1 / 2 : ℝ) • ·) hcurv
  rw [happly, smul_neg, eq_comm, neg_eq_zero] at hcurv'
  have h0 := congrArg norm hcurv'
  rw [norm_smul, Real.norm_of_nonneg (by positivity), e.orthonormal.1 1, norm_zero] at h0
  norm_num at h0

/-- Curved non-vacuity witness on the round 2-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3))
1`: instantiates `exists_uniform_synchronousConnForm_bounds` for the Levi-Civita connection with
uniform `C¹` derivative bounds on `g⁻¹`, `√(det g)`, and `Γ_i` alongside non-vanishing origin jet
`∂_0 Γ_1(0) ≠ 0`. -/
theorem uniformGaugeBounds_sphere_fin2_witness :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]⟩
    let _ : IsManifold (𝓡 2) ∞ S := IsManifold.of_le (n := ω) (by simp)
    let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun x : S ↦ TangentSpace (𝓡 2) x) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    let cov := leviCivitaConnection (𝓡 2) S
    let hcov := isMetricCompatible_leviCivitaConnection (𝓡 2) (M := S)
    Nontrivial S ∧
      ∃ r > 0, ∃ C > 0,
        (∀ (x₀ : S) (e : OrthonormalBasis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
            (TangentSpace (𝓡 2) x₀))
          (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))),
          y ∈ Metric.closedBall
            (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))) (r / 2) →
          ∀ l ≤ 1,
          (∀ i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))),
            ‖iteratedFDeriv ℝ l (fun z ↦ normalInvMetricMatrix (𝓡 2) S x₀ e z i j) y‖ ≤ C) ∧
          ‖iteratedFDeriv ℝ l (normalCoordVolDensity (𝓡 2) S x₀ e) y‖ ≤ C ∧
          ∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))),
            ‖iteratedFDeriv ℝ l (fun z ↦ synchronousConnForm cov hcov x₀ r e i z) y‖ ≤ C) ∧
        ∃ (x₀ : S) (e : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) x₀)),
          synchronousConnForm cov hcov x₀ r e 1 0 = 0 ∧
          fderiv ℝ (fun z ↦ synchronousConnForm cov hcov x₀ r e 1 z) 0
            (EuclideanSpace.single 0 (1 : ℝ)) ≠ 0 := by
  intro S _ _ _ cov hcov
  obtain ⟨r, hr, hall, -, hderiv⟩ := exists_uniform_synchronousConnForm_bounds cov hcov
  obtain ⟨C, hC, hbd⟩ := hderiv 1
  let x₀ : S := ⟨EuclideanSpace.single 0 (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 2) x₀) = 2 := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  let e : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) x₀) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) x₀)).reindex (finCongr hdim)
  have hcov_x₀ : ∀ v ∈ Metric.ball (0 : TangentSpace (𝓡 2) x₀) r,
      HasRadialFrameCover (𝓡 2) (EuclideanSpace ℝ (Fin 2))
        (fun x : S ↦ TangentSpace (𝓡 2) x) x₀ v := fun v hv ↦ ((hall x₀).2.1 v hv).2
  have h0_eq : synchronousConnForm cov hcov x₀ r e 1 0 = 0 :=
    synchronousConnForm_zero cov hcov (hall x₀).1 hcov_x₀ e 1
  have hfd : fderiv ℝ (fun z ↦ synchronousConnForm cov hcov x₀ r e 1 z) 0
      (EuclideanSpace.single 0 (1 : ℝ)) =
      (1 / 2 : ℝ) • cov.curvatureTensorCLM x₀ (e 0) (e 1) :=
    fderiv_synchronousConnForm_zero cov hcov (hall x₀).1 hcov_x₀ e 1 0
  have hne : fderiv ℝ (fun z ↦ synchronousConnForm cov hcov x₀ r e 1 z) 0
      (EuclideanSpace.single 0 (1 : ℝ)) ≠ 0 := by
    rw [hfd]; exact sphere_fin2_half_curvature_ne_zero x₀ e
  refine ⟨sphere_fin2_nontrivial, r, hr, C, hC, fun x e' y hy l hl ↦ ?_, x₀, e, h0_eq, hne⟩
  have hbd' := hbd x e' y hy l hl
  exact ⟨fun i j ↦ hbd'.2.1 i j, hbd'.2.2.1, hbd'.2.2.2⟩

end SphereWitness

end TauCeti

end

