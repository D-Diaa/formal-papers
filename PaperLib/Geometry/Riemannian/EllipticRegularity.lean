/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.OpenPos
import PaperLib.MeasureTheory.Measure.BasisHaar
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.Smooth
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.SmoothMultiplication
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.MeasureTheory.Function.LocalRepresentative
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Weak Elliptic Regularity and Smooth Schrödinger Solver on Compact Riemannian Manifolds

Proves global elliptic regularity and smooth solvability under standard Lean axioms on a compact
smooth Riemannian manifold `(M, g)` without boundary:

1. `PaperLib.Geometry.Riemannian.exists_smooth_solution_schrodinger`: for all `a > 0`, `c > 0`,
   and `f ∈ C^∞(M, ℝ)`, there exists `u ∈ C^∞(M, ℝ)` solving `-a Δ_g u + c u = f` pointwise on
   `M` (`Δ_g = TauCeti.Manifold.laplaceBeltrami`).
2. `PaperLib.Geometry.Riemannian.contMDiff_of_c2_laplace_add_eq_smooth`: any `C²` function
   `u : M → ℝ` solving `-Δ_g u + c u = f` with `f ∈ C^∞(M, ℝ)` is smooth.
3. `PaperLib.Geometry.Riemannian.contMDiff_of_c2_mul_laplace_add_eq_smooth`: general nondegenerate
   `C² → C^∞` elliptic regularity for `-a Δ_g u + c u = f` (`a ≠ 0`).

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer-Verlag, Berlin, 2001.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators. I: Distribution Theory
  and Fourier Analysis*, Springer-Verlag, Berlin, 2003.
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Applied Mathematical Sciences,
  vol. 115, Springer, New York, 2010.
* J. Moser, *On Harnack's theorem for elliptic differential equations*, Comm. Pure Appl. Math.
  **14** (1961), 577–591.
* S.-T. Yau, *On the Ricci curvature of a compact Kähler manifold and the complex Monge-Ampère
  equation, I*, Comm. Pure Appl. Math. **31** (1978), 339–411.
-/

public section

noncomputable section

open Bundle FiberBundle Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open PaperLib.MeasureTheory (finBasisEquiv finBasisEquiv_single map_volume_eq_finBasis_addHaar)
open scoped ContDiff Distributions InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

namespace PaperLib.Geometry.Riemannian

section Helpers

/-- Finite sum of `ContinuousOn` real functions is `ContinuousOn`. -/
private theorem continuousOn_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} {f : ι → α → ℝ} {t : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : α ↦ (0 : ℝ)) t)
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Type synonym of smooth real-valued functions on `M`, carrying the `H¹` inner product
`⟪u, v⟫ = c ∫ u v ∂μ + a ∫ ⟨∇u, ∇v⟩ ∂μ`. -/
private def PreSchrodinger (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (_a _c : ℝ) : Type _ := C^∞⟮𝓘(ℝ, E), M; ℝ⟯

section PreSchrodingerAPI
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {a c : ℝ}
private def PreSchrodinger.toSmooth (u : PreSchrodinger E M a c) : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := u

private def PreSchrodinger.ofSmooth (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : PreSchrodinger E M a c := u

private instance instAddCommGroupPreSchrodinger : AddCommGroup (PreSchrodinger E M a c) :=
  inferInstanceAs (AddCommGroup C^∞⟮𝓘(ℝ, E), M; ℝ⟯)

private instance instModulePreSchrodinger : Module ℝ (PreSchrodinger E M a c) :=
  inferInstanceAs (Module ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
end PreSchrodingerAPI
end Helpers

section WeakEllipticRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
private theorem isManifold_top_add_one : IsManifold 𝓘(ℝ, E) (∞ + 1) M :=
  IsManifold.of_le (by
    rw [show (∞ : ℕ∞ω) + 1 = ∞ from by
      change ((⊤ : ℕ∞) : ℕ∞ω) + ((1 : ℕ∞) : ℕ∞ω) = ((⊤ : ℕ∞) : ℕ∞ω)
      rw [← WithTop.coe_add, top_add]])

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
private theorem extChartAt_symm_mem_baseSet (p : M) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) p).target) :
    (extChartAt 𝓘(ℝ, E) p).symm y ∈
      (FiberBundle.trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).baseSet := by
  rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := 𝓘(ℝ, E))]
  exact (extChartAt 𝓘(ℝ, E) p).map_target hy

omit [IsManifold 𝓘(ℝ, E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
private theorem isOpen_chartPreimage (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} :
    IsOpen ((extChartAt 𝓘(ℝ, E) p).source ∩
      (extChartAt 𝓘(ℝ, E) p) ⁻¹' (finBasisEquiv E '' (Ω : Set _))) :=
  (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p)
    ((finBasisEquiv E).isOpenMap _ Ω.isOpen)

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
private theorem contMDiffOn_chart_pullback (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    {g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ} (hg : ContDiffOn ℝ ∞ g (Ω : Set _)) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (fun x ↦ g ((finBasisEquiv E).symm (extChartAt 𝓘(ℝ, E) p x)))
      ((extChartAt 𝓘(ℝ, E) p).source ∩
        (extChartAt 𝓘(ℝ, E) p) ⁻¹' (finBasisEquiv E '' (Ω : Set _))) :=
  hg.contMDiffOn.comp ((finBasisEquiv E).symm.contDiff.contMDiff.comp_contMDiffOn
    ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := p)).mono
      (inter_subset_left.trans (extChartAt_source (I := 𝓘(ℝ, E)) p).le)))
    fun _ hx ↦ by
      obtain ⟨ξ, hξ, hEq⟩ := hx.2
      change (finBasisEquiv E).symm (extChartAt 𝓘(ℝ, E) p _) ∈ (Ω : Set _)
      rw [← hEq, (finBasisEquiv E).symm_apply_apply]; exact hξ

/-- Divergence-form principal matrix `a(ξ) = ρ(e⁻¹(Φ ξ)) · (G(e⁻¹(Φ ξ)))⁻¹`. -/
private def chartDivMatrix (p : M) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ := fun ξ ↦
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  let x := (extChartAt 𝓘(ℝ, E) p).symm (finBasisEquiv E ξ)
  TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) p x •
    Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) p x

/-- Every entry of `chartDivMatrix p` is `C^∞` on
`(finBasisEquiv E) ⁻¹' (extChartAt p).target`. -/
private theorem contDiffOn_chartDivMatrix_entry (p : M) (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun ξ ↦ chartDivMatrix p ξ i j)
      (finBasisEquiv E ⁻¹' (extChartAt 𝓘(ℝ, E) p).target) := by
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := isManifold_top_add_one
  exact (contMDiffOn_iff_contDiffOn.mp
    (((TauCeti.contMDiffOn_chartVolumeDensity (I := 𝓘(ℝ, E)) (n := ∞) p).mul
      (Riemannian.Tensor.contMDiffOn_chartInvGramMatrix_entry (I := 𝓘(ℝ, E)) (n := ∞) p i j)).comp
      (contMDiffOn_extChartAt_symm p) fun _ hy ↦ extChartAt_symm_mem_baseSet p hy)).comp
    (finBasisEquiv E).contDiff.contDiffOn (mapsTo_preimage _ _)

/-- `chartDivMatrix p` is continuous on `(finBasisEquiv E) ⁻¹' (extChartAt p).target`. -/
private theorem continuousOn_chartDivMatrix (p : M) :
    ContinuousOn (chartDivMatrix p) (finBasisEquiv E ⁻¹' (extChartAt 𝓘(ℝ, E) p).target) := by
  change ContinuousOn (fun ξ (i j : Fin (Module.finrank ℝ E)) ↦ chartDivMatrix p ξ i j) _
  rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
  exact (contDiffOn_chartDivMatrix_entry p i j).continuousOn

/-- The divergence-form energy integrand of `chartDivMatrix p` is `L^∞` on any ball whose closure
lies in `Φ ⁻¹' e.target`. -/
private theorem memLp_energyIntegrand_chartDivMatrix (p : M)
    {ξ₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} {R : ℝ}
    (hRsub : closedBall ξ₀ R ⊆ finBasisEquiv E ⁻¹' (extChartAt 𝓘(ℝ, E) p).target) :
    MemLp (fun ξ ↦ TauCeti.PDE.energyIntegrand (chartDivMatrix p ξ) 0 0) ⊤
      (volume.restrict (ball ξ₀ R)) := by
  let d := Module.finrank ℝ E; let E' := EuclideanSpace ℝ (Fin d)
  let Ω : Opens E' := ⟨ball ξ₀ R, isOpen_ball⟩
  exact TauCeti.PDE.memLp_energyIntegrand_of_continuousOn (Omega := Ω)
    ((isCompact_closedBall ξ₀ R).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
    ((continuousOn_chartDivMatrix p).mono (closure_ball_subset_closedBall.trans hRsub))
    continuousOn_const continuousOn_const

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- `chartDivMatrix p ξ` is symmetric positive definite for `ξ ∈ Φ ⁻¹' e.target`. -/
private theorem posDef_chartDivMatrix (p : M)
    {ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hξ : ξ ∈ finBasisEquiv E ⁻¹' (extChartAt 𝓘(ℝ, E) p).target) :
    (chartDivMatrix p ξ).PosDef := by
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  let x := (extChartAt 𝓘(ℝ, E) p).symm (finBasisEquiv E ξ)
  have hbase := extChartAt_symm_mem_baseSet p hξ
  have hGinv : (Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) p x).PosDef := by
    rw [Riemannian.Tensor.chartInvGramMatrix_def]
    exact (Riemannian.Tensor.posDef_chartGramMatrix (I := 𝓘(ℝ, E)) p hbase).inv
  refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun v hv ↦ ?_⟩
  · change (TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) p x •
        Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) p x)ᴴ = _
    rw [Matrix.conjTranspose_smul, star_trivial, hGinv.isHermitian.eq]; rfl
  · change 0 < star v ⬝ᵥ (TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) p x •
        Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) p x).mulVec v
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos (TauCeti.chartVolumeDensity_pos (I := 𝓘(ℝ, E)) p hbase)
      ((Matrix.posDef_iff_dotProduct_mulVec.1 hGinv).2 hv)

/-- `chartDivMatrix p` is uniformly elliptic on any compact `K ⊆ Φ ⁻¹' e.target`. -/
private theorem uniformlyEllipticOn_chartDivMatrix (p : M)
    {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ finBasisEquiv E ⁻¹' (extChartAt 𝓘(ℝ, E) p).target) :
    ∃ lam Lam : ℝ, TauCeti.PDE.UniformlyEllipticOn K (chartDivMatrix p) lam Lam := by
  let d := Module.finrank ℝ E; let E' := EuclideanSpace ℝ (Fin d)
  let S : Set E' := Metric.sphere (0 : E') 1
  let q : E' × E' → ℝ := fun z ↦
    dotProduct (WithLp.ofLp z.2) ((chartDivMatrix p z.1).mulVec (WithLp.ofLp z.2))
  have hq_cont : ContinuousOn q (K ×ˢ S) := by
    have hq_eq : q = fun z : E' × E' ↦
        ∑ i : Fin d, ∑ j : Fin d, z.2 i * (chartDivMatrix p z.1 i j * z.2 j) := by
      funext ⟨ξ, v⟩; simp only [q, dotProduct, Matrix.mulVec, Finset.mul_sum]; rfl
    rw [hq_eq]
    refine continuousOn_finset_sum_real fun i _ ↦ continuousOn_finset_sum_real fun j _ ↦ ?_
    exact ((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousOn.mul
      ((((contDiffOn_chartDivMatrix_entry p i j).continuousOn.mono hK_sub).comp
        continuous_fst.continuousOn (fun _ (h : _ ∈ K ×ˢ S) ↦ h.1)).mul
        ((EuclideanSpace.proj j).continuous.comp continuous_snd).continuousOn)
  have hq_pos : ∀ z ∈ K ×ˢ S, 0 < q z := by
    rintro ⟨ξ, v⟩ ⟨hξK, hvS⟩
    have hv0 : WithLp.ofLp v ≠ 0 := fun h ↦ by
      have hvnorm : ‖v‖ = 1 := by simpa [S, mem_sphere_zero_iff_norm] using hvS
      have h0 : v = 0 := by ext i; exact congr_fun h i
      rw [h0, norm_zero] at hvnorm; norm_num at hvnorm
    simpa [q] using (Matrix.posDef_iff_dotProduct_mulVec.1
      (posDef_chartDivMatrix p (hK_sub hξK))).2 hv0
  obtain ⟨lam, hlam, hlam_le⟩ : ∃ lam : ℝ, 0 < lam ∧ ∀ z ∈ K ×ˢ S, lam ≤ q z := by
    by_cases hne : (K ×ˢ S).Nonempty
    · obtain ⟨z₀, hz₀, hmin⟩ := (hK_comp.prod (isCompact_sphere 0 1)).exists_isMinOn hne hq_cont
      exact ⟨q z₀, hq_pos z₀ hz₀, fun z hz ↦ hmin hz⟩
    · exact ⟨1, zero_lt_one, fun z hz ↦ (hne ⟨z, hz⟩).elim⟩
  have hc : ContinuousOn
      (fun ξ : E' ↦ ∑ i : Fin d, ∑ j : Fin d, |chartDivMatrix p ξ i j|) K :=
    continuousOn_finset_sum_real fun i _ ↦ continuousOn_finset_sum_real fun j _ ↦
      ((contDiffOn_chartDivMatrix_entry p i j).continuousOn.mono hK_sub).abs
  obtain ⟨M0, hM0⟩ := hK_comp.exists_bound_of_continuousOn hc
  have hM_le : ∀ ξ ∈ K, ∑ i : Fin d, ∑ j : Fin d, |chartDivMatrix p ξ i j| ≤ max M0 0 :=
    fun ξ hξ ↦ by
      have h1 := hM0 ξ hξ
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
  refine ⟨lam, max lam (max M0 0), (TauCeti.PDE.uniformlyEllipticOn_iff ..).2
    ⟨hlam, le_max_left _ _, fun ξ hξ ↦ ⟨fun v ↦ ?_, fun η v ↦ ?_⟩⟩⟩
  · by_cases hv0 : v = 0
    · subst hv0; simp [Matrix.toQuadraticForm']
    · have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
      let u : E' := ‖v‖⁻¹ • v
      have huS : u ∈ S := by
        simp only [S, mem_sphere_zero_iff_norm, u, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ hvn.ne'
      have hscale : q (ξ, v) = ‖v‖ ^ 2 * q (ξ, u) := by
        have hvu : WithLp.ofLp v = ‖v‖ • WithLp.ofLp u := by
          ext i; change v i = ‖v‖ * (‖v‖⁻¹ * v i)
          rw [← mul_assoc, mul_inv_cancel₀ hvn.ne', one_mul]
        dsimp only [q]
        rw [hvu, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
      have hqf : (chartDivMatrix p ξ).toQuadraticForm' v = q (ξ, v) :=
        Matrix.toLinearMap₂'_apply' (chartDivMatrix p ξ) (WithLp.ofLp v) (WithLp.ofLp v)
      rw [hqf, hscale]; nlinarith [hlam_le (ξ, u) ⟨hξ, huS⟩, sq_nonneg ‖v‖]
  · calc |WithLp.ofLp η ⬝ᵥ (chartDivMatrix p ξ *ᵥ WithLp.ofLp v)|
        = |∑ i : Fin d, ∑ j : Fin d, η i * (chartDivMatrix p ξ i j * v j)| := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rfl
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, |η i * (chartDivMatrix p ξ i j * v j)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖η‖ * (|chartDivMatrix p ξ i j| * ‖v‖) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul]
          have hη : |η i| ≤ ‖η‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le η i
          have hv : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
          gcongr
      _ = (∑ i : Fin d, ∑ j : Fin d, |chartDivMatrix p ξ i j|) * ‖η‖ * ‖v‖ := by
          simp only [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ max lam (max M0 0) * ‖η‖ * ‖v‖ := by
          have h1 := (hM_le ξ hξ).trans (le_max_right lam (max M0 0)); gcongr

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Transplanting a test function `φ : 𝓓(Ω, ℝ)` on a chart open `Ω ⊆ Φ ⁻¹' e.target` to a
smooth function `ψ ∈ C^∞(M, ℝ)` supported inside `e.source ∩ e ⁻¹' (Φ '' Ω)`. -/
private theorem exists_transplant_testFunction [T2Space M] (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hΩt : MapsTo (finBasisEquiv E) (Ω : Set _) (extChartAt 𝓘(ℝ, E) p).target)
    (φ : 𝓓(Ω, ℝ)) :
    ∃ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x ∉ (extChartAt 𝓘(ℝ, E) p).source ∩
          (extChartAt 𝓘(ℝ, E) p) ⁻¹' (finBasisEquiv E '' (Ω : Set _)), ψ x = 0) ∧
      (∀ x ∉ (extChartAt 𝓘(ℝ, E) p).source ∩
          (extChartAt 𝓘(ℝ, E) p) ⁻¹' (finBasisEquiv E '' (Ω : Set _)),
          mvfderiv 𝓘(ℝ, E) ψ x = 0) ∧
      (∀ ξ ∈ (Ω : Set _),
          ψ ((extChartAt 𝓘(ℝ, E) p).symm (finBasisEquiv E ξ)) = φ ξ) := by
  let e := extChartAt 𝓘(ℝ, E) p
  let Φ := finBasisEquiv E
  let φE : E → ℝ := fun y ↦ φ (Φ.symm y)
  have hφE_supp : tsupport φE ⊆ e.target := fun y hy ↦ by
    have h := hΩt (φ.tsupport_subset (tsupport_comp_subset_preimage φ Φ.symm.continuous hy))
    rwa [show finBasisEquiv E (Φ.symm y) = y from Φ.apply_symm_apply y] at h
  obtain ⟨ψFun, hψ_cd, _, hψ_supp, hψ_eq⟩ :=
    TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq (I := 𝓘(ℝ, E)) (c := p)
      (φ.contDiff.comp Φ.symm.contDiff)
      (φ.hasCompactSupport.comp_homeomorph Φ.symm.toHomeomorph) hφE_supp
  have hψ_supp_S : tsupport ψFun ⊆ e.source ∩ e ⁻¹' (Φ '' (Ω : Set _)) := fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := hψ_supp hx
    refine ⟨e.map_target (hφE_supp hy), ?_⟩
    change e (e.symm y) ∈ Φ '' (Ω : Set _); rw [e.right_inv (hφE_supp hy)]
    exact ⟨Φ.symm y, φ.tsupport_subset (tsupport_comp_subset_preimage φ Φ.symm.continuous hy),
      Φ.apply_symm_apply y⟩
  refine ⟨⟨ψFun, hψ_cd⟩, fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψ_supp_S h),
    fun x hx ↦ ?_, fun ξ hξ ↦ by simpa [φE, Φ.symm_apply_apply] using hψ_eq (Φ ξ) (hΩt hξ)⟩
  have hev : ψFun =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) :=
    Filter.eventually_of_mem ((isClosed_tsupport ψFun).isOpen_compl.mem_nhds fun h ↦
      hx (hψ_supp_S h)) fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy
  change mvfderiv 𝓘(ℝ, E) ψFun x = 0
  rw [mvfderiv, hev.mfderiv_eq, mfderiv_const,
    ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- In chart coordinates via `finBasisEquiv E`, the density-weighted inner product of manifold
gradients equals the divergence-form bilinear pairing with `chartDivMatrix`. -/
private theorem inner_mgradient_comp_symm (p : M)
    {u v : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 u) (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 v)
    {ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hξ : ξ ∈ finBasisEquiv E ⁻¹' (extChartAt 𝓘(ℝ, E) p).target) :
    TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) p
        ((extChartAt 𝓘(ℝ, E) p).symm (finBasisEquiv E ξ)) *
        ⟪TauCeti.Manifold.mgradient 𝓘(ℝ, E) u
            ((extChartAt 𝓘(ℝ, E) p).symm (finBasisEquiv E ξ)),
          TauCeti.Manifold.mgradient 𝓘(ℝ, E) v
            ((extChartAt 𝓘(ℝ, E) p).symm (finBasisEquiv E ξ))⟫_ℝ =
      TauCeti.PDE.matrixBilinearForm (chartDivMatrix p ξ)
        (gradient (fun ζ ↦ v ((extChartAt 𝓘(ℝ, E) p).symm (finBasisEquiv E ζ))) ξ)
        (gradient (fun ζ ↦ u ((extChartAt 𝓘(ℝ, E) p).symm (finBasisEquiv E ζ))) ξ) := by
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  let e := extChartAt 𝓘(ℝ, E) p; let Φ := finBasisEquiv E; set x := e.symm (Φ ξ)
  have hx : x ∈ (chartAt E p).source := by
    rw [← extChartAt_source (I := 𝓘(ℝ, E))]; exact e.map_target hξ
  have hcoord : ∀ (w : M → ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 w →
      ∀ k : Fin (Module.finrank ℝ E), gradient (fun ζ ↦ w (e.symm (Φ ζ))) ξ k =
        inner ℝ (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) p k x)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, E) w x) := fun w hw k ↦ by
    have hdiff_we : DifferentiableAt ℝ (w ∘ e.symm) (Φ ξ) :=
      mdifferentiableAt_iff_differentiableAt.1 <| (hw.mdifferentiable one_ne_zero x).comp (Φ ξ)
        (((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) p).mdifferentiableOn
          (by simp) (Φ ξ) hξ).mdifferentiableAt ((isOpen_extChartAt_target p).mem_nhds hξ))
    have hinner : gradient (fun ζ ↦ w (e.symm (Φ ζ))) ξ k =
        (fderiv ℝ (fun ζ ↦ w (e.symm (Φ ζ))) ξ) (EuclideanSpace.single k 1) := by
      have h1 : gradient (fun ζ ↦ w (e.symm (Φ ζ))) ξ k =
          ⟪gradient (fun ζ ↦ w (e.symm (Φ ζ))) ξ, EuclideanSpace.single k (1 : ℝ)⟫_ℝ := by
        rw [EuclideanSpace.inner_single_right]; simp
      rw [h1]; exact InnerProductSpace.toDual_symm_apply ..
    rw [hinner]
    change (fderiv ℝ ((w ∘ e.symm) ∘ Φ) ξ) (EuclideanSpace.single k 1) = _
    rw [fderiv_comp ξ hdiff_we Φ.differentiableAt, ContinuousLinearMap.comp_apply,
      Φ.hasFDerivAt.fderiv, ContinuousLinearEquiv.coe_coe, finBasisEquiv_single E k,
      ← e.right_inv hξ, ← Riemannian.Tensor.mvfderiv_chartLocalFrame (I := 𝓘(ℝ, E)) p hx
        (hw.mdifferentiable one_ne_zero x) k, real_inner_comm, TauCeti.Manifold.inner_mgradient]
  have hinner_uv : ⟪TauCeti.Manifold.mgradient 𝓘(ℝ, E) u x,
        TauCeti.Manifold.mgradient 𝓘(ℝ, E) v x⟫_ℝ =
      ∑ j, ∑ k, Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) p x j k *
        gradient (fun ζ ↦ u (e.symm (Φ ζ))) ξ j *
        gradient (fun ζ ↦ v (e.symm (Φ ζ))) ξ k := by
    conv_lhs => rw [← (Riemannian.Tensor.sum_inner_chartDualFrame_smul (I := 𝓘(ℝ, E)) p hx
      (TauCeti.Manifold.mgradient 𝓘(ℝ, E) u x)).2]
    simp only [sum_inner, real_inner_smul_left, Riemannian.Tensor.chartDualFrame_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcoord u hu j, hcoord v hv k]; ring
  rw [hinner_uv, TauCeti.PDE.matrixBilinearForm_apply]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, chartDivMatrix, x, Matrix.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hbase : x ∈ (FiberBundle.trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).baseSet :=
    extChartAt_symm_mem_baseSet p hξ
  have hjk : Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) p x j k =
      Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) p x k j := by
    have hpd := (Riemannian.Tensor.posDef_chartGramMatrix (I := 𝓘(ℝ, E)) p hbase).inv.isHermitian
    simpa [Riemannian.Tensor.chartInvGramMatrix_def] using
      (congr_fun (congr_fun hpd.eq j) k).symm
  rw [hjk]; ring

/-- **Chart-level interior smoothness bootstrap**: any `U : W1p volume Ω 2` on a ball
`Ω = ball ξ₀ R` (`closedBall ξ₀ R ⊆ Φ ⁻¹' e.target`) solving
`energyFormH1 (chartDivMatrix p) 0 0 U (ofTestFunctionₗ φ) =
∫ ξ in Ω, ρ(ξ) * (f(e⁻¹(Φ ξ)) - c * W1p.value U ξ) * φ ξ`
agrees almost everywhere on `Ω` with a `C^∞` function `g` on `Ω`. -/
private theorem exists_contDiffOn_of_chart_weak_eq (p : M) (c : ℝ)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    {ξ₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} {R : ℝ}
    (hRsub : closedBall ξ₀ R ⊆ finBasisEquiv E ⁻¹' (extChartAt 𝓘(ℝ, E) p).target)
    {U : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
      ⟨ball ξ₀ R, isOpen_ball⟩ 2}
    (hweak : ∀ φ : 𝓓(⟨ball ξ₀ R, isOpen_ball⟩, ℝ),
      TauCeti.PDE.energyFormH1 (chartDivMatrix p) 0 0 U
        (TauCeti.W1p.ofTestFunctionₗ volume ⟨ball ξ₀ R, isOpen_ball⟩ 2 φ) =
      ∫ ξ in ball ξ₀ R,
        TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) p
          ((extChartAt 𝓘(ℝ, E) p).symm (finBasisEquiv E ξ)) *
          (f ((extChartAt 𝓘(ℝ, E) p).symm (finBasisEquiv E ξ)) - c * TauCeti.W1p.value U ξ) *
          φ ξ) :
    ∃ g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ,
      ContDiffOn ℝ ∞ g (ball ξ₀ R) ∧
      (TauCeti.W1p.value U : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) =ᵐ[
        volume.restrict (ball ξ₀ R)] g := by
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := isManifold_top_add_one
  let d := Module.finrank ℝ E; let E' := EuclideanSpace ℝ (Fin d)
  let e := extChartAt 𝓘(ℝ, E) p; let Φ := finBasisEquiv E
  let Uopen : Set E' := Φ ⁻¹' e.target
  have hUopen : IsOpen Uopen := (isOpen_extChartAt_target p).preimage Φ.continuous
  let Ω : Opens E' := ⟨ball ξ₀ R, isOpen_ball⟩
  let a : E' → Matrix (Fin d) (Fin d) ℝ := chartDivMatrix p
  let ρ : E' → ℝ := fun ξ ↦ TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) p (e.symm (Φ ξ))
  let F0 : E' → ℝ := fun ξ ↦ ρ ξ * f (e.symm (Φ ξ)); let c0 : E' → ℝ := fun ξ ↦ -(c * ρ ξ)
  have hρ_cd : ContDiffOn ℝ ∞ ρ Uopen :=
    (contMDiffOn_iff_contDiffOn.mp
      ((TauCeti.contMDiffOn_chartVolumeDensity (I := 𝓘(ℝ, E)) (n := ∞) p).comp
        (contMDiffOn_extChartAt_symm p) fun _ hy ↦ extChartAt_symm_mem_baseSet p hy)).comp
      Φ.contDiff.contDiffOn (mapsTo_preimage _ _)
  have hF0_cd : ContDiffOn ℝ ∞ F0 Uopen := hρ_cd.mul
    ((contMDiffOn_iff_contDiffOn.mp (f.contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm p))).comp Φ.contDiff.contDiffOn (mapsTo_preimage _ _))
  have hc0_cd : ContDiffOn ℝ ∞ c0 Uopen := (contDiffOn_const.mul hρ_cd).neg
  obtain ⟨lam, Lam, hellip_cb⟩ :=
    uniformlyEllipticOn_chartDivMatrix p (isCompact_closedBall ξ₀ R) hRsub
  have hellip_Ω : TauCeti.PDE.UniformlyEllipticOn (Ω : Set E') a lam Lam :=
    hellip_cb.mono_set ball_subset_closedBall
  have hcoeff : MemLp (fun ξ : E' ↦ TauCeti.PDE.energyIntegrand (a ξ) 0 0) ⊤
      (volume.restrict (Ω : Set E')) := memLp_energyIntegrand_chartDivMatrix p hRsub
  have hrhs_mem : MemLp (fun ξ : E' ↦ F0 ξ + c0 ξ * TauCeti.W1p.value U ξ) 2
      (volume.restrict (Ω : Set E')) :=
    (ContinuousOn.memLp_restrict_of_subset_isCompact (hF0_cd.continuousOn.mono hRsub)
        (isCompact_closedBall ξ₀ R) isOpen_ball.measurableSet ball_subset_closedBall 2).add
      ((ContinuousOn.memLp_top_restrict_of_subset_isCompact (hc0_cd.continuousOn.mono hRsub)
          (isCompact_closedBall ξ₀ R) isOpen_ball.measurableSet ball_subset_closedBall).mul
        (Lp.memLp (TauCeti.W1p.value U)))
  let rhsLp : Lp ℝ 2 (volume.restrict (Ω : Set E')) := hrhs_mem.toLp
  have hweak0 : ∀ v : TauCeti.W1p0 (volume : Measure E') Ω 2,
      TauCeti.PDE.energyFormH1 a 0 0 U (v : TauCeti.W1p volume Ω 2) =
        ∫ ξ in (Ω : Set E'), rhsLp ξ * TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) ξ := by
    change ∀ v : TauCeti.W1p0 (volume : Measure E') Ω 2,
      TauCeti.PDE.energyFormH1 a (fun _ ↦ 0) (fun _ ↦ 0) U (v : TauCeti.W1p volume Ω 2) =
        ∫ ξ in (Ω : Set E'), rhsLp ξ * TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) ξ
    rw [TauCeti.PDE.forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff rhsLp U]
    intro φ
    change TauCeti.PDE.energyFormH1 a 0 0 U (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) = _
    rw [hweak φ]
    refine integral_congr_ae ?_
    filter_upwards [hrhs_mem.coeFn_toLp] with ξ hξ; rw [hξ]; dsimp only [F0, c0]; ring
  have hboot : ∀ k : ℕ, ∀ r : ℝ, 0 < r → r < R →
      ∃ Wk : TauCeti.Wkp (volume : Measure E') ⟨ball ξ₀ r, isOpen_ball⟩ 2 k,
        (TauCeti.Wkp.value k Wk : E' → ℝ) =ᵐ[volume.restrict (ball ξ₀ r)]
          TauCeti.W1p.value U := by
    intro k; induction k with
    | zero =>
      intro r _ hrR
      have hVΩ : (⟨ball ξ₀ r, isOpen_ball⟩ : Opens E') ≤ Ω := ball_subset_ball hrR.le
      refine ⟨TauCeti.W1p.value (TauCeti.W1p.restrictL hVΩ U), ?_⟩
      rw [TauCeti.Wkp.value_zero]; exact TauCeti.W1p.value_restrictL_ae hVΩ U
    | succ k ih =>
      intro r hr hrR
      set rm : ℝ := (r + R) / 2 with hrm_def
      have hrm_gt : r < rm := by linarith only [hrm_def, hrR]
      have hrm_lt : rm < R := by linarith only [hrm_def, hrR]
      let W : Opens E' := ⟨ball ξ₀ rm, isOpen_ball⟩; let V : Opens E' := ⟨ball ξ₀ r, isOpen_ball⟩
      have hWΩ : W ≤ Ω := ball_subset_ball hrm_lt.le
      have hVW : V ≤ W := ball_subset_ball hrm_gt.le
      have hWcl_cb : closure (W : Set E') ⊆ closedBall ξ₀ R :=
        closure_ball_subset_closedBall.trans (closedBall_subset_closedBall hrm_lt.le)
      have hWcl_comp : IsCompact (closure (W : Set E')) :=
        (isCompact_closedBall ξ₀ R).of_isClosed_subset isClosed_closure hWcl_cb
      have hWcl_U : closure (W : Set E') ⊆ Uopen := hWcl_cb.trans hRsub
      have hVcl_comp : IsCompact (closure (V : Set E')) :=
        (isCompact_closedBall ξ₀ r).of_isClosed_subset isClosed_closure
          closure_ball_subset_closedBall
      have hVcl_W : closure (V : Set E') ⊆ (W : Set E') :=
        closure_ball_subset_closedBall.trans (closedBall_subset_ball hrm_gt)
      obtain ⟨Uk, hUk⟩ := ih rm (hr.trans hrm_gt) hrm_lt
      obtain ⟨Fk0, hFk0⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
        (mu := volume) (Omega := W) (p := 2) k hUopen
        (hF0_cd.of_le (WithTop.coe_le_coe.2 le_top)) (isCompact_closedBall ξ₀ rm)
        ball_subset_closedBall ((closedBall_subset_closedBall hrm_lt.le).trans hRsub)
      let Fk : TauCeti.Wkp (volume : Measure E') W 2 k :=
        Fk0 + TauCeti.Wkp.contDiffOnSMulL hUopen.uniqueDiffOn hWcl_comp hWcl_U k hc0_cd Uk
      have hFk_ae : (TauCeti.Wkp.value k Fk : E' → ℝ) =ᵐ[volume.restrict (W : Set E')]
          (rhsLp : E' → ℝ) := by
        rw [TauCeti.Wkp.value_add]
        filter_upwards [Lp.coeFn_add (TauCeti.Wkp.value k Fk0) _, hFk0,
          TauCeti.Wkp.value_contDiffOnSMulL_ae hUopen.uniqueDiffOn hWcl_comp hWcl_U k hc0_cd Uk,
          hUk, ae_restrict_of_ae_restrict_of_subset hWΩ hrhs_mem.coeFn_toLp]
          with ξ hadd hF0e hc0e hUe hrhs
        rw [hadd, Pi.add_apply, hF0e, hc0e, hUe, hrhs]
      have huW : ∀ v : TauCeti.W1p0 (volume : Measure E') W 2,
          TauCeti.PDE.energyFormH1 a 0 0 (TauCeti.W1p.restrictL hWΩ U)
            (v : TauCeti.W1p volume W 2) =
          ∫ ξ in (W : Set E'),
            TauCeti.Wkp.value k Fk ξ * TauCeti.W1p.value (v : TauCeti.W1p volume W 2) ξ := by
        intro v
        rw [TauCeti.PDE.energyFormH1_restrictL_eq_setIntegral hWΩ hweak0 v]
        refine integral_congr_ae ?_; filter_upwards [hFk_ae] with ξ hξ; rw [hξ]
      have haW := hellip_Ω.mono_set (SetLike.coe_subset_coe.2 hWΩ)
      obtain ⟨U2, hU2⟩ := haW.exists_value_eq_value_restrictL_of_contDiffOn
        (fun i j ↦ (contDiffOn_chartDivMatrix_entry p i j).mono
          (((SetLike.coe_subset_coe.2 hWΩ).trans ball_subset_closedBall).trans hRsub))
        contDiffOn_const contDiffOn_const k huW hVcl_comp hVcl_W
      refine ⟨TauCeti.Wkp.lowerOrder (k + 1) U2, ?_⟩
      rw [← TauCeti.Wkp.value_succ, hU2]
      exact (TauCeti.W1p.value_restrictL_ae _ _).trans
        (ae_restrict_of_ae_restrict_of_subset hVW (TauCeti.W1p.value_restrictL_ae hWΩ U))
  refine TauCeti.exists_contDiffOn_ae_eq_of_locally fun ξ hξ ↦ ?_
  have hdξ : dist ξ ξ₀ < R := mem_ball.1 hξ
  set r : ℝ := (dist ξ ξ₀ + R) / 2 with hr_def
  have hr_gt : dist ξ ξ₀ < r := by linarith only [hr_def, hdξ]
  have hr_lt : r < R := by linarith only [hr_def, hdξ]
  obtain ⟨g, hg_cd, hg_ae⟩ := TauCeti.exists_contDiffOn_ae_eq_of_forall_wkp
    (hboot · r (lt_of_le_of_lt dist_nonneg hr_gt) hr_lt)
  exact ⟨ball ξ₀ r, isOpen_ball.mem_nhds (mem_ball.2 hr_gt), g, hg_cd, hg_ae⟩

section WithContRiem

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

omit [T2Space M] in
/-- Change-of-variables formula on a chart domain `e.source ∩ e ⁻¹' (Φ '' Ω)`: integrating a
continuous function `F` against `riemannianVolume` equals integrating `ρ · (F ∘ e⁻¹ ∘ Φ)` over
`Ω` against Lebesgue measure. -/
private theorem setIntegral_chart_mul_rho (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hΩt : MapsTo (finBasisEquiv E) (Ω : Set _) (extChartAt 𝓘(ℝ, E) p).target)
    {F : M → ℝ}
    (hF : ContinuousOn F ((extChartAt 𝓘(ℝ, E) p).source ∩
      (extChartAt 𝓘(ℝ, E) p) ⁻¹' (finBasisEquiv E '' (Ω : Set _)))) :
    ∫ x in (extChartAt 𝓘(ℝ, E) p).source ∩
        (extChartAt 𝓘(ℝ, E) p) ⁻¹' (finBasisEquiv E '' (Ω : Set _)),
      F x ∂riemannianVolume 𝓘(ℝ, E) M =
    ∫ ξ in (Ω : Set _),
      TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) p
        ((extChartAt 𝓘(ℝ, E) p).symm (finBasisEquiv E ξ)) *
        F ((extChartAt 𝓘(ℝ, E) p).symm (finBasisEquiv E ξ)) := by
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := isManifold_top_add_one
  let _ : MeasurableSpace E := borel E; have _ : BorelSpace E := ⟨rfl⟩
  let e := extChartAt 𝓘(ℝ, E) p; let Φ := finBasisEquiv E
  let U : Set E := Φ '' (Ω : Set _)
  have hU_open : IsOpen U := Φ.isOpenMap _ Ω.isOpen
  have hU_sub : U ⊆ e.target := by rintro y ⟨ξ, hξ, rfl⟩; exact hΩt hξ
  let S : Set M := e.source ∩ e ⁻¹' U
  have hS_sub : S ⊆ (chartAt E p).source := by
    rw [← extChartAt_source (I := 𝓘(ℝ, E))]; exact inter_subset_left
  rw [TauCeti.setIntegral_riemannianVolume_of_subset (I := 𝓘(ℝ, E)) hS_sub
    (isOpen_chartPreimage p).measurableSet F]
  have heS : e '' S = U := by
    ext y; refine ⟨by rintro ⟨x, ⟨_, hxe⟩, rfl⟩; exact hxe, fun hy ↦ ?_⟩
    refine ⟨e.symm y, ⟨e.map_target (hU_sub hy), ?_⟩, e.right_inv (hU_sub hy)⟩
    change e (e.symm y) ∈ U; rwa [e.right_inv (hU_sub hy)]
  rw [heS, ← map_volume_eq_finBasis_addHaar E]
  have hG_meas : AEStronglyMeasurable
      (fun y : E ↦ TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) p (e.symm y) • F (e.symm y))
      ((Measure.map Φ volume).restrict U) := by
    have hρy : ContinuousOn (fun y ↦ TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) p (e.symm y)) U :=
      (TauCeti.contMDiffOn_chartVolumeDensity (I := 𝓘(ℝ, E)) (n := ∞) p).continuousOn.comp
        ((continuousOn_extChartAt_symm p).mono hU_sub) fun _ hy ↦
          extChartAt_symm_mem_baseSet p (hU_sub hy)
    have hFy : ContinuousOn (fun y ↦ F (e.symm y)) U :=
      hF.comp ((continuousOn_extChartAt_symm p).mono hU_sub) fun y hy ↦
        ⟨e.map_target (hU_sub hy), by change e (e.symm y) ∈ U; rwa [e.right_inv (hU_sub hy)]⟩
    exact (hρy.mul hFy).aestronglyMeasurable hU_open.measurableSet
  rw [Measure.restrict_map Φ.continuous.measurable hU_open.measurableSet] at hG_meas
  rw [Measure.restrict_map Φ.continuous.measurable hU_open.measurableSet,
    integral_map Φ.continuous.measurable.aemeasurable hG_meas, Φ.injective.preimage_image]; rfl

omit [T2Space M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Null-set equivalence between `riemannianVolume` on a chart open `S` and Lebesgue measure on
`Ω`. -/
private theorem ae_chart_iff_ae_riemannianVolume (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hΩt : MapsTo (finBasisEquiv E) (Ω : Set _) (extChartAt 𝓘(ℝ, E) p).target)
    {P : M → Prop} :
    (∀ᵐ ξ ∂volume.restrict (Ω : Set _),
        P ((extChartAt 𝓘(ℝ, E) p).symm (finBasisEquiv E ξ))) ↔
      ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).restrict
        ((extChartAt 𝓘(ℝ, E) p).source ∩
          (extChartAt 𝓘(ℝ, E) p) ⁻¹' (finBasisEquiv E '' (Ω : Set _))), P x := by
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  let _ : MeasurableSpace E := borel E; have _ : BorelSpace E := ⟨rfl⟩
  let e := extChartAt 𝓘(ℝ, E) p; let Φ := finBasisEquiv E
  let S : Set M := e.source ∩ e ⁻¹' (Φ '' (Ω : Set _))
  let N_M : Set M := { x ∈ S | ¬ P x }
  let N_E : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    { ξ ∈ (Ω : Set _) | ¬ P (e.symm (Φ ξ)) }
  have hN_sub : N_M ⊆ e.source := fun _ h ↦ h.1.1
  have him : Φ ⁻¹' (e '' N_M) = N_E := by
    ext ξ; constructor
    · rintro ⟨x, ⟨⟨hxsrc, ⟨ζ, hζΩ, hζeq⟩⟩, hnp⟩, hxeq⟩
      have hξζ : ξ = ζ := Φ.injective (by rw [← hxeq, hζeq]); subst hξζ
      exact ⟨hζΩ, (show e.symm (Φ ξ) = x by rw [hζeq, e.left_inv hxsrc]).symm ▸ hnp⟩
    · rintro ⟨hξΩ, hnp⟩
      refine ⟨e.symm (Φ ξ), ⟨⟨e.map_target (hΩt hξΩ), ?_⟩, hnp⟩, e.right_inv (hΩt hξΩ)⟩
      change e (e.symm (Φ ξ)) ∈ Φ '' (Ω : Set _)
      rw [e.right_inv (hΩt hξΩ)]; exact ⟨ξ, hξΩ, rfl⟩
  have hvol_iff : volume N_E = 0 ↔ (Measure.map Φ volume) (e '' N_M) = 0 := ⟨fun h0 ↦ by
    have hmeas_im : MeasurableSet (Φ '' toMeasurable volume (Φ ⁻¹' (e '' N_M))) :=
      Φ.toHomeomorph.toMeasurableEquiv.measurableSet_image.2 (measurableSet_toMeasurable _ _)
    have hsub : e '' N_M ⊆ Φ '' toMeasurable volume (Φ ⁻¹' (e '' N_M)) := fun y hy ↦
      ⟨Φ.symm y, subset_toMeasurable _ _ (by simpa [Φ.apply_symm_apply] using hy),
        Φ.apply_symm_apply y⟩
    refine measure_mono_null hsub ?_
    rw [Measure.map_apply Φ.continuous.measurable hmeas_im, Φ.injective.preimage_image,
      measure_toMeasurable, him]; exact h0, fun h0 ↦ by
    have hsub : N_E ⊆ Φ ⁻¹' toMeasurable (Measure.map Φ volume) (e '' N_M) := by
      rw [← him]; exact preimage_mono (subset_toMeasurable _ _)
    refine measure_mono_null hsub ?_
    rw [← Measure.map_apply Φ.continuous.measurable (measurableSet_toMeasurable _ _),
      measure_toMeasurable]; exact h0⟩
  rw [ae_restrict_iff' Ω.isOpen.measurableSet,
    ae_restrict_iff' (isOpen_chartPreimage p).measurableSet, ae_iff, ae_iff]
  have h1 : { ξ | ¬ (ξ ∈ (Ω : Set _) → P (e.symm (Φ ξ))) } = N_E := by ext ξ; simp [N_E]
  have h2 : { x | ¬ (x ∈ S → P x) } = N_M := by ext x; simp [N_M]
  rw [h1, h2, TauCeti.riemannianVolume_eq_zero_iff_image_of_subset (I := 𝓘(ℝ, E))
    hN_sub (Module.finBasis ℝ E).addHaar, ← map_volume_eq_finBasis_addHaar E]; exact hvol_iff

omit [T2Space M] in
/-- Pairing a `W^{1,2}` chart representative `U` of a `C¹` function `u` against a transplanted
test function `ψM` equals the divergence-form energy `energyFormH1 (chartDivMatrix p) 0 0 U φ`. -/
private theorem energyFormH1_chartDivMatrix_eq_integral_mgradient (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hΩt : MapsTo (finBasisEquiv E) (Ω : Set _) (extChartAt 𝓘(ℝ, E) p).target)
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 u)
    {U : TauCeti.W1p (volume : Measure _) Ω 2}
    (hUg : (TauCeti.W1p.gradient U : _ → _) =ᵐ[volume.restrict (Ω : Set _)]
      gradient (fun ζ ↦ u ((extChartAt 𝓘(ℝ, E) p).symm (finBasisEquiv E ζ))))
    (φ : 𝓓(Ω, ℝ)) {ψM : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hψ_grad0 : ∀ x ∉ (extChartAt 𝓘(ℝ, E) p).source ∩
        (extChartAt 𝓘(ℝ, E) p) ⁻¹' (finBasisEquiv E '' (Ω : Set _)),
        mvfderiv 𝓘(ℝ, E) ψM x = 0)
    (hψ_eq : ∀ ξ ∈ (Ω : Set _),
        ψM ((extChartAt 𝓘(ℝ, E) p).symm (finBasisEquiv E ξ)) = φ ξ) :
    TauCeti.PDE.energyFormH1 (chartDivMatrix p) 0 0 U
        (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x, ⟪TauCeti.Manifold.mgradient 𝓘(ℝ, E) u x,
        TauCeti.Manifold.mgradient 𝓘(ℝ, E) ψM x⟫_ℝ ∂riemannianVolume 𝓘(ℝ, E) M := by
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        rw [TauCeti.Manifold.mgradient_eq_zero_iff.2 (hψ_grad0 x hx), inner_zero_right]),
    setIntegral_chart_mul_rho p hΩt
      (TauCeti.Manifold.continuous_inner_mgradient hu (ψM.contMDiff.of_le (by simp))).continuousOn,
    TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hUg,
    TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with ξ hξΩ hgu hφg
  rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hφg, hgu,
    inner_mgradient_comp_symm p hu (ψM.contMDiff.of_le (by simp)) (hΩt hξΩ)]
  have hψ_ev : (fun ζ ↦ ψM ((extChartAt 𝓘(ℝ, E) p).symm (finBasisEquiv E ζ))) =ᶠ[𝓝 ξ]
      (φ : _ → ℝ) :=
    Filter.eventually_of_mem (Ω.isOpen.mem_nhds hξΩ) fun ζ hζ ↦ hψ_eq ζ hζ
  rw [hψ_ev.gradient_eq]

omit [T2Space M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- A continuous function on a compact Riemannian manifold whose square integrates to `0` vanishes
everywhere. -/
private theorem eq_zero_of_integral_sq_eq_zero {f : M → ℝ} (hf : Continuous f)
    (h0 : ∫ x, f x ^ 2 ∂riemannianVolume 𝓘(ℝ, E) M = 0) (x : M) : f x = 0 := by
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  have hae : (fun y : M ↦ f y ^ 2) =ᵐ[riemannianVolume 𝓘(ℝ, E) M] (fun _ ↦ (0 : ℝ)) :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (hf.pow 2).integrable_of_compactSpace).1 h0
  exact sq_eq_zero_iff.1 (Measure.eqOn_open_of_ae_eq (by rwa [Measure.restrict_univ])
    isOpen_univ (hf.pow 2).continuousOn continuousOn_const (mem_univ x))

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The `H¹` inner product space core on `PreSchrodinger E M a c` corresponding to
`-a Δ_g + c` (`0 < a`, `0 < c`). -/
@[instance_reducible]
private def preSchrodingerCore (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    InnerProductSpace.Core ℝ (PreSchrodinger E M a c) := by
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  let μ := riemannianVolume 𝓘(ℝ, E) M
  have hcont_g : ∀ u v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      Continuous (fun x ↦ ⟪TauCeti.Manifold.mgradient 𝓘(ℝ, E) u x,
        TauCeti.Manifold.mgradient 𝓘(ℝ, E) v x⟫_ℝ) := fun u v ↦
    TauCeti.Manifold.continuous_inner_mgradient
      (u.contMDiff.of_le (by simp)) (v.contMDiff.of_le (by simp))
  have hnonneg : ∀ u : PreSchrodinger E M a c,
      (0 ≤ ∫ x, u.toSmooth x * u.toSmooth x ∂μ) ∧
      (0 ≤ ∫ x, ⟪TauCeti.Manifold.mgradient 𝓘(ℝ, E) u.toSmooth x,
        TauCeti.Manifold.mgradient 𝓘(ℝ, E) u.toSmooth x⟫_ℝ ∂μ) := fun _ ↦
    ⟨integral_nonneg fun _ ↦ mul_self_nonneg _, integral_nonneg fun _ ↦ real_inner_self_nonneg⟩
  refine
    { inner u v := c * ∫ x, u.toSmooth x * v.toSmooth x ∂μ +
        a * ∫ x, ⟪TauCeti.Manifold.mgradient 𝓘(ℝ, E) u.toSmooth x,
          TauCeti.Manifold.mgradient 𝓘(ℝ, E) v.toSmooth x⟫_ℝ ∂μ
      conj_inner_symm u v := by
        simp only [conj_trivial]; congr 1
        · congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
        · congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ real_inner_comm _ _)
      re_inner_nonneg u := by
        simp only [RCLike.re_to_real]
        exact add_nonneg (mul_nonneg hc.le (hnonneg u).1) (mul_nonneg ha.le (hnonneg u).2)
      add_left u v w := by
        have hval : ∫ x, (u + v).toSmooth x * w.toSmooth x ∂μ =
            ∫ x, u.toSmooth x * w.toSmooth x ∂μ + ∫ x, v.toSmooth x * w.toSmooth x ∂μ := by
          rw [← integral_add (f := fun x ↦ u.toSmooth x * w.toSmooth x)
            (g := fun x ↦ v.toSmooth x * w.toSmooth x)
            ((map_continuous u.toSmooth).mul (map_continuous w.toSmooth)).integrable_of_compactSpace
            ((map_continuous v.toSmooth).mul
              (map_continuous w.toSmooth)).integrable_of_compactSpace]
          exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ add_mul _ _ _)
        have hgrad : ∫ x, ⟪TauCeti.Manifold.mgradient 𝓘(ℝ, E) (u + v).toSmooth x,
              TauCeti.Manifold.mgradient 𝓘(ℝ, E) w.toSmooth x⟫_ℝ ∂μ =
            ∫ x, ⟪TauCeti.Manifold.mgradient 𝓘(ℝ, E) u.toSmooth x,
              TauCeti.Manifold.mgradient 𝓘(ℝ, E) w.toSmooth x⟫_ℝ ∂μ +
            ∫ x, ⟪TauCeti.Manifold.mgradient 𝓘(ℝ, E) v.toSmooth x,
              TauCeti.Manifold.mgradient 𝓘(ℝ, E) w.toSmooth x⟫_ℝ ∂μ := by
          rw [← integral_add (hcont_g u.toSmooth w.toSmooth).integrable_of_compactSpace
            (hcont_g v.toSmooth w.toSmooth).integrable_of_compactSpace]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          have hmg := congr_fun (TauCeti.Manifold.mgradient_add (I := 𝓘(ℝ, E))
            (u.toSmooth.contMDiff.mdifferentiable (by simp))
            (v.toSmooth.contMDiff.mdifferentiable (by simp))) x
          change ⟪TauCeti.Manifold.mgradient 𝓘(ℝ, E) (⇑u.toSmooth + ⇑v.toSmooth) x, _⟫_ℝ = _
          rw [hmg, Pi.add_apply, inner_add_left]
        rw [hval, hgrad]; ring
      smul_left u v r := by
        simp only [conj_trivial]
        have hval : ∫ x, (r • u).toSmooth x * v.toSmooth x ∂μ =
            r * ∫ x, u.toSmooth x * v.toSmooth x ∂μ := by
          rw [← integral_const_mul]
          exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
            change (r * u.toSmooth x) * v.toSmooth x = r * (u.toSmooth x * v.toSmooth x); ring)
        have hgrad : ∫ x, ⟪TauCeti.Manifold.mgradient 𝓘(ℝ, E) (r • u).toSmooth x,
              TauCeti.Manifold.mgradient 𝓘(ℝ, E) v.toSmooth x⟫_ℝ ∂μ =
            r * ∫ x, ⟪TauCeti.Manifold.mgradient 𝓘(ℝ, E) u.toSmooth x,
              TauCeti.Manifold.mgradient 𝓘(ℝ, E) v.toSmooth x⟫_ℝ ∂μ := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          change ⟪TauCeti.Manifold.mgradient 𝓘(ℝ, E) (r • ⇑u.toSmooth) x, _⟫_ℝ = _
          rw [TauCeti.Manifold.mgradient_smul r, Pi.smul_apply, real_inner_smul_left]
        rw [hval, hgrad]; ring
      definite u hu := by
        have hga : 0 ≤ a * ∫ x, ⟪TauCeti.Manifold.mgradient 𝓘(ℝ, E) u.toSmooth x,
            TauCeti.Manifold.mgradient 𝓘(ℝ, E) u.toSmooth x⟫_ℝ ∂μ :=
          mul_nonneg ha.le (hnonneg u).2
        have hc_le : c * ∫ x, u.toSmooth x * u.toSmooth x ∂μ ≤ 0 := by
          change c * _ + a * _ = 0 at hu
          linarith only [hu, hga]
        have hsq : ∫ x, u.toSmooth x ^ 2 ∂μ = 0 := by
          have hmul : ∫ x, u.toSmooth x * u.toSmooth x ∂μ ≤ 0 :=
            nonpos_of_mul_nonpos_right hc_le hc
          simpa only [sq] using le_antisymm hmul (hnonneg u).1
        change u.toSmooth = (0 : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
        ext x; exact eq_zero_of_integral_sq_eq_zero (map_continuous u.toSmooth) hsq x }

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
private instance instNormedAddCommGroupPreSchrodinger
    {a c : ℝ} [ha : Fact (0 < a)] [hc : Fact (0 < c)] :
    NormedAddCommGroup (PreSchrodinger E M a c) :=
  (preSchrodingerCore (E := E) (M := M) a c ha.out hc.out).toNormedAddCommGroup

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
private instance instInnerProductSpacePreSchrodinger
    {a c : ℝ} [ha : Fact (0 < a)] [hc : Fact (0 < c)] :
    InnerProductSpace ℝ (PreSchrodinger E M a c) :=
  InnerProductSpace.ofCore (preSchrodingerCore (E := E) (M := M) a c ha.out hc.out).toCore

/-- Chart-level extraction of a smooth local representative for the `H¹` Riesz solution `w` of
`-a Δ_g u + c u = f` (`0 < a`, `0 < c`) on a compact Riemannian manifold. -/
private theorem exists_chart_smooth_rep_of_riesz
    {a c : ℝ} [ha : Fact (0 < a)] [hc : Fact (0 < c)]
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (w : UniformSpace.Completion (PreSchrodinger E M a c))
    (toLp : UniformSpace.Completion (PreSchrodinger E M a c) →L[ℝ]
      Lp ℝ 2 (riemannianVolume 𝓘(ℝ, E) M))
    (htoLp : ∀ u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      (toLp (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ)
        (PreSchrodinger.ofSmooth (a := a) (c := c) u)) : M → ℝ) =ᵐ[
          riemannianVolume 𝓘(ℝ, E) M] u)
    (hw : ∀ φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      ⟪w, UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ)
          (PreSchrodinger.ofSmooth (a := a) (c := c) φ)⟫_ℝ =
        ∫ x, f x * φ x ∂riemannianVolume 𝓘(ℝ, E) M)
    (p : M)
    {ξ₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} {R : ℝ} (hR : 0 < R)
    (hRsub : closedBall ξ₀ R ⊆ finBasisEquiv E ⁻¹' (extChartAt 𝓘(ℝ, E) p).target) :
    ∃ g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ,
      ContDiffOn ℝ ∞ g (ball ξ₀ R) ∧
      (fun ξ ↦ (toLp w : M → ℝ) ((extChartAt 𝓘(ℝ, E) p).symm (finBasisEquiv E ξ))) =ᵐ[
        volume.restrict (ball ξ₀ R)] g := by
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := isManifold_top_add_one
  let μ := riemannianVolume 𝓘(ℝ, E) M
  let H1 := UniformSpace.Completion (PreSchrodinger E M a c)
  let ι : PreSchrodinger E M a c →ₗᵢ[ℝ] H1 := UniformSpace.Completion.toComplₗᵢ
  let d := Module.finrank ℝ E; let E' := EuclideanSpace ℝ (Fin d)
  let e := extChartAt 𝓘(ℝ, E) p; let Φ := finBasisEquiv E
  let Ω : Opens E' := ⟨ball ξ₀ R, isOpen_ball⟩
  let ρ : E' → ℝ := fun ξ ↦ TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) p (e.symm (Φ ξ))
  have hΩt : MapsTo Φ (Ω : Set E') e.target := fun _ hξ ↦ hRsub (ball_subset_closedBall hξ)
  have hρ_cd : ContinuousOn ρ (closedBall ξ₀ R) :=
    (TauCeti.contMDiffOn_chartVolumeDensity (I := 𝓘(ℝ, E)) (n := ∞) p).continuousOn.comp
      ((continuousOn_extChartAt_symm p).comp Φ.continuous.continuousOn hRsub) fun _ hξ ↦
        extChartAt_symm_mem_baseSet p (hRsub hξ)
  obtain ⟨ξm, hξm, hρmin⟩ := (isCompact_closedBall ξ₀ R).exists_isMinOn
    ⟨ξ₀, mem_closedBall_self hR.le⟩ hρ_cd
  let ρ0 : ℝ := ρ ξm
  have hρ0_pos : 0 < ρ0 :=
    TauCeti.chartVolumeDensity_pos (I := 𝓘(ℝ, E)) p (extChartAt_symm_mem_baseSet p (hRsub hξm))
  obtain ⟨lam, _, hEll⟩ :=
    uniformlyEllipticOn_chartDivMatrix p (isCompact_closedBall ξ₀ R) hRsub
  rcases (TauCeti.PDE.uniformlyEllipticOn_iff ..).1 hEll with ⟨hlam, _, hlam_le⟩
  have hmkW1p : ∀ v : PreSchrodinger E M a c,
      ∃ V : TauCeti.W1p (volume : Measure E') Ω 2,
        (TauCeti.W1p.value V : E' → ℝ) =ᵐ[volume.restrict (Ω : Set E')]
          (fun ξ ↦ v.toSmooth (e.symm (Φ ξ))) ∧
        (TauCeti.W1p.gradient V : E' → E') =ᵐ[volume.restrict (Ω : Set E')]
          gradient (fun ξ ↦ v.toSmooth (e.symm (Φ ξ))) := fun v ↦
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      ((isOpen_extChartAt_target p).preimage Φ.continuous)
      ((contMDiffOn_iff_contDiffOn.mp ((v.toSmooth.contMDiff.of_le (by simp)).comp_contMDiffOn
        ((contMDiffOn_extChartAt_symm p).of_le (WithTop.coe_le_coe.2 le_top)))).comp
        Φ.contDiff.contDiffOn (mapsTo_preimage _ _))
      (isCompact_closedBall ξ₀ R) ball_subset_closedBall hRsub
  choose mkV hmkVv hmkVg using hmkW1p
  let C : ℝ := Real.sqrt (max (c⁻¹ * ρ0⁻¹) (a⁻¹ * lam⁻¹))
  have hnorm_pre : ∀ v : PreSchrodinger E M a c, ‖mkV v‖ ≤ C * ‖v‖ := fun v ↦ by
    let vf : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := v.toSmooth
    have hval_sq : ‖TauCeti.W1p.value (mkV v)‖ ^ 2 ≤ ρ0⁻¹ * ∫ x, vf x ^ 2 ∂μ := by
      rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq (mkV v)]
      have h1 : ∫ ξ in (Ω : Set E'), (TauCeti.W1p.value (mkV v) ξ) ^ 2 =
          ∫ ξ in (Ω : Set E'), (vf (e.symm (Φ ξ))) ^ 2 := by
        refine integral_congr_ae ?_; filter_upwards [hmkVv v] with ξ hξ; rw [hξ]
      have hvc : ContinuousOn (fun ξ : E' ↦ (vf (e.symm (Φ ξ))) ^ 2) (closedBall ξ₀ R) :=
        ((map_continuous vf).pow 2).comp_continuousOn
          ((continuousOn_extChartAt_symm p).comp Φ.continuous.continuousOn hRsub)
      have h2 : ρ0 * ∫ ξ in (Ω : Set E'), (vf (e.symm (Φ ξ))) ^ 2 ≤
          ∫ ξ in (Ω : Set E'), ρ ξ * (vf (e.symm (Φ ξ))) ^ 2 := by
        rw [← integral_const_mul]
        refine integral_mono_ae
          (((hvc.integrableOn_compact (isCompact_closedBall ξ₀ R)).mono_set
            ball_subset_closedBall).const_mul ρ0)
          (((hρ_cd.mul hvc).integrableOn_compact (isCompact_closedBall ξ₀ R)).mono_set
            ball_subset_closedBall) ?_
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with ξ hξ
        exact mul_le_mul_of_nonneg_right (hρmin (ball_subset_closedBall hξ)) (sq_nonneg _)
      have h3 : ∫ ξ in (Ω : Set E'), ρ ξ * (vf (e.symm (Φ ξ))) ^ 2 ≤ ∫ x, vf x ^ 2 ∂μ := by
        rw [← setIntegral_chart_mul_rho p hΩt (F := fun x ↦ vf x ^ 2)
          ((map_continuous vf).pow 2).continuousOn]
        exact setIntegral_le_integral ((map_continuous vf).pow 2).integrable_of_compactSpace
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      rw [h1, inv_mul_eq_div, le_div_iff₀' hρ0_pos]; linarith
    have hgrad_sq : ‖TauCeti.W1p.gradient (mkV v)‖ ^ 2 ≤
        lam⁻¹ * ∫ x, ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E) vf x‖ ^ 2 ∂μ := by
      rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (mkV v)]
      have h1 : ∫ ξ in (Ω : Set E'), ‖TauCeti.W1p.gradient (mkV v) ξ‖ ^ 2 =
          ∫ ξ in (Ω : Set E'), ‖gradient (fun ζ ↦ vf (e.symm (Φ ζ))) ξ‖ ^ 2 := by
        refine integral_congr_ae ?_; filter_upwards [hmkVg v] with ξ hξ; rw [hξ]
      have hcont_g : ContinuousOn
          (fun ξ : E' ↦ ‖gradient (fun ζ ↦ vf (e.symm (Φ ζ))) ξ‖ ^ 2) (closedBall ξ₀ R) := by
        have hcd : ContDiffOn ℝ 2 (fun ζ : E' ↦ vf (e.symm (Φ ζ))) (Φ ⁻¹' e.target) :=
          (contMDiffOn_iff_contDiffOn.mp ((vf.contMDiff.of_le (by simp)).comp_contMDiffOn
            ((contMDiffOn_extChartAt_symm p).of_le (WithTop.coe_le_coe.2 le_top)))).comp
            Φ.contDiff.contDiffOn (mapsTo_preimage _ _)
        have hcf := hcd.continuousOn_fderiv_of_isOpen
          ((isOpen_extChartAt_target p).preimage Φ.continuous) (by simp)
        have hcg : ContinuousOn (gradient (fun ζ ↦ vf (e.symm (Φ ζ)))) (Φ ⁻¹' e.target) := by
          have heq : gradient (fun ζ ↦ vf (e.symm (Φ ζ))) =
              fun ζ ↦ (InnerProductSpace.toDual ℝ E').symm
                (fderiv ℝ (fun ζ ↦ vf (e.symm (Φ ζ))) ζ) := rfl
          rw [heq]; exact (InnerProductSpace.toDual ℝ E').symm.continuous.comp_continuousOn hcf
        exact (hcg.norm.pow 2).mono hRsub
      have hm : Continuous (fun x : M ↦ ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E) vf x‖ ^ 2) :=
        TauCeti.Manifold.continuous_norm_sq_mgradient (vf.contMDiff.of_le (by simp))
      have hcont_m : ContinuousOn
          (fun ξ : E' ↦ ρ ξ * ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E) vf (e.symm (Φ ξ))‖ ^ 2)
          (closedBall ξ₀ R) :=
        hρ_cd.mul (hm.comp_continuousOn ((continuousOn_extChartAt_symm p).comp
          Φ.continuous.continuousOn hRsub))
      have h2 : lam * ∫ ξ in (Ω : Set E'), ‖gradient (fun ζ ↦ vf (e.symm (Φ ζ))) ξ‖ ^ 2 ≤
          ∫ ξ in (Ω : Set E'),
            ρ ξ * ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E) vf (e.symm (Φ ξ))‖ ^ 2 := by
        rw [← integral_const_mul]
        refine integral_mono_ae
          (((hcont_g.integrableOn_compact (isCompact_closedBall ξ₀ R)).mono_set
            ball_subset_closedBall).const_mul lam)
          ((hcont_m.integrableOn_compact (isCompact_closedBall ξ₀ R)).mono_set
            ball_subset_closedBall) ?_
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with ξ hξ
        set gξ : E' := gradient (fun ζ ↦ vf (e.symm (Φ ζ))) ξ
        have hq := (hlam_le (ball_subset_closedBall hξ)).1 gξ
        have hin := inner_mgradient_comp_symm p (vf.contMDiff.of_le (by simp))
          (vf.contMDiff.of_le (by simp)) (hΩt hξ)
        rw [real_inner_self_eq_norm_sq, TauCeti.PDE.matrixBilinearForm_apply] at hin
        have hqf : (chartDivMatrix p ξ).toQuadraticForm' (WithLp.ofLp gξ) =
            WithLp.ofLp gξ ⬝ᵥ (chartDivMatrix p ξ *ᵥ WithLp.ofLp gξ) :=
          Matrix.toLinearMap₂'_apply' (chartDivMatrix p ξ) (WithLp.ofLp gξ) (WithLp.ofLp gξ)
        rw [hqf] at hq; linarith
      have h3 : ∫ ξ in (Ω : Set E'),
          ρ ξ * ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E) vf (e.symm (Φ ξ))‖ ^ 2 ≤
          ∫ x, ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E) vf x‖ ^ 2 ∂μ := by
        rw [← setIntegral_chart_mul_rho p hΩt hm.continuousOn]
        exact setIntegral_le_integral hm.integrable_of_compactSpace
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      rw [h1, inv_mul_eq_div, le_div_iff₀' hlam]; linarith
    have hsq : ‖mkV v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
      have hnorm_v_sq : ‖v‖ ^ 2 = c * ∫ x, vf x ^ 2 ∂μ +
          a * ∫ x, ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E) vf x‖ ^ 2 ∂μ := by
        rw [← real_inner_self_eq_norm_sq]
        change c * ∫ x, vf x * vf x ∂μ + a * ∫ x, ⟪_, _⟫_ℝ ∂μ = _
        congr 1
        · congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (sq _).symm)
        · congr 1
          exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ real_inner_self_eq_norm_sq _)
      have hM0_nn : 0 ≤ max (c⁻¹ * ρ0⁻¹) (a⁻¹ * lam⁻¹) :=
        le_max_of_le_left (mul_nonneg (inv_nonneg.2 hc.out.le) (inv_nonneg.2 hρ0_pos.le))
      rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, mul_pow,
        Real.sq_sqrt hM0_nn, hnorm_v_sq]
      set M0 : ℝ := max (c⁻¹ * ρ0⁻¹) (a⁻¹ * lam⁻¹)
      have hI1_nn : 0 ≤ ∫ x, vf x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hI2_nn : 0 ≤ ∫ x, ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E) vf x‖ ^ 2 ∂μ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hb1 : ρ0⁻¹ * ∫ x, vf x ^ 2 ∂μ ≤ M0 * (c * ∫ x, vf x ^ 2 ∂μ) := by
        have h1 := mul_le_mul_of_nonneg_right (le_max_left (c⁻¹ * ρ0⁻¹) (a⁻¹ * lam⁻¹))
          (mul_nonneg hc.out.le hI1_nn)
        calc ρ0⁻¹ * ∫ x, vf x ^ 2 ∂μ
            = c⁻¹ * ρ0⁻¹ * (c * ∫ x, vf x ^ 2 ∂μ) := by field_simp [hc.out.ne']
          _ ≤ M0 * (c * ∫ x, vf x ^ 2 ∂μ) := h1
      have hb2 : lam⁻¹ * ∫ x, ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E) vf x‖ ^ 2 ∂μ ≤
          M0 * (a * ∫ x, ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E) vf x‖ ^ 2 ∂μ) := by
        have h2 := mul_le_mul_of_nonneg_right (le_max_right (c⁻¹ * ρ0⁻¹) (a⁻¹ * lam⁻¹))
          (mul_nonneg ha.out.le hI2_nn)
        calc lam⁻¹ * ∫ x, ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E) vf x‖ ^ 2 ∂μ
            = a⁻¹ * lam⁻¹ * (a * ∫ x, ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E) vf x‖ ^ 2 ∂μ) := by
              field_simp [ha.out.ne']
          _ ≤ M0 * (a * ∫ x, ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E) vf x‖ ^ 2 ∂μ) := h2
      linarith only [hval_sq, hgrad_sq, hb1, hb2]
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))
  let Tpre : PreSchrodinger E M a c →L[ℝ] TauCeti.W1p (volume : Measure E') Ω 2 :=
    LinearMap.mkContinuous
      { toFun := mkV
        map_add' u v := TauCeti.W1p.ext_value (Lp.ext <| by
          filter_upwards [hmkVv (u + v), TauCeti.W1p.value_add_ae (mkV u) (mkV v),
            hmkVv u, hmkVv v] with ξ h1 h2 h3 h4
          rw [h1, h2, Pi.add_apply, h3, h4]; rfl)
        map_smul' r u := TauCeti.W1p.ext_value (Lp.ext <| by
          filter_upwards [hmkVv (r • u), TauCeti.W1p.value_smul_ae r (mkV u), hmkVv u]
            with ξ h1 h2 h3
          rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]; rfl) }
      C hnorm_pre
  let T : H1 →L[ℝ] TauCeti.W1p (volume : Measure E') Ω 2 := Tpre.extend ι.toContinuousLinearMap
  have hT_eq : ∀ v : PreSchrodinger E M a c, T (ι v) = mkV v := fun v ↦
    Tpre.extend_eq UniformSpace.Completion.denseRange_coe ι.isometry.isUniformInducing v
  let U := T w
  have hU_eq_toLp : (TauCeti.W1p.value U : E' → ℝ) =ᵐ[volume.restrict (Ω : Set E')]
      fun ξ ↦ (toLp w : M → ℝ) (e.symm (Φ ξ)) := by
    have hmem : w ∈ closure (range (ι : PreSchrodinger E M a c → H1)) :=
      UniformSpace.Completion.denseRange_coe w
    obtain ⟨ySeq, hy_mem, hy_lim⟩ := mem_closure_iff_seq_limit.1 hmem
    choose uSeq huSeq using hy_mem
    have huLim : Tendsto (fun n ↦ ι (uSeq n)) atTop (𝓝 w) := by simpa only [huSeq] using hy_lim
    obtain ⟨ns, hns_mono, hns_ae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp
        ((toLp.continuous.tendsto w).comp huLim)).exists_seq_tendsto_ae
    have hns_u : ∀ᵐ x ∂μ,
        Tendsto (fun k ↦ (uSeq (ns k)).toSmooth x) atTop (𝓝 ((toLp w : M → ℝ) x)) := by
      have hall : ∀ᵐ x ∂μ, ∀ k : ℕ,
          (toLp (ι (uSeq (ns k))) : M → ℝ) x = (uSeq (ns k)).toSmooth x :=
        ae_all_iff.2 fun k ↦ htoLp (uSeq (ns k)).toSmooth
      filter_upwards [hns_ae, hall] with x hlim heq; exact hlim.congr heq
    have hns_Ω : ∀ᵐ ξ ∂volume.restrict (Ω : Set E'),
        Tendsto (fun k ↦ (uSeq (ns k)).toSmooth (e.symm (Φ ξ))) atTop
          (𝓝 ((toLp w : M → ℝ) (e.symm (Φ ξ)))) :=
      (ae_chart_iff_ae_riemannianVolume p hΩt).2 (ae_restrict_of_ae hns_u)
    obtain ⟨ms, hms_mono, hms_ae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp
        (((TauCeti.W1p.valueL.comp T).continuous.tendsto w).comp
          (huLim.comp hns_mono.tendsto_atTop))).exists_seq_tendsto_ae
    have hms_u : ∀ᵐ ξ ∂volume.restrict (Ω : Set E'),
        Tendsto (fun k ↦ (uSeq (ns (ms k))).toSmooth (e.symm (Φ ξ))) atTop
          (𝓝 (TauCeti.W1p.value U ξ)) := by
      have hall : ∀ᵐ ξ ∂volume.restrict (Ω : Set E'), ∀ k : ℕ,
          TauCeti.W1p.value (T (ι (uSeq (ns (ms k))))) ξ =
            (uSeq (ns (ms k))).toSmooth (e.symm (Φ ξ)) :=
        ae_all_iff.2 fun k ↦ by rw [hT_eq]; exact hmkVv (uSeq (ns (ms k)))
      filter_upwards [hms_ae, hall] with ξ hlim heq
      change Tendsto _ atTop _ at hlim
      simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
        TauCeti.W1p.valueL_apply] at hlim
      exact hlim.congr heq
    filter_upwards [hns_Ω, hms_u] with ξ h1 h2
    exact tendsto_nhds_unique h2 (h1.comp hms_mono.tendsto_atTop)
  have hweak_U : ∀ φ : 𝓓(Ω, ℝ),
      TauCeti.PDE.energyFormH1 (chartDivMatrix p) 0 0 U
        (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ ξ in (Ω : Set E'),
        ρ ξ * (a⁻¹ * f (e.symm (Φ ξ)) - (c / a) * TauCeti.W1p.value U ξ) * φ ξ :=
    fun φ ↦ by
    obtain ⟨ψM, hψ_zero, hψ_grad0, hψ_eq⟩ := exists_transplant_testFunction p hΩt φ
    let ψPre : PreSchrodinger E M a c := PreSchrodinger.ofSmooth ψM
    have hcoeff : MemLp (fun ξ : E' ↦ TauCeti.PDE.energyIntegrand (chartDivMatrix p ξ) 0 0) ⊤
        (volume.restrict (Ω : Set E')) := memLp_energyIntegrand_chartDivMatrix p hRsub
    have hg_mem : MemLp (fun ξ : E' ↦ (c / a) * ρ ξ * φ ξ) 2 (volume.restrict (Ω : Set E')) :=
      ContinuousOn.memLp_restrict_of_subset_isCompact
        ((continuousOn_const.mul hρ_cd).mul φ.contDiff.continuous.continuousOn)
        (isCompact_closedBall ξ₀ R) isOpen_ball.measurableSet ball_subset_closedBall 2
    let lhs : H1 →L[ℝ] ℝ := a⁻¹ • (innerSL ℝ (ι ψPre))
    let rhs : H1 →L[ℝ] ℝ :=
      ((TauCeti.PDE.energyFormH1L hcoeff).flip
        (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)).comp T +
      (innerSL ℝ hg_mem.toLp).comp (TauCeti.W1p.valueL.comp T)
    have hEq_w : lhs w = rhs w := by
      refine UniformSpace.Completion.denseRange_coe.induction_on w
        (isClosed_eq lhs.continuous rhs.continuous) fun v ↦ ?_
      change lhs (ι v) = rhs (ι v)
      let vf : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := v.toSmooth
      have hL : lhs (ι v) = a⁻¹ * (c * ∫ x, vf x * ψM x ∂μ +
          a * ∫ x, ⟪TauCeti.Manifold.mgradient 𝓘(ℝ, E) vf x,
            TauCeti.Manifold.mgradient 𝓘(ℝ, E) ψM x⟫_ℝ ∂μ) := by
        change a⁻¹ * ⟪ι ψPre, ι v⟫_ℝ = _; rw [real_inner_comm, ι.inner_map_map]; rfl
      have hI1 : (c / a) * ∫ x, vf x * ψM x ∂μ = ⟪hg_mem.toLp, TauCeti.W1p.value (mkV v)⟫_ℝ := by
        rw [L2.inner_def, ← integral_const_mul,
          ← setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
            rw [hψ_zero x hx, mul_zero, mul_zero]),
          setIntegral_chart_mul_rho p hΩt (F := fun x ↦ (c / a) * (vf x * ψM x))
            ((continuous_const.mul ((map_continuous vf).mul (map_continuous ψM))).continuousOn)]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hg_mem.coeFn_toLp, hmkVv v]
          with ξ hξΩ hge hve
        rw [hge, hve, hψ_eq ξ hξΩ, RCLike.inner_apply, conj_trivial]; ring
      have hI2 := (energyFormH1_chartDivMatrix_eq_integral_mgradient p hΩt
        (vf.contMDiff.of_le (by simp)) (hmkVg v) φ hψ_grad0 hψ_eq).symm
      have hR : rhs (ι v) = TauCeti.PDE.energyFormH1 (chartDivMatrix p) 0 0 (mkV v)
          (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) +
          ⟪hg_mem.toLp, TauCeti.W1p.value (mkV v)⟫_ℝ := by
        simp only [rhs, add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.flip_apply, hT_eq v, TauCeti.PDE.energyFormH1L_apply,
          TauCeti.W1p.valueL_apply, innerSL_apply_apply]; rfl
      have hcancel : a⁻¹ * (c * ∫ x, vf x * ψM x ∂μ +
          a * ∫ x, ⟪TauCeti.Manifold.mgradient 𝓘(ℝ, E) vf x,
            TauCeti.Manifold.mgradient 𝓘(ℝ, E) ψM x⟫_ℝ ∂μ) =
          (c / a) * ∫ x, vf x * ψM x ∂μ +
            ∫ x, ⟪TauCeti.Manifold.mgradient 𝓘(ℝ, E) vf x,
              TauCeti.Manifold.mgradient 𝓘(ℝ, E) ψM x⟫_ℝ ∂μ := by
        field_simp [ha.out.ne']
      rw [hL, hR, hcancel, hI1, hI2]; ring
    have hL_w : lhs w = ∫ ξ in (Ω : Set E'), ρ ξ * (a⁻¹ * f (e.symm (Φ ξ))) * φ ξ := by
      have h1 : lhs w = a⁻¹ * ⟪w, ι ψPre⟫_ℝ := by
        change a⁻¹ * ⟪ι ψPre, w⟫_ℝ = _; rw [real_inner_comm]
      rw [h1, hw ψM, ← integral_const_mul,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
          rw [hψ_zero x hx, mul_zero, mul_zero]),
        setIntegral_chart_mul_rho p hΩt (F := fun x ↦ a⁻¹ * (f x * ψM x))
          ((continuous_const.mul ((map_continuous f).mul (map_continuous ψM))).continuousOn)]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with ξ hξΩ
      rw [hψ_eq ξ hξΩ]; ring
    have hR_w : rhs w = TauCeti.PDE.energyFormH1 (chartDivMatrix p) 0 0 U
        (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) +
        ∫ ξ in (Ω : Set E'), ρ ξ * ((c / a) * TauCeti.W1p.value U ξ) * φ ξ := by
      have h1 : rhs w = TauCeti.PDE.energyFormH1 (chartDivMatrix p) 0 0 U
          (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) + ⟪hg_mem.toLp, TauCeti.W1p.value U⟫_ℝ := by
        simp only [rhs, U, add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.flip_apply, TauCeti.PDE.energyFormH1L_apply,
          TauCeti.W1p.valueL_apply, innerSL_apply_apply]; rfl
      rw [h1, L2.inner_def]; congr 1; refine integral_congr_ae ?_
      filter_upwards [hg_mem.coeFn_toLp] with ξ hξ
      rw [hξ, RCLike.inner_apply, conj_trivial]; ring
    have hsub : ∫ ξ in (Ω : Set E'),
        ρ ξ * (a⁻¹ * f (e.symm (Φ ξ)) - (c / a) * TauCeti.W1p.value U ξ) * φ ξ =
        (∫ ξ in (Ω : Set E'), ρ ξ * (a⁻¹ * f (e.symm (Φ ξ))) * φ ξ) -
        (∫ ξ in (Ω : Set E'), ρ ξ * ((c / a) * TauCeti.W1p.value U ξ) * φ ξ) := by
      rw [← integral_sub (μ := volume.restrict (Ω : Set E'))
        (f := fun ξ ↦ ρ ξ * (a⁻¹ * f (e.symm (Φ ξ))) * φ ξ)
        (g := fun ξ ↦ ρ ξ * ((c / a) * TauCeti.W1p.value U ξ) * φ ξ)
        ((((hρ_cd.mul (continuousOn_const.mul ((map_continuous f).comp_continuousOn
          ((continuousOn_extChartAt_symm p).comp Φ.continuous.continuousOn hRsub)))).mul
          φ.contDiff.continuous.continuousOn).integrableOn_compact
          (isCompact_closedBall ξ₀ R)).mono_set ball_subset_closedBall)
        (((Lp.memLp (TauCeti.W1p.value U)).integrable_mul hg_mem).congr
          (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring))]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    linarith
  obtain ⟨g, hg_cd, hg_ae⟩ := exists_contDiffOn_of_chart_weak_eq p (c / a)
    ⟨fun x ↦ a⁻¹ * f x, contMDiff_const.mul f.contMDiff⟩ hRsub hweak_U
  exact ⟨g, hg_cd, hU_eq_toLp.symm.trans hg_ae⟩

end WithContRiem

section SchrodingerSolver

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- **Existence of smooth solutions to `-a Δ_g u + c u = f` on a compact Riemannian manifold**
for `0 < a` and `0 < c`. Here `Δ_g = TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E)` is the
negative-semidefinite Laplace–Beltrami operator. -/
theorem exists_smooth_solution_schrodinger
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ∃ u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      ∀ x : M, -a * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u x + c * u x = f x := by
  have _ : Fact (0 < a) := ⟨ha⟩
  have _ : Fact (0 < c) := ⟨hc⟩
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  let _ : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := isManifold_top_add_one
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.2 le_top)
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  let μ := riemannianVolume 𝓘(ℝ, E) M
  let d := Module.finrank ℝ E; let E' := EuclideanSpace ℝ (Fin d); let Φ := finBasisEquiv E
  let H1 := UniformSpace.Completion (PreSchrodinger E M a c)
  let ι : PreSchrodinger E M a c →ₗᵢ[ℝ] H1 := UniformSpace.Completion.toComplₗᵢ
  have hmemLp : ∀ u : PreSchrodinger E M a c, MemLp (u.toSmooth : M → ℝ) 2 μ := fun u ↦
    (map_continuous u.toSmooth).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let toLpPre : PreSchrodinger E M a c →L[ℝ] Lp ℝ 2 μ :=
    LinearMap.mkContinuous
      { toFun u := (hmemLp u).toLp
        map_add' u v := Lp.ext <| by
          filter_upwards [(hmemLp (u + v)).coeFn_toLp,
            Lp.coeFn_add (hmemLp u).toLp (hmemLp v).toLp,
            (hmemLp u).coeFn_toLp, (hmemLp v).coeFn_toLp] with x h1 h2 h3 h4
          rw [h1, h2, Pi.add_apply, h3, h4]; rfl
        map_smul' r u := Lp.ext <| by
          filter_upwards [(hmemLp (r • u)).coeFn_toLp,
            Lp.coeFn_smul r (hmemLp u).toLp, (hmemLp u).coeFn_toLp] with x h1 h2 h3
          rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]; rfl }
      (Real.sqrt c⁻¹) fun u ↦ by
        have hsq : ‖(hmemLp u).toLp‖ ^ 2 ≤ (Real.sqrt c⁻¹ * ‖u‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (inv_nonneg.2 hc.le), ← real_inner_self_eq_norm_sq (x := u),
            ← real_inner_self_eq_norm_sq (x := (hmemLp u).toLp), L2.inner_def]
          have h1 : ∫ x, ⟪((hmemLp u).toLp : M → ℝ) x, ((hmemLp u).toLp : M → ℝ) x⟫_ℝ ∂μ =
              ∫ x, u.toSmooth x * u.toSmooth x ∂μ := by
            refine integral_congr_ae ?_; filter_upwards [(hmemLp u).coeFn_toLp] with x hx
            rw [hx, RCLike.inner_apply, conj_trivial]
          have h2 : 0 ≤ a * ∫ x, ⟪TauCeti.Manifold.mgradient 𝓘(ℝ, E) u.toSmooth x,
              TauCeti.Manifold.mgradient 𝓘(ℝ, E) u.toSmooth x⟫_ℝ ∂μ :=
            mul_nonneg ha.le (integral_nonneg fun _ ↦ real_inner_self_nonneg)
          have hle : ∫ x, u.toSmooth x * u.toSmooth x ∂μ ≤
              c⁻¹ * (c * ∫ x, u.toSmooth x * u.toSmooth x ∂μ +
                a * ∫ x, ⟪TauCeti.Manifold.mgradient 𝓘(ℝ, E) u.toSmooth x,
                  TauCeti.Manifold.mgradient 𝓘(ℝ, E) u.toSmooth x⟫_ℝ ∂μ) := by
            calc ∫ x, u.toSmooth x * u.toSmooth x ∂μ
                = c⁻¹ * (c * ∫ x, u.toSmooth x * u.toSmooth x ∂μ) := by
                  rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
              _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h2) (inv_nonneg.2 hc.le)
          change ∫ x, ⟪_, _⟫_ℝ ∂μ ≤ c⁻¹ * (c * _ + a * _)
          rwa [h1]
        exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))
  let toLp : H1 →L[ℝ] Lp ℝ 2 μ := toLpPre.extend ι.toContinuousLinearMap
  have htoLp_eq : ∀ u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      (toLp (ι (PreSchrodinger.ofSmooth (a := a) (c := c) u)) : M → ℝ) =ᵐ[μ] u := fun u ↦ by
    have h1 : toLp (ι (PreSchrodinger.ofSmooth u)) = toLpPre (PreSchrodinger.ofSmooth u) :=
      toLpPre.extend_eq UniformSpace.Completion.denseRange_coe ι.isometry.isUniformInducing _
    rw [h1]; exact (hmemLp (PreSchrodinger.ofSmooth u)).coeFn_toLp
  have hf_mem : MemLp (f : M → ℝ) 2 μ :=
    (map_continuous f).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let w : H1 := (InnerProductSpace.toDual ℝ H1).symm ((innerSL ℝ hf_mem.toLp).comp toLp)
  have hw : ∀ φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      ⟪w, ι (PreSchrodinger.ofSmooth (a := a) (c := c) φ)⟫_ℝ = ∫ x, f x * φ x ∂μ := fun φ ↦ by
    have h1 : ⟪w, ι (PreSchrodinger.ofSmooth (a := a) (c := c) φ)⟫_ℝ =
        ⟪hf_mem.toLp, toLp (ι (PreSchrodinger.ofSmooth (a := a) (c := c) φ))⟫_ℝ := by
      simp only [w, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply]
    rw [h1, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hf_mem.coeFn_toLp, htoLp_eq φ] with x hfx hφx
    rw [hfx, hφx, RCLike.inner_apply, conj_trivial, mul_comm]
  have hloc : ∀ p : M, ∃ (Rp : ℝ) (_ : 0 < Rp)
      (_ : closedBall (Φ.symm (extChartAt 𝓘(ℝ, E) p p)) Rp ⊆
        Φ ⁻¹' (extChartAt 𝓘(ℝ, E) p).target) (gp : E' → ℝ),
      ContDiffOn ℝ ∞ gp (ball (Φ.symm (extChartAt 𝓘(ℝ, E) p p)) Rp) ∧
      (fun ξ ↦ (toLp w : M → ℝ) ((extChartAt 𝓘(ℝ, E) p).symm (Φ ξ))) =ᵐ[
        volume.restrict (ball (Φ.symm (extChartAt 𝓘(ℝ, E) p p)) Rp)] gp := fun p ↦ by
    have hξ₀ : Φ.symm (extChartAt 𝓘(ℝ, E) p p) ∈ Φ ⁻¹' (extChartAt 𝓘(ℝ, E) p).target := by
      rw [mem_preimage, Φ.apply_symm_apply]; exact mem_extChartAt_target p
    obtain ⟨Rp, hRp, hRsub⟩ := nhds_basis_closedBall.mem_iff.1
      (((isOpen_extChartAt_target p).preimage Φ.continuous).mem_nhds hξ₀)
    obtain ⟨gp, hgp_cd, hgp_ae⟩ :=
      exists_chart_smooth_rep_of_riesz f w toLp htoLp_eq hw p hRp hRsub
    exact ⟨Rp, hRp, hRsub, gp, hgp_cd, hgp_ae⟩
  choose Rp hRp hRsub gp hgp_cd hgp_ae using hloc
  let Ωp : M → Opens E' := fun p ↦ ⟨ball (Φ.symm (extChartAt 𝓘(ℝ, E) p p)) (Rp p), isOpen_ball⟩
  let Sp : M → Set M := fun p ↦
    (extChartAt 𝓘(ℝ, E) p).source ∩ (extChartAt 𝓘(ℝ, E) p) ⁻¹' (Φ '' (Ωp p : Set E'))
  have hSp_open : ∀ p : M, IsOpen (Sp p) := fun p ↦ isOpen_chartPreimage p
  have hpSp : ∀ p : M, p ∈ Sp p := fun p ↦
    ⟨mem_extChartAt_source p, ⟨Φ.symm (extChartAt 𝓘(ℝ, E) p p), mem_ball_self (hRp p),
      Φ.apply_symm_apply _⟩⟩
  have hgp_ae_M : ∀ p : M,
      (fun x : M ↦ gp p (Φ.symm (extChartAt 𝓘(ℝ, E) p x))) =ᵐ[μ.restrict (Sp p)]
        (toLp w : M → ℝ) := fun p ↦ by
    have hΩt : MapsTo Φ (Ωp p : Set E') (extChartAt 𝓘(ℝ, E) p).target :=
      fun _ hξ ↦ hRsub p (ball_subset_closedBall hξ)
    refine (ae_chart_iff_ae_riemannianVolume p hΩt
      (P := fun x ↦ gp p (Φ.symm (extChartAt 𝓘(ℝ, E) p x)) = (toLp w : M → ℝ) x)).1 ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hgp_ae p] with ξ hξΩ hEq
    rw [(extChartAt 𝓘(ℝ, E) p).right_inv (hΩt hξΩ), Φ.symm_apply_apply]; exact hEq.symm
  have hcompat : ∀ p q : M, EqOn
      (fun x ↦ gp p (Φ.symm (extChartAt 𝓘(ℝ, E) p x)))
      (fun x ↦ gp q (Φ.symm (extChartAt 𝓘(ℝ, E) q x))) (Sp p ∩ Sp q) := fun p q ↦
    Measure.eqOn_open_of_ae_eq
      (Filter.EventuallyEq.trans
        (ae_restrict_of_ae_restrict_of_subset inter_subset_left (hgp_ae_M p))
        (Filter.EventuallyEq.symm
          (ae_restrict_of_ae_restrict_of_subset inter_subset_right (hgp_ae_M q))))
      ((hSp_open p).inter (hSp_open q))
      ((contMDiffOn_chart_pullback p (hgp_cd p)).continuousOn.mono inter_subset_left)
      ((contMDiffOn_chart_pullback q (hgp_cd q)).continuousOn.mono inter_subset_right)
  let uFun : M → ℝ := fun x ↦ gp x (Φ.symm (extChartAt 𝓘(ℝ, E) x x))
  have huFun_eq : ∀ p : M, ∀ x ∈ Sp p, uFun x = gp p (Φ.symm (extChartAt 𝓘(ℝ, E) p x)) :=
    fun p x hx ↦ hcompat x p ⟨hpSp x, hx⟩
  let uSmooth : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨uFun, fun p ↦
    ((contMDiffOn_chart_pullback p (hgp_cd p)).contMDiffAt
      ((hSp_open p).mem_nhds (hpSp p))).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((hSp_open p).mem_nhds (hpSp p)) fun x hx ↦ huFun_eq p x hx)⟩
  have hu_ae_w : (uSmooth : M → ℝ) =ᵐ[μ] (toLp w : M → ℝ) := by
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover Sp hSp_open
      (fun x _ ↦ mem_iUnion.2 ⟨x, hpSp x⟩)
    have h1 : (uSmooth : M → ℝ) =ᵐ[μ.restrict univ] (toLp w : M → ℝ) := by
      have hcov : (univ : Set M) = ⋃ p ∈ (s : Set M), Sp p :=
        Subset.antisymm (by simpa using hs) (subset_univ _)
      change ∀ᵐ x ∂μ.restrict univ, uSmooth x = (toLp w : M → ℝ) x
      rw [hcov, ae_restrict_biUnion_iff _ s.countable_toSet]; intro p _
      filter_upwards [ae_restrict_mem (hSp_open p).measurableSet, hgp_ae_M p] with x hxS hgp_w
      rw [← hgp_w]; exact huFun_eq p x hxS
    rwa [Measure.restrict_univ] at h1
  have hgreen_w : ∀ ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      ⟪w, ι (PreSchrodinger.ofSmooth (a := a) (c := c) ψ)⟫_ℝ =
        ∫ x, (toLp w : M → ℝ) x *
          (c * ψ x - a * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) ψ x) ∂μ := fun ψ ↦ by
    have hΔc := TauCeti.Manifold.continuous_laplaceBeltrami (ψ.contMDiff.of_le (by simp))
    have hg_mem : MemLp (fun x ↦ c * ψ x - a *
        TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) ψ x) 2 μ :=
      ((continuous_const.mul (map_continuous ψ)).sub
        (continuous_const.mul hΔc)).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let lhs : H1 →L[ℝ] ℝ := innerSL ℝ (ι (PreSchrodinger.ofSmooth (a := a) (c := c) ψ))
    let rhs : H1 →L[ℝ] ℝ := (innerSL ℝ hg_mem.toLp).comp toLp
    have hEq_w : lhs w = rhs w := by
      refine UniformSpace.Completion.denseRange_coe.induction_on w
        (isClosed_eq lhs.continuous rhs.continuous) fun v ↦ ?_
      change lhs (ι v) = rhs (ι v)
      let vf : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := v.toSmooth
      have hL : lhs (ι v) = c * ∫ x, vf x * ψ x ∂μ +
          a * ∫ x, ⟪TauCeti.Manifold.mgradient 𝓘(ℝ, E) vf x,
            TauCeti.Manifold.mgradient 𝓘(ℝ, E) ψ x⟫_ℝ ∂μ := by
        change ⟪ι (PreSchrodinger.ofSmooth (a := a) (c := c) ψ), ι v⟫_ℝ = _
        rw [real_inner_comm, ι.inner_map_map]; rfl
      have hR : rhs (ι v) = ∫ x, vf x *
          (c * ψ x - a * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) ψ x) ∂μ := by
        change ⟪hg_mem.toLp, toLp (ι v)⟫_ℝ = _; rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hg_mem.coeFn_toLp, htoLp_eq vf] with x hg hv
        have hv' : (toLp (ι v) : M → ℝ) x = vf x := hv
        rw [hg, hv', RCLike.inner_apply, conj_trivial, mul_comm]
      have hgr := TauCeti.Manifold.integral_mul_laplaceBeltrami (I := 𝓘(ℝ, E))
        (vf.contMDiff.of_le (by simp)) (HasCompactSupport.of_compactSpace _)
        (ψ.contMDiff.of_le (by simp))
      have hsub : ∫ x, vf x *
            (c * ψ x - a * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) ψ x) ∂μ =
          c * ∫ x, vf x * ψ x ∂μ - a *
            ∫ x, vf x * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) ψ x ∂μ := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_sub (f := fun x ↦ c * (vf x * ψ x))
            (g := fun x ↦ a * (vf x * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) ψ x))
            (continuous_const.mul ((map_continuous vf).mul
              (map_continuous ψ))).integrable_of_compactSpace
            (continuous_const.mul ((map_continuous vf).mul hΔc)).integrable_of_compactSpace]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
      rw [hL, hR, hsub, hgr]; ring
    have hL_w : lhs w = ⟪w, ι (PreSchrodinger.ofSmooth (a := a) (c := c) ψ)⟫_ℝ := by
      change ⟪ι (PreSchrodinger.ofSmooth (a := a) (c := c) ψ), w⟫_ℝ = _; rw [real_inner_comm]
    have hR_w : rhs w = ∫ x, (toLp w : M → ℝ) x *
        (c * ψ x - a * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) ψ x) ∂μ := by
      change ⟪hg_mem.toLp, toLp w⟫_ℝ = _; rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hg_mem.coeFn_toLp] with x hg
      rw [hg, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [← hL_w, ← hR_w, hEq_w]
  let Hfun : M → ℝ := fun x ↦
    -a * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) uSmooth x + c * uSmooth x - f x
  have hH_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ Hfun :=
    (((contMDiff_const.mul (TauCeti.Manifold.contMDiff_laplaceBeltrami (n := ∞) (m := ∞)
      (k := ∞) (I := 𝓘(ℝ, E)) (by simp) (by simp) (uSmooth.contMDiff.of_le (by simp)))).add
      (contMDiff_const.mul uSmooth.contMDiff)).sub f.contMDiff)
  let HSm : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨Hfun, hH_cd⟩
  have hH_sq_zero : ∫ x, Hfun x ^ 2 ∂μ = 0 := by
    have h1 := (hgreen_w HSm).symm.trans (hw HSm)
    have hΔH := TauCeti.Manifold.continuous_laplaceBeltrami (HSm.contMDiff.of_le (by simp))
    have hΔu := TauCeti.Manifold.continuous_laplaceBeltrami (uSmooth.contMDiff.of_le (by simp))
    have h2 : ∫ x, (toLp w : M → ℝ) x *
          (c * HSm x - a * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) HSm x) ∂μ =
        ∫ x, (-a * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) uSmooth x +
          c * uSmooth x) * Hfun x ∂μ := by
      have hae : ∫ x, (toLp w : M → ℝ) x *
            (c * HSm x - a * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) HSm x) ∂μ =
          c * ∫ x, uSmooth x * Hfun x ∂μ - a *
            ∫ x, uSmooth x * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) HSm x ∂μ := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_sub (f := fun x ↦ c * (uSmooth x * Hfun x))
            (g := fun x ↦ a * (uSmooth x * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) HSm x))
            (continuous_const.mul ((map_continuous uSmooth).mul
              hH_cd.continuous)).integrable_of_compactSpace
            (continuous_const.mul ((map_continuous uSmooth).mul hΔH)).integrable_of_compactSpace]
        refine integral_congr_ae ?_; filter_upwards [hu_ae_w] with x hx
        have hHx : HSm x = Hfun x := rfl; rw [← hx, hHx]; ring
      rw [hae, TauCeti.Manifold.integral_mul_laplaceBeltrami_right_eq_left
        (uSmooth.contMDiff.of_le (by simp)) (HasCompactSupport.of_compactSpace _)
        (HSm.contMDiff.of_le (by simp)), ← integral_const_mul, ← integral_const_mul,
        ← integral_sub (f := fun x ↦ c * (uSmooth x * Hfun x))
          (g := fun x ↦ a * (TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) uSmooth x * HSm x))
          (continuous_const.mul ((map_continuous uSmooth).mul
            hH_cd.continuous)).integrable_of_compactSpace
          (continuous_const.mul (hΔu.mul hH_cd.continuous)).integrable_of_compactSpace]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; have hHx : HSm x = Hfun x := rfl; rw [hHx]; ring)
    rw [h2] at h1; change _ = ∫ x, f x * Hfun x ∂μ at h1
    have hcomb : ∫ x, Hfun x ^ 2 ∂μ =
        ∫ x, (-a * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) uSmooth x +
          c * uSmooth x) * Hfun x ∂μ - ∫ x, f x * Hfun x ∂μ := by
      rw [← integral_sub (f := fun x ↦ (-a *
          TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) uSmooth x + c * uSmooth x) * Hfun x)
        (g := fun x ↦ f x * Hfun x)
        (((continuous_const.mul hΔu).add (continuous_const.mul (map_continuous uSmooth))).mul
          hH_cd.continuous).integrable_of_compactSpace
        ((map_continuous f).mul hH_cd.continuous).integrable_of_compactSpace]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Hfun]; ring)
    linarith
  refine ⟨uSmooth, fun x ↦ ?_⟩
  have hx := eq_zero_of_integral_sq_eq_zero hH_cd.continuous hH_sq_zero x
  dsimp only [Hfun] at hx; linarith

/-- **Classical `C² → C^∞` elliptic regularity on a compact Riemannian manifold.**
Any `C²` function `u : M → ℝ` solving `-Δ_g u + c u = f` with `f ∈ C^∞(M)` is smooth. -/
theorem contMDiff_of_c2_laplace_add_eq_smooth
    (c : ℝ) (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u)
    (heq : ∀ x : M, -TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u x + c * u x = f x) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u := by
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  let _ : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.2 le_top)
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  let d := Module.finrank ℝ E; let E' := EuclideanSpace ℝ (Fin d); let Φ := finBasisEquiv E
  intro p; let e := extChartAt 𝓘(ℝ, E) p; let ξ₀ : E' := Φ.symm (e p)
  have hξ₀_mem : ξ₀ ∈ Φ ⁻¹' e.target := by
    rw [mem_preimage, Φ.apply_symm_apply]; exact mem_extChartAt_target p
  obtain ⟨R, hR, hRsub⟩ := nhds_basis_closedBall.mem_iff.1
    (((isOpen_extChartAt_target p).preimage Φ.continuous).mem_nhds hξ₀_mem)
  let Ω : Opens E' := ⟨ball ξ₀ R, isOpen_ball⟩
  have hΩt : MapsTo Φ (Ω : Set E') e.target := fun _ hξ ↦ hRsub (ball_subset_closedBall hξ)
  have hu_cd : ContDiffOn ℝ 1 (fun ξ : E' ↦ u (e.symm (Φ ξ))) (Φ ⁻¹' e.target) :=
    (contMDiffOn_iff_contDiffOn.mp ((hu.of_le one_le_two).comp_contMDiffOn
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) p).of_le
        (WithTop.coe_le_coe.2 le_top)))).comp Φ.contDiff.contDiffOn (mapsTo_preimage _ _)
  obtain ⟨U, hUv, hUg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := 2) ((isOpen_extChartAt_target p).preimage Φ.continuous)
    hu_cd (isCompact_closedBall ξ₀ R) ball_subset_closedBall hRsub
  have hchart_weak : ∀ φ : 𝓓(Ω, ℝ),
      TauCeti.PDE.energyFormH1 (chartDivMatrix p) 0 0 U
        (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ ξ in (Ω : Set E'), TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) p (e.symm (Φ ξ)) *
        (f (e.symm (Φ ξ)) - c * TauCeti.W1p.value U ξ) * φ ξ := fun φ ↦ by
    obtain ⟨ψM, hψ_zero_compl, hψ_grad_zero, hψ_eq⟩ := exists_transplant_testFunction p hΩt φ
    have hgreen := TauCeti.Manifold.integral_mul_laplaceBeltrami (I := 𝓘(ℝ, E))
      (ψM.contMDiff.of_le (by simp)) (HasCompactSupport.of_compactSpace _) hu
    have hD_eq : ∫ x, ⟪TauCeti.Manifold.mgradient 𝓘(ℝ, E) u x,
        TauCeti.Manifold.mgradient 𝓘(ℝ, E) ψM x⟫_ℝ ∂riemannianVolume 𝓘(ℝ, E) M =
        ∫ x, (f x - c * u x) * ψM x ∂riemannianVolume 𝓘(ℝ, E) M := by
      have hcomm : ∫ x, ⟪TauCeti.Manifold.mgradient 𝓘(ℝ, E) u x,
          TauCeti.Manifold.mgradient 𝓘(ℝ, E) ψM x⟫_ℝ ∂riemannianVolume 𝓘(ℝ, E) M =
          ∫ x, ⟪TauCeti.Manifold.mgradient 𝓘(ℝ, E) ψM x,
          TauCeti.Manifold.mgradient 𝓘(ℝ, E) u x⟫_ℝ ∂riemannianVolume 𝓘(ℝ, E) M :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ real_inner_comm _ _)
      rw [hcomm, ← neg_neg (∫ x, ⟪TauCeti.Manifold.mgradient 𝓘(ℝ, E) ψM x,
          TauCeti.Manifold.mgradient 𝓘(ℝ, E) u x⟫_ℝ ∂riemannianVolume 𝓘(ℝ, E) M),
        ← hgreen, ← integral_neg]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [← heq x]; ring)
    rw [energyFormH1_chartDivMatrix_eq_integral_mgradient p hΩt (hu.of_le one_le_two) hUg φ
        hψ_grad_zero hψ_eq,
      hD_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        rw [hψ_zero_compl x hx, mul_zero]),
      setIntegral_chart_mul_rho p hΩt (F := fun x ↦ (f x - c * u x) * ψM x)
        ((((map_continuous f).sub (continuous_const.mul hu.continuous)).mul
          (map_continuous ψM)).continuousOn)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hUv] with ξ hξΩ hv
    rw [hv, hψ_eq ξ hξΩ]; ring
  obtain ⟨g, hg_cd, hg_ae⟩ := exists_contDiffOn_of_chart_weak_eq p c f hRsub hchart_weak
  have heq_on : EqOn (fun ξ : E' ↦ u (e.symm (Φ ξ))) g (Ω : Set E') :=
    Measure.eqOn_open_of_ae_eq (hUv.symm.trans hg_ae) Ω.isOpen
      (hu_cd.continuousOn.mono hΩt) hg_cd.continuousOn
  have hpSM : p ∈ e.source ∩ e ⁻¹' (Φ '' (Ω : Set E')) :=
    ⟨mem_extChartAt_source p, ⟨ξ₀, mem_ball_self hR, Φ.apply_symm_apply _⟩⟩
  exact ((contMDiffOn_chart_pullback p hg_cd).contMDiffAt
    ((isOpen_chartPreimage p).mem_nhds hpSM)).congr_of_eventuallyEq
    (Filter.eventually_of_mem ((isOpen_chartPreimage p).mem_nhds hpSM) fun x hx ↦ by
      obtain ⟨ξ, hξ, hEq⟩ := hx.2; have h1 : u (e.symm (Φ ξ)) = g ξ := heq_on hξ
      rw [hEq, e.left_inv hx.1] at h1
      change u x = g (Φ.symm (e x)); rw [← hEq, Φ.symm_apply_apply, h1])

/-- **General `C² → C^∞` elliptic regularity for `-a Δ_g u + c u = f` (`a ≠ 0`).**
Any `C²` function `u : M → ℝ` solving `-a Δ_g u + c u = f` with `a ≠ 0` and `f ∈ C^∞(M)` is
smooth. -/
theorem contMDiff_of_c2_mul_laplace_add_eq_smooth
    {a : ℝ} (ha : a ≠ 0) (c : ℝ) (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u)
    (heq : ∀ x : M, -a * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u x + c * u x = f x) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u := by
  have heq' : ∀ x : M,
      -TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u x + (c / a) * u x = a⁻¹ * f x := fun x ↦ by
    have hx := heq x
    field_simp [ha]
    linarith
  exact contMDiff_of_c2_laplace_add_eq_smooth (c / a)
    ⟨fun x ↦ a⁻¹ * f x, contMDiff_const.mul f.contMDiff⟩ hu heq'

end SchrodingerSolver
end WeakEllipticRegularity
end PaperLib.Geometry.Riemannian

end
