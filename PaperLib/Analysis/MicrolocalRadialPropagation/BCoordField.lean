module

public import PaperLib.Analysis.MicrolocalRadialPropagation.BChartPullback
public import PaperLib.Analysis.MicrolocalRadialPropagation.BoundaryDivergence

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Local Coordinate Expressions of $\mathrm{b}$-Vector Fields

Expresses smooth real $\mathrm{b}$-vector fields in interior charts (`intCoordVF`) and logarithmic
collar charts (`collarCoordVF`), establishing smoothness up to the boundary $\{t = 0\}$ and the
exact coordinate directional derivative formulas for smooth functions on $X$.

## Main declarations

- `Microlocal.consCoordCLM`, `Microlocal.intCoordVF`, `Microlocal.contDiffOn_intCoordVF`,
  `Microlocal.fderiv_comp_extChartAt_symm_intCoordVF`.
- `Microlocal.collarChartPt`, `Microlocal.collarCoordVF0`, `Microlocal.collarCoordVFTail`,
  `Microlocal.collarCoordVF`, `Microlocal.contDiffOn_collarCoordVF`,
  `Microlocal.fderiv_comp_collarRawParam_collarCoordVF`.

## Source correspondence

- `sec:mrp_manifold_pillars`, `thm:mrp_melrose_manifold_b_calculus`: local coordinate expressions
  for $\mathrm{b}$-vector fields used in `BDiffOpExtend` and `LocalBSymbol`.
-/

@[expose] public section

open scoped ContDiff InnerProductSpace Manifold Topology SchwartzMap LineDeriv BesselPotentialSpace
open Bundle MeasureTheory Set Filter

noncomputable section

namespace Microlocal
open PaperLib.Analysis.MicrolocalRadialPropagation

universe u

/-! ### Section 1: Interior and Collar Coordinate Vector Fields -/

section CoordVectorFields

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-- Continuous linear map `(t, z) ↦ consCoord t z` on `ℝ × CoordinateSpace n`. -/
def consCoordCLM (n : ℕ) :
    ℝ × TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace (n + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ consCoord q.1 q.2
      map_add' := fun p q ↦ by
        ext k
        exact Fin.cases (by simp [consCoord_zero]) (fun j ↦ by simp [consCoord_succ]) k
      map_smul' := fun c p ↦ by
        ext k
        exact Fin.cases (by simp [consCoord_zero]) (fun j ↦ by simp [consCoord_succ]) k }

@[simp] lemma consCoordCLM_apply (n : ℕ) (q : ℝ × TauCeti.CoordinateSpace n) :
    consCoordCLM n q = consCoord q.1 q.2 := rfl

/-- Coordinate expression of a real derivation `δ` in the interior chart centered at `α`. -/
def intCoordVF (α : X)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (z : TauCeti.CoordinateSpace (n + 1)) : TauCeti.CoordinateSpace (n + 1) :=
  (trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓡∂ (n + 1))) α
    (T% (realDerivationVectorField δ)
      ((extChartAt (𝓡∂ (n + 1)) α).symm z))).2

lemma contDiffOn_intCoordVF (α : X)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) :
    ContDiffOn ℝ ∞ (intCoordVF α δ) (intChartOpen ρ α) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let tr := trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓡∂ (n + 1))) α
  let F : TauCeti.CoordinateSpace (n + 1) → TangentBundle (𝓡∂ (n + 1)) X :=
    fun z ↦ T% (realDerivationVectorField δ) ((extChartAt (𝓡∂ (n + 1)) α).symm z)
  have hF : ContMDiffOn 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) (𝓡∂ (n + 1)).tangent ∞ F
      (intChartOpen ρ α) :=
    (contMDiff_realDerivationVectorField δ).comp_contMDiffOn
      (contMDiffOn_extChartAt_symm_intChartOpen α)
  have hmaps : ∀ z ∈ intChartOpen ρ α, F z ∈ tr.source := fun z hz ↦ by
    simpa [tr, F] using (symm_mem_intSource_of_mem_intChartOpen hz).1
  exact contMDiffOn_iff_contDiffOn.mp ((tr.contMDiffOn_iff hmaps).mp hF).2

lemma fderiv_comp_extChartAt_symm_intCoordVF_real (hρ : IsSmoothBoundaryDefFun ρ) (α : X)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (g : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) {z : TauCeti.CoordinateSpace (n + 1)}
    (hz : z ∈ intChartOpen ρ α) :
    fderiv ℝ (fun y ↦ g ((extChartAt (𝓡∂ (n + 1)) α).symm y)) z (intCoordVF α δ z) =
      δ g ((extChartAt (𝓡∂ (n + 1)) α).symm z) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let ea := extChartAt (𝓡∂ (n + 1)) α
  let x : X := ea.symm z
  have hz_t : z ∈ ea.target := intChartOpen_subset_target α hz
  have hx_s : x ∈ (chartAt (EuclideanHalfSpace (n + 1)) α).source :=
    (symm_mem_intSource_of_mem_intChartOpen hz).1
  have hea_x : ea x = z := ea.right_inv hz_t
  have hge_cd : ContDiffOn ℝ ∞ (fun y ↦ g (ea.symm y)) (intChartOpen ρ α) :=
    contMDiffOn_iff_contDiffOn.mp
      (g.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm_intChartOpen α))
  have hge_d : DifferentiableAt ℝ (fun y ↦ g (ea.symm y)) (ea x) := by
    rw [hea_x]
    exact (hge_cd.contDiffAt ((isOpen_intChartOpen hρ α).mem_nhds hz)).differentiableAt (by simp)
  have hea_d :
      MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) ea x :=
    ((contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (n := ∞) (x := α)).contMDiffAt
      ((chartAt (EuclideanHalfSpace (n + 1)) α).open_source.mem_nhds hx_s)).mdifferentiableAt
      (by simp)
  have hcomp_d : HasMFDerivAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ((fun y ↦ g (ea.symm y)) ∘ ea) x
      ((fderiv ℝ (fun y ↦ g (ea.symm y)) (ea x)).comp
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) ea x)) :=
    (hge_d.hasFDerivAt.hasMFDerivAt).comp x hea_d.hasMFDerivAt
  have hev : (g : X → ℝ) =ᶠ[𝓝 x] ((fun y ↦ g (ea.symm y)) ∘ ea) := by
    filter_upwards [(chartAt (EuclideanHalfSpace (n + 1)) α).open_source.mem_nhds hx_s] with y hy
    change g y = g (ea.symm (ea y))
    rw [ea.left_inv (by rwa [extChartAt_source])]
  have hmf : mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) g x =
      (fderiv ℝ (fun y ↦ g (ea.symm y)) (ea x)).comp
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) ea x) :=
    (hcomp_d.congr_of_eventuallyEq hev).mfderiv
  have hval := congrArg (fun L : TangentSpace (𝓡∂ (n + 1)) x →L[ℝ] ℝ ↦
      L (realDerivationVectorField δ x)) hmf
  have htriv : intCoordVF α δ z =
      mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) ea x
        (realDerivationVectorField δ x) := by
    have h := Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
      (trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓡∂ (n + 1))) α)
      (b := x) (by simpa using hx_s) (realDerivationVectorField δ x)
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hx_s] at h
    exact h.symm
  have hmv : (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) g x (realDerivationVectorField δ x) : ℝ) = δ g x := by
    change (mvfderiv (𝓡∂ (n + 1)) g x (realDerivationVectorField δ x) : ℝ) = δ g x
    exact mvfderiv_realDerivationVectorField δ g x
  rw [htriv]
  change fderiv ℝ (fun y ↦ g (ea.symm y)) z
      (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) ea x
        (realDerivationVectorField δ x)) = δ g x
  rw [← hea_x]
  exact hval.symm.trans hmv

lemma fderiv_comp_extChartAt_symm_intCoordVF (hρ : IsSmoothBoundaryDefFun ρ) (α : X)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) {z : TauCeti.CoordinateSpace (n + 1)}
    (hz : z ∈ intChartOpen ρ α) :
    fderiv ℝ (fun y ↦ f ((extChartAt (𝓡∂ (n + 1)) α).symm y)) z (intCoordVF α δ z) =
      Derivation.complexify δ f ((extChartAt (𝓡∂ (n + 1)) α).symm z) := by
  let ea := extChartAt (𝓡∂ (n + 1)) α
  have hfe_cd : ContDiffOn ℝ ∞ (fun y ↦ f (ea.symm y)) (intChartOpen ρ α) :=
    contMDiffOn_iff_contDiffOn.mp
      (f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm_intChartOpen α))
  have hfe_d : DifferentiableAt ℝ (fun y ↦ f (ea.symm y)) z :=
    (hfe_cd.contDiffAt ((isOpen_intChartOpen hρ α).mem_nhds hz)).differentiableAt (by simp)
  apply Complex.ext
  · have hre := congrArg
        (fun L : TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ ↦ L (intCoordVF α δ z))
      (Complex.reCLM.hasFDerivAt.comp z hfe_d.hasFDerivAt).fderiv
    have hfun : (Complex.reCLM ∘ fun y ↦ f (ea.symm y)) = fun y ↦ f.re (ea.symm y) :=
      funext fun y ↦ (ContMDiffMap.re_apply f (ea.symm y)).symm
    change Complex.reCLM (fderiv ℝ (fun y ↦ f (ea.symm y)) z (intCoordVF α δ z)) = _
    rw [← ContinuousLinearMap.comp_apply, ← hre, hfun]
    simpa [Derivation.complexify_apply, ea] using
      fderiv_comp_extChartAt_symm_intCoordVF_real hρ α δ f.re hz
  · have him := congrArg
        (fun L : TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ ↦ L (intCoordVF α δ z))
      (Complex.imCLM.hasFDerivAt.comp z hfe_d.hasFDerivAt).fderiv
    have hfun : (Complex.imCLM ∘ fun y ↦ f (ea.symm y)) = fun y ↦ f.im (ea.symm y) :=
      funext fun y ↦ (ContMDiffMap.im_apply f (ea.symm y)).symm
    change Complex.imCLM (fderiv ℝ (fun y ↦ f (ea.symm y)) z (intCoordVF α δ z)) = _
    rw [← ContinuousLinearMap.comp_apply, ← him, hfun]
    simpa [Derivation.complexify_apply, ea] using
      fderiv_comp_extChartAt_symm_intCoordVF_real hρ α δ f.im hz

variable [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]

/-- Smooth collar-chart point parametrization `[0, ε) × e_i.target → c.collarOpens` up to `t = 0`.
-/
def collarChartPt {c : RhoCollar ρ} (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count)
    (q : ℝ × TauCeti.CoordinateSpace n) : c.collarOpens :=
  let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
  if hq : q.1 ∈ Ico (0 : ℝ) c.eps then
    c.toDiffeomorph.symm
      (ei.symm q.2,
        ⟨TauCeti.EuclideanHalfSpace.normalRay q.1, by
          rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens,
            TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_eq_left hq.1]
          exact hq.2⟩)
  else
    c.toDiffeomorph.symm
      (atlas.bdryCov.center i,
        ⟨TauCeti.EuclideanHalfSpace.normalRay 0, by
          rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens,
            TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_self]
          exact c.eps_pos⟩)

omit [T2Space X] in
lemma collarChartPt_of_mem {c : RhoCollar ρ} (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count)
    {q : ℝ × TauCeti.CoordinateSpace n} (hq : q.1 ∈ Ico (0 : ℝ) c.eps) :
    collarChartPt atlas i q =
      c.toDiffeomorph.symm
        ((chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm q.2,
          ⟨TauCeti.EuclideanHalfSpace.normalRay q.1, by
            rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens,
              TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_eq_left hq.1]
            exact hq.2⟩) :=
  dite_eq_left hq

omit [T2Space X] in
lemma collarBdryProj_collarChartPt {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) {q : ℝ × TauCeti.CoordinateSpace n}
    (hq : q.1 ∈ Ico (0 : ℝ) c.eps) :
    collarBdryProj c (collarChartPt atlas i q) =
      (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm q.2 := by
  change (c.toDiffeomorph (collarChartPt atlas i q)).1 = _
  rw [collarChartPt_of_mem atlas i hq, c.toDiffeomorph.apply_symm_apply]

omit [T2Space X] in
lemma collarChartPt_val_exp_tail {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) {p : TauCeti.CoordinateSpace (n + 1)}
    (hp : p 0 < Real.log c.eps) :
    (collarChartPt atlas i (Real.exp (p 0), tailCoord p)).1 = collarRawParam atlas i p := by
  have hmem : Real.exp (p 0) ∈ Ico (0 : ℝ) c.eps :=
    ⟨(Real.exp_pos _).le, by
      calc Real.exp (p 0) < Real.exp (Real.log c.eps) := Real.exp_lt_exp.mpr hp
        _ = c.eps := Real.exp_log c.eps_pos⟩
  rw [collarChartPt_of_mem atlas i hmem, collarRawParam_of_lt atlas i hp, collarParam_eq]

omit [T2Space X] in
lemma collarChartPt_val_zero (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count) (z : TauCeti.CoordinateSpace n) :
    (collarChartPt atlas i (0, z)).1 =
      ((chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm z).1 := by
  have hmem : (0 : ℝ) ∈ Ico (0 : ℝ) c.eps := ⟨le_rfl, c.eps_pos⟩
  rw [collarChartPt_of_mem atlas i hmem]
  dsimp only
  rw [← collarParam_eq c ((chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm z)
    hmem]
  exact collarParam_zero c hρ
    ((chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm z)

omit [T2Space X] in
lemma contMDiffOn_collarChartPt {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) :
    ContMDiffOn 𝓘(ℝ, ℝ × TauCeti.CoordinateSpace n) (𝓡∂ (n + 1)) ∞
      (collarChartPt atlas i)
      (Ico (0 : ℝ) c.eps ×ˢ
        (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).target) := by
  let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
  let S : Set (ℝ × TauCeti.CoordinateSpace n) := Ico (0 : ℝ) c.eps ×ˢ ei.target
  let tFun : ℝ × TauCeti.CoordinateSpace n → NormalHalf c.eps := fun q ↦
    if hq : q.1 ∈ Ico (0 : ℝ) c.eps then
      ⟨TauCeti.EuclideanHalfSpace.normalRay q.1, by
        rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens,
          TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_eq_left hq.1]
        exact hq.2⟩
    else
      ⟨TauCeti.EuclideanHalfSpace.normalRay 0, by
        rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens,
          TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_self]
        exact c.eps_pos⟩
  have ht_md : ContMDiffOn 𝓘(ℝ, ℝ × TauCeti.CoordinateSpace n) (𝓡∂ 1) ∞ tFun S := by
    intro q hq
    rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
    have hbase := contMDiffOn_normalRay_of_nonneg (S := S)
      contDiff_fst.contDiffOn (fun p hp ↦ hp.1.1) q hq
    refine hbase.congr (fun p hp ↦ ?_) ?_
    · change (tFun p).1 = _
      dsimp only [tFun]
      rw [dite_eq_left hp.1]
    · change (tFun q).1 = _
      dsimp only [tFun]
      rw [dite_eq_left hq.1]
  have hy_md : ContMDiffOn 𝓘(ℝ, ℝ × TauCeti.CoordinateSpace n) (𝓡 n) ∞
      (fun q ↦ ei.symm q.2) S := by
    have hsymm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ei.symm ei.target := by
      simpa [extChartAt, ei] using
        contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (atlas.bdryCov.center i)
    exact hsymm.comp contDiff_snd.contMDiff.contMDiffOn fun _ hp ↦ hp.2
  have hcomp : ContMDiffOn 𝓘(ℝ, ℝ × TauCeti.CoordinateSpace n) (𝓡∂ (n + 1)) ∞
      (fun q ↦ c.toDiffeomorph.symm (ei.symm q.2, tFun q)) S :=
    c.toDiffeomorph.symm.contMDiff.comp_contMDiffOn (hy_md.prodMk ht_md)
  refine hcomp.congr fun q hq ↦ ?_
  rw [collarChartPt_of_mem atlas i hq.1]
  dsimp only [tFun]
  rw [dite_eq_left hq.1]

/-- Radial coordinate coefficient of a real $\mathrm{b}$-vector field `δ` in collar chart `i`
(the coefficient of $\rho \partial_\rho = \partial_x$). -/
def collarCoordVF0 {c : RhoCollar ρ} (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) (q : ℝ × TauCeti.CoordinateSpace n) : ℝ :=
  bCoeff δ hδ (collarChartPt atlas i q).1

/-- Tangential coordinate vector field of a smooth real derivation `δ` in collar chart `i`. -/
def collarCoordVFTail {c : RhoCollar ρ} (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (q : ℝ × TauCeti.CoordinateSpace n) : TauCeti.CoordinateSpace n :=
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary X) :=
    TauCeti.isManifold_boundary (n := n) (k := 1) X
  (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) (atlas.bdryCov.center i)
    (tangentMap (𝓡∂ (n + 1)) (𝓡 n) (collarBdryProj c)
      (⟨collarChartPt atlas i q, realDerivationVectorField δ (collarChartPt atlas i q).1⟩ :
        TangentBundle (𝓡∂ (n + 1)) c.collarOpens))).2

/-- Full logarithmic-collar coordinate vector field `(collarCoordVF0, collarCoordVFTail)` of a
real $\mathrm{b}$-vector field `δ` in collar chart `i`. -/
def collarCoordVF {c : RhoCollar ρ} (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) (q : ℝ × TauCeti.CoordinateSpace n) :
    TauCeti.CoordinateSpace (n + 1) :=
  consCoord (collarCoordVF0 atlas i δ hδ q) (collarCoordVFTail atlas i δ q)

omit [T2Space X] in
lemma contDiffOn_collarCoordVF0 {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) :
    ContDiffOn ℝ ∞ (collarCoordVF0 atlas i δ hδ)
      (Ico (0 : ℝ) c.eps ×ˢ
        (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).target) :=
  contMDiffOn_iff_contDiffOn.mp <|
    ((bCoeff δ hδ).contMDiff.comp contMDiff_subtype_val).comp_contMDiffOn
      (contMDiffOn_collarChartPt atlas i)

lemma contDiffOn_collarCoordVFTail {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) :
    ContDiffOn ℝ ∞ (collarCoordVFTail atlas i δ)
      (Ico (0 : ℝ) c.eps ×ˢ
        (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).target) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary X) :=
    TauCeti.isManifold_boundary (n := n) (k := 1) X
  let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
  let tr :=
    trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) (atlas.bdryCov.center i)
  let S : Set (ℝ × TauCeti.CoordinateSpace n) := Ico (0 : ℝ) c.eps ×ˢ ei.target
  have hW_res : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (fun x : c.collarOpens ↦
        (⟨x, realDerivationVectorField δ x.1⟩ :
          TangentBundle (𝓡∂ (n + 1)) c.collarOpens)) :=
    contMDiff_section_restrict (contMDiff_realDerivationVectorField δ)
  let F : ℝ × TauCeti.CoordinateSpace n →
      TangentBundle (𝓡 n) ↥((𝓡∂ (n + 1)).boundary X) :=
    fun q ↦ tangentMap (𝓡∂ (n + 1)) (𝓡 n) (collarBdryProj c)
      ⟨collarChartPt atlas i q, realDerivationVectorField δ (collarChartPt atlas i q).1⟩
  have hF : ContMDiffOn 𝓘(ℝ, ℝ × TauCeti.CoordinateSpace n) (𝓡 n).tangent ∞ F S :=
    ((contMDiff_collarBdryProj c).contMDiff_tangentMap le_rfl).comp_contMDiffOn
      (hW_res.comp_contMDiffOn (contMDiffOn_collarChartPt atlas i))
  have hmaps : ∀ q ∈ S, F q ∈ tr.source := fun q hq ↦ by
    have hmem : collarBdryProj c (collarChartPt atlas i q) ∈ ei.source := by
      rw [collarBdryProj_collarChartPt atlas i hq.1]
      exact ei.map_target hq.2
    simpa [tr, F, ei] using hmem
  exact contMDiffOn_iff_contDiffOn.mp ((tr.contMDiffOn_iff hmaps).mp hF).2

lemma contDiffOn_collarCoordVF {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) :
    ContDiffOn ℝ ∞ (collarCoordVF atlas i δ hδ)
      (Ico (0 : ℝ) c.eps ×ˢ
        (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).target) :=
  (consCoordCLM n).contDiff.comp_contDiffOn
    ((contDiffOn_collarCoordVF0 atlas i δ hδ).prodMk (contDiffOn_collarCoordVFTail atlas i δ))

omit [T2Space X] in
lemma collarCoordVF0_zero (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) (z : TauCeti.CoordinateSpace n) :
    collarCoordVF0 atlas i δ hδ (0, z) =
      bCoeff δ hδ ((chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm z).1 := by
  rw [collarCoordVF0, collarChartPt_val_zero hρ atlas i z]

lemma collarCoordVFTail_zero (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) (z : TauCeti.CoordinateSpace n) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary X) :=
      TauCeti.isManifold_boundary (n := n) (k := 1) X
    collarCoordVFTail atlas i δ (0, z) =
      (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n))
        (atlas.bdryCov.center i)
        (T% (bdryVectorField c hρ δ)
          ((chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm z))).2 := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary X) :=
    TauCeti.isManifold_boundary (n := n) (k := 1) X
  let y := (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm z
  let t0 : NormalHalf c.eps :=
    ⟨TauCeti.EuclideanHalfSpace.normalRay 0, by
      rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens,
        TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_self]
      exact c.eps_pos⟩
  let ι : ↥((𝓡∂ (n + 1)).boundary X) → c.collarOpens :=
    fun w ↦ c.toDiffeomorph.symm (w, t0)
  have hι_cd : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ ι :=
    c.toDiffeomorph.symm.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hι_d : MDifferentiableAt (𝓡 n) (𝓡∂ (n + 1)) ι y :=
    (hι_cd.mdifferentiable (by simp)) y
  have hι_val : (Subtype.val : c.collarOpens → X) ∘ ι =
      (Subtype.val : ↥((𝓡∂ (n + 1)).boundary X) → X) := by
    ext w
    change (c.toDiffeomorph.symm (w, t0)).1 = w.1
    dsimp only [t0]
    rw [← collarParam_eq c w ⟨le_rfl, c.eps_pos⟩]
    exact collarParam_zero c hρ w
  have hι_y : ι y = collarChartPt atlas i (0, z) := by
    apply Subtype.ext
    rw [collarChartPt_val_zero hρ atlas i z]
    exact congrFun hι_val y
  have hsub_d := hasMFDerivAt_opens_subtype_val (n := n) (X := X) (U := c.collarOpens) (ι y)
  have hmf_ι : mfderiv (𝓡 n) (𝓡∂ (n + 1)) ι y (bdryVectorField c hρ δ y) =
      realDerivationVectorField δ y.1 := by
    have hch := (hsub_d.comp y hι_d.hasMFDerivAt).mfderiv
    rw [hι_val] at hch
    have happ := congrArg (fun L : TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡∂ (n + 1)) y.1 ↦
      L (bdryVectorField c hρ δ y)) hch
    change mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Subtype.val : ↥((𝓡∂ (n + 1)).boundary X) → X) y
      (bdryVectorField c hρ δ y) = mfderiv (𝓡 n) (𝓡∂ (n + 1)) ι y (bdryVectorField c hρ δ y)
      at happ
    rw [← happ, mfderiv_subtypeVal_bdryVectorField c hρ δ hδ y]
  have hproj_ι : collarBdryProj c ∘ ι = id := by
    ext w
    change (c.toDiffeomorph (c.toDiffeomorph.symm (w, t0))).1.1 = w.1
    simp
  have hproj_d : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡 n) (collarBdryProj c) (ι y) :=
    ((contMDiff_collarBdryProj c).mdifferentiable (by simp)) (ι y)
  have hmf_proj : mfderiv (𝓡∂ (n + 1)) (𝓡 n) (collarBdryProj c) (ι y)
      (realDerivationVectorField δ (ι y).1) = bdryVectorField c hρ δ y := by
    have hch := (hproj_d.hasMFDerivAt.comp y hι_d.hasMFDerivAt).mfderiv
    rw [hproj_ι, mfderiv_id] at hch
    have happ := congrArg (fun L : TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y ↦
      L (bdryVectorField c hρ δ y)) hch
    have hval_y : (ι y).1 = y.1 := congrFun hι_val y
    change bdryVectorField c hρ δ y =
      mfderiv (𝓡∂ (n + 1)) (𝓡 n) (collarBdryProj c) (ι y)
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) ι y (bdryVectorField c hρ δ y)) at happ
    rw [hmf_ι] at happ
    rw [hval_y]
    exact happ.symm
  have hproj_y : collarBdryProj c (ι y) = y := congrFun hproj_ι y
  have htgt : tangentMap (𝓡∂ (n + 1)) (𝓡 n) (collarBdryProj c)
      (⟨ι y, realDerivationVectorField δ (ι y).1⟩ :
        TangentBundle (𝓡∂ (n + 1)) c.collarOpens) =
      T% (bdryVectorField c hρ δ) y :=
    TotalSpace.ext hproj_y (heq_of_eq hmf_proj)
  change (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n))
    (atlas.bdryCov.center i)
    (tangentMap (𝓡∂ (n + 1)) (𝓡 n) (collarBdryProj c)
      (⟨collarChartPt atlas i (0, z),
        realDerivationVectorField δ (collarChartPt atlas i (0, z)).1⟩ :
        TangentBundle (𝓡∂ (n + 1)) c.collarOpens))).2 = _
  rw [← hι_y]
  exact congrArg Prod.snd (congrArg _ htgt)

lemma fderiv_comp_collarRawParam_collarCoordVF_real {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) (g : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    {p : TauCeti.CoordinateSpace (n + 1)} (hp : p ∈ collarLogOpen c atlas i) :
    fderiv ℝ (fun q ↦ g (collarRawParam atlas i q)) p
        (collarCoordVF atlas i δ hδ (Real.exp (p 0), tailCoord p)) =
      δ g (collarRawParam atlas i p) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary X) :=
    TauCeti.isManifold_boundary (n := n) (k := 1) X
  let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
  let x : X := collarRawParam atlas i p
  have hx_mem : x ∈ collarChartSource atlas i := collarRawParam_mem_collarChartSource atlas i hp
  rcases hx_mem with ⟨hpos, hcol, hsrc⟩
  have hlog_x : collarLogCoord atlas i x = p := collarLogCoord_collarRawParam atlas i hp
  have hg_cd :
      ContDiffOn ℝ ∞ (fun q ↦ g (collarRawParam atlas i q)) (collarLogOpen c atlas i) :=
    contMDiffOn_iff_contDiffOn.mp
      (g.contMDiff.comp_contMDiffOn (contMDiffOn_collarRawParam atlas i))
  have hg_d :
      DifferentiableAt ℝ (fun q ↦ g (collarRawParam atlas i q)) (collarLogCoord atlas i x) := by
    rw [hlog_x]
    exact (hg_cd.contDiffAt ((isOpen_collarLogOpen c atlas i).mem_nhds hp)).differentiableAt
      (by simp)
  have hlog_d : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1))
      (collarLogCoord atlas i) x :=
    ((contMDiffOn_collarLogCoord atlas i).contMDiffAt
      ((isOpen_collarChartSource atlas i).mem_nhds ⟨hpos, hcol, hsrc⟩)).mdifferentiableAt
      (by simp)
  have hcomp_d := (hg_d.hasFDerivAt.hasMFDerivAt).comp x hlog_d.hasMFDerivAt
  have hev : (g : X → ℝ) =ᶠ[𝓝 x]
      ((fun q ↦ g (collarRawParam atlas i q)) ∘ collarLogCoord atlas i) := by
    filter_upwards [(isOpen_collarChartSource atlas i).mem_nhds ⟨hpos, hcol, hsrc⟩] with y hy
    change g y = g (collarRawParam atlas i (collarLogCoord atlas i y))
    rw [collarRawParam_collarLogCoord atlas i hy]
  have hmf : mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) g x =
      (fderiv ℝ (fun q ↦ g (collarRawParam atlas i q)) (collarLogCoord atlas i x)).comp
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1))
          (collarLogCoord atlas i) x) :=
    (hcomp_d.congr_of_eventuallyEq hev).mfderiv
  have hvec :
      mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) (collarLogCoord atlas i) x
          (realDerivationVectorField δ x) =
        collarCoordVF atlas i δ hδ (Real.exp (p 0), tailCoord p) := by
    let e0L : ℝ →L[ℝ] TauCeti.CoordinateSpace (n + 1) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))
    let tailL : TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace (n + 1) :=
      (consCoordCLM n).comp (ContinuousLinearMap.inr ℝ ℝ (TauCeti.CoordinateSpace n))
    let projX : X → ↥((𝓡∂ (n + 1)).boundary X) := fun y ↦
      let _ := Classical.dec (y ∈ (c.collarOpens : Set X))
      if hy : y ∈ (c.collarOpens : Set X) then
        collarBdryProj c ⟨y, hy⟩
      else
        atlas.bdryCov.center i
    have hlog_ρ :
        MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) (fun y ↦ Real.log (ρ y)) x :=
      (Real.differentiableAt_log hpos.ne').mdifferentiableAt.comp x
        (ρ.contMDiff.mdifferentiable (by simp) x)
    have hproj_sub : projX ∘ (Subtype.val : c.collarOpens → X) = collarBdryProj c := by
      ext ⟨y, hy⟩
      change (projX y).1 = (collarBdryProj c ⟨y, hy⟩).1
      simp [projX, hy]
    have hsub_d :=
      hasMFDerivAt_opens_subtype_val (n := n) (X := X) (U := c.collarOpens) ⟨x, hcol⟩
    have hmd_p : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡 n) projX x := by
      have hopen := c.collarOpens.isOpen
      have hcd : ContMDiffAt (𝓡∂ (n + 1)) (𝓡 n) ∞ projX x := by
        let inv : X → c.collarOpens := fun y ↦
          let _ := Classical.dec (y ∈ (c.collarOpens : Set X))
          if hy : y ∈ (c.collarOpens : Set X) then ⟨y, hy⟩ else ⟨x, hcol⟩
        have hinv_cd : ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ inv x := by
          rw [← ContMDiffAt.subtypeVal_comp_iff]
          exact contMDiffAt_id.congr_of_eventuallyEq <| by
            filter_upwards [hopen.mem_nhds hcol] with y hy
            change (inv y).1 = y; simp [inv, hy]
        have hcomp_cd : ContMDiffAt (𝓡∂ (n + 1)) (𝓡 n) ∞ (collarBdryProj c ∘ inv) x :=
          (contMDiff_collarBdryProj c).contMDiffAt.comp x hinv_cd
        exact hcomp_cd.congr_of_eventuallyEq <| by
          filter_upwards [hopen.mem_nhds hcol] with y hy
          change projX y = collarBdryProj c (inv y)
          simp [projX, inv, hy]
      exact hcd.mdifferentiableAt (by simp)
    have hproj_eq_mf :
        mfderiv (𝓡∂ (n + 1)) (𝓡 n) projX x (realDerivationVectorField δ x) =
          mfderiv (𝓡∂ (n + 1)) (𝓡 n) (collarBdryProj c) ⟨x, hcol⟩
            (realDerivationVectorField δ x) := by
      have hch := (hmd_p.hasMFDerivAt.comp (⟨x, hcol⟩ : c.collarOpens) hsub_d).mfderiv
      rw [hproj_sub] at hch
      exact congrArg (fun L : TangentSpace (𝓡∂ (n + 1)) x →L[ℝ]
        TangentSpace (𝓡 n) (projX x) ↦ L (realDerivationVectorField δ x)) hch.symm
    have hpx_eq : projX x = collarBdryProj c ⟨x, hcol⟩ := by
      simp [projX, hcol]
    have hei_d : MDifferentiableAt (𝓡 n) 𝓘(ℝ, TauCeti.CoordinateSpace n) ei (projX x) := by
      rw [hpx_eq]
      have hcd : ContMDiffAt (𝓡 n) (𝓡 n) ∞ ei (collarBdryProj c ⟨x, hcol⟩) := by
        simpa [extChartAt, ei] using
          (contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := atlas.bdryCov.center i)).contMDiffAt
            (by simpa [extChartAt_source] using ei.open_source.mem_nhds hsrc)
      exact hcd.mdifferentiableAt (by simp)
    have hsum_d : HasMFDerivAt (𝓡∂ (n + 1)) 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1))
        (fun y ↦ e0L (Real.log (ρ y)) + tailL (ei (projX y))) x
        (e0L.comp (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) (fun y ↦ Real.log (ρ y)) x) +
          tailL.comp ((mfderiv (𝓡 n) 𝓘(ℝ, TauCeti.CoordinateSpace n) ei (projX x)).comp
            (mfderiv (𝓡∂ (n + 1)) (𝓡 n) projX x))) := by
      have h1 := (e0L.hasFDerivAt.hasMFDerivAt).comp x hlog_ρ.hasMFDerivAt
      have h2 := (tailL.hasFDerivAt.hasMFDerivAt).comp x
        (hei_d.hasMFDerivAt.comp x hmd_p.hasMFDerivAt)
      exact h1.add h2
    have hev_log : collarLogCoord atlas i =ᶠ[𝓝 x]
        fun y ↦ e0L (Real.log (ρ y)) + tailL (ei (projX y)) := by
      filter_upwards [c.collarOpens.isOpen.mem_nhds hcol] with y hy
      rw [collarLogCoord_of_mem atlas i hy]
      have hpy : projX y = collarBdryProj c ⟨y, hy⟩ := by simp [projX, hy]
      rw [hpy]
      ext k
      exact Fin.cases (by simp [consCoord_zero, e0L, tailL])
        (fun j ↦ by simp [consCoord_succ, e0L, tailL, ei]) k
    rw [(hsum_d.congr_of_eventuallyEq hev_log).mfderiv]
    have hpt_eq : collarChartPt atlas i (Real.exp (p 0), tailCoord p) = ⟨x, hcol⟩ :=
      Subtype.ext (collarChartPt_val_exp_tail atlas i hp.1)
    have h0 : (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) (fun y ↦ Real.log (ρ y)) x
        (realDerivationVectorField δ x) : ℝ) =
        collarCoordVF0 atlas i δ hδ (Real.exp (p 0), tailCoord p) := by
      have hch := ((Real.hasDerivAt_log hpos.ne').hasFDerivAt.hasMFDerivAt).comp x
        (ρ.contMDiff.mdifferentiable (by simp) x).hasMFDerivAt
      have hval := congrArg (fun L : TangentSpace (𝓡∂ (n + 1)) x →L[ℝ] ℝ ↦
        L (realDerivationVectorField δ x)) hch.mfderiv
      refine hval.trans ?_
      let a : ℝ := mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ρ x (realDerivationVectorField δ x)
      have hρ_val : a = δ ρ x := by
        change (mvfderiv (𝓡∂ (n + 1)) ρ x (realDerivationVectorField δ x) : ℝ) = δ ρ x
        exact mvfderiv_realDerivationVectorField δ ρ x
      change a * (ρ x)⁻¹ =
        bCoeff δ hδ (collarChartPt atlas i (Real.exp (p 0), tailCoord p)).1
      rw [hρ_val, ← rho_mul_bCoeff δ hδ, hpt_eq, mul_comm, ContMDiffMap.coe_mul, Pi.mul_apply,
        inv_mul_cancel_left₀ hpos.ne']
    have htail : (mfderiv (𝓡 n) 𝓘(ℝ, TauCeti.CoordinateSpace n) ei (projX x)
        (mfderiv (𝓡∂ (n + 1)) (𝓡 n) projX x (realDerivationVectorField δ x)) :
          TauCeti.CoordinateSpace n) =
        collarCoordVFTail atlas i δ (Real.exp (p 0), tailCoord p) := by
      have htriv := Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
        (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n))
          (atlas.bdryCov.center i))
        (b := collarBdryProj c ⟨x, hcol⟩) (by simpa [ei] using hsrc)
        (mfderiv (𝓡∂ (n + 1)) (𝓡 n) (collarBdryProj c) ⟨x, hcol⟩
          (realDerivationVectorField δ x))
      rw [TangentBundle.continuousLinearMapAt_trivializationAt (by simpa [ei] using hsrc)]
        at htriv
      change (mfderiv (𝓡 n) 𝓘(ℝ, TauCeti.CoordinateSpace n) ei (projX x)
        (mfderiv (𝓡∂ (n + 1)) (𝓡 n) projX x (realDerivationVectorField δ x)) :
          TauCeti.CoordinateSpace n) =
        (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n))
          (atlas.bdryCov.center i)
          ⟨collarBdryProj c (collarChartPt atlas i (Real.exp (p 0), tailCoord p)),
            mfderiv (𝓡∂ (n + 1)) (𝓡 n) (collarBdryProj c)
              (collarChartPt atlas i (Real.exp (p 0), tailCoord p))
              (realDerivationVectorField δ
                (collarChartPt atlas i (Real.exp (p 0), tailCoord p)).1)⟩).2
      have hei_eq : (ei : ↥((𝓡∂ (n + 1)).boundary X) → EuclideanSpace ℝ (Fin n)) =
          extChartAt (𝓡 n) (atlas.bdryCov.center i) := funext fun _ ↦ rfl
      rw [hpt_eq, hproj_eq_mf, hpx_eq, hei_eq]
      exact htriv
    change e0L (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) (fun y ↦ Real.log (ρ y)) x
        (realDerivationVectorField δ x)) +
      tailL (mfderiv (𝓡 n) 𝓘(ℝ, TauCeti.CoordinateSpace n) ei (projX x)
        (mfderiv (𝓡∂ (n + 1)) (𝓡 n) projX x (realDerivationVectorField δ x))) =
      collarCoordVF atlas i δ hδ (Real.exp (p 0), tailCoord p)
    rw [h0, htail]
    ext k
    exact Fin.cases (by simp [collarCoordVF, consCoord_zero, e0L, tailL])
      (fun j ↦ by simp [collarCoordVF, consCoord_succ, e0L, tailL]) k
  have hmf_app := congrArg (fun L : TangentSpace (𝓡∂ (n + 1)) x →L[ℝ] ℝ ↦
    L (realDerivationVectorField δ x)) hmf
  have hmf_app' : (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) g x (realDerivationVectorField δ x) : ℝ) =
      fderiv ℝ (fun q ↦ g (collarRawParam atlas i q)) (collarLogCoord atlas i x)
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) (collarLogCoord atlas i) x
          (realDerivationVectorField δ x)) := hmf_app
  rw [hvec, hlog_x] at hmf_app'
  have hmv : (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) g x (realDerivationVectorField δ x) : ℝ) = δ g x := by
    change (mvfderiv (𝓡∂ (n + 1)) g x (realDerivationVectorField δ x) : ℝ) = δ g x
    exact mvfderiv_realDerivationVectorField δ g x
  exact hmf_app'.symm.trans hmv

lemma fderiv_comp_collarRawParam_collarCoordVF {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    {p : TauCeti.CoordinateSpace (n + 1)} (hp : p ∈ collarLogOpen c atlas i) :
    fderiv ℝ (fun q ↦ f (collarRawParam atlas i q)) p
        (collarCoordVF atlas i δ hδ (Real.exp (p 0), tailCoord p)) =
      Derivation.complexify δ f (collarRawParam atlas i p) := by
  have hf_cd :
      ContDiffOn ℝ ∞ (fun q ↦ f (collarRawParam atlas i q)) (collarLogOpen c atlas i) :=
    contMDiffOn_iff_contDiffOn.mp
      (f.contMDiff.comp_contMDiffOn (contMDiffOn_collarRawParam atlas i))
  have hf_d : DifferentiableAt ℝ (fun q ↦ f (collarRawParam atlas i q)) p :=
    (hf_cd.contDiffAt ((isOpen_collarLogOpen c atlas i).mem_nhds hp)).differentiableAt (by simp)
  let v := collarCoordVF atlas i δ hδ (Real.exp (p 0), tailCoord p)
  apply Complex.ext
  · have hre := congrArg (fun L : TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ ↦ L v)
      (Complex.reCLM.hasFDerivAt.comp p hf_d.hasFDerivAt).fderiv
    change Complex.reCLM (fderiv ℝ (fun q ↦ f (collarRawParam atlas i q)) p v) = _
    rw [← ContinuousLinearMap.comp_apply, ← hre]
    have hfun : (Complex.reCLM ∘ fun q ↦ f (collarRawParam atlas i q)) =
        (fun q ↦ f.re (collarRawParam atlas i q)) :=
      funext fun q ↦ (ContMDiffMap.re_apply f (collarRawParam atlas i q)).symm
    rw [hfun]
    simpa [Derivation.complexify_apply] using
      fderiv_comp_collarRawParam_collarCoordVF_real atlas i δ hδ f.re hp
  · have him := congrArg (fun L : TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ ↦ L v)
      (Complex.imCLM.hasFDerivAt.comp p hf_d.hasFDerivAt).fderiv
    change Complex.imCLM (fderiv ℝ (fun q ↦ f (collarRawParam atlas i q)) p v) = _
    rw [← ContinuousLinearMap.comp_apply, ← him]
    have hfun : (Complex.imCLM ∘ fun q ↦ f (collarRawParam atlas i q)) =
        (fun q ↦ f.im (collarRawParam atlas i q)) :=
      funext fun q ↦ (ContMDiffMap.im_apply f (collarRawParam atlas i q)).symm
    rw [hfun]
    simpa [Derivation.complexify_apply] using
      fderiv_comp_collarRawParam_collarCoordVF_real atlas i δ hδ f.im hp

end CoordVectorFields

end Microlocal
