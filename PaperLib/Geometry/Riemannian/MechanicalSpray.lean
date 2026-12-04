module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Spray

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Smoothness
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Vertical Lifts and Forced/Controlled Mechanical Semisprays

Vertical lift operations on tangent bundles of smooth manifolds and forced/controlled mechanical
semisprays perturbing the Levi-Civita geodesic spray on Riemannian manifolds:

1. **Vertical lift on tangent bundles**: `PaperLib.Riemannian.verticalLift` lifts
   `w : TangentSpace I q` to a vertical tangent vector at `⟨q, v⟩ : TangentBundle I M`, identified
   with `(0, w)` in charts and with the fibre-ray velocity at `0`, with linearity, injectivity,
   projection annihilation, and smoothness.
2. **Forced and controlled mechanical semisprays**:
   `PaperLib.Riemannian.forcedMechanicalSpray` and
   `PaperLib.Riemannian.controlledMechanicalSpray` perturb
   `TauCeti.Manifold.geodesicSpray` by vertical lifts of drift and feedback control forces,
   establishing smoothness, covariant-acceleration characterization of velocity-lift integral
   curves, and the second-order velocity-lift property.

## Main definitions

* `PaperLib.Riemannian.verticalLift`
* `PaperLib.Riemannian.forcedMechanicalSpray`,
  `PaperLib.Riemannian.controlledMechanicalSpray`

## Main results

* `PaperLib.Riemannian.verticalLift_eq_mfderiv`,
  `PaperLib.Riemannian.verticalLift_injective`,
  `PaperLib.Riemannian.mfderiv_proj_verticalLift`,
  `PaperLib.Riemannian.contMDiff_verticalLift_section`
* `PaperLib.Riemannian.contMDiff_forcedMechanicalSpray`,
  `PaperLib.Riemannian.contMDiff_controlledMechanicalSpray`,
  `PaperLib.Riemannian.isMIntegralCurveOn_controlledMechanicalSpray_iff`,
  `PaperLib.Riemannian.eq_curveVelocityLiftWithin_of_isMIntegralCurveOn_controlledMechanicalSpray`

## References

* F. Bullo and A. D. Lewis, *Geometric Control of Mechanical Systems*, Springer, 2005.
* R. Abraham and J. E. Marsden, *Foundations of Mechanics*, 2nd ed., Addison-Wesley, 1978.
-/

public section
noncomputable section

open Bundle CovariantDerivative Filter Function Module Set TauCeti.Manifold Topology
open scoped ContDiff Manifold Topology

namespace PaperLib.Riemannian

private theorem smulRight_one_apply_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : F) : ((1 : ℝ →L[ℝ] ℝ).smulRight u) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = u := by
  change (1 : ℝ →L[ℝ] ℝ) (1 : ℝ) • u = u; rw [one_apply_eq_self (1 : ℝ), one_smul]

/-! ### Vertical lift on tangent bundles -/

section VerticalLift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

variable (I) in
/-- **Vertical lift on the tangent bundle.** At a point `⟨q, v⟩ : TangentBundle I M`, lifts a
tangent vector `w : TangentSpace I q` to the vertical tangent vector `(0, w)` in the tangent-bundle
chart at `⟨q, v⟩`, representing the velocity at `0` of the fibre ray `r ↦ ⟨q, v + r • w⟩`. -/
@[expose] def verticalLift {q : M} (v w : TangentSpace I q) :
    TangentSpace I.tangent (TotalSpace.mk' E q v) :=
  (0, (trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ q w)

/-- The vertical lift in the preferred tangent-bundle chart at `⟨q, v⟩`. -/
theorem verticalLift_eq_pair {q : M} (v w : TangentSpace I q) :
    verticalLift I v w =
      (0, (trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ q w) := rfl

/-- At `q`, the preferred tangent trivialization is the identity, so the vertical lift of `w` is
the model pair `(0, w)`. -/
theorem verticalLift_eq_pair_self {q : M} (v w : TangentSpace I q) :
    verticalLift I v w = ((0 : E), (w : E)) := by
  simp only [verticalLift, continuousLinearMapAt_trivializationAt_self]; rfl

/-- The vertical lift equals the manifold derivative at `0` of the fibre line
`r ↦ TotalSpace.mk' E q (v + r • w)` evaluated at `1`. -/
theorem verticalLift_eq_mfderiv {q : M} (v w : TangentSpace I q) :
    verticalLift I v w = mfderiv 𝓘(ℝ, ℝ) I.tangent
      (fun r : ℝ ↦ TotalSpace.mk' E q (v + r • w)) 0 ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) :=
  (smulRight_one_apply_one (F := E × E) (verticalLift I v w)).symm.trans
    (DFunLike.congr_fun (hasMFDerivAt_totalSpaceMk_add_smul
      (F := E) (V := fun x ↦ TangentSpace I x) (IB := I) q v w).mfderiv.symm
      ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)))

/-- The vertical lift is additive in the lifted vector. -/
@[simp]
theorem verticalLift_add {q : M} (v w₁ w₂ : TangentSpace I q) :
    verticalLift I v (w₁ + w₂) = verticalLift I v w₁ + verticalLift I v w₂ := by
  simp only [verticalLift_eq_pair_self]; exact Prod.ext (zero_add _).symm rfl

/-- The vertical lift is homogeneous in the lifted vector. -/
@[simp]
theorem verticalLift_smul {q : M} (v : TangentSpace I q) (c : ℝ) (w : TangentSpace I q) :
    verticalLift I v (c • w) = c • verticalLift I v w := by
  simp only [verticalLift_eq_pair_self]; exact Prod.ext (smul_zero _).symm rfl

/-- The vertical lift of the zero vector is zero. -/
@[simp]
theorem verticalLift_zero {q : M} (v : TangentSpace I q) : verticalLift I v 0 = 0 := by
  simp only [verticalLift_eq_pair_self]; rfl

/-- The vertical lift commutes with finite sums in the lifted vector. -/
@[simp]
theorem verticalLift_sum {ι : Type*} (s : Finset ι) {q : M}
    (v : TangentSpace I q) (w : ι → TangentSpace I q) :
    verticalLift I v (∑ i ∈ s, w i) = ∑ i ∈ s, verticalLift I v (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The vertical lift at `⟨q, v⟩` is injective in the lifted tangent vector. -/
theorem verticalLift_injective {q : M} (v : TangentSpace I q) :
    Function.Injective (verticalLift I v) := fun w₁ w₂ h ↦ by
  rw [verticalLift_eq_pair_self, verticalLift_eq_pair_self] at h; exact (Prod.mk.inj h).2

/-- The differential of the tangent-bundle projection annihilates every vertical lift. -/
@[simp]
theorem mfderiv_proj_verticalLift {q : M} (v w : TangentSpace I q) :
    mfderiv I.tangent I (Bundle.TotalSpace.proj : TangentBundle I M → M)
      ⟨q, v⟩ (verticalLift I v w) = 0 := by
  let γ : ℝ → TangentBundle I M := fun r ↦ TotalSpace.mk' E q (v + r • w)
  have hγ0 : γ 0 = ⟨q, v⟩ := by simp [γ]
  have hγ : HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent γ 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (verticalLift I v w)) := by
    simpa only [verticalLift] using hasMFDerivAt_totalSpaceMk_add_smul
      (F := E) (V := fun x ↦ TangentSpace I x) (IB := I) q v w
  have hcomp := (((Bundle.contMDiff_proj (TangentSpace I)).contMDiffAt.mdifferentiableAt
    one_ne_zero).hasMFDerivAt.comp (0 : ℝ) hγ).mfderiv
  have hconst : (Bundle.TotalSpace.proj : TangentBundle I M → M) ∘ γ = fun _ : ℝ ↦ q := rfl
  rw [hconst, mfderiv_const] at hcomp
  have h1 := DFunLike.congr_fun hcomp.symm ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
  change (mfderiv I.tangent I (Bundle.TotalSpace.proj : TangentBundle I M → M) (γ 0))
    (((1 : ℝ →L[ℝ] ℝ).smulRight (verticalLift I v w))
      ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) = 0 at h1
  have h1' := (congrArg (mfderiv I.tangent I (Bundle.TotalSpace.proj : TangentBundle I M → M) (γ 0))
    (smulRight_one_apply_one (F := E × E) (verticalLift I v w))).symm.trans h1
  have hcongr : ∀ {z₁ z₂ : TangentBundle I M} (hz : z₁ = z₂) (u : E × E),
      mfderiv I.tangent I (Bundle.TotalSpace.proj : TangentBundle I M → M) z₁ u =
        mfderiv I.tangent I (Bundle.TotalSpace.proj : TangentBundle I M → M) z₂ u := by
    rintro z₁ _ rfl u; rfl
  exact (hcongr hγ0 (verticalLift I v w)).symm.trans h1'

/-- Reading a vertical lift in the iterated tangent-bundle trivialization at `z₀` gives `(0, w)`
read in the tangent-bundle trivialization at `z₀.proj`. -/
private theorem trivializationAt_verticalLift_coord [IsManifold I 2 M]
    (z₀ z : TangentBundle I M) (hz : z.proj ∈ (chartAt H z₀.proj).source)
    (w : TangentSpace I z.proj) :
    let e := trivializationAt E (TangentSpace I) z₀.proj
    let eT := trivializationAt (E × E) (TangentSpace I.tangent) z₀
    (eT (TotalSpace.mk' (E × E) z (verticalLift I z.2 w))).2 = ((0 : E), (e ⟨z.proj, w⟩).2) := by
  dsimp only; let e := trivializationAt E (TangentSpace I) z₀.proj
  let eT := trivializationAt (E × E) (TangentSpace I.tangent) z₀
  have hze : z.proj ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using hz
  have hzT : z ∈ eT.baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact (TangentBundle.mem_chart_source_iff z z₀).2 hz
  let Q : ℝ → TangentBundle I M := fun r ↦ TotalSpace.mk' E z.proj (z.2 + r • w)
  have hQ0 : Q 0 = z := by simp [Q]
  have hQ : HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent Q 0
      (((1 : ℝ →L[ℝ] ℝ).smulRight (verticalLift I z.2 w)).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).toContinuousLinearMap) := by
    have h := hasMFDerivAt_totalSpaceMk_add_smul
      (F := E) (V := fun x ↦ TangentSpace I x) (IB := I) z.proj z.2 w
    have hlin : ((1 : ℝ →L[ℝ] ℝ).smulRight (verticalLift I z.2 w)).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).toContinuousLinearMap =
        (1 : ℝ →L[ℝ] ℝ).smulRight ((0 : E),
          (trivializationAt E (TangentSpace I) z.proj).continuousLinearMapAt ℝ z.proj w) :=
      ContinuousLinearMap.ext fun _ ↦ rfl
    rwa [hlin]
  have hd1 := HasMFDerivAt.hasFDerivAt_extChartAt_comp (I := I.tangent) hQ
    (by rw [hQ0]; exact (TangentBundle.mem_chart_source_iff z z₀).2 hz)
  have hline : extChartAt I.tangent z₀ ∘ Q = fun r : ℝ ↦ (extChartAt I z₀.proj z.proj,
      e.continuousLinearMapAt ℝ z.proj z.2 + r • e.continuousLinearMapAt ℝ z.proj w) := by
    funext r; simp only [Function.comp_apply, FiberBundle.extChartAt, PartialEquiv.coe_trans,
      PartialEquiv.prod_coe, PartialEquiv.refl_coe, id_eq]
    refine Prod.ext rfl ?_; change (e ⟨z.proj, z.2 + r • w⟩).2 = _
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hze, map_add, map_smul]
  have hd2 : HasFDerivAt (extChartAt I.tangent z₀ ∘ Q)
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((0 : E), e.continuousLinearMapAt ℝ z.proj w)) 0 := by
    rw [hline]
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const
      (e.continuousLinearMapAt ℝ z.proj w)).const_add (e.continuousLinearMapAt ℝ z.proj z.2)
    rw [one_smul] at h
    exact ((hasDerivAt_const (0 : ℝ) (extChartAt I z₀.proj z.proj)).hasFDerivAt.prodMk
      h.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ Prod.ext (by simp) rfl)
  have heval := DFunLike.congr_fun (hd1.unique hd2) (1 : ℝ); rw [hQ0] at heval
  change (eT.continuousLinearMapAt ℝ z)
    (((1 : ℝ →L[ℝ] ℝ).smulRight (verticalLift I z.2 w)) (1 : ℝ)) =
    ((1 : ℝ →L[ℝ] ℝ).smulRight ((0 : E), e.continuousLinearMapAt ℝ z.proj w)) (1 : ℝ) at heval
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self (1 : ℝ), one_smul, one_smul] at heval
  rw [← eT.continuousLinearMapAt_apply_of_mem (R := ℝ) hzT,
    ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hze]; exact heval

/-- Smoothness of the vertical lift of a `C^n` bundle map `Y0 : (z : TM) → T_{π(z)} M` on a
`C^m` manifold with `n + 2 ≤ m`. -/
private theorem contMDiff_verticalLift_of_le {n m : ℕ∞ω} [IsManifold I 2 M] [IsManifold I m M]
    (hm : n + 2 ≤ m) {Y0 : (z : TangentBundle I M) → TangentSpace I z.proj}
    (hY0 : CMDiff n (fun z : TangentBundle I M ↦ (⟨z.proj, Y0 z⟩ : TangentBundle I M))) :
    CMDiff n (fun z : TangentBundle I M ↦
      (⟨z, verticalLift I z.2 (Y0 z)⟩ : TangentBundle I.tangent (TangentBundle I M))) := by
  let _ : IsManifold I (n + 2) M := IsManifold.of_le (n := m) hm
  let _ : IsManifold I (n + 1) M :=
    IsManifold.of_le (n := m) ((by gcongr; norm_num : n + 1 ≤ n + 2).trans hm)
  let _ : IsManifold I (n + 1 + 1) M :=
    IsManifold.of_le (n := m) (by rwa [add_assoc, one_add_one_eq_two])
  let _ : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let _ : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let _ : IsManifold I.tangent (n + 1) (TangentBundle I M) := inferInstance
  let _ : ContMDiffVectorBundle n (E × E)
      (TangentSpace I.tangent : TangentBundle I M → Type _) I.tangent :=
    TangentBundle.contMDiffVectorBundle
  intro z₀; let e := trivializationAt E (TangentSpace I) z₀.proj
  let eT := trivializationAt (E × E) (TangentSpace I.tangent) z₀
  rw [eT.contMDiffAt_section_iff (FiberBundle.mem_baseSet_trivializationAt _ _ _)]
  have hy₀_mem : (⟨z₀.proj, Y0 z₀⟩ : TangentBundle I M) ∈ e.source := by
    rw [TangentBundle.trivializationAt_source]; exact mem_chart_source H z₀.proj
  have hY0_coord : CMDiffAt n (fun z : TangentBundle I M ↦ (e ⟨z.proj, Y0 z⟩).2) z₀ :=
    (((e.contMDiffOn (IB := I) (n := n)).contMDiffAt (e.open_source.mem_nhds hy₀_mem)).comp
      z₀ (hY0 z₀)).snd
  refine ((contMDiffAt_const : CMDiffAt n (fun _ : TangentBundle I M ↦ (0 : E))
    z₀).prodMk_space hY0_coord).congr_of_eventuallyEq ?_
  filter_upwards [(FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.preimage_mem_nhds
    ((chartAt H z₀.proj).open_source.mem_nhds (mem_chart_source H z₀.proj))] with z hz
  exact trivializationAt_verticalLift_coord z₀ z hz (Y0 z)

/-- The vertical lift of a smooth bundle map `Y0 : (z : TM) → T_{π(z)} M` is a smooth vector
field on `TM`. -/
theorem contMDiff_verticalLift [IsManifold I ∞ M]
    {Y0 : (z : TangentBundle I M) → TangentSpace I z.proj}
    (hY0 : CMDiff ∞ (fun z : TangentBundle I M ↦ (⟨z.proj, Y0 z⟩ : TangentBundle I M))) :
    CMDiff ∞ (fun z : TangentBundle I M ↦
      (⟨z, verticalLift I z.2 (Y0 z)⟩ : TangentBundle I.tangent (TangentBundle I M))) :=
  contMDiff_verticalLift_of_le (n := ∞) (m := ∞) (by simp) hY0

/-- The vertical lift of a smooth vector field `X : Π x : M, TangentSpace I x` is a smooth
vector field on `TM`. -/
theorem contMDiff_verticalLift_section [IsManifold I ∞ M]
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (fun z : TangentBundle I M ↦
      (⟨z, verticalLift I z.2 (X z.proj)⟩ : TangentBundle I.tangent (TangentBundle I M))) :=
  contMDiff_verticalLift (hX.comp (Bundle.contMDiff_proj (TangentSpace I)))

end VerticalLift

/-! ### Forced and controlled mechanical semisprays -/

section MechanicalSpray

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Definitions

variable [IsManifold I 2 M] [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- **Forced mechanical semispray.** Perturbs the Levi-Civita geodesic spray on `TM` by the
vertical lift of a state-dependent force field `Y0 : (z : TM) → T_{π(z)} M`. -/
@[expose] def forcedMechanicalSpray (Y0 : (z : TangentBundle I M) → TangentSpace I z.proj)
    (z : TangentBundle I M) : TangentSpace I.tangent z :=
  geodesicSpray I M z + verticalLift I z.2 (Y0 z)

@[simp]
theorem forcedMechanicalSpray_apply (Y0 : (z : TangentBundle I M) → TangentSpace I z.proj)
    (z : TangentBundle I M) :
    forcedMechanicalSpray I M Y0 z = geodesicSpray I M z + verticalLift I z.2 (Y0 z) := rfl

variable (I M) in
/-- **Controlled mechanical semispray.** Perturbs the forced mechanical semispray by the vertical
lift of `∑ a, u z a • Y a z.proj` for control vector fields `Y a` and feedback controls `u`. -/
@[expose] def controlledMechanicalSpray (Y0 : (z : TangentBundle I M) → TangentSpace I z.proj)
    {m : ℕ} (Y : Fin m → Π x : M, TangentSpace I x) (u : TangentBundle I M → Fin m → ℝ)
    (z : TangentBundle I M) : TangentSpace I.tangent z :=
  forcedMechanicalSpray I M Y0 z + verticalLift I z.2 (∑ a, u z a • Y a z.proj)

@[simp]
theorem controlledMechanicalSpray_apply (Y0 : (z : TangentBundle I M) → TangentSpace I z.proj)
    {m : ℕ} (Y : Fin m → Π x : M, TangentSpace I x) (u : TangentBundle I M → Fin m → ℝ)
    (z : TangentBundle I M) :
    controlledMechanicalSpray I M Y0 Y u z =
      forcedMechanicalSpray I M Y0 z + verticalLift I z.2 (∑ a, u z a • Y a z.proj) := rfl

/-- The controlled mechanical semispray equals the forced mechanical semispray with combined
vertical force `Y0 z + ∑ a, u z a • Y a z.proj`. -/
theorem controlledMechanicalSpray_eq_forcedMechanicalSpray
    (Y0 : (z : TangentBundle I M) → TangentSpace I z.proj)
    {m : ℕ} (Y : Fin m → Π x : M, TangentSpace I x)
    (u : TangentBundle I M → Fin m → ℝ) (z : TangentBundle I M) :
    controlledMechanicalSpray I M Y0 Y u z =
      forcedMechanicalSpray I M (fun w ↦ Y0 w + ∑ a, u w a • Y a w.proj) z := by
  simp only [controlledMechanicalSpray, forcedMechanicalSpray, verticalLift_add, add_assoc]

/-- The forced mechanical semispray with zero force equals the geodesic spray. -/
theorem forcedMechanicalSpray_zero (z : TangentBundle I M) :
    forcedMechanicalSpray I M (fun w ↦ (0 : TangentSpace I w.proj)) z = geodesicSpray I M z := by
  simp [forcedMechanicalSpray]

/-- **Integral-curve equation for controlled mechanical semisprays.** For a `C²` curve `γ` on a
set `s` with unique derivatives, its velocity lift is an integral curve of the controlled
mechanical semispray if and only if its covariant acceleration equals the applied force plus
control input along the lift. -/
theorem isMIntegralCurveOn_controlledMechanicalSpray_iff
    {Y0 : (z : TangentBundle I M) → TangentSpace I z.proj}
    {m : ℕ} {Y : Fin m → Π x : M, TangentSpace I x}
    {u : TangentBundle I M → Fin m → ℝ} {γ : ℝ → M} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s) :
    IsMIntegralCurveOn (curveVelocityLiftWithin I γ s)
        (controlledMechanicalSpray I M Y0 Y u) s ↔
      ∀ t ∈ s, accelerationWithin (leviCivitaConnection I M) γ s t =
        Y0 ⟨γ t, curveVelocityWithin I γ s t⟩ +
          ∑ a, u ⟨γ t, curveVelocityWithin I γ s t⟩ a • Y a (γ t) := by
  refine forall₂_congr fun t ht ↦ ?_; set z := curveVelocityLiftWithin I γ s
  let zt : TangentBundle I M := ⟨γ t, curveVelocityWithin I γ s t⟩
  let w : TangentSpace I (γ t) := Y0 zt + ∑ a, u zt a • Y a (γ t)
  let e := trivializationAt E (TangentSpace I) (γ t)
  have hxbase : γ t ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  have hγd : MDifferentiableOn 𝓘(ℝ, ℝ) I γ s := hγ.mdifferentiableOn (by norm_num)
  have hspray : (controlledMechanicalSpray I M Y0 Y u (z t) : E × E) =
      ((curveVelocityWithin I γ s t : E), -christoffelMap (finBasis ℝ E)
        ((leviCivitaConnection I M).isCovariantDerivativeOn (s := e.baseSet)) (γ t)
        (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) +
        e.continuousLinearMapAt ℝ (γ t) w) := by
    have hcongr : ∀ {w₁ w₂ : TangentBundle I M} (hw : w₁ = w₂),
        (controlledMechanicalSpray I M Y0 Y u w₁ : E × E) =
          (controlledMechanicalSpray I M Y0 Y u w₂ : E × E) := by rintro w₁ _ rfl; rfl
    rw [hcongr (curveVelocityLiftWithin_apply γ s t),
      controlledMechanicalSpray_eq_forcedMechanicalSpray]
    simp only [forcedMechanicalSpray, geodesicSpray_apply, verticalLift_eq_pair]
    exact Prod.ext (add_zero _) rfl
  change HasMFDerivWithinAt 𝓘(ℝ, ℝ) I.tangent z s t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (controlledMechanicalSpray I M Y0 Y u (z t) : E × E)) ↔ _
  rw [hspray, accelerationWithin_eq_symmL (leviCivitaConnection I M) γ hs hγ ht hxbase,
    derivWithin_extChartAt_comp_curve (hγd t ht) (hs t ht)]
  have hsec : (fun r ↦ (e (z r)).2) =ᶠ[𝓝[s] t] derivWithin (extChartAt I (γ t) ∘ γ) s := by
    filter_upwards [(hγd t ht).continuousWithinAt.preimage_mem_nhdsWithin
        (e.open_baseSet.mem_nhds hxbase),
      sectionCoord_curveVelocityWithin_eventuallyEq γ hγd ht hxbase] with r hr hr'
    dsimp only [z]; rw [← hr', curveVelocityLiftWithin_apply, sectionCoord_apply]
    exact (Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hr _).symm
  refine ((hasMFDerivWithinAt_totalSpace_curve_iff_of_continuousWithinAt
    (F := E) (V := fun x : M ↦ TangentSpace I x)
    (ContMDiffOn.continuousOn_curveVelocityLiftWithin (hγ.of_le one_le_two)
      hs.uniqueMDiffOn t ht)).trans ?_)
  simp only [curveVelocityLiftWithin_proj]
  refine (and_iff_right (hasDerivWithinAt_extChartAt_comp_curve
    (hasMFDerivWithinAt_curveVelocityWithin (hγd t ht)))).trans <|
    (hsec.hasDerivWithinAt_iff_of_mem ht).trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hadd : derivWithin (derivWithin (extChartAt I (γ t) ∘ γ) s) s t +
        christoffelMap (finBasis ℝ E)
          ((leviCivitaConnection I M).isCovariantDerivativeOn (s := e.baseSet)) (γ t)
          (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) =
        e.continuousLinearMapAt ℝ (γ t) w := by rw [h.derivWithin (hs t ht)]; abel
    rw [hadd, e.symmL_continuousLinearMapAt hxbase w]
  · have h' := congrArg (e.continuousLinearMapAt ℝ (γ t)) h
    rw [e.continuousLinearMapAt_symmL hxbase] at h'
    have hsub : derivWithin (derivWithin (extChartAt I (γ t) ∘ γ) s) s t =
        -christoffelMap (finBasis ℝ E)
          ((leviCivitaConnection I M).isCovariantDerivativeOn (s := e.baseSet)) (γ t)
          (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) +
        e.continuousLinearMapAt ℝ (γ t) w := by rw [← h']; abel
    rw [← hsub]; exact hasDerivWithinAt_derivWithin_extChartAt_comp_curve (hγ t ht) hs ht

/-- Any integral curve of a controlled mechanical semispray on a parameter set with unique
derivatives is the velocity lift of its base projection. -/
theorem eq_curveVelocityLiftWithin_of_isMIntegralCurveOn_controlledMechanicalSpray
    {Y0 : (z : TangentBundle I M) → TangentSpace I z.proj}
    {m : ℕ} {Y : Fin m → Π x : M, TangentSpace I x}
    {u : TangentBundle I M → Fin m → ℝ} {z : ℝ → TangentBundle I M} {s : Set ℝ} {t : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t)
    (h : IsMIntegralCurveOn z (controlledMechanicalSpray I M Y0 Y u) s) (ht : t ∈ s) :
    z t = curveVelocityLiftWithin I (fun r ↦ (z r).proj) s t := by
  have hproj : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I (fun r ↦ (z r).proj) s t :=
    (Bundle.mdifferentiableAt_proj (fun x : M ↦ TangentSpace I x)).comp_mdifferentiableWithinAt t
      (h t ht).mdifferentiableWithinAt
  let b : E := -christoffelMap (finBasis ℝ E)
    ((leviCivitaConnection I M).isCovariantDerivativeOn
      (s := (trivializationAt E (TangentSpace I) (z t).proj).baseSet)) (z t).proj
    (z t).2 (z t).2 +
    (trivializationAt E (TangentSpace I) (z t).proj).continuousLinearMapAt ℝ (z t).proj
      (Y0 (z t) + ∑ a, u (z t) a • Y a (z t).proj)
  have hspray : controlledMechanicalSpray I M Y0 Y u (z t) = ((z t).2, b) := by
    rw [controlledMechanicalSpray_eq_forcedMechanicalSpray]
    simp only [forcedMechanicalSpray, geodesicSpray_apply, verticalLift_eq_pair]
    exact Prod.ext (add_zero _) rfl
  have hd := (hasMFDerivWithinAt_totalSpace_curve_iff_of_continuousWithinAt
    (F := E) (V := fun x : M ↦ TangentSpace I x) (IB := I) (z := z) (a := (z t).2) (b := b)
    (h t ht).continuousWithinAt).1 (hspray ▸ h t ht)
  rw [curveVelocityLiftWithin_apply,
    (derivWithin_extChartAt_comp_curve hproj hs).symm.trans (hd.1.derivWithin hs)]

end Definitions

section Smoothness

variable [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Smoothness of the forced mechanical semispray.** If `Y0` is a smooth bundle map on `TM`, then
`forcedMechanicalSpray I M Y0` is a smooth vector field on `TM`. -/
theorem contMDiff_forcedMechanicalSpray
    {Y0 : (z : TangentBundle I M) → TangentSpace I z.proj}
    (hY0 : CMDiff ∞ (fun z : TangentBundle I M ↦ (⟨z.proj, Y0 z⟩ : TangentBundle I M))) :
    CMDiff ∞ (fun z : TangentBundle I M ↦
      (⟨z, forcedMechanicalSpray I M Y0 z⟩ : TangentBundle I.tangent (TangentBundle I M))) :=
  (contMDiff_infty_geodesicSpray (I := I) (M := M)).add_section
    (contMDiff_verticalLift (I := I) hY0)

/-- **Smoothness of the controlled mechanical semispray.** If `Y0`, the control vector fields `Y a`,
and the feedback controls `u` are smooth, then `controlledMechanicalSpray I M Y0 Y u` is a smooth
vector field on `TM`. -/
theorem contMDiff_controlledMechanicalSpray
    {Y0 : (z : TangentBundle I M) → TangentSpace I z.proj}
    (hY0 : CMDiff ∞ (fun z : TangentBundle I M ↦ (⟨z.proj, Y0 z⟩ : TangentBundle I M)))
    {m : ℕ} {Y : Fin m → Π x : M, TangentSpace I x} (hY : ∀ a, CMDiff ∞ (T% (Y a)))
    {u : TangentBundle I M → Fin m → ℝ} (hu : ContMDiff I.tangent 𝓘(ℝ, Fin m → ℝ) ∞ u) :
    CMDiff ∞ (fun z : TangentBundle I M ↦
      (⟨z, controlledMechanicalSpray I M Y0 Y u z⟩ :
        TangentBundle I.tangent (TangentBundle I M))) := by
  have hsum := ContMDiff.sum_section (s := Finset.univ) fun a _ ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ)
      a).contDiff.contMDiff.comp hu).smul_section (contMDiff_verticalLift_section (I := I) (hY a))
  have hsum_eq : (fun x : TangentBundle I M ↦ (⟨x, ∑ i, (⇑(ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin m ↦ ℝ) i) ∘ u •
        fun z : TangentBundle I M ↦ verticalLift I z.2 (Y i z.proj)) x⟩ :
        TangentBundle I.tangent (TangentBundle I M))) =
      fun z ↦ ⟨z, verticalLift I z.2 (∑ a, u z a • Y a z.proj)⟩ :=
    funext fun z ↦ by simp [verticalLift_sum, verticalLift_smul]
  rw [hsum_eq] at hsum
  exact (contMDiff_forcedMechanicalSpray (I := I) (M := M) hY0).add_section hsum

end Smoothness

end MechanicalSpray

end PaperLib.Riemannian

end
