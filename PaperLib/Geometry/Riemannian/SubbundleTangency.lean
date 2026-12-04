module

public import PaperLib.Geometry.Riemannian.MechanicalSpray
public import TauCeti.Geometry.Manifold.Distribution
public import TauCeti.Geometry.Manifold.Distribution.VectorBundle
public import TauCeti.Geometry.Manifold.IntegralCurve.Maximal

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.Geometry.Manifold.ContMDiff.LeftInverse
import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Subbundle
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.FiberBundle.Separation

/-!
# Subbundle Tangency and Flow Invariance on Tangent Bundles

Tangency of vector fields on the tangent bundle `TM` to a smooth constant-rank distribution `D`,
covariant-derivative criteria for mechanical semisprays, and equivalence with preconnected and
maximal flow invariance:

1. **Subbundle inclusion and tangency**: `PaperLib.Riemannian.subbundleInclusion` and
   `PaperLib.Riemannian.IsTangentToSubbundle` define the canonical inclusion of the total
   space of a distribution `D` into `TM` and tangency of a vector field on `TM` to `D`.
2. **Mechanical semispray tangency via local sections**:
   `PaperLib.Riemannian.forcedMechanicalSpray_mem_range_mfderiv_subbundleInclusion_iff`,
   `PaperLib.Riemannian.controlledMechanicalSpray_mem_range_mfderiv_subbundleInclusion_iff`,
   and `PaperLib.Riemannian.geodesicSpray_mem_range_mfderiv_subbundleInclusion_iff`
   characterize tangency of mechanical semisprays and geodesic sprays to `D` in terms of the
   Levi-Civita covariant derivative of local sections.
3. **Flow invariance**: `PaperLib.Riemannian.isTangentToSubbundle_iff_integralCurve_mem`
   and `PaperLib.Riemannian.isTangentToSubbundle_iff_maximalIntegralCurve_mem` prove that
   infinitesimal tangency of a smooth vector field on `TM` to `D` is equivalent to invariance of
   `D` along preconnected and maximal integral curves.

## Main definitions

* `PaperLib.Riemannian.subbundleInclusion`,
  `PaperLib.Riemannian.IsTangentToSubbundle`

## Main results

* `PaperLib.Riemannian.verticalLift_mem_range_mfderiv_subbundleInclusion_iff`,
  `PaperLib.Riemannian.forcedMechanicalSpray_mem_range_mfderiv_subbundleInclusion_iff`,
  `PaperLib.Riemannian.controlledMechanicalSpray_mem_range_mfderiv_subbundleInclusion_iff`,
  `PaperLib.Riemannian.geodesicSpray_mem_range_mfderiv_subbundleInclusion_iff`,
  `PaperLib.Riemannian.isTangentToSubbundle_iff_integralCurve_mem`,
  `PaperLib.Riemannian.isTangentToSubbundle_iff_maximalIntegralCurve_mem`

## References

* F. Bullo and A. D. Lewis, *Geometric Control of Mechanical Systems*, Springer, 2005.
* R. Abraham and J. E. Marsden, *Foundations of Mechanics*, 2nd ed., Addison-Wesley, 1978.
-/

public section
noncomputable section

open Bundle CovariantDerivative Filter Function Module Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff Manifold Topology

namespace PaperLib.Riemannian

private theorem smulRight_one_apply_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : F) : ((1 : ℝ →L[ℝ] ℝ).smulRight u) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = u := by
  change (1 : ℝ →L[ℝ] ℝ) (1 : ℝ) • u = u; rw [one_apply_eq_self (1 : ℝ), one_smul]

/-! ### Subbundle inclusion, tangency, and flow invariance -/

section SubbundleTangency

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Canonical inclusion of the total space of a distribution `D` into the tangent bundle `TM`. -/
@[expose] def subbundleInclusion {k : ℕ}
    (D : (x : M) → Submodule ℝ (TangentSpace I x)) :
    Bundle.TotalSpace (Fin k → ℝ) (fun x ↦ D x) → TangentBundle I M :=
  fun p ↦ ⟨p.proj, p.2⟩

variable (I) in
/-- **Tangency of a vector field on `TM` to a smooth distribution `D`.** A vector field `Z` on `TM`
is tangent to `D` if at every point `p` in the total space of `D`, `Z p` lies in the range of the
differential of `subbundleInclusion D` at `p`. -/
@[expose] def IsTangentToSubbundle {k : ℕ}
    (D : (x : M) → Submodule ℝ (TangentSpace I x))
    (hD : TauCeti.IsContMDiffDistribution I ∞ k D)
    (Z : (z : TangentBundle I M) → TangentSpace I.tangent z) : Prop :=
  let _ := hD.fiberBundle
  ∀ p : Bundle.TotalSpace (Fin k → ℝ) (fun x ↦ D x),
    Z (subbundleInclusion D p) ∈
      LinearMap.range (mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent
        (subbundleInclusion D) p).toLinearMap

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_subbundleInclusion {k : ℕ}
    {D : (x : M) → Submodule ℝ (TangentSpace I x)}
    (hD : TauCeti.IsContMDiffDistribution I ∞ k D) :
    let _ := hD.fiberBundle
    ContMDiff (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent ∞
      (subbundleInclusion (k := k) D) := by
  let _ := hD.fiberBundle; have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ := hD.vectorBundle; let _ := hD.contMDiffVectorBundle; dsimp only; intro p₀
  obtain ⟨U, hU, hp₀U, X, hX⟩ := isContMDiffDistribution_iff.mp hD p₀.proj
  let eD := hX.isSubbundleFrameOn.trivialization hU
  have heD_atlas : MemTrivializationAtlas eD :=
    ⟨(hD.mem_trivializationAtlas_fiberBundle_iff eD).mpr ⟨U, hU, X, hX, rfl⟩⟩
  let eE := trivializationAt E (TangentSpace I) p₀.proj
  have hp₀E : p₀.proj ∈ eE.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have hproj : ContMDiffAt (I.prod 𝓘(ℝ, Fin k → ℝ)) I ∞
      (fun p : Bundle.TotalSpace (Fin k → ℝ) (fun x ↦ D x) ↦ p.proj) p₀ :=
    (Bundle.contMDiff_proj (fun x ↦ D x)).contMDiffAt
  refine (eE.contMDiffAt_iff (IM := I.prod 𝓘(ℝ, Fin k → ℝ)) (n := ∞)
    (f := subbundleInclusion D) (eE.mem_source.mpr hp₀E)).mpr ⟨hproj, ?_⟩
  have heD_snd : ContMDiffAt (I.prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin k → ℝ) ∞
      (fun p : Bundle.TotalSpace (Fin k → ℝ) (fun x ↦ D x) ↦ (eD p).2) p₀ :=
    ((eD.contMDiffOn (IB := I) (n := ∞)).contMDiffAt
      (eD.open_source.mem_nhds (eD.mem_source.mpr (by simpa [eD] using hp₀U)))).snd
  have hc (i : Fin k) : ContMDiffAt (I.prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ) ∞
      (fun p : Bundle.TotalSpace (Fin k → ℝ) (fun x ↦ D x) ↦ (eD p).2 i) p₀ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ)
      i).contDiff.contMDiff.contMDiffAt).comp p₀ heD_snd
  have hXi (i : Fin k) : ContMDiffAt (I.prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, E) ∞
      (fun p : Bundle.TotalSpace (Fin k → ℝ) (fun x ↦ D x) ↦ (eE ⟨p.proj, X i p.proj⟩).2) p₀ :=
    ((((eE.contMDiffOn (IB := I) (n := ∞)).contMDiffAt
      (eE.open_source.mem_nhds (eE.mem_source.mpr hp₀E))).comp p₀.proj
      ((hX.contMDiffOn i).contMDiffAt (hU.mem_nhds hp₀U))).comp p₀ hproj).snd
  refine (contMDiffAt_finsetSum (t := Finset.univ)
    fun i _ ↦ (hc i).smul (hXi i)).congr_of_eventuallyEq ?_
  filter_upwards [hproj.continuousAt.eventually (hU.mem_nhds hp₀U),
    hproj.continuousAt.eventually (eE.open_baseSet.mem_nhds hp₀E)] with p hpU hpE
  have hp_val : p.2.1 = ∑ i, (eD p).2 i • X i p.proj := by
    rw [IsSubbundleFrameOn.trivialization_apply hX.isSubbundleFrameOn hU (p := p) hpU]; dsimp only
    have h := congrArg Subtype.val ((hX.isSubbundleFrameOn.basis hpU).sum_repr p.2)
    rw [Submodule.coe_sum] at h
    simp_rw [Submodule.coe_smul, IsSubbundleFrameOn.coe_basis] at h; exact h.symm
  dsimp only [subbundleInclusion]; rw [hp_val]
  change (eE.linearEquivAt ℝ p.proj hpE) (∑ i, (eD p).2 i • X i p.proj) =
    ∑ i, (eD p).2 i • (eE.linearEquivAt ℝ p.proj hpE) (X i p.proj)
  rw [map_sum]; simp_rw [map_smul]

omit [FiniteDimensional ℝ E] in
/-- A `C^∞` map into `TM` taking values in a smooth constant-rank distribution `D` lifts to a `C^∞`
map into the subbundle total space equipped with `hD.fiberBundle`. -/
private theorem contMDiffAt_subbundle_mk {k : ℕ}
    {D : (x : M) → Submodule ℝ (TangentSpace I x)}
    (hD : TauCeti.IsContMDiffDistribution I ∞ k D)
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
    {b : P → M} {w : ∀ p, TangentSpace I (b p)} {p₀ : P}
    (hw : ContMDiffAt IP I.tangent ∞ (fun p ↦ (⟨b p, w p⟩ : TangentBundle I M)) p₀)
    (hmem : ∀ p, w p ∈ D (b p)) :
    let _ := hD.fiberBundle
    ContMDiffAt IP (I.prod 𝓘(ℝ, Fin k → ℝ)) ∞
      (fun p ↦ (⟨b p, ⟨w p, hmem p⟩⟩ : Bundle.TotalSpace (Fin k → ℝ) (fun x ↦ D x))) p₀ := by
  let _ := hD.fiberBundle; have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ := hD.vectorBundle; let _ := hD.contMDiffVectorBundle
  have hb : ContMDiffAt IP I ∞ b p₀ := ContMDiffAt.comp (g := Bundle.TotalSpace.proj)
    (f := fun p ↦ (⟨b p, w p⟩ : TangentBundle I M)) p₀
    (Bundle.contMDiff_proj (F := E) (TangentSpace I)).contMDiffAt hw
  obtain ⟨U, hU, hbU, X, hX⟩ := isContMDiffDistribution_iff.mp hD (b p₀)
  let eD := hX.isSubbundleFrameOn.trivialization hU
  have heD_atlas : MemTrivializationAtlas eD :=
    ⟨(hD.mem_trivializationAtlas_fiberBundle_iff eD).mpr ⟨U, hU, X, hX, rfl⟩⟩
  have hsrc : (⟨b p₀, ⟨w p₀, hmem p₀⟩⟩ : Bundle.TotalSpace (Fin k → ℝ) (fun x ↦ D x)) ∈
      eD.source := eD.mem_source.mpr (by simpa [eD] using hbU)
  refine (eD.contMDiffAt_iff (IM := IP) (n := ∞) (f := fun p ↦
    (⟨b p, ⟨w p, hmem p⟩⟩ : Bundle.TotalSpace (Fin k → ℝ) (fun x ↦ D x))) hsrc).mpr ⟨hb, ?_⟩
  let eE := trivializationAt E (TangentSpace I) (b p₀)
  have hbE : b p₀ ∈ eE.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  let A : M → (Fin k → ℝ) →L[ℝ] E := IsSubbundleFrameOn.trivOperator ℝ E X (b p₀)
  have hA : ContMDiffAt I 𝓘(ℝ, (Fin k → ℝ) →L[ℝ] E) ∞ A (b p₀) :=
    IsSubbundleFrameOn.contMDiffAt_trivOperator (n := ∞)
      (fun i ↦ (hX.contMDiffOn i).contMDiffAt (hU.mem_nhds hbU)) hbE
  obtain ⟨L, hL, hLinv⟩ := hA.exists_contMDiffAt_leftInverse
    (.of_injective_of_finiteDimensional_domain (hX.isSubbundleFrameOn.injective_trivOperator hbU))
  have heE_w : ContMDiffAt IP 𝓘(ℝ, E) ∞ (fun p ↦ (eE ⟨b p, w p⟩).2) p₀ :=
    (((eE.contMDiffOn (IB := I) (n := ∞)).contMDiffAt
      (eE.open_source.mem_nhds (eE.mem_source.mpr hbE))).comp p₀ hw).snd
  refine ((hL.comp p₀ hb).clm_apply heE_w).congr_of_eventuallyEq ?_
  filter_upwards [hb.continuousAt.eventually hLinv,
    hb.continuousAt.eventually (hU.mem_nhds hbU),
    hb.continuousAt.eventually (eE.open_baseSet.mem_nhds hbE)] with p hpL hpU hpE
  rw [IsSubbundleFrameOn.trivialization_apply hX.isSubbundleFrameOn hU
    (p := ⟨b p, ⟨w p, hmem p⟩⟩) hpU]; dsimp only
  set c := (hX.isSubbundleFrameOn.basis hpU).equivFun ⟨w p, hmem p⟩
  have hc : A (b p) c = (eE ⟨b p, w p⟩).2 := by
    rw [IsSubbundleFrameOn.trivOperator_apply hpE]
    have hsum : ∑ i, c i • X i (b p) = w p := by
      have h := congrArg Subtype.val ((hX.isSubbundleFrameOn.basis hpU).sum_repr ⟨w p, hmem p⟩)
      rw [Submodule.coe_sum] at h
      simp_rw [Submodule.coe_smul, IsSubbundleFrameOn.coe_basis] at h; exact h
    rw [hsum]
  rw [← hc]; change c = L (b p) (A (b p) c); exact (hpL c).symm

omit [FiniteDimensional ℝ E] in
/-- A vertical vector `verticalLift I v η` at `⟨q, v⟩` (with `v ∈ D q`) lies in the tangent space
of the subbundle `D` at `⟨q, ⟨v, hv⟩⟩` if and only if `η ∈ D q`. -/
theorem verticalLift_mem_range_mfderiv_subbundleInclusion_iff
    {k : ℕ} {D : (x : M) → Submodule ℝ (TangentSpace I x)}
    (hD : TauCeti.IsContMDiffDistribution I ∞ k D)
    {q : M} {v : TangentSpace I q} (hv : v ∈ D q) (η : TangentSpace I q) :
    let _ := hD.fiberBundle
    verticalLift I v η ∈
      LinearMap.range (mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent
        (subbundleInclusion D)
        (⟨q, ⟨v, hv⟩⟩ : Bundle.TotalSpace (Fin k → ℝ) (fun x ↦ D x))).toLinearMap ↔
      η ∈ D q := by
  let _ := hD.fiberBundle; have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ := hD.vectorBundle; let _ := hD.contMDiffVectorBundle
  let p : Bundle.TotalSpace (Fin k → ℝ) (fun x ↦ D x) := ⟨q, ⟨v, hv⟩⟩
  have hinc_smooth := contMDiff_subbundleInclusion hD
  have hinc_mdiff : MDifferentiableAt (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent
      (subbundleInclusion D) p := (hinc_smooth p).mdifferentiableAt (by simp)
  constructor
  · intro ⟨w, hw⟩
    obtain ⟨U, hU, hqU, X, hX⟩ := isContMDiffDistribution_iff.mp hD q
    let eD := hX.isSubbundleFrameOn.trivialization hU
    have heD_atlas : MemTrivializationAtlas eD :=
      ⟨(hD.mem_trivializationAtlas_fiberBundle_iff eD).mpr ⟨U, hU, X, hX, rfl⟩⟩
    let c₀ : Fin k → ℝ := (hX.isSubbundleFrameOn.basis hqU).equivFun ⟨v, hv⟩
    have hp_src : p ∈ eD.source := eD.mem_source.mpr (by simpa [eD] using hqU)
    have hqc₀_tgt : (q, c₀) ∈ eD.target := eD.mem_target.mpr (by simpa [eD] using hqU)
    have hsymm_qc₀ : eD.toOpenPartialHomeomorph.symm (q, c₀) = p := by
      rw [IsSubbundleFrameOn.trivialization_symm_apply hX.isSubbundleFrameOn hU hqU]; simp [c₀, p]
    have heD_p : eD p = (q, c₀) := by rw [← hsymm_qc₀]; exact eD.right_inv hqc₀_tgt
    let Φ : M × (Fin k → ℝ) → TangentBundle I M := fun yc ↦ ⟨yc.1, ∑ i, yc.2 i • X i yc.1⟩
    have hΦ_eq : Φ =ᶠ[𝓝 (q, c₀)] subbundleInclusion D ∘ eD.toOpenPartialHomeomorph.symm := by
      filter_upwards [eD.open_target.mem_nhds hqc₀_tgt] with yc hyc
      have hyU : yc.1 ∈ U := by simpa [eD] using eD.mem_target.mp hyc
      dsimp only [Function.comp_apply, Φ, subbundleInclusion]
      rw [IsSubbundleFrameOn.trivialization_symm_apply hX.isSubbundleFrameOn hU hyU,
        IsSubbundleFrameOn.coe_basis_equivFun_symm hX.isSubbundleFrameOn hyU]
    have hsymm_mdiff : MDifferentiableAt (I.prod 𝓘(ℝ, Fin k → ℝ)) (I.prod 𝓘(ℝ, Fin k → ℝ))
        eD.toOpenPartialHomeomorph.symm (q, c₀) :=
      ((eD.contMDiffOn_symm (IB := I) (n := ∞)).contMDiffAt
        (eD.open_target.mem_nhds hqc₀_tgt)).mdifferentiableAt (by simp)
    have heD_mdiff : MDifferentiableAt (I.prod 𝓘(ℝ, Fin k → ℝ)) (I.prod 𝓘(ℝ, Fin k → ℝ)) eD p :=
      ((eD.contMDiffOn (IB := I) (n := ∞)).contMDiffAt
        (eD.open_source.mem_nhds hp_src)).mdifferentiableAt (by simp)
    have hinc_at : MDifferentiableAt (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent
        (subbundleInclusion D) (eD.toOpenPartialHomeomorph.symm (q, c₀)) := by
      rw [hsymm_qc₀]; exact hinc_mdiff
    have hΦ_mdiff : MDifferentiableAt (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent Φ (q, c₀) :=
      (hinc_at.comp (q, c₀) hsymm_mdiff).congr_of_eventuallyEq hΦ_eq
    have hleft_inv : (mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) (I.prod 𝓘(ℝ, Fin k → ℝ))
          eD.toOpenPartialHomeomorph.symm (q, c₀)).comp
        (mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) (I.prod 𝓘(ℝ, Fin k → ℝ)) eD p) =
        ContinuousLinearMap.id ℝ (E × (Fin k → ℝ)) := by
      have hid : eD.toOpenPartialHomeomorph.symm ∘ eD =ᶠ[𝓝 p] id := by
        filter_upwards [eD.open_source.mem_nhds hp_src] with r hr; exact eD.left_inv hr
      have hc := mfderiv_comp p (by rw [heD_p]; exact hsymm_mdiff) heD_mdiff
      ext u; have hu := DFunLike.congr_fun hc u
      rw [hid.mfderiv_eq, ContinuousLinearMap.comp_apply, mfderiv_id, heD_p] at hu; exact hu.symm
    let ud := mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) (I.prod 𝓘(ℝ, Fin k → ℝ)) eD p w
    have hud : mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent Φ (q, c₀) ud = verticalLift I v η := by
      have h1 := (DFunLike.congr_fun hΦ_eq.mfderiv_eq ud).trans
        (mfderiv_comp_apply (q, c₀) hinc_at hsymm_mdiff ud)
      have hid_w : (mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) (I.prod 𝓘(ℝ, Fin k → ℝ))
            eD.toOpenPartialHomeomorph.symm (q, c₀)) ud = w := DFunLike.congr_fun hleft_inv w
      have hEq : (mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent (subbundleInclusion D)
            (eD.toOpenPartialHomeomorph.symm (q, c₀))) w = verticalLift I v η := by
        have hcongr : ∀ {p₁ p₂ : Bundle.TotalSpace (Fin k → ℝ) (fun x ↦ D x)} (hp : p₁ = p₂),
            (mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent (subbundleInclusion D) p₁) w =
              (mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent (subbundleInclusion D) p₂) w := by
          rintro p₁ _ rfl; rfl
        exact (hcongr hsymm_qc₀).trans hw
      exact h1.trans ((congrArg (mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent
        (subbundleInclusion D) (eD.toOpenPartialHomeomorph.symm (q, c₀))) hid_w).trans hEq)
    have hΦ_qc₀ : Φ (q, c₀) = ⟨q, v⟩ := by
      have h := hΦ_eq.self_of_nhds; dsimp only [Function.comp_apply] at h; rwa [hsymm_qc₀] at h
    have hfst : ud.1 = 0 := by
      have h1 := mfderiv_comp_apply (q, c₀)
        ((Bundle.contMDiff_proj (F := E) (TangentSpace I)).contMDiffAt.mdifferentiableAt
          one_ne_zero) hΦ_mdiff ud
      change mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) I
          (Prod.fst : M × (Fin k → ℝ) → M) (q, c₀) ud = _ at h1
      have hfst_eq := DFunLike.congr_fun (hasMFDerivAt_fst (I := I) (I' := 𝓘(ℝ, Fin k → ℝ))
        (x := (q, c₀))).mfderiv ud
      have hproj_eq : (mfderiv I.tangent I (Bundle.TotalSpace.proj : TangentBundle I M → M)
          (Φ (q, c₀))) ((mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent Φ (q, c₀)) ud) = 0 := by
        have h1' := congrArg
          (mfderiv I.tangent I (Bundle.TotalSpace.proj : TangentBundle I M → M) (Φ (q, c₀))) hud
        have hcongr : ∀ {z₁ z₂ : TangentBundle I M} (hz : z₁ = z₂) (u : E × E),
            mfderiv I.tangent I (Bundle.TotalSpace.proj : TangentBundle I M → M) z₁ u =
              mfderiv I.tangent I (Bundle.TotalSpace.proj : TangentBundle I M → M) z₂ u := by
          rintro z₁ _ rfl u; rfl
        exact h1'.trans ((hcongr hΦ_qc₀ (verticalLift I v η)).trans (mfderiv_proj_verticalLift v η))
      exact hfst_eq.symm.trans (h1.trans hproj_eq)
    let line : ℝ → M × (Fin k → ℝ) := fun r ↦ (q, c₀ + r • ud.2)
    have hline0 : line 0 = (q, c₀) := by simp [line]
    have hline_mdiff : HasMFDerivAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, Fin k → ℝ)) line 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((0 : E), ud.2)) := by
      have hd : HasDerivAt (fun r : ℝ ↦ c₀ + r • ud.2) ud.2 0 := by
        have h := ((hasDerivAt_id' (0 : ℝ)).smul_const ud.2).const_add c₀; rwa [one_smul] at h
      have hlin : ((0 : ℝ →L[ℝ] E).prod (ContinuousLinearMap.toSpanSingleton ℝ ud.2)) =
          (1 : ℝ →L[ℝ] ℝ).smulRight ((0 : E), ud.2) := by ext r <;> simp
      exact hlin ▸ (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) q (0 : ℝ)).prodMk
        (hasMFDerivAt_iff_hasFDerivAt.mpr hd.hasFDerivAt)
    have hΦ_line : Φ ∘ line = fun r : ℝ ↦ TotalSpace.mk' E q (v + r • ∑ i, ud.2 i • X i q) := by
      funext r
      have hv_sum : ∑ i, c₀ i • X i q = v := by
        have h := congrArg Subtype.val ((hX.isSubbundleFrameOn.basis hqU).sum_repr ⟨v, hv⟩)
        rw [Submodule.coe_sum] at h
        simp_rw [Submodule.coe_smul, IsSubbundleFrameOn.coe_basis] at h; exact h
      simp only [Function.comp_apply, line, Φ, TotalSpace.mk']
      refine TotalSpace.ext rfl (heq_of_eq ?_)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
        Finset.sum_add_distrib, ← Finset.smul_sum, hv_sum]
    have heval := mfderiv_comp_apply (0 : ℝ) (by rw [hline0]; exact hΦ_mdiff)
      hline_mdiff.mdifferentiableAt ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
    have h1_eval : (mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent Φ (line 0))
        (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, Fin k → ℝ)) line 0
          ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) =
        (mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent Φ (line 0)) ((0 : E), ud.2) := by
      congr 1; rw [hline_mdiff.mfderiv]; exact smulRight_one_apply_one (F := E × (Fin k → ℝ)) _
    have hrhs : (mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent Φ (line 0)) ((0 : E), ud.2) =
        verticalLift I v η := by
      have hcongr : ∀ {a b : M × (Fin k → ℝ)} (hab : a = b) (u : E × (Fin k → ℝ)),
          mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent Φ a u =
            mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent Φ b u := by rintro a _ rfl u; rfl
      rw [hcongr hline0 ((0 : E), ud.2), (Prod.ext hfst.symm rfl : ((0 : E), ud.2) = ud), hud]
    rw [hΦ_line, h1_eval, hrhs] at heval
    change (mfderiv 𝓘(ℝ, ℝ) I.tangent (fun r : ℝ ↦ TotalSpace.mk' E q (v + r • ∑ i, ud.2 i • X i q))
      0 ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) = verticalLift I v η at heval
    rw [← verticalLift_eq_mfderiv] at heval; rw [← verticalLift_injective v heval]
    exact Submodule.sum_mem _ fun i _ ↦ (D q).smul_mem _ (hX.isSubbundleFrameOn.apply_mem i hqU)
  · intro hη
    let γD : ℝ → Bundle.TotalSpace (Fin k → ℝ) (fun x ↦ D x) :=
      fun r ↦ TotalSpace.mk' (Fin k → ℝ) q (⟨v, hv⟩ + r • ⟨η, hη⟩)
    have hγD0 : γD 0 = p := by simp [γD, p]
    have hγD := hasMFDerivAt_totalSpaceMk_add_smul (F := Fin k → ℝ) (V := fun x ↦ D x)
      (IB := I) q (⟨v, hv⟩ : D q) (⟨η, hη⟩ : D q)
    have hcomp := mfderiv_comp_apply (0 : ℝ) (by
        change MDifferentiableAt (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent (subbundleInclusion D) (γD 0)
        rw [hγD0]; exact hinc_mdiff)
      hγD.mdifferentiableAt ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
    let u₀ : E × (Fin k → ℝ) := ((0 : E),
      (trivializationAt (Fin k → ℝ) (fun x ↦ D x) q).continuousLinearMapAt ℝ q ⟨η, hη⟩)
    have h1_eval : (mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent (subbundleInclusion D) (γD 0))
        (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, Fin k → ℝ)) γD 0
          ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) =
        (mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent (subbundleInclusion D) (γD 0)) u₀ := by
      congr 1; rw [hγD.mfderiv]; exact smulRight_one_apply_one (F := E × (Fin k → ℝ)) u₀
    rw [h1_eval] at hcomp
    have hcongr_p : ∀ {p₁ p₂ : Bundle.TotalSpace (Fin k → ℝ) (fun x ↦ D x)} (hp : p₁ = p₂)
        (u : E × (Fin k → ℝ)),
        mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent (subbundleInclusion D) p₁ u =
          mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent (subbundleInclusion D) p₂ u := by
      rintro p₁ _ rfl u; rfl
    rw [hcongr_p hγD0 _] at hcomp; refine ⟨u₀, ?_⟩
    rw [verticalLift_eq_mfderiv v η]; exact hcomp.symm

/-- Differential of a local section `y ↦ ⟨y, S y⟩` at `q` in the direction `S q`, expressed
via the Levi-Civita covariant derivative of `S`. -/
private theorem forcedMechanicalSpray_sub_mfderiv_section
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (Y0 : (z : TangentBundle I M) → TangentSpace I z.proj)
    {q : M} {U : Set M} (hU : IsOpen U) (hqU : q ∈ U)
    {S : Π x : M, TangentSpace I x} (hS : CMDiff[U] ∞ (T% S)) :
    forcedMechanicalSpray I M Y0 (⟨q, S q⟩ : TangentBundle I M) -
        mfderiv I I.tangent (fun y : M ↦ (⟨y, S y⟩ : TangentBundle I M)) q (S q) =
      verticalLift I (S q) (Y0 ⟨q, S q⟩ - leviCivitaConnection I M S q (S q)) := by
  let e := trivializationAt E (TangentSpace I) q
  have hqe : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) q
  let σ : M → TangentBundle I M := fun y ↦ ⟨y, S y⟩; let g : M → E := fun y ↦ (e ⟨y, S y⟩).2
  have hσ_mdiff : MDifferentiableAt I I.tangent σ q :=
    (hS.contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
  have hg_mdiff : MDifferentiableAt I 𝓘(ℝ, E) g q :=
    (e.mdifferentiableAt_section_iff I S hqe).mp hσ_mdiff
  have hσ_deriv : (mfderiv I I.tangent σ q (S q) : E × E) = ((S q : E), mvfderiv I g q (S q)) := by
    have hchart := HasMFDerivAt.comp q
      (hasMFDerivAt_extChartAt_self (I := I.tangent) (⟨q, S q⟩ : TangentBundle I M))
      hσ_mdiff.hasMFDerivAt
    exact DFunLike.congr_fun (hasMFDerivAt_unique hchart
      (HasMFDerivAt.prodMk (hasMFDerivAt_extChartAt_self (I := I) q) hg_mdiff.hasMFDerivAt)) (S q)
  let hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := e.baseSet)
  have hsymm_mdiff : MDiffAt (T% (fun y ↦ e.symm y (g y))) q :=
    (e.mdifferentiableAt_section_iff I _ hqe).2 (hg_mdiff.congr_of_eventuallyEq
      (by filter_upwards [e.open_baseSet.mem_nhds hqe] with y hy; rw [e.apply_mk_symm hy]))
  have hsymm_eq : (fun y ↦ e.symm y (g y)) =ᶠ[𝓝 q] S := by
    filter_upwards [e.open_baseSet.mem_nhds hqe] with y hy; exact e.symm_apply_apply_mk hy (S y)
  have hcoord := covariantDerivative_symm_comp_apply_symm (finBasis ℝ E) hcov hqe hg_mdiff (S q : E)
  rw [hcov.congr_of_eventuallyEq hsymm_mdiff hσ_mdiff (e.open_baseSet.mem_nhds hqe) hsymm_eq]
    at hcoord
  have hcoord' := congrArg (e.continuousLinearMapAt ℝ q) hcoord
  have hgq : (g q : E) = (S q : E) := by
    dsimp only [g, e]
    rw [← (trivializationAt E (TangentSpace I) q).continuousLinearMapAt_apply_of_mem (R := ℝ) hqe,
      continuousLinearMapAt_trivializationAt_self]
  have hrhs : e.continuousLinearMapAt ℝ q (e.symm q
      ((mvfderiv I g q) (e.symm q (S q)) + ((christoffelMap (finBasis ℝ E) hcov q) (g q)) (S q))) =
      (mvfderiv I g q) (e.symm q (S q)) + ((christoffelMap (finBasis ℝ E) hcov q) (g q)) (S q) := by
    rw [e.continuousLinearMapAt_apply_of_mem (R := ℝ) hqe, e.apply_mk_symm hqe]
  rw [hrhs] at hcoord'; dsimp only [e] at hcoord'
  rw [continuousLinearMapAt_trivializationAt_self,
    TangentBundle.trivializationAt_symm_apply_self (I := I) q (S q : E), hgq] at hcoord'
  let nablaE : E := leviCivitaConnection I M S q (S q); let y0E : E := Y0 ⟨q, S q⟩
  have hmvf : mvfderiv I g q (S q) = nablaE -
      christoffelMap (finBasis ℝ E) hcov q (S q : E) (S q : E) := by
    dsimp only [nablaE]; rw [hcoord']; abel
  have hspray : forcedMechanicalSpray I M Y0 (⟨q, S q⟩ : TangentBundle I M) =
      ((S q : E), -christoffelMap (finBasis ℝ E) hcov q (S q : E) (S q : E) + y0E) := by
    simp only [forcedMechanicalSpray_apply, geodesicSpray_apply, verticalLift_eq_pair_self]
    exact Prod.ext (add_zero _) rfl
  rw [hspray, hσ_deriv, hmvf, verticalLift_eq_pair_self]
  change ((S q : E) - (S q : E),
      (-christoffelMap (finBasis ℝ E) hcov q (S q : E) (S q : E) + y0E) -
        (nablaE - christoffelMap (finBasis ℝ E) hcov q (S q : E) (S q : E))) =
    ((0 : E), Y0 ⟨q, S q⟩ - leviCivitaConnection I M S q (S q))
  refine Prod.ext (sub_self _) ?_
  change (-christoffelMap (finBasis ℝ E) hcov q (S q : E) (S q : E) + (y0E : E)) -
      ((nablaE : E) - christoffelMap (finBasis ℝ E) hcov q (S q : E) (S q : E)) =
    (y0E : E) - (nablaE : E)
  abel

omit [FiniteDimensional ℝ E] in
/-- The tangent vector to a local section `y ↦ ⟨y, S y⟩` tangent to `D` lies in the range of the
differential of `subbundleInclusion D`. -/
private theorem mfderiv_section_mem_range_mfderiv_subbundleInclusion
    {k : ℕ} {D : (x : M) → Submodule ℝ (TangentSpace I x)}
    (hD : TauCeti.IsContMDiffDistribution I ∞ k D)
    {q : M} {U : Set M} (hU : IsOpen U) (hqU : q ∈ U)
    {S : Π x : M, TangentSpace I x} (hS : CMDiff[U] ∞ (T% S))
    (hSD : ∀ y ∈ U, S y ∈ D y) (hv : S q ∈ D q) :
    let _ := hD.fiberBundle
    mfderiv I I.tangent (fun y : M ↦ (⟨y, S y⟩ : TangentBundle I M)) q (S q) ∈
      LinearMap.range (mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent
        (subbundleInclusion D)
        (⟨q, ⟨S q, hv⟩⟩ : Bundle.TotalSpace (Fin k → ℝ) (fun x ↦ D x))).toLinearMap := by
  classical
  let _ := hD.fiberBundle; let p : Bundle.TotalSpace (Fin k → ℝ) (fun x ↦ D x) := ⟨q, ⟨S q, hv⟩⟩
  let w : Π y : M, TangentSpace I y := fun y ↦ if hy : y ∈ U then S y else 0
  have hw_mem : ∀ y, w y ∈ D y := fun y ↦ by
    dsimp only [w]; split_ifs with hy; · exact hSD y hy
    · exact (D y).zero_mem
  let SD : M → Bundle.TotalSpace (Fin k → ℝ) (fun x ↦ D x) := fun y ↦ ⟨y, ⟨w y, hw_mem y⟩⟩
  have hSD_q : SD q = p := by simp only [SD, w, dite_eq_left hqU, p]
  have hinc_SD : subbundleInclusion D ∘ SD =ᶠ[𝓝 q]
      (fun y : M ↦ (⟨y, S y⟩ : TangentBundle I M)) := by
    filter_upwards [hU.mem_nhds hqU] with y hy; simp [SD, subbundleInclusion, w, hy]
  have hw_cmdiff : ContMDiffAt I I.tangent ∞ (fun y : M ↦ (⟨y, w y⟩ : TangentBundle I M)) q :=
    (hS.contMDiffAt (hU.mem_nhds hqU)).congr_of_eventuallyEq
      (by filter_upwards [hU.mem_nhds hqU] with y hy; simp [w, hy])
  have hcomp := mfderiv_comp_apply q
    ((contMDiff_subbundleInclusion hD (SD q)).mdifferentiableAt (by simp))
    ((contMDiffAt_subbundle_mk hD (b := id) hw_cmdiff hw_mem).mdifferentiableAt (by simp)) (S q)
  rw [hinc_SD.mfderiv_eq] at hcomp
  have hmem_SD : (tangentSpaceCast I.tangent (⟨q, S q⟩ : TangentBundle I M)
      (subbundleInclusion D (SD q)) ∘L
      mfderiv I I.tangent (fun y : M ↦ (⟨y, S y⟩ : TangentBundle I M)) q) (S q) ∈
      LinearMap.range (mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent
        (subbundleInclusion D) (SD q)).toLinearMap := ⟨_, hcomp.symm⟩
  have htransport : ∀ {p₁ p₂ : Bundle.TotalSpace (Fin k → ℝ) (fun x ↦ D x)} (hp : p₁ = p₂),
      (tangentSpaceCast I.tangent (⟨q, S q⟩ : TangentBundle I M) (subbundleInclusion D p₁) ∘L
        mfderiv I I.tangent (fun y : M ↦ (⟨y, S y⟩ : TangentBundle I M)) q) (S q) ∈
        LinearMap.range (mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent
          (subbundleInclusion D) p₁).toLinearMap →
      (tangentSpaceCast I.tangent (⟨q, S q⟩ : TangentBundle I M) (subbundleInclusion D p₂) ∘L
        mfderiv I I.tangent (fun y : M ↦ (⟨y, S y⟩ : TangentBundle I M)) q) (S q) ∈
        LinearMap.range (mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent
          (subbundleInclusion D) p₂).toLinearMap := by rintro p₁ _ rfl h; exact h
  exact htransport hSD_q hmem_SD

/-- **Tangency of `forcedMechanicalSpray` via local sections.** For any smooth local section `S`
of `D` around `q` with `S q = v`, `forcedMechanicalSpray I M Y0 ⟨q, v⟩` is tangent to the
subbundle `D` at `⟨q, ⟨v, hv⟩⟩` if and only if `Y0 ⟨q, v⟩ - ∇_v S ∈ D q`. -/
theorem forcedMechanicalSpray_mem_range_mfderiv_subbundleInclusion_iff
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} {D : (x : M) → Submodule ℝ (TangentSpace I x)}
    (hD : TauCeti.IsContMDiffDistribution I ∞ k D)
    {Y0 : (z : TangentBundle I M) → TangentSpace I z.proj}
    {q : M} {v : TangentSpace I q} (hv : v ∈ D q)
    {U : Set M} (hU : IsOpen U) (hqU : q ∈ U)
    {S : Π x : M, TangentSpace I x} (hS : CMDiff[U] ∞ (T% S))
    (hSD : ∀ y ∈ U, S y ∈ D y) (hSq : S q = v) :
    let _ := hD.fiberBundle
    forcedMechanicalSpray I M Y0 ⟨q, v⟩ ∈
      LinearMap.range (mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent
        (subbundleInclusion D)
        (⟨q, ⟨v, hv⟩⟩ : Bundle.TotalSpace (Fin k → ℝ) (fun x ↦ D x))).toLinearMap ↔
      Y0 ⟨q, v⟩ - leviCivitaConnection I M S q v ∈ D q := by
  subst hSq; let _ := hD.fiberBundle
  let p : Bundle.TotalSpace (Fin k → ℝ) (fun x ↦ D x) := ⟨q, ⟨S q, hv⟩⟩
  let R := LinearMap.range (mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent
    (subbundleInclusion D) p).toLinearMap
  change forcedMechanicalSpray I M Y0 (subbundleInclusion D p) ∈ R ↔
    Y0 ⟨q, S q⟩ - leviCivitaConnection I M S q (S q) ∈ D q
  have hsec_mem : mfderiv I I.tangent (fun y : M ↦ (⟨y, S y⟩ : TangentBundle I M)) q (S q) ∈ R :=
    mfderiv_section_mem_range_mfderiv_subbundleInclusion hD hU hqU hS hSD hv
  have hv_iff := verticalLift_mem_range_mfderiv_subbundleInclusion_iff hD hv
    (Y0 ⟨q, S q⟩ - leviCivitaConnection I M S q (S q))
  dsimp only at hv_iff; rw [← hv_iff]
  change _ ↔ verticalLift I (S q) (Y0 ⟨q, S q⟩ - leviCivitaConnection I M S q (S q)) ∈ R
  rw [← forcedMechanicalSpray_sub_mfderiv_section Y0 hU hqU hS]
  refine ⟨fun h ↦ R.sub_mem h hsec_mem, fun h ↦ ?_⟩
  have hadd := R.add_mem h hsec_mem
  have hcancel : forcedMechanicalSpray I M Y0 ⟨q, S q⟩ -
      mfderiv I I.tangent (fun y : M ↦ (⟨y, S y⟩ : TangentBundle I M)) q (S q) +
      mfderiv I I.tangent (fun y : M ↦ (⟨y, S y⟩ : TangentBundle I M)) q (S q) =
      forcedMechanicalSpray I M Y0 ⟨q, S q⟩ :=
    sub_add_cancel _ _
  exact hcancel ▸ hadd

/-- **Tangency of `controlledMechanicalSpray` via local sections.** For any smooth local section `S`
of `D` around `q` with `S q = v`, `controlledMechanicalSpray I M Y0 Y u ⟨q, v⟩` is tangent to `D`
at `⟨q, ⟨v, hv⟩⟩` if and only if `Y0 ⟨q, v⟩ + ∑ a, u ⟨q, v⟩ a • Y a q - ∇_v S ∈ D q`. -/
theorem controlledMechanicalSpray_mem_range_mfderiv_subbundleInclusion_iff
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} {D : (x : M) → Submodule ℝ (TangentSpace I x)}
    (hD : TauCeti.IsContMDiffDistribution I ∞ k D)
    {Y0 : (z : TangentBundle I M) → TangentSpace I z.proj}
    {m : ℕ} {Y : Fin m → Π x : M, TangentSpace I x}
    {u : TangentBundle I M → Fin m → ℝ} {q : M} {v : TangentSpace I q} (hv : v ∈ D q)
    {U : Set M} (hU : IsOpen U) (hqU : q ∈ U)
    {S : Π x : M, TangentSpace I x} (hS : CMDiff[U] ∞ (T% S))
    (hSD : ∀ y ∈ U, S y ∈ D y) (hSq : S q = v) :
    let _ := hD.fiberBundle
    controlledMechanicalSpray I M Y0 Y u ⟨q, v⟩ ∈
      LinearMap.range (mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent
        (subbundleInclusion D)
        (⟨q, ⟨v, hv⟩⟩ : Bundle.TotalSpace (Fin k → ℝ) (fun x ↦ D x))).toLinearMap ↔
      Y0 ⟨q, v⟩ + ∑ a, u ⟨q, v⟩ a • Y a q - leviCivitaConnection I M S q v ∈ D q := by
  rw [controlledMechanicalSpray_eq_forcedMechanicalSpray]
  exact forcedMechanicalSpray_mem_range_mfderiv_subbundleInclusion_iff hD hv hU hqU hS hSD hSq

/-- **Tangency of `geodesicSpray` via local sections.** For any smooth local section `S` of `D`
around `q` with `S q = v`, `geodesicSpray I M ⟨q, v⟩` is tangent to `D` at `⟨q, ⟨v, hv⟩⟩` if and
only if `∇_v S ∈ D q`. -/
theorem geodesicSpray_mem_range_mfderiv_subbundleInclusion_iff
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} {D : (x : M) → Submodule ℝ (TangentSpace I x)}
    (hD : TauCeti.IsContMDiffDistribution I ∞ k D)
    {q : M} {v : TangentSpace I q} (hv : v ∈ D q)
    {U : Set M} (hU : IsOpen U) (hqU : q ∈ U)
    {S : Π x : M, TangentSpace I x} (hS : CMDiff[U] ∞ (T% S))
    (hSD : ∀ y ∈ U, S y ∈ D y) (hSq : S q = v) :
    let _ := hD.fiberBundle
    geodesicSpray I M ⟨q, v⟩ ∈
      LinearMap.range (mfderiv (I.prod 𝓘(ℝ, Fin k → ℝ)) I.tangent
        (subbundleInclusion D)
        (⟨q, ⟨v, hv⟩⟩ : Bundle.TotalSpace (Fin k → ℝ) (fun x ↦ D x))).toLinearMap ↔
      leviCivitaConnection I M S q v ∈ D q := by
  simpa only [forcedMechanicalSpray_zero, zero_sub, Submodule.neg_mem_iff] using
    forcedMechanicalSpray_mem_range_mfderiv_subbundleInclusion_iff
      (Y0 := fun w ↦ (0 : TangentSpace I w.proj)) hD hv hU hqU hS hSD hSq

omit [FiniteDimensional ℝ E] in
/-- The total space of a smooth constant-rank distribution `D` is closed in `TangentBundle I M`. -/
private theorem isClosed_subbundle_mem {k : ℕ}
    {D : (x : M) → Submodule ℝ (TangentSpace I x)}
    (hD : TauCeti.IsContMDiffDistribution I ∞ k D) :
    IsClosed {w : TangentBundle I M | w.2 ∈ D w.proj} := by
  rw [← closure_eq_iff_isClosed]; refine Subset.antisymm (fun w₀ hw₀ ↦ ?_) subset_closure
  rw [mem_closure_iff_clusterPt] at hw₀; let x₀ := w₀.proj
  obtain ⟨U, hU, hx₀U, X, hX⟩ := isContMDiffDistribution_iff.mp hD x₀
  let e := trivializationAt E (TangentSpace I) x₀
  have hx₀e : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let A : M → (Fin k → ℝ) →L[ℝ] E := IsSubbundleFrameOn.trivOperator ℝ E X x₀
  have hA : ContMDiffAt I 𝓘(ℝ, (Fin k → ℝ) →L[ℝ] E) ∞ A x₀ :=
    IsSubbundleFrameOn.contMDiffAt_trivOperator (n := ∞)
      (fun i ↦ (hX.contMDiffOn i).contMDiffAt (hU.mem_nhds hx₀U)) hx₀e
  obtain ⟨L, hL, hLinv⟩ := hA.exists_contMDiffAt_leftInverse
    (.of_injective_of_finiteDimensional_domain (hX.isSubbundleFrameOn.injective_trivOperator hx₀U))
  have hw₀_src : w₀ ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
  have he_cont : ContinuousAt e w₀ := e.continuousOn.continuousAt (e.open_source.mem_nhds hw₀_src)
  have hproj_cont : ContinuousAt (Bundle.TotalSpace.proj : TangentBundle I M → M) w₀ :=
    (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt
  let f₁ : TangentBundle I M → E := fun w ↦ A w.proj (L w.proj (e w).2)
  have hf₁ : ContinuousAt f₁ w₀ := (hA.continuousAt.comp hproj_cont).clm_apply
    ((hL.continuousAt.comp hproj_cont).clm_apply he_cont.snd)
  have hev : ∀ᶠ w in 𝓝 w₀ ⊓ 𝓟 {w : TangentBundle I M | w.2 ∈ D w.proj}, f₁ w = (e w).2 := by
    filter_upwards [Filter.inter_mem_inf (Filter.inter_mem
        (hproj_cont.preimage_mem_nhds (hU.mem_nhds hx₀U)) (Filter.inter_mem
          (hproj_cont.preimage_mem_nhds (e.open_baseSet.mem_nhds hx₀e))
          (hproj_cont.eventually hLinv))) (mem_principal_self _)] with w ⟨⟨hwU, hwe, hwL⟩, hwD⟩
    change w.2 ∈ D w.proj at hwD; rw [← hX.span_eq hwU] at hwD
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hwD
    have hew : (e w).2 = A w.proj c := by
      rw [IsSubbundleFrameOn.trivOperator_apply hwe]
      have hw_eq : (⟨w.proj, ∑ i, c i • X i w.proj⟩ : TangentBundle I M) = w :=
        TotalSpace.ext rfl (heq_of_eq hc)
      rw [hw_eq]
    dsimp only [f₁]; rw [hew, hwL c]
  have heq_w₀ : f₁ w₀ = (e w₀).2 := tendsto_nhds_unique' hw₀ (hf₁.tendsto.mono_left inf_le_left)
    ((he_cont.snd.tendsto.mono_left inf_le_left).congr' (hev.mono fun _ h ↦ h.symm))
  let c₀ := L x₀ (e w₀).2
  have hew₀ : (e w₀).2 = (e ⟨x₀, ∑ i, c₀ i • X i x₀⟩).2 := by
    rw [← IsSubbundleFrameOn.trivOperator_apply hx₀e]; exact heq_w₀.symm
  have hw₀_eq : w₀ = ⟨x₀, ∑ i, c₀ i • X i x₀⟩ :=
    e.injOn hw₀_src (e.mem_source.mpr hx₀e) (Prod.ext rfl hew₀)
  change w₀.2 ∈ D w₀.proj; rw [hw₀_eq]; dsimp only
  exact Submodule.sum_mem _ fun i _ ↦ (D x₀).smul_mem _ (hX.isSubbundleFrameOn.apply_mem i hx₀U)

/-- Connectedness induction on a compact interval `[a, b]`: a property holding at `a`, closed
under left limits, and locally extendable to the right holds on all of `[a, b]`. -/
private theorem forall_Icc_of_locally_extend {P : ℝ → Prop} {a b : ℝ} (hab : a ≤ b) (ha : P a)
    (hlim : ∀ c ∈ Ioc a b, (∀ t ∈ Ico a c, P t) → P c)
    (hext : ∀ c ∈ Ico a b, P c → ∃ η > 0, ∀ t ∈ Icc c (min b (c + η)), P t) :
    ∀ t ∈ Icc a b, P t := by
  let U : Set ℝ := {t ∈ Icc a b | ∀ r ∈ Icc a t, P r}
  have haU : a ∈ U := ⟨⟨le_rfl, hab⟩, fun r hr ↦ by rwa [le_antisymm hr.2 hr.1]⟩
  have hlub : IsLUB U (sSup U) := isLUB_csSup ⟨a, haU⟩ ⟨b, fun _ h ↦ h.1.2⟩
  set c := sSup U; have hc_icc : c ∈ Icc a b := ⟨hlub.1 haU, hlub.2 fun _ h ↦ h.1.2⟩
  have hcU : c ∈ U := ⟨hc_icc, fun r hr ↦ by
    rcases lt_or_eq_of_le hr.2 with hrc | rfl
    · obtain ⟨t, htU, hrt, _⟩ := hlub.exists_between hrc; exact htU.2 r ⟨hr.1, hrt.le⟩
    · rcases eq_or_lt_of_le hc_icc.1 with hac | hac; · rwa [← hac]
      · refine hlim c ⟨hac, hc_icc.2⟩ fun t ht ↦ ?_
        obtain ⟨u, huU, htu, _⟩ := hlub.exists_between ht.2; exact huU.2 t ⟨ht.1, htu.le⟩⟩
  by_cases hcb : c = b
  · exact fun t ht ↦ hcU.2 t (hcb ▸ ht)
  · exfalso
    obtain ⟨η, hη, hηP⟩ := hext c ⟨hc_icc.1, lt_of_le_of_ne hc_icc.2 hcb⟩
      (hcU.2 c ⟨hc_icc.1, le_rfl⟩)
    set d := min b (c + η)
    have hcd : c < d := lt_min (lt_of_le_of_ne hc_icc.2 hcb) (lt_add_of_pos_right c hη)
    have hdU : d ∈ U := ⟨⟨hc_icc.1.trans hcd.le, min_le_left _ _⟩, fun r hr ↦ by
      rcases le_or_gt r c with hrc | hrc; · exact hcU.2 r ⟨hr.1, hrc⟩
      · exact hηP r ⟨hrc.le, hr.2⟩⟩
    linarith [hlub.1 hdU]

/-- Uniqueness of integral curves on a compact interval `[a, b]` for a `C¹` vector field on a
boundaryless Hausdorff manifold. -/
private theorem isMIntegralCurveOn_Icc_eqOn
    {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M'] [T2Space M'] [IsManifold I' 1 M'] [I'.Boundaryless]
    {v : (x : M') → TangentSpace I' x}
    (hv : ContMDiff I' I'.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I' M')))
    {a b : ℝ} (hab : a ≤ b) {γ δ : ℝ → M'}
    (hγ : IsMIntegralCurveOn γ v (Icc a b)) (hδ : IsMIntegralCurveOn δ v (Icc a b))
    (ha : γ a = δ a) : EqOn γ δ (Icc a b) := by
  refine forall_Icc_of_locally_extend hab ha (fun c hc hprev ↦ ?_) (fun c hc hγδc ↦ ?_)
  · have hne : (𝓝[Ioo a c] c).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hc.1.ne]; exact ⟨hc.1.le, le_rfl⟩
    exact tendsto_nhds_unique' hne
      ((hγ c ⟨hc.1.le, hc.2⟩).continuousWithinAt.tendsto.mono_left
        (nhdsWithin_mono c (s := Ioo a c) fun t ht ↦ ⟨ht.1.le, ht.2.le.trans hc.2⟩))
      (((hδ c ⟨hc.1.le, hc.2⟩).continuousWithinAt.tendsto.mono_left
        (nhdsWithin_mono c (s := Ioo a c) fun t ht ↦ ⟨ht.1.le, ht.2.le.trans hc.2⟩)).congr'
        (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hprev t ⟨ht.1.le, ht.2⟩).symm))
  · have hc_icc : c ∈ Icc a b := ⟨hc.1, hc.2.le⟩
    let x₀ := γ c; have hδc : δ c = x₀ := hγδc.symm; let φ := extChartAt I' x₀
    let v' : E' → E' := fun x ↦ tangentCoordChange I' (φ.symm x) x₀ (φ.symm x) (v (φ.symm x))
    have hv_at := hv x₀; rw [contMDiffAt_iff] at hv_at
    obtain ⟨K, slip, hslip, hlip⟩ : ∃ K, ∃ slip ∈ 𝓝 (φ x₀), LipschitzOnWith K v' slip :=
      (hv_at.2.contDiffAt (range_mem_nhds_isInteriorPoint
        BoundarylessManifold.isInteriorPoint)).snd.exists_lipschitzOnWith
    have hγ_cont := (hγ c hc_icc).continuousWithinAt
    have hδ_cont := (hδ c hc_icc).continuousWithinAt
    have hev : ∀ᶠ t in 𝓝[Icc a b] c,
        γ t ∈ φ.source ∧ δ t ∈ φ.source ∧ φ (γ t) ∈ slip ∧ φ (δ t) ∈ slip := by
      filter_upwards [hγ_cont.preimage_mem_nhdsWithin ((isOpen_extChartAt_source (I := I')
            x₀).mem_nhds (mem_extChartAt_source (I := I') x₀)),
        hδ_cont.preimage_mem_nhdsWithin ((isOpen_extChartAt_source (I := I') x₀).mem_nhds
          (by rw [hδc]; exact mem_extChartAt_source (I := I') x₀)),
        ((continuousAt_extChartAt x₀).comp_continuousWithinAt hγ_cont).preimage_mem_nhdsWithin
          hslip,
        ((by rw [hδc]; exact continuousAt_extChartAt x₀ :
          ContinuousAt φ (δ c)).comp_continuousWithinAt hδ_cont).preimage_mem_nhdsWithin
          (by dsimp only [Function.comp_apply]; rw [hδc]; exact hslip)] with t h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    obtain ⟨W, hW_open, hcW, hWP⟩ := mem_nhdsWithin.mp hev
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hW_open.mem_nhds hcW)
    refine ⟨ε / 2, half_pos hε, fun t ht ↦ ?_⟩; set d := min b (c + ε / 2)
    have hsub_icc : Icc c d ⊆ Icc a b := Icc_subset_Icc hc.1 (min_le_left _ _)
    have hP_icc : ∀ r ∈ Icc c d,
        γ r ∈ φ.source ∧ δ r ∈ φ.source ∧ φ (γ r) ∈ slip ∧ φ (δ r) ∈ slip := fun r hr ↦
      hWP ⟨hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
        linarith [hr.2, min_le_right b (c + ε / 2)]), hsub_icc hr⟩
    have hdrv_of : ∀ (ξ : ℝ → M'), IsMIntegralCurveOn ξ v (Icc a b) →
        (∀ r ∈ Icc c d, ξ r ∈ φ.source) →
        ∀ r ∈ Ico c d, HasDerivWithinAt (φ ∘ ξ) (v' (φ (ξ r))) (Ici r) r := by
      intro ξ hξ hξ_src r hr
      have hsrc_ch : ξ r ∈ (chartAt H' x₀).source := by
        simpa only [φ, extChartAt_source] using hξ_src r ⟨hr.1, hr.2.le⟩
      convert hasDerivWithinAt_comp_curve (I := I') (mdifferentiableAt_extChartAt hsrc_ch)
        ((hξ r (hsub_icc ⟨hr.1, hr.2.le⟩)).mono_of_mem_nhdsWithin (Filter.mem_of_superset
          (inter_mem_nhdsWithin (Ici r) (Iio_mem_nhds (lt_of_lt_of_le hr.2 (min_le_left _ _))))
          fun s hs ↦ ⟨hc.1.trans (hr.1.trans hs.1), hs.2.le⟩)) using 1
      simp only [v', φ, mvfderiv]; rw [(extChartAt I' x₀).left_inv (hξ_src r ⟨hr.1, hr.2.le⟩),
        (hasMFDerivAt_extChartAt (I := I') hsrc_ch).mfderiv,
        mfderiv_chartAt_eq_tangentCoordChange hsrc_ch]; rfl
    exact φ.injOn (hP_icc t ht).1 (hP_icc t ht).2.1 (ODE_solution_unique_of_mem_Icc_right
      (fun _ _ ↦ hlip) ((continuousOn_extChartAt x₀).comp (hγ.continuousOn.mono hsub_icc)
        fun r hr ↦ (hP_icc r hr).1) (hdrv_of γ hγ fun r hr ↦ (hP_icc r hr).1)
      (fun r hr ↦ (hP_icc r ⟨hr.1, hr.2.le⟩).2.2.1) ((continuousOn_extChartAt x₀).comp
        (hδ.continuousOn.mono hsub_icc) fun r hr ↦ (hP_icc r hr).2.1)
      (hdrv_of δ hδ fun r hr ↦ (hP_icc r hr).2.1) (fun r hr ↦ (hP_icc r ⟨hr.1, hr.2.le⟩).2.2.2)
      (by simp [x₀, hδc]) ht)

/-- Lifting a tangent vector field `Z` on `TM` to a smooth vector field on the total space
of `D`. -/
private theorem exists_lift_vectorField_subbundle {k : ℕ}
    {D : (x : M) → Submodule ℝ (TangentSpace I x)}
    (hD : TauCeti.IsContMDiffDistribution I ∞ k D)
    {Z : (z : TangentBundle I M) → TangentSpace I.tangent z}
    (hZ : CMDiff ∞ (fun z : TangentBundle I M ↦
      (⟨z, Z z⟩ : TangentBundle I.tangent (TangentBundle I M))))
    (h_tan : IsTangentToSubbundle I D hD Z) :
    let _ := hD.fiberBundle
    have : IsManifold I (∞ + 1) M := IsManifold.of_le (I := I) (n := ∞) (by simp)
    let _ := hD.vectorBundle; let _ := hD.contMDiffVectorBundle
    have := Bundle.TotalSpace.isManifold (Fin k → ℝ) (fun x ↦ D x) (IB := I) (n := ∞)
    let JD := I.prod 𝓘(ℝ, Fin k → ℝ)
    ∃ ZD : (p : Bundle.TotalSpace (Fin k → ℝ) (fun x ↦ D x)) → TangentSpace JD p,
      ContMDiff JD JD.tangent ∞ (fun p : Bundle.TotalSpace (Fin k → ℝ) (fun x ↦ D x) ↦
        (⟨p, ZD p⟩ : TangentBundle JD (Bundle.TotalSpace (Fin k → ℝ) (fun x ↦ D x)))) ∧
      ∀ p, mfderiv JD I.tangent (subbundleInclusion D) p (ZD p) = Z (subbundleInclusion D p) := by
  classical
  let _ := hD.fiberBundle; have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ := hD.vectorBundle; let _ := hD.contMDiffVectorBundle
  let ND := Bundle.TotalSpace (Fin k → ℝ) (fun x ↦ D x); let JD := I.prod 𝓘(ℝ, Fin k → ℝ)
  have : IsManifold JD ∞ ND := Bundle.TotalSpace.isManifold (Fin k → ℝ) (fun x ↦ D x)
  let ιD : ND → TangentBundle I M := subbundleInclusion D
  let ZD : (p : ND) → TangentSpace JD p := fun p ↦ Classical.choose (h_tan p)
  have hZD_eq (p : ND) : mfderiv JD I.tangent ιD p (ZD p) = Z (ιD p) :=
    Classical.choose_spec (h_tan p)
  refine ⟨ZD, fun p₀ ↦ ?_, hZD_eq⟩; have hinc_smooth := contMDiff_subbundleInclusion hD
  let A : ND → (E × (Fin k → ℝ)) →L[ℝ] (E × E) :=
    inTangentCoordinates JD I.tangent id ιD (mfderiv JD I.tangent ιD) p₀
  have hAp₀ : A p₀ = mfderiv JD I.tangent ιD p₀ :=
    inTangentCoordinates_eq_self_of_eq id ιD (mfderiv JD I.tangent ιD) rfl rfl
  have hA_inj : Injective (A p₀) := by
    rw [hAp₀]; exact (isImmersion_totalSpace_subbundle hinc_smooth).mfderiv_injective (by simp) p₀
  obtain ⟨L, hL, hLinv⟩ := (ContMDiffAt.mfderiv_const (hinc_smooth p₀) (by simp) :
      ContMDiffAt JD 𝓘(ℝ, (E × (Fin k → ℝ)) →L[ℝ] (E × E)) ∞ A p₀).exists_contMDiffAt_leftInverse
    (.of_injective_of_finiteDimensional_domain hA_inj)
  let eD := trivializationAt (E × (Fin k → ℝ)) (TangentSpace JD) p₀
  let eT := trivializationAt (E × E) (TangentSpace I.tangent) (ιD p₀)
  have hp₀D : p₀ ∈ eD.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have hp₀T : ιD p₀ ∈ eT.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  rw [eD.contMDiffAt_section_iff hp₀D]
  have hZ_comp : ContMDiffAt JD 𝓘(ℝ, E × E) ∞ (fun p : ND ↦ (eT ⟨ιD p, Z (ιD p)⟩).2) p₀ :=
    (((eT.contMDiffOn (IB := I.tangent) (n := ∞)).contMDiffAt
      (eT.open_source.mem_nhds (eT.mem_source.mpr hp₀T))).comp p₀
      ((hZ (ιD p₀)).comp p₀ (hinc_smooth p₀))).snd
  refine (hL.clm_apply hZ_comp).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (ModelProd H (Fin k → ℝ)) p₀).open_source.mem_nhds
      (mem_chart_source _ p₀), ((hinc_smooth p₀).continuousAt).preimage_mem_nhds
      ((chartAt (ModelProd H E) (ιD p₀)).open_source.mem_nhds (mem_chart_source _ (ιD p₀))),
    eD.open_baseSet.mem_nhds hp₀D, hLinv] with p hp_chD hp_chT hp_bD hp_inv
  change ιD p ∈ (chartAt (ModelProd H E) (ιD p₀)).source at hp_chT
  have hp_bT : ιD p ∈ eT.baseSet := by
    simpa only [eT, TangentBundle.trivializationAt_baseSet] using hp_chT
  have hcalc : A p (eD.continuousLinearMapAt ℝ p (ZD p)) = (eT ⟨ιD p, Z (ιD p)⟩).2 := by
    dsimp only [A]
    rw [inTangentCoordinates_eq id ιD (mfderiv JD I.tangent ιD) hp_chD hp_chT]; simp only [id_eq]
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hp_chT,
      ← TangentBundle.symmL_trivializationAt_eq_core hp_chD]
    change eT.continuousLinearMapAt ℝ (ιD p)
      (mfderiv JD I.tangent ιD p (eD.symmL ℝ p (eD.continuousLinearMapAt ℝ p (ZD p)))) = _
    rw [eD.symmL_continuousLinearMapAt hp_bD, hZD_eq p,
      ← eT.continuousLinearMapAt_apply_of_mem (R := ℝ) hp_bT]
  rw [← hcalc, hp_inv _, eD.continuousLinearMapAt_apply_of_mem (R := ℝ) hp_bD]

/-- Deduces tangency to `D` from invariance of all maximal integral curves of `Z`. -/
private theorem isTangentToSubbundle_of_maximalIntegralCurve_mem
    [T2Space M] [I.Boundaryless]
    {k : ℕ} {D : (x : M) → Submodule ℝ (TangentSpace I x)}
    (hD : TauCeti.IsContMDiffDistribution I ∞ k D)
    {Z : (z : TangentBundle I M) → TangentSpace I.tangent z}
    (hZ : CMDiff ∞ (fun z : TangentBundle I M ↦
      (⟨z, Z z⟩ : TangentBundle I.tangent (TangentBundle I M))))
    (hmax : ∀ (q : M) (v : TangentSpace I q), v ∈ D q →
      ∀ t ∈ maximalIntegralCurveInterval Z ⟨q, v⟩,
        (maximalIntegralCurve Z ⟨q, v⟩ t).2 ∈
          D (maximalIntegralCurve Z ⟨q, v⟩ t).proj) :
    IsTangentToSubbundle I D hD Z := by
  let _ := hD.fiberBundle; let ND := Bundle.TotalSpace (Fin k → ℝ) (fun x ↦ D x)
  let JD := I.prod 𝓘(ℝ, Fin k → ℝ); let ιD : ND → TangentBundle I M := subbundleInclusion D
  have hinc_smooth := contMDiff_subbundleInclusion hD; intro ⟨q, ⟨v, hv⟩⟩
  let z := maximalIntegralCurve Z ⟨q, v⟩; let J := maximalIntegralCurveInterval Z ⟨q, v⟩
  have hZ1 : CMDiff 1 (fun w : TangentBundle I M ↦
      (⟨w, Z w⟩ : TangentBundle I.tangent (TangentBundle I M))) :=
    hZ.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  have h0J : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval hZ1.contMDiffAt
  have hz_mem_all : ∀ t : ℝ, (z t).2 ∈ D (z t).proj := fun t ↦ by
    by_cases htJ : t ∈ J; · exact hmax q v hv t htJ
    · have hnot : z t = ⟨q, v⟩ := maximalIntegralCurve_eq_of_not_mem htJ; rw [hnot]; exact hv
  let zD : ℝ → ND := fun t ↦ ⟨(z t).proj, ⟨(z t).2, hz_mem_all t⟩⟩
  have hz0 : z 0 = ⟨q, v⟩ := maximalIntegralCurve_zero
  have hzD0 : zD 0 = ⟨q, ⟨v, hv⟩⟩ := by
    have hsub : ∀ {w₁ w₂ : TangentBundle I M} (hw : w₁ = w₂) h₁ h₂,
        (⟨w₁.proj, ⟨w₁.2, h₁⟩⟩ : ND) = ⟨w₂.proj, ⟨w₂.2, h₂⟩⟩ := by rintro w₁ _ rfl _ _; rfl
    exact hsub hz0 (hz_mem_all 0) hv
  have hz_cmdiff : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞ z 0 := by
    refine (contMDiffOn_infty.mpr fun n_ord ↦ ?_).contMDiffAt
      (isOpen_maximalIntegralCurveInterval.mem_nhds h0J)
    let _ : IsManifold I.tangent (n_ord + 1 : ℕ) (TangentBundle I M) :=
      IsManifold.of_le (n := ∞) (by simp)
    exact (contMDiffOn_succ_of_isMIntegralCurveOn n_ord
      isOpen_maximalIntegralCurveInterval.uniqueDiffOn (isMIntegralCurveOn_maximalIntegralCurve hZ1)
      (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
      (fun _ _ ↦ (hZ.of_le (by simp : (n_ord : ℕ∞ω) ≤ ∞)).contMDiffAt)).of_le
      (by exact_mod_cast Nat.le_succ n_ord)
  have hcomp := mfderiv_comp_apply (0 : ℝ) ((hinc_smooth (zD 0)).mdifferentiableAt (by simp))
    ((contMDiffAt_subbundle_mk hD (b := fun t ↦ (z t).proj) (w := fun t ↦ (z t).2)
      hz_cmdiff hz_mem_all).mdifferentiableAt (by simp))
    ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
  have hcomp_eq : ιD ∘ zD = z := rfl; rw [hcomp_eq, hzD0] at hcomp
  have hz_deriv : mfderiv 𝓘(ℝ, ℝ) I.tangent z 0 ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
      Z ⟨q, v⟩ := by
    refine (DFunLike.congr_fun ((isMIntegralCurveOn_maximalIntegralCurve hZ1).isMIntegralCurveAt
      (isOpen_maximalIntegralCurveInterval.mem_nhds h0J)).hasMFDerivAt.mfderiv
      ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))).trans ?_
    change ((1 : ℝ →L[ℝ] ℝ).smulRight (Z (z 0))) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = Z ⟨q, v⟩
    exact (smulRight_one_apply_one (F := E × E) (Z (z 0))).trans
      (congrArg (fun w : TangentBundle I M ↦ (Z w : E × E)) hz0)
  rw [hz_deriv] at hcomp; exact ⟨_, hcomp.symm⟩

/-- **Tangency iff invariance along preconnected integral curves.** A smooth vector field `Z` on
`TM` is tangent to a smooth constant-rank distribution `D` if and only if every integral curve of
`Z` on a preconnected parameter set starting in `D` remains in `D`. -/
theorem isTangentToSubbundle_iff_integralCurve_mem
    [T2Space M] [I.Boundaryless]
    {k : ℕ} {D : (x : M) → Submodule ℝ (TangentSpace I x)}
    (hD : TauCeti.IsContMDiffDistribution I ∞ k D)
    {Z : (z : TangentBundle I M) → TangentSpace I.tangent z}
    (hZ : CMDiff ∞ (fun z : TangentBundle I M ↦
      (⟨z, Z z⟩ : TangentBundle I.tangent (TangentBundle I M)))) :
    IsTangentToSubbundle I D hD Z ↔
      ∀ (z : ℝ → TangentBundle I M) (s : Set ℝ),
        IsPreconnected s → IsMIntegralCurveOn z Z s →
          ∀ t₀ ∈ s, (z t₀).2 ∈ D (z t₀).proj → ∀ t ∈ s, (z t).2 ∈ D (z t).proj := by
  let _ := hD.fiberBundle; have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ := hD.vectorBundle; let _ := hD.contMDiffVectorBundle
  let ND := Bundle.TotalSpace (Fin k → ℝ) (fun x ↦ D x); let JD := I.prod 𝓘(ℝ, Fin k → ℝ)
  have : IsManifold JD ∞ ND := Bundle.TotalSpace.isManifold (Fin k → ℝ) (fun x ↦ D x)
  let ιD : ND → TangentBundle I M := subbundleInclusion D
  have hinc_smooth := contMDiff_subbundleInclusion hD
  have hclosed : IsClosed {w : TangentBundle I M | w.2 ∈ D w.proj} := isClosed_subbundle_mem hD
  refine ⟨fun h_tan ↦ ?_, fun hinv ↦ ?_⟩
  · have hforward : ∀ (Z' : (z : TangentBundle I M) → TangentSpace I.tangent z),
        CMDiff ∞ (fun z : TangentBundle I M ↦
          (⟨z, Z' z⟩ : TangentBundle I.tangent (TangentBundle I M))) →
        IsTangentToSubbundle I D hD Z' → ∀ (z' : ℝ → TangentBundle I M) (a b : ℝ), a ≤ b →
          IsMIntegralCurveOn z' Z' (Icc a b) → (z' a).2 ∈ D (z' a).proj →
          ∀ t ∈ Icc a b, (z' t).2 ∈ D (z' t).proj := by
      intro Z' hZ' h_tan' z' a b hab hz' ha_mem
      obtain ⟨ZD', hZD'_smooth, hZD'_eq⟩ := exists_lift_vectorField_subbundle hD hZ' h_tan'
      refine forall_Icc_of_locally_extend hab ha_mem (fun c hc hprev ↦ ?_) (fun c hc hc_mem ↦ ?_)
      · have hne : (𝓝[Ioo a c] c).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hc.1.ne]; exact ⟨hc.1.le, le_rfl⟩
        exact hclosed.mem_of_tendsto ((hz' c ⟨hc.1.le, hc.2⟩).continuousWithinAt.tendsto.mono_left
          (nhdsWithin_mono c (s := Ioo a c) fun t ht ↦ ⟨ht.1.le, ht.2.le.trans hc.2⟩))
          (by filter_upwards [self_mem_nhdsWithin] with t ht; exact hprev t ⟨ht.1.le, ht.2⟩)
      · let pc : ND := ⟨(z' c).proj, ⟨(z' c).2, hc_mem⟩⟩
        have hZD'1 : ContMDiff JD JD.tangent 1 (fun p : ND ↦
            (⟨p, ZD' p⟩ : TangentBundle JD ND)) := hZD'_smooth.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
          (isOpen_maximalIntegralCurveInterval (v := ZD') (x := pc)) 0
          (zero_mem_maximalIntegralCurveInterval (I := JD) (x := pc) hZD'1.contMDiffAt)
        refine ⟨ε / 2, half_pos hε, fun r hr ↦ ?_⟩; set d := min b (c + ε / 2)
        have hsub_int : Icc 0 (d - c) ⊆ maximalIntegralCurveInterval ZD' pc := fun s hs ↦ by
          apply hball; rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hs.1]
          linarith [hs.2, min_le_right b (c + ε / 2)]
        let γ₁ := z' ∘ (· + c); let γ₂ := ιD ∘ maximalIntegralCurve ZD' pc
        have hγ₁ : IsMIntegralCurveOn γ₁ Z' (Icc 0 (d - c)) := (hz'.comp_add c).mono fun s hs ↦
          ⟨hc.1.trans (by linarith [hs.1]), by linarith [hs.2, min_le_left b (c + ε / 2)]⟩
        have hγ₂ : IsMIntegralCurveOn γ₂ Z' (Icc 0 (d - c)) :=
          ((isMIntegralCurveOn_maximalIntegralCurve (I := JD) hZD'1).mono
            hsub_int).map_of_mfderiv_eq
            (fun s _ ↦ (hinc_smooth _).mdifferentiableAt (by simp)) (fun s _ ↦ hZD'_eq _)
        have hγ₁₂_0 : γ₁ 0 = γ₂ 0 := by
          dsimp only [γ₁, γ₂, Function.comp_apply]; rw [zero_add, maximalIntegralCurve_zero]; rfl
        have heq_r := isMIntegralCurveOn_Icc_eqOn (hZ'.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞))
          (sub_nonneg.mpr (le_min hc.2.le (by linarith))) hγ₁ hγ₂ hγ₁₂_0
          ⟨sub_nonneg.mpr hr.1, sub_le_sub_right hr.2 c⟩
        simp only [γ₁, γ₂, Function.comp_apply, sub_add_cancel] at heq_r; rw [heq_r]
        exact (maximalIntegralCurve ZD' pc (r - c)).2.2
    intro z s hs hz t₀ ht₀ ht₀_mem t₁ ht₁
    rcases le_or_gt t₀ t₁ with hle | hlt
    · exact hforward Z hZ h_tan z t₀ t₁ hle (hz.mono (hs.ordConnected.out ht₀ ht₁)) ht₀_mem
        t₁ ⟨hle, le_rfl⟩
    · let Zneg : (w : TangentBundle I M) → TangentSpace I.tangent w := (-1 : ℝ) • Z
      let zrev : ℝ → TangentBundle I M := z ∘ (· * (-1 : ℝ))
      have hzrev : IsMIntegralCurveOn zrev Zneg (Icc (-t₀) (-t₁)) :=
        (hz.comp_mul (-1 : ℝ)).mono fun r hr ↦ by
          change r * (-1 : ℝ) ∈ s; rw [mul_neg_one]
          exact hs.ordConnected.out ht₁ ht₀ ⟨le_neg.mp hr.2, neg_le.mp hr.1⟩
      have hrev_start : (zrev (-t₀)).2 ∈ D (zrev (-t₀)).proj := by
        dsimp only [zrev, Function.comp_apply]; rw [mul_neg_one, neg_neg]; exact ht₀_mem
      have hres := hforward Zneg (contMDiff_const.smul_section hZ)
        (fun p ↦ (LinearMap.range _).smul_mem (-1 : ℝ) (h_tan p)) zrev (-t₀) (-t₁)
        (neg_le_neg hlt.le) hzrev hrev_start (-t₁) ⟨neg_le_neg hlt.le, le_rfl⟩
      dsimp only [zrev, Function.comp_apply] at hres; rwa [mul_neg_one, neg_neg] at hres
  · refine isTangentToSubbundle_of_maximalIntegralCurve_mem hD hZ fun q v hv t ht ↦ ?_
    refine hinv (maximalIntegralCurve Z ⟨q, v⟩) (maximalIntegralCurveInterval Z ⟨q, v⟩)
      isPreconnected_maximalIntegralCurveInterval (isMIntegralCurveOn_maximalIntegralCurve
        (hZ.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)))
      0 (zero_mem_maximalIntegralCurveInterval_of_mem ht) ?_ t ht
    rw [maximalIntegralCurve_zero]; exact hv

/-- **Tangency iff invariance along maximal integral curves.** A smooth vector field `Z` on `TM` is
tangent to a smooth constant-rank distribution `D` if and only if for every initial point `(q, v)`
with `v ∈ D q`, the maximal integral curve of `Z` through `⟨q, v⟩` remains in `D` on its maximal
interval of existence. -/
theorem isTangentToSubbundle_iff_maximalIntegralCurve_mem
    [T2Space M] [I.Boundaryless]
    {k : ℕ} {D : (x : M) → Submodule ℝ (TangentSpace I x)}
    (hD : TauCeti.IsContMDiffDistribution I ∞ k D)
    {Z : (z : TangentBundle I M) → TangentSpace I.tangent z}
    (hZ : CMDiff ∞ (fun z : TangentBundle I M ↦
      (⟨z, Z z⟩ : TangentBundle I.tangent (TangentBundle I M)))) :
    IsTangentToSubbundle I D hD Z ↔
      ∀ (q : M) (v : TangentSpace I q), v ∈ D q →
        ∀ t ∈ maximalIntegralCurveInterval Z ⟨q, v⟩,
          (maximalIntegralCurve Z ⟨q, v⟩ t).2 ∈
            D (maximalIntegralCurve Z ⟨q, v⟩ t).proj := by
  refine ⟨fun h_tan q v hv t ht ↦ (isTangentToSubbundle_iff_integralCurve_mem hD hZ).mp h_tan
    (maximalIntegralCurve Z ⟨q, v⟩) (maximalIntegralCurveInterval Z ⟨q, v⟩)
    isPreconnected_maximalIntegralCurveInterval
    (isMIntegralCurveOn_maximalIntegralCurve (hZ.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)))
    0 (zero_mem_maximalIntegralCurveInterval_of_mem ht)
    (by rw [maximalIntegralCurve_zero]; exact hv) t ht,
    isTangentToSubbundle_of_maximalIntegralCurve_mem hD hZ⟩

end SubbundleTangency

end PaperLib.Riemannian

end
